-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked source workers. Only this module can seal the results of the
||| concrete term and case-tree lowerers, before graph admission.
module Front.Worker

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Options
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Core.TT.Stored
import Core.TT.Var
import Core.TT.Term.Subst
import Data.DPair
import Data.List
import Data.List.HasLength
import Data.List.Quantifiers
import Decidable.Equality
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Case
import Front.Lower.CheckedRewrite
import Front.Lower.Env
import Front.Lower.Expr
import Front.Lower.FnSig
import Front.Lower.Refine
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Tail
import Front.Lower.Types
import Front.Prims.Hooks
import Front.Prims.Types
import Idris.Snapshot
import Idris.Syntax
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import System.File
import UOp.Arena
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

-- The effectful action itself is the index. A returned value cannot be
-- reused as the answer to a different action, even at the same result type.
receive : (action : Core (Either FrontErr RegionEnd)) ->
          Exists (\r : (RegionEnd -> Type) => Core (Either FrontErr (Subset RegionEnd r)))
receive action = Evidence (Received action) perform
  where
    data Received : (0 producer : Core (Either FrontErr RegionEnd)) -> RegionEnd -> Type where [noHints]
      Returned : Received producer end

    perform : Core (Either FrontErr (Subset RegionEnd (Received action)))
    perform = do
      Right end <- action | Left err => failE err
      ok (Element end Returned)

liveLeaves : Leaves Term
liveLeaves = MkLeaves (\tm => pure (ownScope tm)) (\tm => pure (resultHead tm))

data LoweredTree : (0 w : CheckedWorld) -> {0 vs : Scope} -> LocalEnv vs ->
                   LowerTarget -> CaseTree vs -> FnBuilder -> RegionEnd -> Type where
  RanTree : {0 cb : LowerCallbacks w} -> {0 fc : FC} ->
            {0 c : Ref Ctxt Defs} -> {0 s : Ref Syn SyntaxInfo} -> {0 ls : Ref LSt (LowerState w)} ->
            (0 done : (Front.Worker.receive (lowerTree cb fc Front.Worker.liveLeaves env tree tgt b {c} {s} {ls})).fst end) ->
            LoweredTree w env tgt tree b end

data LoweredTerm : (0 w : CheckedWorld) -> {0 vs : Scope} -> LocalEnv vs ->
                   LowerTarget -> Term vs -> FnBuilder -> RegionEnd -> Type where
  RanTail : {0 cb : LowerCallbacks w} -> {0 fc : FC} ->
            {0 c : Ref Ctxt Defs} -> {0 s : Ref Syn SyntaxInfo} -> {0 ls : Ref LSt (LowerState w)} ->
            (0 done : (Front.Worker.receive (lowerTail cb fc env tm tgt b {c} {s} {ls})).fst end) ->
            LoweredTerm w env tgt tm b end

runTail : {0 w : CheckedWorld} -> {0 vs : Scope} ->
          LowerCallbacks w -> FC -> (env : LocalEnv vs) -> (tm : Term vs) -> (tgt : LowerTarget) -> (b : FnBuilder) ->
          LowerM {world = w} (Subset RegionEnd (LoweredTerm w env tgt tm b))
runTail cb fc env tm tgt b {c} {s} {ls} =
  bindL (receive (lowerTail cb fc env tm tgt b)).snd $ \(Element end prf) =>
    ok (Element end (RanTail {cb} {fc} {c} {s} {ls} prf))

workerEnv : (args : Scope) -> List LocalVal -> Maybe (LocalEnv args)
workerEnv args vals = map (\e => Builtin.replace {p = LocalEnv} (appendNilRightNeutral args) e)
                          (prependLocalsExact args vals LNil)

-- Single unified worker derivation tying declaration, `SpecializedRef`,
-- `TreeOf`, `ProjectedTree`, `ActionMode`, `bindFormals`,
-- `prependLocalsExact`, `LoweredTree`, and `finishRoot` to `b`.
export
data Specialized : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> Declaration w gd -> Bool -> BuiltBody -> Type where
  SpecializedWorker : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> {0 decl : Declaration w gd} ->
                      {0 b : BuiltBody} -> {0 execIO : Bool} -> {0 meta : PMDefInfo} ->
                      {0 rawRet : Ty} -> {0 original, pmArgs : Scope} -> {0 source : Body original} ->
                      {0 rawTree : CaseTree original} -> {0 projTree : CaseTree pmArgs} ->
                      {0 th : Thin pmArgs original} -> {0 bodyTgt : LowerTarget} ->
                      {0 binds : List ParamClass} -> {0 vals : List LocalVal} ->
                      {0 env : LocalEnv pmArgs} -> {0 end : RegionEnd} ->
                      (0 specRef : SpecializedRef w decl execIO binds (bodyInfo b)) ->
                      (0 pm : gd.definition = PMDef meta original source) ->
                      (0 raw : TreeOf source rawTree) ->
                      (0 proj : ProjectedTree th rawTree projTree) ->
                      (0 modeOk : ActionMode execIO rawRet bodyTgt) ->
                      (0 retMatch : targetTy bodyTgt = (bodyInfo b).retTy) ->
                      (0 paramMatch : runtimeParams binds = (bodyInfo b).paramTys) ->
                      (0 boundVals : bindFormals binds (Builtin.fst (initFnBuilder (bodyInfo b))) = Just vals) ->
                      (0 bound : Front.Worker.workerEnv pmArgs vals = Just env) ->
                      (0 treeOk : LoweredTree w env bodyTgt projTree (Builtin.snd (initFnBuilder (bodyInfo b))) end) ->
                      (0 sealed : finishRoot end = Right b) ->
                      Specialized decl execIO b

||| Exact applied body for one polymorphic member dispatch arm, tying `key`
||| to the actual applied term via sealed `LoweredTerm`.
data PolyApplied : (0 w : CheckedWorld) -> {0 vs : Scope} -> LocalEnv vs -> Term vs -> Ty ->
                   Either ClosedTerm (Ty, OwnershipMode) -> List UOpId ->
                   FnId -> FnBuilder -> RegionEnd -> Type where
  PolyAppStatic : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                  {0 bodyTm : Term vs} -> {0 retTy : Ty} -> {0 arg : ClosedTerm} ->
                  {0 fc : FC} -> {0 siteFnId : FnId} -> {0 b0 : FnBuilder} -> {0 end : RegionEnd} ->
                  (0 bodyOk : LoweredTerm w env (TargetReturn retTy) (App fc bodyTm (weakenClosed env arg)) b0 end) ->
                  (0 sameFn : builderFnId b0 = siteFnId) ->
                  PolyApplied w env bodyTm retTy (Left arg) [] siteFnId b0 end
  PolyAppRt     : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                  {0 bodyTm : Term vs} -> {0 retTy, dom : Ty} -> {0 mode : OwnershipMode} ->
                  {0 u : UOpId} -> {0 nm : Name} -> {0 fc : FC} ->
                  {0 siteFnId : FnId} -> {0 b0 : FnBuilder} -> {0 end : RegionEnd} ->
                  (0 bodyOk : LoweredTerm w (LCons {x = nm} (VRuntime u dom) env) (TargetReturn retTy)
                                           (App fc (weaken bodyTm) (Local fc Nothing 0 First)) b0 end) ->
                  (0 argTy : tyOfNode b0 u = Just dom) ->
                  (0 sameFn : builderFnId b0 = siteFnId) ->
                  PolyApplied w env bodyTm retTy (Right (dom, mode)) [u] siteFnId b0 end

||| Exact per-member polymorphic dispatch arm indexed by `polySid`, `key`,
||| `retTy`, `pUid`, `rtUids`, and the exact `PolyMember`.
data PolyArm : (0 w : CheckedWorld) -> Nat -> Either ClosedTerm (Ty, OwnershipMode) -> Ty ->
               UOpId -> List UOpId -> PolyMember ->
               FnBuilder -> FnBuilder -> (Integer, RegionId) -> Type where
  PolyArmDerived : {0 w : CheckedWorld} -> {0 polySid : Nat} ->
                   {0 key : Either ClosedTerm (Ty, OwnershipMode)} -> {0 retTy : Ty} ->
                   {0 pUid : UOpId} -> {0 rtUids : List UOpId} -> {0 m : PolyMember} ->
                   {0 b, b1, b2 : FnBuilder} -> {0 armKey : Integer} -> {0 rgnId : RegionId} ->
                   {0 armEnd : RegionEnd} -> {0 capVals : List (UOpId, Ty)} ->
                   {0 ws : Scope} -> {0 capEnv : LocalEnv ws} -> {0 bodyTm : Term ws} -> {0 wArgs : List (Term ws)} ->
                   (0 inPoly : m.pmCtor.ctorSum = polySid) ->
                   (0 live : m.pmCtor.isImpossible = False) ->
                   (0 keyEq : cast m.pmCtor.ctorId = armKey) ->
                   (0 fields : emitFields (fcToLoc (pmFc m)) m.pmCtor pUid (enterArm b) = Right (capVals, b1)) ->
                   (0 peeled : PeeledCaps LNil m.pmCapTm capVals [] (MkPeeled ws capEnv bodyTm wArgs)) ->
                   (0 sameFn : builderFnId b1 = builderFnId b) ->
                   (0 sameRgn : ArmParents b1 b) ->
                   (0 applied : PolyApplied w capEnv bodyTm retTy key rtUids (builderFnId b) b1 armEnd) ->
                   (0 closed : finishSubRegion armEnd = Right (rgnId, b2)) ->
                   PolyArm w polySid key retTy pUid rtUids m b b2 (armKey, rgnId)

data TwoCtorBranchArm : (0 w : CheckedWorld) -> (0 loc : Loc) -> (0 scrutP : UOpId) ->
                        (0 innerTy : Ty) -> (0 bIn : FnBuilder) -> (0 end : RegionEnd) -> Type where
  ArmDirect : {0 vs : Scope} -> {0 env : LocalEnv vs} -> {0 tm : Term vs} ->
              (0 arm : LoweredTerm w env (TargetIOReturn innerTy) tm bIn end) ->
              TwoCtorBranchArm w loc scrutP innerTy bIn end
  ArmField  : {0 vs : Scope} -> {0 env : LocalEnv vs} -> {0 x : Name} ->
              {0 ci : CtorInfo} -> {0 fTy : Ty} -> {0 fUid : UOpId} -> {0 b1 : FnBuilder} ->
              {0 tm : Term (x :: vs)} ->
              (0 fieldOk : emitField loc ci 0 scrutP bIn = Right (fUid, b1)) ->
              (0 arm : LoweredTerm w (LCons {x} (VRuntime fUid fTy) env) (TargetIOReturn innerTy) tm b1 end) ->
              TwoCtorBranchArm w loc scrutP innerTy bIn end

export
data Accounted : (0 w : CheckedWorld) -> (b : BuiltBody) -> Type where
  Worker               : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> {0 execIO : Bool} -> {0 b : BuiltBody} ->
                         {0 decl : Declaration w gd} -> (0 source : Specialized decl execIO b) -> Accounted w b
  Support : (0 source : SupportBody w b) -> Accounted w b
  DerivedPoly          : {0 w : CheckedWorld} -> {0 b : BuiltBody} -> {0 loc : Loc} ->
                         {0 mems : List PolyMember} -> {0 rtUids : List UOpId} ->
                         {0 polyUid, tagU : UOpId} -> {0 b0, b1, bDef0, bEnd : FnBuilder} ->
                         {0 arms : List (Integer, RegionId)} -> {0 defArm : RegionId} ->
                         (0 polySid : Nat) ->
                         (0 key : Either ClosedTerm (Ty, OwnershipMode)) ->
                         (0 paramOk : (bodyInfo b).paramTys = polyParamTys polySid key) ->
                         (0 init : initFnBuilder (bodyInfo b) = (polyUid :: rtUids, b0)) ->
                         (0 tagged : emitTag loc polyUid b0 = Right (tagU, b1)) ->
                         (0 armsOk : ArmSpine (PolyArm w polySid key (bodyInfo b).retTy polyUid rtUids) mems b1 bDef0 arms) ->
                         (0 defOk : finishSubRegion (CrashAt CrashPremiseFalse loc, enterArm bDef0) = Right (defArm, bEnd)) ->
                         (0 sealed : finishRoot (BranchOn tagU arms defArm, bEnd) = Right b) ->
                         Accounted w b
  DerivedBranchBool    : {0 w : CheckedWorld} -> {0 b : BuiltBody} -> {0 vs : Scope} ->
                         {0 env : LocalEnv vs} -> {0 innerTy : Ty} -> {0 tTm, fTm : Term vs} ->
                         {0 condU : UOpId} -> {0 capParams : List UOpId} -> {0 b0, b1, b2 : FnBuilder} ->
                         {0 tEnd, fEnd : RegionEnd} -> {0 tArm, fArm : RegionId} ->
                         (0 init : initFnBuilder (bodyInfo b) = (condU :: capParams, b0)) ->
                         (0 tOk : LoweredTerm w env (TargetIOReturn innerTy) tTm (enterArm b0) tEnd) ->
                         (0 tClosed : finishSubRegion tEnd = Right (tArm, b1)) ->
                         (0 fOk : LoweredTerm w env (TargetIOReturn innerTy) fTm (enterArm b1) fEnd) ->
                         (0 fClosed : finishSubRegion fEnd = Right (fArm, b2)) ->
                         (0 sealed : finishRoot (BranchOn condU [(1, tArm)] fArm, b2) = Right b) ->
                         Accounted w b
  DerivedBranchTwoCtor : {0 w : CheckedWorld} -> {0 b : BuiltBody} -> {0 loc : Loc} ->
                         {0 innerTy : Ty} ->
                         {0 scrutP, tagU : UOpId} -> {0 capParams : List UOpId} -> {0 b0, b1, b2, b3 : FnBuilder} ->
                         {0 aEnd, bEnd : RegionEnd} -> {0 arm0, arm1 : RegionId} ->
                         (0 init : initFnBuilder (bodyInfo b) = (scrutP :: capParams, b0)) ->
                         (0 tagged : emitTag loc scrutP b0 = Right (tagU, b1)) ->
                         (0 aOk : TwoCtorBranchArm w loc scrutP innerTy (enterArm b1) aEnd) ->
                         (0 aClosed : finishSubRegion aEnd = Right (arm0, b2)) ->
                         (0 bOk : TwoCtorBranchArm w loc scrutP innerTy (enterArm b2) bEnd) ->
                         (0 bClosed : finishSubRegion bEnd = Right (arm1, b3)) ->
                         (0 sealed : finishRoot (BranchOn tagU [(0, arm0)] arm1, b3) = Right b) ->
                         Accounted w b

-- Non-termination is divergence, never a missing-clause crash. Only library
-- definitions that are non-covering, escape-hatched, or in stdlib modules
-- whose bodies emit runtime guards, exits, memo forces, or premise crashes
-- need per-callsite specialization for caller location attribution.
isCoveringDef : GlobalDef -> Bool
isCoveringDef gdef = case gdef.totality.isCovering of
  IsCovering => not gdef.isEscapeHatch
  _          => False

isCrashCapableLib : Name -> GlobalDef -> Bool
isCrashCapableLib fullN gdef =
  not (isCoveringDef gdef) || case (reverse (nameNS fullN), splitLeaf fullN) of
    ([a], Just (_, leaf)) =>
      (a == known KBuiltin && leaf.text == "force")
      || (a.text == "System" && (leaf.text == "exitWith" || leaf.text == "exitFailure" || leaf.text == "die"))
    (a :: b :: rest, _) => case (a.text, b.text, rest) of
      ("Prelude", "Num", _) => True
      ("Prelude", "Uninhabited", _) => True
      ("Data", "Buffer", _) => True
      ("Data", "Vect", _) => True
      ("Array", "Core", _) => True
      ("Array", "LArray", _) => True
      ("Control", "Monad", c :: _) => c.text == "Identity"
      _ => False
    _ => False

isPrimEqTy : Ty -> Bool
isPrimEqTy (TInt _ _) = True; isPrimEqTy (TFin _) = True; isPrimEqTy TF64 = True
isPrimEqTy TChar = True;      isPrimEqTy TStr = True;     isPrimEqTy TBig = True
isPrimEqTy TBool = True
isPrimEqTy _ = False

rejectSpec : {0 world : CheckedWorld} -> SpecKey -> FrontErr -> LowerM {world} a
rejectSpec key err = do
  update LSt { instances $= putSpec key (SpecRejected err) }
  failE err

-- The key contains closed, normalized data. Report the call before
-- substitution so the recursive change remains visible to the caller.
describeGrowth : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> {auto s : Ref Syn SyntaxInfo} ->
                 Name -> List (Name, ParamStep) -> LocalEnv vs -> List (Term vs) ->
                 Nat -> (StaticArg, Nat) -> (StaticArg, Nat) -> Core String
describeGrowth nm steps env args slot (prev, oldSize) (next, newSize) = do
  st <- get LSt
  let params = st.activeFn.curFnNames
      inner = minus (envSize env).size st.activeFn.curFnArity
      localName : Nat -> LocalVal -> ClosedTerm
      localName i _ =
        let name = if i < inner then Nothing else getAt (minus i inner) params
        in Ref EmptyFC Bound (fromMaybe (UN Underscore) name)
      start = "repeated specialization growth in " ++ show nm ++ ", slot " ++ show (Prelude.S slot)
           ++ " grew from " ++ show oldSize ++ " to " ++ show newSize ++ " key nodes"
  let Just (param, arg) = specializationArg slot steps args | _ => pure start
  term <- case closeUnderEnv localName env arg of
    t@(Meta {}) => normaliseHead t
    t => toFullNames t
  pure (start ++ ". The call passes " ++ show param ++ " as " ++ show term ++ rankChange prev next)
  where
    rankChange : StaticArg -> StaticArg -> String
    rankChange (SAStatic x) (SAStatic y) = case (shapeRank x, shapeRank y) of
      (Just a, Just b) => ", growing it by " ++ show (minus b a) ++ " each round"
      _ => ""
    rankChange _ _ = ""

-- Recursive calls can use the reserved signature. The entry must finish
-- its own body and keeps it out of the replaceable dispatcher table.
export
data Bds : Type where

public export
data Specialization : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
                      (0 owner : Declaration world gd) -> (0 execIO : Bool) -> Type -> Type where
  Signature : Specialization owner execIO FnInfo
  RootBody  : Specialization owner execIO (Subset BuiltBody (Specialized owner execIO))

export
0 workerReceipt : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> {0 decl : Declaration w gd} ->
                  (0 source : Specialized decl io b) -> Accounted w b
workerReceipt = Worker

export
0 supportReceipt : (0 source : SupportBody w b) -> Accounted w b
supportReceipt = Support

-- A thunk worker runs only a registered, owned unit action. Ordinary
-- closures retain their normal worker and cannot acquire an IO receipt.
workerTarget : FC -> (io : Bool) -> (raw : Ty) ->
               LowerM (Maybe (Subset LowerTarget (ActionMode io raw)))
workerTarget _ False raw = ok (Just (Element (TargetReturn raw) ValueMode))
workerTarget fc True (TClosure cid) =
  bindL (requireClosHandle fc cid) $ \h =>
    case decEq h.closId cid of
      No _ => failE (ErrInternal (show fc) Misfit)
      Yes same => case decEqClosBinder h.closBinder (RuntimeBinder TUnit Owned) of
        No _ => ok Nothing
        Yes unit => ok (Just (Element (TargetIOReturn h.retTy)
          (replace {p = \i => ActionMode True (TClosure i) (TargetIOReturn h.retTy)} same (ExecIOMode h unit))))
workerTarget _ True _ = ok Nothing

present : (x : Maybe a) -> Maybe (Subset a (\v => x = Just v))
present Nothing = Nothing
present (Just v) = Just (Element v Refl)

initial : (info : FnInfo) -> Subset (List UOpId, FnBuilder) (\p => initFnBuilder info = p)
initial info = Element (initFnBuilder info) Refl

-- The reservation, lexical scope, projected definition and closed body
-- belong to this one worker. No second pass reconstructs its signature.
buildWorker : {0 world : CheckedWorld} -> {0 gd : GlobalDef} -> {0 io : Bool} ->
              {0 original : Scope} -> {0 source : Body original} -> {0 meta : PMDefInfo} ->
              {0 raw : Ty} -> (owner : Declaration world gd) ->
              (0 exact : gd.definition = PMDef meta original source) ->
              LowerCallbacks world -> FC -> (tgt : LowerTarget) -> (0 mode : ActionMode io raw tgt) ->
              (body : ProjectedBody source) -> ReservedWorker owner io body.pClasses (targetTy tgt) ->
              LowerM {world} (Subset BuiltBody (Specialized owner io))
buildWorker owner exact cb fc tgt mode (MkProjectedBody args th tree proj _ ps rawOk projOk) (Element info reserved) {c} {s} {ls} = do
  let Element init ready = initial info
  Just (Element vals valuesOk) <- pure (present (bindFormals ps (Builtin.fst init)))
    | Nothing => failE (refuse RefType fc "runtime arguments do not match the specialized parameters"
                          "check the number and types of captured arguments")
  Just (Element env bound) <- pure (present (workerEnv args vals))
    | Nothing => failE (refuse RefType fc "pattern arguments do not match the specialized signature"
                          "check the function's declared arity")
  bindL (receive (lowerTree cb fc liveLeaves env proj tgt (Builtin.snd init))).snd $ \(Element end treeOk) =>
    bindL (finishRootProofM end) $ \(Element fg sealed) =>
      case decEqFnInfo (bodyInfo fg) info of
        No _ => failE (ErrInternal info.mangledName Misfit)
        Yes infoEq => ok (Element fg
          (SpecializedWorker {binds = ps} {env} {end} {vals} {b = fg} {bodyTgt = tgt}
            (rewrite infoEq in Builtin.fst reserved) exact rawOk projOk mode
            (rewrite infoEq in sym (Builtin.fst (Builtin.snd reserved)))
            (rewrite infoEq in sym (Builtin.snd (Builtin.snd reserved)))
            (rewrite infoEq in rewrite ready in valuesOk) bound
            (rewrite infoEq in rewrite ready in RanTree {env} {b = Builtin.snd init} {cb} {fc} {c} {s} {ls} treeOk) sealed))

record CertifiedBranchEnd (0 world : CheckedWorld) (0 fnInfo : FnInfo) where
  constructor MkBranchEnd
  branchEnd : RegionEnd
  0 branchAcc : (body : BuiltBody) -> (0 _ : bodyInfo body = fnInfo) ->
                (0 _ : finishRoot branchEnd = Right body) -> Accounted world body

emitTwoCtorSwitchCertified : {0 world : CheckedWorld} -> LowerCallbacks world -> FC ->
                             Maybe (CtorInfo, Ty) -> CtorInfo -> Ty ->
                             Term vars -> Term vars -> (fnInfo : FnInfo) ->
                             (scrutP : UOpId) -> (capParams : List UOpId) -> (b0 : FnBuilder) ->
                             (0 initEq : initFnBuilder fnInfo = (scrutP :: capParams, b0)) ->
                             LocalEnv vars -> (innerTy : Ty) ->
                             LowerM {world} (CertifiedBranchEnd world fnInfo)
emitTwoCtorSwitchCertified cb fc mLeft c1 ty1 arm0Tm arm1Tm fnInfo scrutP capParams b0 initEq lenv innerTy =
  let loc = fcToLoc fc
      runArm0 : (bIn : FnBuilder) -> Core (Either FrontErr (aEnd : RegionEnd ** TwoCtorBranchArm world loc scrutP innerTy bIn aEnd))
      runArm0 bIn = case mLeft of
        Nothing =>
          bindL (runTail cb fc lenv arm0Tm (TargetIOReturn innerTy) bIn) $ \(Element aEnd aOk) =>
            ok (aEnd ** ArmDirect aOk)
        Just (c0, t0) =>
          case checkE (emitField loc c0 0 scrutP bIn) of
            Left err => failE err
            Right (Element (fUid, bb) fieldOk) =>
              bindL (runTail cb fc (LCons {x = MN (known Kx) 0} (VRuntime fUid t0) lenv)
                       (App fc (weaken arm0Tm) (Local fc Nothing 0 First)) (TargetIOReturn innerTy) bb) $ \(Element aEnd aOk) =>
                ok (aEnd ** ArmField fieldOk aOk)
      runArm1 : (bIn : FnBuilder) -> Core (Either FrontErr (bEnd : RegionEnd ** TwoCtorBranchArm world loc scrutP innerTy bIn bEnd))
      runArm1 bIn =
        case checkE (emitField loc c1 0 scrutP bIn) of
          Left err => failE err
          Right (Element (fUid, bb) fieldOk) =>
            bindL (runTail cb fc (LCons {x = MN (known Kx) 0} (VRuntime fUid ty1) lenv)
                     (App fc (weaken arm1Tm) (Local fc Nothing 0 First)) (TargetIOReturn innerTy) bb) $ \(Element bEnd bOk) =>
              ok (bEnd ** ArmField fieldOk bOk)
  in case checkE (emitTag loc scrutP b0) of
       Left err => failE err
       Right (Element (tagUid, b1) tagged) =>
         bindL (runArm0 (enterArm b1)) $ \(aEnd ** aArm) =>
         case checkE (finishSubRegion aEnd) of
           Left err => failE (ErrInternal (builderFnName (snd aEnd)) (Misbuilt (show err)))
           Right (Element (arm0, b2) aClosed) =>
             bindL (runArm1 (enterArm b2)) $ \(bEnd ** bArm) =>
             case checkE (finishSubRegion bEnd) of
               Left err => failE (ErrInternal (builderFnName (snd bEnd)) (Misbuilt (show err)))
               Right (Element (arm1, b3) bClosed) =>
                 ok (MkBranchEnd (BranchOn tagUid [(0, arm0)] arm1, b3)
                     (\body, infoEq, sealed =>
                       DerivedBranchTwoCtor (rewrite infoEq in initEq) tagged aArm aClosed bArm bClosed sealed))

||| Emit a function for a non-tail `ifThenElse`, `either` or `maybe` action,
||| so it lowers by `OpSwitch` with no closure and one continuation.
emitExecBranchHelper : {0 world : CheckedWorld} -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) -> FC -> LocalEnv vars -> NatSet -> UOpId -> Ty -> Ty ->
                       ((fnInfo : FnInfo) -> (scrutP : UOpId) -> (capParams : List UOpId) ->
                        (bInit : FnBuilder) -> (0 initEq : initFnBuilder fnInfo = (scrutP :: capParams, bInit)) ->
                        LocalEnv vars ->
                        Core (Either FrontErr (CertifiedBranchEnd world fnInfo))) ->
                       FnBuilder -> LowerM {world} (UOpId, FnBuilder)
emitExecBranchHelper bds fc lenv freeSet scrutUid scrutTy innerTy buildBranch b0 = do
  let (captured, install) = prepareCaptures freeSet lenv
  fnInfo <- newFn "__io_br" ((scrutTy, Owned) :: map (\(_, ty) => (ty, Owned)) captured) innerTy
  go fnInfo captured install (initFnBuilder fnInfo) Refl
  where
    go : (fnInfo : FnInfo) -> (captured : List (UOpId, Ty)) ->
         (install : List UOpId -> Maybe (LocalEnv vars)) ->
         (init : (List UOpId, FnBuilder)) -> (0 initEq : initFnBuilder fnInfo = init) ->
         Core (Either FrontErr (UOpId, FnBuilder))
    go fnInfo captured install ((scrutP :: capParams), hb0) initEq =
      bindL (openCaptures hb0 (install capParams)) $ \inner =>
      bindL (buildBranch fnInfo scrutP capParams hb0 initEq inner) $ \(MkBranchEnd end mkAcc) =>
      bindL (finishRootProofM end) $ \(Element body sealed) =>
        case decEqFnInfo (bodyInfo body) fnInfo of
          No _ => failE (ErrInternal fnInfo.mangledName Misfit)
          Yes infoEq => do
            let 0 acc = mkAcc body infoEq sealed
            update Bds (SortedMap.insert (bodyGraph body).fnId (Element body acc))
            pure (emitCall (fcToLoc fc) fnInfo (scrutUid :: map fst captured) b0)
    go fnInfo _ _ _ _ = failE (ErrInternal fnInfo.mangledName Misfit)

buildBranch : {0 world : CheckedWorld} -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
              LowerCallbacks world -> FC -> LocalEnv vars -> UOpId -> BranchShape -> Ty ->
              Term vars -> Term vars -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
buildBranch bds cb fc lenv u shape innerTy a b b1 = do
  sa <- prepareStatic lenv a
  sb <- prepareStatic lenv b
  let scrutTy = case shape of BooleanChoice => TBool; TaggedChoice sid _ _ _ => TSum sid
  emitExecBranchHelper bds fc lenv (NatSet.union (freeIndicesSet 0 sa) (freeIndicesSet 0 sb)) u scrutTy innerTy
    (\fnInfo, p, capParams, hb0, initEq, hEnv => case shape of
      TaggedChoice _ left ci ty =>
        emitTwoCtorSwitchCertified cb fc left ci ty sa sb fnInfo p capParams hb0 initEq hEnv innerTy
      BooleanChoice =>
        bindL (runTail cb fc hEnv sa (TargetIOReturn innerTy) (enterArm hb0)) $ \(Element tEnd tOk) =>
        case checkE (finishSubRegion tEnd) of
          Left err => failE (ErrInternal (builderFnName (snd tEnd)) (Misbuilt (show err)))
          Right (Element (tArm, hb1) tClosed) =>
            bindL (runTail cb fc hEnv sb (TargetIOReturn innerTy) (enterArm hb1)) $ \(Element fEnd fOk) =>
            case checkE (finishSubRegion fEnd) of
              Left err => failE (ErrInternal (builderFnName (snd fEnd)) (Misbuilt (show err)))
              Right (Element (fArm, hb2) fClosed) =>
                ok (MkBranchEnd (BranchOn p [(1, tArm)] fArm, hb2)
                      (\body, infoEq, sealed =>
                        DerivedBranchBool (rewrite infoEq in initEq) tOk tClosed fOk fClosed sealed))) b1

mutual
  rwHooks : (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
            Ref RW RewriteSession -> RewriteHooks world
  rwHooks world bds rw = MkRewriteHooks
    (\fc, fn, erasedSArgs => do
      Just params <- expandErasedStaticArgs fn erasedSArgs
        | Nothing => ok Nothing
      map Just <$> ensureFnMode world bds rw False fc fn (Just params) LNil [])
    (\fc, cn, wantTy => case wantTy of
      TSum sid => do
        st <- get LSt
        case lookupSumInfoReg sid st.sumReg of
          Nothing => ok Nothing
          Just sinfo => bindL (resolveSumCtor fc sinfo cn) $ \case
            Just (ci, _, _) => ok (if ci.isImpossible then Nothing else Just ci)
            Nothing => ok Nothing
      _ => ok Nothing)

  cbs : (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
        Ref RW RewriteSession -> LowerCallbacks world
  -- Partial applications evaluate their supplied arguments eagerly. Request
  -- the recursive callbacks only when a lowering operation actually runs.
  cbs world bds rw = MkCallbacks
    (\fc, f => ensureFnMode world bds rw False fc (declarationName f.origin) . Just)
    (\fc, f => ensureFnMode world bds rw True fc (declarationName f.origin) . Just)
    (\fc, env, tm, ty, b => lowerExpr (cbs world bds rw) fc env tm ty b)
    (\fc, env, tm, tgt, b => lowerTail (cbs world bds rw) fc env tm tgt b)
    (\fc, env, tm, ty, b => lowerExecIO (cbs world bds rw) fc env tm ty b)
    (\fc, env, u, shape, ty, a, b, start => buildBranch bds (cbs world bds rw) fc env u shape ty a b start)
    (\fc, env, fn, args, cid, b => lowerInlineIOValue (cbs world bds rw) fc env fn args cid b)
    (\fc, fn, callArgs, sArgs, lenv, rtUids, expTy, b =>
       runSessionRewrite ExprPos rw (rwHooks world bds rw) fc fn callArgs sArgs lenv rtUids expTy b)
    (\fc, fn, callArgs, sArgs, lenv, rtUids, expTy, b =>
       runSessionRewrite TailPos rw (rwHooks world bds rw) fc fn callArgs sArgs lenv rtUids expTy b)
    (\u, fn, callArgs, sArgs, lenv, rtUids, retTy, b =>
       recordSessionCall rw u fn callArgs sArgs lenv rtUids retTy b)
    (\u, cn, args, lenv, rtUids, retTy, b =>
       recordSessionCon rw u cn args lenv rtUids retTy b)
    (\u, c, ty, b => recordSessionConst rw u c ty b)

  ensureFnMode : {0 vs : Scope} -> (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
                 Ref RW RewriteSession -> Bool -> FC -> Name -> Maybe Params -> LocalEnv vs -> List (Term vs) -> LowerM {world} FnInfo
  ensureFnMode world bds rw execIO fc fullN params lenv args = do
    Just (gdef ** owner) <- resolveDeclaration world fullN
      | Nothing => failE (refuse RefUnsupported fc ("undefined function " ++ show fullN)
                            "ensure all referenced definitions are imported")
    specialize world bds rw execIO gdef owner Signature fc params lenv args

  export
  specialize : {0 vs : Scope} -> (world : CheckedWorld) ->
               Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
               Ref RW RewriteSession -> (execIO : Bool) -> (gdef : GlobalDef) ->
               (owner : Declaration world gdef) -> Specialization owner execIO result ->
               FC -> Maybe Params -> LocalEnv vs -> List (Term vs) -> LowerM {world} result
  specialize world bds rw execIO gdef owner need fc params lenv args = do
    let staticArgs = maybe [] (mapMaybe (stepKey . snd) . (.steps)) params
        inputs = map (\a => (a, operand a)) staticArgs
    (origin, key, mHit, curStack) <- do
      st <- get LSt
      let raw = sourceAt st fc gdef
          siteFc = if isCrashCapableLib fullN gdef then raw.crashFc else Nothing
          site = map (\u => let MkLoc file line col = fcToLoc u in (file, line, col)) siteFc
          effOrigin = { crashFc := siteFc } raw
          k = (fullN, execIO, site, map snd inputs)
      pure (effOrigin, k, lookupSpec k st.instances, st.specStack)
    case (need, mHit) of
      (Signature, Just (SpecResolved info)) => ok info
      (Signature, Just (SpecPending info)) => ok info
      (_, Just (SpecRejected err)) => failE err
      (RootBody, Just _) => failE (ErrInternal (show fullN) Misfit)
      (_, Nothing) => pastWritten (bimap fst (map (map growthDepth) . (>>= head') . NameMap.lookup fullN)) fullN (\most => enterSpecialization most fullN inputs curStack) >>= \case
        Left (slot, prev, next) => do
          msg <- describeGrowth fullN (maybe [] (.steps) params) lenv args slot prev next
          rejectSpec key (refuse RefPolymorphism (fromMaybe fc origin.diagFc) msg
                            "keep recursive type arguments stable and pass changing state as runtime data")
        Right active => lowerDef active origin key curStack gdef.definition Refl
    where
      fullN : Name
      fullN = declarationName owner

      lowerDef : SpecStack -> CallOrigin -> SpecKey -> SpecStack -> (def : Def) -> (0 exactDef : gdef.definition = def) ->
                 Core (Either FrontErr result)
      lowerDef active origin key curStack (PMDef meta original source) exactDef =
            bindL (maybe (toFullNames gdef.type >>= \ty => entryClasses fc (length original) (begin ty)) (\p => map (map (, p.result)) (paramClasses fc p.steps)) params) $ \(ps, retTyTerm) =>
              bindL (projectBody fc original gdef.type source ps) $ \body =>
              bindL (lowerTypeTerm fc retTyTerm) $ \rawRetTy =>
              bindL (workerTarget fc execIO rawRetTy) $ \selection => do
              Just (Element tgt mode) <- pure selection
                | Nothing => case need of
                    RootBody => failE (ErrInternal (show (declarationName owner)) Misfit)
                    Signature => specialize world bds rw False gdef owner Signature fc params lenv args
              let rtParams = runtimeParams body.pClasses
                  badFromEq = isFromEqEscape fullN
                              && case rtParams of ((t0, _) :: _) => not (isPrimEqTy t0); [] => False
              if badFromEq
                then rejectSpec key (refuse RefEscapeHatch (fromMaybe fc origin.diagFc)
                       "Decidable.Equality.FromEq reaches Builtin.believe_me on a non-primitive type"
                       "define DecEq by pattern matching instead of FromEq")
                else do
                  let current = functionScope fullN gdef origin body.fnTy (length body.pmArgs)
                  st1 <- get LSt
                  let (key, seen) = sharedKey key st1.operandMap
                  reserved <- reserveWorkerM owner execIO body.pClasses (targetTy tgt)
                  let info = reserved.fst
                  when (st1.traceLower && mod (cast {to = Int} info.fnId.ordinal) 1000 == 0) $
                    coreLift (ignore $ fPutStrLn stderr ("[trace] fn#" ++ show info.fnId ++ " sums=" ++ show (registryNextSum st1.sumReg) ++ " " ++ show fullN))
                  update LSt { operandMap := seen, instances $= putSpec key (SpecPending info)
                             , specStack := active, activeFn := current }
                  let bodyFc = if gdef.location == EmptyFC then fc else gdef.location
                  res <- buildWorker owner exactDef (cbs world bds rw) bodyFc tgt mode body reserved
                  st2 <- get LSt
                  put LSt ({ specStack := curStack, activeFn := st1.activeFn } st2)
                  case res of
                    Left err => do
                      when st2.traceLower $
                        coreLift (ignore $ fPutStrLn stderr ("[trace] while lowering " ++ info.mangledName ++
                          " parameters=" ++ show body.pmArgs ++ " runtime=" ++ show rtParams ++ " at " ++ show fc))
                      rejectSpec key err
                    Right (Element fg sourceOk) => do
                      let keep = st2.actionFlows
                          add = \step => SortedMap.insert info.fnId step keep
                      flows <- case inspectAction keep st2.closTable (bodyGraph fg) of
                                 Nothing => pure keep
                                 Just RunThen => pure (if !(sequenceInputs gdef.type ps) then add RunThen else keep)
                                 Just step => pure (add step)
                      update LSt { instances $= putSpec key (SpecResolved info), actionFlows := flows }
                      case need of
                        Signature => do
                          update Bds (SortedMap.insert (bodyGraph fg).fnId (Element fg (Worker sourceOk)))
                          ok info
                        RootBody => ok (Element fg sourceOk)
      lowerDef _ _ key _ (ForeignDef _ _) _ = rejectSpec key (refuse RefForeign fc ("foreign declaration " ++ show fullN ++ " is forbidden")
                              "foreign C/Scheme declarations are not supported; use pure Idris or supported runtime primitives")
      lowerDef _ _ key _ (ExternDef _) _ = rejectSpec key (refuse RefForeign fc ("extern declaration " ++ show fullN ++ " is forbidden")
                              "external host declarations are not supported")
      lowerDef _ _ key _ (Hole {}) _ = rejectSpec key (refuse RefElaboration fc ("unsolved hole " ++ show fullN)
                              "fill all program holes before compilation")
      lowerDef _ _ key _ _ _ = rejectSpec key (refuse RefUnsupported fc ("cannot compile non-function definition " ++ show fullN)
                              "ensure called definitions have executable pattern-matching bodies")

  lowerPolySite : (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
                  Ref RW RewriteSession -> ApplyKey -> PolyApplySite -> List PolyMember -> LowerM {world} ()
  lowerPolySite world bds rw key site mems =
    let info = site.function
        polySid = site.paPolySid
        paArg = site.paArgument
        paFc = site.paFc
    in case decEqParams info.paramTys (polyParamTys polySid paArg) of
      No _ => failE (ErrInternal info.mangledName Misfit)
      Yes paramOk => initPoly info polySid paArg paFc paramOk (initFnBuilder info) Refl
    where
      invokeArg : {0 ws : Scope} -> (m : PolyMember) -> (info : FnInfo) -> (b, ba1 : FnBuilder) ->
                  (capEnv : LocalEnv ws) -> (bodyTm : Term ws) ->
                  (0 sameFn : builderFnId ba1 = builderFnId b) ->
                  (paArg : Either ClosedTerm (Ty, OwnershipMode)) -> (rtUids : List UOpId) ->
                  Core (Either FrontErr (armEnd : RegionEnd ** PolyApplied world capEnv bodyTm info.retTy paArg rtUids (builderFnId b) ba1 armEnd))
      invokeArg m info b ba1 capEnv bodyTm sameFn (Left arg) [] =
        bindL (runTail (cbs world bds rw) m.pmFc capEnv (App m.pmFc bodyTm (weakenClosed capEnv arg)) (TargetReturn info.retTy) ba1) $ \(Element armEnd bodyOk) =>
          ok (armEnd ** PolyAppStatic bodyOk sameFn)
      invokeArg m info b ba1 capEnv bodyTm sameFn (Right (ty, _)) [u] =
        case checkTyEq ba1 u ty of
          Nothing => failE (refuse RefType m.pmFc "polymorphic argument operand does not match its declared type"
                              "supply one operand matching the specialized parameter type")
          Just argTy =>
            bindL (runTail (cbs world bds rw) m.pmFc (LCons {x = MN (known Kx) 0} (VRuntime u ty) capEnv)
                     (App m.pmFc (weaken bodyTm) (Local m.pmFc Nothing 0 First)) (TargetReturn info.retTy) ba1) $ \(Element armEnd bodyOk) =>
              ok (armEnd ** PolyAppRt bodyOk argTy sameFn)
      invokeArg m _ _ _ _ _ _ _ _ =
        failE (refuse RefType m.pmFc "polymorphic call does not match its specialized signature"
                 "supply one operand for a runtime parameter")

      buildArms : (info : FnInfo) -> (polySid : Nat) -> (paArg : Either ClosedTerm (Ty, OwnershipMode)) ->
                  (polyUid : UOpId) -> (rtUids : List UOpId) ->
                  (ms : List PolyMember) -> (b : FnBuilder) ->
                  Core (Either FrontErr (res : (List (Integer, RegionId), FnBuilder) **
                    ArmSpine (PolyArm world polySid paArg info.retTy polyUid rtUids) ms b (Builtin.snd res) (Builtin.fst res)))
      buildArms _ _ _ _ _ [] b = ok (([], b) ** ArmsNil)
      buildArms info polySid paArg pUid rtUids (m :: ms) b =
        case decEq m.pmCtor.ctorSum polySid of
          No _ => failE (ErrInternal info.mangledName Misfit)
          Yes inPoly => case decEq m.pmCtor.isImpossible False of
            No _ => failE (ErrInternal info.mangledName Misfit)
            Yes live => case emitFieldsInArm (fcToLoc m.pmFc) m.pmCtor pUid b of
              Left err => failE err
              Right (Element (capVals, ba1) armPrf) =>
                let 0 fieldsEq = fst armPrf
                    0 sameFn   = fst (snd armPrf)
                    0 sameRgn  = snd (snd armPrf)
                in case peelCapLamsProof LNil m.pmCapTm capVals [] of
                  Nothing => failE (refuse RefType m.pmFc "polymorphic capture template does not match captured values"
                                      "preserve the lambda binders of the captured closure")
                  Just (MkPeeled _ capEnv bodyTm [] ** peeled) =>
                    bindL (invokeArg m info b ba1 capEnv bodyTm sameFn paArg rtUids) $ \(armEnd ** applied) =>
                      case checkE (finishSubRegion armEnd) of
                        Left err => failE (ErrInternal (builderFnName (snd armEnd)) (Misbuilt (show err)))
                        Right (Element (armR, ba3) closed) =>
                          bindL (buildArms info polySid paArg pUid rtUids ms ba3) $ \((rest, bFin) ** restOk) =>
                            ok (((cast m.pmCtor.ctorId, armR) :: rest, bFin) **
                                  ArmsCons (PolyArmDerived inPoly live Refl fieldsEq peeled sameFn sameRgn applied closed) restOk)
                  Just (_ ** _) => failE (ErrInternal info.mangledName Misfit)

      initPoly : (info : FnInfo) -> (polySid : Nat) -> (paArg : Either ClosedTerm (Ty, OwnershipMode)) -> (paFc : FC) ->
                 (0 paramOk : info.paramTys = polyParamTys polySid paArg) ->
                 (init : (List UOpId, FnBuilder)) -> (0 initEq : initFnBuilder info = init) ->
                 Core (Either FrontErr ())
      initPoly info polySid paArg paFc paramOk (polyUid :: rtUids, b0) initEq =
        case checkE (emitTag (fcToLoc paFc) polyUid b0) of
          Left err => failE err
          Right (Element (tagUid, b1) tagged) => do
            st0 <- get LSt
            put LSt ({ polySites $= insert key ({ paDischarged := length mems, paBuilt := True } site) } st0)
            bindL (buildArms info polySid paArg polyUid rtUids mems b1) $ \((arms, b2) ** armsOk) =>
              case checkE (finishSubRegion (CrashAt CrashPremiseFalse (fcToLoc paFc), enterArm b2)) of
                Left err => failE (ErrInternal (builderFnName b2) (Misbuilt (show err)))
                Right (Element (defArm, b3) defOk) =>
                  bindL (finishRootProofM (BranchOn tagUid arms defArm, b3)) $ \(Element fg sealed) =>
                    case decEqFnInfo (bodyInfo fg) info of
                      No _ => failE (ErrInternal info.mangledName Misfit)
                      Yes infoEq => do
                        let 0 acc : Accounted world fg
                            acc = DerivedPoly polySid paArg
                                                   (rewrite infoEq in paramOk) (rewrite infoEq in initEq)
                                                   tagged (rewrite infoEq in armsOk) defOk sealed
                        update Bds (SortedMap.insert (bodyGraph fg).fnId (Element fg acc))
                        ok ()
      initPoly info _ _ _ _ _ _ = failE (ErrInternal info.mangledName Misfit)

  export
  lowerPendingPolySites : (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
                          Ref RW RewriteSession -> LowerM {world} ()
  lowerPendingPolySites world bds rw = do
    st <- get LSt
    case popPolyKey (st.pendingPolyQueue, st.pendingPolySet) of
      Nothing => ok ()
      Just (key, (q', s')) => do
        put LSt ({ pendingPolyQueue := q', pendingPolySet := s', polyVisits $= Prelude.S } st)
        recorded <- get Bds
        case SortedMap.lookup key st.polySites of
          Nothing => lowerPendingPolySites world bds rw
          Just site =>
            let (cnt, mems) = polyMemberList site.paPolySid st.polyMems
            in if site.paDischarged == cnt && site.paBuilt && isJust (lookup site.function.fnId recorded)
                 then lowerPendingPolySites world bds rw
                 else do
                   update LSt { polySites $= insert key ({ paDischarged := cnt, paBuilt := True } site) }
                   bindL (lowerPolySite world bds rw key site mems) $ \() =>
                     lowerPendingPolySites world bds rw
