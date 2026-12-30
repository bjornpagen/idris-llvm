-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| CaseTree lowering: compile-time static dispatch, erased matches, Nat/IORes/IO
||| special cases, and runtime `OpSwitch` lowering.
module Front.Lower.Case

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Normalise
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Stored
import Data.DPair
import Core.TT.Term.Subst
import Core.Value
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Call
import Front.Lower.Env
import Front.Lower.Expr
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.Hooks.Strings
import Front.Lower.Refine
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Tail
import Front.Lower.Types
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
import System.File
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Switch
import UOp.Typed
import UOp.Types

%default total

public export total
cmpEqZero : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
cmpEqZero loc cmp32 b0 =
  let (z32, b1) = emitConst (CBits W32 Signed 0) b0 in emitPrimAlu loc AluEq TBool [cmp32, z32] b1

public export total
boolKey : Maybe KnownDataCon -> Maybe Integer
boolKey (Just DCFalse) = Just 0
boolKey (Just DCTrue)  = Just 1
boolKey _              = Nothing

public export total
constAltsOf : List (CaseAlt' t vs) -> List (Constant, CaseTree' t vs)
constAltsOf [] = []
constAltsOf (ConstCase c sc :: rs) = (c, sc) :: constAltsOf rs
constAltsOf (_ :: rs) = constAltsOf rs

total
isConAlt : CaseAlt' t vs -> Bool
isConAlt (ConCase {}) = True
isConAlt _            = False

||| First-order, strictly-positive selector distinguishing direct `Term`
||| case trees from `matchCapTerm` nested `PMDef` unfolds.
public export
data LeafMode : (0 w : CheckedWorld) -> (0 t : Scoped) -> Type where
  DirectLeaf : LeafMode w Term
  CapLeaf    : {0 pmT, outT : Scoped} -> {0 outVars : Scope} ->
               (0 outMode : LeafMode w outT) ->
               (0 outEnv : LocalEnv outVars) ->
               (0 outAlts : List (CaseAlt' outT outVars)) ->
               (0 outTgt : LowerTarget) ->
               LeafMode w pmT

public export
data UnmatchedEnd : (0 b0 : FnBuilder) -> (0 end : RegionEnd) -> Type where
  UnmatchedPremise : (0 loc : Loc) -> UnmatchedEnd b0 (CrashAt CrashPremiseFalse loc, b0)
  UnmatchedMsg     : (0 loc : Loc) -> {0 msg : String} -> {0 u : UOpId} -> {0 b1 : FnBuilder} ->
                     (0 em : emitConst (CStr msg) b0 = (u, b1)) ->
                     UnmatchedEnd b0 (CrashMessage loc u, b1)

mutual
  public export
  data CtorArmEnd : (0 w : CheckedWorld) -> {0 t : Scoped} -> {0 vs : Scope} ->
                    (0 mode : LeafMode w t) -> (0 ci : CtorInfo) -> (0 cargs : Scope) ->
                    (0 sc : CaseTree' t (Scope.addInner vs cargs)) ->
                    (0 tgt : LowerTarget) -> (0 b0 : FnBuilder) -> (0 end : RegionEnd) -> Type where
    CtorArmImpossible : (0 imp : ci.isImpossible = True) ->
                        (0 uOk : UnmatchedEnd b0 end) ->
                        CtorArmEnd {vs} w mode ci cargs sc tgt b0 end
    CtorArmKnownMiss  : (0 live : ci.isImpossible = False) -> (0 loc : Loc) ->
                        CtorArmEnd {vs} w mode ci cargs sc tgt b0 (CrashAt CrashPremiseFalse loc, b0)
    CtorArmRefute     : (0 live : ci.isImpossible = False) -> (0 loc : Loc) -> {0 b1 : FnBuilder} ->
                        CtorArmEnd {vs} w mode ci cargs sc tgt b0 (CrashAt CrashPremiseFalse loc, b1)
    CtorArmBody       : (0 live : ci.isImpossible = False) ->
                        {0 innerEnv : LocalEnv (Scope.addInner vs cargs)} -> {0 b1 : FnBuilder} ->
                        (0 bodyOk : TreeEnd' w mode innerEnv sc tgt b1 end) ->
                        CtorArmEnd {vs} w mode ci cargs sc tgt b0 end

  public export
  data SumArms : (0 w : CheckedWorld) -> {0 t : Scoped} -> {0 vs : Scope} ->
                 (0 mode : LeafMode w t) -> (0 sinfo : SumInfo) ->
                 (0 alts : List (CaseAlt' t vs)) ->
                 (0 tgt : LowerTarget) -> (0 b0 : FnBuilder) ->
                 (0 out : (List (Integer, RegionId), FnBuilder)) -> Type where
    SumArmsNil  : SumArms w mode sinfo [] tgt b0 ([], b0)
    SumArmsSkip : (0 notCon : isConAlt alt = False) ->
                  (0 restOk : SumArms w mode sinfo rs tgt b0 out) ->
                  SumArms w mode sinfo (alt :: rs) tgt b0 out
    SumArmsCon  : {0 cn : Name} -> {0 tag : Int} -> {0 cargs : Scope} -> {0 sc : CaseTree' t (Scope.addInner vs cargs)} ->
                  {0 fullC : Name} -> {0 ci : CtorInfo} ->
                  {0 armEnd : RegionEnd} -> {0 armR : RegionId} ->
                  {0 b1, b2 : FnBuilder} -> {0 rest : List (Integer, RegionId)} ->
                  (0 placed : PlacedCtor sinfo fullC ci) ->
                  (0 armOk : CtorArmEnd {vs} w mode ci cargs sc tgt (enterArm b0) armEnd) ->
                  (0 closed : finishSubRegion armEnd = Right (armR, b1)) ->
                  (0 restOk : SumArms w mode sinfo rs tgt b1 (rest, b2)) ->
                  SumArms w mode sinfo (ConCase cn tag cargs sc :: rs) tgt b0 ((cast {to = Integer} ci.ctorId, armR) :: rest, b2)

  public export
  data SwitchArms : (0 w : CheckedWorld) -> {0 t : Scoped} -> {0 vs : Scope} ->
                    (0 mode : LeafMode w t) -> (0 env : LocalEnv vs) ->
                    (0 alts : List (CaseAlt' t vs)) -> (0 tgt : LowerTarget) ->
                    (0 b0 : FnBuilder) -> (0 out : (List (Integer, RegionId), FnBuilder)) -> Type where
    SwArmsNil      : SwitchArms w mode env [] tgt b0 ([], b0)
    SwArmsSkip     : (0 restOk : SwitchArms w mode env rs tgt b0 out) ->
                     SwitchArms w mode env (alt :: rs) tgt b0 out
    SwArmsBool     : {0 cn : Name} -> {0 tag : Int} -> {0 cargs : Scope} -> {0 sc : CaseTree' t (Scope.addInner vs cargs)} ->
                     {0 fullC : Name} -> {0 key : Integer} -> {0 armEnv : LocalEnv (Scope.addInner vs cargs)} ->
                     {0 armEnd : RegionEnd} -> {0 armR : RegionId} ->
                     {0 b1, b2 : FnBuilder} -> {0 rest : List (Integer, RegionId)} ->
                     (0 keyOk : boolKey (classifyDataCon fullC) = Just key) ->
                     (0 armOk : TreeEnd' w mode armEnv sc tgt (enterArm b0) armEnd) ->
                     (0 closed : finishSubRegion armEnd = Right (armR, b1)) ->
                     (0 restOk : SwitchArms w mode env rs tgt b1 (rest, b2)) ->
                     SwitchArms w mode env (ConCase cn tag cargs sc :: rs) tgt b0 ((key, armR) :: rest, b2)
    SwArmsBoolDead : {0 cn : Name} -> {0 tag : Int} -> {0 cargs : Scope} -> {0 sc : CaseTree' t (Scope.addInner vs cargs)} ->
                     {0 fullC : Name} -> {0 key : Integer} -> {0 armEnv : LocalEnv (Scope.addInner vs cargs)} ->
                     {0 armEnd : RegionEnd} -> {0 armR : RegionId} ->
                     {0 b1, b2 : FnBuilder} -> {0 rest : List (Integer, RegionId)} ->
                     (0 keyOk : boolKey (classifyDataCon fullC) = Just key) ->
                     (0 armOk : TreeEnd' w mode armEnv Impossible tgt (enterArm b0) armEnd) ->
                     (0 closed : finishSubRegion armEnd = Right (armR, b1)) ->
                     (0 restOk : SwitchArms w mode env rs tgt b1 (rest, b2)) ->
                     SwitchArms w mode env (ConCase cn tag cargs sc :: rs) tgt b0 ((key, armR) :: rest, b2)
    SwArmsConst    : {0 c : Constant} -> {0 sc : CaseTree' t vs} -> {0 key : Integer} ->
                     {0 armEnd : RegionEnd} -> {0 armR : RegionId} ->
                     {0 b1, b2 : FnBuilder} -> {0 rest : List (Integer, RegionId)} ->
                     (0 keyOk : constSwitchKey c = Just key) ->
                     (0 armOk : TreeEnd' w mode env sc tgt (enterArm b0) armEnd) ->
                     (0 closed : finishSubRegion armEnd = Right (armR, b1)) ->
                     (0 restOk : SwitchArms w mode env rs tgt b1 (rest, b2)) ->
                     SwitchArms w mode env (ConstCase c sc :: rs) tgt b0 ((key, armR) :: rest, b2)

  public export
  data BranchEnd : (0 w : CheckedWorld) -> {0 t : Scoped} -> {0 vs : Scope} ->
                   (0 mode : LeafMode w t) -> (0 env : LocalEnv vs) ->
                   (0 alts : List (CaseAlt' t vs)) -> (0 tgt : LowerTarget) ->
                   (0 b0 : FnBuilder) -> (0 end : RegionEnd) -> Type where
    BrUnmatched : (0 ok : UnmatchedEnd b0 end) ->
                  BranchEnd w mode env alts tgt b0 end
    BrCrash     : (0 loc : Loc) -> {0 b1 : FnBuilder} ->
                  BranchEnd w mode env alts tgt b0 (CrashAt CrashPremiseFalse loc, b1)
    BrTree      : {0 ws : Scope} -> {0 env' : LocalEnv ws} -> {0 sc : CaseTree' t ws} -> {0 b1 : FnBuilder} ->
                  (0 bodyOk : TreeEnd' w mode env' sc tgt b1 end) ->
                  BranchEnd w mode env alts tgt b0 end
    BrCtorArm   : {0 ci : CtorInfo} -> {0 cargs : Scope} -> {0 sc : CaseTree' t (Scope.addInner vs cargs)} ->
                  {0 b1 : FnBuilder} ->
                  (0 armOk : CtorArmEnd {vs} w mode ci cargs sc tgt b1 end) ->
                  BranchEnd w mode env alts tgt b0 end
    BrSumSwitch : {0 scrutUid : UOpId} -> {0 sinfo : SumInfo} -> {0 tagUid : UOpId} ->
                  {0 b1, b2, bEnd : FnBuilder} -> {0 arms, kept : List (Integer, RegionId)} ->
                  {0 defR : RegionId} -> {0 loc : Loc} ->
                  (0 tagOk : emitTag loc scrutUid b0 = Right (tagUid, b1)) ->
                  (0 armsOk : SumArms w mode sinfo alts tgt b1 (arms, b2)) ->
                  BranchEnd w mode env alts tgt b0 (BranchOn tagUid kept defR, bEnd)
    BrFinSwitch : {0 scrutUid : UOpId} -> {0 scrutTy : Ty} -> {0 fv : FinVal} ->
                  {0 b1 : FnBuilder} -> {0 loc : Loc} ->
                  (0 unwrapOk : emitFinUnwrap loc scrutUid scrutTy b1 = Right fv) ->
                  (0 swOk : FinSwitchProof loc fv
                              (\bZ, e => BranchEnd w mode env alts tgt bZ e)
                              (\nz, e => BranchEnd w mode env alts tgt (finNonZeroBuilder nz) e)
                              end) ->
                  BranchEnd w mode env alts tgt b0 end
    BrConstStep : {0 c : Constant} -> {0 cv : ConstVal} -> {0 armTree : CaseTree' t vs} ->
                  {0 cUid, eqBool : UOpId} -> {0 b1, b2, b3, b4 : FnBuilder} ->
                  {0 matchEnd, elseEnd : RegionEnd} -> {0 matchR, elseR : RegionId} ->
                  (0 law : ConstLowering c cv) ->
                  (0 em : emitConst cv b0 = (cUid, b1)) ->
                  (0 matchOk : TreeEnd' w mode env armTree tgt (enterArm b2) matchEnd) ->
                  (0 matchClose : finishSubRegion matchEnd = Right (matchR, b3)) ->
                  (0 elseOk : BranchEnd w mode env alts tgt (enterArm b3) elseEnd) ->
                  (0 elseClose : finishSubRegion elseEnd = Right (elseR, b4)) ->
                  BranchEnd w mode env alts tgt b0 (BranchOn eqBool [(1, matchR)] elseR, b4)
    BrSwitch    : {0 scrut : UOpId} -> {0 b1, b2, bEnd : FnBuilder} ->
                  {0 arms, kept : List (Integer, RegionId)} -> {0 defR : RegionId} ->
                  (0 armsOk : SwitchArms w mode env alts tgt b1 (arms, b2)) ->
                  BranchEnd w mode env alts tgt b0 (BranchOn scrut kept defR, bEnd)
    BrNatSwitch : {0 bZ : FnBuilder} -> {0 isZ : UOpId} ->
                  {0 b4, b5 : FnBuilder} -> {0 zeroEnd, succEnd : RegionEnd} -> {0 zRgn, sRgn : RegionId} ->
                  (0 zOk : BranchEnd w mode env alts tgt (enterArm bZ) zeroEnd) ->
                  (0 zClose : finishSubRegion zeroEnd = Right (zRgn, b4)) ->
                  (0 sOk : BranchEnd w mode env alts tgt (enterArm b4) succEnd) ->
                  (0 sClose : finishSubRegion succEnd = Right (sRgn, b5)) ->
                  BranchEnd w mode env alts tgt b0 (BranchOn isZ [(1, zRgn)] sRgn, b5)
    BrStep      : {0 b1 : FnBuilder} ->
                  (0 innerOk : BranchEnd w mode env alts tgt b1 end) ->
                  BranchEnd w mode env alts tgt b0 end
    BrCapUnfold : {0 pmT : Scoped} -> {0 pmVars : Scope} -> {0 pmEnv : LocalEnv pmVars} ->
                  {0 pmTree : CaseTree' pmT pmVars} -> {0 b1 : FnBuilder} ->
                  (0 innerOk : TreeEnd' w (CapLeaf {pmT} mode env alts tgt) pmEnv pmTree tgt b1 end) ->
                  BranchEnd w mode env alts tgt b0 end

  public export
  data TreeEnd' : (0 w : CheckedWorld) -> {0 t : Scoped} -> {0 vs : Scope} ->
                  (0 mode : LeafMode w t) -> (0 env : LocalEnv vs) ->
                  (0 tree : CaseTree' t vs) -> (0 tgt : LowerTarget) ->
                  (0 b0 : FnBuilder) -> (0 end : RegionEnd) -> Type where
    TreeLeaf       : {0 cl : Int} -> {0 rhs : Term vs} ->
                     (0 bodyOk : TailEnd w env rhs tgt b0 end) ->
                     TreeEnd' w DirectLeaf env (STerm cl rhs) tgt b0 end
    TreeCapLeaf    : {0 pmT, outT : Scoped} -> {0 outVars : Scope} ->
                     {0 outMode : LeafMode w outT} -> {0 outEnv : LocalEnv outVars} ->
                     {0 outAlts : List (CaseAlt' outT outVars)} -> {0 outTgt : LowerTarget} ->
                     {0 cl : Int} -> {0 rhs : pmT vs} ->
                     (0 capOk : BranchEnd w outMode outEnv outAlts outTgt b0 end) ->
                     TreeEnd' w (CapLeaf {pmT} outMode outEnv outAlts outTgt) env (STerm cl rhs) tgt b0 end
    TreeUnmatched  : (0 uOk : UnmatchedEnd b0 end) ->
                     TreeEnd' w mode env Unmatched tgt b0 end
    TreeImpossible : (0 loc : Loc) ->
                     TreeEnd' w mode env Impossible tgt b0 (CrashAt CrashPremiseFalse loc, b0)
    TreeCase       : {0 nm : Name} -> {0 idx : Nat} -> {0 p : IsVar nm idx vs} ->
                     {0 scTy : t vs} -> {0 alts : List (CaseAlt' t vs)} -> {0 lv : LocalVal} ->
                     (0 looked : lookupLocal idx env p = lv) ->
                     (0 brOk : BranchEnd w mode env alts tgt b0 end) ->
                     TreeEnd' w mode env (Case {name = nm} idx p scTy alts) tgt b0 end

||| Single-constructor sealed proof tying an exact projected `CaseTree`,
||| its lexical environment, target, and initial `FnBuilder` directly to the
||| finished `BuiltBody` via an inductive `TreeEnd'` derivation.
export
data TreeBody : (0 w : CheckedWorld) -> {0 vs : Scope} ->
                (0 env : LocalEnv vs) -> (0 tree : CaseTree vs) ->
                (0 tgt : LowerTarget) -> (0 b0 : FnBuilder) ->
                (0 body : BuiltBody) -> Type where
  SealedTree : {0 w : CheckedWorld} -> {0 vs : Scope} ->
               {0 env : LocalEnv vs} -> {0 tree : CaseTree vs} ->
               {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} ->
               {0 end : RegionEnd} -> {0 body : BuiltBody} ->
               (0 lowered : TreeEnd' w DirectLeaf env tree tgt b0 end) ->
               (0 closed : finishRoot end = Right body) ->
               TreeBody w env tree tgt b0 body

%default covering

emitUnmatchedCrashProof : {0 w : CheckedWorld} -> FC -> (b0 : FnBuilder) ->
                          LowerM {world = w} (Subset RegionEnd (\e => UnmatchedEnd b0 e))
emitUnmatchedCrashProof fc b0 = do
  st <- get LSt
  let loc = crashLoc st fc
  case st.activeFn.partialName of
    Nothing => ok (Element (CrashAt CrashPremiseFalse loc, b0) (UnmatchedPremise loc))
    Just fn => case emitConstProof (CStr ("no clause matched in " ++ show fn)) b0 of
      Element (text, b1) em => ok (Element (CrashMessage loc text, b1) (UnmatchedMsg loc em))

-- Closed live fields retain their source, including the unevaluated
-- bodies of functions. Only erased fields are indices at projection.
storedField : {auto c : Ref Ctxt Defs} -> FC -> LocalEnv vs -> (Bool, Term vs) -> Core LocalVal
storedField _ env (True, arg) = pure (VStatic (substStaticEnv env arg))
storedField _ LNil (False, arg) = pure (VStaticCap arg [])
storedField fc env (False, arg) = do
  prepared <- prepareStatic env arg
  let (tm, caps) = abstractRuntimeLocals fc env prepared
  pure (VStaticCap tm caps)

bindCaseVars : FC -> Name -> (cargs : Scope) -> List LocalVal -> LocalEnv vars ->
               LowerM (LocalEnv (Scope.addInner vars cargs))
bindCaseVars fc con cargs vals lenv =
  case prependLocalsExact cargs vals lenv of
    Just env => ok env
    Nothing  => failE (refuse RefType fc
                  ("case alternative " ++ show con ++ " binds " ++ show (length cargs)
                   ++ " arguments but received " ++ show (length vals))
                  "check constructor pattern arity")


inFunction : {auto ls : Ref LSt (LowerState world)} -> FnScope -> Core a -> Core a
inFunction current act = do
  prev <- activeFn <$> get LSt
  update LSt { activeFn := current }
  v <- act
  update LSt { activeFn := prev }
  pure v

pushExtraArgs : {0 vs : Scope} -> FC -> LocalEnv vs -> Term vs -> List LocalVal ->
                ({0 ws : Scope} -> LocalEnv ws -> Term ws -> r) -> r
pushExtraArgs _ env body [] k = k env body
pushExtraArgs fc env body (v :: rest) k =
  let nm = MN (known Kx) 0 in
  pushExtraArgs {vs = nm :: vs} fc (LCons {x = nm} v env)
    (App fc (weaken body) (Local fc Nothing 0 First)) rest k

shellHeadCtor : {auto c : Ref Ctxt Defs} -> Maybe ClosedTerm -> Core (Maybe Name)
shellHeadCtor Nothing = pure Nothing
shellHeadCtor (Just sh) = case fst (unwindApp sh) of
  Ref _ (DataCon _ _) dn => Just <$> toFullNames dn
  _                      => pure Nothing

shellInnerPred : Maybe ClosedTerm -> Maybe ClosedTerm
shellInnerPred Nothing = Nothing
shellInnerPred (Just sh) = case reverse (snd (unwindApp sh)) of
  (a :: _) => case fst (unwindApp a) of Ref _ (DataCon _ _) _ => Just a; _ => Nothing
  []       => Nothing

isAbsentVal : LocalVal -> Bool
isAbsentVal VErased = True
isAbsentVal _       = False

-- Which locals have no value here, innermost first.
absentLocals : LocalEnv vs -> List Bool
absentLocals LNil              = []
absentLocals (LCons v env)     = isAbsentVal v :: absentLocals env
absentLocals (LIndex ref env)  = isAbsentVal (lookupLocal ref.varIdx env ref.varPrf) :: absentLocals env
absentLocals (LTerm _ v env)   = isAbsentVal v :: absentLocals env
absentLocals (LWitness _ env)  = absentLocals env

-- A leaf can see a sibling's clause only if that clause occurs in both
-- alternatives. Repeated leaves of the same alternative have one owner.
sharedClauses : IntMap () -> List (CaseAlt' t vs) -> IntMap ()
sharedClauses outer = go 0 (IntMap.empty, outer)
  where
    mark : Nat -> (IntMap Nat, IntMap ()) -> Int -> (IntMap Nat, IntMap ())
    mark arm acc@(seen, shared) i = case IntMap.lookup i seen of
      Nothing => (IntMap.insert i arm seen, shared)
      Just first => if first == arm then acc else (seen, IntMap.insert i () shared)

    go : Nat -> (IntMap Nat, IntMap ()) -> List (CaseAlt' t vs) -> IntMap ()
    go _ (_, shared) [] = shared
    go n acc (a :: rest) = go (S n) (foldl (mark n) acc (withAltTree 0 a (\_, sc => clausesIn sc))) rest

mutual
  -- Does every path of runtime matches here end in a clause outside
  -- `others`? Such a clause took the enclosing erased value apart, and its
  -- patterns on runtime values all hold. The checker admits a pattern on an
  -- erased value only where those determine it, so it holds with them.
  settles : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
            IntMap () -> List Bool -> CaseTree' t vs -> Core Bool
  settles others _ (STerm i _) = pure (isNothing (IntMap.lookup i others))
  settles others gone (Case i _ _ alts) = case getAt i gone of
    Nothing => pure False
    Just True => pure (length !(settled others gone alts) == 1)
    Just False => if !(namesEvery alts) then allM (settlesAlt others gone False) alts else pure False
  settles _ _ _ = pure False

  settled : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
            IntMap () -> List Bool -> List (CaseAlt' t vs) -> Core (List (CaseAlt' t vs))
  settled others gone [alt] = filterM (settlesAlt others gone True) [alt]
  -- A clause that took nothing apart says nothing of the value it ignored.
  settled others gone alts =
    filterM (settlesAlt (sharedClauses others alts) gone True) (filter (not . isDefault) alts)

  settlesAlt : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
               IntMap () -> List Bool -> Bool -> CaseAlt' t vs -> Core Bool
  settlesAlt others gone erased (ConCase cn tag args sc) = do
    Just fields <- pure (!(constructorMask cn tag) >>= sourceMask (length args)) | Nothing => pure False
    settles others (map (\e => erased || e) fields ++ gone) sc
  settlesAlt others gone erased (DelayCase _ _ sc) = settles others (True :: erased :: gone) sc
  settlesAlt others gone _ (ConstCase _ sc) = settles others gone sc
  settlesAlt others gone _ (DefaultCase sc) = settles others gone sc

  -- A value no alternative names would reach no clause at all.
  namesEvery : {0 t : Scoped} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
               List (CaseAlt' t vs) -> Core Bool
  namesEvery alts = if any (\case DefaultCase _ => True; DelayCase _ _ _ => True; _ => False) alts then pure True else do
    let ConCase cn _ _ _ :: _ = alts | _ => pure False
    Just (DeclaredCtor _ _ _ _ _ (Just tn)) <- constructorDecl cn | _ => pure False
    Just (TCon _ _ _ fl _ (Just cons) _) <- lookupDefExact tn (!(get Ctxt)).gamma | _ => pure False
    names <- traverse toFullNames (mapMaybe (\case ConCase n _ _ _ => Just n; _ => Nothing) alts)
    pure (not fl.external && length names == length alts && sort names == sort !(traverse toFullNames cons))

record LeafLower (0 world : CheckedWorld) (0 t : Scoped) (0 mode : LeafMode world t) where
  constructor MkLeafLower
  runLeaf : {0 lvars : Scope} -> FC -> (cl : Int) -> (env : LocalEnv lvars) -> (rhs : t lvars) ->
            (tgt : LowerTarget) -> (b0 : FnBuilder) ->
            Core (Either FrontErr (Subset RegionEnd (\e => TreeEnd' world mode env (STerm cl rhs) tgt b0 e)))

zeroSuccDead : {auto c : Ref Ctxt Defs} -> Maybe ClosedTerm ->
               (Maybe KnownDataCon -> Bool) -> (Maybe KnownDataCon -> Bool) -> Core (Bool, Bool)
zeroSuccDead mShell isZCon isSCon = do
  headCtor <- map (map classifyDataCon) (shellHeadCtor mShell)
  let value = mShell >>= evalClosedNat
      zDead = maybe False isSCon headCtor || maybe False (> 0) value
      sDead = maybe False isZCon headCtor || value == Just 0
  pure (zDead, sDead)

mutual
  lowerMaybeDefault : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                      {0 alts : List (CaseAlt' t vars)} ->
                      LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                      (lenv : LocalEnv vars) -> (mDef : Maybe (CaseTree' t vars)) ->
                      (tgt : LowerTarget) -> (b0 : FnBuilder) ->
                      LowerM {world} (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e))
  lowerMaybeDefault cb onLeaf fc leaf lenv (Just def) tgt b0 =
    bindL (lowerTreeWith cb onLeaf fc leaf lenv def tgt b0) $ \(Element end okDef) =>
      ok (Element end (BrTree okDef))
  lowerMaybeDefault _ _ fc _ _ Nothing _ b0 =
    bindL (emitUnmatchedCrashProof fc b0) $ \(Element end uOk) =>
      ok (Element end (BrUnmatched uOk))

  -- Erasure gives us no tag or literal to dispatch on. Only a unique
  -- surviving branch can determine a result, regardless of source order.
  lowerErasedCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                    LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                    (lenv : LocalEnv vars) -> Maybe Nat -> String -> Core (Term vars) ->
                    (alts : List (CaseAlt' t vars)) -> (tgt : LowerTarget) -> (b0 : FnBuilder) ->
                    LowerM {world} (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e))
  lowerErasedCase cb onLeaf fc leaf lenv mIdx origin scrutTyAct alts tgt b0 = do
    reach <- reachable alts
    picked <- chosen (candidates reach)
    case picked of
      [] => do
        st <- get LSt
        let loc = crashLoc st fc
        ok (Element (CrashAt CrashPremiseFalse loc, b0) (BrCrash loc))
      [ConCase cn _ cargs sc] => do
        st <- scrutTyAct
        fullC <- toFullNames cn
        bindL (refineEnvForCtor fc lenv st fullC [] b0) $ \case
          Nothing => do
            st' <- get LSt
            let loc = crashLoc st' fc
            ok (Element (CrashAt CrashPremiseFalse loc, b0) (BrCrash loc))
          Just (refEnv, _, _, _, b1) =>
            bindL (lowerTreeWith cb onLeaf fc leaf (prependErased cargs refEnv) sc tgt b1) $ \(Element end bodyOk) =>
              ok (Element end (BrTree bodyOk))
      [DelayCase tyN argN sc] =>
        bindL (lowerTreeWith cb onLeaf fc leaf (prependErased [tyN, argN] lenv) sc tgt b0) $ \(Element end bodyOk) =>
          ok (Element end (BrTree bodyOk))
      [ConstCase _ sc] =>
        bindL (lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0) $ \(Element end bodyOk) =>
          ok (Element end (BrTree bodyOk))
      [DefaultCase sc] =>
        bindL (lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0) $ \(Element end bodyOk) =>
          ok (Element end (BrTree bodyOk))
      _ => do
        st <- get LSt
        when st.traceLower $ do
          scrut <- scrutTyAct
          coreLift (ignore $ fPutStrLn stderr ("[trace] ambiguous erased case " ++ origin ++ maybe "" (\i => " index=" ++ show i) mIdx
                   ++ " type=" ++ show (substStaticEnv lenv scrut) ++ " at " ++ show fc))
        failE (refuse RefUnsupported fc "case on an erased value has multiple live alternatives"
                       "keep the scrutinee at runtime or make the result independent of it")
    where
      chosen : List (CaseAlt' t vars) -> Core (List (CaseAlt' t vars))
      chosen arms@(_ :: _ :: _) = do
        [arm] <- settled IntMap.empty (absentLocals lenv) arms | _ => pure arms
        pure (filter (\x => case (arm, x) of
          (ConCase n1 t1 _ _, ConCase n2 t2 _ _) => n1 == n2 && t1 == t2
          (DelayCase {}, DelayCase {}) => True
          (ConstCase c1 _, ConstCase c2 _) => c1 == c2
          (DefaultCase {}, DefaultCase {}) => True
          _ => False) arms)
      chosen arms = pure arms

      reachable : List (CaseAlt' t vars) -> Core (List (CaseAlt' t vars))
      reachable xs = do
        ty <- normaliseHead (substStaticEnv lenv !scrutTyAct)
        let (Ref _ (TyCon _) tn, args) = unwindApp ty | _ => pure xs
        defs <- get Ctxt
        Just (TCon ar _ _ fl _ (Just dcons) _) <- lookupDefExact tn defs.gamma | _ => pure xs
        if fl.external || ar /= length args then pure xs else do
          named : List Name <- traverse toFullNames (mapMaybe (\case ConCase cn _ _ _ => Just cn; _ => Nothing) xs)
          allDcons : List Name <- traverse toFullNames dcons
          let keep : CaseAlt' t vars -> Core Bool
              keep (ConCase cn _ _ _) = mayBuild ty cn
              keep (DefaultCase _)    = if isNil named then pure True else anyM (mayBuild ty) (filter (not . flip elem named) allDcons)
              keep _                  = pure True
          filterM keep xs

      candidates : List (CaseAlt' t vars) -> List (CaseAlt' t vars)
      candidates [arm] = [arm]
      candidates xs = filter (\case ConCase _ _ _ sc => live sc; DelayCase _ _ sc => live sc; ConstCase _ sc => live sc; DefaultCase sc => live sc) xs
        where
          live : {0 vs : Scope} -> CaseTree' t vs -> Bool
          live Unmatched = False; live Impossible = False; live _ = True

  lowerStaticCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                    {0 fullAlts : List (CaseAlt' t vars)} ->
                    LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                    (env : LocalEnv vars) -> NF [] -> List (CaseAlt' t vars) ->
                    (tgt : LowerTarget) -> (b0 : FnBuilder) ->
                    LowerM {world} (Subset RegionEnd (\e => BranchEnd world mode env fullAlts tgt b0 e))
  lowerStaticCase _ _ fc _ _ _ [] _ b0 =
    bindL (emitUnmatchedCrashProof fc b0) $ \(Element end uOk) =>
      ok (Element end (BrUnmatched uOk))
  lowerStaticCase cb onLeaf fc leaf env val (alt :: rest) tgt b0 = case alt of
    DefaultCase sc =>
      bindL (lowerTreeWith cb onLeaf fc leaf env sc tgt b0) $ \(Element end bodyOk) =>
        ok (Element end (BrTree bodyOk))
    ConstCase y sc => case val of
      NPrimVal _ x => if x == y
        then bindL (lowerTreeWith cb onLeaf fc leaf env sc tgt b0) $ \(Element end bodyOk) =>
               ok (Element end (BrTree bodyOk))
        else next
      _ => mismatch
    DelayCase tyN argN sc => case val of
      NDelay _ _ ty arg => do
        dom <- quoted ty
        body <- quoted arg
        case prependLocalsExact [tyN, argN] [dom, body] env of
          Nothing => stuck
          Just inner =>
            bindL (lowerTreeWith cb onLeaf fc leaf inner sc tgt b0) $ \(Element end bodyOk) =>
              ok (Element end (BrTree bodyOk))
      _ => mismatch
    ConCase name tag xs sc => do
      con <- toFullNames name
      let fields : List LocalVal -> Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode env fullAlts tgt b0 e)))
          fields vs = bindL (bindCaseVars fc con xs vs env) $ \inner =>
            bindL (lowerTreeWith cb onLeaf fc leaf inner sc tgt b0) $ \(Element end bodyOk) =>
              ok (Element end (BrTree bodyOk))
          named : Name -> Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode env fullAlts tgt b0 e)))
          named n = if con == n
            then bindL (lowerTreeWith cb onLeaf fc leaf (prependErased xs env) sc tgt b0) $ \(Element end bodyOk) =>
                   ok (Element end (BrTree bodyOk))
            else next
      case val of
        NDCon _ n k _ args => do
          let matches = !(toFullNames n) == con
          if matches /= (tag == k) then stuck else if matches then traverse (quoted . snd) args >>= fields else next
        NTCon _ n _ args => if !(toFullNames n) == con then traverse (quoted . snd) args >>= fields else next
        NType {} => named (knownUN KType)
        NPrimVal _ (PrT pt) => named (knownUN (primTypeKnown pt))
        NBind _ _ (Pi _ r info _) _ => do
          True <- pure (con == knownUN KArrow) | False => next
          True <- pure (plainArrow r info) | False => stuck
          Bind _ _ (Pi _ _ _ dom) cod <- quoteCleared !(get Ctxt) Env.empty val >>= toFullNames | _ => stuck
          fields [VStatic dom, VStatic (subst (Erased fc Placeholder) cod)]
        _ => mismatch
    where
      quoted : Closure [] -> Core LocalVal
      quoted cl = VStatic <$> (quoteCleared !(get Ctxt) Env.empty cl >>= toFullNames)
      next : Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode env fullAlts tgt b0 e)))
      next = lowerStaticCase cb onLeaf fc leaf env val rest tgt b0
      stuck : Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode env fullAlts tgt b0 e)))
      stuck = failE (refuse RefUnsupported fc "type case on a type its patterns do not decide"
                       "match no erased, linear or implicit function type against an arrow, or pass an explicit tag")
      mismatch : Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode env fullAlts tgt b0 e)))
      mismatch = case val of
        NApp {} => stuck
        NForce {} => stuck
        NErased {} => stuck
        _ => next

  buildDefaultArm : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                    {0 alts : List (CaseAlt' t vars)} ->
                    LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                    (lenv : LocalEnv vars) -> (mDef : Maybe (CaseTree' t vars)) ->
                    (tgt : LowerTarget) -> (b0 : FnBuilder) ->
                    LowerM {world} (RegionId, FnBuilder)
  buildDefaultArm cb onLeaf fc leaf lenv mDef tgt b0 =
    bindL (lowerMaybeDefault {alts} cb onLeaf fc leaf lenv mDef tgt (enterArm b0)) $ \(Element end _) =>
      map (map (\(Element out _) => out)) (pure (finishSubProofB end))

  lowerZeroSuccArm : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                     LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                     (lenv : LocalEnv vars) -> Maybe Nat -> UOpId -> Ty -> Maybe ClosedTerm -> Term vars ->
                     (alts : List (CaseAlt' t vars)) -> (mDef : Maybe (CaseTree' t vars)) ->
                     (tgt : LowerTarget) -> Bool ->
                     (Maybe KnownDataCon -> Bool) -> (Maybe KnownDataCon -> Bool) ->
                     (isZero : Bool) -> (isDead : Bool) ->
                     Lazy (Either FrontErr (UOpId, FnBuilder)) -> (b0 : FnBuilder) ->
                     LowerM {world} (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e))
  lowerZeroSuccArm cb onLeaf fc leaf lenv mScrutIdx scrutUid predTy mShell scrutTyTerm alts mDef tgt
                   alwaysRefine isZCon isSCon isZero isDead predRes b0 =
    if isDead
      then do
        st <- get LSt
        let loc = crashLoc st fc
        ok (Element (CrashAt CrashPremiseFalse loc, b0) (BrCrash loc))
      else go (shellInnerPred mShell) alts b0
    where
      go : Maybe ClosedTerm -> List (CaseAlt' t vars) -> (b : FnBuilder) ->
           Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b e)))
      go _ [] b =
        lowerMaybeDefault {alts} cb onLeaf fc leaf lenv mDef tgt b
      go mInnerSh (ConCase cn ctag cargs sc :: rs) b = do
        fullC <- toFullNames cn
        let dc = classifyDataCon fullC
            enterCtor : Bool -> Maybe ClosedTerm -> List LocalVal -> FnBuilder ->
                        Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b e)))
            enterCtor doRefine mRef vals bx =
              let finish : LocalEnv vars -> List LocalVal -> FnBuilder ->
                           Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b e)))
                  finish baseEnv vs b1 = do
                    let env0 = case (mScrutIdx, mRef) of
                                 (Just sIdx, Just sh) => setLocalVal sIdx (VRefined scrutUid TBig sh) baseEnv
                                 _ => baseEnv
                    env1 <- if isJust mRef then refineFromEqWitnesses fc env0 else pure env0
                    bindL (bindCaseVars fc fullC cargs vs env1) $ \env' =>
                      bindL (lowerTreeWith cb onLeaf fc leaf env' sc tgt b1) $ \(Element end bodyOk) =>
                        ok (Element end (BrTree bodyOk))
              in if not doRefine then finish lenv vals bx
                 else bindL (refineEnvForCtor fc lenv scrutTyTerm fullC vals bx) $ \case
                   Nothing => do
                     st' <- get LSt
                     let loc = crashLoc st' fc
                     ok (Element (CrashAt CrashPremiseFalse loc, bx) (BrCrash loc))
                   Just (refEnv, vals', _, _, b') => finish refEnv vals' b'
        if isZero && (isZCon dc || ctag == 0)
          then let zShell = if dc == Just DCZ then Just (Ref fc (DataCon 0 0) fullC) else Nothing in
               enterCtor (alwaysRefine || dc == Just DCFZ) zShell (replicate (length cargs) VErased) b
          else if not isZero && (isSCon dc || ctag == 1)
            then bindL (pure (force predRes)) $ \(predU, ba) =>
                   let predV = maybe (VRuntime predU predTy) (VRefined predU predTy) mInnerSh in
                   enterCtor (alwaysRefine || dc == Just DCFS) Nothing (replicate (minus (length cargs) 1) VErased ++ [predV]) ba
            else bindL (go mInnerSh rs b) $ \(Element end restOk) =>
                   ok (Element end (BrStep restOk))
      go mInnerSh (_ :: rs) b =
        bindL (go mInnerSh rs b) $ \(Element end restOk) =>
          ok (Element end (BrStep restOk))

  lowerNatCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                 LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                 (lenv : LocalEnv vars) -> Maybe Nat -> (scrutUid : UOpId) -> Maybe ClosedTerm ->
                 Term vars -> (alts : List (CaseAlt' t vars)) -> (tgt : LowerTarget) -> (b0 : FnBuilder) ->
                 LowerM {world} (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e))
  lowerNatCase cb onLeaf fc leaf lenv mScrutIdx scrutUid mShell scrutTyTerm alts tgt b0 =
    let loc = fcToLoc fc
        isZCon = \dc => dc == Just DCZ || dc == Just DCFZ
        isSCon = \dc => dc == Just DCS || dc == Just DCFS
        (zBig, b1) = emitConst (CBig 0) b0
    in bindL (pure (emitBuiltin loc SymBigCmp [scrutUid, zBig] b1)) $ \(ord32, b2) =>
       bindL (pure (cmpEqZero loc ord32 b2)) $ \(isZ, b3) => do
         (zDead, sDead) <- zeroSuccDead mShell isZCon isSCon
         bindL (lowerZeroSuccArm cb onLeaf fc leaf lenv mScrutIdx scrutUid TBig mShell scrutTyTerm alts (findDefault alts) tgt False isZCon isSCon True zDead
                  (delay (Left (refuse RefType fc "zero constructor has no predecessor" "internal zero/succ lowering"))) (enterArm b3)) $ \(Element zeroEnd zOk) =>
           bindL (pure (finishSubProofB zeroEnd)) $ \(Element (zRgn, b4) zClose) =>
           bindL (lowerZeroSuccArm cb onLeaf fc leaf lenv mScrutIdx scrutUid TBig mShell scrutTyTerm alts (findDefault alts) tgt False isZCon isSCon False sDead
                    (delay (emitBuiltin loc SymBigPred [scrutUid] (enterArm b4))) (enterArm b4)) $ \(Element succEnd sOk) =>
             bindL (pure (finishSubProofB succEnd)) $ \(Element (sRgn, b5) sClose) =>
               ok (Element (BranchOn isZ [(1, zRgn)] sRgn, b5) (BrNatSwitch zOk zClose sOk sClose))

  lowerFinCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                 LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                 (lenv : LocalEnv vars) -> Maybe Nat -> (scrutUid : UOpId) -> (scrutTy : Ty) ->
                 Maybe ClosedTerm -> Term vars -> (alts : List (CaseAlt' t vars)) ->
                 (tgt : LowerTarget) -> (b0 : FnBuilder) ->
                 LowerM {world} (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e))
  lowerFinCase cb onLeaf fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts tgt b0 =
    let loc = fcToLoc fc
        isZCon = (== Just DCFZ)
        isSCon = (== Just DCFS)
    in bindL (pure (checkE (emitFinUnwrap loc scrutUid scrutTy b0))) $ \(Element fv unwrapOk) => do
      let predTy = finTyForBound (fv.fvBound - 1)
      (zDead, sDead) <- zeroSuccDead mShell isZCon isSCon
      bindL (emitFinZeroSuccSwitch @{Core.Core.Monad.CORE}
               {pZ = \bZ, e => BranchEnd world mode lenv alts tgt bZ e}
               {pS = \nz, e => BranchEnd world mode lenv alts tgt (finNonZeroBuilder nz) e}
               loc fv
               (\bZ => lowerZeroSuccArm cb onLeaf fc leaf lenv mScrutIdx scrutUid predTy mShell scrutTyTerm alts (findDefault alts) tgt True isZCon isSCon True zDead
                         (delay (Left (refuse RefType fc "zero constructor has no predecessor" "internal zero/succ lowering"))) bZ)
               (\nz => lowerZeroSuccArm cb onLeaf fc leaf lenv mScrutIdx scrutUid predTy mShell scrutTyTerm alts (findDefault alts) tgt True isZCon isSCon False sDead
                         (delay (emitFinPred loc nz predTy)) (finNonZeroBuilder nz))) $ \(Element end swOk) =>
        ok (Element end (BrFinSwitch unwrapOk swOk))

  lowerNonScrutConstCases : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                            {0 alts : List (CaseAlt' t vars)} ->
                            LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                            (lenv : LocalEnv vars) -> UOpId -> Ty ->
                            List (Constant, CaseTree' t vars) ->
                            (mDef : Maybe (CaseTree' t vars)) -> (tgt : LowerTarget) -> (b0 : FnBuilder) ->
                            LowerM {world} (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e))
  lowerNonScrutConstCases cb onLeaf fc leaf lenv _ _ [] mDef tgt b0 =
    lowerMaybeDefault {alts} cb onLeaf fc leaf lenv mDef tgt b0
  lowerNonScrutConstCases cb onLeaf fc leaf lenv scrutUid scrutTy ((c, armTree) :: rest) mDef tgt b0 =
    case (scrutTy, c) of
      (TF64, Db _) => failE (refuse RefPrimitive fc "pattern matching on Double literals is not supported"
                               "compare Doubles with == or < instead of pattern matching")
      _ =>
        bindL (lowerConstant fc c b0) $ \lc =>
          let cUid = lc.constUid
              b1 = lc.constBuilder
              loc = fcToLoc fc
              compareWith = case scrutTy of
                TStr => emitBuiltin loc SymStrCmp [scrutUid, cUid] b1 >>= uncurry (cmpEqZero loc)
                TBig => emitBuiltin loc SymBigCmp [scrutUid, cUid] b1 >>= uncurry (cmpEqZero loc)
                _    => emitPrimAlu loc AluEq TBool [scrutUid, cUid] b1
          in bindL (pure compareWith) $ \(eqBool, b2) =>
             bindL (lowerTreeWith cb onLeaf fc leaf lenv armTree tgt (enterArm b2)) $ \(Element matchEnd matchOk) =>
             bindL (pure (finishSubProofB matchEnd)) $ \(Element (matchR, b3) matchClose) =>
             bindL (lowerNonScrutConstCases {alts} cb onLeaf fc leaf lenv scrutUid scrutTy rest mDef tgt (enterArm b3)) $ \(Element elseEnd elseOk) =>
             bindL (pure (finishSubProofB elseEnd)) $ \(Element (elseR, b4) elseClose) =>
               ok (Element (BranchOn eqBool [(1, matchR)] elseR, b4)
                           (BrConstStep lc.constLaw lc.constEmitted matchOk matchClose elseOk elseClose))

  lowerRuntimeCase : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                     LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                     (lenv : LocalEnv vars) -> Maybe Nat -> (scrutUid : UOpId) -> (scrutTy : Ty) ->
                     Maybe ClosedTerm -> Term vars -> (alts : List (CaseAlt' t vars)) ->
                     (tgt : LowerTarget) -> (b0 : FnBuilder) ->
                     LowerM {world} (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e))
  lowerRuntimeCase cb onLeaf fc leaf lenv _ _ _ _ _ [DefaultCase sc] tgt b0 =
    bindL (lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0) $ \(Element end bodyOk) =>
      ok (Element end (BrTree bodyOk))
  lowerRuntimeCase cb onLeaf fc leaf lenv _ scrutUid _ _ _ (DelayCase tyN argN sc :: _) tgt b0 = do
    st <- get LSt
    bindL (pure (emitMemoForce (crashLoc st fc) scrutUid b0)) $ \(fUid, elemTy, b1) =>
      bindL (lowerTreeWith cb onLeaf fc leaf (LCons {x = tyN} VErased (LCons {x = argN} (VRuntime fUid elemTy) lenv)) sc tgt b1) $ \(Element end bodyOk) =>
        ok (Element end (BrTree bodyOk))
  lowerRuntimeCase cb onLeaf fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm (ConCase cn tag cargs sc :: rest) tgt b0 = do
    fullC <- toFullNames cn
    let dispatch = lowerRuntimeDispatch cb onLeaf fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm (ConCase cn tag cargs sc :: rest) tgt b0
    case !(lookupWrapperCon fullC) of
      Nothing => dispatch
      Just ws =>
        if isNothing ws.wsTokIdx && not ws.wsIsBuiltin && (case scrutTy of TClosure _ => False; _ => True)
          then dispatch
          else do
            (Ref _ (TyCon _) n, args) <- unwindApp <$> normaliseHead (substStaticEnv lenv scrutTyTerm)
              | _ => dispatch
            True <- pure (wrapperMatches ws n && length args == length ws.wsParams)
              | False => dispatch
            True <- condHoldsForTyArgs ws.wsTokenCond args
              | False => dispatch
            let field = \i => if i == ws.wsValIdx then VRuntime scrutUid scrutTy
                              else maybe VErased VStatic (lookup i ws.wsParams >>= flip getAt args)
            bindL (bindCaseVars fc fullC cargs (map field [0 .. minus ws.wsDConArity 1]) lenv) $ \env' =>
              bindL (lowerTreeWith cb onLeaf fc leaf env' sc tgt b0) $ \(Element end bodyOk) =>
                ok (Element end (BrTree bodyOk))
  lowerRuntimeCase cb onLeaf fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts tgt b0 =
    lowerRuntimeDispatch cb onLeaf fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts tgt b0

  lowerRuntimeDispatch : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                         LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                         (lenv : LocalEnv vars) -> Maybe Nat -> (scrutUid : UOpId) -> (scrutTy : Ty) ->
                         Maybe ClosedTerm -> Term vars -> (alts : List (CaseAlt' t vars)) ->
                         (tgt : LowerTarget) -> (b0 : FnBuilder) ->
                         LowerM {world} (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e))
  lowerRuntimeDispatch cb onLeaf fc leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts tgt b0 =
    dispatchByTy scrutTy
    where
      checkDup : List Integer -> Integer -> Core (Either FrontErr ())
      checkDup seen key =
        if elem key seen
          then failE (refuse RefUnsupported fc ("duplicate case switch key " ++ show key) "remove redundant overlapping case branch")
          else ok ()

      lowerBoolArms : Maybe Integer -> List Integer -> (xs : List (CaseAlt' t vars)) -> (b : FnBuilder) ->
                      Core (Either FrontErr (Subset (List (Integer, RegionId), FnBuilder) (\p => SwitchArms world mode lenv xs tgt b p)))
      lowerBoolArms _ _ [] b = ok (Element ([], b) SwArmsNil)
      lowerBoolArms knownKey seen (ConCase cn tag cargs sc :: rs) b = do
        fullC <- toFullNames cn
        case decideMaybe (boolKey (classifyDataCon fullC)) of
          IsNothing _ => failE (refuse RefUnsupported fc ("unexpected Bool constructor " ++ show fullC) "match on False and True")
          IsJust key keyOk =>
            bindL (checkDup seen key) $ \() => do
              let val = VRefined scrutUid TBool (Ref fc (DataCon tag 0) fullC)
              refEnv <- refineFromEqWitnesses fc (maybe lenv (\i => setLocalVal i val lenv) mScrutIdx)
              let armEnv = prependErased cargs refEnv
              if maybe False (/= key) knownKey
                then bindL (lowerTreeWith cb onLeaf fc leaf armEnv Impossible tgt (enterArm b)) $ \(Element armEnd armOk) =>
                     bindL (pure (finishSubProofB armEnd)) $ \(Element (armR, b1) closed) =>
                     bindL (lowerBoolArms knownKey (key :: seen) rs b1) $ \(Element (rest, b2) restOk) =>
                       ok (Element ((key, armR) :: rest, b2) (SwArmsBoolDead keyOk armOk closed restOk))
                else bindL (lowerTreeWith cb onLeaf fc leaf armEnv sc tgt (enterArm b)) $ \(Element armEnd armOk) =>
                     bindL (pure (finishSubProofB armEnd)) $ \(Element (armR, b1) closed) =>
                     bindL (lowerBoolArms knownKey (key :: seen) rs b1) $ \(Element (rest, b2) restOk) =>
                       ok (Element ((key, armR) :: rest, b2) (SwArmsBool keyOk armOk closed restOk))
      lowerBoolArms knownKey seen (_ :: rs) b =
        bindL (lowerBoolArms knownKey seen rs b) $ \(Element out restOk) =>
          ok (Element out (SwArmsSkip restOk))

      lowerCtorArm : (ci : CtorInfo) -> Name -> List Bool -> Maybe Nat -> (cargs : Scope) ->
                     (sc : CaseTree' t (Scope.addInner vars cargs)) -> (ba : FnBuilder) ->
                     Core (Either FrontErr (Subset RegionEnd (\e => CtorArmEnd {vs = vars} world mode ci cargs sc tgt ba e)))
      lowerCtorArm ci srcName srcErased mShId cargs sc ba =
        case decideBool ci.isImpossible of
          IsTrue imp =>
            bindL (emitUnmatchedCrashProof fc ba) $ \(Element end uOk) =>
              ok (Element end (CtorArmImpossible imp uOk))
          IsFalse live => do
            stLoc <- get LSt
            let errLoc = crashLoc stLoc fc
            if maybe False (/= ci.ctorId) mShId
              then ok (Element (CrashAt CrashPremiseFalse errLoc, ba) (CtorArmKnownMiss live errLoc))
              else bindL (pure (bindConFieldsWith fc ci srcErased scrutUid ba)) $ \(fVals, bb) =>
                bindL (refineEnvForCtor fc lenv scrutTyTerm srcName fVals bb) $ \case
                  Nothing => ok (Element (CrashAt CrashPremiseFalse errLoc, bb) (CtorArmRefute live errLoc))
                  Just (refEnv, fVals', links, mCTy, bb') => do
                    let ctorTerm = foldl (\a, _ => App fc a (Erased fc Placeholder))
                                     (Ref fc (DataCon (cast ci.ctorId) (length srcErased)) srcName) srcErased
                        refEnv1  = maybe refEnv (\sIdx => setLocalVal sIdx (VRefined scrutUid scrutTy ctorTerm) refEnv) mScrutIdx
                    False <- selectorConflict mScrutIdx refEnv1
                      | True => ok (Element (CrashAt CrashPremiseFalse errLoc, bb') (CtorArmRefute live errLoc))
                    refEnv2 <- refineFromEqWitnesses fc refEnv1
                    bindL (bindCaseVars fc srcName cargs fVals' refEnv2) $ \innerEnv => do
                      finalEnv <- linkCtorIndices fc (length fVals') links mCTy innerEnv
                      bindL (lowerTreeWith cb onLeaf fc leaf finalEnv sc tgt bb') $ \(Element end bodyOk) =>
                        ok (Element end (CtorArmBody live bodyOk))

      lowerSoleCtor : (ci : CtorInfo) -> (mDef : Maybe (CaseTree' t vars)) -> List (CaseAlt' t vars) ->
                      Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e)))
      lowerSoleCtor _ mDef [] =
        lowerMaybeDefault {alts} cb onLeaf fc leaf lenv mDef tgt b0
      lowerSoleCtor ci mDef (ConCase cn _ cargs sc :: rs) = do
        fullC <- toFullNames cn
        if fullC /= ci.ctorName
          then bindL (lowerSoleCtor ci mDef rs) $ \(Element end restOk) =>
                 ok (Element end (BrStep restOk))
          else do
            mSh <- shellHeadCtor mShell
            let mShId = map (\nm => if nm == ci.ctorName then ci.ctorId else S ci.ctorId) mSh
            bindL (lowerCtorArm ci ci.ctorName ci.erasedPos mShId cargs sc b0) $ \(Element end armOk) =>
              ok (Element end (BrCtorArm armOk))
      lowerSoleCtor ci mDef (_ :: rs) =
        bindL (lowerSoleCtor ci mDef rs) $ \(Element end restOk) =>
          ok (Element end (BrStep restOk))

      lowerSumArms : (sinfo : SumInfo) -> Maybe Nat -> List Integer -> (xs : List (CaseAlt' t vars)) -> (b : FnBuilder) ->
                     Core (Either FrontErr (Subset (List (Integer, RegionId), FnBuilder) (\p => SumArms world mode sinfo xs tgt b p)))
      lowerSumArms _ _ _ [] b = ok (Element ([], b) SumArmsNil)
      lowerSumArms sinfo mShId seen (ConCase cn tag cargs sc :: rs) b = do
        fullC <- toFullNames cn
        bindL (resolveSumCtorProof fc sinfo fullC) $ \case
          Nothing => failE (refuse RefUnsupported fc ("unknown constructor " ++ show cn ++ " in sum#" ++ show sinfo.sumId)
                              "check constructor declaration and sum layout")
          Just (Element (ci, srcN, srcE) placed) =>
            bindL (checkDup seen (cast {to = Integer} ci.ctorId)) $ \() =>
            bindL (lowerCtorArm ci srcN srcE mShId cargs sc (enterArm b)) $ \(Element armEnd armOk) =>
            bindL (pure (finishSubProofB armEnd)) $ \(Element (armR, b1) closed) =>
            bindL (lowerSumArms sinfo mShId (cast {to = Integer} ci.ctorId :: seen) rs b1) $ \(Element (rest, b2) restOk) =>
              ok (Element ((cast {to = Integer} ci.ctorId, armR) :: rest, b2) (SumArmsCon placed armOk closed restOk))
      lowerSumArms sinfo mShId seen (alt@(DelayCase {}) :: rs) b =
        bindL (lowerSumArms sinfo mShId seen rs b) $ \(Element out restOk) =>
          ok (Element out (SumArmsSkip Refl restOk))
      lowerSumArms sinfo mShId seen (alt@(ConstCase {}) :: rs) b =
        bindL (lowerSumArms sinfo mShId seen rs b) $ \(Element out restOk) =>
          ok (Element out (SumArmsSkip Refl restOk))
      lowerSumArms sinfo mShId seen (alt@(DefaultCase {}) :: rs) b =
        bindL (lowerSumArms sinfo mShId seen rs b) $ \(Element out restOk) =>
          ok (Element out (SumArmsSkip Refl restOk))

      lowerIntArms : List Integer -> (xs : List (CaseAlt' t vars)) -> (b : FnBuilder) ->
                     Core (Either FrontErr (Subset (List (Integer, RegionId), FnBuilder) (\p => SwitchArms world mode lenv xs tgt b p)))
      lowerIntArms _ [] b = ok (Element ([], b) SwArmsNil)
      lowerIntArms seen (ConstCase c sc :: rs) b =
        case decideMaybe (constSwitchKey c) of
          IsNothing _ =>
            failE (refuse RefUnsupported fc ("unsupported switch constant " ++ show c)
                     "match on fixed-width integers or characters")
          IsJust key keyOk =>
            bindL (checkDup seen key) $ \() =>
            bindL (lowerTreeWith cb onLeaf fc leaf lenv sc tgt (enterArm b)) $ \(Element armEnd armOk) =>
            bindL (pure (finishSubProofB armEnd)) $ \(Element (armR, b1) closed) =>
            bindL (lowerIntArms (key :: seen) rs b1) $ \(Element (rest, b2) restOk) =>
              ok (Element ((key, armR) :: rest, b2) (SwArmsConst keyOk armOk closed restOk))
      lowerIntArms seen (_ :: rs) b =
        bindL (lowerIntArms seen rs b) $ \(Element out restOk) =>
          ok (Element out (SwArmsSkip restOk))

      lowerUnitCase : Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e)))
      lowerUnitCase = do
        st <- normaliseHead (substStaticEnv lenv scrutTyTerm)
        False <- pure (case st of TType {} => True; _ => False)
          | True => failE (refuse RefUnsupported fc "runtime type case requires a type representation"
                             "pass an explicit tag or specialize at a known type")
        stLoc <- get LSt
        let errLoc = crashLoc stLoc fc
        case !(extractFinBound st) of
          Just 0 => case findDefault alts of
            Nothing => ok (Element (CrashAt CrashPremiseFalse errLoc, b0) (BrCrash errLoc))
            Just d  => bindL (lowerTreeWith cb onLeaf fc leaf lenv d tgt b0) $ \(Element end bodyOk) =>
                         ok (Element end (BrTree bodyOk))
          Just 1 => runFin1 errLoc (findDefault alts) alts
          _ =>
            let erased = lowerErasedCase cb onLeaf fc leaf lenv mScrutIdx "TUnit" (pure scrutTyTerm) alts tgt b0 in
            case filter (\case DefaultCase _ => False; _ => True) alts of
              [] => lowerMaybeDefault {alts} cb onLeaf fc leaf lenv (findDefault alts) tgt b0
              [ConCase cn _ [] sc] =>
                if classifyDataCon !(toFullNames cn) == Just DCMkUnit
                  then bindL (lowerTreeWith cb onLeaf fc leaf lenv sc tgt b0) $ \(Element end bodyOk) =>
                         ok (Element end (BrTree bodyOk))
                  else erased
              _ => erased
        where
          runFin1 : Loc -> (mDef : Maybe (CaseTree' t vars)) -> List (CaseAlt' t vars) ->
                    Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e)))
          runFin1 _ mDef [] =
            lowerMaybeDefault {alts} cb onLeaf fc leaf lenv mDef tgt b0
          runFin1 errLoc mDef (ConCase cn _ cargs sc :: rs) = do
            fullC <- toFullNames cn
            if classifyDataCon fullC /= Just DCFZ
              then bindL (runFin1 errLoc mDef rs) $ \(Element end restOk) =>
                     ok (Element end (BrStep restOk))
              else bindL (refineEnvForCtor fc lenv scrutTyTerm fullC (replicate (length cargs) VErased) b0) $ \case
                Nothing => ok (Element (CrashAt CrashPremiseFalse errLoc, b0) (BrCrash errLoc))
                Just (refEnv, vals', _, _, b1) =>
                  bindL (bindCaseVars fc fullC cargs vals' refEnv) $ \env' =>
                  bindL (lowerTreeWith cb onLeaf fc leaf env' sc tgt b1) $ \(Element end bodyOk) =>
                    ok (Element end (BrTree bodyOk))
          runFin1 errLoc mDef (_ :: rs) =
            bindL (runFin1 errLoc mDef rs) $ \(Element end restOk) =>
              ok (Element end (BrStep restOk))

      dispatchUnionMember : (sid : Nat) -> SumInfo -> Ty ->
                            Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e)))
      dispatchUnionMember sid sinfo innerTy =
        case unionMember innerTy sinfo of
          Just uci =>
            let isSole = case sinfo.ctors of [_] => True; _ => False in
            bindL (pure (emitSelectMember (fcToLoc fc) isSole uci scrutUid b0)) $ \(u, b1) =>
            bindL (lowerRuntimeCase cb onLeaf fc leaf lenv Nothing u innerTy Nothing scrutTyTerm alts tgt b1) $ \(Element end innerOk) =>
              ok (Element end (BrStep innerOk))
          Nothing => failE (refuse RefUnsupported fc ("cannot select " ++ show innerTy ++ " in union sum#" ++ show sinfo.sumId)
                              "refine the type index before matching the value")

      finishExhaustiveSwitch : (fullCount : Nat) -> (mDef : Maybe (CaseTree' t vars)) ->
                               Maybe Integer -> (arms : List (Integer, RegionId)) -> (b : FnBuilder) ->
                               Core (Either FrontErr (List (Integer, RegionId), RegionId, FnBuilder))
      finishExhaustiveSwitch fullCount mDef knownKey arms b =
        case closedSwitch fullCount arms of
          Just (OmitArm rest defR _ _) => ok (rest, defR, b)
          Nothing =>
            let effDef = if maybe False (\k => any ((== k) . fst) arms) knownKey then Just Impossible else mDef in
            bindL (buildDefaultArm {alts} cb onLeaf fc leaf lenv effDef tgt b) $ \(defR, b') =>
              ok (arms, defR, b')

      unionConTy : KnownDataCon -> Maybe Ty
      unionConTy DCMkUnit = Just TUnit
      unionConTy DCTrue   = Just TBool
      unionConTy DCFalse  = Just TBool
      unionConTy DCZ      = Just TBig
      unionConTy DCS      = Just TBig
      unionConTy _        = Nothing

      dispatchByTy : (sty : Ty) ->
                     Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt b0 e)))
      dispatchByTy TUnit = lowerUnitCase
      dispatchByTy TBool = do
        mSh <- shellHeadCtor mShell
        let knownKey = boolKey (mSh >>= classifyDataCon)
        bindL (lowerBoolArms knownKey [] alts b0) $ \(Element (arms, b1) armsOk) =>
          bindL (finishExhaustiveSwitch 2 (findDefault alts) knownKey arms b1) $ \(kept, defR, bEnd) =>
            ok (Element (BranchOn scrutUid kept defR, bEnd) (BrSwitch armsOk))
      dispatchByTy TBig =
        if hasConAlt alts
          then lowerNatCase cb onLeaf fc leaf lenv mScrutIdx scrutUid mShell scrutTyTerm alts tgt b0
          else lowerNonScrutConstCases {alts} cb onLeaf fc leaf lenv scrutUid TBig (constAltsOf alts) (findDefault alts) tgt b0
      dispatchByTy (TSum sid) =
        bindL (lookupSumInfo sid) $ \case
          Nothing    => failE (refuse RefUnsupported fc ("unknown sum#" ++ show sid ++ " in case") "report this issue")
          Just sinfo =>
            if sinfo.isUnion
              then case find (\case DefaultCase _ => False; _ => True) alts of
                Just (ConCase cn _ _ _) => do
                  fullC <- toFullNames cn
                  let dc = classifyDataCon fullC
                  case dc >>= unionConTy of
                    Just uTy => dispatchUnionMember sid sinfo uTy
                    Nothing  => if dc == Just DCFZ || dc == Just DCFS
                      then bindL (coerceUnionVal fc scrutUid (TSum sid) TBig b0) $ \(u, b1) =>
                           bindL (lowerRuntimeCase cb onLeaf fc leaf lenv Nothing u TBig Nothing scrutTyTerm alts tgt b1) $ \(Element end innerOk) =>
                             ok (Element end (BrStep innerOk))
                      else bindL (lowerTypeTerm fc (substStaticEnv lenv scrutTyTerm)) $ \case
                        ty@(TSum _) => dispatchUnionMember sid sinfo ty
                        ty => failE (refuse RefUnsupported fc ("cannot match " ++ show fullC ++ " on " ++ show ty)
                                       "refine the type index before matching the value")
                Just (ConstCase c _) => dispatchUnionMember sid sinfo (maybe (TSum sid) primTypeToTy (primType c))
                _ => lowerMaybeDefault {alts} cb onLeaf fc leaf lenv (findDefault alts) tgt b0
              else case sinfo.ctors of
                [ci] => lowerSoleCtor ci (findDefault alts) alts
                _ => do
                  mSh <- shellHeadCtor mShell
                  Right mShInfo <- maybe (ok Nothing) (resolveSumCtor fc sinfo) mSh | Left err => failE err
                  let mShId = map (\(ci, _, _) => ci.ctorId) mShInfo
                  bindL (pure (checkE (emitTag (fcToLoc fc) scrutUid b0))) $ \(Element (tagUid, b1) tagOk) =>
                    bindL (lowerSumArms sinfo mShId [] alts b1) $ \(Element (arms, b2) armsOk) =>
                    bindL (finishExhaustiveSwitch (length sinfo.ctors) (findDefault alts) (map cast mShId) arms b2) $ \(kept, defR, bEnd) =>
                      ok (Element (BranchOn tagUid kept defR, bEnd) (BrSumSwitch tagOk armsOk))
      dispatchByTy sty =
        if hasConAlt alts && isJust (tyFinBound sty)
          then lowerFinCase cb onLeaf fc leaf lenv mScrutIdx scrutUid sty mShell scrutTyTerm alts tgt b0
        else if isScrutTyBool sty
          then bindL (lowerIntArms [] alts b0) $ \(Element (arms, b1) armsOk) =>
               bindL (buildDefaultArm {alts} cb onLeaf fc leaf lenv (findDefault alts) tgt b1) $ \(defR, b2) =>
                 ok (Element (BranchOn scrutUid arms defR, b2) (BrSwitch armsOk))
        else lowerNonScrutConstCases {alts} cb onLeaf fc leaf lenv scrutUid sty (constAltsOf alts) (findDefault alts) tgt b0

  lowerTreeWith : {0 world : CheckedWorld} -> {0 t : Scoped} -> {0 mode : LeafMode world t} ->
                  LowerCallbacks world -> LeafLower world t mode -> FC -> Leaves t ->
                  (lenv : LocalEnv vars) -> (tree : CaseTree' t vars) ->
                  (tgt : LowerTarget) -> (b0 : FnBuilder) ->
                  LowerM {world} (Subset RegionEnd (\e => TreeEnd' world mode lenv tree tgt b0 e))
  lowerTreeWith _ onLeaf fc leaf lenv (STerm cl rhs) tgt b0 =
    onLeaf.runLeaf fc cl lenv rhs tgt b0
  lowerTreeWith _ _ fc _ _ Unmatched _ b0 =
    bindL (emitUnmatchedCrashProof fc b0) $ \(Element end uOk) =>
      ok (Element end (TreeUnmatched uOk))
  lowerTreeWith _ _ fc _ _ Impossible _ b0 = do
    st <- get LSt
    let loc = crashLoc st fc
    ok (Element (CrashAt CrashPremiseFalse loc, b0) (TreeImpossible loc))
  lowerTreeWith cb onLeaf fc leaf lenv (Case {name = nm} idx p scrutTyLeaf alts) tgt b0 =
    let scrutTyAct : Core (Term vars)
        scrutTyAct = do st0 <- leafTerm leaf scrutTyLeaf; pure (replace {p = Term} (appendNilRightNeutral vars) st0)
    in case lookupLocalProof idx lenv p of
      Element (VStatic sTm) looked => do
        val <- evaluateIn ReturnsEvery Env.empty sTm
        let unevaluated : String -> Core (Either FrontErr (Subset RegionEnd (\e => TreeEnd' world mode lenv (Case {name = nm} idx p scrutTyLeaf alts) tgt b0 e)))
            unevaluated origin = do
              let erased = bindL (lowerErasedCase cb onLeaf fc leaf lenv (Just idx) origin scrutTyAct alts tgt b0) $ \(Element end brOk) =>
                             ok (Element end (TreeCase looked brOk))
              False <- pure (holdsUnknown sTm) | True => erased
              TType {} <- normaliseHead (substStaticEnv lenv !scrutTyAct) | _ => erased
              bindL (lowerStaticCase {fullAlts = alts} cb onLeaf fc leaf lenv val alts tgt b0) $ \(Element end brOk) =>
                ok (Element end (TreeCase looked brOk))
        case val of
          NErased _ _ =>
            bindL (lowerErasedCase cb onLeaf fc leaf lenv (Just idx) "VStatic/NErased" scrutTyAct alts tgt b0) $ \(Element end brOk) =>
              ok (Element end (TreeCase looked brOk))
          NApp {} => unevaluated "VStatic/NApp"
          NForce {} => unevaluated "VStatic/NForce"
          _ =>
            bindL (lowerStaticCase {fullAlts = alts} cb onLeaf fc leaf lenv val alts tgt b0) $ \(Element end brOk) =>
              ok (Element end (TreeCase looked brOk))
      Element (VStaticCap capTm capVals) looked => do
        consumer <- activeFn <$> get LSt
        selector <- selectsField leaf idx alts
        let matchCapTerm : {0 bvars : Scope} -> List Name -> LocalEnv bvars -> Term bvars -> (bx : FnBuilder) ->
                           Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt bx e)))
            matchCapTerm seen bEnv bTm bx =
              let fallback : Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt bx e)))
                  fallback = do
                    st <- scrutTyAct
                    let domain = substStaticEnv lenv st
                    let runtime = bindL (lowerTypeTerm fc domain) $ \sTy =>
                                  bindL (lowerExprU cb fc bEnv bTm sTy bx) $ \(u, b1) =>
                                  bindL (inFunction consumer (lowerRuntimeCase cb onLeaf fc leaf lenv Nothing u sTy Nothing st alts tgt b1)) $ \(Element end brOk) =>
                                    ok (Element end (BrStep brOk))
                    LNil <- pure bEnv | _ => runtime
                    TType {} <- normaliseHead domain | _ => runtime
                    ty <- evaluateIn ReturnsEvery Env.empty bTm
                    inFunction consumer (lowerStaticCase {fullAlts = alts} cb onLeaf fc leaf lenv ty alts tgt bx)
                  bindCapLet : {0 x : Name} -> RigCount -> Term bvars -> Term bvars -> Term (x :: bvars) ->
                               Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt bx e)))
                  bindCapLet rig val ty sc =
                    if selector
                      then bindL (bindLocalArg cb fc bEnv rig val ty bx) $ \(lv, b1) =>
                           bindL (matchCapTerm seen (LCons lv bEnv) sc b1) $ \(Element end innerOk) =>
                             ok (Element end (BrStep innerOk))
                      else fallback
              in case bTm of
                As _ _ _ p                      => matchCapTerm seen bEnv p bx
                TForce _ _ (TDelay _ _ _ inner) => matchCapTerm seen bEnv inner bx
                Bind _ _ (Let _ rig val ty) sc  => bindCapLet rig val ty sc
                Bind _ _ (PLet _ rig val ty) sc => bindCapLet rig val ty sc
                _ =>
                  let (h, hArgs) = unwindApp bTm in
                  case h of
                    Ref _ (DataCon tag ar) dname => do
                      fullD <- toFullNames dname
                      let matchAlt : List (CaseAlt' t vars) ->
                                     Core (Either FrontErr (Subset RegionEnd (\e => BranchEnd world mode lenv alts tgt bx e)))
                          matchAlt [] =
                            bindL (inFunction consumer (emitUnmatchedCrashProof fc bx)) $ \(Element end uOk) =>
                              ok (Element end (BrUnmatched uOk))
                          matchAlt (DefaultCase sc :: _) =
                            bindL (inFunction consumer (lowerTreeWith cb onLeaf fc leaf lenv sc tgt bx)) $ \(Element end bodyOk) =>
                              ok (Element end (BrTree bodyOk))
                          matchAlt (ConCase cname t cargs sc :: rest) = do
                            fullC <- toFullNames cname
                            if fullD == fullC
                              then do
                                Just mask <- constructorMask fullC tag | _ => fallback
                                True <- pure (t == tag && ar == length hArgs && ar == length mask) | False => fallback
                                fVals <- traverse (storedField fc bEnv) (zip mask hArgs)
                                bindL (bindCaseVars fc fullC cargs fVals lenv) $ \env' =>
                                  bindL (inFunction consumer (lowerTreeWith cb onLeaf fc leaf env' sc tgt bx)) $ \(Element end bodyOk) =>
                                    ok (Element end (BrTree bodyOk))
                              else matchAlt rest
                          matchAlt (_ :: rest) = matchAlt rest
                      matchAlt alts
                    Bind _ _ (Lam _ rig _ domTy) sc =>
                      case (selector, hArgs) of
                        (True, a :: as) =>
                          bindL (bindLocalArg cb fc bEnv rig a domTy bx) $ \(lv, b1) =>
                          bindL (matchCapTerm seen (LCons lv bEnv) (foldl (\acc, x => App fc acc x) sc (map weaken as)) b1) $ \(Element end innerOk) =>
                            ok (Element end (BrStep innerOk))
                        _ => fallback
                    Local _ _ bIdx bp =>
                      if not selector then fallback
                      else case lookupLocal bIdx bEnv bp of
                        VStatic sTm =>
                          let (sh, shArgs) = unwindApp sTm in
                          matchCapTerm seen bEnv
                            (foldl (\acc, x => App fc acc x) (weakenClosed bEnv sh) (map (weakenClosed bEnv) shArgs ++ hArgs)) bx
                        VStaticCap cTm cVals =>
                          peelCapLams bEnv (weakenClosed bEnv cTm) cVals hArgs $ \e', t', a' =>
                            matchCapTerm seen e' (foldl (\acc, x => App fc acc x) t' a') bx
                        _ => fallback
                    Ref rfc Func fn => do
                      True <- pure selector | False => fallback
                      fullN <- toFullNames fn
                      False <- pure (opaqueProducer seen fullN) | True => fallback
                      defs <- get Ctxt
                      Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => fallback
                      PMDef _ pmArgs pmBody <- pure gdef.definition | _ => fallback
                      Nothing <- passage fullN gdef | Just _ => fallback
                      False <- isCertifiedCrossingHead fullN | True => fallback
                      let ar = length pmArgs
                      True <- pure (length hArgs >= ar) | False => fallback
                      let (callArgs, extraArgs) = splitAt ar hArgs
                          callFc = if rfc == EmptyFC then fc else rfc
                      True <- canApplyBefore gdef callArgs extraArgs | False => fallback
                      bindL (partitionCallArgs callFc ar gdef callArgs bEnv) $ \(params, rtTerms) =>
                        bindL (paramClasses callFc params.steps) $ \pClasses =>
                          let prepExtra : Core (Either FrontErr (Maybe (List ParamClass, List RtArg)))
                              prepExtra = if isNil extraArgs then ok (Just ([], []))
                                          else bindL (classifyArgs Nothing callFc (length extraArgs) !(unopened params.result) (map (, Nothing) extraArgs) bEnv) $ \(_, extra, exRt) =>
                                               bindL (paramClasses callFc extra.steps) $ \exC =>
                                                 ok (if length exC == length extraArgs then Just (exC, exRt) else Nothing)
                          in bindL prepExtra $ \case
                               Nothing => fallback
                               Just (exClasses, exRtTerms) =>
                                 bindL (lowerRtArgList cb callFc rtTerms (map fst (runtimeParams pClasses)) bx) $ \(rtUids, bx1) =>
                                 bindL (lowerRtArgList cb callFc exRtTerms (map fst (runtimeParams exClasses)) bx1) $ \(exUids, bx2) =>
                                 bindL (bindPmArgs callFc pmArgs pClasses rtUids) $ \pmEnv =>
                                 bindL (paramLocals callFc exClasses exUids) $ \extraVals => do
                                   st0 <- get LSt
                                   let current = functionScope fullN gdef (sourceAt st0 callFc gdef) gdef.type ar
                                       bodyFc = if gdef.location == EmptyFC then callFc else gdef.location
                                       runCapLeaf : {0 pmT : Scoped} -> Leaves pmT -> LeafLower world pmT (CapLeaf mode lenv alts tgt)
                                       runCapLeaf pmLeaf = MkLeafLower (\_, cl, leafEnv, leafRhs, _, bLeaf => do
                                           leafTm0 <- leafTerm pmLeaf leafRhs
                                           let scopeOf : {0 xs : Scope} -> LocalEnv xs -> Term (xs ++ Scope.empty) -> Term xs
                                               scopeOf {xs} _ tm = replace {p = Term} (appendNilRightNeutral xs) tm
                                           pushExtraArgs callFc leafEnv (scopeOf leafEnv leafTm0) extraVals $ \appEnv, appTm =>
                                             bindL (matchCapTerm (fullN :: seen) appEnv appTm bLeaf) $ \(Element end capOk) =>
                                               ok (Element end (TreeCapLeaf {cl} capOk)))
                                   inFunction current $ walkTree pmBody (\pmLeaf, pmTree =>
                                     bindL (lowerTreeWith cb (runCapLeaf pmLeaf) bodyFc pmLeaf pmEnv pmTree tgt bx2) $ \(Element end innerOk) =>
                                          ok (Element end (BrCapUnfold innerOk)))
                    _ => fallback
        formed <- if isNil capVals then formedConstructor [] capTm else pure Nothing
        let (path, obj) = fromMaybe ([], capTm) formed
        bindL (inFunction ({ curFnNames := [], selectors := [] } consumer) $ peelCapLams LNil obj capVals [] $ \extEnv, bodyTm, _ =>
                 matchCapTerm path extEnv bodyTm b0) $ \(Element end brOk) =>
          ok (Element end (TreeCase looked brOk))
      Element VErased looked =>
        bindL (lowerErasedCase cb onLeaf fc leaf lenv (Just idx) "VErased" scrutTyAct alts tgt b0) $ \(Element end brOk) =>
          ok (Element end (TreeCase looked brOk))
      Element (VRefined uid ty sh) looked => do
        st <- scrutTyAct
        bindL (lowerRuntimeCase cb onLeaf fc leaf lenv (Just idx) uid ty (Just sh) st alts tgt b0) $ \(Element end brOk) =>
          ok (Element end (TreeCase looked brOk))
      Element (VRuntime uid ty) looked => do
        st <- scrutTyAct
        bindL (lowerRuntimeCase cb onLeaf fc leaf lenv (Just idx) uid ty Nothing st alts tgt b0) $ \(Element end brOk) =>
          ok (Element end (TreeCase looked brOk))

||| Single-pass proof-carrying lowering from a projected `CaseTree` directly
||| to its sealed `BuiltBody`.
export
runTree : {0 w : CheckedWorld} -> {0 vs : Scope} ->
          LowerCallbacks w -> FC -> (env : LocalEnv vs) -> (tree : CaseTree vs) ->
          (tgt : LowerTarget) -> (b0 : FnBuilder) ->
          LowerM {world = w} (Subset BuiltBody (\g => TreeBody w env tree tgt b0 g))
runTree cb fc env tree tgt b0 =
  let live : Leaves Term = MkLeaves (\tm => pure (ownScope tm)) (\tm => pure (resultHead tm))
      leafLower : LeafLower w Term DirectLeaf
      leafLower = MkLeafLower (\lfc, cl, lenv, rhs, ltgt, lb0 =>
        bindL (cb.lowerTailU lfc lenv rhs ltgt lb0) $ \(Element end bodyOk) =>
          ok (Element end (TreeLeaf {cl} bodyOk)))
  in bindL (lowerTreeWith cb leafLower fc live env tree tgt b0) $ \(Element end lowered) =>
     bindL (pure (finishRootProofE end)) $ \(Element body closed) =>
       ok (Element body (SealedTree lowered closed))
