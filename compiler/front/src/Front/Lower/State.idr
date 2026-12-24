-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared lowering state, monad, registries, and cross-module callbacks.
module Front.Lower.State

import Algebra
import Core.Context
import Core.Core
import Core.Env
import Core.Evaluation
import Core.FC
import Core.Name
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Normalise
import Core.Primitives.Names
import Core.TT.Primitive
import Core.TT.Term
import Core.Value
import Data.Buffer
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.String
import public Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Prims.Types
import Hash.KT128
import public Idris.Syntax
import Libraries.Data.ANameMap
import Libraries.Data.IntMap
import Libraries.Data.StringMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

public export
record SumInfo where
  constructor MkSumInfo
  sumId   : Nat
  tyName  : Name
  ctors   : List CtorInfo
  isUnion : Bool

||| Condition under which a parametric receipt or action wrapper lowers to a
||| zero-wrapper unit-state representation (`TokAlwaysUnit` for `IORes`/`IO`/`Core`;
||| `TokParamUnit tyParamIdx dconParamIdx` for `STRes () a`/`ST () a`).
public export
data UnitTokenCond
  = TokAlwaysUnit
  | TokParamUnit Nat Nat

||| Non-indexed single-constructor receipt pairing an unrestricted payload with
||| a linear state token (such as `PrimIO.IORes` or `Linear.ST.STRes`).
public export
record ReceiptSpec where
  constructor MkReceiptSpec
  tyConName  : Name
  dconName   : Name
  numParams  : Nat
  dconArity  : Nat
  valIdx     : Nat
  tokIdx     : Nat
  paramBinds : List (Nat, Nat)
  tokenCond  : UnitTokenCond

||| Non-indexed single-constructor wrapper over a unit-state action
||| (such as `Core.Core.Core`, `Control.Monad.ST.ST`, or `Linear.ST.ST`).
public export
record IONewtypeSpec where
  constructor MkIONewtypeSpec
  tyConName  : Name
  dconName   : Name
  numParams  : Nat
  fieldIdx   : Nat
  paramBinds : List (Nat, Nat)
  tokenCond  : UnitTokenCond

||| Pure unwrap (`runCore act`) or state-execution (`execST act st`) function
||| on a unit-state action newtype.
public export
data IOUnwrapKind
  = IOUnwrap Nat Nat (Maybe Nat)
  | IOExec   Nat Nat Nat (Maybe Nat)

||| Recognized unit-state monadic bind (`io_bind`, `Prelude.IO.(>>=)`, `Linear.ST.stBind`).
public export
record IOBindSpec where
  constructor MkIOBindSpec
  bindArity     : Nat
  actArgIdx     : Nat
  contArgIdx    : Nat
  mUnitParamIdx : Maybe Nat

||| Explicit lifecycle state of a specialized or synthetic function entry.
||| Pending entries let recursive calls bind to the registered signature without
||| rebuilding the body; rejected entries fail fast without retrying.
public export
data SpecStatus
  = SpecPending FnInfo
  | SpecResolved FnInfo
  | SpecRejected FrontErr

public export
data StaticArg
  = SAErased
  | SAUnbound
  | SARuntime (Maybe ClosedTerm)
  | SAStatic ClosedTerm
  | SACap ClosedTerm (List Ty)

-- A function name selects a bucket by interned identity. Every comparison
-- inside the bucket uses exact operands, capture layouts, origin and mode.
-- A pending reservation and its completed body use the same immutable key.
public export
Operand : Type
Operand = (String, List Ty, List KeyNode)

public export
operand : StaticArg -> Operand
operand SAErased = ("erased", [], [])
operand SAUnbound = ("unbound", [], [])
operand (SARuntime Nothing) = ("runtime", [], [])
operand (SARuntime (Just t)) = ("singleton", [], termKey t)
operand (SAStatic t) = ("static", [], termKey t)
operand (SACap t fields) = ("closure", fields, termKey t)

public export
SpecInputs : Type
SpecInputs = (Bool, Maybe (String, Nat, Nat), List Operand)

public export
SpecKey : Type
SpecKey = (Name, SpecInputs)

public export
Specializations : Type
Specializations = NameMap (SortedMap SpecInputs SpecStatus)

export
Ord Ty where
  compare = compareTy

public export
RelevanceKey : Type
RelevanceKey = ((Name, Bool), List (Nat, List KeyNode))

public export
TypeArguments : Type
TypeArguments = List (List KeyNode)

public export
data LayoutVisit = Initial TypeArguments | Extended TypeArguments

public export
SumKey : Type
SumKey = Either (List KeyNode) (Name, Either (List Ty) TypeArguments)

public export
ApplyKey : Type
ApplyKey = (Nat, Either (List KeyNode) (Ty, Bits8), Ty)

export
lookupSpec : SpecKey -> Specializations -> Maybe SpecStatus
lookupSpec (n, key) table = NameMap.lookup n table >>= SortedMap.lookup key

export
putSpec : SpecKey -> SpecStatus -> Specializations -> Specializations
putSpec (n, key) status table =
  let bucket = fromMaybe SortedMap.empty (NameMap.lookup n table)
  in NameMap.insert n (SortedMap.insert key status bucket) table

public export
data ParamClass
  = PStatic ClosedTerm
  | PUnbound
  | PStaticCap ClosedTerm (List Ty)
  | PErased
  | PRuntime Ty OwnershipMode (Maybe ClosedTerm)

public export
record PolyMember where
  constructor MkPolyMember
  pmCtor   : CtorInfo
  pmCapTm  : ClosedTerm
  pmCapKey : List KeyNode
  pmFc     : FC

public export
record PolyApplySite where
  constructor MkPolyApplySite
  function   : FnInfo
  paPolySid  : Nat
  paFc       : FC
  paArgument : Either ClosedTerm Ty
  paDoneCnt  : Nat

public export
record ArgGrowth where
  constructor MkArgGrowth
  argument   : StaticArg
  termNodes  : Nat
  subKey     : List KeyNode
  chainDepth : Nat

public export
SpecStack : Type
SpecStack = NameMap (List (List ArgGrowth))

-- Pattern matching and primitive admission consult the same lexical
-- function, whether it is named or exposed inside a selector.
public export
record FnScope where
  constructor MkFnScope
  inUserCode  : Bool
  inDecEqCore : Bool
  userCallFc  : Maybe FC
  diagCallFc  : Maybe FC
  inCovering  : Bool
  curFnTy     : Maybe ClosedTerm
  curFnArity  : Nat

||| Call-site origin split into runtime crash attribution (only carried when the
||| specialization key fixes that site) and enclosing user site for diagnostics.
public export
record CallOrigin where
  constructor MkCallOrigin
  inUser  : Bool
  crashFc : Maybe FC
  diagFc  : Maybe FC

-- Derive forwarding only from a complete, sealed, single-entry body.
-- The only executable operands are the action and (in sequence) its
-- delayed successor. All other operations and all other uses reject.
public export
data ActionFlow = SameAction | RunAction | RunThen

export total
inspectAction : StringMap ActionFlow -> ClosTable -> FnGraph -> Maybe ActionFlow
inspectAction previous table g = do
  [r] <- pure g.regions | _ => Nothing
  [] <- pure r.decls | _ => Nothing
  case (r.args, g.nodes) of
    ([a], [exit]) => do
      TClosure _ <- pure a.argTy | _ => Nothing
      True <- pure (ends r [] exit a.argId) | _ => Nothing
      case exit.instr of
        InstReturn => Just SameAction
        InstTailCall name => StringMap.lookup name previous
        _ => Nothing
    ([a], [copy, exit]) => do
      InstCall name <- pure copy.instr | _ => Nothing
      SameAction <- StringMap.lookup name previous | _ => Nothing
      True <- pure (copy.src == [a.argId] && ends r [copy.nodeId] exit copy.nodeId) | _ => Nothing
      InstTailCall next <- pure exit.instr | _ => Nothing
      StringMap.lookup next previous
    ([a], [world, app, exit]) => do
      True <- pure (runs world a.argId a.argTy app g.retTy &&
                    ends r [app.nodeId] exit app.nodeId && exit.instr == InstReturn) | _ => Nothing
      Just RunAction
    ([a, b], [world, app, force, next, exit]) => do
      True <- pure (a.argMode == Owned && b.argMode == Owned) | _ => Nothing
      InstMemoForce _ <- pure force.instr | _ => Nothing
      True <- pure (runs world a.argId a.argTy app TUnit &&
                    b.argTy == TMemo force.ty && force.src == [b.argId] &&
                    runs world force.nodeId force.ty next g.retTy &&
                    ends r [app.nodeId, force.nodeId, next.nodeId] exit next.nodeId &&
                    exit.instr == InstReturn) | _ => Nothing
      Just RunThen
    _ => Nothing
  where
    ends : RegionNode -> List UOpId -> UOpNode -> UOpId -> Bool
    ends r ops exit arg = r.stmts == ops && r.term == exit.nodeId && exit.src == [arg]

    runs : UOpNode -> UOpId -> Ty -> UOpNode -> Ty -> Bool
    runs world arg (TClosure cid) app ret =
      case lookupClosHandle cid table of
        Just h => h.closBinder == RuntimeBinder TUnit Owned && h.retTy == ret &&
                  world.instr == InstConst CUnit && isNil world.src && world.ty == TUnit &&
                  app.instr == InstApply &&
                  app.src == [arg, world.nodeId] && app.ty == ret
        Nothing => False
    runs _ _ _ _ _ = False

public export
record ConsShape where
  constructor MkConsShape
  ctorName : Name
  ctorArity, aPos, headPos, tailPos : Nat

public export
record CarrierInfo where
  constructor MkCarrierInfo
  carrierTy, carrierNil : Name
  carrierCons : ConsShape

-- Never shared between lowering contexts. Each key pairs the producer's
-- verified dependency closure with the carrier's, without folding either away.
public export
record SeqCache where
  constructor MkSeqCache
  modules : SortedMap ModuleIdent (Maybe Digest)
  owners : Maybe (SortedMap Namespace (List Name))
  ordinary : NameMap ()
  layouts : SortedMap (Name, Digest, Digest) (Name, ConsShape, CarrierInfo)
  conversions : SortedMap (Name, Digest) (Maybe Nat)

public export
emptySeqCache : SeqCache
emptySeqCache = MkSeqCache empty Nothing NameMap.empty empty empty

public export
record LowerState where
  constructor MkLowerState
  scratchBuf  : Buffer
  nextSum     : Nat
  sumIdMap    : SortedMap SumKey Nat
  openSums    : NameMap (List LayoutVisit)
  sumInfos    : IntMap SumInfo
  closTable   : ClosTable
  nextFn      : Nat
  fnMap       : StringMap SpecStatus
  instances   : Specializations
  fnGraphs    : IntMap FnGraph
  actionFlows : StringMap ActionFlow
  specStack   : SpecStack
  userMods    : List ModuleIdent
  activeFn    : FnScope
  relParamMap : SortedMap RelevanceKey NatSet
  fnRelParamMap : NameMap (Maybe (Nat, NatSet))
  hoParamMap  : NameMap NatSet
  mayExistentialMap : NameMap Bool
  existentialMap    : SortedMap (Name, TypeArguments) Bool
  trustedMap  : NameMap Bool
  traceLower  : Bool
  polyTys          : IntMap ClosedTerm
  polyMems         : IntMap (List PolyMember)
  polySites        : SortedMap ApplyKey PolyApplySite
  premiseSites     : IntMap Sites
  rustImports      : RustRegistry
  receiptTyMap     : NameMap (Maybe ReceiptSpec)
  receiptConMap    : NameMap (Maybe ReceiptSpec)
  ioNewtypeTyMap   : NameMap (Maybe IONewtypeSpec)
  ioNewtypeConMap  : NameMap (Maybe IONewtypeSpec)
  ioUnwrapFnMap    : NameMap (Maybe IOUnwrapKind)
  ioBindFnMap      : NameMap (Maybe IOBindSpec)
  inlineAcyclicMap : NameMap Bool
  constructorTypes : NameMap ClosedTerm
  seqCache : SeqCache

export
initialLowerState : Buffer -> List ModuleIdent -> Bool -> RustRegistry -> LowerState
initialLowerState buf mods tracing imports =
  MkLowerState buf 0 empty NameMap.empty empty emptyClosTable 0 empty NameMap.empty
    empty empty NameMap.empty mods (MkFnScope True False Nothing Nothing False Nothing 0)
    empty NameMap.empty NameMap.empty NameMap.empty empty NameMap.empty tracing empty empty empty empty
    imports NameMap.empty NameMap.empty NameMap.empty NameMap.empty NameMap.empty
    NameMap.empty NameMap.empty NameMap.empty emptySeqCache

public export
data LSt : Type where

public export
LowerM : Type -> Type
LowerM a = {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
           {auto ls : Ref LSt LowerState} -> Core (Either FrontErr a)

||| Callback interface breaking circularity across `Hooks`, `Case`, `Expr`, and `Lower`.
public export
record LowerCallbacks where
  constructor MkCallbacks
  cbEnsureFn    : {0 vs : Scope} -> FC -> Name -> List StaticArg -> LocalEnv vs -> List (Term vs) -> LowerM FnInfo
  cbEnsureFnIO  : {0 vs : Scope} -> FC -> Name -> List StaticArg -> LocalEnv vs -> List (Term vs) -> LowerM FnInfo
  cbLowerExpr   : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> Ty ->
                  FnBuilder -> LowerM (UOpId, FnBuilder)
  cbLowerTail   : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars ->
                  LowerTarget -> FnBuilder -> LowerM RegionEnd
  cbLowerExecIO : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> Ty ->
                  FnBuilder -> LowerM (UOpId, FnBuilder)
  cbLowerInlineIO : {0 vars : Scope} -> FC -> LocalEnv vars -> Name -> List (Term vars) ->
                    Nat -> FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
  cbTryRewriteExpr : {0 vars : Scope} -> FC -> Name -> List (Term vars) -> List StaticArg ->
                     LocalEnv vars -> List UOpId -> Ty -> FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
  cbTryRewriteTail : {0 vars : Scope} -> FC -> Name -> List (Term vars) -> List StaticArg ->
                     LocalEnv vars -> List UOpId -> Ty -> FnBuilder -> LowerM (Maybe RegionEnd)
  cbRecordPureCall : {0 vars : Scope} -> UOpId -> Name -> List (Term vars) -> List StaticArg ->
                     LocalEnv vars -> List UOpId -> Ty -> FnBuilder -> LowerM ()
  cbRecordPureCon  : {0 vars : Scope} -> UOpId -> Name -> List (Term vars) ->
                     LocalEnv vars -> List UOpId -> Ty -> FnBuilder -> LowerM ()
  cbRecordConst    : UOpId -> Constant -> Ty -> FnBuilder -> LowerM ()

public export
ok : a -> Core (Either FrontErr a)
ok = pure . Right

public export
failE : FrontErr -> Core (Either FrontErr a)
failE = pure . Left

public export
bindL : Core (Either FrontErr a) -> (a -> Core (Either FrontErr b)) -> Core (Either FrontErr b)
bindL m k = m >>= either (pure . Left) k

public export
finishSubRegionM : RegionEnd -> LowerM (RegionId, FnBuilder)
finishSubRegionM end = case finishSubRegion end of
  Right r  => ok r
  Left err => failE (ErrIO ("internal builder error: " ++ show err))

public export
finishRootM : RegionEnd -> LowerM FnGraph
finishRootM end = case finishRoot end of
  Right fg => ok fg
  Left err => failE (ErrIO ("internal builder error: " ++ show err))

public export
emitApplyHandleM : FC -> ClosHandle -> UOpId -> List UOpId -> FnBuilder -> LowerM (UOpId, FnBuilder)
emitApplyHandleM fc h clos args b = case emitApplyHandle h clos args b of
  Right r  => ok r
  Left err => failE (refuse RefType fc (show err)
                       "ensure closure application supplies the exact parameter arity")

public export
doubleToBits64 : {auto ls : Ref LSt LowerState} -> Double -> Core Bits64
doubleToBits64 d = get LSt >>= \st => coreLift (setDouble st.scratchBuf 0 d >> getBits64 st.scratchBuf 0)

public export
mangleIdent : String -> String
mangleIdent s = pack (map (\c => if isAlphaNum c || c == '_' then c else '_') (unpack s))

public export total
staticArgSize : StaticArg -> Nat
staticArgSize SAErased      = 0
staticArgSize SAUnbound     = 0
staticArgSize (SARuntime _) = 0
staticArgSize (SAStatic tm) = termSize tm
staticArgSize (SACap tm _)  = termSize tm

-- Substitution often leaves only a constructor spine. Such terms read
-- back unchanged except for expansion of indexed names. A local under
-- a binder still needs readback to restore its level and location.
data Readback = Unchanged | ExpandNames | Evaluate

nameWork : Name -> Readback
nameWork (Resolved _) = ExpandNames
nameWork _ = Unchanged

combineWork : Readback -> Readback -> Readback
combineWork Unchanged b = b
combineWork a Unchanged = a
combineWork ExpandNames ExpandNames = ExpandNames
combineWork _ _ = Evaluate

readbackWork : (applied : Bool) -> Term vars -> Readback
readbackWork _ (App _ f x) = case readbackWork True f of
  Evaluate => Evaluate
  work => combineWork work (readbackWork False x)
readbackWork False (Ref _ (TyCon Z) n) =
  -- A bare primitive type can read back as a constant or universe.
  case knownRoot n of
    Nothing => nameWork n
    Just _ => Evaluate
readbackWork _ (Ref _ (TyCon _) n) = nameWork n
readbackWork _ (Ref _ (DataCon _ _) n) = nameWork n
readbackWork False (PrimVal _ _) = Unchanged
readbackWork False (Erased _ Placeholder) = Unchanged
readbackWork False (Erased _ Impossible) = Unchanged
readbackWork False (TType _ n) = nameWork n
readbackWork False (TDelayed _ _ t) = readbackWork False t
readbackWork False (Bind _ _ (Pi _ _ (DefImplicit _) _) _) = Evaluate
readbackWork False (Bind _ _ (Pi _ _ _ dom) cod) = case readbackWork False dom of
  Evaluate => Evaluate
  work => combineWork work (readbackWork False cod)
readbackWork _ _ = Evaluate

public export
normaliseTypeTerm : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core ClosedTerm
normaliseTypeTerm tm = case readbackWork False tm of
  Unchanged => pure tm
  ExpandNames => toFullNames tm
  Evaluate => do
    defs <- get Ctxt
    v <- nfOpts (evaluationOf OfNormaliseTypes) defs Env.empty tm
    quote (clearDefs defs) Env.empty v >>= toFullNames

public export
unfoldPiSpine : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
unfoldPiSpine env tm = do
  defs <- get Ctxt
  v <- nfOpts (evaluationOf OfNormaliseTypes) defs env tm
  t <- quote (clearDefs defs) env v
  case t of
    Bind fc x b@(Pi {}) sc => Bind fc x b <$> unfoldPiSpine (b :: env) sc
    _ => pure t

public export
normaliseIn : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
normaliseIn env tm = do
  defs <- get Ctxt
  tmR <- toResolvedNames tm
  v <- nfOpts withAll defs env tmR
  quote (clearDefs defs) env v >>= toFullNames

public export
normaliseFullTerm : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core ClosedTerm
normaliseFullTerm = normaliseIn Env.empty

public export
evalClosedNat : Term vs -> Maybe Integer
evalClosedNat (Ref _ (DataCon _ _) dn)           = case knownRoot (dropAllNS dn) of Just KZ => Just 0; _ => Nothing
evalClosedNat (App _ (Ref _ (DataCon _ _) dn) x) = case knownRoot (dropAllNS dn) of Just KS => (+ 1) <$> evalClosedNat x; _ => Nothing
evalClosedNat (App _ (Ref _ Func fn) x)          = case knownRoot (dropAllNS fn) of Just KintegerToNat => evalClosedNat x; Just Kprim__integerToNat => evalClosedNat x; _ => Nothing
evalClosedNat (PrimVal _ (BI n))                 = if n >= 0 then Just n else Nothing
evalClosedNat (Erased _ (Dotted t))              = evalClosedNat t
evalClosedNat (As _ _ _ p)                       = evalClosedNat p
evalClosedNat _                                  = Nothing

public export
closedNatBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Integer)
closedNatBound (Erased _ Placeholder) = pure Nothing
closedNatBound (Erased _ Impossible)  = pure Nothing
closedNatBound tm = case evalClosedNat tm of
  Just n  => pure (Just n)
  Nothing => evalClosedNat <$> normaliseFullTerm tm

||| Normalise a closed type term and unfold a stuck `Func` head when present.
public export
normaliseHead : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core ClosedTerm
normaliseHead rawTy = do
  rawR <- case getFn rawTy of
            Ref _ Func _ => toResolvedNames rawTy
            _            => pure rawTy
  ty0 <- normaliseTypeTerm rawR
  case getFn ty0 of
    Ref _ Func _ => normaliseFullTerm ty0
    _            => pure ty0

public export
extractFinBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Integer)
extractFinBound rawTy = case unwindApp !(normaliseHead rawTy) of
  (Ref _ (TyCon _) tn, [nTm]) => if classifyTyConName !(toFullNames tn) == Just STFin then closedNatBound nTm else pure Nothing
  _ => pure Nothing

||| Mint or retrieve the family for one source binder and its result.
public export
ensureClosHandle : ClosBinder -> Ty -> LowerM ClosHandle
ensureClosHandle arg retTy = do
  st <- get LSt
  let (h, tbl') = mintClosHandle arg retTy st.closTable
  put LSt ({ closTable := tbl' } st)
  ok h

||| Resolve a registered closure family handle by ID, refusing unregistered IDs.
public export
requireClosHandle : FC -> Nat -> LowerM ClosHandle
requireClosHandle fc cid = do
  st <- get LSt
  case lookupClosHandle cid st.closTable of
    Just h  => ok h
    Nothing => failE (refuse RefType fc ("unregistered closure family clos#" ++ show cid)
                        "register closure signatures before constructing or applying closures")

public export
lookupSumInfo : Nat -> LowerM (Maybe SumInfo)
lookupSumInfo sid = ok . lookup (cast sid) . (.sumInfos) =<< get LSt

public export total
requireCtor : Loc -> IntMap SumInfo -> Nat -> Nat -> Either FrontErr CtorInfo
requireCtor loc sums sid cid = case lookup (cast sid) sums >>= Data.List.find (\ci => ci.ctorId == cid) . (.ctors) of
  Just ci => Right ci
  Nothing => Left (ErrDiag (MkDiag RefType ("missing constructor " ++ show cid ++ " of sum#" ++ show sid)
                             loc "check the generated constructor layout"))

public export
mkNS : {auto c : Ref Ctxt Defs} -> List String -> Core Namespace
mkNS segs = unsafeFoldNamespace . reverse <$> traverse intern segs

public export
isInterfaceTyCon : {auto s : Ref Syn SyntaxInfo} -> Name -> Core Bool
isInterfaceTyCon nm = (\syn => not (isNil (lookupName nm syn.ifaces))) <$> get Syn

fcModuleIdent : FC -> Maybe ModuleIdent
fcModuleIdent (MkFC (PhysicalIdrSrc mi) _ _)        = Just mi
fcModuleIdent (MkVirtualFC (PhysicalIdrSrc mi) _ _) = Just mi
fcModuleIdent _                                     = Nothing

public export total
isUserSite : List ModuleIdent -> Bool -> FC -> Bool
isUserSite umods inUser fc = maybe inUser (\mi => elem mi umods) (fcModuleIdent fc)

public export total
isUserFC : List ModuleIdent -> FC -> Bool
isUserFC umods = isUserSite umods False

isDecEqCoreNS : Name -> Bool
isDecEqCoreNS n = case nameNS n of [c, b, a] => a.text == "Decidable" && b.text == "Equality" && c.text == "Core"; _ => False

export total
isFromEqEscape : Name -> Bool
isFromEqEscape fullN = case nameNS fullN of [b, a] => a.text == "Decidable" && b.text == "Equality" && go fullN; _ => False
  where
    go : Name -> Bool
    go (NS _ n) = go n; go (Nested _ n) = go n
    go (UN (Basic i)) = i.text == "primitiveEq" || i.text == "primitiveNotEq"; go _ = False

export
sourceAt : LowerState -> FC -> GlobalDef -> CallOrigin
sourceAt st fc def =
  let user = isUserFC st.userMods def.location
      userCall = isUserFC st.userMods fc
      crash = if user then Nothing else if userCall then Just fc else st.activeFn.userCallFc
      diag  = if user then Nothing else if userCall then Just fc else maybe st.activeFn.diagCallFc Just st.activeFn.userCallFc
  in MkCallOrigin user crash diag

export
functionScope : Name -> GlobalDef -> CallOrigin -> ClosedTerm -> Nat -> FnScope
functionScope n def origin ty arity =
  let coveringFn = case def.totality.isCovering of IsCovering => True; _ => False
  in MkFnScope origin.inUser (isDecEqCoreNS n) origin.crashFc origin.diagFc coveringFn (Just ty) arity

public export total
pickCallFc : LowerState -> FC -> FC -> FC
pickCallFc st fc rfc = if rfc == EmptyFC || (isUserFC st.userMods fc && not (isUserFC st.userMods rfc)) then fc else rfc

-- Drop the root so transparent wrappers do not count as growth. Node
-- boundaries prevent a name or literal from matching another's spelling.
export total
properSubterm : List KeyNode -> List KeyNode -> Bool
properSubterm small (_ :: children) = seek children
  where
    seek : List KeyNode -> Bool
    seek [] = False
    seek xs@(_ :: rest) = isPrefixOf small xs || seek rest
properSubterm _ [] = False

||| Index the active path by exact name. Within a name each slot keeps
||| the longest chain, even when a nearer embedding has a shorter one.
public export total
enterSpecialization : Name -> List (StaticArg, Operand) -> SpecStack -> Either (Nat, StaticArg, StaticArg) SpecStack
enterSpecialization nm sArgs stack = do
  let active = fromMaybe [] (NameMap.lookup nm stack)
  row <- slots 0 sArgs active
  Right (NameMap.insert nm (row :: active) stack)
  where
    -- Rows are newest first. Keep the nearest parent on ties and ignore
    -- transparent wrappers whose canonical key did not change.
    choose : Nat -> List KeyNode -> Maybe ArgGrowth -> List ArgGrowth -> Maybe ArgGrowth
    choose size key best [] = best
    choose size key best (p :: _) =
      if p.termNodes > 0 && p.termNodes < size && maybe True (\b => p.chainDepth > b.chainDepth) best
         && properSubterm p.subKey key
        then Just p else best

    slots : Nat -> List (StaticArg, Operand) -> List (List ArgGrowth) -> Either (Nat, StaticArg, StaticArg) (List ArgGrowth)
    slots _ [] _ = Right []
    slots i ((a, _, _, key) :: args) rows =
      let size = staticArgSize a
          parent = foldl (choose size key) Nothing rows
          depth = maybe 0 (\p => S p.chainDepth) parent
      in case parent of
        Just (MkArgGrowth prev _ _ (S (S _))) => Left (i, prev, a)
        _ => (MkArgGrowth a size key depth ::) <$> slots (S i) args (map (drop 1) rows)

public export
isTrustedTotal : GlobalDef -> Bool
isTrustedTotal gdef =
  case (gdef.totality.isTerminating, gdef.totality.isCovering) of
    (IsTerminating, IsCovering) => not gdef.isEscapeHatch
    _                           => False

public export
crashLoc : LowerState -> FC -> Loc
crashLoc st fc =
  if not (isUserFC st.userMods fc) then fcToLoc (fromMaybe fc st.activeFn.userCallFc) else fcToLoc fc
