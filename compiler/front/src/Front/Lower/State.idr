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
import Core.TT.Term
import Core.Value
import Data.Buffer
import Data.List
import Data.Maybe
import Data.String
import public Front.Builder
import Front.Diag
import Front.Lower.Env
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
import UOp.Rust
import UOp.Typed
import UOp.Types

%default covering

public export
record CtorInfo where
  constructor MkCtorInfo
  ctorName     : Name
  ctorId       : Nat
  arity        : Nat
  erasedPos    : List Bool
  fieldTys     : List Ty
  isImpossible : Bool

public export
record SumInfo where
  constructor MkSumInfo
  sumId   : Nat
  tyName  : Name
  ctors   : List CtorInfo
  isUnion : Bool

public export
record FnInfo where
  constructor MkFnInfo
  fnIdx       : Nat
  mangledName : String
  paramTys    : List (Ty, OwnershipMode)
  retTy       : Ty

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
  | SARuntime (Maybe ClosedTerm)
  | SAStatic ClosedTerm
  | SACap ClosedTerm (List Ty)

public export
data ParamClass
  = PStatic ClosedTerm
  | PStaticCap ClosedTerm (List Ty)
  | PErased
  | PRuntime Ty OwnershipMode (List Bool) (Maybe ClosedTerm)

public export
record PolyMember where
  constructor MkPolyMember
  pmCtorId : Nat
  pmCapTm  : ClosedTerm
  pmCapTys : List Ty
  pmFc     : FC

public export
record PolyApplySite where
  constructor MkPolyApplySite
  paFnIdx    : Nat
  paName     : String
  paPolySid  : Nat
  paFc       : FC
  paArgSpecs : List (Either ClosedTerm Ty)
  paRetTy    : Ty
  paDoneCnt  : Nat

public export
record ArgGrowth where
  constructor MkArgGrowth
  termNodes  : Nat
  subKey     : String
  chainDepth : Nat

public export
SpecStack : Type
SpecStack = NameMap (List (List ArgGrowth))

public export
record LowerState where
  constructor MkLowerState
  scratchBuf  : Buffer
  nextSum     : Nat
  sumIdMap    : StringMap Nat
  sumInfos    : IntMap SumInfo
  closTable   : ClosTable
  nextFn      : Nat
  fnMap       : StringMap SpecStatus
  fnGraphs    : IntMap FnGraph
  specStack   : SpecStack
  userMods    : List ModuleIdent
  inUserCode  : Bool
  inDecEqCore : Bool
  bufSumId    : Maybe Nat
  relParamMap : StringMap NatSet
  trustedMap  : StringMap Bool
  userCallFc  : Maybe FC
  inCovering  : Bool
  traceLower       : Bool
  curFnTy          : Maybe ClosedTerm
  curFnArity       : Nat
  polyTys          : IntMap ClosedTerm
  polyMems         : IntMap (List PolyMember)
  polySites        : StringMap PolyApplySite
  rustImports      : List RustLeaf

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
  cbEnsureFn    : FC -> Name -> List StaticArg -> LowerM FnInfo
  cbEnsureFnIO  : FC -> Name -> List StaticArg -> LowerM FnInfo
  cbLowerExpr   : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> Ty ->
                  FnBuilder -> LowerM (UOpId, FnBuilder)
  cbLowerTail   : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars ->
                  LowerTarget -> FnBuilder -> LowerM RegionEnd
  cbLowerExecIO : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> Ty ->
                  FnBuilder -> LowerM (UOpId, FnBuilder)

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

||| Declared parameter ownership forwarded from Idris QTT multiplicity:
||| quantity-1 (`isLinear`) on a managed type becomes `Unique`; unmanaged
||| scalars (such as `%World`/`TUnit`) and unrestricted parameters are `Owned`.
public export total
paramOwnership : RigCount -> Ty -> OwnershipMode
paramOwnership rig ty = if isLinear rig && isManagedTy ty then Unique else Owned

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

public export
showStaticArgKey : StaticArg -> String
showStaticArgKey SAErased              = "@ER"
showStaticArgKey (SARuntime Nothing)   = "@RT"
showStaticArgKey (SARuntime (Just s))  = "@RTS:" ++ termKey s
showStaticArgKey (SAStatic tm)         = termKey tm
showStaticArgKey (SACap tm tys)        = "@CAP(" ++ joinBy "," (map show tys) ++ "):" ++ termKey tm

public export
staticArgSubKey : StaticArg -> String
staticArgSubKey SAErased      = ""
staticArgSubKey (SARuntime _) = ""
staticArgSubKey (SAStatic tm) = termKey tm
staticArgSubKey (SACap tm _)  = termKey tm

public export total
staticArgSize : StaticArg -> Nat
staticArgSize SAErased      = 0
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
normaliseFullTerm : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core ClosedTerm
normaliseFullTerm tm = do
  defs <- get Ctxt
  tmR <- toResolvedNames tm
  v <- nfOpts withAll defs Env.empty tmR
  quote (clearDefs defs) Env.empty v >>= toFullNames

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

||| Mint or retrieve the verified closure family handle for `(argParams, retTy)`.
public export
ensureClosHandle : List (Ty, OwnershipMode) -> Ty -> LowerM ClosHandle
ensureClosHandle argParams retTy = do
  st <- get LSt
  let (h, tbl') = mintClosHandle argParams retTy st.closTable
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

public export
mkNS : {auto c : Ref Ctxt Defs} -> List String -> Core Namespace
mkNS segs = unsafeFoldNamespace . reverse <$> traverse intern segs

||| Ensure the dedicated 1-ctor sum `(TBuffer, i64)` backing `Data.Buffer.Buffer`.
public export
ensureBufSumId : LowerM Nat
ensureBufSumId = do
  st <- get LSt
  case st.bufSumId of
    Just sid => ok sid
    Nothing => do
      ns <- mkNS ["Data", "Buffer"]
      bi <- intern "Buffer"
      let sid = st.nextSum; nm = NS ns (UN (Basic bi))
          si  = MkSumInfo sid nm [MkCtorInfo nm 0 2 [False, False] [TBuffer, TInt W64 Signed] False] False
      put LSt ({ nextSum := S sid, sumInfos $= insert (cast sid) si, bufSumId := Just sid } st)
      ok sid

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

public export total
pickCallFc : LowerState -> FC -> FC -> FC
pickCallFc st fc rfc = if rfc == EmptyFC || (isUserFC st.userMods fc && not (isUserFC st.userMods rfc)) then fc else rfc

public export
tryUnfoldStaticApp : {auto c : Ref Ctxt Defs} -> FC -> Name -> List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
tryUnfoldStaticApp fc fullN callArgs lenv = do
  let staticApp = foldl (\acc, a => App fc acc (substStaticEnv lenv a)) (Ref fc Func fullN) callArgs
  unfolded <- normaliseFullTerm staticApp
  let progressed = case fst (unwindApp unfolded) of Ref _ Func n' => n' /= fullN; _ => True
  pure (if progressed then Just unfolded else Nothing)

-- Equal canonical keys are transparent wrappers. Compare only positions
-- with enough remaining characters, without materialising a list of tails.
total
properInfix : String -> String -> Bool
properInfix small large =
  case minus (length large) (length small) of
    Z => False
    S n => seek (S n) (unpack small) (unpack large)
  where
    seek : Nat -> List Char -> List Char -> Bool
    seek _ [] _ = True
    seek _ _ [] = False
    seek room needle@(x :: xs) (y :: ys) =
      if x == y && isPrefixOf xs ys then True
      else case room of
        Z => False
        S k => seek k needle ys

||| Index the active path by exact name. Within a name each slot keeps
||| the longest chain, even when a nearer embedding has a shorter one.
public export total
enterSpecialization : FC -> Name -> List StaticArg -> SpecStack -> Either FrontErr SpecStack
enterSpecialization fc nm sArgs stack = do
  let active = fromMaybe [] (NameMap.lookup nm stack)
  row <- slots 1 sArgs active
  Right (NameMap.insert nm (row :: active) stack)
  where
    -- Rows are newest first. Keep the nearest parent on ties and ignore
    -- transparent wrappers whose canonical key did not change.
    choose : Nat -> String -> Maybe ArgGrowth -> List ArgGrowth -> Maybe ArgGrowth
    choose size key best [] = best
    choose size key best (p :: _) =
      if p.termNodes > 0 && p.termNodes < size && maybe True (\b => p.chainDepth > b.chainDepth) best
         && properInfix p.subKey key
        then Just p else best

    kind : StaticArg -> String
    kind SAErased      = "erased argument"
    kind (SAStatic _)  = "static term"
    kind (SACap _ tys) = "closure with " ++ show (length tys) ++ " captures"
    kind (SARuntime _) = "runtime argument"

    slots : Nat -> List StaticArg -> List (List ArgGrowth) -> Either FrontErr (List ArgGrowth)
    slots _ [] _ = Right []
    slots i (a :: args) rows =
      let size = staticArgSize a
          key = staticArgSubKey a
          parent = foldl (choose size key) Nothing rows
          depth = maybe 0 (\p => S p.chainDepth) parent
      in case parent of
        Just (MkArgGrowth prev _ (S (S _))) => Left (refuse RefPolymorphism fc
          ("repeated specialization growth in " ++ show nm ++ ", slot " ++ show i
           ++ " (" ++ kind a ++ ") grew from " ++ show prev ++ " to " ++ show size
           ++ " term nodes on the third increase")
          "keep recursive type arguments stable and pass changing state as runtime data")
        _ => (MkArgGrowth size key depth ::) <$> slots (S i) args (map (drop 1) rows)

public export
isTrustedTotal : GlobalDef -> Bool
isTrustedTotal gdef =
  case (gdef.totality.isTerminating, gdef.totality.isCovering) of
    (IsTerminating, IsCovering) => not gdef.isEscapeHatch
    _                           => False

public export
crashLoc : LowerState -> FC -> Loc
crashLoc st fc =
  if not (isUserFC st.userMods fc) then fcToLoc (fromMaybe fc st.userCallFc) else fcToLoc fc
