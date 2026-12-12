-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared lowering state, monad, registries, and cross-module callbacks.
module Front.Lower.State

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
import Data.SortedMap
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Env
import public Idris.Syntax
import Libraries.Data.ANameMap
import Libraries.Data.IntMap
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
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

public export
data StaticArg
  = SARuntime (Maybe ClosedTerm)
  | SAStatic Bool ClosedTerm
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
record LowerState where
  constructor MkLowerState
  scratchBuf  : Buffer
  nextSum     : Nat
  sumIdMap    : SortedMap String Nat
  sumInfos    : IntMap SumInfo
  nextClos    : Nat
  closIdMap   : SortedMap String Nat
  closSigs    : IntMap (List Ty, Ty)
  nextFn      : Nat
  fnMap       : SortedMap String FnInfo
  fnGraphs    : IntMap FnGraph
  specStack   : List (Name, List (Nat, String))
  userMods    : List ModuleIdent
  inUserCode  : Bool
  inDecEqCore : Bool
  bufSumId    : Maybe Nat
  relParamMap : SortedMap String NatSet
  trustedMap  : SortedMap String Bool
  userCallFc  : Maybe FC
  inCovering  : Bool
  premiseFc        : Maybe FC
  premiseIsRw      : Bool
  premiseFinClosed : Bool
  traceLower       : Bool
  curFnTy          : Maybe ClosedTerm
  curFnArity       : Nat
  polyTys          : IntMap ClosedTerm
  polyMems         : IntMap (List PolyMember)
  polySites        : SortedMap String PolyApplySite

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
  cbLowerTail   : {0 vars : Scope} -> FC -> Bool -> LocalEnv vars -> Term vars ->
                  LowerTarget -> FnBuilder -> LowerM (Op, List UOpId, ArgPayload, FnBuilder)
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
doubleToBits64 : {auto ls : Ref LSt LowerState} -> Double -> Core Bits64
doubleToBits64 d = get LSt >>= \st => coreLift (setDouble st.scratchBuf 0 d >> getBits64 st.scratchBuf 0)

public export
mangleIdent : String -> String
mangleIdent s = pack (map (\c => if isAlphaNum c || c == '_' then c else '_') (unpack s))

public export
showStaticArgKey : StaticArg -> String
showStaticArgKey (SARuntime Nothing) = "@RT"; showStaticArgKey (SARuntime (Just s)) = "@RTS:" ++ termKey s
showStaticArgKey (SAStatic _ tm) = termKey tm; showStaticArgKey (SACap tm tys) = "@CAP(" ++ joinBy "," (map show tys) ++ "):" ++ termKey tm

public export
staticArgSubKey : StaticArg -> String
staticArgSubKey (SARuntime _) = ""; staticArgSubKey (SAStatic _ tm) = termKey tm; staticArgSubKey (SACap tm _) = termKey tm

public export total
staticArgSize : StaticArg -> Nat
staticArgSize (SARuntime _) = 0; staticArgSize (SAStatic _ tm) = termSize tm; staticArgSize (SACap tm _) = termSize tm

public export
normaliseTypeTerm : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core ClosedTerm
normaliseTypeTerm tm = do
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
  rawR <- case fst (unwindApp rawTy) of
            Ref _ Func _ => toResolvedNames rawTy
            _            => pure rawTy
  ty0 <- normaliseTypeTerm rawR
  case fst (unwindApp ty0) of
    Ref _ Func _ => normaliseFullTerm ty0
    _            => pure ty0

public export
ensureClosId : List Ty -> Ty -> LowerM Nat
ensureClosId argTys retTy = do
  st <- get LSt
  let key = "(" ++ joinBy "," (map show argTys) ++ ")->" ++ show retTy
  case lookup key st.closIdMap of
    Just cid => ok cid
    Nothing => do
      let cid = st.nextClos
      put LSt ({ nextClos := S cid, closIdMap $= insert key cid, closSigs $= insert (cast cid) (argTys, retTy) } st)
      ok cid

public export
lookupClosSig : Nat -> LowerM (Maybe (List Ty, Ty))
lookupClosSig cid = ok . lookup (cast cid) . (.closSigs) =<< get LSt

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

||| Keep the checked sizes and keys for the next specialization on this path.
public export total
checkPolymorphicGrowth : FC -> Name -> List StaticArg -> List (Name, List (Nat, String)) ->
                         Either FrontErr (List (Nat, String))
checkPolymorphicGrowth fc nm sArgs stack =
  let current = map (\a => (staticArgSize a, staticArgSubKey a)) sArgs in
  case checkStack [] stack current of
    Nothing => Right current
    Just prev => Left (refuse RefPolymorphism fc
      ("repeated specialization growth in " ++ show nm ++ ", latest increase: "
        ++ joinBy ", " (describe 1 sArgs prev current))
      "keep recursive type arguments stable and pass changing state as runtime data")
  where
    grows : (Nat, String) -> (Nat, String) -> Bool
    grows (pSz, pKey) (cSz, cKey) = pSz > 0 && cSz > pSz && isInfixOf pKey cKey

    embedsGrowth : List (Nat, String) -> List (Nat, String) -> Bool
    embedsGrowth (p :: ps) (c :: cs) = grows p c || embedsGrowth ps cs
    embedsGrowth _ _ = False

    kind : StaticArg -> String
    kind (SAStatic _ _) = "static term"
    kind (SACap _ tys) = "closure with " ++ show (length tys) ++ " captures"
    kind (SARuntime _) = "runtime argument"

    describe : Nat -> List StaticArg -> List (Nat, String) -> List (Nat, String) -> List String
    describe i (a :: args) (p :: ps) (c :: cs) =
      let rest = describe (S i) args ps cs in
      if grows p c
        then ("slot " ++ show i ++ " (" ++ kind a ++ ") grew from " ++ show (fst p)
              ++ " to " ++ show (fst c) ++ " term nodes") :: rest
        else rest
    describe _ _ _ _ = []

    -- Different slots can grow at each step. The nearest match is the one
    -- whose new sizes correspond to the actual arguments still in scope.
    checkStack : List (List (Nat, String)) -> List (Name, List (Nat, String)) ->
                 List (Nat, String) -> Maybe (List (Nat, String))
    checkStack _ [] _ = Nothing
    checkStack hits ((n', prevInfo) :: rs) curInfo =
      if n' == nm && embedsGrowth prevInfo curInfo
        then case hits of
               [_, nearest] => Just nearest
               _ => checkStack (prevInfo :: hits) rs prevInfo
        else checkStack hits rs curInfo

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

public export
notePremiseFc : {auto ls : Ref LSt LowerState} -> Bool -> Bool -> Bool -> FC -> Core ()
notePremiseFc overwrite isRw finClosed fc = do
  st <- get LSt
  when (isUserFC st.userMods fc) $
    when (overwrite || isNothing st.premiseFc) $
      put LSt ({ premiseFc := Just fc
               , premiseIsRw := st.premiseIsRw || isRw
               , premiseFinClosed := st.premiseFinClosed || finClosed
               } st)
