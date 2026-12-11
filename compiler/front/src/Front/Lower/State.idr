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
  curModName  : String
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
  cbEnsureFn  : FC -> Name -> List StaticArg -> LowerM FnInfo
  cbLowerExpr : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> Ty ->
                FnBuilder -> LowerM (UOpId, FnBuilder)
  cbLowerTail : {0 vars : Scope} -> FC -> Bool -> LocalEnv vars -> Term vars ->
                LowerTarget -> FnBuilder -> LowerM (Op, List UOpId, ArgPayload, FnBuilder)

public export
ok : a -> Core (Either FrontErr a)
ok = pure . Right

public export
failE : FrontErr -> Core (Either FrontErr a)
failE = pure . Left

public export
bindL : Core (Either FrontErr a) -> (a -> Core (Either FrontErr b)) -> Core (Either FrontErr b)
bindL m k = do
  Right x <- m | Left e => pure (Left e)
  k x

public export
doubleToBits64 : {auto ls : Ref LSt LowerState} -> Double -> Core Bits64
doubleToBits64 d = do
  st <- get LSt
  coreLift (setDouble st.scratchBuf 0 d >> getBits64 st.scratchBuf 0)

public export
mangleIdent : String -> String
mangleIdent s = pack (map (\c => if isAlphaNum c || c == '_' then c else '_') (unpack s))

public export
showTermKey : ClosedTerm -> String
showTermKey = termKey

public export
showStaticArgKey : StaticArg -> String
showStaticArgKey (SARuntime Nothing)  = "@RT"
showStaticArgKey (SARuntime (Just s)) = "@RTS:" ++ termKey s
showStaticArgKey (SAStatic _ tm)      = termKey tm
showStaticArgKey (SACap tm tys)       = "@CAP(" ++ joinBy "," (map show tys) ++ "):" ++ termKey tm

public export
staticArgSubKey : StaticArg -> String
staticArgSubKey (SARuntime _)  = ""
staticArgSubKey (SAStatic _ tm) = termKey tm
staticArgSubKey (SACap tm _)   = termKey tm

public export total
staticArgSize : StaticArg -> Nat
staticArgSize (SARuntime _)  = 0
staticArgSize (SAStatic _ tm) = termSize tm
staticArgSize (SACap tm _)   = termSize tm

public export total
showStaticArgDisp : StaticArg -> String
showStaticArgDisp (SARuntime _)  = "<rt>"
showStaticArgDisp (SAStatic _ tm) = show tm
showStaticArgDisp (SACap tm _)   = show tm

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
lookupClosSig cid = do
  st <- get LSt
  ok (lookup (cast cid) st.closSigs)

public export
lookupSumInfo : Nat -> LowerM (Maybe SumInfo)
lookupSumInfo sid = do
  st <- get LSt
  ok (lookup (cast sid) st.sumInfos)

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
      let sid = st.nextSum
      ns <- mkNS ["Data", "Buffer"]
      bi <- intern "Buffer"
      let nm = NS ns (UN (Basic bi))
      let si = MkSumInfo sid nm [MkCtorInfo nm 0 2 [False, False] [TBuffer, TInt W64 Signed] False] False
      put LSt ({ nextSum := S sid, sumInfos $= insert (cast sid) si, bufSumId := Just sid } st)
      ok sid

public export
isInterfaceTyCon : {auto s : Ref Syn SyntaxInfo} -> Name -> Core Bool
isInterfaceTyCon nm = do
  syn <- get Syn
  pure (not (isNil (lookupName nm syn.ifaces)))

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
fcModuleString : FC -> Maybe String
fcModuleString = map show . fcModuleIdent

||| Reject polymorphic recursion that strictly embeds and grows a static type argument.
public export total
checkPolymorphicGrowth : FC -> Name -> List StaticArg -> List (Name, List (Nat, String)) ->
                         Either FrontErr ()
checkPolymorphicGrowth fc nm sArgs stack =
  checkStack 0 stack (map (\a => (staticArgSize a, staticArgSubKey a)) sArgs)
  where
    embedsGrowth : List (Nat, String) -> List (Nat, String) -> Bool
    embedsGrowth ((pSz, pKey) :: ps) ((cSz, cKey) :: cs) =
      (pSz > 0 && cSz > pSz && isInfixOf pKey cKey) || embedsGrowth ps cs
    embedsGrowth _ _ = False

    snocDepth : ClosedTerm -> Nat
    snocDepth (App _ (App _ (App _ (Ref _ _ n) xs) _) _) = if show n == "Prelude.Basics.(:<)" then S (snocDepth xs) else 0
    snocDepth (App _ (App _ (Ref _ _ n) xs) _)           = if show n == "Prelude.Basics.(:<)" then S (snocDepth xs) else 0
    snocDepth _                                          = 0

    growthNote : List StaticArg -> String
    growthNote []                    = ""
    growthNote (SAStatic _ tm :: rs) = if snocDepth tm > 0 then " (growing it by 1 each round)" else growthNote rs
    growthNote (_ :: rs)             = growthNote rs

    checkStack : Nat -> List (Name, List (Nat, String)) -> List (Nat, String) -> Either FrontErr ()
    checkStack _ [] _ = Right ()
    checkStack hits ((n', prevInfo) :: rs) curInfo =
      if n' == nm && embedsGrowth prevInfo curInfo
        then if hits >= 2
               then Left (refuse RefPolymorphism fc
                      ("polymorphic recursion grows type arguments in " ++ show nm ++ growthNote sArgs ++ ": "
                        ++ joinBy ", " (map showStaticArgDisp sArgs))
                      "rewrite recursive function without growing type arguments")
               else checkStack (S hits) rs prevInfo
        else checkStack hits rs curInfo

public export
nameModuleString : Name -> String
nameModuleString (NS ns _) = show ns
nameModuleString _         = ""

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
