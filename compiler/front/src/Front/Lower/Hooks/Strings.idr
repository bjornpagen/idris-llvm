-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String bulk operations (fastConcat, fastPack, fastUnpack) and Nat arithmetic hooks.
module Front.Lower.Hooks.Strings

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Primitives.Names
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.TT.Var
import Data.DPair
import Data.List
import Data.Maybe
import Data.Vect
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks.Util
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Data.StringMap
import System.File
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

-- Smaller, single-source synth helper registration backed by `Front.Builder.buildVerifiedRecipe`.
export
ensureRecipeFn : {0 world : CheckedWorld} -> {0 n : Nat} -> String -> String -> Vect n (Ty, OwnershipMode) -> Ty ->
                 SynthRecipe -> LowerM {world} FnInfo
ensureRecipeFn key stem params retTy recipe =
  withMemoFn key ("idr___" ++ stem) (toList params) retTy $ \info =>
    case buildVerifiedRecipe info recipe of
      Left err => failE err
      Right body => do
        st' <- get LSt
        st'.installSupport body
        ok ()

needNamedCtor : Loc -> Nat -> String -> Nat -> LowerM CtorInfo
needNamedCtor loc sid expectedLeaf cid =
  get LSt >>= \st => pure (requireNamedCtorReg loc st.sumReg sid expectedLeaf cid)

ensureListToStrFn : Loc -> Nat -> Ty -> LowerM FnInfo
ensureListToStrFn loc listSid elemTy =
  bindL (needNamedCtor loc listSid "Nil" 0) $ \cNil =>
  bindL (needNamedCtor loc listSid "::" 1) $ \cCons =>
    ensureRecipeFn ("__idr_list_to_str[" ++ show listSid ++ "," ++ show elemTy ++ "]") "list_to_str"
      [(TSum listSid, Owned), (TBuilder, Owned)] TStr (RListToStr loc cNil cCons)

||| Single-pass O(N) `Data.String.{unlines,fastUnlines}` lowered to a `TBuilder` tail loop.
ensureListUnlinesFn : Loc -> Nat -> LowerM FnInfo
ensureListUnlinesFn loc listSid =
  bindL (needNamedCtor loc listSid "Nil" 0) $ \cNil =>
  bindL (needNamedCtor loc listSid "::" 1) $ \cCons =>
    ensureRecipeFn ("__idr_list_unlines[" ++ show listSid ++ "]") "list_unlines"
      [(TSum listSid, Owned), (TBuilder, Owned)] TStr (RListUnlines loc cNil cCons)

||| Single-pass O(N) `Data.String.joinBy` lowered to a `TBuilder` tail loop (no `intersperse` list).
ensureListJoinByLoopFn : Loc -> Nat -> LowerM FnInfo
ensureListJoinByLoopFn loc listSid =
  bindL (needNamedCtor loc listSid "Nil" 0) $ \cNil =>
  bindL (needNamedCtor loc listSid "::" 1) $ \cCons =>
    ensureRecipeFn ("__idr_list_join_by_go[" ++ show listSid ++ "]") "list_join_by_go"
      [(TStr, Borrow), (TSum listSid, Owned), (TBuilder, Owned)] TStr (RListJoinByLoop loc cNil cCons)

ensureListJoinByFn : Loc -> Nat -> LowerM FnInfo
ensureListJoinByFn loc listSid =
  bindL (needNamedCtor loc listSid "Nil" 0) $ \cNil =>
  bindL (needNamedCtor loc listSid "::" 1) $ \cCons =>
  bindL (ensureListJoinByLoopFn loc listSid) $ \loopInfo =>
    ensureRecipeFn ("__idr_list_join_by[" ++ show listSid ++ "]") "list_join_by"
      [(TStr, Borrow), (TSum listSid, Owned)] TStr (RListJoinBy loc cNil cCons loopInfo)

||| O(N) forward UTF-8 string unpacker lowered to a zero-stack TRMC destination loop.
ensureStrUnpackFn : Loc -> Nat -> LowerM FnInfo
ensureStrUnpackFn loc listSid =
  bindL (needNamedCtor loc listSid "Nil" 0) $ \cNil =>
  bindL (needNamedCtor loc listSid "::" 1) $ \cCons =>
    ensureRecipeFn ("__idr_str_unpack[" ++ show listSid ++ "]") "str_unpack"
      [(TStr, Borrow), (ti64, Owned), (ti64, Owned)] (TSum listSid) (RStrUnpack loc cNil cCons)

||| Zero-allocation O(prefix bytes) UTF-8 prefix predicate lowered to a tail loop.
ensureStrIsPrefixLoopFn : Loc -> LowerM FnInfo
ensureStrIsPrefixLoopFn loc =
  ensureRecipeFn "__idr_str_is_prefix_go" "str_is_prefix_go"
    [(TStr, Borrow), (TStr, Borrow), (ti64, Owned), (ti64, Owned)] TBool (RStrIsPrefixLoop loc)

ensureStrIsPrefixFn : Loc -> LowerM FnInfo
ensureStrIsPrefixFn loc =
  bindL (ensureStrIsPrefixLoopFn loc) $ \loopInfo =>
    ensureRecipeFn "__idr_str_is_prefix" "str_is_prefix"
      [(TStr, Borrow), (TStr, Borrow)] TBool (RStrIsPrefix loc loopInfo)

||| Zero-allocation ASCII / UTF-8 scalar-exact suffix predicate (`Data.String.isSuffixOf`).
ensureStrIsSuffixLoopFn : Loc -> LowerM FnInfo
ensureStrIsSuffixLoopFn loc =
  ensureRecipeFn "__idr_str_is_suffix_go" "str_is_suffix_go"
    [(TStr, Borrow), (TStr, Borrow), (ti64, Owned), (ti64, Owned), (ti64, Owned)] TBool (RStrIsSuffixLoop loc)

ensureStrIsSuffixFn : Loc -> LowerM FnInfo
ensureStrIsSuffixFn loc =
  bindL (ensureStrIsSuffixLoopFn loc) $ \loopInfo =>
    ensureRecipeFn "__idr_str_is_suffix" "str_is_suffix"
      [(TStr, Borrow), (TStr, Borrow)] TBool (RStrIsSuffix loc loopInfo)

||| Total bounds-checked scalar lookup lowering `Linear.String.Iterator.strCharAt`
||| directly to `idris_rt_str_index` without intermediate substring allocation.
ensureStrCharAtFn : Loc -> LowerM FnInfo
ensureStrCharAtFn loc =
  ensureRecipeFn "__idr_str_char_at" "str_char_at"
    [(TStr, Borrow), (ti64, Owned)] TChar (RStrCharAt loc)

ensureNamedSum : FC -> List String -> String -> List ClosedTerm -> LowerM Nat
ensureNamedSum fc nsParts nm args = do ns <- mkNS nsParts; idn <- intern nm; ensureSum fc (NS ns (UN (Basic idn))) args

lowerTwo : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> Ty -> Ty -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
           (UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) -> LowerM {world} (UOpId, FnBuilder)
lowerTwo cb fc aTy bTy lenv (aTm :: bTm :: _) b0 f =
  bindL (lowerExprU cb fc lenv aTm aTy b0) $ \(aU, b1) => bindL (lowerExprU cb fc lenv bTm bTy b1) $ \(bU, b2) => pure (f aU bU b2)
lowerTwo _ fc _ _ _ _ _ _ = failE (refuse RefPrimitive fc "binary primitive expects 2 arguments" "apply to 2 arguments")

public export
lowerListToStr : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> PrimType -> Ty -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerListToStr cb fc pt elemTy xsTm lenv b0 =
  bindL (ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT pt)]) $ \lsid =>
  bindL (lowerExprU cb fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) => bindL (ensureListToStrFn (fcToLoc fc) lsid elemTy) $ \info =>
    let (bld0, b2) = emitBuilder b1 in pure (emitCall (fcToLoc fc) info [xsU, bld0] b2)

public export
lowerStrNatHook : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> StrNatHook -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerStrNatHook cb fc StrFastConcat (xsTm :: _) lenv _ b0 = lowerListToStr cb fc StringType TStr xsTm lenv b0
lowerStrNatHook cb fc StrFastPack   (xsTm :: _) lenv _ b0 = lowerListToStr cb fc CharType TChar xsTm lenv b0
lowerStrNatHook cb fc StrUnlines    (xsTm :: _) lenv _ b0 =
  bindL (ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT StringType)]) $ \lsid =>
  bindL (lowerExprU cb fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) =>
  bindL (ensureListUnlinesFn (fcToLoc fc) lsid) $ \info =>
    let (bld0, b2) = emitBuilder b1 in pure (emitCall (fcToLoc fc) info [xsU, bld0] b2)
lowerStrNatHook cb fc StrJoinBy args lenv _ b0 =
  bindL (ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT StringType)]) $ \lsid =>
  bindL (ensureListJoinByFn (fcToLoc fc) lsid) $ \info =>
    lowerTwo cb fc TStr (TSum lsid) lenv args b0 (\sep, xs => emitCall (fcToLoc fc) info [sep, xs])
lowerStrNatHook cb fc StrFastUnpack (sTm :: _) lenv _ b0 =
  bindL (ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT CharType)]) $ \lsid =>
  bindL (lowerExprU cb fc lenv sTm TStr b0) $ \(sU, b1) => bindL (ensureStrUnpackFn (fcToLoc fc) lsid) $ \info =>
    pure $ do
      (blen, b2) <- emitBuiltin (fcToLoc fc) SymStrBytesLength [sU] b1
      let (z0, b3) = emitConst (CBits W64 Signed 0) b2
      emitCall (fcToLoc fc) info [sU, z0, blen] b3
lowerStrNatHook cb fc StrIsPrefixOf args lenv _ b0 = bindL (ensureStrIsPrefixFn (fcToLoc fc)) $ \info =>
  lowerTwo cb fc TStr TStr lenv args b0 (\p, s => emitCall (fcToLoc fc) info [p, s])
lowerStrNatHook cb fc StrIsSuffixOf args lenv _ b0 = bindL (ensureStrIsSuffixFn (fcToLoc fc)) $ \info =>
  lowerTwo cb fc TStr TStr lenv args b0 (\p, s => emitCall (fcToLoc fc) info [p, s])
lowerStrNatHook cb fc StrCharAt args lenv _ b0 = bindL (ensureStrCharAtFn (fcToLoc fc)) $ \info =>
  lowerTwo cb fc TStr ti64 lenv args b0 (\s, i => emitCall (fcToLoc fc) info [s, i])
lowerStrNatHook cb fc NatCmp   args lenv (TSum ordSid) b0 = do
  st <- get LSt; let loc = fcToLoc fc
  case (requireNamedCtorReg loc st.sumReg ordSid "LT" 0, requireNamedCtorReg loc st.sumReg ordSid "EQ" 1, requireNamedCtorReg loc st.sumReg ordSid "GT" 2) of
    (Right cLT, Right cEQ, Right cGT) => lowerTwo cb fc TBig TBig lenv args b0 (\a, b => emitHookOp loc (OpNatCmp cLT cEQ cGT) [a, b])
    (Left e, _, _) => failE e; (_, Left e, _) => failE e; (_, _, Left e) => failE e
lowerStrNatHook _ fc _ _ _ _ _ =
  failE (refuse RefPrimitive fc "string/Nat primitive received unexpected arity or type" "check primitive arguments")

||| Action planned by `planFastFold` for standard `Foldable`/`Monoid` instances.
public export
data FastFoldAction : Scope -> Type where
  FFDirectListToStr : Term vars -> FastFoldAction vars
  FFRewrite         : Term vars -> FastFoldAction vars

isExactStdName : List String -> String -> Name -> Bool
isExactStdName expectedNs expectedLeaf n = case splitLeaf n of
  Just (ns, leaf) => leaf.text == expectedLeaf && map (.text) ns == expectedNs
  Nothing => False

etaDropAll : {0 xs : Scope} -> Term xs -> Maybe (Term xs)
etaDropAll (Bind _ _ (Lam {}) body) = etaDropAll body >>= etaDrop
etaDropAll tm = Just tm

applyList : FC -> Term vars -> List (Term vars) -> Term vars
applyList fc = foldl (App fc)

trailingParamRange : Nat -> List (Term vs) -> Bool
trailingParamRange _ [] = True
trailingParamRange i (Local _ _ j _ :: rest) = i == j && trailingParamRange (S i) rest
trailingParamRange _ _ = False

freeAbove : Nat -> Term vs -> Bool
freeAbove bound tm = any (>= bound) (freeIndicesTerm 0 tm)

unfoldForwardFn : {auto c : Ref Ctxt Defs} -> Nat -> (Name -> Bool) -> ClosedTerm -> Core Bool
unfoldForwardFn fuel target raw = do
  Just fn <- pure (etaDropAll raw) | Nothing => pure False
  let (Ref _ Func n, fixed) = unwindApp fn | _ => pure False
  full <- toFullNames n
  defs <- get Ctxt
  Just gd <- lookupCtxtExact full defs.gamma | Nothing => pure False
  Just flags <- pure (binderMask (length fixed) gd.type) | Nothing => pure False
  True <- pure (all id flags) | False => pure False
  False <- pure (target full) | True => pure True
  case (fuel, gd.definition) of
    (S k, PMDef _ ps body) =>
      let m = length fixed
          totalP = length ps
      in if m > totalP then pure False
           else let extra = minus totalP m in
             case substEnvFor ps (fixed ++ List.replicate extra (Erased EmptyFC Placeholder)) of
               Just (sub, []) => walkTree body $ \leaf, tree => case tree of
                 STerm _ rhs => do
                   rhsTm <- leafTerm leaf rhs
                   let scoped : Term ps = replace {p = Term} (Data.List.appendNilRightNeutral ps) rhsTm
                   if extra == 0
                     then unfoldForwardFn k target (instantiateAll sub scoped)
                     else
                       let (h, rhsArgs) = unwindApp scoped
                           keep = minus (length rhsArgs) extra
                       in if length rhsArgs < extra then pure False
                            else let (pre, tailArgs) = splitAt keep rhsArgs
                                     prefixTm = applyList EmptyFC h pre
                                 in if trailingParamRange m tailArgs && not (freeAbove m prefixTm)
                                      then unfoldForwardFn k target (instantiateAll sub prefixTm)
                                      else pure False
                 _ => pure False
               _ => pure False
    _ => pure False

unfoldEmptyStr : {auto c : Ref Ctxt Defs} -> Nat -> ClosedTerm -> Core Bool
unfoldEmptyStr _ (PrimVal _ (Str "")) = pure True
unfoldEmptyStr (S k) raw = do
  let (Ref _ Func n, fixed) = unwindApp raw | _ => pure False
  full <- toFullNames n
  defs <- get Ctxt
  Just gd <- lookupCtxtExact full defs.gamma | Nothing => pure False
  Just flags <- pure (binderMask (length fixed) gd.type) | Nothing => pure False
  True <- pure (all id flags) | False => pure False
  PMDef _ ps body <- pure gd.definition | _ => pure False
  Just (sub, []) <- pure (substEnvFor ps fixed) | _ => pure False
  walkTree body $ \leaf, tree => case tree of
    STerm _ rhs => do
      rhsTm <- leafTerm leaf rhs
      unfoldEmptyStr k (instantiateAll sub (replace {p = Term} (Data.List.appendNilRightNeutral ps) rhsTm))
    _ => pure False
unfoldEmptyStr _ _ = pure False

isStdMonoidStr : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> Term vars -> Core Bool
isStdMonoidStr lenv dict = do
  False <- hasRuntimeArg lenv dict | True => pure False
  Just (_, obj) <- formedConstructor [] (substStaticEnv lenv dict) | Nothing => pure False
  let (Ref _ (DataCon _ _) mkMon, [_, semTm, neutTm]) = unwindApp obj | _ => pure False
  True <- isExactStdName ["Interfaces", "Prelude"] "MkMonoid" <$> toFullNames mkMon | False => pure False
  True <- unfoldEmptyStr 3 neutTm | False => pure False
  Just (_, semObj) <- formedConstructor [] semTm | Nothing => pure False
  let (Ref _ (DataCon _ _) mkSem, [_, opTm]) = unwindApp semObj | _ => pure False
  True <- isExactStdName ["Interfaces", "Prelude"] "MkSemigroup" <$> toFullNames mkSem | False => pure False
  unfoldForwardFn 3 (\n => isExactStdName ["String", "Types", "Prelude"] "++" n
                        || isExactStdName [] "prim__strAppend" n) opTm

isStdMonoidList : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> Term vars -> Core Bool
isStdMonoidList lenv dict = do
  False <- hasRuntimeArg lenv dict | True => pure False
  Just (_, obj) <- formedConstructor [] (substStaticEnv lenv dict) | Nothing => pure False
  let (Ref _ (DataCon _ _) mkMon, [_, semTm, neutTm]) = unwindApp obj | _ => pure False
  True <- isExactStdName ["Interfaces", "Prelude"] "MkMonoid" <$> toFullNames mkMon | False => pure False
  Just (_, neutObj) <- formedConstructor [] neutTm | Nothing => pure False
  let (Ref _ (DataCon 0 1) nilN, [_]) = unwindApp neutObj | _ => pure False
  True <- isExactStdName ["Basics", "Prelude"] "Nil" <$> toFullNames nilN | False => pure False
  Just (_, semObj) <- formedConstructor [] semTm | Nothing => pure False
  let (Ref _ (DataCon _ _) mkSem, [_, opTm]) = unwindApp semObj | _ => pure False
  True <- isExactStdName ["Interfaces", "Prelude"] "MkSemigroup" <$> toFullNames mkSem | False => pure False
  unfoldForwardFn 3 (isExactStdName ["List", "Types", "Prelude"] "++") opTm

isStdFoldable : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                Bool -> LocalEnv vars -> Term vars -> Core Bool
isStdFoldable isList lenv dict = do
  False <- hasRuntimeArg lenv dict | True => pure False
  Just (_, obj) <- formedConstructor [] (substStaticEnv lenv dict) | Nothing => pure False
  let (Ref _ (DataCon _ _) mkFold, [_, _, _, _, _, _, foldMapTm]) = unwindApp obj | _ => pure False
  True <- isExactStdName ["Interfaces", "Prelude"] "MkFoldable" <$> toFullNames mkFold | False => pure False
  Just fm <- pure (etaDropAll foldMapTm) | Nothing => pure False
  let (Ref _ Func fmN, fixed) = unwindApp fm | _ => pure False
  fmFull <- toFullNames fmN
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fmFull defs.gamma | Nothing => pure False
  Just flags <- pure (binderMask (length fixed) gd.type) | Nothing => pure False
  True <- pure (all id flags) | False => pure False
  st <- get LSt
  False <- pure (isUserFCSet st.userModSet gd.location) | True => pure False
  pure $ case map (.text) (nameNS fmFull) of
    ["Types", "Prelude"] => isList
    ["SnocList", "Data"] => not isList
    _ => False

isIdentityFn : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> Term vars -> Core Bool
isIdentityFn lenv tm = case tm of
  Bind _ _ (Lam {}) (Local _ _ 0 _) => pure True
  _ => if !(hasRuntimeArg lenv tm) then pure False
       else unfoldForwardFn 2 (isExactStdName ["Basics", "Prelude"] "id") (substStaticEnv lenv tm)

lookupStdPm : {auto c : Ref Ctxt Defs} -> List String -> String -> Nat -> Core (Maybe Name)
lookupStdPm nsParts leaf arity = do
  ns <- mkNS nsParts
  idn <- intern leaf
  defs <- get Ctxt
  Just gd <- lookupCtxtExact (NS ns (UN (Basic idn))) defs.gamma | Nothing => pure Nothing
  PMDef _ ps _ <- pure gd.definition | _ => pure Nothing
  pure (toMaybe (length ps == arity) gd.fullname)

lookupStdDCon : {auto c : Ref Ctxt Defs} -> List String -> String -> Int -> Nat -> Core (Maybe Name)
lookupStdDCon nsParts leaf tag arity = do
  ns <- mkNS nsParts
  idn <- intern leaf
  defs <- get Ctxt
  Just gd <- lookupCtxtExact (NS ns (UN (Basic idn))) defs.gamma | Nothing => pure Nothing
  DCon t ar _ <- pure gd.definition | _ => pure Nothing
  pure (toMaybe (t == tag && ar == arity) gd.fullname)

||| Sound dictionary-verified fast path replacing quadratic left-fold `Foldable List.foldMap`
||| on standard `(List, String)`, `(List, List b)`, and `(SnocList, String)` instances.
||| Custom or non-standard `Monoid`/`Foldable` dictionaries always return `Nothing`.
public export
planFastFold : {0 world : CheckedWorld} -> {0 vars : Scope} -> FC -> FastFoldKind -> List (Term vars) ->
               LocalEnv vars -> LowerM {world} (Maybe (FastFoldAction vars))
planFastFold fc fk args lenv = case extractArgs fk args of
  Nothing => ok Nothing
  Just (mTm, tTm, monDict, foldDict, mFun, xsTm) => do
    tCl <- normaliseHead (substStaticEnv lenv tTm)
    Ref _ (TyCon _) tn <- pure (fst (unwindApp tCl)) | _ => ok Nothing
    tFull <- toFullNames tn
    let isListT = isExactListName tFull
        isSnocT = isSnocListTyCon tFull
    True <- pure (isListT || isSnocT) | False => ok Nothing
    mCl <- normaliseHead (substStaticEnv lenv mTm)
    case mCl of
      PrimVal _ (PrT StringType) => do
        True <- isStdMonoidStr lenv monDict | False => ok Nothing
        True <- isStdFoldable isListT lenv foldDict | False => ok Nothing
        case (isListT, mFun) of
          (True, Nothing) => ok (Just (FFDirectListToStr xsTm))
          (True, Just (aTm, fTm)) => do
            True <- isIdentityFn lenv fTm
              | False => do
                  Just mapN <- lookupStdPm ["Prelude", "Types", "List"] "mapImpl" 4 | Nothing => ok Nothing
                  ok (Just (FFDirectListToStr (applyList fc (Ref fc Func mapN) [aTm, PrimVal fc (PrT StringType), fTm, xsTm])))
            ok (Just (FFDirectListToStr xsTm))
          -- Keep exact right-to-left evaluation order on `SnocList.concatMap`; rewrite `concat` only.
          (False, Nothing) => do
            Just chipsN <- lookupStdPm ["Prelude", "Types", "SnocList"] "<>>" 3 | Nothing => ok Nothing
            Just nilN   <- lookupStdDCon ["Prelude", "Basics"] "Nil" 0 1 | Nothing => ok Nothing
            let strTy = PrimVal fc (PrT StringType)
            ok (Just (FFDirectListToStr (applyList fc (Ref fc Func chipsN)
                        [strTy, xsTm, App fc (Ref fc (DataCon 0 1) nilN) strTy])))
          (False, Just _) => ok Nothing
      App {} => do
        True <- pure isListT | False => ok Nothing
        let (Ref _ (TyCon _) mn, [elemCl]) = unwindApp mCl | _ => ok Nothing
        True <- isExactListName <$> toFullNames mn | False => ok Nothing
        True <- isStdMonoidList lenv monDict | False => ok Nothing
        True <- isStdFoldable True lenv foldDict | False => ok Nothing
        Just bindN <- lookupStdPm ["Prelude", "Types"] "listBindOnto" 5 | Nothing => ok Nothing
        Just nilN  <- lookupStdDCon ["Prelude", "Basics"] "Nil" 0 1 | Nothing => ok Nothing
        let elemW = weakenClosed lenv elemCl
            nilTm = App fc (Ref fc (DataCon 0 1) nilN) elemW
        case mFun of
          Just (aTm, fTm) =>
            ok (Just (FFRewrite (applyList fc (Ref fc Func bindN) [aTm, elemW, fTm, nilTm, xsTm])))
          Nothing =>
            let idLam = Bind fc (MN (known Kx) 0) (Lam fc top Explicit mTm) (Local fc Nothing 0 First)
            in ok (Just (FFRewrite (applyList fc (Ref fc Func bindN) [mTm, elemW, idLam, nilTm, xsTm])))
      _ => ok Nothing
  where
    extractArgs : FastFoldKind -> List (Term vars) ->
                  Maybe (Term vars, Term vars, Term vars, Term vars, Maybe (Term vars, Term vars), Term vars)
    extractArgs FastConcat    [aTm, tTm, monD, foldD, xsTm]          = Just (aTm, tTm, monD, foldD, Nothing, xsTm)
    extractArgs FastConcatMap [mTm, tTm, aTm, monD, foldD, fTm, xsTm] = Just (mTm, tTm, monD, foldD, Just (aTm, fTm), xsTm)
    extractArgs FastFoldMap   [tTm, foldD, mTm, aTm, monD, fTm, xsTm] = Just (mTm, tTm, monD, foldD, Just (aTm, fTm), xsTm)
    extractArgs _ _ = Nothing

bindM : Core (Either FrontErr (Maybe a)) -> (a -> Core (Either FrontErr (Maybe b))) -> Core (Either FrontErr (Maybe b))
bindM m k = bindL m (maybe (ok Nothing) k)

export
traceIndex : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
             FC -> Lazy String -> ClosedTerm -> Core ()
traceIndex fc label closed = when (traceLower !(get LSt)) $ do
  head <- normaliseHead closed
  coreLift (ignore $ fPutStrLn stderr ("[index] " ++ show fc ++ " " ++ force label
    ++ " closed=" ++ show closed ++ " head=" ++ show head))

rank1AxisBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe (Maybe Integer))
rank1AxisBound rawS = do
  (Ref _ (DataCon _ _) dn, args) <- unwindApp <$> normaliseHead rawS | _ => pure Nothing
  let nTm :: xs :: _ = reverse args | _ => pure Nothing
  Ref _ (DataCon _ _) ln <- pure (fst (unwindApp !(normaliseHead xs))) | _ => pure Nothing
  let True = (classifyDataCon !(toFullNames dn), classifyDataCon !(toFullNames ln)) == (Just DCSnoc, Just DCLin) | False => pure Nothing
  Just <$> closedNatBound nTm

isIndexCon : String -> Name -> Bool
isIndexCon lf n = case splitLeaf n of
  Just ([c, b, a], l) => a.text == "Array" && b.text == "Core" && c.text == "Index" && l.text == lf; _ => False

extractIndex1 : {auto c : Ref Ctxt Defs} -> Term vars -> Core (Maybe (Term vars))
extractIndex1 tm = do
  let (Ref _ (DataCon _ _) dn, args) = unwindApp tm | _ => pure Nothing
      valTm :: qTm :: _ = reverse args | _ => pure Nothing
  pureQ <- case qTm of Local {} => pure True; Ref _ (DataCon _ _) qn => isIndexCon "Lin" <$> toFullNames qn; _ => pure False
  pure (if pureQ && isIndexCon ":<" !(toFullNames dn) then Just valTm else Nothing)

arrayElement : Nat -> LowerM (Maybe Ty)
arrayElement arrSid = bindL (lookupSumInfo arrSid) $ \info =>
  ok $ case map (\si => (si.isUnion, map (.fieldTys) si.ctors)) info of
    Just (False, [[TSum e0], [TSum e1, TIOArray el]]) => if e0 == e1 then Just el else Nothing
    _ => Nothing

ensureIdx1DFn : Loc -> Nat -> Ty -> Ty -> LowerM FnInfo
ensureIdx1DFn loc arrSid jTy elTy =
  let jMode = if jTy == TBig then Borrow else Owned in
  bindL (needNamedCtor loc arrSid "Stored" 1) $ \cSto =>
    ensureRecipeFn ("__idr_Array_idx1d[" ++ show arrSid ++ "," ++ show jTy ++ "," ++ show elTy ++ "@" ++ show loc ++ "]") "Array_idx1d"
      [(TSum arrSid, Borrow), (jTy, jMode)] elTy (RArrIdx1D loc cSto jTy)

ensureDecEqFn : FC -> Ty -> Nat -> List Ty -> List Ty -> LowerM (Maybe FnInfo)
ensureDecEqFn fc argTy decSid [TSum eqSid] [TClosure noCid] =
  bindL (requireClosHandle fc noCid) $ \noH => case noH.closBinder of
    RuntimeBinder {} =>
      let loc = fcToLoc fc
          key = "__idr_deceq[" ++ show argTy ++ "," ++ show decSid ++ "," ++ show eqSid ++ "," ++ show noCid ++ "]"
          mode = if argTy == TBig then Borrow else Owned
      in bindL (needNamedCtor loc eqSid "Refl" 0) $ \cEq =>
         bindL (needNamedCtor loc decSid "Yes" 0) $ \cYes =>
         bindL (needNamedCtor loc decSid "No" 1) $ \cNo =>
           map Just <$> ensureRecipeFn key "deceq" [(argTy, mode), (argTy, mode)] (TSum decSid)
             (RDecEq loc argTy cEq cYes cNo noH)
    ErasedBinder => ok Nothing
ensureDecEqFn _ _ _ _ _ = ok Nothing

emitNatDecEq : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> Ty -> Nat -> Term vars -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM {world} (Maybe (UOpId, FnBuilder))
emitNatDecEq cb fc argTy decSid aTm bTm lenv b0 = bindL (lookupSumInfo decSid) $ \sinfo => case map (.ctors) sinfo of
  Just [cYes, cNo] =>
    bindM (ensureDecEqFn fc argTy decSid cYes.fieldTys cNo.fieldTys) $ \info =>
      map Just <$> lowerTwo cb fc argTy argTy lenv [aTm, bTm] b0 (\a, b => emitCall (fcToLoc fc) info [a, b])
  _ => ok Nothing

public export
tryLowerNatDecEq : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> DecEqKind -> Name -> List (Term vars) -> LocalEnv vars -> Ty ->
                   FnBuilder -> LowerM {world} (Maybe (UOpId, FnBuilder))
tryLowerNatDecEq cb fc FastArrIdx1D _ [aTm, sTm, arrTm, idxTm] lenv expTy b0 = do
  let sCl = substStaticEnv lenv sTm; aCl = substStaticEnv lenv aTm
  traceIndex fc "axis" sCl
  Just jTm <- extractIndex1 idxTm | Nothing => ok Nothing
  Just mAxisBound <- rank1AxisBound sCl | Nothing => ok Nothing
  let jTy = maybe TBig finTyForBound mAxisBound
  bindL (lowerTypeTerm fc aCl) $ \elTy => if elTy /= expTy then ok Nothing
    else bindL (ensureNamedSum fc ["Array", "Core"] "Array" [sCl, aCl]) $ \arrSid =>
         bindM (arrayElement arrSid) $ \elTy' => if elTy' /= elTy then ok Nothing
           else get LSt >>= \st => bindL (ensureIdx1DFn (crashLoc st fc) arrSid jTy elTy) $ \idxFn =>
                bindL (lowerExprU cb fc lenv arrTm (TSum arrSid) b0) $ \(arrU, b1) =>
                bindL (lowerExprU cb fc lenv jTm jTy b1) $ \(jU, b2) =>
                  pure (map Just (emitCall (fcToLoc fc) idxFn [arrU, jU] b2))
tryLowerNatDecEq cb fc dk fullN args lenv (TSum decSid) b0 = case (dk, args) of
  (DecEqFin, [nTm, aTm, bTm]) => do
    mb <- closedNatBound (substStaticEnv lenv nTm)
    emitNatDecEq cb fc (maybe TBig finTyForBound mb) decSid aTm bTm lenv b0
  (DecEqFin, [aTm, bTm])    => emitNatDecEq cb fc TBig decSid aTm bTm lenv b0
  (DecEqStd, [aTm, bTm])    => do
    defs <- get Ctxt
    Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => ok Nothing
    Bind _ _ (Pi _ _ _ dom) _ <- normaliseHead gd.type | _ => ok Nothing
    Ref _ (TyCon _) tn <- pure (fst (unwindApp !(normaliseHead dom))) | _ => ok Nothing
    if classifyTyConName !(toFullNames tn) == Just STNat then emitNatDecEq cb fc TBig decSid aTm bTm lenv b0 else ok Nothing
  (DecEqCore, [tyTm, dictTm, aTm, bTm]) => do
    let tyCl = substStaticEnv lenv tyTm
    Ref _ (TyCon _) tn <- pure (fst (unwindApp !(normaliseHead tyCl))) | _ => ok Nothing
    let known = classifyTyConName !(toFullNames tn)
        True = known == Just STNat || known == Just STFin | False => ok Nothing
    Just method <- storedDecision lenv dictTm | Nothing => ok Nothing
    case (known, method) of
      (Just STNat, DecEqStd) => emitNatDecEq cb fc TBig decSid aTm bTm lenv b0
      (Just STFin, DecEqFin) => do
        argTy <- maybe TBig finTyForBound <$> extractFinBound tyCl
        emitNatDecEq cb fc argTy decSid aTm bTm lenv b0
      _ => ok Nothing
  _ => ok Nothing
tryLowerNatDecEq _ _ _ _ _ _ _ _ = ok Nothing

export
requireLiveFin : {0 world : CheckedWorld} -> FC -> (ty : Ty) -> (n, x : UOpId) -> (b0 : FnBuilder) ->
                 LowerM {world} (UOpId, FnBuilder)
requireLiveFin fc ty n x b0 =
  let loc = fcToLoc fc in
  if tyOfNode b0 n == Just TBig && tyOfNode b0 x == Just TBig && finStorage ty
    then bindL (ensureRecipeFn ("__idr_fin_live[" ++ show ty ++ "@" ++ show loc ++ "]") "fin_live"
                  [(TBig, Borrow), (TBig, Owned)] ty (RFinLive loc ty)) $ \fn =>
           pure (emitCall loc fn [n, x] b0)
    else failE (refuseAt RefType loc ("requireLiveFin expects TBig limit/value and Fin storage destination, got " ++ show ty) "use bounded Fin operands")

public export
ensureFinCrashFn : {0 world : CheckedWorld} -> FC -> Ty -> LowerM {world} FnInfo
ensureFinCrashFn fc dstTy =
  let loc = fcToLoc fc in
  ensureRecipeFn ("__idr_premise_crash[" ++ show dstTy ++ "@" ++ show loc ++ "]") "premise_crash"
    [] dstTy (RFinCrash loc dstTy)

public export
emitFinCoerce : {0 world : CheckedWorld} -> {default CrashPremiseFalse cause : CrashCause} ->
                FC -> (mDstBound : Maybe Integer) -> (uid : UOpId) -> (actTy, expTy : Ty) -> (b0 : FnBuilder) ->
                LowerM {world} (Maybe (UOpId, FnBuilder))
emitFinCoerce {cause} fc mDstBound uid actTy expTy b0 =
  let loc = fcToLoc fc in
  if tyOfNode b0 uid /= Just actTy then ok Nothing else
    case planFinCoerce mDstBound actTy expTy of
      Nothing => ok Nothing
      Just (InlineFin plan) => pure (map Just (coerceFinDirect loc uid actTy expTy plan b0))
      Just (InvokeFin FCBigGuard) =>
        let key = "__idr_fin_narrow_big[" ++ show TUnit ++ "," ++ show mDstBound ++ "," ++ show cause ++ "@" ++ show loc ++ "]" in
        bindL (ensureRecipeFn key "fin_narrow_big" [(TBig, Borrow)] TUnit (RFinNarrowBig loc cause mDstBound TUnit)) $ \info =>
          pure (map (\(_, b1) => Just (uid, b1)) (emitCall loc info [uid] b0))
      Just (InvokeFin (FCBigToFin bnd)) =>
        let key = "__idr_fin_narrow_big[" ++ show expTy ++ "," ++ show (Just bnd) ++ "," ++ show cause ++ "@" ++ show loc ++ "]" in
        bindL (ensureRecipeFn key "fin_narrow_big" [(TBig, Borrow)] expTy (RFinNarrowBig loc cause (Just bnd) expTy)) $ \info =>
          pure (map Just (emitCall loc info [uid] b0))
      Just (InvokeFin FCImpossibleCrash) =>
        bindL (ensureFinCrashFn fc expTy) $ \info =>
          pure (map Just (emitCall loc info [] b0))

-- Two paths into the same child share its conversion. Project the
-- child only in its own arm and transfer it once to the tail call.
export
ensureUnionFinFn : FC -> SumInfo -> LowerM FnInfo
ensureUnionFinFn fc sinfo = do
  let loc = fcToLoc fc
  st <- get LSt
  bindL (traverseArms loc st.sumReg (numbers sinfo)) $ \armSpecs =>
    ensureRecipeFn ("__idr_union_fin[" ++ show sinfo.sumId ++ "@" ++ show loc ++ "]") "union_fin"
      [(TSum sinfo.sumId, Owned)] TBig (RUnionFin loc armSpecs)
  where
    traverseArms : {0 w : CheckedWorld} -> Loc -> SumRegistry w -> List CtorInfo -> Core (Either FrontErr (List (CtorInfo, UnionArmRecipe)))
    traverseArms _ _ [] = ok []
    traverseArms loc reg (ci :: rest) =
      let withArm : UnionArmRecipe -> Core (Either FrontErr (List (CtorInfo, UnionArmRecipe)))
          withArm arm = bindL (traverseArms loc reg rest) $ \more => ok ((ci, arm) :: more)
      in case ci.fieldTys of
        [] => withArm UArmZero
        [TBig] => withArm UArmBig
        [TSum sid] => case lookupSumInfoReg sid reg of
          Nothing => failE (refuseAt RefType loc ("missing child sum#" ++ show sid ++ " in union_fin") "register child sum")
          Just child => bindL (ensureUnionFinFn fc child) (\childFn => withArm (UArmChild childFn))
        [ty] => withArm (UArmFin ty)
        _ => failE (ErrInternal (show ci.ctorName) Misfit)

public export
ensureFinStrengthenFn : FC -> Nat -> Ty -> Ty -> Maybe Integer -> LowerM FnInfo
ensureFinStrengthenFn fc maySid srcTy dstTy (Just bnd) = let loc = fcToLoc fc in
  let srcMode = if srcTy == TBig then Borrow else Owned in
  bindL (needNamedCtor loc maySid "Nothing" 0) $ \cNothing =>
  bindL (needNamedCtor loc maySid "Just" 1) $ \cJust =>
    ensureRecipeFn ("__idr_fin_strengthen[" ++ show maySid ++ "," ++ show srcTy ++ "," ++ show dstTy ++ "," ++ show bnd ++ "]") "fin_strengthen"
      [(srcTy, srcMode)] (TSum maySid) (RFinStrengthenBound loc cNothing cJust srcTy dstTy bnd)
ensureFinStrengthenFn fc maySid _ dstTy Nothing = let loc = fcToLoc fc in
  bindL (needNamedCtor loc maySid "Nothing" 0) $ \cNothing =>
  bindL (needNamedCtor loc maySid "Just" 1) $ \cJust =>
    ensureRecipeFn ("__idr_fin_strengthen_dyn[" ++ show maySid ++ "]") "fin_strengthen_dyn"
      [(TBig, Borrow), (TBig, Borrow)] (TSum maySid) (RFinStrengthenDyn loc cNothing cJust dstTy)
