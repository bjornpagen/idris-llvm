-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String bulk operations (fastConcat, fastPack, fastUnpack) and Nat arithmetic hooks.
module Front.Lower.Hooks.Strings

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
import Data.List
import Data.Maybe
import Decidable.Equality
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Prims.Hooks
import Front.Prims.Types
import System.File
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Literal
import UOp.Op
import UOp.Types

%default covering

withSynthFn : {0 world : CheckedWorld} -> String -> String -> List (Ty, OwnershipMode) -> Ty ->
              (FnInfo -> List UOpId -> FnBuilder -> Either FrontErr RegionEnd) -> LowerM {world} FnInfo
withSynthFn key stem params retTy build =
  withMemoFn key ("idr___" ++ stem) params retTy $ \info =>
    let (pIds, b0) = initFnBuilder info in
    case build info pIds b0 >>= finishRootE of
      Left err => failE err
      Right body => case decEqFnInfo (bodyInfo body) info of
        No _  => failE (ErrInternal info.mangledName Misfit)
        Yes _ => do st' <- get LSt; st'.installSupport body; ok ()

withSynth1 : {0 world : CheckedWorld} -> String -> String -> (Ty, OwnershipMode) -> Ty ->
             (FnInfo -> UOpId -> FnBuilder -> Either FrontErr RegionEnd) -> LowerM {world} FnInfo
withSynth1 key stem p0 retTy f = withSynthFn key stem [p0] retTy $ \info, ps, b => case ps of
  [a] => f info a b; _ => Left (ErrInternal info.mangledName Misfit)

withSynth2 : {0 world : CheckedWorld} -> String -> String -> (Ty, OwnershipMode) -> (Ty, OwnershipMode) -> Ty ->
             (FnInfo -> UOpId -> UOpId -> FnBuilder -> Either FrontErr RegionEnd) -> LowerM {world} FnInfo
withSynth2 key stem p0 p1 retTy f = withSynthFn key stem [p0, p1] retTy $ \info, ps, b => case ps of
  [a, c] => f info a c b; _ => Left (ErrInternal info.mangledName Misfit)

withSynth3 : {0 world : CheckedWorld} -> String -> String -> (Ty, OwnershipMode) -> (Ty, OwnershipMode) -> (Ty, OwnershipMode) -> Ty ->
             (FnInfo -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr RegionEnd) -> LowerM {world} FnInfo
withSynth3 key stem p0 p1 p2 retTy f = withSynthFn key stem [p0, p1, p2] retTy $ \info, ps, b => case ps of
  [a, c, d] => f info a c d b; _ => Left (ErrInternal info.mangledName Misfit)

needNamedCtor : Loc -> Nat -> String -> Nat -> LowerM CtorInfo
needNamedCtor loc sid expectedLeaf cid =
  get LSt >>= \st => pure (requireNamedCtorReg loc st.sumReg sid expectedLeaf cid)

listSwitch : Loc -> CtorInfo -> UOpId -> FnBuilder ->
             (FnBuilder -> Either FrontErr RegionEnd) ->
             (UOpId -> UOpId -> FnBuilder -> Either FrontErr RegionEnd) ->
             Either FrontErr RegionEnd
listSwitch loc cCons curL b0 onNil onCons = do
  (tagU, b1) <- emitTag loc curL b0
  (nilA, b2) <- switchArmE b1 onNil
  (consA, b3) <- switchArmE b2 $ \bb => do
    (hd, bb1) <- emitField loc cCons 0 curL bb
    (tl, bb2) <- emitField loc cCons 1 curL bb1
    onCons hd tl bb2
  (defA, b4) <- switchArmE b3 (\bc => Right (CrashAt CrashNoClauseMatched loc, bc))
  Right (BranchOn tagU [(0, nilA), (1, consA)] defA, b4)

data ListBuilderMode = LBMConcat Ty | LBMUnlines | LBMJoinBy

||| Parameterized single-pass O(N) `TBuilder` tail loop shared by
||| `fastConcat`, `fastPack`, `unlines`/`fastUnlines`, and `joinBy`.
ensureListBuilderLoop : Loc -> Nat -> ListBuilderMode -> LowerM FnInfo
ensureListBuilderLoop loc listSid mode =
  bindL (needNamedCtor loc listSid "Nil" 0) $ \_ =>
  bindL (needNamedCtor loc listSid "::" 1) $ \cCons =>
    let (key, stem, params) = case mode of
          LBMConcat el => ("__idr_list_to_str[" ++ show listSid ++ "," ++ show el ++ "]", "list_to_str", [(TSum listSid, Owned), (TBuilder, Owned)])
          LBMUnlines   => ("__idr_list_unlines[" ++ show listSid ++ "]", "list_unlines", [(TSum listSid, Owned), (TBuilder, Owned)])
          LBMJoinBy    => ("__idr_list_join_by_go[" ++ show listSid ++ "]", "list_join_by_go", [(TStr, Borrow), (TSum listSid, Owned), (TBuilder, Owned)])
    in withSynthFn key stem params TStr $ \info, pIds, b0 => do
         (mSep, curL, curB) <- case (mode, pIds) of
           (LBMJoinBy, [sepP, l, b]) => Right (Just sepP, l, b)
           (_,         [l, b])       => Right (Nothing, l, b)
           _                         => Left (ErrInternal info.mangledName Misfit)
         listSwitch loc cCons curL b0 (yieldB . emitBuiltin loc SymStrFreeze [curB]) $ \hd, tl, bb => do
           (cb1, bb1) <- case mSep of
             Just sepP => emitBuiltin loc SymStrPutS [curB, sepP] bb >>= \(cb0, bb0) => emitBuiltin loc SymStrPutS [cb0, hd] bb0
             Nothing   => emitStrPutPart loc curB hd bb
           (cb2, bb2) <- case mode of
             LBMUnlines => let (nl, bb1a) = emitConst (CChar '\n') bb1 in emitBuiltin loc SymStrPutC [cb1, nl] bb1a
             _          => Right (cb1, bb1)
           Right (TailTo info (maybe [tl, cb2] (\sepP => [sepP, tl, cb2]) mSep), bb2)

ensureListJoinByFn : Loc -> Nat -> LowerM FnInfo
ensureListJoinByFn loc listSid =
  bindL (needNamedCtor loc listSid "Nil" 0) $ \_ =>
  bindL (needNamedCtor loc listSid "::" 1) $ \cCons =>
  bindL (ensureListBuilderLoop loc listSid LBMJoinBy) $ \loopInfo =>
    withSynth2 ("__idr_list_join_by[" ++ show listSid ++ "]") "list_join_by"
      (TStr, Borrow) (TSum listSid, Owned) TStr $ \_, sepP, curL, b0 =>
        listSwitch loc cCons curL b0
          (\ba => let (eU, ba1) = emitConst (CStr "") ba in Right (YieldValue eU, ba1))
          (\hd, tl, bb => let (bld0, bb1) = emitBuilder bb in do
            (cb1, bb2) <- emitBuiltin loc SymStrPutS [bld0, hd] bb1
            Right (TailTo loopInfo [sepP, tl, cb1], bb2))

||| O(N) forward UTF-8 string unpacker lowered to a zero-stack TRMC destination loop.
ensureStrUnpackFn : Loc -> Nat -> LowerM FnInfo
ensureStrUnpackFn loc listSid =
  bindL (needNamedCtor loc listSid "Nil" 0) $ \cNil =>
  bindL (needNamedCtor loc listSid "::" 1) $ \cCons =>
    withSynth3 ("__idr_str_unpack[" ++ show listSid ++ "]") "str_unpack"
      (TStr, Borrow) (ti64, Owned) (ti64, Owned) (TSum listSid) $ \info, sP, oP, nP, b0 => do
        (done, b1) <- emitPrimAlu loc AluSLe TBool [nP, oP] b0
        (doneA, b2) <- switchArmE b1 (yieldB . emitCon loc cNil [])
        (stepA, b3) <- switchArmE b2 $ \bb => do
          (ch, bb1) <- emitBuiltin loc SymStrScalarAt [sP, oP] bb
          (st, bb2) <- emitBuiltin loc SymStrScalarBytes [ch] bb1
          (no, bb3) <- emitPrimAlu loc AluAdd ti64 [oP, st] bb2
          (tl, bb4) <- emitCall loc info [sP, no, nP] bb3
          yieldB (emitCon loc cCons [ch, tl] bb4)
        Right (BranchOn done [(1, doneA)] stepA, b3)

ensureNamedSum : FC -> List String -> String -> List ClosedTerm -> LowerM Nat
ensureNamedSum fc nsParts nm args = do ns <- mkNS nsParts; idn <- intern nm; ensureSum fc (NS ns (UN (Basic idn))) args

ensureListSum : FC -> PrimType -> LowerM Nat
ensureListSum fc pt = ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT pt)]

lowerTwo : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> Ty -> Ty -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
           (UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) -> LowerM {world} (UOpId, FnBuilder)
lowerTwo cb fc aTy bTy lenv (aTm :: bTm :: _) b0 f =
  bindL (lowerExprU cb fc lenv aTm aTy b0) $ \(aU, b1) => bindL (lowerExprU cb fc lenv bTm bTy b1) $ \(bU, b2) => pure (f aU bU b2)
lowerTwo _ fc _ _ _ _ _ _ = failE (refuse RefPrimitive fc "binary primitive expects 2 arguments" "apply to 2 arguments")

lowerListWithBuilder : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> PrimType -> ListBuilderMode ->
                       Term vars -> LocalEnv vars -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerListWithBuilder cb fc pt mode xsTm lenv b0 =
  bindL (ensureListSum fc pt) $ \lsid =>
  bindL (lowerExprU cb fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) =>
  bindL (ensureListBuilderLoop (fcToLoc fc) lsid mode) $ \info =>
    let (bld0, b2) = emitBuilder b1 in pure (emitCall (fcToLoc fc) info [xsU, bld0] b2)

public export
lowerListToStr : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> PrimType -> Ty -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerListToStr cb fc pt elemTy = lowerListWithBuilder cb fc pt (LBMConcat elemTy)

public export
lowerStrNatHook : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> StrNatHook -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerStrNatHook cb fc StrFastConcat (xsTm :: _) lenv _ b0 = lowerListToStr cb fc StringType TStr xsTm lenv b0
lowerStrNatHook cb fc StrFastPack   (xsTm :: _) lenv _ b0 = lowerListToStr cb fc CharType TChar xsTm lenv b0
lowerStrNatHook cb fc StrUnlines    (xsTm :: _) lenv _ b0 = lowerListWithBuilder cb fc StringType LBMUnlines xsTm lenv b0
lowerStrNatHook cb fc StrJoinBy args lenv _ b0 =
  bindL (ensureListSum fc StringType) $ \lsid =>
  bindL (ensureListJoinByFn (fcToLoc fc) lsid) $ \info =>
    lowerTwo cb fc TStr (TSum lsid) lenv args b0 (\sep, xs => emitCall (fcToLoc fc) info [sep, xs])
lowerStrNatHook cb fc StrFastUnpack (sTm :: _) lenv _ b0 =
  bindL (ensureListSum fc CharType) $ \lsid =>
  bindL (lowerExprU cb fc lenv sTm TStr b0) $ \(sU, b1) => bindL (ensureStrUnpackFn (fcToLoc fc) lsid) $ \info =>
    pure $ do
      (blen, b2) <- emitBuiltin (fcToLoc fc) SymStrBytesLength [sU] b1
      let (z0, b3) = emitConst (CBits W64 Signed 0) b2
      emitCall (fcToLoc fc) info [sU, z0, blen] b3
lowerStrNatHook cb fc NatCmp args lenv (TSum ordSid) b0 = do
  st <- get LSt; let loc = fcToLoc fc
  bindL (needNamedCtor loc ordSid "LT" 0) $ \cLT =>
    bindL (needNamedCtor loc ordSid "EQ" 1) $ \cEQ =>
      bindL (needNamedCtor loc ordSid "GT" 2) $ \cGT =>
        lowerTwo cb fc TBig TBig lenv args b0 (\a, b => emitHookOp st.rustImports loc (OpNatCmp cLT cEQ cGT) [a, b])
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
trailingParamRange i (Local _ _ ix :: rest) = i == ixNat ix && trailingParamRange (S i) rest
trailingParamRange _ _ = False

freeAbove : Nat -> Term vs -> Bool
freeAbove bound tm = any (>= bound) (freeIndicesTerm 0 tm)

erasedPrefixDef : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe (Name, GlobalDef, List ClosedTerm))
erasedPrefixDef raw = do
  let (Ref _ Func n, fixed) = unwindApp raw | _ => pure Nothing
  full <- toFullNames n
  Just gd <- lookupCtxtExact full (!(get Ctxt)).gamma | Nothing => pure Nothing
  Just flags <- pure (binderMask (length fixed) gd.type) | Nothing => pure Nothing
  pure (toMaybe (all id flags) (full, gd, fixed))

unfoldForwardFn : {auto c : Ref Ctxt Defs} -> Nat -> (Name -> Bool) -> ClosedTerm -> Core Bool
unfoldForwardFn fuel target raw = do
  Just fn <- pure (etaDropAll raw) | Nothing => pure False
  Just (full, gd, fixed) <- erasedPrefixDef fn | Nothing => pure False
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
  Just (_, gd, fixed) <- erasedPrefixDef raw | Nothing => pure False
  PMDef _ ps body <- pure gd.definition | _ => pure False
  Just (sub, []) <- pure (substEnvFor ps fixed) | _ => pure False
  walkTree body $ \leaf, tree => case tree of
    STerm _ rhs => leafTerm leaf rhs >>= \rhsTm =>
      unfoldEmptyStr k (instantiateAll sub (replace {p = Term} (Data.List.appendNilRightNeutral ps) rhsTm))
    _ => pure False
unfoldEmptyStr _ _ = pure False

isStdMonoid : {auto c : Ref Ctxt Defs} -> (ClosedTerm -> Core Bool) -> (Name -> Bool) -> LocalEnv vars -> Term vars -> Core Bool
isStdMonoid checkNeut checkOp lenv dict = do
  False <- hasRuntimeArg lenv dict | True => pure False
  Just (_, obj) <- formedConstructor [] (substStaticEnv lenv dict) | Nothing => pure False
  let (Ref _ (DataCon _ _) mkMon, [_, semTm, neutTm]) = unwindApp obj | _ => pure False
  True <- isExactStdName ["Interfaces", "Prelude"] "MkMonoid" <$> toFullNames mkMon | False => pure False
  True <- checkNeut neutTm | False => pure False
  Just (_, semObj) <- formedConstructor [] semTm | Nothing => pure False
  let (Ref _ (DataCon _ _) mkSem, [_, opTm]) = unwindApp semObj | _ => pure False
  True <- isExactStdName ["Interfaces", "Prelude"] "MkSemigroup" <$> toFullNames mkSem | False => pure False
  unfoldForwardFn 3 checkOp opTm

isStdMonoidStr : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> Term vars -> Core Bool
isStdMonoidStr = isStdMonoid (unfoldEmptyStr 3)
  (\n => isExactStdName ["String", "Types", "Prelude"] "++" n || isExactStdName [] "prim__strAppend" n)

isStdMonoidList : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> Term vars -> Core Bool
isStdMonoidList = isStdMonoid
  (\neutTm => do
    Just (_, neutObj) <- formedConstructor [] neutTm | Nothing => pure False
    let (Ref _ (DataCon 0 1) nilN, [_]) = unwindApp neutObj | _ => pure False
    isExactStdName ["Basics", "Prelude"] "Nil" <$> toFullNames nilN)
  (isExactStdName ["List", "Types", "Prelude"] "++")

isStdFoldable : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                Bool -> LocalEnv vars -> Term vars -> Core Bool
isStdFoldable isList lenv dict = do
  False <- hasRuntimeArg lenv dict | True => pure False
  Just (_, obj) <- formedConstructor [] (substStaticEnv lenv dict) | Nothing => pure False
  let (Ref _ (DataCon _ _) mkFold, [_, _, _, _, _, _, foldMapTm]) = unwindApp obj | _ => pure False
  True <- isExactStdName ["Interfaces", "Prelude"] "MkFoldable" <$> toFullNames mkFold | False => pure False
  Just fm <- pure (etaDropAll foldMapTm) | Nothing => pure False
  Just (fmFull, gd, _) <- erasedPrefixDef fm | Nothing => pure False
  st <- get LSt
  False <- pure (isUserFCSet st.userModSet gd.location) | True => pure False
  pure $ case map (.text) (nameNS fmFull) of
    ["Types", "Prelude"] => isList
    ["SnocList", "Data"] => not isList
    _ => False

isIdentityFn : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> Term vars -> Core Bool
isIdentityFn lenv tm = case tm of
  Bind _ _ (Lam {}) (Local _ _ (MkIx 0)) => pure True
  _ => if !(hasRuntimeArg lenv tm) then pure False
       else unfoldForwardFn 2 (isExactStdName ["Basics", "Prelude"] "id") (substStaticEnv lenv tm)

lookupStdDef : {auto c : Ref Ctxt Defs} -> List String -> String -> (Def -> Bool) -> Core (Maybe Name)
lookupStdDef nsParts leaf okDef = do
  ns <- mkNS nsParts; idn <- intern leaf
  Just gd <- lookupCtxtExact (NS ns (UN (Basic idn))) (!(get Ctxt)).gamma | Nothing => pure Nothing
  pure (toMaybe (okDef gd.definition) gd.fullname)

lookupStdPm : {auto c : Ref Ctxt Defs} -> List String -> String -> Nat -> Core (Maybe Name)
lookupStdPm nsParts leaf arity = lookupStdDef nsParts leaf (\case PMDef _ ps _ => length ps == arity; _ => False)

lookupStdDCon : {auto c : Ref Ctxt Defs} -> List String -> String -> Int -> Nat -> Core (Maybe Name)
lookupStdDCon nsParts leaf tag arity = lookupStdDef nsParts leaf (\case DCon t ar _ => t == tag && ar == arity; _ => False)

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
    let isListT = isExactStdName ["Basics", "Prelude"] "List" tFull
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
        True <- isExactStdName ["Basics", "Prelude"] "List" <$> toFullNames mn | False => ok Nothing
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
            let idLam = Bind fc (MN (known Kx) 0) (Lam fc top Explicit mTm) (Local fc Nothing (MkIx 0))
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

extractIndex1 : {auto c : Ref Ctxt Defs} -> Term vars -> Core (Maybe (Either (Term vars) (Term vars)))
extractIndex1 tm = case unwindApp tm of
  (Ref _ (DataCon _ _) dn, [i0, _, _]) =>
    pure (toMaybe (isExactStdName ["Core", "Array"] "Idx1" !(toFullNames dn)) (Left i0))
  (Ref _ Func fn, args) => do
    full <- toFullNames fn
    if isExactStdName ["Core", "Array"] "idx1" full
      then pure (case reverse args of j :: _ => Just (Right j); [] => Nothing)
      else case reverse args of
        valTm :: qTm :: _ => do
          pureQ <- case qTm of
            Local {} => pure True
            Ref _ Func qn => isExactStdName ["Index", "Core", "Array"] "Lin" <$> toFullNames qn
            Ref _ (DataCon _ _) qn => (\f => isExactStdName ["Index", "Core", "Array"] "Lin" f || isExactStdName ["Core", "Array"] "Idx0" f) <$> toFullNames qn
            _ => pure False
          pure (toMaybe (pureQ && isExactStdName ["Index", "Core", "Array"] ":<" full) (Right valTm))
        _ => pure Nothing
  _ => pure Nothing

arrayElement : Nat -> LowerM (Maybe Ty)
arrayElement arrSid = bindL (lookupSumInfo arrSid) $ \info =>
  ok $ case map (\si => (si.isUnion, map (.fieldTys) si.ctors)) info of
    Just (False, [[e0], [e1, TIOArray el]]) => toMaybe (e0 == e1) el
    _ => Nothing

ensureIdx1DFn : Loc -> Nat -> Ty -> Ty -> LowerM FnInfo
ensureIdx1DFn loc arrSid jTy elTy =
  let jMode = if jTy == TBig then Borrow else Owned in
  bindL (needNamedCtor loc arrSid "Stored" 1) $ \cSto =>
    withSynth2 ("__idr_Array_idx1d[" ++ show arrSid ++ "," ++ show jTy ++ "," ++ show elTy ++ "@" ++ show loc ++ "]") "Array_idx1d"
      (TSum arrSid, Borrow) (jTy, jMode) elTy $ \_, arrP, jP, b0 => do
        (tg, b1) <- emitTag loc arrP b0
        (stoA, b2) <- switchArmE b1 $ \ba => do
          (sl, ba1) <- emitField loc cSto 1 arrP ba
          (off, ba2) <- if jTy == ti64 then Right (jP, ba1) else emitFinToI64 loc jP jTy ba1
          (v, ba3) <- emitArrayAccess loc sl off ReadSlot ba2
          Right (YieldValue v, ba3)
        (empA, b3) <- switchArmE b2 (\bb => Right (CrashAt CrashPremiseFalse loc, bb))
        Right (BranchOn tg [(1, stoA)] empA, b3)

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
           map Just <$> withSynth2 key "deceq" (argTy, mode) (argTy, mode) (TSum decSid) (\_, aP, bP, b0 =>
             let mkYes : FnBuilder -> Either FrontErr (UOpId, FnBuilder)
                 mkYes ba = emitCon loc cEq [] ba >>= \(r, ba1) => emitCon loc cYes [r] ba1
             in case argTy of
               TUnit => yieldB (mkYes b0)
               _ => do
                 (isEq, b1) <- if argTy == TBig then natCmpZeroB loc AluEq aP bP b0 else emitPrimAlu loc AluEq TBool [aP, bP] b0
                 (yesA, b2) <- switchArmE b1 (yieldB . mkYes)
                 (noA, b3)  <- switchArmE b2 $ \bb => do
                   (_, bl0) <- enterLambda loc noH [] bb
                   (nl, bb2) <- finishBody loc (CrashAt CrashPremiseFalse loc, bl0)
                   yieldB (emitCon loc cNo [nl] bb2)
                 Right (BranchOn isEq [(1, yesA)] noA, b3))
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
  Just idxRes <- extractIndex1 idxTm | Nothing => ok Nothing
  Just mAxisBound <- rank1AxisBound sCl | Nothing => ok Nothing
  let (jTm, jTy) = case idxRes of
        Left i0Tm   => (i0Tm, ti64)
        Right finTm => (finTm, maybe TBig finTyForBound mAxisBound)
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
    then bindL (withSynth2 ("__idr_fin_live[" ++ show ty ++ "@" ++ show loc ++ "]") "fin_live"
                  (TBig, Borrow) (TBig, Owned) ty (\_, lim, val => emitLiveFin loc (RequireFin CrashPremiseFalse) lim val ty)) $ \fn =>
           pure (emitCall loc fn [n, x] b0)
    else failE (refuseAt RefType loc ("requireLiveFin expects TBig limit/value and Fin storage destination, got " ++ show ty) "use bounded Fin operands")

public export
ensureFinCrashFn : {0 world : CheckedWorld} -> FC -> Ty -> LowerM {world} FnInfo
ensureFinCrashFn fc dstTy =
  let loc = fcToLoc fc in
  withSynthFn ("__idr_premise_crash[" ++ show dstTy ++ "@" ++ show loc ++ "]") "premise_crash"
    [] dstTy (\_, _, b => Right (CrashAt CrashPremiseFalse loc, b))

public export
emitFinCoerce : {0 world : CheckedWorld} -> {default CrashPremiseFalse cause : CrashCause} ->
                FC -> (mDstBound : Maybe Integer) -> (uid : UOpId) -> (actTy, expTy : Ty) -> (b0 : FnBuilder) ->
                LowerM {world} (Maybe (UOpId, FnBuilder))
emitFinCoerce {cause} fc mDstBound uid actTy expTy b0 =
  let loc = fcToLoc fc
      narrow : Maybe Integer -> Ty -> Core (Either FrontErr FnInfo)
      narrow bnd dstTy =
        withSynth1 ("__idr_fin_narrow_big[" ++ show dstTy ++ "," ++ show bnd ++ "," ++ show cause ++ "@" ++ show loc ++ "]")
          "fin_narrow_big" (TBig, Borrow) dstTy (\_, xP => emitNarrowFin loc cause xP bnd dstTy)
  in if tyOfNode b0 uid /= Just actTy then ok Nothing else
    case planFinCoerce mDstBound actTy expTy of
      Nothing => ok Nothing
      Just (InlineFin plan) => pure (map Just (coerceFinDirect loc uid actTy expTy plan b0))
      Just (InvokeFin FCBigGuard) =>
        bindL (narrow mDstBound TUnit) $ \info => pure (map (\(_, b1) => Just (uid, b1)) (emitCall loc info [uid] b0))
      Just (InvokeFin (FCBigToFin bnd)) =>
        bindL (narrow (Just bnd) expTy) $ \info => pure (map Just (emitCall loc info [uid] b0))
      Just (InvokeFin FCImpossibleCrash) =>
        bindL (ensureFinCrashFn fc expTy) $ \info => pure (map Just (emitCall loc info [] b0))

-- Two paths into the same child share its conversion. Project the
-- child only in its own arm and transfer it once to the tail call.
export
ensureUnionFinFn : FC -> SumInfo -> LowerM FnInfo
ensureUnionFinFn fc sinfo = do
  let loc = fcToLoc fc
  st <- get LSt
  bindL (resolveArms loc st.sumReg (numbers sinfo)) $ \armSpecs =>
    withSynth1 ("__idr_union_fin[" ++ show sinfo.sumId ++ "@" ++ show loc ++ "]") "union_fin"
      (TSum sinfo.sumId, Owned) TBig $ \_, cell, b0 => do
        (tag, b1) <- emitTag loc cell b0
        (arms, b2) <- buildArms loc cell armSpecs b1
        (defA, b3) <- switchArmE b2 (\bc => Right (CrashAt CrashPremiseFalse loc, bc))
        Right (BranchOn tag arms defA, b3)
  where
    resolveArms : {0 w : CheckedWorld} -> Loc -> SumRegistry w -> List CtorInfo -> Core (Either FrontErr (List (CtorInfo, Either FnInfo (Maybe Ty))))
    resolveArms _ _ [] = ok []
    resolveArms loc reg (ci :: rest) =
      let push = \arm => map ((ci, arm) ::) <$> resolveArms loc reg rest in
      case ci.fieldTys of
        []         => push (Right Nothing)
        [TSum sid] => case lookupSumInfoReg sid reg of
          Nothing    => failE (refuseAt RefType loc ("missing child sum#" ++ show sid ++ " in union_fin") "register child sum")
          Just child => bindL (ensureUnionFinFn fc child) (push . Left)
        [ty]       => push (Right (Just ty))
        _          => failE (ErrInternal (show ci.ctorName) Misfit)

    buildArms : Loc -> UOpId -> List (CtorInfo, Either FnInfo (Maybe Ty)) -> FnBuilder ->
                Either FrontErr (List (Integer, RegionId), FnBuilder)
    buildArms _ _ [] b = Right ([], b)
    buildArms loc cell ((ci, kind) :: rest) b = do
      (armR, b1) <- switchArmE b $ \ba => case kind of
        Right Nothing     => let (z, ba1) = emitConst (CBig 0) ba in Right (YieldValue z, ba1)
        Right (Just TBig) => yieldB (emitField loc ci 0 cell ba)
        Left childFn      => (\(u, ba1) => (TailTo childFn [u], ba1)) <$> emitField loc ci 0 cell ba
        Right (Just ty)   => do
          (u, ba1) <- emitField loc ci 0 cell ba
          fv <- emitFinUnwrap loc u ty ba1
          yieldB (emitCast loc CastNumWiden TBig fv.fvRaw fv.fvBuilder)
      (more, b2) <- buildArms loc cell rest b1
      Right ((cast ci.ctorId, armR) :: more, b2)

public export
ensureFinStrengthenFn : FC -> Nat -> Ty -> Ty -> Maybe Integer -> LowerM FnInfo
ensureFinStrengthenFn fc maySid srcTy dstTy mBnd = let loc = fcToLoc fc in
  bindL (needNamedCtor loc maySid "Nothing" 0) $ \cNothing =>
  bindL (needNamedCtor loc maySid "Just" 1) $ \cJust => case mBnd of
    Just bnd =>
      withSynth1 ("__idr_fin_strengthen[" ++ show maySid ++ "," ++ show srcTy ++ "," ++ show dstTy ++ "," ++ show bnd ++ "]") "fin_strengthen"
        (srcTy, if srcTy == TBig then Borrow else Owned) (TSum maySid) (\_, x => emitStrengthenFin loc cNothing cJust x srcTy dstTy bnd)
    Nothing =>
      withSynth2 ("__idr_fin_strengthen_dyn[" ++ show maySid ++ "]") "fin_strengthen_dyn"
        (TBig, Borrow) (TBig, Borrow) (TSum maySid) (\_, n, x => emitLiveFin loc (OptionalFin cNothing cJust) n x dstTy)
