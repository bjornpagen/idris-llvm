-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String bulk operations (fastConcat, fastPack, fastUnpack) and Nat arithmetic hooks.
module Front.Lower.Hooks.Strings

import Core.Context
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.Vect
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks.Util
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Data.StringMap
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

export
ensureSynthFn : {0 n : Nat} -> String -> String -> Vect n (Ty, OwnershipMode) -> Ty ->
                (IntMap SumInfo -> FnInfo -> Vect n UOpId -> FnBuilder -> Core (Either FrontErr FnGraph)) -> LowerM FnInfo
ensureSynthFn key stem params retTy build = do
  st <- get LSt
  case StringMap.lookup key st.fnMap of
    Just (SpecResolved info) => ok info
    Just (SpecPending info)  => ok info
    Just (SpecRejected err)  => failE err
    Nothing => do
      info <- newFn ("idr___" ++ stem) (toList params) retTy
      let (pIds, b0) = initFnBuilder info
      Just ids <- pure (zipVectList params pIds) | Nothing => failE (ErrInternal info.mangledName Misfit)
      update LSt { fnMap $= StringMap.insert key (SpecPending info) }
      Right fg <- build st.sumInfos info ids b0
        | Left err => do update LSt { fnMap $= StringMap.insert key (SpecRejected err) }; failE err
      update LSt { fnMap $= StringMap.insert key (SpecResolved info), fnGraphs $= SortedMap.insert info.fnId fg }
      ok info

switchArm : FnBuilder -> (FnBuilder -> Either FrontErr RegionEnd) -> Either FrontErr (RegionId, FnBuilder)
switchArm b0 f = f (enterArm b0) >>= finishSubE

construct : Loc -> IntMap SumInfo -> Nat -> Nat -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
construct loc sums sid cid args b = requireCtor loc sums sid cid >>= \ci => emitCon loc ci args b

yield : Either FrontErr (UOpId, FnBuilder) -> Either FrontErr RegionEnd
yield = map (\(u, b) => (YieldValue u, b))

ensureListToStrFn : Loc -> Nat -> Ty -> LowerM FnInfo
ensureListToStrFn loc listSid elemTy =
  ensureSynthFn ("__idr_list_to_str[" ++ show listSid ++ "," ++ show elemTy ++ "]") "list_to_str"
    [(TSum listSid, Owned), (TBuilder, Owned)] TStr $ \sums, info, [curL, curB], b0 => pure $ do
      (tagU, b1) <- emitTag loc curL b0
      (nilA, b2)  <- switchArm b1 (yield . emitBuiltin loc SymStrFreeze [curB])
      (consA, b3) <- switchArm b2 (\bb => do
        ci <- requireCtor loc sums listSid 1
        (hd, bb1) <- emitField loc ci 0 curL bb
        (tl, bb2) <- emitField loc ci 1 curL bb1
        (cb', bb3) <- emitStrPutPart loc curB hd bb2
        Right (TailTo info [tl, cb'], bb3))
      (defA, b4)  <- switchArm b3 (\bc => Right (CrashAt CrashNoClauseMatched loc, bc))
      finishRootE (BranchOn tagU [(0, nilA), (1, consA)] defA, b4)

||| O(N) forward UTF-8 string unpacker lowered to a zero-stack TRMC destination loop.
ensureStrUnpackFn : Loc -> Nat -> LowerM FnInfo
ensureStrUnpackFn loc listSid =
  ensureSynthFn ("__idr_str_unpack[" ++ show listSid ++ "]") "str_unpack"
    [(TStr, Borrow), (ti64, Owned), (ti64, Owned)] (TSum listSid) $ \sums, info, [sP, oP, nP], b0 => pure $ do
      (done, b1) <- emitPrimAlu loc AluSLe TBool [nP, oP] b0
      (doneA, b2) <- switchArm b1 (yield . construct loc sums listSid 0 [])
      (stepA, b3) <- switchArm b2 (\bb => do
        (ch, bb1) <- emitBuiltin loc SymStrScalarAt [sP, oP] bb
        (st, bb2) <- emitBuiltin loc SymStrScalarBytes [ch] bb1
        (no, bb3) <- emitPrimAlu loc AluAdd ti64 [oP, st] bb2
        (tl, bb4) <- emitCall loc info [sP, no, nP] bb3
        yield (construct loc sums listSid 1 [ch, tl] bb4))
      finishRootE (BranchOn done [(1, doneA)] stepA, b3)

||| Zero-allocation O(prefix bytes) UTF-8 prefix predicate lowered to a tail loop.
ensureStrIsPrefixLoopFn : Loc -> LowerM FnInfo
ensureStrIsPrefixLoopFn loc =
  ensureSynthFn "__idr_str_is_prefix_go" "str_is_prefix_go"
    [(TStr, Borrow), (TStr, Borrow), (ti64, Owned), (ti64, Owned)] TBool $ \_, info, [pP, sP, oP, nP], b0 => pure $ do
      (done, b1) <- emitPrimAlu loc AluSLe TBool [nP, oP] b0
      (doneA, b2) <- switchArm b1 (\ba => let (tU, ba1) = emitConst (CBool True) ba in Right (YieldValue tU, ba1))
      (stepA, b3) <- switchArm b2 (\bb => do
        (cp, bb1) <- emitBuiltin loc SymStrScalarAt [pP, oP] bb
        (cs, bb2) <- emitBuiltin loc SymStrScalarAt [sP, oP] bb1
        (eq, bb3) <- emitPrimAlu loc AluEq TBool [cp, cs] bb2
        (neA, bb4) <- switchArm bb3 (\bc => let (fU, bc1) = emitConst (CBool False) bc in Right (YieldValue fU, bc1))
        (eqA, bb5) <- switchArm bb4 (\bd => do
          (st, bd1) <- emitBuiltin loc SymStrScalarBytes [cp] bd
          (no, bd2) <- emitPrimAlu loc AluAdd ti64 [oP, st] bd1
          Right (TailTo info [pP, sP, no, nP], bd2))
        Right (BranchOn eq [(1, eqA)] neA, bb5))
      finishRootE (BranchOn done [(1, doneA)] stepA, b3)

ensureStrIsPrefixFn : Loc -> LowerM FnInfo
ensureStrIsPrefixFn loc =
  bindL (ensureStrIsPrefixLoopFn loc) $ \loopInfo =>
    ensureSynthFn "__idr_str_is_prefix" "str_is_prefix"
      [(TStr, Borrow), (TStr, Borrow)] TBool $ \_, _, [pP, sP], b0 => pure $ do
        (pLen, b1) <- emitBuiltin loc SymStrBytesLength [pP] b0
        (sLen, b2) <- emitBuiltin loc SymStrBytesLength [sP] b1
        (fits, b3) <- emitPrimAlu loc AluSLe TBool [pLen, sLen] b2
        (okA, b4) <- switchArm b3 (\ba => do
          let (z0, ba1) = emitConst (CBits W64 Signed 0) ba
          Right (TailTo loopInfo [pP, sP, z0, pLen], ba1))
        (noA, b5) <- switchArm b4 (\bb => let (fU, bb1) = emitConst (CBool False) bb in Right (YieldValue fU, bb1))
        finishRootE (BranchOn fits [(1, okA)] noA, b5)

||| Total bounds-checked scalar lookup lowering `Linear.String.Iterator.strCharAt`
||| directly to `idris_rt_str_index` without intermediate substring allocation.
ensureStrCharAtFn : Loc -> LowerM FnInfo
ensureStrCharAtFn loc =
  ensureSynthFn "__idr_str_char_at" "str_char_at"
    [(TStr, Borrow), (ti64, Owned)] TChar $ \_, _, [sP, iP], b0 => pure $ do
      (nU, b1)  <- emitBuiltin loc SymStrLength [sP] b0
      (iu, b2)  <- emitCast loc CastBitcast (TInt W64 Unsigned) iP b1
      (nu, b3)  <- emitCast loc CastBitcast (TInt W64 Unsigned) nU b2
      (okB, b4) <- emitPrimAlu loc AluULt TBool [iu, nu] b3
      (okA, b5) <- switchArm b4 (yield . emitBuiltin loc SymStrIndex [sP, iP])
      (noA, b6) <- switchArm b5 (\ba => let (nul, ba1) = emitConst (CChar '\0') ba in Right (YieldValue nul, ba1))
      finishRootE (BranchOn okB [(1, okA)] noA, b6)

ensureNamedSum : FC -> List String -> String -> List ClosedTerm -> LowerM Nat
ensureNamedSum fc nsParts nm args = do ns <- mkNS nsParts; idn <- intern nm; ensureSum fc (NS ns (UN (Basic idn))) args

lowerTwo : LowerCallbacks -> FC -> Ty -> Ty -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
           (UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) -> LowerM (UOpId, FnBuilder)
lowerTwo cb fc aTy bTy lenv (aTm :: bTm :: _) b0 f =
  bindL (cb.cbLowerExpr fc lenv aTm aTy b0) $ \(aU, b1) => bindL (cb.cbLowerExpr fc lenv bTm bTy b1) $ \(bU, b2) => pure (f aU bU b2)
lowerTwo _ fc _ _ _ _ _ _ = failE (refuse RefPrimitive fc "binary primitive expects 2 arguments" "apply to 2 arguments")

lowerListToStr : LowerCallbacks -> FC -> PrimType -> Ty -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerListToStr cb fc pt elemTy xsTm lenv b0 =
  bindL (ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT pt)]) $ \lsid =>
  bindL (cb.cbLowerExpr fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) => bindL (ensureListToStrFn (fcToLoc fc) lsid elemTy) $ \info =>
    let (bld0, b2) = emitBuilder b1 in pure (emitCall (fcToLoc fc) info [xsU, bld0] b2)

natCmpZero : Loc -> AluOp -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
natCmpZero loc op a b s = do
  (ord, s1) <- emitBuiltin loc SymBigCmp [a, b] s
  let (z, s2) = emitConst (CBits W32 Signed 0) s1
  emitPrimAlu loc op TBool [ord, z] s2

public export
lowerStrNatHook : LowerCallbacks -> FC -> StrNatHook -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerStrNatHook cb fc StrByteLen (sTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv sTm TStr b0) $ \(sU, b1) => pure (emitBuiltin (fcToLoc fc) SymStrBytesLength [sU] b1)
lowerStrNatHook cb fc StrFastConcat (xsTm :: _) lenv _ b0 = lowerListToStr cb fc StringType TStr xsTm lenv b0
lowerStrNatHook cb fc StrFastPack   (xsTm :: _) lenv _ b0 = lowerListToStr cb fc CharType TChar xsTm lenv b0
lowerStrNatHook cb fc StrFastUnpack (sTm :: _) lenv _ b0 =
  bindL (ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT CharType)]) $ \lsid =>
  bindL (cb.cbLowerExpr fc lenv sTm TStr b0) $ \(sU, b1) => bindL (ensureStrUnpackFn (fcToLoc fc) lsid) $ \info =>
    pure $ do
      (blen, b2) <- emitBuiltin (fcToLoc fc) SymStrBytesLength [sU] b1
      let (z0, b3) = emitConst (CBits W64 Signed 0) b2
      emitCall (fcToLoc fc) info [sU, z0, blen] b3
lowerStrNatHook cb fc StrIsPrefixOf args lenv _ b0 = bindL (ensureStrIsPrefixFn (fcToLoc fc)) $ \info =>
  lowerTwo cb fc TStr TStr lenv args b0 (\p, s => emitCall (fcToLoc fc) info [p, s])
lowerStrNatHook cb fc StrCharAt args lenv _ b0 = bindL (ensureStrCharAtFn (fcToLoc fc)) $ \info =>
  lowerTwo cb fc TStr ti64 lenv args b0 (\s, i => emitCall (fcToLoc fc) info [s, i])
lowerStrNatHook cb fc NatFromBig (xTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv xTm TBig b0) $ \(xU, b1) => pure (emitBuiltin (fcToLoc fc) SymNatFromBig [xU] b1)
lowerStrNatHook cb fc NatToBig (xTm :: _) lenv _ b0 = cb.cbLowerExpr fc lenv xTm TBig b0
lowerStrNatHook cb fc NatPlus  args lenv _ b0 = lowerTwo cb fc TBig TBig lenv args b0 (\a, b, s => emitBuiltin (fcToLoc fc) SymBigAdd [a, b] s)
lowerStrNatHook cb fc NatMinus args lenv _ b0 = lowerTwo cb fc TBig TBig lenv args b0 $ \a, b, s => do
  (d, s1) <- emitBuiltin (fcToLoc fc) SymBigSub [a, b] s
  emitBuiltin (fcToLoc fc) SymNatFromBig [d] s1
lowerStrNatHook cb fc NatMult  args lenv _ b0 = lowerTwo cb fc TBig TBig lenv args b0 (\a, b, s => emitBuiltin (fcToLoc fc) SymBigMul [a, b] s)
lowerStrNatHook cb fc NatEq    args lenv _ b0 = lowerTwo cb fc TBig TBig lenv args b0 (natCmpZero (fcToLoc fc) AluEq)
lowerStrNatHook cb fc NatLte   args lenv _ b0 = lowerTwo cb fc TBig TBig lenv args b0 (natCmpZero (fcToLoc fc) AluSLe)
lowerStrNatHook cb fc NatCmp   args lenv (TSum ordSid) b0 = do
  st <- get LSt
  lowerTwo cb fc TBig TBig lenv args b0 $ \a, b, s => do
    let loc = fcToLoc fc
    (ord, s1) <- emitBuiltin loc SymBigCmp [a, b] s
    let (z32, s2) = emitConst (CBits W32 Signed 0) s1
    (isLt, s3) <- emitPrimAlu loc AluSLt TBool [ord, z32] s2
    (isEq, s4) <- emitPrimAlu loc AluEq TBool [ord, z32] s3
    (cLT, s5) <- construct loc st.sumInfos ordSid 0 [] s4
    (cEQ, s6) <- construct loc st.sumInfos ordSid 1 [] s5
    (cGT, s7) <- construct loc st.sumInfos ordSid 2 [] s6
    (eg, s8) <- emitWhere loc isEq cEQ cGT s7
    emitWhere loc isLt cLT eg s8
lowerStrNatHook cb fc (NatDivMod sym) args lenv _ b0 = do
  st <- get LSt; let loc = crashLoc st fc
  lowerTwo cb fc TBig TBig lenv args b0 $ \a, b, s => do
    (d, s1) <- emitGuardVal GuardNonZero CrashPremiseFalse loc b [] s
    emitBuiltin loc sym [a, d] s1
lowerStrNatHook _ fc _ _ _ _ _ =
  failE (refuse RefPrimitive fc "string/Nat primitive received unexpected arity or type" "check primitive arguments")

bindM : Core (Either FrontErr (Maybe a)) -> (a -> Core (Either FrontErr (Maybe b))) -> Core (Either FrontErr (Maybe b))
bindM m k = bindL m (maybe (ok Nothing) k)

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

public export total
emitFinUnwrap : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr (UOpId, Width, FnBuilder)
emitFinUnwrap loc u (TFin b) b0 =
  let w = finBoundWidth b in map (\(v, b1) => (v, w, b1)) (emitCast loc CastBitcast (TInt w Unsigned) u b0)
emitFinUnwrap _   u (TInt w Unsigned) b0 = Right (u, w, b0)
emitFinUnwrap loc _ ty _ =
  Left (refuseAt RefType loc ("expected bounded unsigned Fin scalar, got " ++ show ty) "internal Fin scalar unwrap")

-- The low 62 bits of a number, and whether they are all of it: each number
-- from 0 below 2^62 is held in the word itself, so nothing is allocated.
lowBits : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, UOpId, FnBuilder)
lowBits loc x b0 = do
  let (mask, b1) = emitConst (CBits W64 Unsigned (pow2Width W64 `div` 4 - 1)) b0
  (raw, b2) <- emitCast loc CastNumNarrow (TInt W64 Unsigned) x b1
  (low, b3) <- emitPrimAlu loc AluAnd (TInt W64 Unsigned) [raw, mask] b2
  (back, b4) <- emitCast loc CastNumWiden TBig low b3
  (whole, b5) <- natCmpZero loc AluEq x back b4
  Right (low, whole, b5)

-- Delay the narrower representation until the successful arm.
FinChoice : Type
FinChoice = Either FrontErr (UOpId, FnBuilder -> Either FrontErr (UOpId, FnBuilder), FnBuilder)

narrowBelow : Loc -> UOpId -> Maybe Integer -> Ty -> FnBuilder -> FinChoice
narrowBelow loc x Nothing ty b0 = do
  (ok, b1) <- uncurry (\zero => natCmpZero loc AluSLe zero x) (emitConst (CBig 0) b0)
  Right (ok, \b => Right (if ty == TUnit then emitConst CUnit b else (x, b)), b1)
narrowBelow loc x (Just below) ty b0 = do
  (raw, natural, under, b1) <- if below <= pow2Width W64 `div` 4
    then do
      (low, whole, b1) <- lowBits loc x b0
      (under, b2) <- uncurry (\lim => emitPrimAlu loc AluULt TBool [low, lim]) (emitConst (CBits W64 Unsigned below) b1)
      Right (low, whole, under, b2)
    else do
      (natural, b1) <- uncurry (\zero => natCmpZero loc AluSLe zero x) (emitConst (CBig 0) b0)
      (under, b2) <- uncurry (natCmpZero loc AluSLt x) (emitConst (CBig below) b1)
      (raw, b3) <- emitCast loc CastNumNarrow (TInt W64 Unsigned) x b2
      Right (raw, natural, under, b3)
  (fits, b2) <- emitWhere loc natural under natural b1
  Right (fits, \b => case ty of TBig => Right (x, b); TUnit => Right (emitConst CUnit b); _ => emitFinWrap loc raw below ty b, b2)

-- The index and the storage can impose different bounds. The first is
-- a live natural, so compare it before any truncation to a machine word.
liveBelow : Loc -> UOpId -> UOpId -> Ty -> FnBuilder -> FinChoice
liveBelow loc n x ty b = do
  (under, b1) <- natCmpZero loc AluSLt x n b
  (fits, value, b2) <- narrowBelow loc x (finBoundOfTy ty) ty b1
  (both, b3) <- emitWhere loc under fits under b2
  Right (both, value, b3)

emitFinToI64 : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitFinToI64 _   _ TUnit b0 = Right (emitConst (CBits W64 Signed 0) b0)
emitFinToI64 loc u TBig  b0 = do
  -- A false proof can put any number below an array's length. One that is more
  -- than its low bits becomes an index no array has, for the guard to refuse.
  (low, whole, b1) <- lowBits loc u b0
  (raw, b2) <- emitCast loc CastBitcast ti64 low b1
  uncurry (emitWhere loc whole raw) (emitConst (CBits W64 Signed (pow2Width W64 `div` 4)) b2)
emitFinToI64 loc u ty    b0 = do
  (raw, w, b1) <- emitFinUnwrap loc u ty b0
  emitCast loc (if w == W64 then CastBitcast else CastZExt) ti64 raw b1

ensureIdx1DFn : Loc -> Nat -> Ty -> Ty -> LowerM FnInfo
ensureIdx1DFn loc arrSid jTy elTy =
  let jMode = if jTy == TBig then Borrow else Owned in
  ensureSynthFn ("__idr_Array_idx1d[" ++ show arrSid ++ "," ++ show jTy ++ "," ++ show elTy ++ "@" ++ show loc ++ "]") "Array_idx1d"
    [(TSum arrSid, Borrow), (jTy, jMode)] elTy $ \sums, _, [arrP, jP], b0 => pure $ do
      (tg, b1) <- emitTag loc arrP b0
      (stoA, b2) <- switchArm b1 (\ba => do
        ci <- requireCtor loc sums arrSid 1
        (sl, ba1) <- emitField loc ci 1 arrP ba
        (off, ba2) <- emitFinToI64 loc jP jTy ba1
        (v, ba3) <- emitArrayAccess loc sl off ReadSlot ba2
        Right (YieldValue v, ba3))
      (empA, b3) <- switchArm b2 (\bb => Right (CrashAt CrashPremiseFalse loc, bb))
      finishRootE (BranchOn tg [(1, stoA)] empA, b3)

ensureDecEqFn : FC -> Ty -> Nat -> List Ty -> List Ty -> LowerM (Maybe FnInfo)
ensureDecEqFn fc argTy decSid [TSum eqSid] [TClosure noCid] =
  bindL (requireClosHandle fc noCid) $ \noH => case noH.closBinder of
    RuntimeBinder {} =>
      let isNat = argTy == TBig
          key = "__idr_deceq[" ++ show argTy ++ "," ++ show decSid ++ "," ++ show eqSid ++ "," ++ show noCid ++ "]"
          mode = if isNat then Borrow else Owned
      in map Just <$> ensureSynthFn key "deceq" [(argTy, mode), (argTy, mode)] (TSum decSid) (\sums, _, [aP, bP], b0 => pure $
        let loc = fcToLoc fc
            mkYes : FnBuilder -> Either FrontErr (UOpId, FnBuilder)
            mkYes ba = do (r, ba1) <- construct loc sums eqSid 0 [] ba; construct loc sums decSid 0 [r] ba1
        in case argTy of
          TUnit => mkYes b0 >>= \(y, b1) => finishRootE (YieldValue y, b1)
          _ => do
            (isEq, b1) <- if isNat then natCmpZero loc AluEq aP bP b0 else emitPrimAlu loc AluEq TBool [aP, bP] b0
            (yesA, b2) <- switchArm b1 (yield . mkYes)
            (noA, b3)  <- switchArm b2 (\bb => do
              (_, bl0) <- enterLambda loc noH [] bb
              (nl, bb2) <- finishBody loc (CrashAt CrashPremiseFalse loc, bl0)
              yield (construct loc sums decSid 1 [nl] bb2))
            finishRootE (BranchOn isEq [(1, yesA)] noA, b3))
    ErasedBinder => ok Nothing
ensureDecEqFn _ _ _ _ _ = ok Nothing

emitNatDecEq : LowerCallbacks -> FC -> Ty -> Nat -> Term vars -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
emitNatDecEq cb fc argTy decSid aTm bTm lenv b0 = bindL (lookupSumInfo decSid) $ \sinfo => case map (.ctors) sinfo of
  Just [cYes, cNo] =>
    bindM (ensureDecEqFn fc argTy decSid cYes.fieldTys cNo.fieldTys) $ \info =>
      map Just <$> lowerTwo cb fc argTy argTy lenv [aTm, bTm] b0 (\a, b => emitCall (fcToLoc fc) info [a, b])
  _ => ok Nothing

public export
tryLowerNatDecEq : LowerCallbacks -> FC -> DecEqKind -> Name -> List (Term vars) -> LocalEnv vars -> Ty ->
                   FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
tryLowerNatDecEq cb fc FastArrIdx1D _ [aTm, sTm, arrTm, idxTm] lenv expTy b0 = do
  let sCl = substStaticEnv lenv sTm; aCl = substStaticEnv lenv aTm
  Just jTm <- extractIndex1 idxTm | Nothing => ok Nothing
  Just mAxisBound <- rank1AxisBound sCl | Nothing => ok Nothing
  let jTy = maybe TBig finTyForBound mAxisBound
  bindL (lowerTypeTerm fc aCl) $ \elTy => if elTy /= expTy then ok Nothing
    else bindL (ensureNamedSum fc ["Array", "Core"] "Array" [sCl, aCl]) $ \arrSid =>
         bindM (arrayElement arrSid) $ \elTy' => if elTy' /= elTy then ok Nothing
           else get LSt >>= \st => bindL (ensureIdx1DFn (crashLoc st fc) arrSid jTy elTy) $ \idxFn =>
                bindL (cb.cbLowerExpr fc lenv arrTm (TSum arrSid) b0) $ \(arrU, b1) =>
                bindL (cb.cbLowerExpr fc lenv jTm jTy b1) $ \(jU, b2) =>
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

branchMaybe : Loc -> IntMap SumInfo -> Nat -> UOpId ->
              (FnBuilder -> Either FrontErr (UOpId, FnBuilder)) ->
              FnBuilder -> Either FrontErr FnGraph
branchMaybe loc sums maySid cond onJust b0 = do
  (yesA, b1) <- switchArm b0 (\ba => onJust ba >>= \(v, ba1) => yield (construct loc sums maySid 1 [v] ba1))
  (noA, b2)  <- switchArm b1 (\bb => yield (construct loc sums maySid 0 [] bb))
  finishRootE (BranchOn cond [(1, yesA)] noA, b2)

branchGuard : Loc -> CrashCause -> FinChoice -> Either FrontErr FnGraph
branchGuard loc cause choice = do
  (okB, onOk, b0) <- choice
  (okA, b1)  <- switchArm b0 (yield . onOk)
  (badA, b2) <- switchArm b1 (\bb => Right (CrashAt cause loc, bb))
  finishRootE (BranchOn okB [(1, okA)] badA, b2)

ensureFinNarrowBigFn : FC -> CrashCause -> Maybe Integer -> Ty -> LowerM FnInfo
ensureFinNarrowBigFn fc cause bound dstTy = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_fin_narrow_big[" ++ show dstTy ++ "," ++ show bound ++ "," ++ show cause ++ "@" ++ show loc ++ "]") "fin_narrow_big"
    [(TBig, Borrow)] dstTy $ \_, _, [xP], b0 => pure $
      if maybe False (<= 0) bound then finishRootE (CrashAt cause loc, b0)
      else branchGuard loc cause (narrowBelow loc xP bound dstTy b0)

export
finStorage : Ty -> Bool
finStorage t = t == TBig || isJust (finBoundOfTy t)

export
requireLiveFin : FC -> Ty -> UOpId -> UOpId -> FnBuilder -> LowerM (UOpId, FnBuilder)
requireLiveFin fc ty n x b = do
  let loc = fcToLoc fc
  Right fn <- ensureSynthFn ("__idr_fin_live[" ++ show ty ++ "@" ++ show loc ++ "]") "fin_live"
    [(TBig, Borrow), (TBig, Owned)] ty (\_, _, [lim, val], start =>
      pure (branchGuard loc CrashPremiseFalse (liveBelow loc lim val ty start)))
    | Left err => failE err
  pure (emitCall loc fn [n, x] b)

public export
ensureFinCrashFn : FC -> Ty -> LowerM FnInfo
ensureFinCrashFn fc dstTy = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_premise_crash[" ++ show dstTy ++ "@" ++ show loc ++ "]") "premise_crash"
    [] dstTy $ \_, _, [], b0 => finishRootM (CrashAt CrashPremiseFalse loc, b0)

-- Check the mathematical value before converting it to the payload width.
export
finLiteral : Ty -> Maybe Integer -> Integer -> Maybe ConstVal
finLiteral ty bound k = do
  guard (k >= 0 && maybe True (k <) bound && maybe True (k <) (finBoundOfTy ty))
  case ty of
    TUnit => Just CUnit
    TFin b => Just (CFin b (cast k))
    TInt w Unsigned => Just (CBits w Unsigned k)
    TBig => Just (CBig k)
    _ => Nothing

public export
emitFinCoerce : {default CrashPremiseFalse cause : CrashCause} ->
                FC -> Maybe Integer -> UOpId -> Ty -> Ty -> FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
emitFinCoerce {cause} fc mDstBound uid actTy expTy b0 =
  let loc = fcToLoc fc
      call1 : Core (Either FrontErr FnInfo) -> List UOpId -> Core (Either FrontErr (Maybe (UOpId, FnBuilder)))
      call1 mkFn as = bindL mkFn $ \info => pure (map Just (emitCall loc info as b0))
  in case (actTy, expTy) of
    (TBig, TBig) => bindL (ensureFinNarrowBigFn fc cause mDstBound TUnit) $ \info => pure (map (\(_, b1) => Just (uid, b1)) (emitCall loc info [uid] b0))
    (TUnit, _) => case finLiteral expTy mDstBound 0 of
      Just CUnit => ok (Just (uid, b0))
      Just cv => ok (Just (emitConst cv b0))
      Nothing => if finStorage expTy
        then call1 (ensureFinCrashFn fc expTy) [] else ok Nothing
    (TBig, _) => maybe (ok Nothing) (\tyBnd => call1 (ensureFinNarrowBigFn fc cause (Just (maybe tyBnd (min tyBnd) mDstBound)) expTy) [uid]) (finBoundOfTy expTy)
    _ => case finBoundOfTy actTy of
      Just srcBnd => do
        Just tyBnd <- pure (if expTy == TBig then Just srcBnd else finBoundOfTy expTy) | Nothing => ok Nothing
        let bnd = maybe tyBnd (min tyBnd) mDstBound
        if bnd <= 0 then call1 (ensureFinCrashFn fc expTy) []
         else if actTy == expTy && srcBnd <= bnd then ok (Just (uid, b0))
         else pure $ do
          (raw, _, b1) <- emitFinUnwrap loc uid actTy b0
          b2 <- emitBelow loc raw srcBnd bnd b1
          Just <$> if expTy == TBig then emitCast loc CastNumWiden TBig raw b2
                                   else emitFinWrap loc raw (min srcBnd bnd) expTy b2
      Nothing => ok Nothing

-- Two paths into the same child share its conversion. Project the
-- child only in its own arm and transfer it once to the tail call.
export
ensureUnionFinFn : FC -> SumInfo -> LowerM FnInfo
ensureUnionFinFn fc sinfo =
  ensureSynthFn ("__idr_union_fin[" ++ show sinfo.sumId ++ "@" ++ show loc ++ "]") "union_fin"
    [(TSum sinfo.sumId, Owned)] TBig $ \_, _, [cell], b =>
      bindL (pure (emitTag loc cell b)) $ \(tag, start) => arms cell tag (numbers sinfo) [] start
  where
    loc : Loc
    loc = fcToLoc fc
    arm : UOpId -> CtorInfo -> FnBuilder -> Core (Either FrontErr RegionEnd)
    arm cell ci b = case ci.fieldTys of
      [] => pure (yield (Right (emitConst (CBig 0) b)))
      [ty] => bindL (pure (emitField loc ci 0 cell b)) $ \(u, next) => case ty of
        TBig => ok (YieldValue u, next)
        TSum sid => bindL (lookupSumInfo sid) $ \case
          Nothing => failE (ErrInternal (builderFnName b) Misfit)
          Just child => bindL (ensureUnionFinFn fc child) $ \fn => ok (TailTo fn [u], next)
        _ => pure (emitFinUnwrap loc u ty next >>= \(raw, _, end) => yield (emitCast loc CastNumWiden TBig raw end))
      _ => failE (ErrInternal (builderFnName b) Misfit)
    arms : UOpId -> UOpId -> List CtorInfo -> List (Integer, RegionId) -> FnBuilder -> Core (Either FrontErr FnGraph)
    arms _ tag [] done b = bindL (finishSubRegionM (CrashAt CrashPremiseFalse loc, enterArm b)) $ \(bad, next) =>
      finishRootM (BranchOn tag done bad, next)
    arms cell tag (ci :: rest) done b = bindL (arm cell ci (enterArm b)) $ \body =>
      bindL (finishSubRegionM body) $ \(r, next) => arms cell tag rest ((cast ci.ctorId, r) :: done) next

public export
ensureFinStrengthenFn : FC -> Nat -> Ty -> Ty -> Maybe Integer -> LowerM FnInfo
ensureFinStrengthenFn fc maySid srcTy dstTy (Just bnd) = let loc = fcToLoc fc in
  let srcMode = if srcTy == TBig then Borrow else Owned in
  ensureSynthFn ("__idr_fin_strengthen[" ++ show maySid ++ "," ++ show srcTy ++ "," ++ show dstTy ++ "," ++ show bnd ++ "]") "fin_strengthen"
    [(srcTy, srcMode)] (TSum maySid) $ \sums, _, [xP], b0 => pure $
      if bnd <= 0 then construct loc sums maySid 0 [] b0 >>= \(n, b1) => finishRootE (YieldValue n, b1)
      else let lim = maybe bnd (min bnd) (finBoundOfTy dstTy) in case srcTy of
        TBig => narrowBelow loc xP (Just lim) dstTy b0 >>= \(okB, value, b1) => branchMaybe loc sums maySid okB value b1
        _ => do
          (uSrc, srcW, b1) <- emitFinUnwrap loc xP srcTy b0
          let (bndU, b2) = emitConst (CBits srcW Unsigned lim) b1
          (okB, b3) <- emitPrimAlu loc AluULt TBool [uSrc, bndU] b2
          branchMaybe loc sums maySid okB (if dstTy == TBig then emitCast loc CastNumWiden TBig uSrc else emitFinWrap loc uSrc lim dstTy) b3
ensureFinStrengthenFn fc maySid _ dstTy Nothing = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_fin_strengthen_dyn[" ++ show maySid ++ "]") "fin_strengthen_dyn"
    [(TBig, Borrow), (TBig, Borrow)] (TSum maySid) $ \sums, _, [nP, xP], b0 => pure $ do
      (fits, value, b1) <- liveBelow loc nP xP dstTy b0
      branchMaybe loc sums maySid fits value b1
