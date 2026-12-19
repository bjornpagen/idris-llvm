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
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import Data.Vect
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.Hooks.Util
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Data.StringMap
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

ensureSynthFn : {0 n : Nat} -> String -> String -> Vect n (Ty, OwnershipMode) -> Ty ->
                (IntMap SumInfo -> FnInfo -> Vect n UOpId -> FnBuilder -> Either FrontErr FnGraph) -> LowerM FnInfo
ensureSynthFn key stem params retTy build = do
  st <- get LSt
  case StringMap.lookup key st.fnMap of
    Just (SpecResolved info) => ok info
    Just (SpecPending info)  => ok info
    Just (SpecRejected err)  => failE err
    Nothing => do
      let fnIdx = st.nextFn
          mangled = "idr___" ++ stem ++ "__f" ++ show fnIdx
          paramList = toList params
          info = MkFnInfo fnIdx mangled paramList retTy
          (pIds, b0) = initFnBuilder mangled paramList retTy
      case zipVectList params pIds of
        Nothing => failE (ErrIO ("internal synthetic function parameter mismatch in " ++ mangled))
        Just pVect => case build st.sumInfos info pVect b0 of
          Left err => failE err
          Right fg => do
            put LSt ({ nextFn := S fnIdx, fnMap $= StringMap.insert key (SpecResolved info), fnGraphs $= IntMap.insert (cast fnIdx) fg } st)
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
    [(TSum listSid, Owned), (TBuilder, Owned)] TStr $ \sums, info, [curL, curB], b0 => do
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
    [(TStr, Borrow), (ti64, Owned), (ti64, Owned)] (TSum listSid) $ \sums, info, [sP, oP, nP], b0 => do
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
    [(TStr, Borrow), (TStr, Borrow), (ti64, Owned), (ti64, Owned)] TBool $ \_, info, [pP, sP, oP, nP], b0 => do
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
      [(TStr, Borrow), (TStr, Borrow)] TBool $ \_, _, [pP, sP], b0 => do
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
    [(TStr, Borrow), (ti64, Owned)] TChar $ \_, _, [sP, iP], b0 => do
      (nU, b1)  <- emitBuiltin loc SymStrLength [sP] b0
      (iu, b2)  <- emitCast loc CastBitcast (TInt W64 Unsigned) iP b1
      (nu, b3)  <- emitCast loc CastBitcast (TInt W64 Unsigned) nU b2
      (okB, b4) <- emitPrimAlu loc AluULt TBool [iu, nu] b3
      (okA, b5) <- switchArm b4 (yield . emitBuiltin loc SymStrIndex [sP, iP])
      (noA, b6) <- switchArm b5 (\ba => let (nul, ba1) = emitConst (CChar '\0') ba in Right (YieldValue nul, ba1))
      finishRootE (BranchOn okB [(1, okA)] noA, b6)

ensureNamedSum : FC -> List String -> String -> List ClosedTerm -> LowerM Nat
ensureNamedSum fc nsParts nm args = do ns <- mkNS nsParts; idn <- intern nm; ensureSum fc (NS ns (UN (Basic idn))) args

lowerNatBin : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
              (UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) -> LowerM (UOpId, FnBuilder)
lowerNatBin cb fc lenv (aTm :: bTm :: _) b0 f =
  bindL (cb.cbLowerExpr fc lenv aTm TBig b0) $ \(aU, b1) => bindL (cb.cbLowerExpr fc lenv bTm TBig b1) $ \(bU, b2) => pure (f aU bU b2)
lowerNatBin _ fc _ _ _ _ = failE (refuse RefPrimitive fc "Nat binary primitive expects 2 Nats" "apply to 2 Nats")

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
lowerStrNatHook cb fc StrIsPrefixOf (pTm :: sTm :: _) lenv _ b0 =
  let loc = fcToLoc fc in
  bindL (cb.cbLowerExpr fc lenv pTm TStr b0) $ \(pU, b1) =>
  bindL (cb.cbLowerExpr fc lenv sTm TStr b1) $ \(sU, b2) =>
  bindL (ensureStrIsPrefixFn loc) $ \info =>
    pure (emitCall loc info [pU, sU] b2)
lowerStrNatHook cb fc StrCharAt (sTm :: iTm :: _) lenv _ b0 =
  let loc = fcToLoc fc in
  bindL (cb.cbLowerExpr fc lenv sTm TStr b0) $ \(sU, b1) =>
  bindL (cb.cbLowerExpr fc lenv iTm ti64 b1) $ \(iU, b2) =>
  bindL (ensureStrCharAtFn loc) $ \info =>
    pure (emitCall loc info [sU, iU] b2)
lowerStrNatHook cb fc NatFromBig (xTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv xTm TBig b0) $ \(xU, b1) => pure (emitBuiltin (fcToLoc fc) SymNatFromBig [xU] b1)
lowerStrNatHook cb fc NatToBig (xTm :: _) lenv _ b0 = cb.cbLowerExpr fc lenv xTm TBig b0
lowerStrNatHook cb fc NatPlus  args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => emitBuiltin (fcToLoc fc) SymBigAdd [a, b] s)
lowerStrNatHook cb fc NatMinus args lenv _ b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s => do
  (d, s1) <- emitBuiltin (fcToLoc fc) SymBigSub [a, b] s
  emitBuiltin (fcToLoc fc) SymNatFromBig [d] s1
lowerStrNatHook cb fc NatMult  args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => emitBuiltin (fcToLoc fc) SymBigMul [a, b] s)
lowerStrNatHook cb fc NatEq    args lenv _ b0 = lowerNatBin cb fc lenv args b0 (natCmpZero (fcToLoc fc) AluEq)
lowerStrNatHook cb fc NatLte   args lenv _ b0 = lowerNatBin cb fc lenv args b0 (natCmpZero (fcToLoc fc) AluSLe)
lowerStrNatHook cb fc NatCmp   args lenv (TSum ordSid) b0 = do
  st <- get LSt
  lowerNatBin cb fc lenv args b0 $ \a, b, s => do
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
  lowerNatBin cb fc lenv args b0 $ \a, b, s => do
    let (z, s1) = emitConst (CBig 0) s
    (ord, s2) <- emitBuiltin loc SymBigCmp [b, z] s1
    (_, s3) <- emitGuardVal GuardNonZero CrashPremiseFalse loc ord [] s2
    emitBuiltin loc sym [a, b] s3
lowerStrNatHook _ fc _ _ _ _ _ =
  failE (refuse RefPrimitive fc "string/Nat primitive received unexpected arity or type" "check primitive arguments")

bindM : Core (Either FrontErr (Maybe a)) -> (a -> Core (Either FrontErr (Maybe b))) -> Core (Either FrontErr (Maybe b))
bindM m k = bindL m (maybe (ok Nothing) k)

rank1AxisBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe (Maybe Integer))
rank1AxisBound rawS = case unwindApp !(normaliseHead rawS) of
  (Ref _ (DataCon _ _) dn, [_, xs, nTm]) => check1 dn xs nTm
  (Ref _ (DataCon _ _) dn, [xs, nTm])    => check1 dn xs nTm
  _ => pure Nothing
  where
    check1 : Name -> ClosedTerm -> ClosedTerm -> Core (Maybe (Maybe Integer))
    check1 dn xs nTm = if classifyDataCon !(toFullNames dn) /= Just DCSnoc then pure Nothing
      else case fst (unwindApp !(normaliseHead xs)) of
        Ref _ (DataCon _ _) ln =>
          if classifyDataCon !(toFullNames ln) == Just DCLin
            then Just <$> closedNatBound nTm
            else pure Nothing
        _ => pure Nothing

isIndexCon : String -> Name -> Bool
isIndexCon lf n = case splitLeaf n of
  Just ([c, b, a], l) => a.text == "Array" && b.text == "Core" && c.text == "Index" && l.text == lf; _ => False

extractIndex1 : {auto c : Ref Ctxt Defs} -> Term vars -> Core (Maybe (Term vars))
extractIndex1 tm = case unwindApp tm of
  (Ref _ (DataCon _ _) dn, as) => case reverse as of
    (valTm :: qTm :: _) => do
      pureQ <- case qTm of Local {} => pure True; Ref _ (DataCon _ _) qn => isIndexCon "Lin" <$> toFullNames qn; _ => pure False
      pure (if pureQ && isIndexCon ":<" !(toFullNames dn) then Just valTm else Nothing)
    _ => pure Nothing
  _ => pure Nothing

arrayElement : Nat -> LowerM (Maybe Ty)
arrayElement arrSid = bindL (lookupSumInfo arrSid) $ \case
  Just si => ok $ case (si.isUnion, si.ctors) of
    (False, [c0, c1]) => case (c0.fieldTys, c1.fieldTys) of
      ([TSum e0], [TSum e1, TIOArray el]) => if e0 == e1 then Just el else Nothing; _ => Nothing
    _ => Nothing
  Nothing => ok Nothing

public export total
finBoundOfTy : Ty -> Maybe Integer
finBoundOfTy (TFin b)            = Just (cast b)
finBoundOfTy (TInt W8 Unsigned)  = Just 256
finBoundOfTy (TInt W16 Unsigned) = Just 65536
finBoundOfTy (TInt W32 Unsigned) = Just 4294967296
finBoundOfTy (TInt W64 Unsigned) = Just 18446744073709551616
finBoundOfTy _                   = Nothing

public export total
emitFinUnwrap : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr (UOpId, Width, FnBuilder)
emitFinUnwrap loc u (TFin b) b0 =
  let w = finBoundWidth b in map (\(v, b1) => (v, w, b1)) (emitCast loc CastBitcast (TInt w Unsigned) u b0)
emitFinUnwrap _   u (TInt w Unsigned) b0 = Right (u, w, b0)
emitFinUnwrap loc _ ty _ =
  Left (ErrDiag (MkDiag RefType ("expected bounded unsigned Fin scalar, got " ++ show ty) loc "internal Fin scalar unwrap"))

public export total
emitResizeUInt : Loc -> UOpId -> Width -> Width -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitResizeUInt loc u w1 w2 b =
  if w1 == w2 then Right (u, b)
  else if widthBits w1 < widthBits w2 then emitCast loc CastZExt (TInt w2 Unsigned) u b
  else emitCast loc CastTrunc (TInt w2 Unsigned) u b

public export total
emitFinWrap : Loc -> UOpId -> Width -> Ty -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitFinWrap loc u w (TFin b) b0 = do
  let w2 = finBoundWidth b
  (r, b1) <- emitResizeUInt loc u w w2 b0
  emitCast loc CastBitcast (TFin b) r b1
emitFinWrap loc u w (TInt w2 Unsigned) b0 = emitResizeUInt loc u w w2 b0
emitFinWrap _   _ _ TUnit              b0 = Right (emitConst CUnit b0)
emitFinWrap loc _ _ ty                 _  =
  Left (ErrDiag (MkDiag RefType ("expected bounded Fin destination, got " ++ show ty) loc "internal Fin scalar wrap"))

emitFinToI64 : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitFinToI64 _   _ TUnit b0 = Right (emitConst (CBits W64 Signed 0) b0)
emitFinToI64 loc u TBig  b0 = emitCast loc CastNumNarrow ti64 u b0
emitFinToI64 loc u ty    b0 = do
  (raw, w, b1) <- emitFinUnwrap loc u ty b0
  if w == W64
    then emitCast loc CastBitcast ti64 raw b1
    else emitCast loc CastZExt ti64 raw b1

ensureIdx1DFn : Loc -> Nat -> Ty -> Ty -> LowerM FnInfo
ensureIdx1DFn loc arrSid jTy elTy =
  let jMode = if jTy == TBig then Borrow else Owned in
  ensureSynthFn ("__idr_Array_idx1d[" ++ show arrSid ++ "," ++ show jTy ++ "," ++ show elTy ++ "@" ++ show loc ++ "]") "Array_idx1d"
    [(TSum arrSid, Borrow), (jTy, jMode)] elTy $ \sums, _, [arrP, jP], b0 => do
      (tg, b1) <- emitTag loc arrP b0
      (stoA, b2) <- switchArm b1 (\ba => do
        ci <- requireCtor loc sums arrSid 1
        (sl, ba1) <- emitField loc ci 1 arrP ba
        (off, ba2) <- emitFinToI64 loc jP jTy ba1
        (v, ba3) <- emitArrayAccess loc sl off ReadSlot ba2
        Right (YieldValue v, ba3))
      (empA, b3) <- switchArm b2 (\bb => Right (CrashAt CrashPremiseFalse loc, bb))
      finishRootE (BranchOn tg [(1, stoA)] empA, b3)

ensureNatDecEqFn : FC -> Nat -> List Ty -> List Ty -> LowerM (Maybe FnInfo)
ensureNatDecEqFn fc decSid [TSum eqSid] [TClosure noCid] =
  bindL (requireClosHandle fc noCid) $ \noH => case noH.closBinder of
    RuntimeBinder {} => map Just <$> ensureSynthFn ("__idr_nat_deceq[" ++ show decSid ++ "," ++ show eqSid ++ "," ++ show noCid ++ "]")
      "nat_deceq" [(TBig, Borrow), (TBig, Borrow)] (TSum decSid) (\sums, _, [aP, bP], b0 => do
        (isEq, b1) <- natCmpZero (fcToLoc fc) AluEq aP bP b0
        (yesA, b2) <- switchArm b1 (\ba => do
          (r, ba1) <- construct (fcToLoc fc) sums eqSid 0 [] ba
          yield (construct (fcToLoc fc) sums decSid 0 [r] ba1))
        (noA, b3)  <- switchArm b2 (\bb => do
          (_, bl0) <- enterLambda (fcToLoc fc) noH [] bb
          (nl, bb2) <- finishBody (fcToLoc fc) (CrashAt CrashPremiseFalse (fcToLoc fc), bl0)
          yield (construct (fcToLoc fc) sums decSid 1 [nl] bb2))
        finishRootE (BranchOn isEq [(1, yesA)] noA, b3))
    ErasedBinder => ok Nothing
ensureNatDecEqFn _ _ _ _ = ok Nothing

ensureFinDecEqFn : FC -> Ty -> Nat -> List Ty -> List Ty -> LowerM (Maybe FnInfo)
ensureFinDecEqFn fc finTy decSid [TSum eqSid] [TClosure noCid] =
  bindL (requireClosHandle fc noCid) $ \noH => case noH.closBinder of
    RuntimeBinder {} => map Just <$> ensureSynthFn
      ("__idr_fin_deceq[" ++ show finTy ++ "," ++ show decSid ++ "," ++ show eqSid ++ "," ++ show noCid ++ "]")
      "fin_deceq" [(finTy, Owned), (finTy, Owned)] (TSum decSid) (\sums, _, [aP, bP], b0 =>
        let loc = fcToLoc fc in
        case finTy of
          TUnit => do
            (r, b1) <- construct loc sums eqSid 0 [] b0
            (y, b2) <- construct loc sums decSid 0 [r] b1
            finishRootE (YieldValue y, b2)
          _ => do
            (isEq, b1) <- emitPrimAlu loc AluEq TBool [aP, bP] b0
            (yesA, b2) <- switchArm b1 (\ba => do
              (r, ba1) <- construct loc sums eqSid 0 [] ba
              yield (construct loc sums decSid 0 [r] ba1))
            (noA, b3)  <- switchArm b2 (\bb => do
              (_, bl0) <- enterLambda loc noH [] bb
              (nl, bb2) <- finishBody loc (CrashAt CrashPremiseFalse loc, bl0)
              yield (construct loc sums decSid 1 [nl] bb2))
            finishRootE (BranchOn isEq [(1, yesA)] noA, b3))
    ErasedBinder => ok Nothing
ensureFinDecEqFn _ _ _ _ _ = ok Nothing

emitNatDecEq : LowerCallbacks -> FC -> Ty -> Nat -> Term vars -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
emitNatDecEq cb fc argTy decSid aTm bTm lenv b0 = bindL (lookupSumInfo decSid) $ \case
  Just sinfo => case sinfo.ctors of
    [cYes, cNo] =>
      let mkFn = if argTy == TBig then ensureNatDecEqFn fc decSid cYes.fieldTys cNo.fieldTys
                 else ensureFinDecEqFn fc argTy decSid cYes.fieldTys cNo.fieldTys
      in bindM mkFn $ \info =>
         bindL (cb.cbLowerExpr fc lenv aTm argTy b0) $ \(aU, b1) =>
         bindL (cb.cbLowerExpr fc lenv bTm argTy b1) $ \(bU, b2) =>
           pure (map Just (emitCall (fcToLoc fc) info [aU, bU] b2))
    _ => ok Nothing
  Nothing => ok Nothing

isStdDecMod : {auto c : Ref Ctxt Defs} -> Name -> Core Bool
isStdDecMod n = let ns = nameNS !(toFullNames n) in pure (hasNsPrefix2 "Decidable" "Equality" ns || hasNsPrefix2 "Data" "Fin" ns)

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
    isNat <- case !(lookupCtxtExact fullN defs.gamma) of
      Just gd => case !(normaliseHead gd.type) of
        Bind _ _ (Pi _ _ _ dom) _ => case fst (unwindApp !(normaliseHead dom)) of
          Ref _ (TyCon _) tn => pure (classifyTyConName !(toFullNames tn) == Just STNat); _ => pure False
        _ => pure False
      Nothing => pure False
    if isNat then emitNatDecEq cb fc TBig decSid aTm bTm lenv b0 else ok Nothing
  (DecEqCore, [tyTm, dictTm, aTm, bTm]) => do
    let tyCl = substStaticEnv lenv tyTm
    mArgTy <- case unwindApp !(normaliseHead tyCl) of
      (Ref _ (TyCon _) tn, tArgs) => case classifyTyConName !(toFullNames tn) of
        Just STNat => pure (Just TBig)
        Just STFin => case tArgs of
          [nTm] => Just . maybe TBig finTyForBound <$> closedNatBound nTm
          _     => pure (Just TBig)
        _ => pure Nothing
      _ => pure Nothing
    case mArgTy of
      Nothing => ok Nothing
      Just argTy => do
        isStdDict <- case unwindApp !(normaliseTypeTerm (substStaticEnv lenv dictTm)) of
          (Ref _ _ dn, dArgs) => if !(isStdDecMod dn) then pure True
            else case dArgs of (_ :: mTm :: _) => (case fst (unwindApp mTm) of Ref _ _ mn => isStdDecMod mn; _ => pure False); _ => pure False
          _ => pure False
        if isStdDict then emitNatDecEq cb fc argTy decSid aTm bTm lenv b0 else ok Nothing
  _ => ok Nothing
tryLowerNatDecEq _ _ _ _ _ _ _ _ = ok Nothing

ensureFinBoundFn : FC -> Integer -> LowerM FnInfo
ensureFinBoundFn fc bound = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_fin_bound[" ++ show bound ++ "@" ++ show loc ++ "]") "fin_bound" [(TBig, Borrow)] TUnit $ \_, _, [xP], b0 => do
    if bound <= 0
      then finishRootE (CrashAt CrashPremiseFalse loc, b0)
      else do
        let (bndU, b1) = emitConst (CBig bound) b0
        (okB, b2) <- natCmpZero loc AluSLt xP bndU b1
        (okA, b3)  <- switchArm b2 (\ba => let (u0, ba1) = emitConst CUnit ba in Right (YieldValue u0, ba1))
        (badA, b4) <- switchArm b3 (\bb => Right (CrashAt CrashPremiseFalse loc, bb))
        finishRootE (BranchOn okB [(1, okA)] badA, b4)

ensureFinNarrowBigFn : FC -> CrashCause -> Integer -> Ty -> LowerM FnInfo
ensureFinNarrowBigFn fc cause bound dstTy = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_fin_narrow_big[" ++ show dstTy ++ "," ++ show bound ++ "," ++ show cause ++ "@" ++ show loc ++ "]") "fin_narrow_big"
    [(TBig, Borrow)] dstTy $ \_, _, [xP], b0 =>
      if bound <= 0
        then finishRootE (CrashAt cause loc, b0)
        else do
          let (bndU, b1) = emitConst (CBig bound) b0
          (okB, b2) <- natCmpZero loc AluSLt xP bndU b1
          (okA, b3) <- switchArm b2 (\ba => case dstTy of
            TUnit => let (u0, ba1) = emitConst CUnit ba in Right (YieldValue u0, ba1)
            TInt w Unsigned => yield (emitCast loc CastNumNarrow (TInt w Unsigned) xP ba)
            TFin b => do
              let w = finBoundWidth b
              (raw, ba1) <- emitCast loc CastNumNarrow (TInt w Unsigned) xP ba
              yield (emitCast loc CastBitcast (TFin b) raw ba1)
            _ => Right (YieldValue xP, ba))
          (badA, b4) <- switchArm b3 (\bb => Right (CrashAt cause loc, bb))
          finishRootE (BranchOn okB [(1, okA)] badA, b4)

ensureFinCheckIntFn : FC -> Ty -> Width -> Integer -> Ty -> LowerM FnInfo
ensureFinCheckIntFn fc srcTy srcW bound dstTy = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_fin_check_int[" ++ show srcTy ++ "," ++ show dstTy ++ "," ++ show bound ++ "@" ++ show loc ++ "]") "fin_check_int"
    [(srcTy, Owned)] dstTy $ \_, _, [xP], b0 =>
      if bound <= 0
        then finishRootE (CrashAt CrashPremiseFalse loc, b0)
        else do
          (uSrc, _, b1) <- emitFinUnwrap loc xP srcTy b0
          let (bndU, b2) = emitConst (CBits srcW Unsigned bound) b1
          (okB, b3) <- emitPrimAlu loc AluULt TBool [uSrc, bndU] b2
          (okA, b4) <- switchArm b3 (\ba => yield (emitFinWrap loc uSrc srcW dstTy ba))
          (badA, b5) <- switchArm b4 (\bb => Right (CrashAt CrashPremiseFalse loc, bb))
          finishRootE (BranchOn okB [(1, okA)] badA, b5)

public export
ensureFinCrashFn : FC -> Ty -> LowerM FnInfo
ensureFinCrashFn fc dstTy = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_premise_crash[" ++ show dstTy ++ "@" ++ show loc ++ "]") "premise_crash"
    [] dstTy $ \_, _, [], b0 => finishRootE (CrashAt CrashPremiseFalse loc, b0)

||| Coerce between any two `Fin` scalar representations (`TUnit`, `TFin b`,
||| `TInt w Unsigned`, `TBig`), checking `< dstBound` whenever narrowing could
||| violate the target bound (or when `checkNarrow` is set for an explicit bound).
public export
emitFinCoerce : {default CrashPremiseFalse cause : CrashCause} ->
                FC -> Bool -> Maybe Integer -> UOpId -> Ty -> Ty -> FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
emitFinCoerce {cause} fc checkNarrow mDstBound uid actTy expTy b0 =
  let loc = fcToLoc fc in
  case (actTy, expTy) of
    (TBig, TBig) => case (checkNarrow, mDstBound) of
      (True, Just bnd) => bindL (ensureFinBoundFn fc bnd) $ \info =>
                            pure (map (\(_, b1) => Just (uid, b1)) (emitCall loc info [uid] b0))
      _ => ok (Just (uid, b0))
    (TUnit, TUnit) => case (checkNarrow, mDstBound) of
      (True, Just 0) => bindL (ensureFinCrashFn fc TUnit) $ \info =>
                          pure (map Just (emitCall loc info [] b0))
      _ => ok (Just (uid, b0))
    (TUnit, TFin b) => case (checkNarrow, mDstBound) of
      (True, Just 0) => bindL (ensureFinCrashFn fc (TFin b)) $ \info =>
                          pure (map Just (emitCall loc info [] b0))
      _ => ok (Just (emitConst (CFin b 0) b0))
    (TUnit, TInt w Unsigned) => ok (Just (emitConst (CBits w Unsigned 0) b0))
    (TUnit, TBig) => ok (Just (emitConst (CBig 0) b0))
    (TBig, TUnit) =>
      if checkNarrow || isJust mDstBound
        then let bnd = fromMaybe 1 mDstBound in
             bindL (ensureFinNarrowBigFn fc cause bnd TUnit) $ \info =>
               pure (map Just (emitCall loc info [uid] b0))
        else ok (Just (emitConst CUnit b0))
    (TBig, _) => case finBoundOfTy expTy of
      Just tyBnd =>
        let bnd = maybe tyBnd (min tyBnd) mDstBound in
        bindL (ensureFinNarrowBigFn fc cause bnd expTy) $ \info =>
          pure (map Just (emitCall loc info [uid] b0))
      Nothing => ok Nothing
    (_, TBig) => case finBoundOfTy actTy of
      Just _ => pure $ do
        (raw, _, b1) <- emitFinUnwrap loc uid actTy b0
        map Just (emitCast loc CastNumWiden TBig raw b1)
      Nothing => ok Nothing
    (_, TUnit) => case finBoundOfTy actTy of
      Just _ =>
        if checkNarrow || isJust mDstBound
          then let bnd = fromMaybe 1 mDstBound
                   srcW = case actTy of TFin b => finBoundWidth b; TInt w Unsigned => w; _ => W64
               in bindL (ensureFinCheckIntFn fc actTy srcW bnd TUnit) $ \info =>
                    pure (map Just (emitCall loc info [uid] b0))
          else ok (Just (emitConst CUnit b0))
      Nothing => ok Nothing
    _ => case (finBoundOfTy actTy, finBoundOfTy expTy) of
      (Just srcBnd, Just tyDstBnd) =>
        let dstBnd = maybe tyDstBnd (min tyDstBnd) mDstBound in
        if actTy == expTy && srcBnd <= dstBnd then ok (Just (uid, b0))
        else if srcBnd <= dstBnd
          then pure $ do
            (raw, srcW, b1) <- emitFinUnwrap loc uid actTy b0
            map Just (emitFinWrap loc raw srcW expTy b1)
          else if checkNarrow
            then let srcW = case actTy of TFin b => finBoundWidth b; TInt w Unsigned => w; _ => W64 in
                 bindL (ensureFinCheckIntFn fc actTy srcW dstBnd expTy) $ \info =>
                   pure (map Just (emitCall loc info [uid] b0))
            else pure $ do
              (raw, srcW, b1) <- emitFinUnwrap loc uid actTy b0
              map Just (emitFinWrap loc raw srcW expTy b1)
      _ => ok Nothing

public export
ensureNatToFinFn : FC -> Nat -> Ty -> Maybe Integer -> LowerM FnInfo
ensureNatToFinFn fc maySid finTy (Just bnd) = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_nat_to_fin[" ++ show maySid ++ "," ++ show finTy ++ "," ++ show bnd ++ "]") "nat_to_fin"
    [(TBig, Borrow)] (TSum maySid) $ \sums, _, [xP], b0 =>
      if bnd <= 0
        then do
          (n, b1) <- construct loc sums maySid 0 [] b0
          finishRootE (YieldValue n, b1)
        else do
          let (bndU, b1) = emitConst (CBig bnd) b0
          (okB, b2) <- natCmpZero loc AluSLt xP bndU b1
          (yesA, b3) <- switchArm b2 (\ba => case finTy of
            TUnit => let (u0, ba1) = emitConst CUnit ba in yield (construct loc sums maySid 1 [u0] ba1)
            TBig  => yield (construct loc sums maySid 1 [xP] ba)
            TInt w Unsigned => do
              (raw, ba1) <- emitCast loc CastNumNarrow (TInt w Unsigned) xP ba
              yield (construct loc sums maySid 1 [raw] ba1)
            TFin b => do
              let w = finBoundWidth b
              (raw, ba1) <- emitCast loc CastNumNarrow (TInt w Unsigned) xP ba
              (fv, ba2)  <- emitCast loc CastBitcast (TFin b) raw ba1
              yield (construct loc sums maySid 1 [fv] ba2)
            _ => yield (construct loc sums maySid 1 [xP] ba))
          (noA, b4) <- switchArm b3 (\bb => yield (construct loc sums maySid 0 [] bb))
          finishRootE (BranchOn okB [(1, yesA)] noA, b4)
ensureNatToFinFn fc maySid finTy Nothing = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_nat_to_fin_dyn[" ++ show maySid ++ "," ++ show finTy ++ "]") "nat_to_fin_dyn"
    [(TBig, Borrow), (TBig, Borrow)] (TSum maySid) $ \sums, _, [xP, nP], b0 => do
      (okB, b1) <- natCmpZero loc AluSLt xP nP b0
      (yesA, b2) <- switchArm b1 (\ba => yield (construct loc sums maySid 1 [xP] ba))
      (noA, b3)  <- switchArm b2 (\bb => yield (construct loc sums maySid 0 [] bb))
      finishRootE (BranchOn okB [(1, yesA)] noA, b3)

public export
ensureFinStrengthenFn : FC -> Nat -> Ty -> Ty -> Maybe Integer -> LowerM FnInfo
ensureFinStrengthenFn fc maySid srcTy dstTy (Just bnd) = let loc = fcToLoc fc in
  let srcMode = if srcTy == TBig then Borrow else Owned in
  ensureSynthFn ("__idr_fin_strengthen[" ++ show maySid ++ "," ++ show srcTy ++ "," ++ show dstTy ++ "," ++ show bnd ++ "]") "fin_strengthen"
    [(srcTy, srcMode)] (TSum maySid) $ \sums, _, [xP], b0 =>
      if bnd <= 0
        then do
          (n, b1) <- construct loc sums maySid 0 [] b0
          finishRootE (YieldValue n, b1)
        else case srcTy of
          TBig => do
            let (bndU, b1) = emitConst (CBig bnd) b0
            (okB, b2) <- natCmpZero loc AluSLt xP bndU b1
            (yesA, b3) <- switchArm b2 (\ba => case dstTy of
              TBig => yield (construct loc sums maySid 1 [xP] ba)
              TInt w Unsigned => do
                (raw, ba1) <- emitCast loc CastNumNarrow (TInt w Unsigned) xP ba
                yield (construct loc sums maySid 1 [raw] ba1)
              TFin b => do
                let w = finBoundWidth b
                (raw, ba1) <- emitCast loc CastNumNarrow (TInt w Unsigned) xP ba
                (fv, ba2)  <- emitCast loc CastBitcast (TFin b) raw ba1
                yield (construct loc sums maySid 1 [fv] ba2)
              TUnit => let (u0, ba1) = emitConst CUnit ba in yield (construct loc sums maySid 1 [u0] ba1)
              _ => yield (construct loc sums maySid 1 [xP] ba))
            (noA, b4) <- switchArm b3 (\bb => yield (construct loc sums maySid 0 [] bb))
            finishRootE (BranchOn okB [(1, yesA)] noA, b4)
          _ => do
            (uSrc, srcW, b1) <- emitFinUnwrap loc xP srcTy b0
            let (bndU, b2) = emitConst (CBits srcW Unsigned bnd) b1
            (okB, b3) <- emitPrimAlu loc AluULt TBool [uSrc, bndU] b2
            (yesA, b4) <- switchArm b3 (\ba => do
              (fv, ba1) <- emitFinWrap loc uSrc srcW dstTy ba
              yield (construct loc sums maySid 1 [fv] ba1))
            (noA, b5) <- switchArm b4 (\bb => yield (construct loc sums maySid 0 [] bb))
            finishRootE (BranchOn okB [(1, yesA)] noA, b5)
ensureFinStrengthenFn fc maySid _ _ Nothing = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_fin_strengthen_dyn[" ++ show maySid ++ "]") "fin_strengthen_dyn"
    [(TBig, Borrow), (TBig, Borrow)] (TSum maySid) $ \sums, _, [nP, xP], b0 => do
      (okB, b1) <- natCmpZero loc AluSLt xP nP b0
      (yesA, b2) <- switchArm b1 (\ba => yield (construct loc sums maySid 1 [xP] ba))
      (noA, b3)  <- switchArm b2 (\bb => yield (construct loc sums maySid 0 [] bb))
      finishRootE (BranchOn okB [(1, yesA)] noA, b3)

||| When an untrusted `rewrite`/`replace` targets a fixed-bound `Fin N` (or a
||| single-constructor container holding `Fin N` field(s)), emit a runtime
||| `< N` check crashing with `premise_false` at `fc` if violated.
public export
emitUntrustedFinCheck : FC -> UOpId -> ClosedTerm -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
emitUntrustedFinCheck fc valUid retT TBig b0 = do
  Just bnd <- extractFinBound retT | Nothing => ok (valUid, b0)
  bindL (ensureFinBoundFn fc bnd) $ \info => pure (map (\(_, b1) => (valUid, b1)) (emitCall (fcToLoc fc) info [valUid] b0))
emitUntrustedFinCheck fc valUid retT (TSum sid) b0 = case unwindApp !(normaliseHead retT) of
  (Ref _ (TyCon _) _, tArgs) => bindL (lookupSumInfo sid) $ \case
    Just sinfo => case sinfo.ctors of
      [c0] => do
        defs <- get Ctxt; Just cdef <- lookupCtxtExact c0.ctorName defs.gamma | Nothing => ok (valUid, b0)
        cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
        let bMap = fromMaybe empty (binderParamMap (foldl (flip NatSet.insert) NatSet.empty [0 .. length tArgs]) tArgs cTy)
        map (\b => (valUid, b)) <$> checkCtorFields c0 bMap 0 0 cTy b0
      _ => ok (valUid, b0)
    Nothing => ok (valUid, b0)
  _ => ok (valUid, b0)
  where
    checkCtorFields : CtorInfo -> IntMap ClosedTerm -> Nat -> Nat -> ClosedTerm -> FnBuilder -> Core (Either FrontErr FnBuilder)
    checkCtorFields ci bMap pos rtIdx rawTy b = case !(normaliseTypeTerm rawTy) of
      Bind _ _ (Pi _ rig _ dom) cod =>
        let sub = fromMaybe (Erased fc Placeholder) (lookup (cast pos) bMap) in
        if isErased rig then checkCtorFields ci bMap (S pos) rtIdx (subst sub cod) b
        else case !(extractFinBound dom) of
          Just bnd =>
            bindL (pure (emitField (fcToLoc fc) ci rtIdx valUid b)) $ \(fUid, b1) =>
            bindL (pure (operandTy (fcToLoc fc) b1 fUid)) $ \fTy =>
            if fTy == TBig
              then bindL (ensureFinBoundFn fc bnd) $ \info =>
                   bindL (pure (emitCall (fcToLoc fc) info [fUid] b1)) $ \(_, b2) =>
                     checkCtorFields ci bMap (S pos) (S rtIdx) (subst sub cod) b2
              else checkCtorFields ci bMap (S pos) (S rtIdx) (subst sub cod) b1
          Nothing => checkCtorFields ci bMap (S pos) (S rtIdx) (subst sub cod) b
      _ => ok b
emitUntrustedFinCheck _ valUid _ _ b0 = ok (valUid, b0)
