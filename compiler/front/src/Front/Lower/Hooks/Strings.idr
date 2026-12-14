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
    let (bld0, b2) = emitConst CEmptyBuilder b1 in pure (emitCall (fcToLoc fc) info [xsU, bld0] b2)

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

isRank1Shape : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
isRank1Shape rawS = case unwindApp !(normaliseHead rawS) of
  (Ref _ (DataCon _ _) dn, [_, xs, _]) => check1 dn xs; (Ref _ (DataCon _ _) dn, [xs, _]) => check1 dn xs; _ => pure False
  where
    check1 : Name -> ClosedTerm -> Core Bool
    check1 dn xs = if classifyDataCon !(toFullNames dn) /= Just DCSnoc then pure False
      else case fst (unwindApp !(normaliseHead xs)) of Ref _ (DataCon _ _) ln => pure (classifyDataCon !(toFullNames ln) == Just DCLin); _ => pure False

isArrSubCon : String -> String -> Name -> Bool
isArrSubCon sub lf n = case splitLeaf n of
  Just ([c, b, a], l) => a.text == "Array" && b.text == "Core" && c.text == sub && l.text == lf; _ => False

extractArrSnoc1 : {auto c : Ref Ctxt Defs} -> Bool -> String -> Term vars -> Core (Maybe (Term vars))
extractArrSnoc1 allowLocal sub tm = case unwindApp tm of
  (Ref _ (DataCon _ _) dn, as) => case reverse as of
    (valTm :: qTm :: _) => do
      pureQ <- case qTm of Local {} => pure allowLocal; Ref _ (DataCon _ _) qn => isArrSubCon sub "Lin" <$> toFullNames qn; _ => pure False
      pure (if pureQ && isArrSubCon sub ":<" !(toFullNames dn) then Just valTm else Nothing)
    _ => pure Nothing
  _ => pure Nothing

arraySumShape : Nat -> LowerM (Maybe (Nat, Ty))
arraySumShape arrSid = bindL (lookupSumInfo arrSid) $ \case
  Just si => ok $ case (si.isUnion, si.ctors) of
    (False, [c0, c1]) => case (c0.fieldTys, c1.fieldTys) of
      ([TSum e0], [TSum e1, TIOArray el]) => if e0 == e1 then Just (e0, el) else Nothing; _ => Nothing
    _ => Nothing
  Nothing => ok Nothing

isSnocBigSum : Nat -> LowerM Bool
isSnocBigSum sid = bindL (lookupSumInfo sid) $ \mSi => ok $ case mSi of
  Just si => (case si.ctors of [_, c1] => c1.fieldTys == [TSum sid, TBig]; _ => False); Nothing => False

ensureSnocValFn : Loc -> Nat -> LowerM FnInfo
ensureSnocValFn loc sid = ensureSynthFn ("__idr_Array_snoc_val[" ++ show sid ++ "@" ++ show loc ++ "]") "Array_snoc_val"
  [(TSum sid, Borrow)] TBig $ \sums, _, [x], b0 => do
    ci <- requireCtor loc sums sid 1
    (tg, b1) <- emitTag loc x b0
    (okA, b2)  <- switchArm b1 (yield . emitField loc ci 1 x)
    (badA, b3) <- switchArm b2 (\bb => Right (CrashAt CrashPremiseFalse loc, bb))
    finishRootE (BranchOn tg [(1, okA)] badA, b3)

ensureTab1DFn : Loc -> Nat -> Nat -> Nat -> ClosHandle -> CallbackArg -> LowerM FnInfo
ensureTab1DFn loc arrSid extSid idxSid closH callback =
  let elTy = closH.retTy
      mode = callbackMode callback in
  ensureSynthFn
    ("__idr_Array_tab1d[" ++ show arrSid ++ "," ++ show extSid ++ "," ++ show idxSid ++ "," ++ show closH.closId ++ "," ++ show elTy ++ "," ++ show (ownershipCode mode) ++ "]")
    "Array_tab1d" [(TSum extSid, Owned), (TIOArray elTy, Owned), (TClosure closH.closId, mode), (ti64, Owned), (ti64, Owned)] (TSum arrSid) $
    \sums, info, [eP, arrP, fP, iP, nP], b0 => do
      (cond, b1) <- emitPrimAlu loc AluSLt TBool [iP, nP] b0
      (stepA, b2) <- switchArm b1 (\ba => do
        (jb, ba1) <- emitCast loc CastNumWiden TBig iP ba
        (ln, ba2) <- construct loc sums idxSid 0 [] ba1
        (ix, ba3) <- construct loc sums idxSid 1 [ln, jb] ba2
        (el, ba4) <- either (Left . regionErrToFront) Right (emitApplyHandle closH fP [ix] ba3)
        (_, ba5) <- emitArrayFill loc arrP iP el ba4
        let (one, ba6) = emitConst (CBits W64 Signed 1) ba5
        (i1, ba7) <- emitPrimAlu loc AluAdd ti64 [iP, one] ba6
        Right (TailTo info [eP, arrP, fP, i1, nP], ba7))
      (doneA, b3) <- switchArm b2 (\bb => do
        let (z, bb1) = emitConst (CBits W64 Signed 0) bb
        (isZ, bb2) <- emitPrimAlu loc AluEq TBool [nP, z] bb1
        (emA, bb3) <- switchArm bb2 (yield . construct loc sums arrSid 0 [eP])
        (stA, bb4) <- switchArm bb3 (yield . construct loc sums arrSid 1 [eP, arrP])
        Right (BranchOn isZ [(1, emA)] stA, bb4))
      finishRootE (BranchOn cond [(1, stepA)] doneA, b3)

ensureIdx1DFn : Loc -> Nat -> Ty -> LowerM FnInfo
ensureIdx1DFn loc arrSid elTy = ensureSynthFn ("__idr_Array_idx1d[" ++ show arrSid ++ "," ++ show elTy ++ "@" ++ show loc ++ "]") "Array_idx1d"
  [(TSum arrSid, Borrow), (TBig, Borrow)] elTy $ \sums, _, [arrP, jP], b0 => do
    (tg, b1) <- emitTag loc arrP b0
    (stoA, b2) <- switchArm b1 (\ba => do
      ci <- requireCtor loc sums arrSid 1
      (sl, ba1) <- emitField loc ci 1 arrP ba
      (off, ba2) <- emitCast loc CastNumNarrow ti64 jP ba1
      (v, ba3) <- emitArrayAccess loc sl off ReadSlot ba2
      Right (YieldValue v, ba3))
    (empA, b3) <- switchArm b2 (\bb => Right (CrashAt CrashPremiseFalse loc, bb))
    finishRootE (BranchOn tg [(1, stoA)] empA, b3)

ensureNatDecEqFn : FC -> Nat -> List Ty -> List Ty -> LowerM (Maybe FnInfo)
ensureNatDecEqFn fc decSid [TSum eqSid] [TClosure noCid] =
  bindL (requireClosHandle fc noCid) $ \noH => case noH.argParams of
    [_] => map Just <$> ensureSynthFn ("__idr_nat_deceq[" ++ show decSid ++ "," ++ show eqSid ++ "," ++ show noCid ++ "]")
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
    _ => ok Nothing
ensureNatDecEqFn _ _ _ _ = ok Nothing

emitNatDecEq : LowerCallbacks -> FC -> Nat -> Term vars -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
emitNatDecEq cb fc decSid aTm bTm lenv b0 = bindL (lookupSumInfo decSid) $ \case
  Just sinfo => case sinfo.ctors of
    [cYes, cNo] => bindM (ensureNatDecEqFn fc decSid cYes.fieldTys cNo.fieldTys) $ \info =>
      bindL (cb.cbLowerExpr fc lenv aTm TBig b0) $ \(aU, b1) => bindL (cb.cbLowerExpr fc lenv bTm TBig b1) $ \(bU, b2) =>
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
  Just jTm <- extractArrSnoc1 True "Index" idxTm | Nothing => ok Nothing
  if not !(isRank1Shape sCl) then ok Nothing
    else bindL (lowerTypeTerm fc aCl) $ \elTy => if elTy /= expTy then ok Nothing
      else bindL (ensureNamedSum fc ["Array", "Core"] "Array" [sCl, aCl]) $ \arrSid =>
           bindM (arraySumShape arrSid) $ \(_, elTy') => if elTy' /= elTy then ok Nothing
             else get LSt >>= \st => bindL (ensureIdx1DFn (crashLoc st fc) arrSid elTy) $ \idxFn =>
                  bindL (cb.cbLowerExpr fc lenv arrTm (TSum arrSid) b0) $ \(arrU, b1) =>
                  bindL (cb.cbLowerExpr fc lenv jTm TBig b1) $ \(jBig, b2) =>
                    pure (map Just (emitCall (fcToLoc fc) idxFn [arrU, jBig] b2))
tryLowerNatDecEq cb fc FastArrTab1D _ [aTm, sTm, eTm, fTm] lenv (TSum arrSid) b0 = do
  let sCl = substStaticEnv lenv sTm; aCl = substStaticEnv lenv aTm
  if not !(isRank1Shape sCl) then ok Nothing
    else bindL (isPolyPi aCl) $ \poly => if poly then ok Nothing
      else bindM (arraySumShape arrSid) $ \(extSid, elTy) =>
           bindL (isSnocBigSum extSid) $ \extOk => if not extOk then ok Nothing
             else bindL (ensureNamedSum fc ["Array", "Core", "Index"] "Index" [sCl]) $ \idxSid =>
                  bindL (isSnocBigSum idxSid) $ \idxOk => if not idxOk then ok Nothing
                    else bindL (ensureClosHandle [(TSum idxSid, Owned)] elTy) $ \closH => do
                           st <- get LSt; mSynN <- extractArrSnoc1 False "Extents" eTm
                           bindL (case mSynN of
                                    Just nTm => bindL (cb.cbLowerExpr fc lenv nTm TBig b0) $ \(nB, b1) =>
                                      pure $ do
                                        (ln, b2) <- construct (fcToLoc fc) st.sumInfos extSid 0 [] b1
                                        (eU, b3) <- construct (fcToLoc fc) st.sumInfos extSid 1 [ln, nB] b2
                                        Right (eU, nB, b3)
                                    Nothing => bindL (ensureSnocValFn (crashLoc st fc) extSid) $ \sFn =>
                                      bindL (cb.cbLowerExpr fc lenv eTm (TSum extSid) b0) $ \(eU, b1) =>
                                        pure (map (\(nB, b2) => (eU, nB, b2)) (emitCall (fcToLoc fc) sFn [eU] b1))) $ \(eU, nBig, b1) =>
                             bindL (cb.cbLowerExpr fc lenv fTm (TClosure closH.closId) b1) $ \(fU, b2) =>
                             let callback = callbackArg b1 fU b2 in
                             bindL (ensureTab1DFn (crashLoc st fc) arrSid extSid idxSid closH callback) $ \tabFn =>
                             bindL (pure (emitCast (crashLoc st fc) CastNumNarrow ti64 nBig b2)) $ \(n64, b3) =>
                               pure $ do
                                 (arrU, b4) <- emitAllocStmt (fcToLoc fc) n64 (TIOArray elTy) b3
                                 let (z64, b5) = emitConst (CBits W64 Signed 0) b4
                                 map Just (emitCall (fcToLoc fc) tabFn [eU, arrU, callbackId callback, z64, n64] b5)
tryLowerNatDecEq cb fc dk fullN args lenv (TSum decSid) b0 = case (dk, args) of
  (DecEqFin, [_, aTm, bTm]) => emitNatDecEq cb fc decSid aTm bTm lenv b0
  (DecEqFin, [aTm, bTm])    => emitNatDecEq cb fc decSid aTm bTm lenv b0
  (DecEqStd, [aTm, bTm])    => do
    defs <- get Ctxt
    isNat <- case !(lookupCtxtExact fullN defs.gamma) of
      Just gd => case !(normaliseHead gd.type) of
        Bind _ _ (Pi _ _ _ dom) _ => case fst (unwindApp !(normaliseHead dom)) of
          Ref _ (TyCon _) tn => pure (classifyTyConName !(toFullNames tn) == Just STNat); _ => pure False
        _ => pure False
      Nothing => pure False
    if isNat then emitNatDecEq cb fc decSid aTm bTm lenv b0 else ok Nothing
  (DecEqCore, [tyTm, dictTm, aTm, bTm]) => do
    isNatOrFin <- case fst (unwindApp !(normaliseHead (substStaticEnv lenv tyTm))) of
      Ref _ (TyCon _) tn => pure (case classifyTyConName !(toFullNames tn) of Just STNat => True; Just STFin => True; _ => False); _ => pure False
    if not isNatOrFin then ok Nothing else do
      isStdDict <- case unwindApp !(normaliseTypeTerm (substStaticEnv lenv dictTm)) of
        (Ref _ _ dn, dArgs) => if !(isStdDecMod dn) then pure True
          else case dArgs of (_ :: mTm :: _) => (case fst (unwindApp mTm) of Ref _ _ mn => isStdDecMod mn; _ => pure False); _ => pure False
        _ => pure False
      if isStdDict then emitNatDecEq cb fc decSid aTm bTm lenv b0 else ok Nothing
  _ => ok Nothing
tryLowerNatDecEq _ _ _ _ _ _ _ _ = ok Nothing

evalClosedNat : ClosedTerm -> Maybe Integer
evalClosedNat (Ref _ (DataCon _ _) dn)           = case knownRoot (dropAllNS dn) of Just KZ => Just 0; _ => Nothing
evalClosedNat (App _ (Ref _ (DataCon _ _) dn) x) = case knownRoot (dropAllNS dn) of Just KS => (+ 1) <$> evalClosedNat x; _ => Nothing
evalClosedNat (App _ (Ref _ Func fn) x)          = case knownRoot (dropAllNS fn) of Just KintegerToNat => evalClosedNat x; Just Kprim__integerToNat => evalClosedNat x; _ => Nothing
evalClosedNat (PrimVal _ (BI n)) = if n >= 0 then Just n else Nothing
evalClosedNat _                  = Nothing

ensureFinBoundFn : FC -> Integer -> LowerM FnInfo
ensureFinBoundFn fc bound = let loc = fcToLoc fc in
  ensureSynthFn ("__idr_fin_bound[" ++ show bound ++ "@" ++ show loc ++ "]") "fin_bound" [(TBig, Borrow)] TUnit $ \_, _, [xP], b0 => do
    let (bndU, b1) = emitConst (CBig bound) b0
    (okB, b2) <- natCmpZero loc AluSLt xP bndU b1
    (okA, b3)  <- switchArm b2 (\ba => let (u0, ba1) = emitConst CUnit ba in Right (YieldValue u0, ba1))
    (badA, b4) <- switchArm b3 (\bb => Right (CrashAt CrashPremiseFalse loc, bb))
    finishRootE (BranchOn okB [(1, okA)] badA, b4)

export
closedNatBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Integer)
closedNatBound tm = evalClosedNat <$> normaliseFullTerm tm

extractFinBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Integer)
extractFinBound rawTy = case unwindApp !(normaliseHead rawTy) of
  (Ref _ (TyCon _) tn, [nTm]) => if classifyTyConName !(toFullNames tn) == Just STFin then closedNatBound nTm else pure Nothing
  _ => pure Nothing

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
            bindL (ensureFinBoundFn fc bnd) $ \info =>
            bindL (pure (emitCall (fcToLoc fc) info [fUid] b1)) $ \(_, b2) =>
              checkCtorFields ci bMap (S pos) (S rtIdx) (subst sub cod) b2
          Nothing => checkCtorFields ci bMap (S pos) (S rtIdx) (subst sub cod) b
      _ => ok b
emitUntrustedFinCheck _ valUid _ _ b0 = ok (valUid, b0)
