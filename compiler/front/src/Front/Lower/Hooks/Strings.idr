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
import Data.SortedMap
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
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

ensureSynthFn : String -> String -> List (Ty, OwnershipMode) -> Ty ->
                (Nat -> String -> List UOpId -> FnBuilder -> FnGraph) -> LowerM FnInfo
ensureSynthFn key stem params retTy build = do
  st <- get LSt
  case lookup key st.fnMap of
    Just info => ok info
    Nothing => do
      let fnIdx = st.nextFn; mangled = "idr___" ++ stem ++ "__f" ++ show fnIdx; info = MkFnInfo fnIdx mangled params retTy
          (pIds, b0) = initFnBuilder mangled params retTy
      put LSt ({ nextFn := S fnIdx, fnMap $= insert key info, fnGraphs $= insert (cast fnIdx) (build fnIdx mangled pIds b0) } st)
      ok info

switchArm : FnBuilder -> (FnBuilder -> (Op, List UOpId, ArgPayload, FnBuilder)) -> (RegionId, FnBuilder)
switchArm b0 f = let (_, _, b1) = enterSubRegion RgnSwitchArm [] b0; (op, ss, arg, b2) = f b1 in finishSubRegion op ss arg b2

ensureListToStrFn : Nat -> Ty -> LowerM FnInfo
ensureListToStrFn listSid elemTy =
  ensureSynthFn ("__idr_list_to_str[" ++ show listSid ++ "," ++ show elemTy ++ "]") "list_to_str"
    [(TSum listSid, Owned), (TBuilder, Owned)] TStr $ \fnIdx, mangled, pIds, b0 =>
      let curL = fromMaybe 0 (getAt 0 pIds); curB = fromMaybe 0 (getAt 1 pIds); (tagU, b1) = emitTag curL b0
          (nilA, b2)  = switchArm b1 (\ba => let (fr, ba1) = emitCoreExt symStrFreeze [curB] ba in (OpReturn, [fr], ArgNone, ba1))
          (consA, b3) = switchArm b2 (\bb => let (hd, bb1) = emitField listSid 1 0 elemTy curL bb; (tl, bb2) = emitField listSid 1 1 (TSum listSid) curL bb1
                                                 (cb', bb3) = emitStrPutPart curB (hd, elemTy) bb2 in (OpTailCall, [tl, cb'], ArgCall fnIdx mangled, bb3))
          (defA, b4)  = switchArm b3 (\bc => (OpCrash, [], ArgCrash CrashNoClauseMatched (MkLoc "<prim>" 0 0), bc))
      in finishRoot OpSwitch [tagU] (ArgSwitch [(0, nilA), (1, consA)] defA) b4

||| O(N) forward UTF-8 string unpacker lowered to a zero-stack TRMC destination loop.
ensureStrUnpackFn : Nat -> LowerM FnInfo
ensureStrUnpackFn listSid =
  ensureSynthFn ("__idr_str_unpack[" ++ show listSid ++ "]") "str_unpack"
    [(TStr, Borrow), (i64Ty, Owned), (i64Ty, Owned)] (TSum listSid) $ \fnIdx, mangled, pIds, b0 =>
      let sP = fromMaybe 0 (getAt 0 pIds); oP = fromMaybe 0 (getAt 1 pIds); nP = fromMaybe 0 (getAt 2 pIds)
          (done, b1)  = emitAlu AluSLe TBool [nP, oP] b0
          (doneA, b2) = switchArm b1 (\ba => let (nilU, ba1) = emitCon listSid 0 [] ba in (OpReturn, [nilU], ArgNone, ba1))
          (stepA, b3) = switchArm b2 (\bb => let (ch, bb1) = emitRt rtStrScalarAt [sP, oP] bb; (st, bb2) = emitCoreExt symStrScalarBytes [ch] bb1
                                                 (no, bb3) = emitAlu AluAdd i64Ty [oP, st] bb2; (tl, bb4) = emitCall fnIdx mangled (TSum listSid) [sP, no, nP] bb3
                                                 (cl, bb5) = emitCon listSid 1 [ch, tl] bb4 in (OpReturn, [cl], ArgNone, bb5))
      in finishRoot OpSwitch [done] (ArgSwitch [(1, doneA)] stepA) b3

ensureNamedSum : FC -> List String -> String -> List ClosedTerm -> LowerM Nat
ensureNamedSum fc nsParts nm args = do ns <- mkNS nsParts; idn <- intern nm; ensureSum fc (NS ns (UN (Basic idn))) args

lowerNatBin : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
              (UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)) -> LowerM (UOpId, FnBuilder)
lowerNatBin cb fc lenv (aTm :: bTm :: _) b0 f =
  bindL (cb.cbLowerExpr fc lenv aTm TBig b0) $ \(aU, b1) => bindL (cb.cbLowerExpr fc lenv bTm TBig b1) $ \(bU, b2) => ok (f aU bU b2)
lowerNatBin _ fc _ _ _ _ = failE (refuse RefPrimitive fc "Nat binary primitive expects 2 Nats" "apply to 2 Nats")

lowerListToStr : LowerCallbacks -> FC -> PrimType -> Ty -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerListToStr cb fc pt elemTy xsTm lenv b0 =
  bindL (ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT pt)]) $ \lsid =>
  bindL (cb.cbLowerExpr fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) => bindL (ensureListToStrFn lsid elemTy) $ \info =>
    let (bld0, b2) = emitConst CEmptyBuilder b1 in ok (emitCall info.fnIdx info.mangledName TStr [xsU, bld0] b2)

natCmpZero : AluOp -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
natCmpZero op a b s = let (ord, s1) = emitCoreExt symBigCmp [a, b] s; (z, s2) = emitConst (CBits W32 Signed 0) s1 in emitAlu op TBool [ord, z] s2

public export
lowerStrNatHook : LowerCallbacks -> FC -> StrNatHook -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerStrNatHook cb fc StrByteLen (sTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv sTm TStr b0) $ \(sU, b1) => ok (emitCoreExt symStrBytesLength [sU] b1)
lowerStrNatHook cb fc StrFastConcat (xsTm :: _) lenv _ b0 = lowerListToStr cb fc StringType TStr xsTm lenv b0
lowerStrNatHook cb fc StrFastPack   (xsTm :: _) lenv _ b0 = lowerListToStr cb fc CharType TChar xsTm lenv b0
lowerStrNatHook cb fc StrFastUnpack (sTm :: _) lenv _ b0 =
  bindL (ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT CharType)]) $ \lsid =>
  bindL (cb.cbLowerExpr fc lenv sTm TStr b0) $ \(sU, b1) => bindL (ensureStrUnpackFn lsid) $ \info =>
    let (blen, b2) = emitCoreExt symStrBytesLength [sU] b1; (z0, b3) = emitConst (CBits W64 Signed 0) b2
    in ok (emitCall info.fnIdx info.mangledName (TSum lsid) [sU, z0, blen] b3)
lowerStrNatHook cb fc NatFromBig (xTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv xTm TBig b0) $ \(xU, b1) => ok (emitCoreExt symNatFromBig [xU] b1)
lowerStrNatHook cb fc NatToBig (xTm :: _) lenv _ b0 = cb.cbLowerExpr fc lenv xTm TBig b0
lowerStrNatHook cb fc NatPlus  args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => emitCoreExt symBigAdd [a, b] s)
lowerStrNatHook cb fc NatMinus args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => let (d, s1) = emitRt rtBigSub [a, b] s in emitCoreExt symNatFromBig [d] s1)
lowerStrNatHook cb fc NatMult  args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => emitRt rtBigMul [a, b] s)
lowerStrNatHook cb fc NatEq    args lenv _ b0 = lowerNatBin cb fc lenv args b0 (natCmpZero AluEq)
lowerStrNatHook cb fc NatLte   args lenv _ b0 = lowerNatBin cb fc lenv args b0 (natCmpZero AluSLe)
lowerStrNatHook cb fc NatCmp   args lenv (TSum ordSid) b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (ord, s1)  = emitCoreExt symBigCmp [a, b] s; (z32, s2) = emitConst (CBits W32 Signed 0) s1
      (isLt, s3) = emitAlu AluSLt TBool [ord, z32] s2; (isEq, s4) = emitAlu AluEq TBool [ord, z32] s3
      (cLT, s5)  = emitCon ordSid 0 [] s4; (cEQ, s6) = emitCon ordSid 1 [] s5; (cGT, s7) = emitCon ordSid 2 [] s6
      (eg, s8)   = emitWhere (TSum ordSid) isEq cEQ cGT s7 in emitWhere (TSum ordSid) isLt cLT eg s8
lowerStrNatHook cb fc (NatDivMod sym) args lenv _ b0 = do
  st <- get LSt; let loc = crashLoc st fc
  lowerNatBin cb fc lenv args b0 $ \a, b, s =>
    let (z, s1) = emitConst (CBig 0) s; (ord, s2) = emitCoreExt symBigCmp [b, z] s1
        (_, s3) = emitGuard GuardNonZero CrashPremiseFalse loc ti32 [ord] s2 in emitCoreExt (builtinExtSym sym) [a, b] s3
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
  [(TSum sid, Borrow)] TBig $ \_, _, pIds, b0 =>
    let x = fromMaybe 0 (getAt 0 pIds); (tg, b1) = emitTag x b0
        (okA, b2)  = switchArm b1 (\ba => let (v, ba1) = emitField sid 1 1 TBig x ba in (OpReturn, [v], ArgNone, ba1))
        (badA, b3) = switchArm b2 (\bb => (OpCrash, [], ArgCrash CrashPremiseFalse loc, bb))
    in finishRoot OpSwitch [tg] (ArgSwitch [(1, okA)] badA) b3

ensureTab1DFn : Nat -> Nat -> Nat -> Nat -> Ty -> LowerM FnInfo
ensureTab1DFn arrSid extSid idxSid closId elTy = ensureSynthFn
  ("__idr_Array_tab1d[" ++ show arrSid ++ "," ++ show extSid ++ "," ++ show idxSid ++ "," ++ show closId ++ "," ++ show elTy ++ "]")
  "Array_tab1d" [(TSum extSid, Owned), (TIOArray elTy, Owned), (TClosure closId, Borrow), (i64Ty, Owned), (i64Ty, Owned)] (TSum arrSid) $
  \fnIdx, mangled, pIds, b0 =>
    let eP = fromMaybe 0 (getAt 0 pIds); arrP = fromMaybe 0 (getAt 1 pIds); fP = fromMaybe 0 (getAt 2 pIds)
        iP = fromMaybe 0 (getAt 3 pIds); nP = fromMaybe 0 (getAt 4 pIds); (cond, b1) = emitAlu AluSLt TBool [iP, nP] b0
        (stepA, b2) = switchArm b1 (\ba => let (jb, ba1) = emitCast CastNumWiden TBig iP ba; (ln, ba2) = emitCon idxSid 0 [] ba1
                                               (ix, ba3) = emitCon idxSid 1 [ln, jb] ba2; (el, ba4) = emitApplyStmt fP [ix] elTy ba3
                                               (_, ba5) = emitStoreStmt StoreRaw [arrP, iP, el] ba4; (one, ba6) = emitConst (CBits W64 Signed 1) ba5
                                               (i1, ba7) = emitAlu AluAdd i64Ty [iP, one] ba6 in (OpTailCall, [eP, arrP, fP, i1, nP], ArgCall fnIdx mangled, ba7))
        (doneA, b3) = switchArm b2 (\bb => let (z, bb1) = emitConst (CBits W64 Signed 0) bb; (isZ, bb2) = emitAlu AluEq TBool [nP, z] bb1
                                               (emA, bb3) = switchArm bb2 (\bc => let (v, bc1) = emitCon arrSid 0 [eP] bc in (OpReturn, [v], ArgNone, bc1))
                                               (stA, bb4) = switchArm bb3 (\bd => let (v, bd1) = emitCon arrSid 1 [eP, arrP] bd in (OpReturn, [v], ArgNone, bd1))
                                           in (OpSwitch, [isZ], ArgSwitch [(1, emA)] stA, bb4))
    in finishRoot OpSwitch [cond] (ArgSwitch [(1, stepA)] doneA) b3

ensureIdx1DFn : Loc -> Nat -> Ty -> LowerM FnInfo
ensureIdx1DFn loc arrSid elTy = ensureSynthFn ("__idr_Array_idx1d[" ++ show arrSid ++ "," ++ show elTy ++ "@" ++ show loc ++ "]") "Array_idx1d"
  [(TSum arrSid, Borrow), (TBig, Borrow)] elTy $ \_, _, pIds, b0 =>
    let arrP = fromMaybe 0 (getAt 0 pIds); jP = fromMaybe 0 (getAt 1 pIds); (tg, b1) = emitTag arrP b0
        (stoA, b2) = switchArm b1 (\ba => let (sl, ba1) = emitField arrSid 1 1 (TIOArray elTy) arrP ba; (off, ba2) = emitCast CastNumNarrow i64Ty jP ba1
                                              (len, ba3) = emitRt rtIoArrayLen [sl] ba2; (okI, ba4) = emitGuard GuardInBounds CrashIndexOutOfBounds loc i64Ty [off, len] ba3
                                              (v, ba5) = emitLoadStmt LoadBorrow elTy [sl, okI] ba4 in (OpReturn, [v], ArgNone, ba5))
        (empA, b3) = switchArm b2 (\bb => (OpCrash, [], ArgCrash CrashPremiseFalse loc, bb))
    in finishRoot OpSwitch [tg] (ArgSwitch [(1, stoA)] empA) b3

ensureNatDecEqFn : FC -> Nat -> List Ty -> List Ty -> LowerM (Maybe FnInfo)
ensureNatDecEqFn fc decSid [TSum eqSid] [TClosure noCid] = bindL (lookupClosSig noCid) $ \case
  Just ([eqArgTy], _) => map Just <$> ensureSynthFn ("__idr_nat_deceq[" ++ show decSid ++ "," ++ show eqSid ++ "," ++ show noCid ++ "]")
    "nat_deceq" [(TBig, Borrow), (TBig, Borrow)] (TSum decSid) (\_, _, pIds, b0 =>
      let (isEq, b1) = natCmpZero AluEq (fromMaybe 0 (getAt 0 pIds)) (fromMaybe 0 (getAt 1 pIds)) b0
          (yesA, b2) = switchArm b1 (\ba => let (r, ba1) = emitConst (CAtom eqSid 0) ba; (y, ba2) = emitCon decSid 0 [r] ba1 in (OpReturn, [y], ArgNone, ba2))
          (noA, b3)  = switchArm b2 (\bb => let (lr, _, bl0) = enterSubRegion RgnLambda [(eqArgTy, Owned)] bb
                                                (_, bb1) = finishSubRegion OpCrash [] (ArgCrash CrashPremiseFalse (fcToLoc fc)) bl0
                                                (nl, bb2) = emitLambdaStmt noCid lr [] bb1; (n, bb3) = emitCon decSid 1 [nl] bb2 in (OpReturn, [n], ArgNone, bb3))
      in finishRoot OpSwitch [isEq] (ArgSwitch [(1, yesA)] noA) b3)
  _ => ok Nothing
ensureNatDecEqFn _ _ _ _ = ok Nothing

emitNatDecEq : LowerCallbacks -> FC -> Nat -> Term vars -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
emitNatDecEq cb fc decSid aTm bTm lenv b0 = bindL (lookupSumInfo decSid) $ \case
  Just sinfo => case sinfo.ctors of
    [cYes, cNo] => bindM (ensureNatDecEqFn fc decSid cYes.fieldTys cNo.fieldTys) $ \info =>
      bindL (cb.cbLowerExpr fc lenv aTm TBig b0) $ \(aU, b1) => bindL (cb.cbLowerExpr fc lenv bTm TBig b1) $ \(bU, b2) =>
        ok (Just (emitCall info.fnIdx info.mangledName (TSum decSid) [aU, bU] b2))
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
                    ok (Just (emitCall idxFn.fnIdx idxFn.mangledName elTy [arrU, jBig] b2))
tryLowerNatDecEq cb fc FastArrTab1D _ [aTm, sTm, eTm, fTm] lenv (TSum arrSid) b0 = do
  let sCl = substStaticEnv lenv sTm; aCl = substStaticEnv lenv aTm
  if not !(isRank1Shape sCl) then ok Nothing
    else bindL (isPolyPi aCl) $ \poly => if poly then ok Nothing
      else bindM (arraySumShape arrSid) $ \(extSid, elTy) =>
           bindL (isSnocBigSum extSid) $ \extOk => if not extOk then ok Nothing
             else bindL (ensureNamedSum fc ["Array", "Core", "Index"] "Index" [sCl]) $ \idxSid =>
                  bindL (isSnocBigSum idxSid) $ \idxOk => if not idxOk then ok Nothing
                    else bindL (ensureClosId [TSum idxSid] elTy) $ \closId =>
                         bindL (ensureTab1DFn arrSid extSid idxSid closId elTy) $ \tabFn => do
                           st <- get LSt; mSynN <- extractArrSnoc1 False "Extents" eTm
                           bindL (case mSynN of
                                    Just nTm => bindL (cb.cbLowerExpr fc lenv nTm TBig b0) $ \(nB, b1) =>
                                      let (ln, b2) = emitCon extSid 0 [] b1; (eU, b3) = emitCon extSid 1 [ln, nB] b2 in ok (eU, nB, b3)
                                    Nothing => bindL (ensureSnocValFn (crashLoc st fc) extSid) $ \sFn =>
                                      bindL (cb.cbLowerExpr fc lenv eTm (TSum extSid) b0) $ \(eU, b1) =>
                                        let (nB, b2) = emitCall sFn.fnIdx sFn.mangledName TBig [eU] b1 in ok (eU, nB, b2)) $ \(eU, nBig, b1) =>
                             bindL (cb.cbLowerExpr fc lenv fTm (TClosure closId) b1) $ \(fU, b2) =>
                               let (n64, b3) = emitCast CastNumNarrow i64Ty nBig b2; (arrU, b4) = emitAllocStmt AllocIOArray n64 (TIOArray elTy) b3
                                   (z64, b5) = emitConst (CBits W64 Signed 0) b4
                               in ok (Just (emitCall tabFn.fnIdx tabFn.mangledName (TSum arrSid) [eU, arrU, fU, z64, n64] b5))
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
  ensureSynthFn ("__idr_fin_bound[" ++ show bound ++ "@" ++ show loc ++ "]") "fin_bound" [(TBig, Borrow)] TUnit $ \_, _, pIds, b0 =>
    let (bndU, b1) = emitConst (CBig bound) b0; (okB, b2) = natCmpZero AluSLt (fromMaybe 0 (getAt 0 pIds)) bndU b1
        (okA, b3)  = switchArm b2 (\ba => let (u0, ba1) = emitConst CUnit ba in (OpReturn, [u0], ArgNone, ba1))
        (badA, b4) = switchArm b3 (\bb => (OpCrash, [], ArgCrash CrashPremiseFalse loc, bb))
    in finishRoot OpSwitch [okB] (ArgSwitch [(1, okA)] badA) b4

extractFinBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Integer)
extractFinBound rawTy = case unwindApp !(normaliseHead rawTy) of
  (Ref _ (TyCon _) tn, [nTm]) => if classifyTyConName !(toFullNames tn) == Just STFin then evalClosedNat <$> normaliseFullTerm nTm else pure Nothing
  _ => pure Nothing

||| When an untrusted `rewrite`/`replace` targets a fixed-bound `Fin N` (or a
||| single-constructor container holding `Fin N` field(s)), emit a runtime
||| `< N` check crashing with `premise_false` at `fc` if violated.
public export
emitUntrustedFinCheck : FC -> UOpId -> ClosedTerm -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
emitUntrustedFinCheck fc valUid retT TBig b0 = do
  Just bnd <- extractFinBound retT | Nothing => ok (valUid, b0)
  bindL (ensureFinBoundFn fc bnd) $ \info => ok (valUid, snd (emitCall info.fnIdx info.mangledName TUnit [valUid] b0))
emitUntrustedFinCheck fc valUid retT (TSum sid) b0 = case unwindApp !(normaliseHead retT) of
  (Ref _ (TyCon _) _, tArgs) => bindL (lookupSumInfo sid) $ \case
    Just sinfo => case sinfo.ctors of
      [c0] => do
        defs <- get Ctxt; Just cdef <- lookupCtxtExact c0.ctorName defs.gamma | Nothing => ok (valUid, b0)
        cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
        let bMap = fromMaybe empty (binderParamMap (foldl (flip NatSet.insert) NatSet.empty [0 .. length tArgs]) tArgs cTy)
        map (\b => (valUid, b)) <$> checkCtorFields bMap 0 0 cTy b0
      _ => ok (valUid, b0)
    Nothing => ok (valUid, b0)
  _ => ok (valUid, b0)
  where
    checkCtorFields : IntMap ClosedTerm -> Nat -> Nat -> ClosedTerm -> FnBuilder -> Core (Either FrontErr FnBuilder)
    checkCtorFields bMap pos rtIdx rawTy b = case !(normaliseTypeTerm rawTy) of
      Bind _ _ (Pi _ rig _ dom) cod =>
        let sub = fromMaybe (Erased fc Placeholder) (lookup (cast pos) bMap) in
        if isErased rig then checkCtorFields bMap (S pos) rtIdx (subst sub cod) b
        else case !(extractFinBound dom) of
          Just bnd => let (fUid, b1) = emitField sid 0 rtIdx TBig valUid b in
            bindL (ensureFinBoundFn fc bnd) $ \info => checkCtorFields bMap (S pos) (S rtIdx) (subst sub cod) (snd (emitCall info.fnIdx info.mangledName TUnit [fUid] b1))
          Nothing => checkCtorFields bMap (S pos) (S rtIdx) (subst sub cod) b
      _ => ok b
emitUntrustedFinCheck _ valUid _ _ b0 = ok (valUid, b0)
