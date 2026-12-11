-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String bulk operations (fastConcat, fastPack, fastUnpack) and Nat arithmetic hooks.
module Front.Lower.Hooks.Strings

import Algebra
import Core.Context
import Core.Env
import Core.FC
import Core.Name
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.String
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
      let fnIdx = st.nextFn; mangled = "idr___" ++ stem ++ "__f" ++ show fnIdx
          info = MkFnInfo fnIdx mangled params retTy
          (pIds, b0) = initFnBuilder mangled params retTy
      put LSt ({ nextFn := S fnIdx, fnMap $= insert key info, fnGraphs $= insert (cast fnIdx) (build fnIdx mangled pIds b0) } st)
      ok info

ensureListToStrFn : Nat -> Ty -> LowerM FnInfo
ensureListToStrFn listSid elemTy =
  ensureSynthFn ("__idr_list_to_str[" ++ show listSid ++ "," ++ show elemTy ++ "]") "list_to_str"
    [(TSum listSid, Owned), (TBuilder, Owned)] TStr $ \fnIdx, mangled, pIds, b0 =>
      let curL = fromMaybe 0 (getAt 0 pIds); curB = fromMaybe 0 (getAt 1 pIds)
          (tagU, b1)    = emitTag curL b0
          (_, _, b2)    = enterSubRegion RgnSwitchArm [] b1
          (frozen, b3)  = emitCoreExt symStrFreeze [curB] b2
          (nilArm, b4)  = finishSubRegion OpReturn [frozen] ArgNone b3
          (_, _, b5)    = enterSubRegion RgnSwitchArm [] b4
          (hd, b6)      = emitField listSid 1 0 elemTy curL b5
          (tl, b7)      = emitField listSid 1 1 (TSum listSid) curL b6
          (curB', b8)   = emitStrWrite curB [hd] b7
          (consArm, b9) = finishSubRegion OpTailCall [tl, curB'] (ArgCall fnIdx mangled) b8
          (_, _, b10)   = enterSubRegion RgnSwitchArm [] b9
          (defArm, b11) = finishSubRegion OpCrash [] (ArgCrash CrashNoClauseMatched (MkLoc "<prim>" 0 0)) b10
      in finishRoot OpSwitch [tagU] (ArgSwitch [(0, nilArm), (1, consArm)] defArm) b11

||| O(N) forward UTF-8 string unpacker lowered to a zero-stack TRMC destination loop.
ensureStrUnpackFn : Nat -> LowerM FnInfo
ensureStrUnpackFn listSid =
  ensureSynthFn ("__idr_str_unpack[" ++ show listSid ++ "]") "str_unpack"
    [(TStr, Borrow), (i64Ty, Owned), (i64Ty, Owned)] (TSum listSid) $ \fnIdx, mangled, pIds, b0 =>
      let sP = fromMaybe 0 (getAt 0 pIds); oP = fromMaybe 0 (getAt 1 pIds); nP = fromMaybe 0 (getAt 2 pIds)
          (done, b1)     = emitAlu AluSLe TBool [nP, oP] b0
          (_, _, b2)     = enterSubRegion RgnSwitchArm [] b1
          (nilU, b3)     = emitCon listSid 0 [] b2
          (doneArm, b4)  = finishSubRegion OpReturn [nilU] ArgNone b3
          (_, _, b5)     = enterSubRegion RgnSwitchArm [] b4
          (ch, b6)       = emitRt rtStrScalarAt [sP, oP] b5
          (step, b7)     = emitCoreExt symStrScalarBytes [ch] b6
          (nextO, b8)    = emitAlu AluAdd i64Ty [oP, step] b7
          (tl, b9)       = emitCall fnIdx mangled (TSum listSid) [sP, nextO, nP] b8
          (cell, b10)    = emitCon listSid 1 [ch, tl] b9
          (stepArm, b11) = finishSubRegion OpReturn [cell] ArgNone b10
      in finishRoot OpSwitch [done] (ArgSwitch [(1, doneArm)] stepArm) b11

ensureListSum : FC -> PrimType -> LowerM Nat
ensureListSum fc pt = do
  ns <- mkNS ["Prelude", "Basics"]; li <- intern "List"
  ensureSum fc (NS ns (UN (Basic li))) [PrimVal fc (PrT pt)]

lowerNatBin : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
              (UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)) -> LowerM (UOpId, FnBuilder)
lowerNatBin cb fc lenv [aTm, bTm] b0 f =
  bindL (cb.cbLowerExpr fc lenv aTm TBig b0) $ \(aU, b1) =>
  bindL (cb.cbLowerExpr fc lenv bTm TBig b1) $ \(bU, b2) => ok (f aU bU b2)
lowerNatBin _ fc _ _ _ _ = failE (refuse RefPrimitive fc "Nat binary primitive expects 2 Nats" "apply to 2 Nats")

public export
lowerStrNatHook : LowerCallbacks -> FC -> StrNatHook -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerStrNatHook cb fc StrByteLen (sTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv sTm TStr b0) $ \(sU, b1) => ok (emitCoreExt symStrBytesLength [sU] b1)
lowerStrNatHook cb fc StrFastConcat (xsTm :: _) lenv _ b0 =
  bindL (ensureListSum fc StringType) $ \lsid => bindL (cb.cbLowerExpr fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) =>
  bindL (ensureListToStrFn lsid TStr) $ \info =>
    let (bld0, b2) = emitConst CEmptyBuilder b1 in ok (emitCall info.fnIdx info.mangledName TStr [xsU, bld0] b2)
lowerStrNatHook cb fc StrFastPack (xsTm :: _) lenv _ b0 =
  bindL (ensureListSum fc CharType) $ \lsid => bindL (cb.cbLowerExpr fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) =>
  bindL (ensureListToStrFn lsid TChar) $ \info =>
    let (bld0, b2) = emitConst CEmptyBuilder b1 in ok (emitCall info.fnIdx info.mangledName TStr [xsU, bld0] b2)
lowerStrNatHook cb fc StrFastUnpack (sTm :: _) lenv _ b0 =
  bindL (ensureListSum fc CharType) $ \lsid => bindL (cb.cbLowerExpr fc lenv sTm TStr b0) $ \(sU, b1) =>
  bindL (ensureStrUnpackFn lsid) $ \info =>
    let (blen, b2) = emitCoreExt symStrBytesLength [sU] b1; (z0, b3) = emitConst (CBits W64 Signed 0) b2
    in ok (emitCall info.fnIdx info.mangledName (TSum lsid) [sU, z0, blen] b3)
lowerStrNatHook cb fc NatFromBig (xTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv xTm TBig b0) $ \(xU, b1) => ok (emitCoreExt symNatFromBig [xU] b1)
lowerStrNatHook cb fc NatToBig (xTm :: _) lenv _ b0 = cb.cbLowerExpr fc lenv xTm TBig b0
lowerStrNatHook cb fc NatPlus args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => emitCoreExt symBigAdd [a, b] s)
lowerStrNatHook cb fc NatMinus args lenv _ b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (diff, s1) = emitRt rtBigSub [a, b] s in emitCoreExt symNatFromBig [diff] s1
lowerStrNatHook cb fc NatMult args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => emitRt rtBigMul [a, b] s)
lowerStrNatHook cb fc NatEq args lenv _ b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (ord, s1) = emitCoreExt symBigCmp [a, b] s; (z32, s2) = emitConst (CBits W32 Signed 0) s1 in emitAlu AluEq TBool [ord, z32] s2
lowerStrNatHook cb fc NatCmp args lenv (TSum ordSid) b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (ord, s1)  = emitCoreExt symBigCmp [a, b] s; (z32, s2) = emitConst (CBits W32 Signed 0) s1
      (isLt, s3) = emitAlu AluSLt TBool [ord, z32] s2; (isEq, s4) = emitAlu AluEq TBool [ord, z32] s3
      (cLT, s5)  = emitCon ordSid 0 [] s4; (cEQ, s6) = emitCon ordSid 1 [] s5; (cGT, s7) = emitCon ordSid 2 [] s6
      (eg, s8)   = emitWhere (TSum ordSid) isEq cEQ cGT s7
  in emitWhere (TSum ordSid) isLt cLT eg s8
lowerStrNatHook cb fc NatLte args lenv _ b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (ord, s1) = emitCoreExt symBigCmp [a, b] s; (z32, s2) = emitConst (CBits W32 Signed 0) s1 in emitAlu AluSLe TBool [ord, z32] s2
lowerStrNatHook _ fc _ _ _ _ _ =
  failE (refuse RefPrimitive fc "string/Nat primitive received unexpected arity or type" "check primitive arguments")

ensureNatDecEqFn : FC -> Nat -> List Ty -> List Ty -> LowerM (Maybe FnInfo)
ensureNatDecEqFn fc decSid [TSum eqSid] [TClosure noCid] =
  bindL (lookupClosSig noCid) $ \case
    Just ([eqArgTy], _) =>
      map Just <$> ensureSynthFn ("__idr_nat_deceq[" ++ show decSid ++ "," ++ show eqSid ++ "," ++ show noCid ++ "]")
        "nat_deceq" [(TBig, Borrow), (TBig, Borrow)] (TSum decSid) (\_, _, pIds, b0 =>
          let (ord, b1)    = emitCoreExt symBigCmp [fromMaybe 0 (getAt 0 pIds), fromMaybe 0 (getAt 1 pIds)] b0
              (z32, b2)    = emitConst (CBits W32 Signed 0) b1
              (isEq, b3)   = emitAlu AluEq TBool [ord, z32] b2
              (_, _, ba0)  = enterSubRegion RgnSwitchArm [] b3
              (reflU, ba1) = emitConst (CAtom eqSid 0) ba0
              (yesU, ba2)  = emitCon decSid 0 [reflU] ba1
              (yesArm, b4) = finishSubRegion OpReturn [yesU] ArgNone ba2
              (_, _, bb0)  = enterSubRegion RgnSwitchArm [] b4
              (lamR, _, bl0) = enterSubRegion RgnLambda [(eqArgTy, Owned)] bb0
              (_, bb1)     = finishSubRegion OpCrash [] (ArgCrash CrashPremiseFalse (fcToLoc fc)) bl0
              (noLam, bb2) = emitLambdaStmt noCid lamR [] bb1
              (noU, bb3)   = emitCon decSid 1 [noLam] bb2
              (noArm, b5)  = finishSubRegion OpReturn [noU] ArgNone bb3
          in finishRoot OpSwitch [isEq] (ArgSwitch [(1, yesArm)] noArm) b5)
    _ => ok Nothing
ensureNatDecEqFn _ _ _ _ = ok Nothing

emitNatDecEq : LowerCallbacks -> FC -> Nat -> Term vars -> Term vars -> LocalEnv vars ->
               FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
emitNatDecEq cb fc decSid aTm bTm lenv b0 =
  bindL (lookupSumInfo decSid) $ \case
    Just sinfo => case sinfo.ctors of
      [cYes, cNo] =>
        bindL (ensureNatDecEqFn fc decSid cYes.fieldTys cNo.fieldTys) $ \case
          Nothing   => ok Nothing
          Just info =>
            bindL (cb.cbLowerExpr fc lenv aTm TBig b0) $ \(aU, b1) =>
            bindL (cb.cbLowerExpr fc lenv bTm TBig b1) $ \(bU, b2) =>
              ok (Just (emitCall info.fnIdx info.mangledName (TSum decSid) [aU, bU] b2))
      _ => ok Nothing
    Nothing => ok Nothing

isStdDecMod : {auto c : Ref Ctxt Defs} -> Name -> Core Bool
isStdDecMod n = let ns = nameNS !(toFullNames n) in pure (hasNsPrefix2 "Decidable" "Equality" ns || hasNsPrefix2 "Data" "Fin" ns)

public export
tryLowerNatDecEq : LowerCallbacks -> FC -> DecEqKind -> Name -> List (Term vars) -> LocalEnv vars -> Ty ->
                   FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
tryLowerNatDecEq cb fc dk fullN args lenv (TSum decSid) b0 =
  case (dk, args) of
    (DecEqFin, [_, aTm, bTm]) => emitNatDecEq cb fc decSid aTm bTm lenv b0
    (DecEqFin, [aTm, bTm])    => emitNatDecEq cb fc decSid aTm bTm lenv b0
    (DecEqStd, [aTm, bTm])    => do
      defs <- get Ctxt
      isNat <- case !(lookupCtxtExact fullN defs.gamma) of
        Just gd => case !(normaliseHead gd.type) of
          Bind _ _ (Pi _ _ _ dom) _ => case fst (unwindApp !(normaliseHead dom)) of
            Ref _ (TyCon _) tn => pure (classifyTyConName !(toFullNames tn) == Just STNat)
            _ => pure False
          _ => pure False
        Nothing => pure False
      if isNat then emitNatDecEq cb fc decSid aTm bTm lenv b0 else ok Nothing
    (DecEqCore, [tyTm, dictTm, aTm, bTm]) => do
      tyH <- normaliseHead (substStaticEnv lenv tyTm)
      isNatOrFin <- case fst (unwindApp tyH) of
        Ref _ (TyCon _) tn => pure (case classifyTyConName !(toFullNames tn) of Just STNat => True; Just STFin => True; _ => False)
        _ => pure False
      if not isNatOrFin then ok Nothing
        else do
          dClosed <- normaliseTypeTerm (substStaticEnv lenv dictTm)
          isStdDict <- case unwindApp dClosed of
            (Ref _ _ dn, dArgs) =>
              if !(isStdDecMod dn) then pure True
              else case dArgs of (_ :: mTm :: _) => (case fst (unwindApp mTm) of Ref _ _ mn => isStdDecMod mn; _ => pure False); _ => pure False
            _ => pure False
          if isStdDict then emitNatDecEq cb fc decSid aTm bTm lenv b0 else ok Nothing
    _ => ok Nothing
tryLowerNatDecEq _ _ _ _ _ _ _ _ = ok Nothing

evalClosedNat : ClosedTerm -> Maybe Integer
evalClosedNat (Ref _ (DataCon _ _) dn)           = case knownRoot (dropAllNS dn) of Just KZ => Just 0; _ => Nothing
evalClosedNat (App _ (Ref _ (DataCon _ _) dn) x) = case knownRoot (dropAllNS dn) of Just KS => (+ 1) <$> evalClosedNat x; _ => Nothing
evalClosedNat (App _ (Ref _ Func fn) x)          = case knownRoot (dropAllNS fn) of
  Just KintegerToNat => evalClosedNat x; Just Kprim__integerToNat => evalClosedNat x; _ => Nothing
evalClosedNat (PrimVal _ (BI n)) = if n >= 0 then Just n else Nothing
evalClosedNat _                  = Nothing

ensureFinBoundFn : FC -> Integer -> LowerM FnInfo
ensureFinBoundFn fc bound =
  let loc = fcToLoc fc in
  ensureSynthFn ("__idr_fin_bound[" ++ show bound ++ "@" ++ show loc ++ "]") "fin_bound" [(TBig, Borrow)] TUnit $
    \_, _, pIds, b0 =>
      let (bndU, b1)   = emitConst (CBig bound) b0
          (ord, b2)    = emitCoreExt symBigCmp [fromMaybe 0 (getAt 0 pIds), bndU] b1
          (z32, b3)    = emitConst (CBits W32 Signed 0) b2
          (okB, b4)    = emitAlu AluSLt TBool [ord, z32] b3
          (_, _, ba0)  = enterSubRegion RgnSwitchArm [] b4
          (u0, ba1)    = emitConst CUnit ba0
          (okArm, b5)  = finishSubRegion OpReturn [u0] ArgNone ba1
          (_, _, bb0)  = enterSubRegion RgnSwitchArm [] b5
          (badArm, b6) = finishSubRegion OpCrash [] (ArgCrash CrashPremiseFalse loc) bb0
      in finishRoot OpSwitch [okB] (ArgSwitch [(1, okArm)] badArm) b6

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
  bindL (ensureFinBoundFn fc bnd) $ \info => let (_, b1) = emitCall info.fnIdx info.mangledName TUnit [valUid] b0 in ok (valUid, b1)
emitUntrustedFinCheck fc valUid retT (TSum sid) b0 = case unwindApp !(normaliseHead retT) of
  (Ref _ (TyCon _) _, tArgs) =>
    bindL (lookupSumInfo sid) $ \case
      Just sinfo => case sinfo.ctors of
        [c0] => do
          defs <- get Ctxt
          Just cdef <- lookupCtxtExact c0.ctorName defs.gamma | Nothing => ok (valUid, b0)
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
          Just bnd =>
            let (fUid, b1) = emitField sid 0 rtIdx TBig valUid b in
            bindL (ensureFinBoundFn fc bnd) $ \info =>
              let (_, b2) = emitCall info.fnIdx info.mangledName TUnit [fUid] b1
              in checkCtorFields bMap (S pos) (S rtIdx) (subst sub cod) b2
          Nothing => checkCtorFields bMap (S pos) (S rtIdx) (subst sub cod) b
      _ => ok b
emitUntrustedFinCheck _ valUid _ _ b0 = ok (valUid, b0)
