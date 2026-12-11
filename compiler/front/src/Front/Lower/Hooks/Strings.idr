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
import Libraries.Data.IntMap
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

ensureListToStrFn : Nat -> Ty -> LowerM FnInfo
ensureListToStrFn listSid elemTy = do
  st <- get LSt
  let key = "__idr_list_to_str[" ++ show listSid ++ "," ++ show elemTy ++ "]"
  case lookup key st.fnMap of
    Just info => ok info
    Nothing => do
      let fnIdx   = st.nextFn
          mangled = "idr___list_to_str__f" ++ show fnIdx
          params  = [(TSum listSid, Owned), (TBuilder, Owned)]
          info    = MkFnInfo fnIdx mangled params TStr
          (pIds, b0) = initFnBuilder mangled params TStr
          curL = fromMaybe 0 (getAt 0 pIds)
          curB = fromMaybe 0 (getAt 1 pIds)
          (tagU, b1)     = emitTag curL b0
          (_, _, b2)     = enterSubRegion RgnSwitchArm [] b1
          (frozen, b3)   = emitCoreExt symStrFreeze [curB] b2
          (nilArm, b4)   = finishSubRegion OpReturn [frozen] ArgNone b3
          (_, _, b5)     = enterSubRegion RgnSwitchArm [] b4
          (hd, b6)       = emitField listSid 1 0 elemTy curL b5
          (tl, b7)       = emitField listSid 1 1 (TSum listSid) curL b6
          (curB', b8)    = emitStrWrite curB [hd] b7
          (consArm, b9)  = finishSubRegion OpTailCall [tl, curB'] (ArgCall fnIdx mangled) b8
          (_, _, b10)    = enterSubRegion RgnSwitchArm [] b9
          (defArm, b11)  = finishSubRegion OpCrash [] (ArgCrash CrashNoClauseMatched (MkLoc "<prim>" 0 0)) b10
          fg             = finishRoot OpSwitch [tagU] (ArgSwitch [(0, nilArm), (1, consArm)] defArm) b11
      put LSt ({ nextFn := S fnIdx, fnMap $= insert key info, fnGraphs $= insert (cast fnIdx) fg } st)
      ok info

ensureStrUnpackFn : Nat -> LowerM FnInfo
ensureStrUnpackFn listSid = do
  st <- get LSt
  let key = "__idr_str_unpack[" ++ show listSid ++ "]"
  case lookup key st.fnMap of
    Just info => ok info
    Nothing => do
      let fnIdx   = st.nextFn
          mangled = "idr___str_unpack__f" ++ show fnIdx
          params  = [(TStr, Borrow), (i64Ty, Owned), (TSum listSid, Owned)]
          info    = MkFnInfo fnIdx mangled params (TSum listSid)
          (pIds, b0) = initFnBuilder mangled params (TSum listSid)
          sP = fromMaybe 0 (getAt 0 pIds)
          iP = fromMaybe 0 (getAt 1 pIds)
          aP = fromMaybe 0 (getAt 2 pIds)
          (z0, b1)       = emitConst (CBits W64 Signed 0) b0
          (done, b2)     = emitAlu AluSLe TBool [iP, z0] b1
          (_, _, b3)     = enterSubRegion RgnSwitchArm [] b2
          (doneArm, b4)  = finishSubRegion OpReturn [aP] ArgNone b3
          (_, _, b5)     = enterSubRegion RgnSwitchArm [] b4
          (one, b6)      = emitConst (CBits W64 Signed 1) b5
          (im1, b7)      = emitAlu AluSub i64Ty [iP, one] b6
          (ch, b8)       = emitExtCall 31 "idris_rt_str_index" TChar [sP, im1] b7
          (aNext, b9)    = emitCon listSid 1 [ch, aP] b8
          (stepArm, b10) = finishSubRegion OpTailCall [sP, im1, aNext] (ArgCall fnIdx mangled) b9
          fg             = finishRoot OpSwitch [done] (ArgSwitch [(1, doneArm)] stepArm) b10
      put LSt ({ nextFn := S fnIdx, fnMap $= insert key info, fnGraphs $= insert (cast fnIdx) fg } st)
      ok info

ensureListSum : FC -> PrimType -> LowerM Nat
ensureListSum fc pt = do
  ns <- mkNS ["Prelude", "Basics"]
  li <- intern "List"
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
  bindL (ensureListSum fc StringType) $ \lsid =>
  bindL (cb.cbLowerExpr fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) =>
  bindL (ensureListToStrFn lsid TStr) $ \info =>
    let (bld0, b2) = emitConst CEmptyBuilder b1
    in ok (emitCall info.fnIdx info.mangledName TStr [xsU, bld0] b2)
lowerStrNatHook cb fc StrFastPack (xsTm :: _) lenv _ b0 =
  bindL (ensureListSum fc CharType) $ \lsid =>
  bindL (cb.cbLowerExpr fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) =>
  bindL (ensureListToStrFn lsid TChar) $ \info =>
    let (bld0, b2) = emitConst CEmptyBuilder b1
    in ok (emitCall info.fnIdx info.mangledName TStr [xsU, bld0] b2)
lowerStrNatHook cb fc StrFastUnpack (sTm :: _) lenv _ b0 =
  bindL (ensureListSum fc CharType) $ \lsid =>
  bindL (cb.cbLowerExpr fc lenv sTm TStr b0) $ \(sU, b1) =>
  bindL (ensureStrUnpackFn lsid) $ \info =>
    let (len, b2)  = emitCoreExt symStrLength [sU] b1
        (nilU, b3) = emitCon lsid 0 [] b2
    in ok (emitCall info.fnIdx info.mangledName (TSum lsid) [sU, len, nilU] b3)
lowerStrNatHook cb fc NatFromBig (xTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv xTm TBig b0) $ \(xU, b1) => ok (emitCoreExt symNatFromBig [xU] b1)
lowerStrNatHook cb fc NatToBig (xTm :: _) lenv _ b0 = cb.cbLowerExpr fc lenv xTm TBig b0
lowerStrNatHook cb fc NatPlus args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => emitCoreExt symBigAdd [a, b] s)
lowerStrNatHook cb fc NatMinus args lenv _ b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (diff, s1) = emitExtPair extBigSub TBig [a, b] s in emitCoreExt symNatFromBig [diff] s1
lowerStrNatHook cb fc NatMult args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => emitExtPair extBigMul TBig [a, b] s)
lowerStrNatHook cb fc NatEq args lenv _ b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (ord, s1) = emitCoreExt symBigCmp [a, b] s
      (z32, s2) = emitConst (CBits W32 Signed 0) s1
  in emitAlu AluEq TBool [ord, z32] s2
lowerStrNatHook cb fc NatCmp args lenv (TSum ordSid) b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (ord, s1)  = emitCoreExt symBigCmp [a, b] s
      (z32, s2)  = emitConst (CBits W32 Signed 0) s1
      (isLt, s3) = emitAlu AluSLt TBool [ord, z32] s2
      (isEq, s4) = emitAlu AluEq TBool [ord, z32] s3
      (cLT, s5)  = emitCon ordSid 0 [] s4
      (cEQ, s6)  = emitCon ordSid 1 [] s5
      (cGT, s7)  = emitCon ordSid 2 [] s6
      (eg, s8)   = emitWhere (TSum ordSid) isEq cEQ cGT s7
  in emitWhere (TSum ordSid) isLt cLT eg s8
lowerStrNatHook cb fc NatLte args lenv _ b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (ord, s1) = emitCoreExt symBigCmp [a, b] s
      (z32, s2) = emitConst (CBits W32 Signed 0) s1
  in emitAlu AluSLe TBool [ord, z32] s2
lowerStrNatHook _ fc _ _ _ _ _ =
  failE (refuse RefPrimitive fc "string/Nat primitive received unexpected arity or type" "check primitive arguments")

ensureNatDecEqFn : FC -> Nat -> List Ty -> List Ty -> LowerM (Maybe FnInfo)
ensureNatDecEqFn fc decSid yesTys noTys =
  case (yesTys, noTys) of
    ([TSum eqSid], [TClosure noCid]) =>
      bindL (lookupClosSig noCid) $ \case
        Just ([eqArgTy], _) => do
          st <- get LSt
          let key = "__idr_nat_deceq[" ++ show decSid ++ "," ++ show eqSid ++ "," ++ show noCid ++ "]"
          case lookup key st.fnMap of
            Just info => ok (Just info)
            Nothing => do
              let fnIdx = st.nextFn
                  mangled = "idr___nat_deceq__f" ++ show fnIdx
                  params = [(TBig, Borrow), (TBig, Borrow)]
                  info = MkFnInfo fnIdx mangled params (TSum decSid)
                  (pIds, b0) = initFnBuilder mangled params (TSum decSid)
                  aP = fromMaybe 0 (getAt 0 pIds)
                  bP = fromMaybe 0 (getAt 1 pIds)
                  (ord, b1)  = emitCoreExt symBigCmp [aP, bP] b0
                  (z32, b2)  = emitConst (CBits W32 Signed 0) b1
                  (isEq, b3) = emitAlu AluEq TBool [ord, z32] b2
                  (_, _, ba0)     = enterSubRegion RgnSwitchArm [] b3
                  (reflU, ba1)    = emitConst (CAtom eqSid 0) ba0
                  (yesU, ba2)     = emitCon decSid 0 [reflU] ba1
                  (yesArm, b4)    = finishSubRegion OpReturn [yesU] ArgNone ba2
                  (_, _, bb0)     = enterSubRegion RgnSwitchArm [] b4
                  (lamR, _, bl0)  = enterSubRegion RgnLambda [(eqArgTy, Owned)] bb0
                  (_, bb1)        = finishSubRegion OpCrash [] (ArgCrash CrashPremiseFalse (fcToLoc fc)) bl0
                  (noLam, bb2)    = emitLambdaStmt noCid lamR [] bb1
                  (noU, bb3)      = emitCon decSid 1 [noLam] bb2
                  (noArm, b5)     = finishSubRegion OpReturn [noU] ArgNone bb3
                  fg              = finishRoot OpSwitch [isEq] (ArgSwitch [(1, yesArm)] noArm) b5
              put LSt ({ nextFn := S fnIdx, fnMap $= insert key info, fnGraphs $= insert (cast fnIdx) fg } st)
              ok (Just info)
        _ => ok Nothing
    _ => ok Nothing

public export
isNatDecEqName : Name -> Bool
isNatDecEqName n =
  let s = show n in
  s == "Decidable.Equality.Core.decEq" || s == "Decidable.Equality.decEq" || s == "Data.Fin.decEq"

emitNatDecEq : LowerCallbacks -> FC -> Nat -> Term vars -> Term vars -> LocalEnv vars ->
               FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
emitNatDecEq cb fc decSid aTm bTm lenv b0 =
  bindL (lookupSumInfo decSid) $ \case
    Just sinfo => case sinfo.ctors of
      [cYes, cNo] =>
        bindL (ensureNatDecEqFn fc decSid cYes.fieldTys cNo.fieldTys) $ \case
          Nothing => ok Nothing
          Just info =>
            bindL (cb.cbLowerExpr fc lenv aTm TBig b0) $ \(aU, b1) =>
            bindL (cb.cbLowerExpr fc lenv bTm TBig b1) $ \(bU, b2) =>
              ok (Just (emitCall info.fnIdx info.mangledName (TSum decSid) [aU, bU] b2))
      _ => ok Nothing
    Nothing => ok Nothing

public export
tryLowerNatDecEq : LowerCallbacks -> FC -> Name -> List (Term vars) -> LocalEnv vars -> Ty ->
                   FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
tryLowerNatDecEq cb fc fullN args lenv (TSum decSid) b0 =
  case (show fullN, args) of
    ("Data.Fin.decEq", [_, aTm, bTm]) => emitNatDecEq cb fc decSid aTm bTm lenv b0
    ("Data.Fin.decEq", [aTm, bTm])    => emitNatDecEq cb fc decSid aTm bTm lenv b0
    ("Decidable.Equality.decEq", [aTm, bTm]) => do
      defs <- get Ctxt
      isNat <- case !(lookupCtxtExact fullN defs.gamma) of
        Just gd => case !(normaliseHead gd.type) of
          Bind _ _ (Pi _ _ _ dom) _ => case fst (unwindApp !(normaliseHead dom)) of
            Ref _ (TyCon _) tn => pure (show !(toFullNames tn) == "Prelude.Types.Nat")
            _                  => pure False
          _ => pure False
        Nothing => pure False
      if isNat then emitNatDecEq cb fc decSid aTm bTm lenv b0 else ok Nothing
    ("Decidable.Equality.Core.decEq", [tyTm, dictTm, aTm, bTm]) => do
      tyH <- normaliseHead (substStaticEnv lenv tyTm)
      isNatOrFin <- case fst (unwindApp tyH) of
        Ref _ (TyCon _) tn => do s <- show <$> toFullNames tn; pure (s == "Prelude.Types.Nat" || s == "Data.Fin.Fin")
        _ => pure False
      if not isNatOrFin then ok Nothing
        else do
          dClosed <- normaliseTypeTerm (substStaticEnv lenv dictTm)
          isStdDict <- case unwindApp dClosed of
            (Ref _ _ dn, dArgs) => do
              ds <- show <$> toFullNames dn
              if isPrefixOf "Decidable.Equality." ds || isPrefixOf "Data.Fin." ds
                then pure True
                else case dArgs of
                (_ :: mTm :: _) => case fst (unwindApp mTm) of
                  Ref _ _ mn => do ms <- show <$> toFullNames mn; pure (isPrefixOf "Decidable.Equality." ms || isPrefixOf "Data.Fin." ms)
                  _ => pure False
                _ => pure False
            _ => pure False
          if isStdDict then emitNatDecEq cb fc decSid aTm bTm lenv b0 else ok Nothing
    _ => ok Nothing
tryLowerNatDecEq _ _ _ _ _ _ _ = ok Nothing

evalClosedNat : ClosedTerm -> Maybe Integer
evalClosedNat (Ref _ (DataCon _ _) dn) = if nameRoot dn == "Z" then Just 0 else Nothing
evalClosedNat (App _ (Ref _ (DataCon _ _) dn) x) =
  if nameRoot dn == "S" then (+ 1) <$> evalClosedNat x else Nothing
evalClosedNat (App _ (Ref _ Func fn) x) =
  let rn = nameRoot fn in
  if rn == "integerToNat" || rn == "prim__integerToNat" then evalClosedNat x else Nothing
evalClosedNat (PrimVal _ (BI n)) = if n >= 0 then Just n else Nothing
evalClosedNat _ = Nothing

ensureFinBoundFn : FC -> Integer -> LowerM FnInfo
ensureFinBoundFn fc bound = do
  st <- get LSt
  let loc = fcToLoc fc
      key = "__idr_fin_bound[" ++ show bound ++ "@" ++ show loc ++ "]"
  case lookup key st.fnMap of
    Just info => ok info
    Nothing => do
      let fnIdx = st.nextFn
          mangled = "idr___fin_bound__f" ++ show fnIdx
          params = [(TBig, Borrow)]
          info = MkFnInfo fnIdx mangled params TUnit
          (pIds, b0) = initFnBuilder mangled params TUnit
          vP = fromMaybe 0 (getAt 0 pIds)
          (bndU, b1) = emitConst (CBig bound) b0
          (ord, b2)  = emitCoreExt symBigCmp [vP, bndU] b1
          (z32, b3)  = emitConst (CBits W32 Signed 0) b2
          (okB, b4)  = emitAlu AluSLt TBool [ord, z32] b3
          (_, _, ba0)  = enterSubRegion RgnSwitchArm [] b4
          (u0, ba1)    = emitConst CUnit ba0
          (okArm, b5)  = finishSubRegion OpReturn [u0] ArgNone ba1
          (_, _, bb0)  = enterSubRegion RgnSwitchArm [] b5
          (badArm, b6) = finishSubRegion OpCrash [] (ArgCrash CrashPremiseFalse loc) bb0
          fg           = finishRoot OpSwitch [okB] (ArgSwitch [(1, okArm)] badArm) b6
      put LSt ({ nextFn := S fnIdx, fnMap $= insert key info, fnGraphs $= insert (cast fnIdx) fg } st)
      ok info

extractFinBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Integer)
extractFinBound rawTy = do
  ty <- normaliseHead rawTy
  case unwindApp ty of
    (Ref _ (TyCon _) tn, [nTm]) => do
      s <- show <$> toFullNames tn
      if s == "Data.Fin.Fin"
        then evalClosedNat <$> normaliseFullTerm nTm
        else pure Nothing
    _ => pure Nothing

||| When an untrusted `rewrite`/`replace` targets a fixed-bound `Fin N` (or a
||| single-constructor container holding `Fin N` field(s)), emit a runtime
||| `< N` check crashing with `premise_false` at `fc` if violated.
public export
emitUntrustedFinCheck : FC -> UOpId -> ClosedTerm -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
emitUntrustedFinCheck fc valUid retT TBig b0 = do
  Just bnd <- extractFinBound retT | Nothing => ok (valUid, b0)
  bindL (ensureFinBoundFn fc bnd) $ \info =>
    let (_, b1) = emitCall info.fnIdx info.mangledName TUnit [valUid] b0
    in ok (valUid, b1)
emitUntrustedFinCheck fc valUid retT (TSum sid) b0 = do
  ty <- normaliseHead retT
  case unwindApp ty of
    (Ref _ (TyCon _) tn, tArgs) =>
      bindL (lookupSumInfo sid) $ \case
        Just sinfo => case sinfo.ctors of
          [c0] => do
            defs <- get Ctxt
            Just cdef <- lookupCtxtExact c0.ctorName defs.gamma | Nothing => ok (valUid, b0)
            cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
            let allPos = foldl (flip NatSet.insert) NatSet.empty [0 .. length tArgs]
            let bMap = fromMaybe empty (binderParamMap allPos tArgs cTy)
            bFin <- checkCtorFields bMap 0 0 cTy b0
            pure (map (\b => (valUid, b)) bFin)
          _ => ok (valUid, b0)
        Nothing => ok (valUid, b0)
    _ => ok (valUid, b0)
  where
    checkCtorFields : IntMap ClosedTerm -> Nat -> Nat -> ClosedTerm -> FnBuilder -> Core (Either FrontErr FnBuilder)
    checkCtorFields bMap pos rtIdx rawTy b = do
      t <- normaliseTypeTerm rawTy
      case t of
        Bind _ _ (Pi _ rig _ dom) cod =>
          let sub = fromMaybe (Erased fc Placeholder) (lookup (cast pos) bMap) in
          if isErased rig
            then checkCtorFields bMap (S pos) rtIdx (subst sub cod) b
            else do
              mBnd <- extractFinBound dom
              case mBnd of
                Just bnd =>
                  let (fUid, b1) = emitField sid 0 rtIdx TBig valUid b in
                  bindL (ensureFinBoundFn fc bnd) $ \info =>
                    let (_, b2) = emitCall info.fnIdx info.mangledName TUnit [fUid] b1
                    in checkCtorFields bMap (S pos) (S rtIdx) (subst sub cod) b2
                Nothing => checkCtorFields bMap (S pos) (S rtIdx) (subst sub cod) b
        _ => ok b
emitUntrustedFinCheck _ valUid _ _ b0 = ok (valUid, b0)
