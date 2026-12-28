-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| External runtime hook dispatch (refusals, clocks, IOArray, IORef, handles, buffers, strings, Nat).
module Front.Lower.Hooks

import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.TT.Term
import Data.List
import Data.Maybe
import Data.Vect
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.Audit
import Front.Lower.FnSig
import public Front.Lower.Hooks.Util
import Front.Lower.Hooks.Buffer
import Front.Lower.Hooks.Strings
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Arith
import Front.Prims.Hooks
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

emitIsNullHandle : FC -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitIsNullHandle fc hU = emitHookOp (fcToLoc fc) OpIsNullHandle [hU]

withElemIOVect : {0 world : CheckedWorld} -> {0 n : Nat} -> LowerCallbacks world -> FC -> Term vars -> List (Term vars) -> LocalEnv vars -> Ty ->
                 (Ty -> Vect n (Term vars, Ty)) -> (Ty -> HookOp) ->
                 FnBuilder -> LowerM {world} (UOpId, FnBuilder)
withElemIOVect cb fc tyTm rest lenv expTy mkArgs mkOp b0 = do
  st <- get LSt; let loc = crashLoc st fc
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \elTy =>
    lowerWithIOVect cb fc lenv (mkArgs elTy) rest expTy (\us => emitHookOp loc (mkOp elTy) (toList us)) b0

lowerArrayMut : {0 world : CheckedWorld} -> (UOpId -> ArrayAccess) -> LowerCallbacks world -> FC ->
                Term vars -> Term vars -> Term vars -> Term vars -> List (Term vars) ->
                LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerArrayMut op cb fc tyTm arrTm idxTm valTm rest lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(arrTm, TIOArray elTy), (idxTm, ti64), (valTm, elTy)])
    (\_ => OpArrayMut op) b0

public export
isDirectPrimIOHook : ExternalHook -> Bool
isDirectPrimIOHook h = case h of
  HookDirectRt _ => True; HookGetChar => True; HookExit => True; HookConstIOI64 _ => True; HookNoOpIO => True; HookDirEntryError => True
  HookOsClockValid => True; HookOsClockPart _ => True; HookNewArray => True; HookArrayGet => True
  HookArraySet => True; HookArrayExchange => True; HookArraySwap => True; HookNewIORef => True
  HookReadIORef => True; HookWriteIORef => True; HookHandleFree => True; HookBuf BufSize => False
  HookBuf _ => True; _ => False

lowerRtCall : {0 world : CheckedWorld} -> Bool -> LowerCallbacks world -> FC -> Name -> PlainSym -> List (Term vars) ->
              LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerRtCall isIO cb fc fullN bs args lenv expTy b0 =
  let argTys = map fst (builtinExtSym bs.rawSym).params in
  case supplied argTys args of
    PartialArgs _ => lowerPartialApp cb fc Func fullN (length argTys) args lenv expTy b0
    Saturated xs rest _ _ =>
      if isIO
        then lowerWithIOVect cb fc lenv xs rest expTy
               (emitBuiltin (fcToLoc fc) bs.rawSym {nonService = bs.nonService} . toList) b0
        else case rest of
          [] => bindL (lowerExprListH cb fc lenv (toList xs) b0) $ \(us, b1) =>
                  pure (emitBuiltin (fcToLoc fc) bs.rawSym {nonService = bs.nonService} us b1)
          _ => failE (refuse RefType fc ("extra operands for " ++ show fullN)
                        "call the primitive at its declared arity")

exitCall : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
exitCall loc code = emitHookOp loc OpExit [code]

exitBody : Loc -> UOpId -> FnBuilder -> Either FrontErr RegionEnd
exitBody loc code b = (\(_, ended) => (CrashAt CrashPremiseFalse loc, ended)) <$> exitCall loc code b

total
0 exitContinuation : (loc : Loc) -> (code, value : UOpId) -> (b, ended : FnBuilder) ->
                     (0 ran : exitCall loc code b = Right (value, ended)) ->
                     exitBody loc code b = Right (CrashAt CrashPremiseFalse loc, ended)
exitContinuation loc code value b ended ran = rewrite ran in Refl

-- Only the exit primitive lacks a returning edge. The status is a strict
-- input to action creation. The status check and exit await the World.
exitAction : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> Term vars -> Nat -> FnBuilder ->
             LowerM {world} (UOpId, FnBuilder)
exitAction cb fc env status cid b = do
  st <- get LSt
  Right h <- requireClosHandle fc cid | Left err => failE err
  let loc = crashLoc st fc
      bad = refuse RefType fc "invalid exit action" "supply an Int and a World"
  True <- pure (h.closBinder == RuntimeBinder TUnit Owned) | False => failE bad
  Right (code, paid) <- lowerExprU cb fc env status ti64 b | Left err => failE err
  pure $ do
    ([_, u], body) <- enterLambda loc h [(code, ti64)] paid | _ => Left bad
    exitBody loc u body >>= finishBody loc

public export
lowerExternalHook : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> ExternalHook -> Name -> List (Term vars) ->
                    LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerExternalHook _ fc (HookRefuse k pre suf guid) fullN _ _ _ _ =
  let msg = if suf == "" then pre else pre ++ show fullN ++ suf in
  failE (refuse k fc msg guid)
lowerExternalHook _ fc (HookDeprecated repl) fullN _ _ _ _ =
  failE (refuse RefDeprecated fc (show fullN ++ " is deprecated; use " ++ repl ++ " instead")
           ("replace " ++ show fullN ++ " with " ++ repl))
lowerExternalHook cb fc (HookDirectRt bs) fullN args lenv expTy b0 = lowerRtCall True cb fc fullN bs args lenv expTy b0
lowerExternalHook cb fc (HookPureRt bs)   fullN args lenv expTy b0 = lowerRtCall False cb fc fullN bs args lenv expTy b0
lowerExternalHook _ _ (HookConstStr s)   _ _ _ _ b0 = ok (emitConst (CStr s) b0)
lowerExternalHook _ _ (HookConstI64 n)   _ _ _ _ b0 = ok (emitConst (CBits W64 Signed n) b0)
lowerExternalHook cb fc (HookConstIOI64 n) _ args lenv expTy b0 =
  lowerWithIOVect cb fc lenv [] args expTy (\_, b => emitHookOp (fcToLoc fc) (OpConst (CBits W64 Signed n)) [] b) b0
lowerExternalHook cb fc HookNoOpIO         _ args lenv expTy b0 =
  lowerWithIOVect cb fc lenv [] args expTy (\_, b => emitHookOp (fcToLoc fc) (OpConst CUnit) [] b) b0
lowerExternalHook cb fc HookDirEntryError fullN args lenv expTy b0 = case args of
  (dir :: rest) => lowerWithIOVect cb fc lenv [(dir, ti64)] rest expTy (\us => emitHookOp (fcToLoc fc) OpDirEntryError (toList us)) b0
  []          => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookGetChar _ args lenv expTy b0 =
  lowerWithIOVect cb fc lenv [] args expTy (\_, b => emitHookOp (fcToLoc fc) OpGetChar [] b) b0
-- exitWith belongs to its HasIO implementation. Only the final primitive
-- takes an exit status, and execution still requires its World argument.
lowerExternalHook cb fc HookExit fullN [] lenv expTy b0 =
  lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookExit _ [code] lenv (TClosure cid) b0 =
  exitAction cb fc lenv code cid b0
lowerExternalHook cb fc HookExit _ (codeTm :: rest) lenv expTy b0 = do
  st <- get LSt
  lowerWithIOVect cb fc lenv [(codeTm, ti64)] rest expTy
    (\[codeU] => exitCall (crashLoc st fc) codeU) b0
lowerExternalHook cb fc HookOsClockValid _ (clkTm :: rest) lenv expTy b0 =
  lowerWithIOVect cb fc lenv [(clkTm, ti64)] rest expTy (\us => emitHookOp (fcToLoc fc) OpOsClockValid (toList us)) b0
lowerExternalHook cb fc (HookOsClockPart cp) _ (clkTm :: rest) lenv expTy b0 =
  let resTyAct = case expTy of
                   TClosure cid => bindL (requireClosHandle fc cid) $ \h => ok h.retTy
                   other        => ok other
  in bindL resTyAct $ \resTy =>
     lowerWithIOVect cb fc lenv [(clkTm, ti64)] rest expTy (\us => emitHookOp (fcToLoc fc) (OpOsClockPart (clockPartAluOp cp) resTy) (toList us)) b0
lowerExternalHook cb fc HookNewArray _ (tyTm :: lenTm :: defTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(lenTm, ti64), (defTm, elTy)]) OpNewArray b0
lowerExternalHook cb fc HookArrayGet _ (tyTm :: arrTm :: idxTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(arrTm, TIOArray elTy), (idxTm, ti64)]) (\_ => OpArrayRead) b0
lowerExternalHook cb fc HookArraySet _ (tyTm :: arrTm :: idxTm :: valTm :: rest) lenv expTy b0 =
  lowerArrayMut WriteSlot cb fc tyTm arrTm idxTm valTm rest lenv expTy b0
lowerExternalHook cb fc HookArrayExchange _ (tyTm :: arrTm :: idxTm :: valTm :: rest) lenv expTy b0 =
  lowerArrayMut ExchangeSlot cb fc tyTm arrTm idxTm valTm rest lenv expTy b0
lowerExternalHook cb fc HookArraySwap _ (tyTm :: arrTm :: iTm :: jTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(arrTm, TIOArray elTy), (iTm, ti64), (jTm, ti64)]) (\_ => OpArraySwap) b0
lowerExternalHook cb fc HookNewIORef _ (tyTm :: valTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(valTm, elTy)]) OpNewIORef b0
lowerExternalHook cb fc HookReadIORef _ (tyTm :: refTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(refTm, TIORef elTy)]) (\_ => OpReadIORef) b0
lowerExternalHook cb fc HookWriteIORef _ (tyTm :: refTm :: valTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(refTm, TIORef elTy), (valTm, elTy)]) (\_ => OpWriteIORef) b0
lowerExternalHook cb fc HookHandleNull fullN args lenv expTy b0 = case args of
  (h :: _) => bindL (lowerExprU cb fc lenv h ti64 b0) $ \(u, b1) => pure (emitIsNullHandle fc u b1)
  [] => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookHandleNullTyped fullN args lenv expTy b0 = case (length args >= 2, reverse args) of
  (True, h :: _) => bindL (lowerExprU cb fc lenv h ti64 b0) $ \(u, b1) => pure (emitIsNullHandle fc u b1)
  _ => lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
lowerExternalHook cb fc HookHandleIdentityTyped fullN args lenv expTy b0 = case (length args >= 2, reverse args) of
  (True, h :: _) => lowerExprU cb fc lenv h ti64 b0; _ => lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
lowerExternalHook cb fc HookHandleGetString fullN args lenv expTy b0 = case args of
  (h :: _) => bindL (lowerExprU cb fc lenv h ti64 b0) $ \(u, b1) => pure (emitBuiltin (fcToLoc fc) SymHandleString [u] b1)
  [] => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookHandleFree fullN args lenv expTy b0 = case args of
  (h :: rest) => lowerWithIOVect cb fc lenv [(h, ti64)] rest expTy (\[hu], b => emitBuiltin (fcToLoc fc) SymIoHandleFree [hu] b) b0
  [] => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc (HookBuf bh) fullN args lenv expTy b0 =
  let ar = bufHookArity bh in
  if length args < ar then lowerPartialApp cb fc Func fullN ar args lenv expTy b0
  else lowerBufHook cb fc bh args lenv expTy b0
lowerExternalHook cb fc (HookStrNat sh) fullN args lenv expTy b0 =
  let ar = strNatArity sh in
  if length args < ar then lowerPartialApp cb fc Func fullN ar args lenv expTy b0
  else lowerStrNatHook cb fc sh args lenv expTy b0
lowerExternalHook cb fc (HookFin fh) fullN args lenv expTy b0 =
  let coerceBig : CrashCause -> Maybe Integer -> UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))
      coerceBig cause mBnd u b1 = bindL (emitFinCoerce {cause} fc mBnd u TBig expTy b1) $
        maybe (failE (refuse RefPrimitive fc "expected a Fin result" "check return type")) (\(res ** _) => ok res)
      lowerMaybeFin : String -> Term vars -> Term vars -> Bool -> Core (Either FrontErr (UOpId, FnBuilder))
      lowerMaybeFin label nTm xTm isStrengthen =
        let bad = failE (refuse RefPrimitive fc (label ++ " expects Maybe (Fin n)") "check return type") in
        case expTy of
          TSum maySid => bindL (lookupSumInfo maySid) $ \case
            Just si => case (si.ctors, si.origin) of
              ([cN, cJ], Nominal _) => case (cN.fieldTys, cJ.fieldTys) of
                ([], [dstFinTy]) => do
                  mBnd <- closedNatBound (substStaticEnv lenv nTm)
                  inertN <- inertValue lenv nTm
                  let call = \srcTy, callArgs, bEnd =>
                        bindL (ensureFinStrengthenFn fc maySid srcTy dstFinTy mBnd) $ \info => pure (emitCall (fcToLoc fc) info callArgs bEnd)
                      srcTy = if isStrengthen then maybe TBig (finTyForBound . (+ 1)) mBnd else TBig
                      lowerN : FnBuilder -> Core (Either FrontErr (List UOpId, FnBuilder))
                      lowerN b = if inertN && isJust mBnd then ok ([], b) else
                        bindL (lowerExprU cb fc lenv nTm TBig b) $ \(nU, b1) => ok (if isJust mBnd then [] else [nU], b1)
                  if isStrengthen
                    then bindL (lowerN b0) $ \(ns, b1) => bindL (lowerExprU cb fc lenv xTm srcTy b1) $ \(xU, b2) => call srcTy (ns ++ [xU]) b2
                    else bindL (lowerExprU cb fc lenv xTm srcTy b0) $ \(xU, b1) => bindL (lowerN b1) $ \(ns, b2) => call srcTy (ns ++ [xU]) b2
                _ => bad
              _ => bad
            _ => bad
          _ => bad
  in case fh of
  FinToBig => case args of
      (_ :: xTm :: _) => lowerExprU cb fc lenv xTm TBig b0
      _ => lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
  FinWeaken 2 => case args of
      (_ :: mTm :: xTm :: _) => bindL (lowerExprU cb fc lenv mTm TBig b0) $ \(_, b1) => lowerExprU cb fc lenv xTm expTy b1
      _ => lowerPartialApp cb fc Func fullN 3 args lenv expTy b0
  FinWeaken idx => maybe (lowerPartialApp cb fc Func fullN (S idx) args lenv expTy b0)
                         (\xTm => lowerExprU cb fc lenv xTm expTy b0) (getAt idx args)
  FinLast => case args of
      (nTm :: _) => do
        inertN <- inertValue lenv nTm
        case (inertN, evalClosedNat (substStaticEnv lenv nTm) >>= finLiteral expTy Nothing) of
          (True, Just cv) => ok (emitConst cv b0)
          _ => bindL (lowerExprU cb fc lenv nTm TBig b0) $ \(u, b1) => coerceBig CrashPremiseFalse Nothing u b1
      _ => lowerPartialApp cb fc Func fullN 1 args lenv expTy b0
  FinShift => case args of
           (_ :: mTm :: fTm :: _) =>
             bindL (lowerExprU cb fc lenv mTm TBig b0) $ \(mU, b1) =>
             bindL (lowerExprU cb fc lenv fTm TBig b1) $ \(fU, b2) =>
             bindL (pure (emitBuiltin (fcToLoc fc) SymBigAdd [mU, fU] b2)) $ \(sumU, b3) =>
               coerceBig CrashPremiseFalse Nothing sumU b3
           _ => lowerPartialApp cb fc Func fullN 3 args lenv expTy b0
  FinFromNat => case args of
      (xTm :: nTm :: prf :: _) => do
        trusted <- isProofTermTrusted (substStaticEnv lenv prf)
        bound <- closedNatBound (substStaticEnv lenv nTm)
        Nothing <- pure (if finStorage expTy && isNothing bound then liveNat lenv nTm else Nothing)
          | Just n => bindL (lowerExprU cb fc lenv xTm TBig b0) $ \(u, b) => map (map (\(output ** _) => output)) (requireLiveFin fc expTy n u b)
        inertX <- inertValue lenv xTm
        -- A value checked here against its known bound cannot fail it later.
        let checked = isJust bound && isJust (tyFinBound expTy)
            cause = if trusted || isNothing bound then CrashPremiseFalse else CrashIndexOutOfBounds
        case (trusted && inertX, evalClosedNat (substStaticEnv lenv xTm) >>= finLiteral expTy bound) of
          (True, Just cv) => ok (emitConst cv b0)
          _ => bindL (lowerExprU cb fc lenv xTm TBig b0) $ \(u, b1) =>
                 coerceBig cause bound u (if trusted || checked then b1 else remember (Coordinate (fcToLoc fc) bound) u b1)
      _ => lowerPartialApp cb fc Func fullN 3 args lenv expTy b0
  FinNatToFin => case args of
      [xTm, nTm] => lowerMaybeFin "Data.Fin.natToFin" nTm xTm False
      _ => lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
  FinStrengthen => case args of
      [nTm, xTm] => lowerMaybeFin "Data.Fin.strengthen" nTm xTm True
      _ => lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
lowerExternalHook _ fc _ fullN _ _ _ _ =
  failE (refuse RefPrimitive fc (show fullN ++ " received unexpected arity") "check primitive arguments")
