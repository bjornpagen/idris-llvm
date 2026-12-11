-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Miné Difference-Bound Matrix (DBM) zone guard elimination and boolean branch
||| refinement backed directly by `UOp.Pass.STDbm` (flat `48x48` `STArray` with
||| O(1) snapshot/rollback across nested `Switch`/`Loop`/`Join` regions).
module UOp.Pass.Zone

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Pass.STTables
import public UOp.Pass.STDbm
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Zero-allocation tail-recursive alias resolution over dense `STNatMap`

export
resolveAliasST : Nat -> STNatMap s UOpId -> UOpId -> ST s UOpId
resolveAliasST Z _ u = pure u
resolveAliasST (S k) aliases u = do
  mv <- lookupNatMap aliases u
  case mv of
    Nothing => pure u
    Just v  => ifST (v == u) (pure u) (resolveAliasST k aliases v)

-- Constant inspection over dense `STNatMap`

getConstST : Nat -> STNatMap s UOpNode -> STNatMap s UOpId -> UOpId -> ST s (Maybe ConstVal)
getConstST fuel nodes aliases u = do
  ru <- resolveAliasST fuel aliases u
  mnd <- lookupNatMap nodes ru
  pure (case mnd of
          Just nd => case (nd.op, nd.arg) of (OpConst, ArgConst cv) => Just cv; _ => Nothing
          Nothing => Nothing)

getSignedConstST : Nat -> STNatMap s UOpNode -> STNatMap s UOpId -> UOpId -> ST s (Maybe Integer)
getSignedConstST fuel nodes aliases u = do
  mc <- getConstST fuel nodes aliases u
  pure (case mc of Just (CBits w _ raw) => Just (toSigned w raw); _ => Nothing)

isZeroConstST : Nat -> STNatMap s UOpNode -> STNatMap s UOpId -> UOpId -> ST s Bool
isZeroConstST fuel nodes aliases u = do
  mc <- getConstST fuel nodes aliases u
  pure (case mc of Just (CBits w _ raw) => maskBits w raw == 0; _ => False)

-- Scalar fact extraction, guard checking/recording, and boolean branch refinement

export
recordScalarFactsST : Nat -> STNatMap s UOpNode -> STNatMap s UOpId -> UOpId -> STDbm s -> ST s ()
recordScalarFactsST fuel nodes aliases u dbm = do
  mnd <- lookupNatMap nodes u
  case mnd of
    Nothing => pure ()
    Just nd =>
      case (nd.op, nd.arg, nd.src) of
        (OpConst, ArgConst (CBits w Signed raw), _) =>
          addEqIntegerDbm dbm u (toSigned w raw)
        (OpConst, ArgConst (CBits w Unsigned raw), _) =>
          addEqIntegerDbm dbm u (maskBits w raw)
        (OpConst, ArgConst (CBool b), _) =>
          addEqConstDbm dbm u (if b then 1 else 0)
        (OpConst, ArgConst (CChar c), _) =>
          addEqConstDbm dbm u (cast (ord c))
        (OpCast, ArgCast CastZExt, [s0Raw]) => do
          s0 <- resolveAliasST fuel aliases s0Raw
          msn <- lookupNatMap nodes s0
          case msn of
            Just sn =>
              case sn.ty of
                TInt w _ =>
                  whenST (widthBits w <= 32) (do
                    addGeConstDbm dbm u 0
                    addLeIntegerDbm dbm u (widthMod w - 1))
                _ => pure ()
            Nothing => pure ()
        _ => pure ()

export
checkGuardRedundantST : Nat -> STNatMap s UOpNode -> STNatMap s UOpId -> UOpNode -> STDbm s -> ST s Bool
checkGuardRedundantST fuel nodes aliases nd dbm =
  case (nd.arg, nd.src) of
    (ArgGuard GuardNonZero _ _, [x]) => do
      mc <- getConstST fuel nodes aliases x
      let cOk = case mc of Just (CBits w _ raw) => maskBits w raw /= 0; _ => False
      ifST cOk (pure True) (impliesNonZeroDbm dbm x)
    (ArgGuard GuardInBounds _ _, [i, len]) => do
      mi <- getSignedConstST fuel nodes aliases i
      ml <- getSignedConstST fuel nodes aliases len
      let cOk = case (mi, ml) of (Just si, Just sl) => si >= 0 && si < sl; _ => False
      ifST cOk (pure True) (impliesInBoundsDbm dbm i len)
    (ArgGuard GuardInRange _ _, [off, cnt, sz]) => do
      mo <- getSignedConstST fuel nodes aliases off
      mc <- getSignedConstST fuel nodes aliases cnt
      ms <- getSignedConstST fuel nodes aliases sz
      let cOk = case (mo, mc, ms) of
                  (Just so, Just sc, Just ss) => so >= 0 && sc >= 0 && so <= ss && sc <= ss - so
                  _ => False
      ifST cOk (pure True) (impliesInRangeDbm dbm off cnt sz)
    (ArgGuard GuardFitsByte _ _, [x]) => do
      mx <- getSignedConstST fuel nodes aliases x
      let cOk = case mx of Just sx => sx >= 0 && sx < 256; _ => False
      ifST cOk (pure True) (impliesFitsByteDbm dbm x)
    (ArgGuard GuardFinite _ _, [x]) => do
      mc <- getConstST fuel nodes aliases x
      pure (case mc of Just (CF64 bits) => isFiniteF64Bits bits; _ => False)
    (ArgGuard GuardNonEmpty _ _, [x]) => do
      mc <- getConstST fuel nodes aliases x
      pure (case mc of Just (CStr s) => s /= ""; _ => False)
    _ => pure False

export
recordGuardFactsST : UOpNode -> STDbm s -> ST s ()
recordGuardFactsST nd dbm =
  case (nd.arg, nd.src) of
    (ArgGuard GuardNonZero _ _, [x]) => do
      addNonZeroDbm dbm x
      addAliasDbm dbm nd.nodeId x
    (ArgGuard GuardInBounds _ _, [i, len]) => do
      addGeConstDbm dbm i 0
      addVarDiffDbm dbm i len (-1)
      addAliasDbm dbm nd.nodeId i
    (ArgGuard GuardInRange _ _, [off, cnt, sz]) => do
      addGeConstDbm dbm off 0
      addGeConstDbm dbm cnt 0
      addVarDiffDbm dbm off sz 0
      addVarDiffDbm dbm cnt sz 0
      addAliasDbm dbm nd.nodeId off
    (ArgGuard GuardFitsByte _ _, [x]) => do
      addGeConstDbm dbm x 0
      addLeConstDbm dbm x 255
      addAliasDbm dbm nd.nodeId x
    _ => pure ()

export
refineBoolST : Nat -> STNatMap s UOpNode -> STNatMap s UOpId -> UOpId -> Bool -> STDbm s -> ST s ()
refineBoolST fuel nodes aliases startScrut startVal dbm = go fuel startScrut startVal
  where
    go : Nat -> UOpId -> Bool -> ST s ()
    go Z _ _ = pure ()
    go (S k) scrut val = do
      msn <- lookupNatMap nodes scrut
      case msn of
        Nothing => pure ()
        Just sn =>
          case (sn.op, sn.arg, sn.src) of
            (OpAlu, ArgAlu AluNot, [inner]) => do
              rIn <- resolveAliasST fuel aliases inner
              go k rIn (not val)
            (OpAlu, ArgAlu aop, [aRaw, bRaw]) => do
              a <- resolveAliasST fuel aliases aRaw
              b <- resolveAliasST fuel aliases bRaw
              man <- lookupNatMap nodes a
              mbn <- lookupNatMap nodes b
              case (man, mbn) of
                (Just an, Just bn) =>
                  let bothS = case an.ty of TInt _ Signed => bn.ty == an.ty; _ => False
                  in case aop of
                    AluSLt =>
                      whenST bothS (ifST val (addVarDiffDbm dbm a b (-1)) (addVarDiffDbm dbm b a 0))
                    AluSLe =>
                      whenST bothS (ifST val (addVarDiffDbm dbm a b 0) (addVarDiffDbm dbm b a (-1)))
                    AluULt =>
                      whenST (val && bothS) (do
                        mlo <- queryLowerDbm dbm b
                        let dbmNN = case mlo of Just lo => lo >= 0; Nothing => False
                        bNN <- ifST dbmNN (pure True) (do
                                 ms <- getSignedConstST fuel nodes aliases b
                                 pure (case ms of Just sb => sb >= 0; Nothing => False))
                        whenST bNN (do addGeConstDbm dbm a 0; addVarDiffDbm dbm a b (-1)))
                    AluEq =>
                      ifST val (addAliasDbm dbm a b) (do
                        zb <- isZeroConstST fuel nodes aliases b
                        whenST zb (addNonZeroDbm dbm a)
                        za <- isZeroConstST fuel nodes aliases a
                        whenST za (addNonZeroDbm dbm b))
                    AluNe =>
                      ifST (not val) (addAliasDbm dbm a b) (do
                        zb <- isZeroConstST fuel nodes aliases b
                        whenST zb (addNonZeroDbm dbm a)
                        za <- isZeroConstST fuel nodes aliases a
                        whenST za (addNonZeroDbm dbm b))
                    _ => pure ()
                _ => pure ()
            _ => pure ()

-- Scoped region zone transitions backed by O(1) `snapshotDbm` / `rollbackDbm`

export
withSwitchArmZoneST : Nat -> STNatMap s UOpNode -> STNatMap s UOpId -> STDbm s ->
                      UOpId -> Bool -> Integer -> ST s a -> ST s a
withSwitchArmZoneST fuel nodes aliases dbm scrut scrutIsBool key act =
  withDbmScope dbm (do
    addEqIntegerDbm dbm scrut key
    whenST scrutIsBool (refineBoolST fuel nodes aliases scrut (key /= 0) dbm)
    act)

hasZeroArmKey : List (Integer, RegionId) -> Bool
hasZeroArmKey [] = False
hasZeroArmKey ((k, _) :: rest) = k == 0 || hasZeroArmKey rest

export
withSwitchDefaultZoneST : Nat -> STNatMap s UOpNode -> STNatMap s UOpId -> STDbm s ->
                          UOpId -> Bool -> List (Integer, RegionId) -> ST s a -> ST s a
withSwitchDefaultZoneST fuel nodes aliases dbm scrut scrutIsBool arms act =
  withDbmScope dbm (do
    whenST (hasZeroArmKey arms) (addNonZeroDbm dbm scrut)
    whenST scrutIsBool (case arms of
      [(k, _)] => refineBoolST fuel nodes aliases scrut (k == 0) dbm
      _        => pure ())
    act)

||| Enter a child region (`Loop`, `Join`, `ArrayBuild`, `Range`, `Reduce`, `Wait`,
||| or isolated `Lambda`/`MemoDelay`/`ArrayUpdate`). Non-isolated children inherit
||| the outer DBM under O(1) snapshot/rollback; isolated children start fresh.
export
withChildRegionZoneST : Bool -> STDbm s -> (STDbm s -> ST s a) -> ST s a
withChildRegionZoneST True  _   k = do isoDbm <- newSTDbm; k isoDbm
withChildRegionZoneST False dbm k = withDbmScope dbm (k dbm)
