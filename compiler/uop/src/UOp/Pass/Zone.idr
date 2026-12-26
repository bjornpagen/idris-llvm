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
resolveAliasST : Nat -> STMap UOpId s UOpId -> UOpId -> ST s UOpId
resolveAliasST Z _ u = pure u
resolveAliasST (S k) aliases u = do
  mv <- lookupNatMap aliases u
  case mv of
    Nothing => pure u
    Just v  => ifST (v == u) (pure u) (resolveAliasST k aliases v)

-- Constant inspection over dense `STNatMap`

getConstST : Nat -> STMap UOpId s UOpNode -> STMap UOpId s UOpId -> UOpId -> ST s (Maybe ConstVal)
getConstST fuel nodes aliases u = do
  ru <- resolveAliasST fuel aliases u
  mnd <- lookupNatMap nodes ru
  pure (case mnd of
          Just nd => case nd.instr of InstConst cv => Just cv; _ => Nothing
          Nothing => Nothing)

getSignedConstST : Nat -> STMap UOpId s UOpNode -> STMap UOpId s UOpId -> UOpId -> ST s (Maybe Integer)
getSignedConstST fuel nodes aliases u = do
  mc <- getConstST fuel nodes aliases u
  pure (case mc of Just (CBits w _ raw) => Just (toSigned w raw); _ => Nothing)

-- Bounds checks have a local consumer for difference constraints.
-- Partial scalar operations instead require an established operand in
-- the graph passed to the next phase. A temporary zone cannot be that
-- operand, even if the operation would succeed on the current path.
public export
GuardZone : Type -> Type
GuardZone s = Maybe (STDbm s)

export
usesBounds : Instruction -> Bool
usesBounds (InstGuard GuardInBounds _ _) = True
usesBounds (InstGuard GuardInRange _ _) = True
usesBounds (InstGuard GuardFitsByte _ _) = True
usesBounds _ = False

-- Scalar fact extraction, guard checking/recording, and boolean branch refinement

export
recordScalarFactsST : Nat -> STMap UOpId s UOpNode -> STMap UOpId s UOpId -> UOpId -> STDbm s -> ST s ()
recordScalarFactsST fuel nodes aliases u dbm = do
  mnd <- lookupNatMap nodes u
  case mnd of
    Nothing => pure ()
    Just nd =>
      case (nd.instr, nd.src) of
        (InstConst (CBits w Signed raw), _) =>
          addEqIntegerDbm dbm u (toSigned w raw)
        (InstConst (CBits w Unsigned raw), _) =>
          addEqIntegerDbm dbm u (maskBits w raw)
        (InstConst (CBool b), _) =>
          addEqConstDbm dbm u (if b then 1 else 0)
        (InstConst (CChar c), _) =>
          addEqConstDbm dbm u (cast (ord c))
        (InstConst (CFin _ v), _) =>
          addEqIntegerDbm dbm u (cast v)
        (InstCast CastBitcast, [s0Raw]) => do
          s0 <- resolveAliasST fuel aliases s0Raw
          msn <- lookupNatMap nodes s0
          case (nd.ty, msn) of
            (TInt w Unsigned, Just sn) => case sn.ty of
              TFin b => whenST (widthBits w <= 32) (do
                addGeConstDbm dbm u 0
                addLeIntegerDbm dbm u (cast b - 1))
              _ => pure ()
            _ => pure ()
        (InstCast CastZExt, [s0Raw]) => do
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
checkGuardRedundantST : Nat -> STMap UOpId s UOpNode -> STMap UOpId s UOpId ->
                        GuardView UOpId k xs -> GuardZone s -> ST s Bool
checkGuardRedundantST fuel nodes aliases check dbm =
  case check of
    Guarded x NonZeroInt _ => established GuardNonZero x
    Guarded x FiniteFloat _ => established GuardFinite x
    Guarded i (SignedIndexBelow len) _ => do
      mi <- getSignedConstST fuel nodes aliases i
      ml <- getSignedConstST fuel nodes aliases len
      let cOk = case (mi, ml) of (Just si, Just sl) => si >= 0 && si < sl; _ => False
      ifST cOk (pure True) (bounds (\z => impliesInBoundsDbm z i len))
    Guarded off (SignedSliceWithin cnt sz) _ => do
      mo <- getSignedConstST fuel nodes aliases off
      mc <- getSignedConstST fuel nodes aliases cnt
      ms <- getSignedConstST fuel nodes aliases sz
      let cOk = case (mo, mc, ms) of
                  (Just so, Just sc, Just ss) => so >= 0 && sc >= 0 && so <= ss && sc <= ss - so
                  _ => False
      ifST cOk (pure True) (bounds (\z => impliesInRangeDbm z off cnt sz))
    Guarded x FitsByte _ => do
      mx <- getSignedConstST fuel nodes aliases x
      let cOk = case mx of Just sx => sx >= 0 && sx < 256; _ => False
      ifST cOk (pure True) (bounds (\z => impliesFitsByteDbm z x))
    Guarded x NonEmptyString _ => do
      mc <- getConstST fuel nodes aliases x
      pure (case mc of Just (CStr s) => s /= ""; _ => False)
    Guarded _ (MatchesTag _) _ => pure False
  where
    established : GuardKind -> UOpId -> ST s Bool
    established kind x = map (maybe False (establishesUnary kind)) (lookupNatMap nodes x)

    bounds : (STDbm s -> ST s Bool) -> ST s Bool
    bounds query = maybe (pure False) query dbm

export
recordGuardFactsST : UOpId -> GuardView UOpId k xs -> GuardZone s -> ST s ()
recordGuardFactsST _ _ Nothing = pure ()
recordGuardFactsST result check (Just dbm) =
  case check of
    Guarded x NonZeroInt _ => addAliasDbm dbm result x
    Guarded i (SignedIndexBelow len) _ => do
      addGeConstDbm dbm i 0
      addVarDiffDbm dbm i len (-1)
      addAliasDbm dbm result i
    Guarded off (SignedSliceWithin cnt sz) _ => do
      addGeConstDbm dbm off 0
      addGeConstDbm dbm cnt 0
      addVarDiffDbm dbm off sz 0
      addVarDiffDbm dbm cnt sz 0
      addAliasDbm dbm result off
    Guarded x FitsByte _ => do
      addGeConstDbm dbm x 0
      addLeConstDbm dbm x 255
      addAliasDbm dbm result x
    Guarded _ NonEmptyString _ => pure ()
    Guarded _ FiniteFloat _ => pure ()
    Guarded _ (MatchesTag _) _ => pure ()

refineBoolST : Nat -> STMap UOpId s UOpNode -> STMap UOpId s UOpId -> UOpId -> Bool -> STDbm s -> ST s ()
refineBoolST fuel nodes aliases startScrut startVal dbm = go fuel startScrut startVal
  where
    unwrapSignedBitcast : UOpId -> ST s (UOpId, Bool)
    unwrapSignedBitcast u = do
      Just nd <- lookupNatMap nodes u | Nothing => pure (u, False)
      case (nd.ty, nd.instr, nd.src) of
        (TInt w Unsigned, InstCast CastBitcast, [srcRaw]) => do
          src <- resolveAliasST fuel aliases srcRaw
          Just sn <- lookupNatMap nodes src
            | Nothing => pure (src, True)
          pure $ case sn.ty of
            TInt w' Signed => if w == w' then (src, True) else (u, False)
            _              => (u, False)
        _ => pure (u, False)

    refineUnsignedRange : UOpId -> UOpId -> Int -> ST s ()
    refineUnsignedRange a b diff = do
      (aOrig, aSigned) <- unwrapSignedBitcast a
      whenST aSigned $ do
        (bOrig, bSigned) <- unwrapSignedBitcast b
        ifST bSigned
          (do mlo <- queryLowerDbm dbm bOrig
              let dbmNN = case mlo of Just lo => lo >= 0; Nothing => False
              bNN <- ifST dbmNN (pure True) (do
                       ms <- getSignedConstST fuel nodes aliases bOrig
                       pure (case ms of Just sb => sb >= 0; Nothing => False))
              whenST bNN (do addGeConstDbm dbm aOrig 0; addVarDiffDbm dbm aOrig bOrig diff))
          (do ms <- getSignedConstST fuel nodes aliases b
              case ms of
                Just sb => whenST (sb >= 0) $ do
                  addGeConstDbm dbm aOrig 0
                  addLeIntegerDbm dbm aOrig (sb + cast diff)
                  addVarDiffDbm dbm aOrig b diff
                Nothing => pure ())

    go : Nat -> UOpId -> Bool -> ST s ()
    go Z _ _ = pure ()
    go (S k) scrut val = do
      msn <- lookupNatMap nodes scrut
      case msn of
        Nothing => pure ()
        Just sn =>
          case (sn.instr, sn.src) of
            (InstAlu AluNot, [inner]) => do
              rIn <- resolveAliasST fuel aliases inner
              go k rIn (not val)
            (InstAlu aop, [aRaw, bRaw]) => do
              a <- resolveAliasST fuel aliases aRaw
              b <- resolveAliasST fuel aliases bRaw
              case aop of
                AluSLt =>
                  ifST val (addVarDiffDbm dbm a b (-1)) (addVarDiffDbm dbm b a 0)
                AluSLe =>
                  ifST val (addVarDiffDbm dbm a b 0) (addVarDiffDbm dbm b a (-1))
                AluULt =>
                  whenST val (refineUnsignedRange a b (-1))
                AluULe =>
                  whenST val (refineUnsignedRange a b 0)
                AluEq => whenST val (addAliasDbm dbm a b)
                AluNe => unlessST val (addAliasDbm dbm a b)
                _ => pure ()
            _ => pure ()

-- Scoped region zone transitions backed by O(1) `snapshotDbm` / `rollbackDbm`

export
withSwitchEntryST : Nat -> STMap UOpId s UOpNode -> STMap UOpId s UOpId -> GuardZone s ->
                    UOpId -> Bool -> SwitchFact -> ST s a -> ST s a
withSwitchEntryST _ _ _ Nothing _ _ _ act = act
withSwitchEntryST fuel nodes aliases (Just dbm) scrut scrutIsBool fact act =
  withDbmScope dbm (do
    let refine = \b => whenST scrutIsBool (refineBoolST fuel nodes aliases scrut b dbm)
    case fact of
      SoleKey key => do addEqIntegerDbm dbm scrut key
                        refine (key /= 0)
      ExcludesZero => refine True
      ExcludesOne => refine False
      AnyKey => pure ()
    act)

-- Only lexical children inherit the zone. Changes are local to the
-- child, including each separate iteration of a loop.
export
withChildRegionZoneST : Bool -> GuardZone s -> (GuardZone s -> ST s a) -> ST s a
withChildRegionZoneST _ Nothing k = k Nothing
withChildRegionZoneST True (Just _) k = do child <- newSTDbm; k (Just child)
withChildRegionZoneST False zone@(Just dbm) k = withDbmScope dbm (k zone)
