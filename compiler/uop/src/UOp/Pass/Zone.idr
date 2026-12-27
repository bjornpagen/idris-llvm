-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Miné Difference-Bound Matrix (DBM) zone guard elimination and boolean branch
||| refinement backed by `UOp.Pass.STDbm` and the single cycle-detecting
||| `InlineUtil.resolveSubstCapST` resolver.
module UOp.Pass.Zone

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import public UOp.Pass.InlineUtil
import UOp.Pass.STTables
import public UOp.Pass.STDbm
import UOp.Typed
import UOp.Types
import UOp.Value

%hide Prelude.(>>)
%default total

resolveOkST : Bound Definitions -> STMap UOpId s UOpId -> STSet UOpId s -> UOpId -> ST s (Maybe UOpId)
resolveOkST cap aliases vis = resolveSubstCapST cap aliases vis (const (pure True))

getConstST : Bound Definitions -> STMap UOpId s UOpNode -> STMap UOpId s UOpId ->
             STSet UOpId s -> UOpId -> ST s (Maybe ConstVal)
getConstST cap nodes aliases vis u = do
  Just ru <- resolveOkST cap aliases vis u | Nothing => pure Nothing
  mnd <- lookupNatMap nodes ru
  pure $ case mnd of
    Just nd => case nd.instr of
      InstConst cv => Just cv
      _ => Nothing
    Nothing => Nothing

getSignedConstST : Bound Definitions -> STMap UOpId s UOpNode -> STMap UOpId s UOpId ->
                   STSet UOpId s -> UOpId -> ST s (Maybe Integer)
getSignedConstST cap nodes aliases vis u = do
  mc <- getConstST cap nodes aliases vis u
  pure $ case mc of
    Just (CBits w _ raw) => Just (toSigned w raw)
    _ => Nothing

public export
GuardZone : Type -> Type
GuardZone s = Maybe (STDbm s)

export
usesBounds : Instruction -> Bool
usesBounds (InstGuard GuardInBounds _ _) = True
usesBounds (InstGuard GuardInRange _ _) = True
usesBounds (InstGuard GuardFitsByte _ _) = True
usesBounds _ = False

export
recordScalarFactsST : Bound Definitions -> STMap UOpId s UOpNode -> STMap UOpId s UOpId ->
                      STSet UOpId s -> UOpId -> STDbm s -> ST s ()
recordScalarFactsST cap nodes aliases vis u dbm = whenJustST !(lookupNatMap nodes u) (\nd => case (nd.instr, nd.src) of
  (InstConst (CBits w Signed raw), _)   => addEqIntegerDbm dbm u (toSigned w raw)
  (InstConst (CBits w Unsigned raw), _) => addEqIntegerDbm dbm u (maskBits w raw)
  (InstConst (CBool b), _)              => addEqConstDbm dbm u (if b then 1 else 0)
  (InstConst (CChar c), _)              => addEqConstDbm dbm u (cast (ord c))
  (InstConst cv@(CFin _ v), _)          => whenST (finConstInRange cv) (addEqIntegerDbm dbm u (cast v))
  (InstCast CastBitcast, [s0Raw]) =>
    whenJustST !(resolveOkST cap aliases vis s0Raw) (\s0 =>
      whenJustST !(lookupNatMap nodes s0) (\sn => case (nd.ty, sn.ty) of
        (TInt w Unsigned, TFin b) =>
          let bi : Integer = cast b
          in whenST (widthBits w <= 32 && isValidFinBound b && bi < widthMod w)
               (addGeConstDbm dbm u 0 >> addLeIntegerDbm dbm u (bi - 1))
        _ => pure ()))
  (InstCast CastZExt, [s0Raw]) =>
    whenJustST !(resolveOkST cap aliases vis s0Raw) (\s0 =>
      whenJustST !(lookupNatMap nodes s0) (\sn => case sn.ty of
        TInt w _ =>
          whenST (widthBits w <= 32) (addGeConstDbm dbm u 0 >> addLeIntegerDbm dbm u (widthMod w - 1))
        _ => pure ()))
  _ => pure ())

export
checkGuardRedundantST : Bound Definitions -> STMap UOpId s UOpNode -> STMap UOpId s UOpId ->
                        STSet UOpId s -> GuardView UOpId k xs -> GuardZone s -> ST s Bool
checkGuardRedundantST cap nodes aliases vis check dbm = case check of
  Guarded x NonZeroInt _ =>
    map (maybe False (establishesUnary GuardNonZero)) (lookupNatMap nodes x)
  Guarded x FiniteFloat _ =>
    map (maybe False (establishesUnary GuardFinite)) (lookupNatMap nodes x)
  Guarded i (SignedIndexBelow len) _ => do
    mi <- getSignedConstST cap nodes aliases vis i
    ml <- getSignedConstST cap nodes aliases vis len
    let cOk = case (mi, ml) of
          (Just si, Just sl) => si >= 0 && si < sl
          _ => False
    ifST cOk (pure True) (maybe (pure False) (\z => impliesInBoundsDbm z i len) dbm)
  Guarded off (SignedSliceWithin cnt sz) _ => do
    mo <- getSignedConstST cap nodes aliases vis off
    mc <- getSignedConstST cap nodes aliases vis cnt
    ms <- getSignedConstST cap nodes aliases vis sz
    let cOk = case (mo, mc, ms) of
          (Just so, Just sc, Just ss) => so >= 0 && sc >= 0 && so <= ss && sc <= ss - so
          _ => False
    ifST cOk (pure True) (maybe (pure False) (\z => impliesInRangeDbm z off cnt sz) dbm)
  Guarded x FitsByte _ => do
    mx <- getSignedConstST cap nodes aliases vis x
    let cOk = case mx of
          Just sx => sx >= 0 && sx < 256
          _ => False
    ifST cOk (pure True) (maybe (pure False) (\z => impliesFitsByteDbm z x) dbm)
  Guarded x NonEmptyString _ => do
    mc <- getConstST cap nodes aliases vis x
    pure $ case mc of
      Just (CStr s) => s /= ""
      _ => False
  Guarded _ (MatchesTag _) _ => pure False

export
recordGuardFactsST : UOpId -> GuardView UOpId k xs -> GuardZone s -> ST s ()
recordGuardFactsST _ _ Nothing = pure ()
recordGuardFactsST result check (Just dbm) = case check of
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
  _ => pure ()

refineBoolST : Bound Definitions -> STMap UOpId s UOpNode -> STMap UOpId s BlockArg ->
               STMap UOpId s UOpId -> STSet UOpId s -> UOpId -> Bool -> STDbm s -> ST s ()
refineBoolST cap nodes args aliases vis startScrut startVal dbm = go cap.size startScrut startVal
  where
    isDbmScalarTy : Ty -> Bool
    isDbmScalarTy (TInt _ _) = True
    isDbmScalarTy TBool      = True
    isDbmScalarTy TChar      = True
    isDbmScalarTy (TFin _)   = True
    isDbmScalarTy _          = False

    lookupTyST : UOpId -> ST s (Maybe Ty)
    lookupTyST u = case !(lookupNatMap nodes u) of
      Just sn => pure (Just sn.ty)
      Nothing => map (map argTy) (lookupNatMap args u)

    unwrapSignedBitcast : UOpId -> ST s (UOpId, Bool)
    unwrapSignedBitcast u = do
      Just nd <- lookupNatMap nodes u | Nothing => pure (u, False)
      case (nd.ty, nd.instr, nd.src) of
        (TInt w Unsigned, InstCast CastBitcast, [srcRaw]) => do
          Just src <- resolveOkST cap aliases vis srcRaw | Nothing => pure (u, False)
          let checkTy = \ty => case ty of
                TInt w' Signed => if w == w' then (src, True) else (u, False)
                _ => (u, False)
          map (maybe (u, False) checkTy) (lookupTyST src)
        _ => pure (u, False)

    refineUnsignedRange : UOpId -> UOpId -> Int -> ST s ()
    refineUnsignedRange a b diff = do
      (aOrig, True) <- unwrapSignedBitcast a | _ => pure ()
      (bOrig, bSigned) <- unwrapSignedBitcast b
      ifST bSigned
        (do mlo <- queryLowerDbm dbm bOrig
            bNN <- ifST (maybe False (>= 0) mlo)
                        (pure True)
                        (map (maybe False (>= 0)) (getSignedConstST cap nodes aliases vis bOrig))
            whenST bNN (addGeConstDbm dbm aOrig 0 >> addVarDiffDbm dbm aOrig bOrig diff))
        (whenJustST !(getSignedConstST cap nodes aliases vis b) (\sb =>
          whenST (sb >= 0) $ do
            addGeConstDbm dbm aOrig 0
            addLeIntegerDbm dbm aOrig (sb + cast diff)
            addVarDiffDbm dbm aOrig b diff))

    go : Nat -> UOpId -> Bool -> ST s ()
    go Z _ _ = pure ()
    go (S k) scrut val = whenJustST !(lookupNatMap nodes scrut) (\sn => case (sn.instr, sn.src) of
      (InstAlu AluNot, [inner]) =>
        whenJustST !(resolveOkST cap aliases vis inner) (\rIn => go k rIn (not val))
      (InstAlu aop, [aRaw, bRaw]) => do
        Just a <- resolveOkST cap aliases vis aRaw | Nothing => pure ()
        Just b <- resolveOkST cap aliases vis bRaw | Nothing => pure ()
        case aop of
          AluSLt => ifST val (addVarDiffDbm dbm a b (-1)) (addVarDiffDbm dbm b a 0)
          AluSLe => ifST val (addVarDiffDbm dbm a b 0) (addVarDiffDbm dbm b a (-1))
          AluULt => whenST val (refineUnsignedRange a b (-1))
          AluULe => whenST val (refineUnsignedRange a b 0)
          AluEq  => whenST val (whenST !(map (maybe False isDbmScalarTy) (lookupTyST a)) (addAliasDbm dbm a b))
          AluNe  => unlessST val (whenST !(map (maybe False isDbmScalarTy) (lookupTyST a)) (addAliasDbm dbm a b))
          _ => pure ()
      _ => pure ())

export
withSwitchEntryST : Bound Definitions -> STMap UOpId s UOpNode -> STMap UOpId s BlockArg ->
                    STMap UOpId s UOpId -> STSet UOpId s -> GuardZone s -> UOpId -> Bool ->
                    SwitchFact -> ST s a -> ST s a
withSwitchEntryST _ _ _ _ _ Nothing _ _ _ act = act
withSwitchEntryST cap nodes args aliases vis (Just dbm) scrut scrutIsBool fact act =
  withDbmScope dbm $ do
    let refine = \b => whenST scrutIsBool (refineBoolST cap nodes args aliases vis scrut b dbm)
    case fact of
      SoleKey key  => addEqIntegerDbm dbm scrut key >> refine (key /= 0)
      ExcludesZero => refine True
      ExcludesOne  => refine False
      AnyKey       => pure ()
    act

export
withChildRegionZoneST : Bool -> GuardZone s -> (GuardZone s -> ST s a) -> ST s a
withChildRegionZoneST _ Nothing k = k Nothing
withChildRegionZoneST True (Just _) k = newSTDbm >>= k . Just
withChildRegionZoneST False zone@(Just dbm) k = withDbmScope dbm (k zone)
