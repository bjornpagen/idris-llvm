-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Extract graph-checked contractions and build deterministic schedule defaults
||| and measured-winner provenance keys (zero speculative ranking hints).
module UOp.Schedule.Search

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineUtil
import UOp.Schedule.CostModel
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

||| chunk * width + lane must cover the vocabulary and fit signed i64 (<= INT64_MAX).
export
chunkPadding : (count, width, cols : Integer) -> Maybe Nat
chunkPadding count width cols = do
  let end = count * width
  guard (count > 0 && width > 0 && cols > 0 && end >= cols && end <= 9223372036854775807)
  pure (cast (end - cols))

export
constI64InMap : SM.SortedMap UOpId UOpNode -> UOpId -> Maybe Integer
constI64InMap nm u = case SM.lookup u nm of
  Just nd => case nd.instr of
    InstConst (CBits w s raw) => Just (interpBits w s raw)
    _ => Nothing
  Nothing => Nothing

eqExtent : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> Bool
eqExtent nm a b =
  a == b || case (constI64InMap nm a, constI64InMap nm b) of
              (Just va, Just vb) => va == vb
              _                  => False

rootSlot : RegionNode -> UOpId -> Maybe Nat
rootSlot r u = map fst (parameterAt r u)

export
singleInduction : RegionNode -> Maybe UOpId
singleInduction rn = case rn.args of
  [MkBlockArg iv (TInt W64 Signed) Borrow] => Just iv
  _ => Nothing

export
returnedValue : SM.SortedMap UOpId UOpNode -> RegionNode -> Maybe UOpId
returnedValue nm rn = do
  ret <- SM.lookup rn.term nm
  guard (ret.home == rn.rgnId && ret.instr == InstReturn)
  [v] <- pure ret.src | _ => Nothing
  pure v

export
unitReturn : SM.SortedMap UOpId UOpNode -> RegionNode -> Bool
unitReturn nm rn = fromMaybe False $ do
  val <- returnedValue nm rn >>= (\u => SM.lookup u nm)
  pure (val.ty == TUnit && val.instr == InstConst CUnit && isNil val.src)

export
rgnIsDescOf : SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> RegionId -> Bool
rgnIsDescOf _  Z     _     _   = False
rgnIsDescOf rm (S k) child anc =
  if child == anc then True
    else case SM.lookup child rm of
    Nothing => False
    Just rn => case rn.parent of
      Nothing => False
      Just p  => rgnIsDescOf rm k p anc

domNode : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
          Nat -> RegionId -> Ty -> UOpId -> Maybe UOpNode
domNode nm rm rLim useRgn reqTy u = do
  nd <- SM.lookup u nm
  guard (nd.ty == reqTy && rgnIsDescOf rm rLim useRgn nd.home)
  pure nd

domI64 : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
         Nat -> RegionId -> UOpId -> Maybe UOpNode
domI64 nm rm rLim useRgn = domNode nm rm rLim useRgn (TInt W64 Signed)

record Affine2D where
  constructor MkAffine2D
  rowShift : Maybe UOpId
  strideId : UOpId
  colShift : Maybe UOpId

eqOptExtent : SM.SortedMap UOpId UOpNode -> Maybe UOpId -> Maybe UOpId -> Bool
eqOptExtent _  Nothing  Nothing  = True
eqOptExtent nm (Just a) (Just b) = eqExtent nm a b
eqOptExtent _  _        _        = False

eqRhsStorage : SM.SortedMap UOpId UOpNode -> RhsStorage UOpId -> RhsStorage UOpId -> Bool
eqRhsStorage nm (RhsStrided t1 l1) (RhsStrided t2 l2) = t1 == t2 && eqExtent nm l1 l2
eqRhsStorage _  (RhsBlockedN b1)   (RhsBlockedN b2)   = b1 == b2
eqRhsStorage _  _                  _                  = False

dominatingBound : (Integer -> Bool) -> SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                  Nat -> RegionId -> RegionId -> UOpId -> Bool
dominatingBound accepts nm rm rLim rootId useRgn uid = case SM.lookup uid nm of
  Nothing => fromMaybe False $ do
    root <- SM.lookup rootId rm
    (_, a) <- parameterAt root uid
    pure (a.argTy == TInt W64 Signed && rgnIsDescOf rm rLim useRgn rootId)
  Just nd =>
    nd.ty == TInt W64 Signed && rgnIsDescOf rm rLim useRgn nd.home
    && case nd.instr of
         InstConst (CBits W64 Signed raw) => accepts (interpBits W64 Signed raw)
         _                                => False

isDominatingExtent : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                     Nat -> RegionId -> RegionId -> UOpId -> Bool
isDominatingExtent = dominatingBound (>= 0)

isDominatingPosInt : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                     Nat -> RegionId -> RegionId -> UOpId -> Bool
isDominatingPosInt = dominatingBound (> 0)

domConstI64 : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
              Nat -> RegionId -> UOpId -> Maybe Integer
domConstI64 nm rm rLim useRgn uid = do
  nd <- SM.lookup uid nm
  guard (rgnIsDescOf rm rLim useRgn nd.home)
  case nd.instr of
    InstConst (CBits W64 Signed raw)   => Just (interpBits W64 Signed raw)
    InstConst (CBits W64 Unsigned raw) => Just (interpBits W64 Unsigned raw)
    _ => Nothing

flattenAdd4 : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
              Nat -> RegionId -> (UOpId -> Bool) -> Nat -> UOpId -> Maybe (List UOpId)
flattenAdd4 nm rm rLim useRgn stopPred depth u = do
  Just nd <- pure (SM.lookup u nm)
    | Nothing => do
        a <- argument rLim useRgn
        guard (a.argTy == TInt W64 Signed)
        Just [u]
  guard (nd.ty == TInt W64 Signed && rgnIsDescOf rm rLim useRgn nd.home)
  if stopPred u then Just [u] else case (nd.instr, nd.src) of
    (InstAlu AluAdd, [a, b]) => case depth of
      Z => Nothing
      S k => do
        la <- flattenAdd4 nm rm rLim useRgn stopPred k a
        lb <- flattenAdd4 nm rm rLim useRgn stopPred k b
        guard (length la + length lb <= 4)
        Just (la ++ lb)
    _ => Just [u]
  where
    argument : Nat -> RegionId -> Maybe BlockArg
    argument Z _ = Nothing
    argument (S n) r = do
      region <- SM.lookup r rm
      case parameterAt region u of
        Just (_, a) => Just a
        Nothing => region.parent >>= argument n

parseRowExprWith : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                   Nat -> RegionId -> RegionId -> (UOpId -> Bool) -> UOpId -> Maybe (Maybe UOpId)
parseRowExprWith nm rm rLim rootId useRgn isVar expr =
  if isVar expr then Just Nothing
    else do
    nd <- domI64 nm rm rLim useRgn expr
    (InstAlu AluAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
    if isVar a && isDominatingPosInt nm rm rLim rootId useRgn b then Just (Just b)
      else if isVar b && isDominatingPosInt nm rm rLim rootId useRgn a then Just (Just a)
      else Nothing

matchMulRowWith : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                  Nat -> RegionId -> RegionId -> (UOpId -> Bool) -> UOpId -> Maybe (Maybe UOpId, UOpId)
matchMulRowWith nm rm rLim rootId useRgn isRowVar termId = do
  nd <- domI64 nm rm rLim useRgn termId
  (InstAlu AluMul, [x, y]) <- pure (nd.instr, nd.src) | _ => Nothing
  tryPair x y <|> tryPair y x
  where
    tryPair : UOpId -> UOpId -> Maybe (Maybe UOpId, UOpId)
    tryPair rCand sCand = do
      rSh <- parseRowExprWith nm rm rLim rootId useRgn isRowVar rCand
      guard (isDominatingPosInt nm rm rLim rootId useRgn sCand)
      Just (rSh, sCand)

parseAffine2DWith : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                    Nat -> RegionId -> RegionId -> (UOpId -> Bool) -> (UOpId -> Bool) ->
                    UOpId -> Maybe Affine2D
parseAffine2DWith nm rm rLim rootId useRgn isRowVar isColVar ix = do
  terms <- flattenAdd4 nm rm rLim useRgn (\u => isRowVar u || isColVar u) 3 ix
  (rSh, strideId, remTerms) <- extractMul [] terms
  cSh <- matchCol remTerms
  Just (MkAffine2D rSh strideId cSh)
  where
    extractMul : List UOpId -> List UOpId -> Maybe (Maybe UOpId, UOpId, List UOpId)
    extractMul _ [] = Nothing
    extractMul revPref (t :: rest) = case matchMulRowWith nm rm rLim rootId useRgn isRowVar t of
      Just (rSh, sId) => Just (rSh, sId, reverse revPref ++ rest)
      Nothing         => extractMul (t :: revPref) rest

    matchCol : List UOpId -> Maybe (Maybe UOpId)
    matchCol [c] = guard (isColVar c) $> Nothing
    matchCol [c1, c2] =
      if isColVar c1 && isDominatingPosInt nm rm rLim rootId useRgn c2 then Just (Just c2)
        else if isColVar c2 && isDominatingPosInt nm rm rLim rootId useRgn c1 then Just (Just c1)
        else Nothing
    matchCol _ = Nothing

parseAffine2D : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                Nat -> RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> Maybe Affine2D
parseAffine2D nm rm rLim rootId useRgn rVar cVar =
  parseAffine2DWith nm rm rLim rootId useRgn (== rVar) (== cVar)

blockedShiftFor : Integer -> Maybe (Nat, Integer)
blockedShiftFor 32  = Just (32, 5)
blockedShiftFor 64  = Just (64, 6)
blockedShiftFor 128 = Just (128, 7)
blockedShiftFor _   = Nothing

blockedBnForMask : Integer -> Maybe Nat
blockedBnForMask 31  = Just 32
blockedBnForMask 63  = Just 64
blockedBnForMask 127 = Just 128
blockedBnForMask _   = Nothing

unwrapI64SignCast : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                    Nat -> RegionId -> UOpId -> Maybe UOpNode
unwrapI64SignCast nm rm rLim useRgn u = do
  nd <- domI64 nm rm rLim useRgn u
  case (nd.instr, nd.src) of
    (InstCast CastBitcast, [inner]) => domNode nm rm rLim useRgn (TInt W64 Unsigned) inner
    _ => pure nd

unwrapU64Operand : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                   Nat -> RegionId -> UOpId -> UOpId
unwrapU64Operand nm rm rLim useRgn u = case domNode nm rm rLim useRgn (TInt W64 Unsigned) u of
  Just nd => case (nd.instr, nd.src) of
    (InstCast CastBitcast, [orig]) => orig
    _ => u
  Nothing => u

||| Parse 64-bit signed tile-blocked RHS index (`bn` in `{32, 64, 128}`).
parseBlockedRhsIndex : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                       Nat -> RegionId -> RegionId ->
                       UOpId -> (UOpId -> Bool) -> Maybe (UOpId, UOpId, Nat) ->
                       UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
parseBlockedRhsIndex nm rm rLim rootId useRgn kVar isNVar chunkHint kExt ix = do
  terms <- flattenAdd4 nm rm rLim useRgn (\u => u == kVar || isNVar u) 3 ix
  case terms of
    [t0, t1, t2] => tryTriple t0 t1 t2 <|> tryTriple t1 t0 t2 <|> tryTriple t2 t0 t1
    [t0, t1]     => tryFactored t0 t1 <|> tryFactored t1 t0
    _            => Nothing
  where
    unwrapMulByBn : Nat -> UOpId -> Maybe UOpId
    unwrapMulByBn bnVal termId = do
      nd <- domI64 nm rm rLim useRgn termId
      let bnI : Integer = cast bnVal
      case (nd.instr, nd.src) of
        (InstAlu AluMul, [a, b]) =>
          if domConstI64 nm rm rLim useRgn b == Just bnI then Just a
            else if domConstI64 nm rm rLim useRgn a == Just bnI then Just b
            else Nothing
        (InstAlu AluShlS, [a, b]) => do
          (_, shVal) <- blockedShiftFor bnI
          guard (domConstI64 nm rm rLim useRgn b == Just shVal)
          Just a
        _ => Nothing

    matchRem : UOpId -> Maybe (Nat, Maybe UOpId)
    matchRem termId = do
      nd <- unwrapI64SignCast nm rm rLim useRgn termId
      let rowOf = \x => parseRowExprWith nm rm rLim rootId useRgn isNVar x
          uRowOf = \x => rowOf (unwrapU64Operand nm rm rLim useRgn x)
      case (nd.instr, nd.src) of
        (InstAlu AluAnd, [a, b]) =>
          (do bn <- domConstI64 nm rm rLim useRgn b >>= blockedBnForMask; (bn,) <$> uRowOf a)
            <|> (do bn <- domConstI64 nm rm rLim useRgn a >>= blockedBnForMask; (bn,) <$> uRowOf b)
        (InstAlu AluEuclidMod, [a, b]) => do
          (bn, _) <- domConstI64 nm rm rLim useRgn b >>= blockedShiftFor
          (bn,) <$> rowOf a
        (InstAlu AluURem, [a, b]) => do
          (bn, _) <- domConstI64 nm rm rLim useRgn b >>= blockedShiftFor
          (bn,) <$> uRowOf a
        _ => Nothing

    matchKTimesBn : Nat -> UOpId -> Maybe ()
    matchKTimesBn bnVal termId = unwrapMulByBn bnVal termId >>= (\a => guard (a == kVar))

    matchStrideKbn : Nat -> UOpId -> Bool
    matchStrideKbn bnVal sId =
      let bnI : Integer = cast bnVal
          staticOk = case (domConstI64 nm rm rLim useRgn sId, constI64InMap nm kExt) of
            (Just sV, Just kV) => kV > 0 && sV == kV * bnI
            _ => False
      in staticOk || maybe False (eqExtent nm kExt) (unwrapMulByBn bnVal sId)

    matchTile : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchTile bnVal tileId = do
      let bnI : Integer = cast bnVal
      (_, shVal) <- blockedShiftFor bnI
      nd <- unwrapI64SignCast nm rm rLim useRgn tileId
      let rowOf = \x => parseRowExprWith nm rm rLim rootId useRgn isNVar x
          uRowOf = \x => rowOf (unwrapU64Operand nm rm rLim useRgn x)
      case (nd.instr, nd.src) of
        (InstAlu AluShrS, [a, b])      => guard (domConstI64 nm rm rLim useRgn b == Just shVal) *> rowOf a
        (InstAlu AluShrU, [a, b])      => guard (domConstI64 nm rm rLim useRgn b == Just shVal) *> uRowOf a
        (InstAlu AluEuclidDiv, [a, b]) => guard (domConstI64 nm rm rLim useRgn b == Just bnI) *> rowOf a
        (InstAlu AluUDiv, [a, b])      => guard (domConstI64 nm rm rLim useRgn b == Just bnI) *> uRowOf a
        _ => Nothing

    matchTileTimesK : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchTileTimesK bnVal termId = do
      nd <- domI64 nm rm rLim useRgn termId
      (InstAlu AluMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      (do tSh <- matchTile bnVal a; guard (eqExtent nm b kExt); pure tSh)
        <|> (do tSh <- matchTile bnVal b; guard (eqExtent nm a kExt); pure tSh)

    isChTimesK : UOpId -> UOpId -> Bool
    isChTimesK chVar u = fromMaybe False $ do
      un <- domI64 nm rm rLim useRgn u
      (InstAlu AluMul, [x, y]) <- pure (un.instr, un.src) | _ => Nothing
      pure ((x == chVar && eqExtent nm y kExt) || (y == chVar && eqExtent nm x kExt))

    matchTileMul : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchTileMul bnVal termId =
      (unwrapMulByBn bnVal termId >>= matchTileTimesK bnVal) <|> do
        nd <- domI64 nm rm rLim useRgn termId
        (InstAlu AluMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
        (do tSh <- matchTile bnVal a; guard (matchStrideKbn bnVal b); pure tSh)
          <|> (do tSh <- matchTile bnVal b; guard (matchStrideKbn bnVal a); pure tSh)

    matchChunkTileMul : UOpId -> Nat -> UOpId -> Maybe ()
    matchChunkTileMul chVar bnVal termId =
      (unwrapMulByBn bnVal termId >>= (\a => guard (isChTimesK chVar a))) <|> do
        nd <- domI64 nm rm rLim useRgn termId
        (InstAlu AluMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
        guard ((a == chVar && matchStrideKbn bnVal b) || (b == chVar && matchStrideKbn bnVal a))

    matchFactoredInner : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchFactoredInner bnVal innerId = do
      nd <- domI64 nm rm rLim useRgn innerId
      (InstAlu AluAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      (guard (a == kVar) *> matchTileTimesK bnVal b)
        <|> (guard (b == kVar) *> matchTileTimesK bnVal a)

    matchFactoredChunkInner : UOpId -> UOpId -> Maybe ()
    matchFactoredChunkInner chVar innerId = do
      nd <- domI64 nm rm rLim useRgn innerId
      (InstAlu AluAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      guard ((a == kVar && isChTimesK chVar b) || (b == kVar && isChTimesK chVar a))

    tryTriple : UOpId -> UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
    tryTriple remTerm uTerm vTerm =
      (do (bnVal, remSh) <- matchRem remTerm
          tSh <- (matchKTimesBn bnVal uTerm *> matchTileMul bnVal vTerm)
                   <|> (matchKTimesBn bnVal vTerm *> matchTileMul bnVal uTerm)
          guard (eqOptExtent nm remSh tSh)
          pure (bnVal, remSh))
        <|> (case chunkHint of
               Just (chVar, cVar, bnVal) => do
                 guard (remTerm == cVar)
                 (matchKTimesBn bnVal uTerm *> matchChunkTileMul chVar bnVal vTerm)
                   <|> (matchKTimesBn bnVal vTerm *> matchChunkTileMul chVar bnVal uTerm)
                 pure (bnVal, Nothing)
               Nothing => Nothing)

    tryFactored : UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
    tryFactored remTerm blkTerm =
      (do (bnVal, remSh) <- matchRem remTerm
          tSh <- unwrapMulByBn bnVal blkTerm >>= matchFactoredInner bnVal
          guard (eqOptExtent nm remSh tSh)
          pure (bnVal, remSh))
        <|> (case chunkHint of
               Just (chVar, cVar, bnVal) => do
                 guard (remTerm == cVar)
                 unwrapMulByBn bnVal blkTerm >>= matchFactoredChunkInner chVar
                 pure (bnVal, Nothing)
               Nothing => Nothing)

public export
data OutputIndex = PitchedIndex (Maybe UOpId) UOpId (Maybe UOpId) | InterleavedIndex Nat

export
outputIndex : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
              Nat -> RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe OutputIndex
outputIndex nm rm lim root body i j cols ix =
  (do aff <- parseAffine2D nm rm lim root body i j ix
      pure (PitchedIndex aff.rowShift aff.strideId aff.colShift))
    <|> (do (b, Nothing) <- parseBlockedRhsIndex nm rm lim root body j (== i) Nothing cols ix | _ => Nothing
            pure (InterleavedIndex b))

f32ZeroBits, f32HalfBits, f32OneBits, f32TwoBits, f32NegTwoBits, f32NegInfBits, f32GeluCoeffBits, f32Sqrt2OverPiBits : Bits32
f32ZeroBits        = 0x00000000
f32HalfBits        = 0x3F000000
f32OneBits         = 0x3F800000
f32TwoBits         = 0x40000000
f32NegTwoBits      = 0xC0000000
f32NegInfBits      = 0xFF800000
f32GeluCoeffBits   = 0x3D372713
f32Sqrt2OverPiBits = 0x3F4C422A

int32MaxVal : Integer
int32MaxVal = 2147483647

constF32Bits : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
               Nat -> RegionId -> UOpId -> Maybe Bits32
constF32Bits nm rm rLim useRgn u = do
  nd <- domNode nm rm rLim useRgn TF32 u
  case (nd.instr, nd.src) of
    (InstCast CastNumNarrow, [c64Id]) => do
      c64 <- domNode nm rm rLim useRgn TF64 c64Id
      InstConst (CF64 b) <- pure c64.instr | _ => Nothing
      Just (f64BitsToF32Bits b)
    (InstCast CastBitcast, [c32Id]) => do
      c32 <- SM.lookup c32Id nm
      guard (rgnIsDescOf rm rLim useRgn c32.home)
      InstConst (CBits W32 _ raw) <- pure c32.instr | _ => Nothing
      Just (cast {to = Bits32} (maskBits W32 raw))
    _ => Nothing

data SignPolarity = PolNonNeg | PolNeg

Eq SignPolarity where
  PolNonNeg == PolNonNeg = True
  PolNeg    == PolNeg    = True
  _         == _         = False

matchOverflowSafeTanh : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                        Nat -> RegionId -> UOpId -> Maybe UOpId
matchOverflowSafeTanh nm rm rLim useRgn thId = do
  thNd <- f32Dom thId
  (InstWhere, [condTh, thT, thF]) <- pure (thNd.instr, thNd.src) | _ => Nothing
  (tId, thPol) <- if isFNegOf thF thT then Just (thT, PolNonNeg)
                  else if isFNegOf thT thF then Just (thF, PolNeg) else Nothing
  tNd <- f32Dom tId
  (InstAlu AluFDiv, [numId, denId]) <- pure (tNd.instr, tNd.src) | _ => Nothing
  numNd <- f32Dom numId
  (InstAlu AluFSub, [oneN, eId]) <- pure (numNd.instr, numNd.src) | _ => Nothing
  guard (hasConst f32OneBits oneN)
  denNd <- f32Dom denId
  (InstAlu AluFAdd, [d1, d2]) <- pure (denNd.instr, denNd.src) | _ => Nothing
  guard ((hasConst f32OneBits d1 && d2 == eId) || (hasConst f32OneBits d2 && d1 == eId))
  eNd <- f32Dom eId
  (InstAlu AluExp, [aId]) <- pure (eNd.instr, eNd.src) | _ => Nothing
  (uId, condA, aPol) <- matchNegTwoAbs aId
  guard (matchSignCond condTh uId == Just thPol && matchSignCond condA uId == Just aPol)
  pure uId
  where
    f32Dom : UOpId -> Maybe UOpNode
    f32Dom = domNode nm rm rLim useRgn TF32

    hasConst : Bits32 -> UOpId -> Bool
    hasConst target u = constF32Bits nm rm rLim useRgn u == Just target

    isFNegOf : UOpId -> UOpId -> Bool
    isFNegOf negId posId = maybe False (\nd => nd.instr == InstAlu AluFNeg && nd.src == [posId]) (f32Dom negId)

    matchSignCond : UOpId -> UOpId -> Maybe SignPolarity
    matchSignCond condId xId = do
      nd <- domNode nm rm rLim useRgn TBool condId
      case (nd.instr, nd.src) of
        (InstAlu AluFLe, [a, b]) =>
          if hasConst f32ZeroBits a && b == xId then Just PolNonNeg
            else if a == xId && hasConst f32ZeroBits b then Just PolNeg else Nothing
        (InstAlu AluFLt, [a, b]) =>
          if hasConst f32ZeroBits a && b == xId then Just PolNonNeg
            else if a == xId && hasConst f32ZeroBits b then Just PolNeg else Nothing
        _ => Nothing

    matchTwoX : UOpId -> Maybe UOpId
    matchTwoX u = do
      nd <- f32Dom u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      if hasConst f32TwoBits a then Just b else if hasConst f32TwoBits b then Just a else Nothing

    matchNegTwoX : UOpId -> Maybe UOpId
    matchNegTwoX u = do
      nd <- f32Dom u
      case (nd.instr, nd.src) of
        (InstAlu AluFNeg, [posId]) => matchTwoX posId
        (InstAlu AluFMul, [a, b]) =>
          if hasConst f32NegTwoBits a then Just b
            else if hasConst f32NegTwoBits b then Just a
            else if hasConst f32TwoBits a then f32Dom b >>= (\bn => case (bn.instr, bn.src) of (InstAlu AluFNeg, [o]) => Just o; _ => Nothing)
            else if hasConst f32TwoBits b then f32Dom a >>= (\an => case (an.instr, an.src) of (InstAlu AluFNeg, [o]) => Just o; _ => Nothing)
            else Nothing
        _ => Nothing

    matchNegTwoAbs : UOpId -> Maybe (UOpId, UOpId, SignPolarity)
    matchNegTwoAbs aId =
      (do aNd <- f32Dom aId
          (InstWhere, [cA, aT, aF]) <- pure (aNd.instr, aNd.src) | _ => Nothing
          (do u1 <- matchNegTwoX aT; u2 <- matchTwoX aF; guard (u1 == u2); pure (u1, cA, PolNonNeg))
            <|> (do u1 <- matchTwoX aT; u2 <- matchNegTwoX aF; guard (u1 == u2); pure (u1, cA, PolNeg)))
        <|> (do absId <- matchNegTwoX aId
                absNd <- f32Dom absId
                (InstWhere, [cA, aT, aF]) <- pure (absNd.instr, absNd.src) | _ => Nothing
                if isFNegOf aF aT then Just (aT, cA, PolNonNeg)
                  else if isFNegOf aT aF then Just (aF, cA, PolNeg) else Nothing)

||| Structurally verify exact unfused FP32 GeGLU-tanh DAG rooted at `coreValId`.
||| Rejects `AluFma` because Metal/PTX GeGLU emits unfused `mul + add` under `contract(off)`.
matchGeGluTanhDag : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                    Nat -> RegionId -> UOpId -> UOpId -> UOpId -> Either ContractionReject ()
matchGeGluTanhDag nm rm rLim rnId gateId upId coreValId =
  maybe (Left (RejectUnsupportedEpilogue "paired reductions must feed exact unfused overflow-safe FP32 GeGLU-tanh DAG"))
        Right matchAll
  where
    f32Node : UOpId -> Maybe UOpNode
    f32Node u = SM.lookup u nm >>= (\nd => guard (nd.home == rnId && nd.ty == TF32) $> nd)

    hasConst : Bits32 -> UOpId -> Bool
    hasConst target u = constF32Bits nm rm rLim rnId u == Just target

    tryBoth : (UOpId -> UOpId -> Maybe a) -> UOpId -> UOpId -> Maybe a
    tryBoth f a b = f a b <|> f b a

    matchBin : AluOp -> (UOpId -> UOpId -> Bool) -> UOpId -> Bool
    matchBin op p u = fromMaybe False $ do
      nd <- f32Node u
      (InstAlu op', [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      pure (op' == op && (p a b || p b a))

    isGateSq : UOpId -> Bool
    isGateSq = matchBin AluFMul (\a, b => a == gateId && b == gateId)

    isGateCube : UOpId -> Bool
    isGateCube = matchBin AluFMul (\a, b => a == gateId && isGateSq b)

    isCoeffCube : UOpId -> Bool
    isCoeffCube = matchBin AluFMul (\a, b => hasConst f32GeluCoeffBits a && isGateCube b)

    isInnerCubic : UOpId -> Bool
    isInnerCubic = matchBin AluFAdd (\a, b => a == gateId && isCoeffCube b)

    isScaledZ : UOpId -> Bool
    isScaledZ = matchBin AluFMul (\a, b => hasConst f32Sqrt2OverPiBits a && isInnerCubic b)

    isHalfGate : UOpId -> Bool
    isHalfGate = matchBin AluFMul (\a, b => hasConst f32HalfBits a && b == gateId)

    matchOnePlusTanh : UOpId -> Maybe ()
    matchOnePlusTanh u = do
      nd <- f32Node u
      (InstAlu AluFAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      thId <- if hasConst f32OneBits a then Just b else if hasConst f32OneBits b then Just a else Nothing
      zId <- matchOverflowSafeTanh nm rm rLim rnId thId
      guard (isScaledZ zId)

    matchGateTimesOnePlusTanh : UOpId -> Maybe ()
    matchGateTimesOnePlusTanh u = do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      tryBoth (\g, o => guard (g == gateId) *> matchOnePlusTanh o) a b

    matchGeluG : UOpId -> Maybe ()
    matchGeluG u = do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      tryBoth (\h, o => guard (isHalfGate h) *> matchOnePlusTanh o) a b
        <|> tryBoth (\c, go => guard (hasConst f32HalfBits c) *> matchGateTimesOnePlusTanh go) a b

    matchAll : Maybe ()
    matchAll = do
      topNd <- f32Node coreValId
      (InstAlu AluFMul, [a, b]) <- pure (topNd.instr, topNd.src) | _ => Nothing
      tryBoth (\geluId, uId => guard (uId == upId) *> matchGeluG geluId) a b

meetFpContract : FpContract -> FpContract -> FpContract
meetFpContract a b = MkFpContract
  (a.allowFma && b.allowFma) (a.allowReassoc && b.allowReassoc)
  (a.allowScaleFactor && b.allowScaleFactor) (a.allowApproxMath && b.allowApproxMath)
  (a.allowAccWiden && b.allowAccWiden)

record VerifiedProdBody where
  constructor MkVerifiedProdBody
  redId      : UOpId
  seedBits   : Bits32
  rk         : RegionNode
  kExt       : UOpId
  accTy      : Ty
  inTy       : Ty
  inRounding : MmaInputRounding
  fpContract : FpContract
  lhsSlot    : Nat
  lhsAff     : Affine2D
  rhsSlot    : Nat
  rhsStorage : RhsStorage UOpId
  rhsNShift  : Maybe UOpId
  rhsRead    : ColumnRead

productDesc : UOpId -> UOpId -> VerifiedProdBody -> Maybe Nat -> Nat -> UOpId -> Ty ->
              ContractionForm -> FpContract -> ContractionDesc
productDesc m n b off slot pitch out form fp =
  MkContractionDesc m n b.kExt b.lhsAff.strideId pitch b.rhsStorage off
    b.lhsSlot b.rhsSlot slot b.inTy out b.accTy b.inRounding form fp

record ChunkReduceHdr where
  constructor MkChunkReduceHdr
  redNd      : UOpNode
  bodyRgn    : RegionNode
  colP       : UOpId
  chunkExt   : UOpId
  retValId   : UOpId
  fpContract : FpContract

record ParsedValid where
  constructor MkParsedValid
  colId    : UOpId
  vExt     : UOpId
  maskSlot : Maybe (Nat, ColumnRead)
  maskLdId : Maybe UOpId

record ParsedLogit where
  constructor MkParsedLogit
  prod        : VerifiedProdBody
  vExt        : UOpId
  invTempSlot : Nat
  softcapSlot : Nat
  maskSlot    : Maybe (Nat, ColumnRead)

zeroInit : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
           Nat -> RegionId -> UOpNode -> Bool
zeroInit nm rm rLim useRgn z =
  rgnIsDescOf rm rLim useRgn z.home
  && case (z.instr, z.src) of
       (InstConst (CBits w s 0), []) => z.ty == TInt w s
       (InstConst (CF64 0), [])      => z.ty == TF64
       (InstCast CastNumNarrow, [u]) =>
         maybe False (\c => isFloatTy z.ty && c.ty == TF64 && c.instr == InstConst (CF64 0)
                            && rgnIsDescOf rm rLim useRgn c.home) (SM.lookup u nm)
       (InstCast CastBitcast, [u]) =>
         maybe False (\c => rgnIsDescOf rm rLim useRgn c.home && case (z.ty, c.instr) of
           (TF64,  InstConst (CBits W64 _ raw)) => maskBits W64 raw == 0
           (TF32,  InstConst (CBits W32 _ raw)) => maskBits W32 raw == 0
           (TF16,  InstConst (CBits W16 _ raw)) => maskBits W16 raw == 0
           (TBF16, InstConst (CBits W16 _ raw)) => maskBits W16 raw == 0
           _ => False) (SM.lookup u nm)
       _ => False

public export
parseSeededContraction : FnGraph -> Either ContractionReject (ContractionDesc, Bits32)
parseSeededContraction fg =
  let nm   = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
      rm   = foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions
      rLim = S (length fg.regions)
  in if fg.retTy /= TUnit || any (not . null . decls) fg.regions then Left RejectNoContractionNest
     else parseBody nm rm rLim
  where
    bufferSlot : RegionNode -> Maybe OwnershipMode -> Ty -> UOpId -> Maybe Nat
    bufferSlot root mode el uid = do
      (slot, p) <- parameterAt root uid
      guard (maybe True (== p.argMode) mode && (p.argTy == TLArray 1 el || p.argTy == TArray 1 el))
      pure slot

    scalarParamSlot : RegionNode -> OwnershipMode -> Ty -> UOpId -> Maybe Nat
    scalarParamSlot root reqMode reqTy uid = do
      (slot, p) <- parameterAt root uid
      guard (argSpec p == (reqTy, reqMode))
      pure slot

    productLoad : SM.SortedMap UOpId UOpNode -> RegionId -> Ty -> UOpId -> Maybe (UOpNode, MmaInputRounding)
    productLoad nm kr accTy uid = do
      v <- SM.lookup uid nm
      guard (v.home == kr && v.ty == accTy)
      (ld, rnd) <- case (v.instr, v.src) of
        (InstCast CastNumWiden, [u]) => do
          guard (v.ty == TF32)
          mid <- SM.lookup u nm
          guard (mid.home == kr)
          case (mid.ty, mid.instr, mid.src) of
            (TF16, InstCast CastNumNarrow, [wId]) => do
              wNd <- SM.lookup wId nm
              guard (wNd.home == kr && wNd.ty == TF32)
              (InstCast CastNumWiden, [rawId]) <- pure (wNd.instr, wNd.src) | _ => Nothing
              raw <- SM.lookup rawId nm
              guard (raw.ty == TBF16)
              pure (raw, InputViaF16)
            (TF16, _, _)  => pure (mid, InputExact)
            (TBF16, _, _) => pure (mid, InputExact)
            _ => Nothing
        _ => Just (v, InputExact)
      guard (ld.instr == InstLoad && ld.home == kr)
      pure (ld, rnd)

    checkStaticGe : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> Bool
    checkStaticGe nm sId mId = case (constI64InMap nm sId, constI64InMap nm mId) of
      (Just sV, Just mV) => sV >= mV
      _ => True

    checkStaticSumGe : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> UOpId -> Bool
    checkStaticSumGe nm sId aId bId = case (constI64InMap nm sId, constI64InMap nm aId, constI64InMap nm bId) of
      (Just sV, Just aV, Just bV) => sV >= aV + bV
      _ => True

    unaccountedLoadErr : UOpNode -> ContractionReject
    unaccountedLoadErr ld = case lookupRegion fg.root fg.regions >>= (\r => head' ld.src >>= rootSlot r) of
      Just sl => RejectUnaccountedLoad sl
      Nothing => RejectUnsupportedEpilogue ("unaccounted load v" ++ show ld.nodeId)

    verifyProdBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                     RegionNode -> RegionNode -> UOpId -> (RegionId -> UOpId -> Maybe ColumnRead) ->
                     Maybe (UOpId, UOpId, Nat) -> UOpId -> Either ContractionReject VerifiedProdBody
    verifyProdBody nm rm rLim root rn mp isColVarAt chunkHint redId = do
      let Just red = SM.lookup redId nm | Nothing => Left RejectNoContractionNest
      let Just step = viewReduction red | Nothing => Left RejectNoContractionNest
      let AcAdd = step.combiner | _ => Left RejectNoContractionNest
      let (kr, kExt, initId) = (step.bodyId, step.extent, step.seed)
      when (red.home /= rn.rgnId || not (isDominatingExtent nm rm rLim root.rgnId rn.rgnId kExt))
           (Left RejectNoContractionNest)
      let Just seed = SM.lookup initId nm | Nothing => Left RejectNoContractionNest
      let bits = if red.ty == TF32 then constF32Bits nm rm rLim rn.rgnId initId
                 else if seed.ty == red.ty && zeroInit nm rm rLim rn.rgnId seed then Just 0
                 else Nothing
      let Just seedBits = bits | Nothing => Left (RejectUnsupportedEpilogue "reduction requires +0 or a constant F32 seed")
      let Just rk = SM.lookup kr rm | Nothing => Left RejectNoContractionNest
      let Just kp = singleInduction rk | Nothing => Left RejectNoContractionNest
      when (rk.parent /= Just rn.rgnId || rk.kind /= RgnReduceBody) (Left RejectNoContractionNest)
      let Just ret = SM.lookup rk.term nm | Nothing => Left RejectNoContractionNest
      let [pid] = ret.src | _ => Left RejectNoReductionMul
      when (ret.home /= kr || ret.instr /= InstReturn) (Left RejectNoContractionNest)
      let Just prod = SM.lookup pid nm | Nothing => Left RejectNoReductionMul
      let mulOp = if isFloatTy red.ty then AluFMul else AluMul
      let [aValId, bValId] = prod.src | _ => Left RejectNoReductionMul
      when (prod.home /= kr || prod.ty /= red.ty || prod.instr /= InstAlu mulOp) (Left RejectNoReductionMul)
      let Just (ld1, rnd1) = productLoad nm kr red.ty aValId | Nothing => Left (RejectMissingOperand "lhs")
      let Just (ld2, rnd2) = productLoad nm kr red.ty bValId | Nothing => Left (RejectMissingOperand "rhs")
      when (ld1.nodeId == ld2.nodeId || ld1.ty /= ld2.ty || rnd1 /= rnd2)
           (Left (RejectMissingOperand "distinct homogeneous operand loads"))
      when (rk.stmts /= [ld1.nodeId, ld2.nodeId] && rk.stmts /= [ld2.nodeId, ld1.nodeId]) $
        case find (\sid => sid /= ld1.nodeId && sid /= ld2.nodeId) rk.stmts >>= (\sid => SM.lookup sid nm) of
          Just extra => Left (if extra.op == OpLoad || extra.op == OpArrayIndex then unaccountedLoadErr extra
                              else RejectUnsupportedEpilogue ("extra statement " ++ opName extra.op ++ " in reduction body"))
          Nothing => Left (RejectUnsupportedEpilogue "reduction body statement spine mismatch")
      let matchLhs : UOpNode -> Maybe (Nat, Affine2D)
          matchLhs ld = do
            [bufId, ixId] <- pure ld.src | _ => Nothing
            sl <- bufferSlot root Nothing ld.ty bufId
            aff <- parseAffine2D nm rm rLim root.rgnId kr mp kp ixId
            guard (isNothing aff.colShift)
            pure (sl, aff)
          matchColumn : UOpNode -> ColumnRead -> Maybe (Nat, RhsStorage UOpId, Maybe UOpId)
          matchColumn ld domain = do
            [bufId, ixId] <- pure ld.src | _ => Nothing
            sl <- bufferSlot root Nothing ld.ty bufId
            let isColVar = \u => isColVarAt kr u == Just domain
                split = if domain == WholeChunks then chunkHint else Nothing
            (do aff <- parseAffine2DWith nm rm rLim root.rgnId kr (== kp) isColVar ixId
                guard (isNothing aff.rowShift)
                pure (sl, RhsStrided False aff.strideId, aff.colShift))
              <|> (do aff <- parseAffine2DWith nm rm rLim root.rgnId kr isColVar (== kp) ixId
                      guard (isNothing aff.colShift)
                      pure (sl, RhsStrided True aff.strideId, aff.rowShift))
              <|> (do (bnVal, blkShift) <- parseBlockedRhsIndex nm rm rLim root.rgnId kr kp isColVar split kExt ixId
                      pure (sl, RhsBlockedN bnVal, blkShift))
          matchRhs = \ld => map (LogicalColumns,) (matchColumn ld LogicalColumns) <|> map (WholeChunks,) (matchColumn ld WholeChunks)
          matched = (do l <- matchLhs ld1; r <- matchRhs ld2; pure (l, r))
                      <|> (do l <- matchLhs ld2; r <- matchRhs ld1; pure (l, r))
      let Just ((lhsSlot, lhsAff), (rhsRead, rhsSlot, rhsStor, rhsNShift)) = matched
            | Nothing => Left (RejectMissingOperand "lhs/rhs affine or blocked index")
      when (lhsSlot == rhsSlot) (Left (RejectMissingOperand "distinct lhs/rhs buffers"))
      Right (MkVerifiedProdBody redId seedBits rk kExt step.accTy ld1.ty rnd1
             (foldArithmetic step.permission) lhsSlot lhsAff rhsSlot rhsStor rhsNShift rhsRead)

    hasDupRgn : List RegionId -> Bool
    hasDupRgn = go SS.empty
      where
        go : SS.SortedSet RegionId -> List RegionId -> Bool
        go _ [] = False
        go seen (r :: rs) = SS.contains r seen || go (SS.insert r seen) rs

    checkRegionAndNodeClosure : RegionNode -> RegionNode -> RegionNode -> List RegionNode -> Either ContractionReject ()
    checkRegionAndNodeClosure root rm rn rks =
      let expIds = root.rgnId :: rm.rgnId :: rn.rgnId :: map (.rgnId) rks
          expSet = foldl (flip SS.insert) SS.empty expIds
          actSet = foldl (\s, r => SS.insert r.rgnId s) SS.empty fg.regions
          accIds = root.stmts ++ rm.stmts ++ rn.stmts ++ concatMap (.stmts) rks
                   ++ (root.term :: rm.term :: rn.term :: map (.term) rks)
          accSet = foldl (flip SS.insert) SS.empty accIds
      in if hasDupRgn expIds || length fg.regions /= length expIds
            || not (all (\r => SS.contains r.rgnId expSet) fg.regions)
            || not (all (\eid => SS.contains eid actSet) expIds)
           then Left (RejectUnsupportedEpilogue "unexpected region structure in contraction graph")
           else checkNodes expSet accSet fg.nodes
      where
        isTracked : Op -> Bool
        isTracked op = opRole op /= RolePure || op == OpArrayIndex || op == OpArrayView || op == OpField || op == OpTag

        checkNodes : SS.SortedSet RegionId -> SS.SortedSet UOpId -> List UOpNode -> Either ContractionReject ()
        checkNodes _ _ [] = Right ()
        checkNodes expSet accSet (nd :: rest) =
          if not (SS.contains nd.home expSet) then
            Left (RejectUnsupportedEpilogue ("node v" ++ show nd.nodeId ++ " outside contraction regions"))
          else if isTracked nd.op && not (SS.contains nd.nodeId accSet) then
            Left (if nd.op == OpLoad || nd.op == OpArrayIndex then unaccountedLoadErr nd
                  else RejectUnsupportedEpilogue ("unaccounted non-pure op " ++ opName nd.op ++ " at v" ++ show nd.nodeId))
          else checkNodes expSet accSet rest

    parseRangeChild : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                      RegionId -> RegionNode -> Either ContractionReject (UOpId, RegionNode, UOpId)
    parseRangeChild nm rm rLim rootId parent = do
      let [rid] = parent.stmts | _ => Left RejectNoContractionNest
      let Just rNd = SM.lookup rid nm | Nothing => Left RejectNoContractionNest
      let InstRange ax bodyId = rNd.instr | _ => Left RejectNoContractionNest
      let [ext] = rNd.src | _ => Left RejectNoContractionNest
      when (rNd.home /= parent.rgnId || (ax /= AxisLoop && ax /= AxisGlobal)
            || not (isDominatingExtent nm rm rLim rootId parent.rgnId ext))
           (Left RejectNoContractionNest)
      let Just child = SM.lookup bodyId rm | Nothing => Left RejectNoContractionNest
      let Just iv = singleInduction child | Nothing => Left RejectNoContractionNest
      when (child.parent /= Just parent.rgnId || child.kind /= RgnRangeBody || not (unitReturn nm child))
           (Left RejectNoContractionNest)
      Right (ext, child, iv)

    unwrapSingleStore : SM.SortedMap UOpId UOpNode -> RegionId -> UOpId -> Ty -> UOpId -> Either ContractionReject Ty
    unwrapSingleStore nm rnId coreValId coreTy stValId =
      if stValId == coreValId then Right coreTy
        else case SM.lookup stValId nm of
        Just nd =>
          if nd.home == rnId && nd.instr == InstCast CastNumNarrow && nd.src == [coreValId]
             && coreTy == TF32 && (nd.ty == TF16 || nd.ty == TBF16)
            then Right nd.ty
            else Left (RejectUnsupportedEpilogue "expected direct store or TF32->TF16/TBF16 narrowing cast")
        Nothing => Left RejectNoOutputStore

    unwrapGeGluStore : SM.SortedMap UOpId UOpNode -> RegionId -> UOpId -> Either ContractionReject (UOpId, Ty)
    unwrapGeGluStore nm rnId stValId = case SM.lookup stValId nm of
      Nothing => Left RejectNoOutputStore
      Just nd =>
        if nd.ty == TF32 then Right (stValId, TF32)
          else if nd.home == rnId && nd.instr == InstCast CastNumNarrow && (nd.ty == TF16 || nd.ty == TBF16) then
          case nd.src of
            [innerCore] => Right (innerCore, nd.ty)
            _           => Left (RejectUnsupportedEpilogue "malformed output narrowing cast")
          else Left (RejectUnsupportedEpilogue "expected FP32 GeGLU store or TF32->TF16/TBF16 narrowing cast")

    resolveRowOff : RegionNode -> Maybe UOpId -> Maybe UOpId -> Either ContractionReject (Maybe Nat)
    resolveRowOff _ Nothing Nothing = Right Nothing
    resolveRowOff root (Just u) (Just v) =
      if u /= v then Left (RejectMissingOperand "mismatched row offset between lhs and output")
        else maybe (Left (RejectMissingOperand "non-param row offset")) (Right . Just) (rootSlot root u)
    resolveRowOff _ _ _ = Left (RejectMissingOperand "mismatched row offset between lhs and output")

    isConstBoolDom : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> Bool -> UOpId -> Bool
    isConstBoolDom nm rm rLim useRgn target u =
      maybe False (\nd => nd.instr == InstConst (CBool target)) (domNode nm rm rLim useRgn TBool u)

    constI32Dom : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> UOpId -> Maybe Integer
    constI32Dom nm rm rLim useRgn u = do
      nd <- domNode nm rm rLim useRgn (TInt W32 Signed) u
      InstConst (CBits W32 Signed raw) <- pure nd.instr | _ => Nothing
      Just (interpBits W32 Signed raw)

    isZeroIntDom : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> Ty -> UOpId -> Bool
    isZeroIntDom nm rm rLim useRgn reqTy u = fromMaybe False $ do
      nd <- domNode nm rm rLim useRgn reqTy u
      case (reqTy, nd.instr) of
        (TInt w s, InstConst (CBits cw cs raw)) => pure (w == cw && s == cs && maskBits cw raw == 0)
        _ => pure False

    dedupUOpIds : List UOpId -> List UOpId
    dedupUOpIds = go SS.empty []
      where
        go : SS.SortedSet UOpId -> List UOpId -> List UOpId -> List UOpId
        go _ acc [] = reverse acc
        go seen acc (x :: xs) = if SS.contains x seen then go seen acc xs else go (SS.insert x seen) (x :: acc) xs

    flattenBoolAnd : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> Nat -> UOpId -> List UOpId
    flattenBoolAnd _  _  _    _      Z       u = [u]
    flattenBoolAnd nm rm rLim useRgn (S lim) u = case domNode nm rm rLim useRgn TBool u of
      Just nd => case (nd.instr, nd.src) of
        (InstWhere, [a, b, f]) =>
          if isConstBoolDom nm rm rLim useRgn False f
            then flattenBoolAnd nm rm rLim useRgn lim a ++ flattenBoolAnd nm rm rLim useRgn lim b
            else [u]
        _ => [u]
      Nothing => [u]

    unwrapWhereChain : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> (UOpId -> Bool) -> Nat -> UOpId -> (List UOpId, UOpId)
    unwrapWhereChain _  _  _    _      _    Z       u = ([], u)
    unwrapWhereChain nm rm rLim useRgn isFb (S lim) u = case SM.lookup u nm of
      Just nd => if rgnIsDescOf rm rLim useRgn nd.home then case (nd.instr, nd.src) of
          (InstWhere, [c, tVal, fVal]) =>
            if isFb fVal then let (cs, core) = unwrapWhereChain nm rm rLim useRgn isFb lim tVal in (c :: cs, core)
              else ([], u)
          _ => ([], u)
        else ([], u)
      Nothing => ([], u)

    isExactChunkCol : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                      RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Bool
    isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC u =
      maybe False (\aff => isNothing aff.rowShift && isNothing aff.colShift && eqExtent nm aff.strideId cChunkCols)
            (parseAffine2D nm rm rLim rootId useRgn pChunk pC u)

    matchInBounds : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                    RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe (UOpId, UOpId)
    matchInBounds nm rm rLim rootId useRgn pChunk cChunkCols pC condId = do
      nd <- domNode nm rm rLim useRgn TBool condId
      (InstAlu AluSLt, [lhs, rhs]) <- pure (nd.instr, nd.src) | _ => Nothing
      guard (isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC lhs
             && isDominatingPosInt nm rm rLim rootId useRgn rhs)
      pure (lhs, rhs)

    stage1Column : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                   RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe ColumnRead
    stage1Column nm rm rLim rootId useRgn pChunk cChunkCols pC colId vExt candId =
      if candId == colId || isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC candId
        then Just WholeChunks
        else do
          nd <- domI64 nm rm rLim useRgn candId
          (InstWhere, [cId, tVal, fVal]) <- pure (nd.instr, nd.src) | _ => Nothing
          (_, cV) <- matchInBounds nm rm rLim rootId useRgn pChunk cChunkCols pC cId
          guard (eqExtent nm cV vExt
                 && (tVal == colId || isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC tVal)
                 && domConstI64 nm rm rLim useRgn fVal == Just 0)
          pure LogicalColumns

    matchMaskOk : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                  RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe ((Nat, ColumnRead), UOpId)
    matchMaskOk nm rm rLim root bodyRgn pChunk cChunkCols pC colId vExt condId = do
      nd <- domNode nm rm rLim bodyRgn TBool condId
      case (nd.instr, nd.src) of
        (InstAlu AluNe, [a, b]) => checkPair a b <|> checkPair b a
        (InstAlu AluNot, [eqId]) => do
          eqNd <- domNode nm rm rLim bodyRgn TBool eqId
          (InstAlu AluEq, [a, b]) <- pure (eqNd.instr, eqNd.src) | _ => Nothing
          checkPair a b <|> checkPair b a
        _ => Nothing
      where
        unwrapMaskLoad : UOpId -> Maybe (UOpNode, Ty)
        unwrapMaskLoad u = do
          un <- SM.lookup u nm
          guard (rgnIsDescOf rm rLim bodyRgn un.home)
          case (un.ty, un.instr, un.src) of
            (TInt W32 Signed, InstCast CastZExt, [srcId]) => do
              ld <- SM.lookup srcId nm
              guard (ld.home == bodyRgn && ld.instr == InstLoad && ld.ty == TInt W8 Unsigned)
              pure (ld, TInt W32 Signed)
            (TInt W8 Unsigned, InstLoad, _) => guard (un.home == bodyRgn) $> (un, TInt W8 Unsigned)
            (TInt W32 Signed, InstLoad, _)  => guard (un.home == bodyRgn) $> (un, TInt W32 Signed)
            _ => Nothing

        checkPair : UOpId -> UOpId -> Maybe ((Nat, ColumnRead), UOpId)
        checkPair ldCand zeroCand = do
          (ld, cmpTy) <- unwrapMaskLoad ldCand
          guard (isZeroIntDom nm rm rLim bodyRgn cmpTy zeroCand)
          [bufId, ixId] <- pure ld.src | _ => Nothing
          sl <- bufferSlot root (Just Borrow) ld.ty bufId
          read <- stage1Column nm rm rLim root.rgnId bodyRgn pChunk cChunkCols pC colId vExt ixId
          pure ((sl, read), ld.nodeId)

    parseValidConjuncts : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                          RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> List UOpId -> Maybe ParsedValid
    parseValidConjuncts nm rm rLim root bodyRgn pChunk cChunkCols pC [c] = do
      (colId, vExt) <- matchInBounds nm rm rLim root.rgnId bodyRgn pChunk cChunkCols pC c
      pure (MkParsedValid colId vExt Nothing Nothing)
    parseValidConjuncts nm rm rLim root bodyRgn pChunk cChunkCols pC [c1, c2] = tryOrd c1 c2 <|> tryOrd c2 c1
      where
        tryOrd : UOpId -> UOpId -> Maybe ParsedValid
        tryOrd ibC mkC = do
          (colId, vExt) <- matchInBounds nm rm rLim root.rgnId bodyRgn pChunk cChunkCols pC ibC
          (mSlot, mLd) <- matchMaskOk nm rm rLim root bodyRgn pChunk cChunkCols pC colId vExt mkC
          pure (MkParsedValid colId vExt (Just mSlot) (Just mLd))
    parseValidConjuncts _ _ _ _ _ _ _ _ _ = Nothing

    unwrapOptMaskedLogit : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                           RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> ParsedValid -> UOpId -> Maybe UOpId
    unwrapOptMaskedLogit nm rm rLim root bodyRgn pChunk cChunkCols pC pv u =
      let (conds, core) = unwrapWhereChain nm rm rLim bodyRgn (\x => constF32Bits nm rm rLim bodyRgn x == Just f32NegInfBits) 4 u
      in if isNil conds then Just u else do
        let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim bodyRgn 4) conds)
        pv2 <- parseValidConjuncts nm rm rLim root bodyRgn pChunk cChunkCols pC flat
        guard (eqExtent nm pv2.vExt pv.vExt && pv2.maskSlot == pv.maskSlot && pv2.maskLdId == pv.maskLdId)
        pure core

    matchDiffFromMax : Bool -> SM.SortedMap UOpId UOpNode -> RegionId -> UOpId -> UOpId -> Maybe UOpId
    matchDiffFromMax zMinusMax nm bodyRgn rMaxId u = do
      nd <- SM.lookup u nm
      guard (nd.home == bodyRgn && nd.ty == TF32)
      let want : (UOpId, UOpId) -> Maybe UOpId
          want = \(a, b) => if zMinusMax then (guard (b == rMaxId) $> a) else (guard (a == rMaxId) $> b)
          flipWant : (UOpId, UOpId) -> Maybe UOpId
          flipWant = \(a, b) => if zMinusMax then (guard (a == rMaxId) $> b) else (guard (b == rMaxId) $> a)
      case (nd.instr, nd.src) of
        (InstAlu AluFSub, [a, b]) => want (a, b)
        (InstAlu AluFNeg, [subId]) => do
          subNd <- SM.lookup subId nm
          guard (subNd.home == bodyRgn && subNd.ty == TF32)
          (InstAlu AluFSub, [a, b]) <- pure (subNd.instr, subNd.src) | _ => Nothing
          flipWant (a, b)
        _ => Nothing

    matchExpZMinusMax : SM.SortedMap UOpId UOpNode -> RegionId -> UOpId -> UOpId -> Maybe UOpId
    matchExpZMinusMax nm bodyRgn rMaxId u = do
      eNd <- SM.lookup u nm
      guard (eNd.home == bodyRgn && eNd.ty == TF32 && eNd.instr == InstAlu AluExp)
      [argId] <- pure eNd.src | _ => Nothing
      matchDiffFromMax True nm bodyRgn rMaxId argId

    parseSoftcapCond : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                       RegionNode -> RegionId -> UOpId -> Maybe (Nat, UOpId, Bool)
    parseSoftcapCond nm rm rLim root bodyRgn condId = do
      cNd <- domNode nm rm rLim bodyRgn TBool condId
      case (cNd.instr, cNd.src) of
        (InstAlu AluFLt, [z0, capId]) => do
          guard (constF32Bits nm rm rLim bodyRgn z0 == Just f32ZeroBits)
          scSlot <- scalarParamSlot root Borrow TF32 capId
          pure (scSlot, capId, True)
        (InstAlu AluFLe, [capId, z0]) => do
          guard (constF32Bits nm rm rLim bodyRgn z0 == Just f32ZeroBits)
          scSlot <- scalarParamSlot root Borrow TF32 capId
          pure (scSlot, capId, False)
        _ => Nothing

    isSoftcapOrSafe : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                      RegionNode -> RegionId -> UOpId -> UOpId -> Bool
    isSoftcapOrSafe nm rm rLim root bodyRgn capId candId =
      candId == capId || fromMaybe False (do
        nd <- domNode nm rm rLim bodyRgn TF32 candId
        (InstWhere, [cId, tVal, fVal]) <- pure (nd.instr, nd.src) | _ => Nothing
        (_, cCap, isGt) <- parseSoftcapCond nm rm rLim root bodyRgn cId
        guard (cCap == capId)
        pure (if isGt then tVal == capId && constF32Bits nm rm rLim bodyRgn fVal == Just f32OneBits
              else fVal == capId && constF32Bits nm rm rLim bodyRgn tVal == Just f32OneBits))

    parseLogitExpr : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                     RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> UOpId ->
                     ParsedValid -> UOpId -> Either ContractionReject ParsedLogit
    parseLogitExpr nm rm rLim root bodyRgn mp pChunk cChunkCols pC pv zLogitId = do
      let Just zNd = SM.lookup zLogitId nm | Nothing => Left (RejectUnsupportedEpilogue "missing stage-1 logit node")
      let (InstWhere, [condCap, armT, armF]) = (zNd.instr, zNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 logit must be softcap-guarded")
      when (zNd.home /= bodyRgn.rgnId || zNd.ty /= TF32) (Left (RejectUnsupportedEpilogue "stage-1 softcap where must produce TF32"))
      let Just (scSlot, capId, isGt) = parseSoftcapCond nm rm rLim root bodyRgn.rgnId condCap
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 softcap requires Borrow TF32 pSoftcap > 0.0f guard")
      let (cappedId, zScaledId) = if isGt then (armT, armF) else (armF, armT)
      let Just capNd = SM.lookup cappedId nm | Nothing => Left (RejectUnsupportedEpilogue "missing softcap product")
      let (InstAlu AluFMul, [cmA, cmB]) = (capNd.instr, capNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 softcap must compute pSoftcap * tanh(z / pSoftcap)")
      when (capNd.home /= bodyRgn.rgnId || capNd.ty /= TF32) (Left (RejectUnsupportedEpilogue "stage-1 softcap product must be TF32"))
      let thCand = if isSoftcapOrSafe nm rm rLim root bodyRgn.rgnId capId cmA then Just cmB
                   else if isSoftcapOrSafe nm rm rLim root bodyRgn.rgnId capId cmB then Just cmA else Nothing
      let Just thId = thCand | Nothing => Left (RejectUnsupportedEpilogue "stage-1 softcap must multiply tanh by pSoftcap")
      let Just tanhArgId = matchOverflowSafeTanh nm rm rLim bodyRgn.rgnId thId
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 softcap requires overflow-safe FP32 tanh DAG")
      let Just argNd = SM.lookup tanhArgId nm | Nothing => Left (RejectUnsupportedEpilogue "missing softcap tanh argument")
      let (InstAlu AluFDiv, [divNum, divDen]) = (argNd.instr, argNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 softcap tanh argument must be z / pSoftcap")
      when (argNd.home /= bodyRgn.rgnId || argNd.ty /= TF32 || divNum /= zScaledId
            || not (isSoftcapOrSafe nm rm rLim root bodyRgn.rgnId capId divDen))
           (Left (RejectUnsupportedEpilogue "stage-1 softcap tanh argument must divide scaled logit by pSoftcap"))
      let Just scNd = SM.lookup zScaledId nm | Nothing => Left (RejectUnsupportedEpilogue "missing invTemp-scaled logit")
      let (InstAlu AluFMul, [smA, smB]) = (scNd.instr, scNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 logit must scale dot product by pInvTemp")
      when (scNd.home /= bodyRgn.rgnId || scNd.ty /= TF32) (Left (RejectUnsupportedEpilogue "stage-1 invTemp scaling must be TF32"))
      let invTCand = (do sl <- scalarParamSlot root Borrow TF32 smA; pure (sl, smB))
                       <|> (do sl <- scalarParamSlot root Borrow TF32 smB; pure (sl, smA))
      let Just (invTSlot, dotId) = invTCand | Nothing => Left (RejectUnsupportedEpilogue "stage-1 logit requires Borrow TF32 pInvTemp")
      let colPred = \r, u => stage1Column nm rm rLim root.rgnId r pChunk cChunkCols pC pv.colId pv.vExt u
          chunkHint = do ccVal <- constI64InMap nm cChunkCols; (bnVal, _) <- blockedShiftFor ccVal; pure (pChunk, pC, bnVal)
      prod <- verifyProdBody nm rm rLim root bodyRgn mp colPred chunkHint dotId
      when (prod.seedBits /= 0) (Left (RejectUnsupportedEpilogue "online reduction requires a +0 seed"))
      when (prod.accTy /= TF32 || isJust prod.lhsAff.rowShift || isJust prod.rhsNShift)
           (Left (RejectUnsupportedEpilogue "stage-1 dot product must accumulate in TF32 with unshifted indices"))
      when (map Builtin.snd (nthList prod.lhsSlot fg.params) /= Just Borrow)
           (Left (RejectMissingOperand "stage-1 LHS buffer must be Borrow"))
      when (map Builtin.snd (nthList prod.rhsSlot fg.params) /= Just Borrow)
           (Left (RejectMissingOperand "stage-1 RHS buffer must be Borrow"))
      Right (MkParsedLogit prod pv.vExt invTSlot scSlot pv.maskSlot)

    checkStage1BodyStmts : SM.SortedMap UOpId UOpNode -> RegionNode -> UOpId -> Maybe UOpId -> Either ContractionReject ()
    checkStage1BodyStmts nm bodyRgn dotId mMaskLd =
      let ok = case mMaskLd of
                 Nothing  => bodyRgn.stmts == [dotId]
                 Just mLd => bodyRgn.stmts == [dotId, mLd] || bodyRgn.stmts == [mLd, dotId]
      in if ok then Right ()
         else case find (\sid => sid /= dotId && Just sid /= mMaskLd) bodyRgn.stmts >>= (\sid => SM.lookup sid nm) of
                Just extra => Left (if extra.op == OpLoad || extra.op == OpArrayIndex then unaccountedLoadErr extra
                                    else RejectUnsupportedEpilogue ("extra statement " ++ opName extra.op ++ " in stage-1 chunk body"))
                Nothing => Left (RejectUnsupportedEpilogue "stage-1 chunk body statement spine mismatch")

    verifyChunkReduceHdr : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                           RegionNode -> RegionNode -> AcOp -> Ty -> (UOpId -> Bool) -> UOpNode -> Either ContractionReject ChunkReduceHdr
    verifyChunkReduceHdr nm rm rLim root rChunk reqAc reqTy seedOk redNd = do
      let Just step = viewReduction redNd | Nothing => Left RejectNoContractionNest
      let (bodyId, chunkExt, initId) = (step.bodyId, step.extent, step.seed)
      when (redNd.home /= rChunk.rgnId || step.combiner /= reqAc || step.accTy /= reqTy) (Left RejectNoContractionNest)
      let chunkFpc = foldArithmetic step.permission
      when (not (mayReassociate step.permission && chunkFpc.allowApproxMath))
           (Left (RejectUnsupportedEpilogue "stage-1 chunk reductions require reassociation and approximate math"))
      when (not (isDominatingPosInt nm rm rLim root.rgnId rChunk.rgnId chunkExt)) (Left RejectNoContractionNest)
      when (not (seedOk initId)) (Left (RejectUnsupportedEpilogue "stage-1 chunk reduction has invalid identity seed"))
      let Just bodyRgn = SM.lookup bodyId rm | Nothing => Left RejectNoContractionNest
      let Just colP = singleInduction bodyRgn | Nothing => Left RejectNoContractionNest
      when (bodyRgn.parent /= Just rChunk.rgnId || bodyRgn.kind /= RgnReduceBody) (Left RejectNoContractionNest)
      let Just retNd = SM.lookup bodyRgn.term nm | Nothing => Left RejectNoContractionNest
      let [retValId] = retNd.src | _ => Left RejectNoContractionNest
      when (retNd.home /= bodyId || retNd.instr /= InstReturn) (Left RejectNoContractionNest)
      Right (MkChunkReduceHdr redNd bodyRgn colP chunkExt retValId chunkFpc)

    unwrapChunkMask : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                      RegionNode -> UOpId -> ChunkReduceHdr -> (UOpId -> Bool) -> String ->
                      Either ContractionReject (List UOpId, UOpId)
    unwrapChunkMask nm rm rLim _ _ hdr isFb msg =
      let (conds, core) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isFb 4 hdr.retValId
      in if isNil conds then Left (RejectUnsupportedEpilogue msg)
         else Right (dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) conds), core)

    finishStage1Body : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                       RegionNode -> UOpId -> UOpId -> ChunkReduceHdr -> ParsedValid -> UOpId -> Either ContractionReject ParsedLogit
    finishStage1Body nm rm rLim root mp pChunk hdr pv zId = do
      pl <- parseLogitExpr nm rm rLim root hdr.bodyRgn mp pChunk hdr.chunkExt hdr.colP pv zId
      checkStage1BodyStmts nm hdr.bodyRgn pl.prod.redId pv.maskLdId
      Right pl

    verifyMaxChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                         RegionNode -> UOpId -> UOpId -> ChunkReduceHdr -> Either ContractionReject ParsedLogit
    verifyMaxChunkBody nm rm rLim root mp pChunk hdr = do
      (flat, zId) <- unwrapChunkMask nm rm rLim root pChunk hdr (\x => constF32Bits nm rm rLim hdr.bodyRgn.rgnId x == Just f32NegInfBits)
                       "stage-1 rMax body must mask invalid entries to -INFINITY"
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rMax requires col < cV")
      finishStage1Body nm rm rLim root mp pChunk hdr pv zId

    verifySumChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                         RegionNode -> UOpId -> UOpId -> UOpId -> ChunkReduceHdr -> Either ContractionReject ParsedLogit
    verifySumChunkBody nm rm rLim root mp pChunk rMaxId hdr = do
      (flat, expId) <- unwrapChunkMask nm rm rLim root pChunk hdr (\x => constF32Bits nm rm rLim hdr.bodyRgn.rgnId x == Just f32ZeroBits)
                         "stage-1 rSum body must mask invalid entries to 0.0f"
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rSum requires col < cV")
      let Just zCand = matchExpZMinusMax nm hdr.bodyRgn.rgnId rMaxId expId
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rSum body must compute exp(z - rMax)")
      let Just zId = unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv zCand
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rSum masked logit guard mismatch")
      finishStage1Body nm rm rLim root mp pChunk hdr pv zId

    verifyWChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                       RegionNode -> UOpId -> UOpId -> UOpId -> ChunkReduceHdr -> Either ContractionReject ParsedLogit
    verifyWChunkBody nm rm rLim root mp pChunk rMaxId hdr = do
      let isZeroF = \x => constF32Bits nm rm rLim hdr.bodyRgn.rgnId x == Just f32ZeroBits
      (flat, mulId) <- unwrapChunkMask nm rm rLim root pChunk hdr isZeroF "stage-1 rW body must mask invalid entries to 0.0f"
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rW requires col < cV")
      let Just mulNd = SM.lookup mulId nm | Nothing => Left (RejectUnsupportedEpilogue "missing stage-1 rW product")
      let (InstAlu AluFMul, [mA, mB]) = (mulNd.instr, mulNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 rW body must compute exp(z - rMax) * (rMax - z)")
      when (mulNd.home /= hdr.bodyRgn.rgnId || mulNd.ty /= TF32) (Left (RejectUnsupportedEpilogue "stage-1 rW product must be TF32"))
      let matchExpArm : UOpId -> Maybe UOpId
          matchExpArm armId =
            let (eConds, eCore) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isZeroF 4 armId
            in if isNil eConds then matchExpZMinusMax nm hdr.bodyRgn.rgnId rMaxId eCore else do
              let eFlat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) eConds)
              pv2 <- parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP eFlat
              guard (eqExtent nm pv2.vExt pv.vExt && pv2.maskSlot == pv.maskSlot && pv2.maskLdId == pv.maskLdId)
              matchExpZMinusMax nm hdr.bodyRgn.rgnId rMaxId eCore
          tryOrder : UOpId -> UOpId -> Maybe UOpId
          tryOrder expSide diffSide = do
            z1 <- matchExpArm expSide >>= unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv
            z2 <- matchDiffFromMax False nm hdr.bodyRgn.rgnId rMaxId diffSide >>= unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv
            guard (z1 == z2)
            pure z1
      let Just zId = tryOrder mA mB <|> tryOrder mB mA | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rW body mismatch")
      finishStage1Body nm rm rLim root mp pChunk hdr pv zId

    verifyArgmaxChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                            RegionNode -> UOpId -> UOpId -> UOpId -> ChunkReduceHdr -> Either ContractionReject ParsedLogit
    verifyArgmaxChunkBody nm rm rLim root mp pChunk rMaxId hdr = do
      (flat, truncId) <- unwrapChunkMask nm rm rLim root pChunk hdr (\x => constI32Dom nm rm rLim hdr.bodyRgn.rgnId x == Just int32MaxVal)
                           "stage-1 rArgmax body must mask invalid entries to INT32_MAX"
      let Just (zCand, remConds) = extractEqMax [] flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rArgmax requires z == rMax predicate")
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP remConds
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rArgmax requires col < cV")
      let Just tNd = SM.lookup truncId nm | Nothing => Left (RejectUnsupportedEpilogue "missing stage-1 rArgmax trunc32 col")
      let (InstCast CastTrunc, [colArg]) = (tNd.instr, tNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 rArgmax must select trunc32(col)")
      when (tNd.ty /= TInt W32 Signed || not (rgnIsDescOf rm rLim hdr.bodyRgn.rgnId tNd.home)
            || isNothing (stage1Column nm rm rLim root.rgnId hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv.colId pv.vExt colArg))
           (Left (RejectUnsupportedEpilogue "stage-1 rArgmax trunc32 must truncate global col index"))
      let Just zId = unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv zCand
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rArgmax masked logit guard mismatch")
      finishStage1Body nm rm rLim root mp pChunk hdr pv zId
      where
        matchEqMax : UOpId -> Maybe UOpId
        matchEqMax cId = do
          nd <- domNode nm rm rLim hdr.bodyRgn.rgnId TBool cId
          (InstAlu AluFEq, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
          if a == rMaxId then Just b else if b == rMaxId then Just a else Nothing

        extractEqMax : List UOpId -> List UOpId -> Maybe (UOpId, List UOpId)
        extractEqMax _ [] = Nothing
        extractEqMax revPref (c :: rest) = case matchEqMax c of
          Just zC => Just (zC, reverse revPref ++ rest)
          Nothing => extractEqMax (c :: revPref) rest

    verifyStage1Store : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                        RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> Ty -> UOpNode -> Either ContractionReject (Nat, UOpId)
    verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks reqTy stNd = do
      let (InstStore, [bufId, ixId, _]) = (stNd.instr, stNd.src) | _ => Left RejectNoOutputStore
      when (stNd.home /= rChunk.rgnId) (Left RejectNoOutputStore)
      let Just outSlot = bufferSlot root (Just Unique) reqTy bufId
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 partial stat output must be a Unique buffer")
      let Just outAff = parseAffine2D nm rm rLim root.rgnId rChunk.rgnId mp pChunk ixId | Nothing => Left RejectNoOutputStore
      when (isJust outAff.rowShift || isJust outAff.colShift || not (eqExtent nm outAff.strideId cNumChunks))
           (Left (RejectUnsupportedEpilogue "stage-1 output index must be pI * cNumChunks + pChunk"))
      Right (outSlot, outAff.strideId)

    sameParsedLogit : SM.SortedMap UOpId UOpNode -> ParsedLogit -> ParsedLogit -> Bool
    sameParsedLogit nm a b =
      eqExtent nm a.vExt b.vExt
      && a.invTempSlot == b.invTempSlot && a.softcapSlot == b.softcapSlot
      && a.maskSlot == b.maskSlot
      && a.prod.inTy == b.prod.inTy && a.prod.inRounding == b.prod.inRounding
      && a.prod.rhsRead == b.prod.rhsRead
      && eqExtent nm a.prod.kExt b.prod.kExt
      && a.prod.lhsSlot == b.prod.lhsSlot && eqExtent nm a.prod.lhsAff.strideId b.prod.lhsAff.strideId
      && a.prod.rhsSlot == b.prod.rhsSlot && eqRhsStorage nm a.prod.rhsStorage b.prod.rhsStorage

    chunkCoverageOk : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> UOpId -> Bool
    chunkCoverageOk nm chunkColsId numChunksId vId =
      case (constI64InMap nm chunkColsId, constI64InMap nm numChunksId, constI64InMap nm vId) of
        (Just cc, Just nc, Just vv) => isJust (chunkPadding nc cc vv)
        _ => True

    parseOnlineVocabStage1 : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                             RegionNode -> RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> UOpId ->
                             List UOpId -> Either ContractionReject ContractionDesc
    parseOnlineVocabStage1 nm rm rLim root rM rChunk mExt cNumChunks mp pChunk stmts = do
      (reds, stores) <- splitChunkStmts 0 stmts [] []
      (rMaxPos, rMaxNd, addAPos, addANd, addBPos, addBNd, rArgPos, rArgNd) <- classifyChunkReds reds
      hdrMax  <- verifyChunkReduceHdr nm rm rLim root rChunk AcMax TF32 (\u => constF32Bits nm rm rLim rChunk.rgnId u == Just f32NegInfBits) rMaxNd
      hdrAddA <- verifyChunkReduceHdr nm rm rLim root rChunk AcAdd TF32 (\u => maybe False (zeroInit nm rm rLim rChunk.rgnId) (SM.lookup u nm)) addANd
      hdrAddB <- verifyChunkReduceHdr nm rm rLim root rChunk AcAdd TF32 (\u => maybe False (zeroInit nm rm rLim rChunk.rgnId) (SM.lookup u nm)) addBNd
      hdrArg  <- verifyChunkReduceHdr nm rm rLim root rChunk AcMin (TInt W32 Signed) (\u => constI32Dom nm rm rLim rChunk.rgnId u == Just int32MaxVal) rArgNd
      let cChunkCols = hdrMax.chunkExt
      when (not (eqExtent nm cChunkCols hdrAddA.chunkExt && eqExtent nm cChunkCols hdrAddB.chunkExt && eqExtent nm cChunkCols hdrArg.chunkExt))
           (Left (RejectUnsupportedEpilogue "stage-1 chunk reductions must share identical chunk extent"))
      pMax <- verifyMaxChunkBody nm rm rLim root mp pChunk hdrMax
      ((rSumPos, hdrSum, pSum), (rWPos, hdrW, pW)) <-
        case (verifySumChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddA,
              verifyWChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddB) of
          (Right ps, Right pw) => Right ((addAPos, hdrAddA, ps), (addBPos, hdrAddB, pw))
          _ => case (verifySumChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddB,
                     verifyWChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddA) of
                 (Right ps, Right pw) => Right ((addBPos, hdrAddB, ps), (addAPos, hdrAddA, pw))
                 (Left err, _)        => Left err
                 (_, Left err)        => Left err
      pArg <- verifyArgmaxChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrArg
      when (not (rMaxPos < rSumPos && rMaxPos < rWPos && rMaxPos < rArgPos))
           (Left (RejectUnsupportedEpilogue "stage-1 rMax must precede rSum, rW, and rArgmax"))
      when (not (sameParsedLogit nm pMax pSum && sameParsedLogit nm pMax pW && sameParsedLogit nm pMax pArg))
           (Left (RejectUnsupportedEpilogue "stage-1 chunk reductions must share identical logit specification"))
      when (not (chunkCoverageOk nm cChunkCols cNumChunks pMax.vExt))
           (Left (RejectUnsupportedEpilogue "stage-1 chunks must cover columns in signed i64"))
      let rhsStrideOk = case pMax.prod.rhsStorage of
            RhsStrided False ldB => checkStaticGe nm ldB pMax.vExt
            RhsStrided True  ldB => checkStaticGe nm ldB pMax.prod.kExt
            RhsBlockedN _        => True
      when (not (checkStaticGe nm pMax.prod.lhsAff.strideId pMax.prod.kExt && rhsStrideOk))
           (Left (RejectMissingOperand "stride smaller than contraction extent"))
      (stMaxPos, stMaxNd) <- findStoreFor rMaxNd.nodeId stores
      (stSumPos, stSumNd) <- findStoreFor hdrSum.redNd.nodeId stores
      (stWPos,   stWNd)   <- findStoreFor hdrW.redNd.nodeId stores
      (stArgPos, stArgNd) <- findStoreFor rArgNd.nodeId stores
      when (not (rMaxPos < stMaxPos && rSumPos < stSumPos && rWPos < stWPos && rArgPos < stArgPos))
           (Left (RejectUnsupportedEpilogue "stage-1 stores must follow their reductions"))
      (partMaxSlot, outStrideId) <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks TF32 stMaxNd
      (partSumSlot, _)           <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks TF32 stSumNd
      (partWSlot, _)             <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks TF32 stWNd
      (partArgmaxSlot, _)        <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks (TInt W32 Signed) stArgNd
      let outSlots = [partMaxSlot, partSumSlot, partWSlot, partArgmaxSlot]
          inSlots  = pMax.prod.lhsSlot :: pMax.prod.rhsSlot :: maybe [] (\m => [fst m]) pMax.maskSlot
      when (hasDupNat outSlots || any (\s => elem s inSlots) outSlots)
           (Left (RejectMissingOperand "stage-1 output buffers must be 4 distinct Unique buffers disjoint from inputs"))
      checkRegionAndNodeClosure root rM rChunk
        [hdrMax.bodyRgn, hdrSum.bodyRgn, hdrW.bodyRgn, hdrArg.bodyRgn, pMax.prod.rk, pSum.prod.rk, pW.prod.rk, pArg.prod.rk]
      let dotFpc = meetFpContract (meetFpContract pMax.prod.fpContract pSum.prod.fpContract)
                                  (meetFpContract pW.prod.fpContract pArg.prod.fpContract)
          chkFpc = meetFpContract (meetFpContract hdrMax.fpContract hdrSum.fpContract)
                                  (meetFpContract hdrW.fpContract hdrArg.fpContract)
          form = FormOnlineVocabStage1 cNumChunks cChunkCols pMax.invTempSlot pMax.softcapSlot
                   pMax.prod.rhsRead pMax.maskSlot partSumSlot partWSlot partArgmaxSlot chkFpc
      Right (productDesc mExt pMax.vExt pMax.prod Nothing partMaxSlot outStrideId TF32 form dotFpc)
      where
        hasDupNat : List Nat -> Bool
        hasDupNat [] = False
        hasDupNat (x :: xs) = elem x xs || hasDupNat xs

        splitChunkStmts : Nat -> List UOpId -> List (Nat, UOpNode) -> List (Nat, UOpNode) ->
                          Either ContractionReject (List (Nat, UOpNode), List (Nat, UOpNode))
        splitChunkStmts _ [] rs ss = Right (reverse rs, reverse ss)
        splitChunkStmts idx (sid :: rest) rs ss = case SM.lookup sid nm of
          Nothing => Left RejectNoContractionNest
          Just nd => case nd.op of
            OpReduce     => splitChunkStmts (S idx) rest ((idx, nd) :: rs) ss
            OpStore      => splitChunkStmts (S idx) rest rs ((idx, nd) :: ss)
            OpLoad       => Left (unaccountedLoadErr nd)
            OpArrayIndex => Left (unaccountedLoadErr nd)
            _            => Left RejectNoContractionNest

        classifyChunkReds : List (Nat, UOpNode) -> Either ContractionReject (Nat, UOpNode, Nat, UOpNode, Nat, UOpNode, Nat, UOpNode)
        classifyChunkReds reds =
          let matches : AcOp -> Ty -> (Nat, UOpNode) -> Bool
              matches op ty (_, nd) = maybe False (\s => s.combiner == op && s.accTy == ty) (viewReduction nd)
          in case (filter (matches AcMax TF32) reds, filter (matches AcAdd TF32) reds, filter (matches AcMin (TInt W32 Signed)) reds) of
               ([(pm, rmN)], [(pa, raN), (pb, rbN)], [(pg, rgN)]) => Right (pm, rmN, pa, raN, pb, rbN, pg, rgN)
               _ => Left RejectNoContractionNest

        findStoreFor : UOpId -> List (Nat, UOpNode) -> Either ContractionReject (Nat, UOpNode)
        findStoreFor targetVal ss = case filter (\(_, nd) => case nd.src of [_, _, v] => v == targetVal; _ => False) ss of
          [matchSt] => Right matchSt
          _         => Left RejectNoOutputStore

    parseBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat -> Either ContractionReject (ContractionDesc, Bits32)
    parseBody nm rm rLim = do
      let Just root = SM.lookup fg.root rm | Nothing => Left RejectNoContractionNest
      when (root.kind /= RgnFnBody || isJust root.parent || not (unitReturn nm root)) (Left RejectNoContractionNest)
      (mExt, rM, mp) <- parseRangeChild nm rm rLim root.rgnId root
      (nExt, rN, np) <- parseRangeChild nm rm rLim root.rgnId rM
      case rN.stmts of
        [redId, storeId] => do
          b <- verifyProdBody nm rm rLim root rN mp (\_, u => guard (u == np) $> LogicalColumns) Nothing redId
          when (isJust b.rhsNShift) (Left (RejectMissingOperand "unexpected rhs shift in single dense contraction"))
          let Just st = SM.lookup storeId nm | Nothing => Left RejectNoOutputStore
          let [outBufId, outIxId, stValId] = st.src | _ => Left RejectNoOutputStore
          when (st.instr /= InstStore || st.home /= rN.rgnId) (Left RejectNoOutputStore)
          outTy <- unwrapSingleStore nm rN.rgnId b.redId b.accTy stValId
          let Just outSlot = bufferSlot root Nothing outTy outBufId | Nothing => Left RejectNoOutputStore
          when (outSlot == b.lhsSlot || outSlot == b.rhsSlot) (Left (RejectMissingOperand "output aliases input buffer"))
          let Just outAff = parseAffine2D nm rm rLim root.rgnId rN.rgnId mp np outIxId | Nothing => Left RejectNoOutputStore
          when (isJust outAff.colShift) (Left RejectNoOutputStore)
          rowOff <- resolveRowOff root b.lhsAff.rowShift outAff.rowShift
          let rhsOk = case b.rhsStorage of
                RhsStrided False ldB => checkStaticGe nm ldB nExt
                RhsStrided True  ldB => checkStaticGe nm ldB b.kExt
                RhsBlockedN _        => True
          when (not (checkStaticGe nm b.lhsAff.strideId b.kExt && rhsOk && checkStaticGe nm outAff.strideId nExt))
               (Left (RejectMissingOperand "stride smaller than contraction extent"))
          checkRegionAndNodeClosure root rM rN [b.rk]
          Right (productDesc mExt nExt b rowOff outSlot outAff.strideId outTy FormDenseSingle b.fpContract, b.seedBits)

        [red1Id, red2Id, storeId] => do
          b1 <- verifyProdBody nm rm rLim root rN mp (\_, u => guard (u == np) $> LogicalColumns) Nothing red1Id
          b2 <- verifyProdBody nm rm rLim root rN mp (\_, u => guard (u == np) $> LogicalColumns) Nothing red2Id
          when (b1.seedBits /= 0 || b2.seedBits /= 0) (Left (RejectUnsupportedEpilogue "paired reductions require +0 seeds"))
          when (b1.rk.rgnId == b2.rk.rgnId) (Left (RejectUnsupportedEpilogue "paired reductions must use distinct regions"))
          when (b1.accTy /= TF32 || b2.accTy /= TF32 || b1.inTy /= b2.inTy || b1.inRounding /= b2.inRounding)
               (Left (RejectUnsupportedEpilogue "paired GateUp requires homogeneous inputs with FP32 accumulation"))
          when (not (eqExtent nm b1.kExt b2.kExt)) (Left (RejectUnsupportedEpilogue "paired GateUp requires identical K extent"))
          when (b1.lhsSlot /= b2.lhsSlot || not (eqExtent nm b1.lhsAff.strideId b2.lhsAff.strideId)
                || isJust b1.lhsAff.rowShift || isJust b2.lhsAff.rowShift)
               (Left (RejectMissingOperand "shared lhs across paired gate/up reductions"))
          when (b1.rhsSlot /= b2.rhsSlot || not (eqRhsStorage nm b1.rhsStorage b2.rhsStorage))
               (Left (RejectMissingOperand "shared rhs layout across paired gate/up reductions"))
          (gateB, upB, upOffNode) <- case (b1.rhsNShift, b2.rhsNShift) of
            (Nothing, Just uOff) => Right (b1, b2, uOff)
            (Just uOff, Nothing) => Right (b2, b1, uOff)
            _                    => Left (RejectMissingOperand "paired gate/up rhs N-shift")
          let upOffOk = eqExtent nm upOffNode nExt || case (constI64InMap nm upOffNode, constI64InMap nm nExt) of
                          (Just uV, Just nV) => uV >= nV && uV > 0
                          _ => False
          when (not upOffOk) (Left (RejectMissingOperand "up slice offset must be >= N"))
          let rhsOk = case gateB.rhsStorage of
                RhsStrided True  ldB => checkStaticGe nm ldB gateB.kExt
                RhsStrided False ldB => checkStaticSumGe nm ldB upOffNode nExt
                RhsBlockedN _        => True
          when (not (checkStaticGe nm gateB.lhsAff.strideId gateB.kExt && rhsOk))
               (Left (RejectMissingOperand "stride too small for paired gate/up slices"))
          let Just st = SM.lookup storeId nm | Nothing => Left RejectNoOutputStore
          let [outBufId, outIxId, stValId] = st.src | _ => Left RejectNoOutputStore
          when (st.instr /= InstStore || st.home /= rN.rgnId) (Left RejectNoOutputStore)
          (coreValId, outTy) <- unwrapGeGluStore nm rN.rgnId stValId
          matchGeGluTanhDag nm rm rLim rN.rgnId gateB.redId upB.redId coreValId
          let Just outSlot = bufferSlot root Nothing outTy outBufId | Nothing => Left RejectNoOutputStore
          when (outSlot == gateB.lhsSlot || outSlot == gateB.rhsSlot) (Left (RejectMissingOperand "output aliases input buffer"))
          let Just outAff = parseAffine2D nm rm rLim root.rgnId rN.rgnId mp np outIxId | Nothing => Left RejectNoOutputStore
          when (isJust outAff.rowShift || isJust outAff.colShift || not (checkStaticGe nm outAff.strideId nExt))
               (Left RejectNoOutputStore)
          checkRegionAndNodeClosure root rM rN [gateB.rk, upB.rk]
          Right (productDesc mExt nExt gateB Nothing outSlot outAff.strideId outTy (FormGateUpGeGlu upOffNode)
                   (meetFpContract gateB.fpContract upB.fpContract), 0)

        [s0, s1, s2, s3, s4, s5, s6, s7] =>
          map (, 0) (parseOnlineVocabStage1 nm rm rLim root rM rN mExt nExt mp np [s0, s1, s2, s3, s4, s5, s6, s7])

        _ => case find (\sid => maybe False (\nd => nd.op == OpLoad || nd.op == OpArrayIndex) (SM.lookup sid nm)) rN.stmts
                  >>= (\sid => SM.lookup sid nm) of
               Just ld => Left (unaccountedLoadErr ld)
               Nothing => Left RejectNoContractionNest

export
rowPitch : (UOpId -> Maybe UOpNode) -> UOpId -> UOpId -> UOpId -> Maybe UOpId
rowPitch at row col ix = do
  add <- at ix
  [a, b] <- pure add.src | _ => Nothing
  guard (add.instr == InstAlu AluAdd && add.ty == TInt W64 Signed && (a == col || b == col))
  mul <- at (if a == col then b else a)
  [x, y] <- pure mul.src | _ => Nothing
  guard (mul.instr == InstAlu AluMul && mul.ty == add.ty && (x == row || y == row))
  pure (if x == row then y else x)

public export
denseIndex : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> UOpId -> UOpId -> Bool
denseIndex nm row width col ix = fromMaybe False $ do
  stride <- rowPitch (flip SM.lookup nm) row col ix
  pure (stride == width || case constI64InMap nm width of Just n => constI64InMap nm stride == Just n; Nothing => False)

public export
cpuLanes : CpuProfileId -> Ty -> Nat
cpuLanes cpu ty = max 1 (natDiv (cpuSimdBytes cpu) (tyElemBytes ty))

export
elementWidth : Nat
elementWidth = 16

||| Resolve exact/parameter/unknown dimension WITHOUT ever coercing unknown/zero to 1.
public export
resolveDimBound : SM.SortedMap UOpId UOpNode -> Maybe RegionNode -> UOpId -> DimBound
resolveDimBound nm mRoot u = case constI64InMap nm u of
  Just v  => if v >= 0 then DimExact (cast v) else DimUnknown
  Nothing => case mRoot >>= (\r => rootSlot r u) of
    Just sl => DimParam sl
    Nothing => DimUnknown

||| Build exact provenance key for external measured-winner verification.
export
buildMeasuredKey : (p : GpuProfileId) -> GpuTuningSku p -> FnGraph -> ContractionDesc -> Bits32 ->
                   (srcDigest, compDigest, toolDigest : Bits64) -> ContractionSchedule -> MeasuredKey
buildMeasuredKey p sku fg d seed srcD compD toolD tile =
  let nm    = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
      mRoot = lookupRegion fg.root fg.regions
      dim   = resolveDimBound nm mRoot
      rhsD  = case d.rhsStorage of
        RhsStrided tr s => RhsStrided tr (dim s)
        RhsBlockedN bn  => RhsBlockedN bn
  in MkMeasuredKey fg.fnName p (showTuningSku sku)
       (dim d.mExtent, dim d.nExtent, dim d.kExtent)
       (dim d.lhsStride, rhsD, dim d.outStride)
       (if gpuBackend p == BackendMetal then "metal_device" else "ptx_global")
       (numericContractOf d seed)
       (maxStaticSharedOf (gpuLimits p).shared)
       srcD compD toolD tile

||| Single deterministic canonical GPU matrix schedule per profile (zero speculative ranking).
export
defaultGpuSchedule : (p : GpuProfileId) -> ContractionDesc -> ContractionSchedule
defaultGpuSchedule p desc = withExactSharedBytes p desc $ case p of
  ProfMetalM2Max   => metalTile
  ProfMetalM5Ultra => case (desc.form, desc.rhsStorage) of
    (FormDenseSingle, RhsStrided _ _) =>
      if desc.accTy == TF32 && desc.outTy == TF32 && fpContractAllowsMma desc.fpContract
        then MkContractionSchedule 64 64 32 2 2 128 1 False False 0 1 False False 0 1 1 TileMetal4Coop 0
        else metalTile
    _ => metalTile
  ProfPtxSm86      => MkContractionSchedule 64 64 32 2 2 128 1 True True 0 3 True False 0 1 1 TileAmpereMma 0
  ProfPtxSm100a    => MkContractionSchedule 128 64 16 2 2 128 1 True True 0 1 False False 64 1 1 TileBlackwellTcgen05 0
  ProfPtxSm120a    => MkContractionSchedule 64 64 32 2 2 128 1 True True 0 2 True False 0 1 1 TileBlackwellWarpMma 0
  where
    metalTile : ContractionSchedule
    metalTile = case (desc.rhsStorage, desc.form) of
      (RhsBlockedN 128, FormDenseSingle) =>
        MkContractionSchedule 64 128 32 2 4 256 1 False False 0 1 False False 0 1 1 TileSimdgroupMma 0
      (RhsBlockedN 32, FormDenseSingle) =>
        MkContractionSchedule 64 32 32 2 2 128 1 False False 0 1 False False 0 1 1 TileSimdgroupMma 0
      _ =>
        MkContractionSchedule 64 64 32 2 2 128 1 False False 0 1 False False 0 1 1 TileSimdgroupMma 0

export
defaultCpuTile : CpuProfileId -> ContractionDesc -> (Nat, Nat)
defaultCpuTile cpu desc =
  let lanes = cpuLanes cpu desc.accTy
      rows  : Nat = if cpuMaxRegs cpu >= 10 then 4 else if cpuMaxRegs cpu >= 6 then 2 else 1
  in (rows, lanes)
