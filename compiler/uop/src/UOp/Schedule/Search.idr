-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Extract graph-checked contractions and rank their admitted schedules.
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
import UOp.Typed
import UOp.Types
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.Schedule.CostModel

%default total

||| chunk * width + lane must cover the vocabulary and fit signed i64.
export
chunkPadding : (count, width, cols : Integer) -> Maybe Nat
chunkPadding count width cols = do
  let end = count * width
  guard (count > 0 && width > 0 && cols > 0 && end >= cols && end <= 9223372036854775808)
  pure (cast (end - cols))

export
constI64InMap : SM.SortedMap UOpId UOpNode -> UOpId -> Maybe Integer
constI64InMap nm u =
  case SM.lookup u nm of
    Just nd => case nd.instr of
      InstConst (CBits w s raw) => Just (interpBits w s raw)
      _ => Nothing
    Nothing => Nothing

-- Dynamic axes affect ranking only. They retain their actual operand IDs.
constNatHint : SM.SortedMap UOpId UOpNode -> UOpId -> Nat
constNatHint nm u = case constI64InMap nm u of
  Just v => if v > 0 then cast v else 1
  Nothing => 1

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

||| Parsed 64-bit signed 2D row-major address `(rowVar + rowShift?) * strideId + colVar + colShift?`.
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
dominatingBound accepts nm rmMap rLim rootId useRgn uid =
  case SM.lookup uid nm of
    Nothing => fromMaybe False $ do
      root <- SM.lookup rootId rmMap
      (_, a) <- parameterAt root uid
      pure (a.argTy == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn rootId)
    Just nd =>
      nd.ty == TInt W64 Signed
      && rgnIsDescOf rmMap rLim useRgn nd.home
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
domConstI64 nm rmMap rLim useRgn uid = do
  nd <- SM.lookup uid nm
  guard (rgnIsDescOf rmMap rLim useRgn nd.home)
  case nd.instr of
    InstConst (CBits W64 Signed raw)   => Just (interpBits W64 Signed raw)
    InstConst (CBits W64 Unsigned raw) => Just (interpBits W64 Unsigned raw)
    _ => Nothing

flattenAdd4 : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
              Nat -> RegionId -> (UOpId -> Bool) -> Nat -> UOpId -> Maybe (List UOpId)
flattenAdd4 nm rmMap rLim useRgn stopPred depth u = do
  Just nd <- pure (SM.lookup u nm)
    | Nothing => do
        a <- argument rLim useRgn
        guard (a.argTy == TInt W64 Signed)
        Just [u]
  guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
  if stopPred u then Just [u] else case (nd.instr, nd.src) of
    (InstAlu AluAdd, [a, b]) => case depth of
      Z => Nothing
      S k => do
        la <- flattenAdd4 nm rmMap rLim useRgn stopPred k a
        lb <- flattenAdd4 nm rmMap rLim useRgn stopPred k b
        guard (length la + length lb <= 4)
        Just (la ++ lb)
    _ => Just [u]
  where
    argument : Nat -> RegionId -> Maybe BlockArg
    argument Z _ = Nothing
    argument (S n) r = do
      region <- SM.lookup r rmMap
      case parameterAt region u of
        Just (_, a) => Just a
        Nothing => region.parent >>= argument n

parseRowExprWith : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                   Nat -> RegionId -> RegionId -> (UOpId -> Bool) -> UOpId -> Maybe (Maybe UOpId)
parseRowExprWith nm rmMap rLim rootId useRgn isVar expr =
  if isVar expr then Just Nothing
  else do
    nd <- SM.lookup expr nm
    guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
    (InstAlu AluAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
    if isVar a && isDominatingPosInt nm rmMap rLim rootId useRgn b
      then Just (Just b)
      else if isVar b && isDominatingPosInt nm rmMap rLim rootId useRgn a
        then Just (Just a)
        else Nothing

matchMulRowWith : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                  Nat -> RegionId -> RegionId -> (UOpId -> Bool) -> UOpId -> Maybe (Maybe UOpId, UOpId)
matchMulRowWith nm rmMap rLim rootId useRgn isRowVar termId = do
  nd <- SM.lookup termId nm
  guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
  (InstAlu AluMul, [x, y]) <- pure (nd.instr, nd.src) | _ => Nothing
  tryPair x y <|> tryPair y x
  where
    tryPair : UOpId -> UOpId -> Maybe (Maybe UOpId, UOpId)
    tryPair rCandidate sCandidate = do
      rSh <- parseRowExprWith nm rmMap rLim rootId useRgn isRowVar rCandidate
      guard (isDominatingPosInt nm rmMap rLim rootId useRgn sCandidate)
      Just (rSh, sCandidate)

parseAffine2DWith : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                    Nat -> RegionId -> RegionId -> (UOpId -> Bool) -> (UOpId -> Bool) ->
                    UOpId -> Maybe Affine2D
parseAffine2DWith nm rmMap rLim rootId useRgn isRowVar isColVar ix = do
  terms <- flattenAdd4 nm rmMap rLim useRgn (\u => isRowVar u || isColVar u) 3 ix
  (rSh, strideId, remTerms) <- extractMul [] terms
  cSh <- matchCol remTerms
  Just (MkAffine2D rSh strideId cSh)
  where
    extractMul : List UOpId -> List UOpId -> Maybe (Maybe UOpId, UOpId, List UOpId)
    extractMul _ [] = Nothing
    extractMul revPref (t :: rest) =
      case matchMulRowWith nm rmMap rLim rootId useRgn isRowVar t of
        Just (rSh, sId) => Just (rSh, sId, reverse revPref ++ rest)
        Nothing         => extractMul (t :: revPref) rest

    matchCol : List UOpId -> Maybe (Maybe UOpId)
    matchCol [c] = do
      guard (isColVar c)
      Just Nothing
    matchCol [c1, c2] =
      if isColVar c1 && isDominatingPosInt nm rmMap rLim rootId useRgn c2 then Just (Just c2)
      else if isColVar c2 && isDominatingPosInt nm rmMap rLim rootId useRgn c1 then Just (Just c1)
      else Nothing
    matchCol _ = Nothing

parseAffine2D : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                Nat -> RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> Maybe Affine2D
parseAffine2D nm rmMap rLim rootId useRgn rVar cVar =
  parseAffine2DWith nm rmMap rLim rootId useRgn (== rVar) (== cVar)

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
unwrapI64SignCast nm rmMap rLim useRgn u = do
  nd <- SM.lookup u nm
  guard (rgnIsDescOf rmMap rLim useRgn nd.home)
  case (nd.ty, nd.instr, nd.src) of
    (TInt W64 Signed, InstCast CastBitcast, [inner]) => do
      inNd <- SM.lookup inner nm
      guard (inNd.ty == TInt W64 Unsigned && rgnIsDescOf rmMap rLim useRgn inNd.home)
      pure inNd
    (TInt W64 Signed, _, _) => pure nd
    _ => Nothing

unwrapU64Operand : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                   Nat -> RegionId -> UOpId -> UOpId
unwrapU64Operand nm rmMap rLim useRgn u =
  case SM.lookup u nm of
    Just nd =>
      if nd.ty == TInt W64 Unsigned && rgnIsDescOf rmMap rLim useRgn nd.home then
        case (nd.instr, nd.src) of
          (InstCast CastBitcast, [orig]) => orig
          _ => u
      else u
    Nothing => u

||| Parse 64-bit signed tile-blocked RHS index:
||| `((tile * (K * bn)) + (k * bn)) + rem` (or factored `((tile * K) + k) * bn + rem`),
||| where `bn` is a power of 2 in `{32, 64, 128}` (`s` in `{5, 6, 7}`),
||| `tile` is `AluShrU`/`AluShrS` by `s` or `AluUDiv`/`AluEuclidDiv` by `bn`,
||| `rem` is `AluAnd` by `bn - 1` or `AluURem`/`AluEuclidMod` by `bn`,
||| and `strideKbn` is `AluMul kExtent bn` (or static `kConst * bn`).
parseBlockedRhsIndex : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                       Nat -> RegionId -> RegionId ->
                       UOpId -> (UOpId -> Bool) -> Maybe (UOpId, UOpId, Nat) ->
                       UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
parseBlockedRhsIndex nm rmMap rLim rootId useRgn kVar isNVar chunkHint kExt ix = do
  terms <- flattenAdd4 nm rmMap rLim useRgn (\u => u == kVar || isNVar u) 3 ix
  case terms of
    [t0, t1, t2] =>
      tryTriple t0 t1 t2
        <|> tryTriple t1 t0 t2
        <|> tryTriple t2 t0 t1
    [t0, t1] =>
      tryFactored t0 t1 <|> tryFactored t1 t0
    _ => Nothing
  where
    matchRem : UOpId -> Maybe (Nat, Maybe UOpId)
    matchRem termId = do
      nd <- unwrapI64SignCast nm rmMap rLim useRgn termId
      case (nd.instr, nd.src) of
        (InstAlu AluAnd, [a, b]) =>
          (do mVal <- domConstI64 nm rmMap rLim useRgn b
              bnVal <- blockedBnForMask mVal
              nSh <- parseRowExprWith nm rmMap rLim rootId useRgn isNVar (unwrapU64Operand nm rmMap rLim useRgn a)
              pure (bnVal, nSh))
            <|> (do mVal <- domConstI64 nm rmMap rLim useRgn a
                    bnVal <- blockedBnForMask mVal
                    nSh <- parseRowExprWith nm rmMap rLim rootId useRgn isNVar (unwrapU64Operand nm rmMap rLim useRgn b)
                    pure (bnVal, nSh))
        (InstAlu AluEuclidMod, [a, b]) => do
          dVal <- domConstI64 nm rmMap rLim useRgn b
          (bnVal, _) <- blockedShiftFor dVal
          nSh <- parseRowExprWith nm rmMap rLim rootId useRgn isNVar a
          pure (bnVal, nSh)
        (InstAlu AluURem, [a, b]) => do
          dVal <- domConstI64 nm rmMap rLim useRgn b
          (bnVal, _) <- blockedShiftFor dVal
          nSh <- parseRowExprWith nm rmMap rLim rootId useRgn isNVar (unwrapU64Operand nm rmMap rLim useRgn a)
          pure (bnVal, nSh)
        _ => Nothing

    matchKTimesBn : Nat -> UOpId -> Maybe ()
    matchKTimesBn bnVal termId = do
      nd <- SM.lookup termId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      let bnI : Integer = cast bnVal
      case (nd.instr, nd.src) of
        (InstAlu AluMul, [a, b]) =>
          guard ((a == kVar && domConstI64 nm rmMap rLim useRgn b == Just bnI)
                 || (b == kVar && domConstI64 nm rmMap rLim useRgn a == Just bnI))
        (InstAlu AluShlS, [a, b]) => do
          (_, shVal) <- blockedShiftFor bnI
          guard (a == kVar && domConstI64 nm rmMap rLim useRgn b == Just shVal)
        _ => Nothing

    matchStrideKbn : Nat -> UOpId -> Bool
    matchStrideKbn bnVal sId =
      let bnI : Integer = cast bnVal
          staticOk = case (domConstI64 nm rmMap rLim useRgn sId, constI64InMap nm kExt) of
                       (Just sV, Just kV) => kV > 0 && sV == kV * bnI
                       _                  => False
          dynOk = fromMaybe False $ do
            nd <- SM.lookup sId nm
            guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
            case (nd.instr, nd.src) of
              (InstAlu AluMul, [a, b]) =>
                pure ((eqExtent nm a kExt && domConstI64 nm rmMap rLim useRgn b == Just bnI)
                      || (eqExtent nm b kExt && domConstI64 nm rmMap rLim useRgn a == Just bnI))
              (InstAlu AluShlS, [a, b]) => do
                (_, shVal) <- blockedShiftFor bnI
                pure (eqExtent nm a kExt && domConstI64 nm rmMap rLim useRgn b == Just shVal)
              _ => pure False
      in staticOk || dynOk

    matchTile : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchTile bnVal tileId = do
      let bnI : Integer = cast bnVal
      (_, shVal) <- blockedShiftFor bnI
      nd <- unwrapI64SignCast nm rmMap rLim useRgn tileId
      case (nd.instr, nd.src) of
        (InstAlu AluShrS, [a, b]) => do
          guard (domConstI64 nm rmMap rLim useRgn b == Just shVal)
          parseRowExprWith nm rmMap rLim rootId useRgn isNVar a
        (InstAlu AluShrU, [a, b]) => do
          guard (domConstI64 nm rmMap rLim useRgn b == Just shVal)
          parseRowExprWith nm rmMap rLim rootId useRgn isNVar (unwrapU64Operand nm rmMap rLim useRgn a)
        (InstAlu AluEuclidDiv, [a, b]) => do
          guard (domConstI64 nm rmMap rLim useRgn b == Just bnI)
          parseRowExprWith nm rmMap rLim rootId useRgn isNVar a
        (InstAlu AluUDiv, [a, b]) => do
          guard (domConstI64 nm rmMap rLim useRgn b == Just bnI)
          parseRowExprWith nm rmMap rLim rootId useRgn isNVar (unwrapU64Operand nm rmMap rLim useRgn a)
        _ => Nothing

    matchTileTimesK : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchTileTimesK bnVal termId = do
      nd <- SM.lookup termId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      (InstAlu AluMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      (do tSh <- matchTile bnVal a; guard (eqExtent nm b kExt); pure tSh)
        <|> (do tSh <- matchTile bnVal b; guard (eqExtent nm a kExt); pure tSh)

    matchTileMul : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchTileMul bnVal termId = do
      nd <- SM.lookup termId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      let bnI : Integer = cast bnVal
      case (nd.instr, nd.src) of
        (InstAlu AluMul, [a, b]) =>
          (do tSh <- matchTile bnVal a; guard (matchStrideKbn bnVal b); pure tSh)
            <|> (do tSh <- matchTile bnVal b; guard (matchStrideKbn bnVal a); pure tSh)
            <|> (do guard (domConstI64 nm rmMap rLim useRgn b == Just bnI); matchTileTimesK bnVal a)
            <|> (do guard (domConstI64 nm rmMap rLim useRgn a == Just bnI); matchTileTimesK bnVal b)
        (InstAlu AluShlS, [a, b]) => do
          (_, shVal) <- blockedShiftFor bnI
          guard (domConstI64 nm rmMap rLim useRgn b == Just shVal)
          matchTileTimesK bnVal a
        _ => Nothing

    matchChunkTileMul : UOpId -> Nat -> UOpId -> Maybe ()
    matchChunkTileMul chVar bnVal termId = do
      nd <- SM.lookup termId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      let bnI : Integer = cast bnVal
      case (nd.instr, nd.src) of
        (InstAlu AluMul, [a, b]) =>
          guard ((a == chVar && matchStrideKbn bnVal b)
                 || (b == chVar && matchStrideKbn bnVal a)
                 || (domConstI64 nm rmMap rLim useRgn b == Just bnI && isChTimesK a)
                 || (domConstI64 nm rmMap rLim useRgn a == Just bnI && isChTimesK b))
        (InstAlu AluShlS, [a, b]) => do
          (_, shVal) <- blockedShiftFor bnI
          guard (domConstI64 nm rmMap rLim useRgn b == Just shVal && isChTimesK a)
        _ => Nothing
      where
        isChTimesK : UOpId -> Bool
        isChTimesK u = fromMaybe False $ do
          un <- SM.lookup u nm
          guard (un.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn un.home)
          (InstAlu AluMul, [x, y]) <- pure (un.instr, un.src) | _ => Nothing
          pure ((x == chVar && eqExtent nm y kExt) || (y == chVar && eqExtent nm x kExt))

    matchFactoredInner : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchFactoredInner bnVal innerId = do
      nd <- SM.lookup innerId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      (InstAlu AluAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      (do guard (a == kVar); matchTileTimesK bnVal b)
        <|> (do guard (b == kVar); matchTileTimesK bnVal a)

    matchFactoredChunkInner : UOpId -> UOpId -> Maybe ()
    matchFactoredChunkInner chVar innerId = do
      nd <- SM.lookup innerId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      (InstAlu AluAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      guard ((a == kVar && isChK b) || (b == kVar && isChK a))
      where
        isChK : UOpId -> Bool
        isChK u = fromMaybe False $ do
          un <- SM.lookup u nm
          guard (un.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn un.home)
          (InstAlu AluMul, [x, y]) <- pure (un.instr, un.src) | _ => Nothing
          pure ((x == chVar && eqExtent nm y kExt) || (y == chVar && eqExtent nm x kExt))

    tryTriple : UOpId -> UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
    tryTriple remTerm uTerm vTerm =
      (do (bnVal, remSh) <- matchRem remTerm
          tSh <- (do matchKTimesBn bnVal uTerm; matchTileMul bnVal vTerm)
                   <|> (do matchKTimesBn bnVal vTerm; matchTileMul bnVal uTerm)
          guard (eqOptExtent nm remSh tSh)
          pure (bnVal, remSh))
        <|> (case chunkHint of
               Just (chVar, cVar, bnVal) => do
                 guard (remTerm == cVar)
                 (do matchKTimesBn bnVal uTerm; matchChunkTileMul chVar bnVal vTerm)
                   <|> (do matchKTimesBn bnVal vTerm; matchChunkTileMul chVar bnVal uTerm)
                 pure (bnVal, Nothing)
               Nothing => Nothing)

    unwrapMulByBn : Nat -> UOpId -> Maybe UOpId
    unwrapMulByBn bnVal blkTerm = do
      let bnI : Integer = cast bnVal
      nd <- SM.lookup blkTerm nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      case (nd.instr, nd.src) of
        (InstAlu AluMul, [a, b]) =>
          if domConstI64 nm rmMap rLim useRgn b == Just bnI then Just a
          else if domConstI64 nm rmMap rLim useRgn a == Just bnI then Just b
          else Nothing
        (InstAlu AluShlS, [a, b]) => do
          (_, shVal) <- blockedShiftFor bnI
          guard (domConstI64 nm rmMap rLim useRgn b == Just shVal)
          Just a
        _ => Nothing

    tryFactored : UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
    tryFactored remTerm blkTerm =
      (do (bnVal, remSh) <- matchRem remTerm
          innerId <- unwrapMulByBn bnVal blkTerm
          tSh <- matchFactoredInner bnVal innerId
          guard (eqOptExtent nm remSh tSh)
          pure (bnVal, remSh))
        <|> (case chunkHint of
               Just (chVar, cVar, bnVal) => do
                 guard (remTerm == cVar)
                 innerId <- unwrapMulByBn bnVal blkTerm
                 matchFactoredChunkInner chVar innerId
                 pure (bnVal, Nothing)
               Nothing => Nothing)

||| Distinct physical layouts need different last-element calculations.
||| Preserve both shifts in (i + r) * pitch + j + c, or the block width
||| in ((i / b) * cols + j) * b + (i % b).
public export
data OutputIndex = PitchedIndex (Maybe UOpId) UOpId (Maybe UOpId)
                 | InterleavedIndex Nat

export
outputIndex : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
              Nat -> RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe OutputIndex
outputIndex nm rm lim root body i j cols ix =
  (do aff <- parseAffine2D nm rm lim root body i j ix
      pure (PitchedIndex aff.rowShift aff.strideId aff.colShift)) <|> (do
    (b, Nothing) <- parseBlockedRhsIndex nm rm lim root body j (== i) Nothing cols ix
      | _ => Nothing
    pure (InterleavedIndex b))

-- Exact IEEE-754 binary32 bit patterns for overflow-safe tanh / GELU-tanh / online vocab verification.
f32ZeroBits : Bits32
f32ZeroBits = 0x00000000

f32HalfBits : Bits32
f32HalfBits = 0x3F000000

f32OneBits : Bits32
f32OneBits = 0x3F800000

f32TwoBits : Bits32
f32TwoBits = 0x40000000

f32NegTwoBits : Bits32
f32NegTwoBits = 0xC0000000

f32NegInfBits : Bits32
f32NegInfBits = 0xFF800000

f32GeluCoeffBits : Bits32
f32GeluCoeffBits = 0x3D372713

f32Sqrt2OverPiBits : Bits32
f32Sqrt2OverPiBits = 0x3F4C422A

int32MaxVal : Integer
int32MaxVal = 2147483647

constF32Bits : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
               Nat -> RegionId -> UOpId -> Maybe Bits32
constF32Bits nm rmMap rLim useRgn u = do
  nd <- SM.lookup u nm
  guard (nd.ty == TF32 && rgnIsDescOf rmMap rLim useRgn nd.home)
  case (nd.instr, nd.src) of
    (InstCast CastNumNarrow, [c64Id]) => do
      c64 <- SM.lookup c64Id nm
      guard (c64.ty == TF64 && rgnIsDescOf rmMap rLim useRgn c64.home)
      InstConst (CF64 b) <- pure c64.instr | _ => Nothing
      Just (f64BitsToF32Bits b)
    (InstCast CastBitcast, [c32Id]) => do
      c32 <- SM.lookup c32Id nm
      guard (rgnIsDescOf rmMap rLim useRgn c32.home)
      InstConst (CBits W32 _ raw) <- pure c32.instr | _ => Nothing
      Just (cast {to = Bits32} (maskBits W32 raw))
    _ => Nothing

data SignPolarity = PolNonNeg | PolNeg

Eq SignPolarity where
  PolNonNeg == PolNonNeg = True
  PolNeg    == PolNeg    = True
  _         == _         = False

||| Structurally verify an overflow-safe FP32 `tanh(u)` DAG rooted at `thId`
||| using negative-exponent `exp(-2|u|)` guarded by `OpWhere`, returning `Just u`.
||| Shared by `matchGeGluTanhDag` and `FormOnlineVocabStage1` softcap verification.
matchOverflowSafeTanh : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                        Nat -> RegionId -> UOpId -> Maybe UOpId
matchOverflowSafeTanh nm rmMap rLim useRgn thId = do
  thNd <- f32Dom thId
  (InstWhere, [condTh, thT, thF]) <- pure (thNd.instr, thNd.src) | _ => Nothing
  (tId, thPol) <-
    if isFNegOf thF thT
      then Just (thT, PolNonNeg)
      else if isFNegOf thT thF
        then Just (thF, PolNeg)
        else Nothing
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
  guard (matchSignCond condTh uId == Just thPol)
  guard (matchSignCond condA uId == Just aPol)
  pure uId
  where
    f32Dom : UOpId -> Maybe UOpNode
    f32Dom u = do
      nd <- SM.lookup u nm
      guard (nd.ty == TF32 && rgnIsDescOf rmMap rLim useRgn nd.home)
      pure nd

    hasConst : Bits32 -> UOpId -> Bool
    hasConst target u = constF32Bits nm rmMap rLim useRgn u == Just target

    isFNegOf : UOpId -> UOpId -> Bool
    isFNegOf negId posId = fromMaybe False $ do
      nd <- f32Dom negId
      pure (nd.instr == InstAlu AluFNeg && nd.src == [posId])

    matchSignCond : UOpId -> UOpId -> Maybe SignPolarity
    matchSignCond condId xId = do
      nd <- SM.lookup condId nm
      guard (nd.ty == TBool && rgnIsDescOf rmMap rLim useRgn nd.home)
      case (nd.instr, nd.src) of
        (InstAlu AluFLe, [a, b]) =>
          if hasConst f32ZeroBits a && b == xId then Just PolNonNeg
          else if a == xId && hasConst f32ZeroBits b then Just PolNeg
          else Nothing
        (InstAlu AluFLt, [a, b]) =>
          if hasConst f32ZeroBits a && b == xId then Just PolNonNeg
          else if a == xId && hasConst f32ZeroBits b then Just PolNeg
          else Nothing
        _ => Nothing

    matchTwoX : UOpId -> Maybe UOpId
    matchTwoX u = do
      nd <- f32Dom u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      if hasConst f32TwoBits a
        then Just b
        else if hasConst f32TwoBits b
          then Just a
          else Nothing

    matchNegTwoX : UOpId -> Maybe UOpId
    matchNegTwoX u = do
      nd <- f32Dom u
      case (nd.instr, nd.src) of
        (InstAlu AluFNeg, [posId]) => matchTwoX posId
        (InstAlu AluFMul, [a, b]) =>
          if hasConst f32NegTwoBits a then Just b
          else if hasConst f32NegTwoBits b then Just a
          else if hasConst f32TwoBits a then do
            bn <- f32Dom b
            (InstAlu AluFNeg, [orig]) <- pure (bn.instr, bn.src) | _ => Nothing
            Just orig
          else if hasConst f32TwoBits b then do
            an <- f32Dom a
            (InstAlu AluFNeg, [orig]) <- pure (an.instr, an.src) | _ => Nothing
            Just orig
          else Nothing
        _ => Nothing

    matchNegTwoAbs : UOpId -> Maybe (UOpId, UOpId, SignPolarity)
    matchNegTwoAbs aId =
      (do aNd <- f32Dom aId
          (InstWhere, [cA, aT, aF]) <- pure (aNd.instr, aNd.src) | _ => Nothing
          (do u1 <- matchNegTwoX aT
              u2 <- matchTwoX aF
              guard (u1 == u2)
              pure (u1, cA, PolNonNeg))
            <|> (do u1 <- matchTwoX aT
                    u2 <- matchNegTwoX aF
                    guard (u1 == u2)
                    pure (u1, cA, PolNeg)))
        <|> (do absId <- matchNegTwoX aId
                absNd <- f32Dom absId
                (InstWhere, [cA, aT, aF]) <- pure (absNd.instr, absNd.src) | _ => Nothing
                if isFNegOf aF aT
                  then Just (aT, cA, PolNonNeg)
                  else if isFNegOf aT aF
                    then Just (aF, cA, PolNeg)
                    else Nothing)

||| Structurally verify the complete overflow-safe FP32 GeGLU-tanh DAG rooted at
||| `coreValId` against `(gateId, upId)`:
||| `0.5f * g * (1.0f + tanh(sqrt(2/pi)f * (g + 0.044715f * g^3))) * u`
||| with `tanh(z)` evaluated via negative-exponent `exp(-2|z|)` guarded by `OpWhere`.
matchGeGluTanhDag : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                    Nat -> RegionId -> UOpId -> UOpId -> UOpId -> Either ContractionReject ()
matchGeGluTanhDag nm rmMap rLim rnId gateId upId coreValId =
  case matchAll of
    Just () => Right ()
    Nothing => Left (RejectUnsupportedEpilogue "paired reductions must feed exact overflow-safe FP32 GeGLU-tanh DAG")
  where
    f32Node : UOpId -> Maybe UOpNode
    f32Node u = do
      nd <- SM.lookup u nm
      guard (nd.home == rnId && nd.ty == TF32)
      pure nd

    hasConst : Bits32 -> UOpId -> Bool
    hasConst target u = constF32Bits nm rmMap rLim rnId u == Just target

    tryBoth : (UOpId -> UOpId -> Maybe a) -> UOpId -> UOpId -> Maybe a
    tryBoth f a b = f a b <|> f b a

    isGateSq : UOpId -> Bool
    isGateSq u = fromMaybe False $ do
      nd <- f32Node u
      pure (nd.instr == InstAlu AluFMul && nd.src == [gateId, gateId])

    isGateCube : UOpId -> Bool
    isGateCube u = fromMaybe False $ do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      pure ((b == gateId && isGateSq a) || (a == gateId && isGateSq b))

    isCoeffCube : UOpId -> Bool
    isCoeffCube u = fromMaybe False $ do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      pure ((hasConst f32GeluCoeffBits a && isGateCube b)
            || (hasConst f32GeluCoeffBits b && isGateCube a))

    isInnerCubic : UOpId -> Bool
    isInnerCubic u = fromMaybe False $ do
      nd <- f32Node u
      case (nd.instr, nd.src) of
        (InstAlu AluFAdd, [a, b]) =>
          pure ((a == gateId && isCoeffCube b) || (b == gateId && isCoeffCube a))
        (InstAlu AluFma, [a, b, c]) =>
          pure (c == gateId
                && ((hasConst f32GeluCoeffBits a && isGateCube b)
                    || (hasConst f32GeluCoeffBits b && isGateCube a)))
        _ => Nothing

    isScaledZ : UOpId -> Bool
    isScaledZ u = fromMaybe False $ do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      pure ((hasConst f32Sqrt2OverPiBits a && isInnerCubic b)
            || (hasConst f32Sqrt2OverPiBits b && isInnerCubic a))

    isHalfGate : UOpId -> Bool
    isHalfGate u = fromMaybe False $ do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      pure ((hasConst f32HalfBits a && b == gateId) || (hasConst f32HalfBits b && a == gateId))

    matchOnePlusTanh : UOpId -> Maybe ()
    matchOnePlusTanh u = do
      nd <- f32Node u
      (InstAlu AluFAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      thId <- if hasConst f32OneBits a
                then Just b
                else if hasConst f32OneBits b
                  then Just a
                  else Nothing
      zId <- matchOverflowSafeTanh nm rmMap rLim rnId thId
      guard (isScaledZ zId)

    matchGateTimesOnePlusTanh : UOpId -> Maybe ()
    matchGateTimesOnePlusTanh u = do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      tryBoth (\g, o => do guard (g == gateId); matchOnePlusTanh o) a b

    matchGeluG : UOpId -> Maybe ()
    matchGeluG u = do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      tryBoth (\h, o => do guard (isHalfGate h); matchOnePlusTanh o) a b
        <|> tryBoth (\c, go => do guard (hasConst f32HalfBits c); matchGateTimesOnePlusTanh go) a b

    matchAll : Maybe ()
    matchAll = do
      topNd <- f32Node coreValId
      (InstAlu AluFMul, [a, b]) <- pure (topNd.instr, topNd.src) | _ => Nothing
      tryBoth (\geluId, uId => do guard (uId == upId); matchGeluG geluId) a b

-- 3b. Unified Structural Contraction Boundary Parser

meetFpContract : FpContract -> FpContract -> FpContract
meetFpContract a b = MkFpContract
  (a.allowFma && b.allowFma)
  (a.allowReassoc && b.allowReassoc)
  (a.allowScaleFactor && b.allowScaleFactor)
  (a.allowApproxMath && b.allowApproxMath)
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

productDesc : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> VerifiedProdBody ->
              Maybe Nat -> Nat -> UOpId -> Ty -> ContractionForm -> FpContract -> ContractionDesc
productDesc nm m n b off slot pitch out form fp =
  MkContractionDesc m n b.kExt b.lhsAff.strideId pitch b.rhsStorage off
    (constNatHint nm m) (constNatHint nm n) (constNatHint nm b.kExt)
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
       (InstConst (CF64 0), []) => z.ty == TF64
       (InstCast CastNumNarrow, [u]) =>
         case SM.lookup u nm of
           Just c => isFloatTy z.ty && c.ty == TF64 && c.instr == InstConst (CF64 0)
                     && rgnIsDescOf rm rLim useRgn c.home
           Nothing => False
       (InstCast CastBitcast, [u]) =>
         case SM.lookup u nm of
           Just c =>
             rgnIsDescOf rm rLim useRgn c.home
             && case (z.ty, c.instr) of
                  (TF64,  InstConst (CBits W64 _ raw)) => maskBits W64 raw == 0
                  (TF32,  InstConst (CBits W32 _ raw)) => maskBits W32 raw == 0
                  (TF16,  InstConst (CBits W16 _ raw)) => maskBits W16 raw == 0
                  (TBF16, InstConst (CBits W16 _ raw)) => maskBits W16 raw == 0
                  _ => False
           Nothing => False
       _ => False

||| Parse and structurally verify a dense contraction (standard row-major,
||| transposed RHS `B[N, K]`, tile-blocked `RhsBlockedN`, explicit opt-in
||| `BF16 -> F32 -> F16 -> F32` input rounding, post-reduction narrowing cast,
||| arbitrary positive strides, optional CPU `rowOffSlot`, fused paired
||| GateUp + overflow-safe FP32 GeGLU-tanh, or fused OnlineVocab Stage-1)
||| once at the boundary, retaining the exact rounded F32 seed bits.
||| Enforces full region-tree bijection and complete side-effect spine closure.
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
      guard (maybe True (== p.argMode) mode &&
             (p.argTy == TLArray 1 el || p.argTy == TArray 1 el))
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
                         (TF16, _, _) => pure (mid, InputExact)
                         (TBF16, _, _) => pure (mid, InputExact)
                         _ => Nothing
                     _ => Just (v, InputExact)
      guard (ld.instr == InstLoad && ld.home == kr)
      pure (ld, rnd)

    checkStaticGe : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> Bool
    checkStaticGe nm strideId minId =
      case (constI64InMap nm strideId, constI64InMap nm minId) of
        (Just sV, Just mV) => sV >= mV
        _                  => True

    checkStaticSumGe : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> UOpId -> Bool
    checkStaticSumGe nm strideId aId bId =
      case (constI64InMap nm strideId, constI64InMap nm aId, constI64InMap nm bId) of
        (Just sV, Just aV, Just bV) => sV >= aV + bV
        _                           => True

    unaccountedLoadErr : UOpNode -> ContractionReject
    unaccountedLoadErr ld =
      case lookupRegion fg.root fg.regions >>= (\r => head' ld.src >>= rootSlot r) of
        Just sl => RejectUnaccountedLoad sl
        Nothing => RejectUnsupportedEpilogue ("unaccounted load v" ++ show ld.nodeId)

    verifyProdBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                     RegionNode -> RegionNode -> UOpId -> (RegionId -> UOpId -> Maybe ColumnRead) ->
                     Maybe (UOpId, UOpId, Nat) -> UOpId ->
                     Either ContractionReject VerifiedProdBody
    verifyProdBody nm rm rLim root rn mp isColVarAt chunkHint redId = do
      let Just red = SM.lookup redId nm | Nothing => Left RejectNoContractionNest
      let Just step = viewReduction red | Nothing => Left RejectNoContractionNest
      let AcAdd = step.combiner | _ => Left RejectNoContractionNest
      let (kr, kExt, initId) = (step.bodyId, step.extent, step.seed)
      if red.home /= rn.rgnId || not (isDominatingExtent nm rm rLim root.rgnId rn.rgnId kExt)
        then Left RejectNoContractionNest
        else Right ()
      let Just seed = SM.lookup initId nm | Nothing => Left RejectNoContractionNest
      -- Each output receives its own seed once. Compound forms require +0.
      let bits = if red.ty == TF32 then constF32Bits nm rm rLim rn.rgnId initId
                 else if seed.ty == red.ty && zeroInit nm rm rLim rn.rgnId seed then Just 0
                 else Nothing
      let Just seedBits = bits
            | Nothing => Left (RejectUnsupportedEpilogue "reduction requires +0 or a constant F32 seed")
      let Just rk = SM.lookup kr rm | Nothing => Left RejectNoContractionNest
      let Just kp = singleInduction rk | Nothing => Left RejectNoContractionNest
      if rk.parent /= Just rn.rgnId || rk.kind /= RgnReduceBody
        then Left RejectNoContractionNest
        else Right ()
      let Just ret = SM.lookup rk.term nm | Nothing => Left RejectNoContractionNest
      let [pid] = ret.src | _ => Left RejectNoReductionMul
      if ret.home /= kr || ret.instr /= InstReturn then Left RejectNoContractionNest else Right ()
      let Just prod = SM.lookup pid nm | Nothing => Left RejectNoReductionMul
      let mulOp = if isFloatTy red.ty then AluFMul else AluMul
      let [aValId, bValId] = prod.src | _ => Left RejectNoReductionMul
      if prod.home /= kr || prod.ty /= red.ty || prod.instr /= InstAlu mulOp
        then Left RejectNoReductionMul
        else Right ()
      let Just (ld1, rnd1) = productLoad nm kr red.ty aValId
            | Nothing => Left (RejectMissingOperand "lhs")
      let Just (ld2, rnd2) = productLoad nm kr red.ty bValId
            | Nothing => Left (RejectMissingOperand "rhs")
      if ld1.nodeId == ld2.nodeId || ld1.ty /= ld2.ty || rnd1 /= rnd2
        then Left (RejectMissingOperand "distinct homogeneous operand loads")
        else Right ()
      if rk.stmts /= [ld1.nodeId, ld2.nodeId] && rk.stmts /= [ld2.nodeId, ld1.nodeId]
        then case find (\sid => sid /= ld1.nodeId && sid /= ld2.nodeId) rk.stmts >>= (\sid => SM.lookup sid nm) of
               Just extra =>
                 if extra.op == OpLoad || extra.op == OpArrayIndex
                   then Left (unaccountedLoadErr extra)
                   else Left (RejectUnsupportedEpilogue ("extra statement " ++ opName extra.op ++ " in reduction body"))
               Nothing => Left (RejectUnsupportedEpilogue "reduction body statement spine mismatch")
        else Right ()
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
            let isColVar : UOpId -> Bool
                isColVar u = isColVarAt kr u == Just domain
                -- A factored block index derived from chunk and lane
                -- without a select also reads the final padded lanes.
                split = if domain == WholeChunks then chunkHint else Nothing
            (do aff <- parseAffine2DWith nm rm rLim root.rgnId kr (== kp) isColVar ixId
                guard (isNothing aff.rowShift)
                pure (sl, RhsStrided False aff.strideId, aff.colShift))
              <|> (do aff <- parseAffine2DWith nm rm rLim root.rgnId kr isColVar (== kp) ixId
                      guard (isNothing aff.colShift)
                      pure (sl, RhsStrided True aff.strideId, aff.rowShift))
              <|> (do (bnVal, blkShift) <- parseBlockedRhsIndex nm rm rLim root.rgnId kr kp isColVar split kExt ixId
                      pure (sl, RhsBlockedN bnVal, blkShift))
          matchRhs : UOpNode -> Maybe (ColumnRead, Nat, RhsStorage UOpId, Maybe UOpId)
          matchRhs ld = map (LogicalColumns,) (matchColumn ld LogicalColumns)
                    <|> map (WholeChunks,) (matchColumn ld WholeChunks)
          matched : Maybe ((Nat, Affine2D), (ColumnRead, Nat, RhsStorage UOpId, Maybe UOpId))
          matched =
            (do l <- matchLhs ld1; r <- matchRhs ld2; pure (l, r))
              <|> (do l <- matchLhs ld2; r <- matchRhs ld1; pure (l, r))
      let Just ((lhsSlot, lhsAff), (rhsRead, rhsSlot, rhsStor, rhsNShift)) = matched
            | Nothing => Left (RejectMissingOperand "lhs/rhs affine or blocked index")
      if lhsSlot == rhsSlot
        then Left (RejectMissingOperand "distinct lhs/rhs buffers")
        else Right ()
      Right (MkVerifiedProdBody redId seedBits rk kExt step.accTy ld1.ty rnd1
             (foldArithmetic step.permission) lhsSlot lhsAff rhsSlot rhsStor rhsNShift rhsRead)

    hasDupRgn : List RegionId -> Bool
    hasDupRgn = go SS.empty
      where
        go : SS.SortedSet RegionId -> List RegionId -> Bool
        go _ [] = False
        go seen (r :: rs) = if SS.contains r seen then True else go (SS.insert r seen) rs

    checkRegionAndNodeClosure : SM.SortedMap UOpId UOpNode -> RegionNode -> RegionNode -> RegionNode ->
                                List RegionNode -> Either ContractionReject ()
    checkRegionAndNodeClosure nm root rm rn rks =
      let expRgnIds : List RegionId = root.rgnId :: rm.rgnId :: rn.rgnId :: map (.rgnId) rks
          expRgnSet = foldl (\s, r => SS.insert r s) SS.empty expRgnIds
          actRgnSet = foldl (\s, r => SS.insert r.rgnId s) SS.empty fg.regions
          accIds : List UOpId =
            root.stmts ++ rm.stmts ++ rn.stmts ++ concatMap (.stmts) rks
            ++ (root.term :: rm.term :: rn.term :: map (.term) rks)
          accSet = foldl (\s, u => SS.insert u s) SS.empty accIds
      in if hasDupRgn expRgnIds
            || length fg.regions /= length expRgnIds
            || not (all (\r => SS.contains r.rgnId expRgnSet) fg.regions)
            || not (all (\eid => SS.contains eid actRgnSet) expRgnIds)
           then Left (RejectUnsupportedEpilogue "unexpected region structure in contraction graph")
           else checkNodes expRgnSet accSet fg.nodes
      where
        isTrackedOp : Op -> Bool
        isTrackedOp op =
          opRole op /= RolePure
          || op == OpArrayIndex
          || op == OpArrayView
          || op == OpField
          || op == OpTag

        checkNodes : SS.SortedSet RegionId -> SS.SortedSet UOpId -> List UOpNode -> Either ContractionReject ()
        checkNodes _ _ [] = Right ()
        checkNodes expRgnSet accSet (nd :: rest) =
          if not (SS.contains nd.home expRgnSet) then
            Left (RejectUnsupportedEpilogue ("node v" ++ show nd.nodeId ++ " outside contraction regions"))
          else if isTrackedOp nd.op && not (SS.contains nd.nodeId accSet) then
            case nd.op of
              OpLoad       => Left (unaccountedLoadErr nd)
              OpArrayIndex => Left (unaccountedLoadErr nd)
              _            => Left (RejectUnsupportedEpilogue ("unaccounted non-pure op " ++ opName nd.op ++ " at v" ++ show nd.nodeId))
          else checkNodes expRgnSet accSet rest

    parseRangeChild : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                      RegionId -> RegionNode -> Either ContractionReject (UOpId, RegionNode, UOpId)
    parseRangeChild nm rm rLim rootId parent = do
      let [rid] = parent.stmts | _ => Left RejectNoContractionNest
      let Just rNd = SM.lookup rid nm | Nothing => Left RejectNoContractionNest
      let InstRange ax bodyId = rNd.instr | _ => Left RejectNoContractionNest
      let [ext] = rNd.src | _ => Left RejectNoContractionNest
      if rNd.home /= parent.rgnId
         || (ax /= AxisLoop && ax /= AxisGlobal)
         || not (isDominatingExtent nm rm rLim rootId parent.rgnId ext)
        then Left RejectNoContractionNest
        else Right ()
      let Just child = SM.lookup bodyId rm | Nothing => Left RejectNoContractionNest
      let Just iv = singleInduction child | Nothing => Left RejectNoContractionNest
      if child.parent /= Just parent.rgnId || child.kind /= RgnRangeBody || not (unitReturn nm child)
        then Left RejectNoContractionNest
        else Right (ext, child, iv)

    unwrapSingleStore : SM.SortedMap UOpId UOpNode -> RegionId -> UOpId -> Ty -> UOpId ->
                        Either ContractionReject Ty
    unwrapSingleStore nm rnId coreValId coreTy stValId =
      if stValId == coreValId then Right coreTy
      else case SM.lookup stValId nm of
        Just nd =>
          if nd.home == rnId && nd.instr == InstCast CastNumNarrow && nd.src == [coreValId]
             && coreTy == TF32 && (nd.ty == TF16 || nd.ty == TBF16)
            then Right nd.ty
            else Left (RejectUnsupportedEpilogue "expected direct store or TF32->TF16/TBF16 narrowing cast")
        Nothing => Left RejectNoOutputStore

    unwrapGeGluStore : SM.SortedMap UOpId UOpNode -> RegionId -> UOpId ->
                       Either ContractionReject (UOpId, Ty)
    unwrapGeGluStore nm rnId stValId =
      case SM.lookup stValId nm of
        Nothing => Left RejectNoOutputStore
        Just nd =>
          if nd.ty == TF32 then Right (stValId, TF32)
          else if nd.home == rnId && nd.instr == InstCast CastNumNarrow
                  && (nd.ty == TF16 || nd.ty == TBF16) then
            case nd.src of
              [innerCore] => Right (innerCore, nd.ty)
              _           => Left (RejectUnsupportedEpilogue "malformed output narrowing cast")
          else Left (RejectUnsupportedEpilogue "expected FP32 GeGLU store or TF32->TF16/TBF16 narrowing cast")

    resolveRowOff : RegionNode -> Maybe UOpId -> Maybe UOpId ->
                    Either ContractionReject (Maybe Nat)
    resolveRowOff _ Nothing Nothing = Right Nothing
    resolveRowOff root (Just u) (Just v) =
      if u /= v then Left (RejectMissingOperand "mismatched row offset between lhs and output")
      else case rootSlot root u of
             Just sl => Right (Just sl)
             Nothing => Left (RejectMissingOperand "non-param row offset")
    resolveRowOff _ _ _ =
      Left (RejectMissingOperand "mismatched row offset between lhs and output")

    -- Stage-1 Fused Tiled Online Vocabulary Projection + Per-Chunk Stats Verifier

    isConstBoolDom : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                     Nat -> RegionId -> Bool -> UOpId -> Bool
    isConstBoolDom nm rm rLim useRgn target u = fromMaybe False $ do
      nd <- SM.lookup u nm
      guard (nd.ty == TBool && rgnIsDescOf rm rLim useRgn nd.home)
      pure (nd.instr == InstConst (CBool target))

    constI32Dom : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                  Nat -> RegionId -> UOpId -> Maybe Integer
    constI32Dom nm rm rLim useRgn u = do
      nd <- SM.lookup u nm
      guard (nd.ty == TInt W32 Signed && rgnIsDescOf rm rLim useRgn nd.home)
      InstConst (CBits W32 Signed raw) <- pure nd.instr | _ => Nothing
      Just (interpBits W32 Signed raw)

    isZeroIntDom : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                   Nat -> RegionId -> Ty -> UOpId -> Bool
    isZeroIntDom nm rm rLim useRgn expectedTy u = fromMaybe False $ do
      nd <- SM.lookup u nm
      guard (nd.ty == expectedTy && rgnIsDescOf rm rLim useRgn nd.home)
      case (expectedTy, nd.instr) of
        (TInt w s, InstConst (CBits cw cs raw)) => pure (w == cw && s == cs && maskBits cw raw == 0)
        _ => pure False

    dedupUOpIds : List UOpId -> List UOpId
    dedupUOpIds = go SS.empty []
      where
        go : SS.SortedSet UOpId -> List UOpId -> List UOpId -> List UOpId
        go _    acc []        = reverse acc
        go seen acc (x :: xs) =
          if SS.contains x seen then go seen acc xs
          else go (SS.insert x seen) (x :: acc) xs

    flattenBoolAnd : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                     Nat -> RegionId -> Nat -> UOpId -> List UOpId
    flattenBoolAnd _  _  _    _      Z       u = [u]
    flattenBoolAnd nm rm rLim useRgn (S lim) u =
      case SM.lookup u nm of
        Just nd =>
          if nd.ty == TBool && rgnIsDescOf rm rLim useRgn nd.home then
            case (nd.instr, nd.src) of
              (InstWhere, [a, b, f]) =>
                if isConstBoolDom nm rm rLim useRgn False f
                  then flattenBoolAnd nm rm rLim useRgn lim a
                       ++ flattenBoolAnd nm rm rLim useRgn lim b
                  else [u]
              _ => [u]
          else [u]
        Nothing => [u]

    unwrapWhereChain : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                       Nat -> RegionId -> (UOpId -> Bool) -> Nat -> UOpId -> (List UOpId, UOpId)
    unwrapWhereChain _  _  _    _      _      Z       u = ([], u)
    unwrapWhereChain nm rm rLim useRgn isFb (S lim) u =
      case SM.lookup u nm of
        Just nd =>
          if rgnIsDescOf rm rLim useRgn nd.home then
            case (nd.instr, nd.src) of
              (InstWhere, [c, tVal, fVal]) =>
                if isFb fVal then
                  let (cs, core) = unwrapWhereChain nm rm rLim useRgn isFb lim tVal
                  in (c :: cs, core)
                else ([], u)
              _ => ([], u)
          else ([], u)
        Nothing => ([], u)

    isExactChunkCol : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                      RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Bool
    isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC u =
      case parseAffine2D nm rm rLim rootId useRgn pChunk pC u of
        Just aff => isNothing aff.rowShift && isNothing aff.colShift && eqExtent nm aff.strideId cChunkCols
        Nothing  => False

    matchInBounds : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                    RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe (UOpId, UOpId)
    matchInBounds nm rm rLim rootId useRgn pChunk cChunkCols pC condId = do
      nd <- SM.lookup condId nm
      guard (nd.ty == TBool && rgnIsDescOf rm rLim useRgn nd.home)
      (InstAlu AluSLt, [lhs, rhs]) <- pure (nd.instr, nd.src) | _ => Nothing
      guard (isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC lhs)
      guard (isDominatingPosInt nm rm rLim rootId useRgn rhs)
      pure (lhs, rhs)

    stage1Column : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                   RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe ColumnRead
    stage1Column nm rm rLim rootId useRgn pChunk cChunkCols pC colId vExt candId =
      if candId == colId || isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC candId
        then Just WholeChunks
        else do
           nd <- SM.lookup candId nm
           guard (nd.ty == TInt W64 Signed && rgnIsDescOf rm rLim useRgn nd.home)
           (InstWhere, [cId, tVal, fVal]) <- pure (nd.instr, nd.src) | _ => Nothing
           (_, cV) <- matchInBounds nm rm rLim rootId useRgn pChunk cChunkCols pC cId
           guard (eqExtent nm cV vExt)
           guard (tVal == colId || isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC tVal)
           guard (domConstI64 nm rm rLim useRgn fVal == Just 0)
           pure LogicalColumns

    matchMaskOk : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                  RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                  UOpId -> Maybe ((Nat, ColumnRead), UOpId)
    matchMaskOk nm rm rLim root bodyRgn pChunk cChunkCols pC colId vExt condId = do
      nd <- SM.lookup condId nm
      guard (nd.ty == TBool && rgnIsDescOf rm rLim bodyRgn nd.home)
      case (nd.instr, nd.src) of
        (InstAlu AluNe, [a, b]) => checkPair a b <|> checkPair b a
        (InstAlu AluNot, [eqId]) => do
          eqNd <- SM.lookup eqId nm
          guard (eqNd.ty == TBool && rgnIsDescOf rm rLim bodyRgn eqNd.home)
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
            (TInt W8 Unsigned, InstLoad, _) => do
              guard (un.home == bodyRgn)
              pure (un, TInt W8 Unsigned)
            (TInt W32 Signed, InstLoad, _) => do
              guard (un.home == bodyRgn)
              pure (un, TInt W32 Signed)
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
                          RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> List UOpId ->
                          Maybe ParsedValid
    parseValidConjuncts nm rm rLim root bodyRgn pChunk cChunkCols pC [c] = do
      (colId, vExt) <- matchInBounds nm rm rLim root.rgnId bodyRgn pChunk cChunkCols pC c
      pure (MkParsedValid colId vExt Nothing Nothing)
    parseValidConjuncts nm rm rLim root bodyRgn pChunk cChunkCols pC [c1, c2] =
      tryOrder c1 c2 <|> tryOrder c2 c1
      where
        tryOrder : UOpId -> UOpId -> Maybe ParsedValid
        tryOrder ibC mkC = do
          (colId, vExt) <- matchInBounds nm rm rLim root.rgnId bodyRgn pChunk cChunkCols pC ibC
          (mSlot, mLd) <- matchMaskOk nm rm rLim root bodyRgn pChunk cChunkCols pC colId vExt mkC
          pure (MkParsedValid colId vExt (Just mSlot) (Just mLd))
    parseValidConjuncts _ _ _ _ _ _ _ _ _ = Nothing

    unwrapOptMaskedLogit : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                           RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> ParsedValid ->
                           UOpId -> Maybe UOpId
    unwrapOptMaskedLogit nm rm rLim root bodyRgn pChunk cChunkCols pC pv u =
      let isNegInf : UOpId -> Bool
          isNegInf x = constF32Bits nm rm rLim bodyRgn x == Just f32NegInfBits
      in let (conds, core) = unwrapWhereChain nm rm rLim bodyRgn isNegInf 4 u
      in if isNil conds then Just u
         else do
           let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim bodyRgn 4) conds)
           pv2 <- parseValidConjuncts nm rm rLim root bodyRgn pChunk cChunkCols pC flat
           guard (eqExtent nm pv2.vExt pv.vExt && pv2.maskSlot == pv.maskSlot && pv2.maskLdId == pv.maskLdId)
           pure core

    matchExpZMinusMax : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                        RegionId -> UOpId -> UOpId -> Maybe UOpId
    matchExpZMinusMax nm rm rLim bodyRgn rMaxId u = do
      eNd <- SM.lookup u nm
      guard (eNd.home == bodyRgn && eNd.ty == TF32 && eNd.instr == InstAlu AluExp)
      [argId] <- pure eNd.src | _ => Nothing
      argNd <- SM.lookup argId nm
      guard (argNd.home == bodyRgn && argNd.ty == TF32)
      case (argNd.instr, argNd.src) of
        (InstAlu AluFSub, [zCand, mId]) => do
          guard (mId == rMaxId)
          pure zCand
        (InstAlu AluFNeg, [subId]) => do
          subNd <- SM.lookup subId nm
          guard (subNd.home == bodyRgn && subNd.ty == TF32)
          (InstAlu AluFSub, [mId, zCand]) <- pure (subNd.instr, subNd.src) | _ => Nothing
          guard (mId == rMaxId)
          pure zCand
        _ => Nothing

    matchMaxMinusZ : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                     RegionId -> UOpId -> UOpId -> Maybe UOpId
    matchMaxMinusZ nm rm rLim bodyRgn rMaxId u = do
      nd <- SM.lookup u nm
      guard (nd.home == bodyRgn && nd.ty == TF32)
      case (nd.instr, nd.src) of
        (InstAlu AluFSub, [mId, zCand]) => do
          guard (mId == rMaxId)
          pure zCand
        (InstAlu AluFNeg, [subId]) => do
          subNd <- SM.lookup subId nm
          guard (subNd.home == bodyRgn && subNd.ty == TF32)
          (InstAlu AluFSub, [zCand, mId]) <- pure (subNd.instr, subNd.src) | _ => Nothing
          guard (mId == rMaxId)
          pure zCand
        _ => Nothing

    parseSoftcapCond : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                       RegionNode -> RegionId -> UOpId -> Maybe (Nat, UOpId, Bool)
    parseSoftcapCond nm rm rLim root bodyRgn condId = do
      cNd <- SM.lookup condId nm
      guard (cNd.ty == TBool && rgnIsDescOf rm rLim bodyRgn cNd.home)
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
      candId == capId
      || fromMaybe False (do
           nd <- SM.lookup candId nm
           guard (nd.ty == TF32 && rgnIsDescOf rm rLim bodyRgn nd.home)
           (InstWhere, [cId, tVal, fVal]) <- pure (nd.instr, nd.src) | _ => Nothing
           (_, cCap, isGt) <- parseSoftcapCond nm rm rLim root bodyRgn cId
           guard (cCap == capId)
           if isGt
             then pure (tVal == capId && constF32Bits nm rm rLim bodyRgn fVal == Just f32OneBits)
             else pure (fVal == capId && constF32Bits nm rm rLim bodyRgn tVal == Just f32OneBits))

    parseLogitExpr : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                     RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> UOpId ->
                     ParsedValid -> UOpId -> Either ContractionReject ParsedLogit
    parseLogitExpr nm rm rLim root bodyRgn mp pChunk cChunkCols pC pv zLogitId = do
      let Just zNd = SM.lookup zLogitId nm
            | Nothing => Left (RejectUnsupportedEpilogue "missing stage-1 logit node")
      let (InstWhere, [condCap, armT, armF]) = (zNd.instr, zNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 logit must be softcap-guarded via where (pSoftcap > 0)")
      if zNd.home /= bodyRgn.rgnId || zNd.ty /= TF32
        then Left (RejectUnsupportedEpilogue "stage-1 softcap where must produce TF32 in chunk body")
        else Right ()
      let Just (scSlot, capId, isGt) = parseSoftcapCond nm rm rLim root bodyRgn.rgnId condCap
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 softcap requires Borrow TF32 pSoftcap > 0.0f guard")
      let (cappedId, zScaledId) = if isGt then (armT, armF) else (armF, armT)
      let Just capNd = SM.lookup cappedId nm
            | Nothing => Left (RejectUnsupportedEpilogue "missing softcap product")
      let (InstAlu AluFMul, [cmA, cmB]) = (capNd.instr, capNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 softcap must compute pSoftcap * tanh(z / pSoftcap)")
      if capNd.home /= bodyRgn.rgnId || capNd.ty /= TF32
        then Left (RejectUnsupportedEpilogue "stage-1 softcap product must be TF32 in chunk body")
        else Right ()
      let thCand : Maybe UOpId =
            if isSoftcapOrSafe nm rm rLim root bodyRgn.rgnId capId cmA then Just cmB
            else if isSoftcapOrSafe nm rm rLim root bodyRgn.rgnId capId cmB then Just cmA
            else Nothing
      let Just thId = thCand
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 softcap must multiply tanh by pSoftcap")
      let Just tanhArgId = matchOverflowSafeTanh nm rm rLim bodyRgn.rgnId thId
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 softcap requires overflow-safe FP32 tanh DAG")
      let Just argNd = SM.lookup tanhArgId nm
            | Nothing => Left (RejectUnsupportedEpilogue "missing softcap tanh argument")
      let (InstAlu AluFDiv, [divNum, divDen]) = (argNd.instr, argNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 softcap tanh argument must be z / pSoftcap")
      if argNd.home /= bodyRgn.rgnId || argNd.ty /= TF32 || divNum /= zScaledId
         || not (isSoftcapOrSafe nm rm rLim root bodyRgn.rgnId capId divDen)
        then Left (RejectUnsupportedEpilogue "stage-1 softcap tanh argument must divide scaled logit by pSoftcap")
        else Right ()
      let Just scNd = SM.lookup zScaledId nm
            | Nothing => Left (RejectUnsupportedEpilogue "missing invTemp-scaled logit")
      let (InstAlu AluFMul, [smA, smB]) = (scNd.instr, scNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 logit must scale dot product by pInvTemp")
      if scNd.home /= bodyRgn.rgnId || scNd.ty /= TF32
        then Left (RejectUnsupportedEpilogue "stage-1 invTemp scaling must be TF32 in chunk body")
        else Right ()
      let invTCand : Maybe (Nat, UOpId) =
            (do sl <- scalarParamSlot root Borrow TF32 smA; pure (sl, smB))
              <|> (do sl <- scalarParamSlot root Borrow TF32 smB; pure (sl, smA))
      let Just (invTSlot, dotId) = invTCand
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 logit requires Borrow TF32 pInvTemp scaling")
      let colPred : RegionId -> UOpId -> Maybe ColumnRead
          colPred r u = stage1Column nm rm rLim root.rgnId r pChunk cChunkCols pC pv.colId pv.vExt u
          chunkHint : Maybe (UOpId, UOpId, Nat)
          chunkHint = do
            ccVal <- constI64InMap nm cChunkCols
            (bnVal, _) <- blockedShiftFor ccVal
            pure (pChunk, pC, bnVal)
      prod <- verifyProdBody nm rm rLim root bodyRgn mp colPred chunkHint dotId
      if prod.seedBits /= 0 then Left (RejectUnsupportedEpilogue "online reduction requires a +0 seed")
        else Right ()
      if prod.accTy /= TF32 || isJust prod.lhsAff.rowShift || isJust prod.rhsNShift
        then Left (RejectUnsupportedEpilogue "stage-1 dot product must accumulate in TF32 with unshifted indices")
        else Right ()
      if map Builtin.snd (nthList prod.lhsSlot fg.params) /= Just Borrow
        then Left (RejectMissingOperand "stage-1 LHS buffer must be Borrow")
        else Right ()
      if map Builtin.snd (nthList prod.rhsSlot fg.params) /= Just Borrow
        then Left (RejectMissingOperand "stage-1 RHS buffer must be Borrow")
        else Right ()
      Right (MkParsedLogit prod pv.vExt invTSlot scSlot pv.maskSlot)

    checkStage1BodyStmts : SM.SortedMap UOpId UOpNode -> RegionNode -> UOpId -> Maybe UOpId ->
                           Either ContractionReject ()
    checkStage1BodyStmts nm bodyRgn dotId mMaskLd =
      let ok = case mMaskLd of
                 Nothing  => bodyRgn.stmts == [dotId]
                 Just mLd => bodyRgn.stmts == [dotId, mLd] || bodyRgn.stmts == [mLd, dotId]
      in if ok then Right ()
         else case find (\sid => sid /= dotId && Just sid /= mMaskLd) bodyRgn.stmts >>= (\sid => SM.lookup sid nm) of
                Just extra =>
                  if extra.op == OpLoad || extra.op == OpArrayIndex
                    then Left (unaccountedLoadErr extra)
                    else Left (RejectUnsupportedEpilogue ("extra statement " ++ opName extra.op ++ " in stage-1 chunk body"))
                Nothing => Left (RejectUnsupportedEpilogue "stage-1 chunk body statement spine mismatch")

    verifyChunkReduceHdr : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                           RegionNode -> RegionNode -> AcOp -> Ty -> (UOpId -> Bool) -> UOpNode ->
                           Either ContractionReject ChunkReduceHdr
    verifyChunkReduceHdr nm rm rLim root rChunk reqAc reqTy seedOk redNd = do
      let Just step = viewReduction redNd | Nothing => Left RejectNoContractionNest
      let (bodyId, chunkExt, initId) = (step.bodyId, step.extent, step.seed)
      if redNd.home /= rChunk.rgnId || step.combiner /= reqAc || step.accTy /= reqTy
        then Left RejectNoContractionNest
        else Right ()
      let chunkFpc = foldArithmetic step.permission
      if not (mayReassociate step.permission && chunkFpc.allowApproxMath)
        then Left (RejectUnsupportedEpilogue "stage-1 chunk reductions require reassociation and approximate math")
        else Right ()
      if not (isDominatingPosInt nm rm rLim root.rgnId rChunk.rgnId chunkExt)
        then Left RejectNoContractionNest
        else Right ()
      if not (seedOk initId)
        then Left (RejectUnsupportedEpilogue "stage-1 chunk reduction has invalid identity seed")
        else Right ()
      let Just bodyRgn = SM.lookup bodyId rm | Nothing => Left RejectNoContractionNest
      let Just colP = singleInduction bodyRgn | Nothing => Left RejectNoContractionNest
      if bodyRgn.parent /= Just rChunk.rgnId || bodyRgn.kind /= RgnReduceBody
        then Left RejectNoContractionNest
        else Right ()
      let Just retNd = SM.lookup bodyRgn.term nm | Nothing => Left RejectNoContractionNest
      let [retValId] = retNd.src | _ => Left RejectNoContractionNest
      if retNd.home /= bodyId || retNd.instr /= InstReturn
        then Left RejectNoContractionNest
        else Right ()
      Right (MkChunkReduceHdr redNd bodyRgn colP chunkExt retValId chunkFpc)

    verifyMaxChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                         RegionNode -> UOpId -> UOpId -> ChunkReduceHdr ->
                         Either ContractionReject ParsedLogit
    verifyMaxChunkBody nm rm rLim root mp pChunk hdr = do
      let isNegInf : UOpId -> Bool
          isNegInf x = constF32Bits nm rm rLim hdr.bodyRgn.rgnId x == Just f32NegInfBits
      let (conds, zId) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isNegInf 4 hdr.retValId
      if isNil conds
        then Left (RejectUnsupportedEpilogue "stage-1 rMax body must mask invalid entries to -INFINITY")
        else Right ()
      let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) conds)
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rMax requires col < cV (and optional mask /= 0)")
      pl <- parseLogitExpr nm rm rLim root hdr.bodyRgn mp pChunk hdr.chunkExt hdr.colP pv zId
      checkStage1BodyStmts nm hdr.bodyRgn pl.prod.redId pv.maskLdId
      Right pl

    verifySumChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                         RegionNode -> UOpId -> UOpId -> UOpId -> ChunkReduceHdr ->
                         Either ContractionReject ParsedLogit
    verifySumChunkBody nm rm rLim root mp pChunk rMaxId hdr = do
      let isZeroF : UOpId -> Bool
          isZeroF x = constF32Bits nm rm rLim hdr.bodyRgn.rgnId x == Just f32ZeroBits
      let (conds, expId) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isZeroF 4 hdr.retValId
      if isNil conds
        then Left (RejectUnsupportedEpilogue "stage-1 rSum body must mask invalid entries to 0.0f")
        else Right ()
      let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) conds)
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rSum requires col < cV (and optional mask /= 0)")
      let Just zCand = matchExpZMinusMax nm rm rLim hdr.bodyRgn.rgnId rMaxId expId
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rSum body must compute exp(z - rMax)")
      let Just zId = unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv zCand
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rSum masked logit guard mismatch")
      pl <- parseLogitExpr nm rm rLim root hdr.bodyRgn mp pChunk hdr.chunkExt hdr.colP pv zId
      checkStage1BodyStmts nm hdr.bodyRgn pl.prod.redId pv.maskLdId
      Right pl

    verifyWChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                       RegionNode -> UOpId -> UOpId -> UOpId -> ChunkReduceHdr ->
                       Either ContractionReject ParsedLogit
    verifyWChunkBody nm rm rLim root mp pChunk rMaxId hdr = do
      let isZeroF : UOpId -> Bool
          isZeroF x = constF32Bits nm rm rLim hdr.bodyRgn.rgnId x == Just f32ZeroBits
      let (conds, mulId) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isZeroF 4 hdr.retValId
      if isNil conds
        then Left (RejectUnsupportedEpilogue "stage-1 rW body must mask invalid entries to 0.0f")
        else Right ()
      let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) conds)
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rW requires col < cV (and optional mask /= 0)")
      let Just mulNd = SM.lookup mulId nm | Nothing => Left (RejectUnsupportedEpilogue "missing stage-1 rW product")
      let (InstAlu AluFMul, [mA, mB]) = (mulNd.instr, mulNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 rW body must compute exp(z - rMax) * (rMax - z)")
      if mulNd.home /= hdr.bodyRgn.rgnId || mulNd.ty /= TF32
        then Left (RejectUnsupportedEpilogue "stage-1 rW product must be TF32 in chunk body")
        else Right ()
      let matchExpArm : UOpId -> Maybe UOpId
          matchExpArm armId =
            let (eConds, eCore) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isZeroF 4 armId
            in if isNil eConds
                 then matchExpZMinusMax nm rm rLim hdr.bodyRgn.rgnId rMaxId eCore
                 else do
                   let eFlat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) eConds)
                   pv2 <- parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP eFlat
                   guard (eqExtent nm pv2.vExt pv.vExt && pv2.maskSlot == pv.maskSlot && pv2.maskLdId == pv.maskLdId)
                   matchExpZMinusMax nm rm rLim hdr.bodyRgn.rgnId rMaxId eCore
          tryOrder : UOpId -> UOpId -> Maybe UOpId
          tryOrder expSide diffSide = do
            z1Cand <- matchExpArm expSide
            z2Cand <- matchMaxMinusZ nm rm rLim hdr.bodyRgn.rgnId rMaxId diffSide
            z1 <- unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv z1Cand
            z2 <- unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv z2Cand
            guard (z1 == z2)
            pure z1
      let Just zId = tryOrder mA mB <|> tryOrder mB mA
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rW body must compute exp(z - rMax) * (rMax - z)")
      pl <- parseLogitExpr nm rm rLim root hdr.bodyRgn mp pChunk hdr.chunkExt hdr.colP pv zId
      checkStage1BodyStmts nm hdr.bodyRgn pl.prod.redId pv.maskLdId
      Right pl

    verifyArgmaxChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                            RegionNode -> UOpId -> UOpId -> UOpId -> ChunkReduceHdr ->
                            Either ContractionReject ParsedLogit
    verifyArgmaxChunkBody nm rm rLim root mp pChunk rMaxId hdr = do
      let isI32Max : UOpId -> Bool
          isI32Max x = constI32Dom nm rm rLim hdr.bodyRgn.rgnId x == Just int32MaxVal
      let (conds, truncId) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isI32Max 4 hdr.retValId
      if isNil conds
        then Left (RejectUnsupportedEpilogue "stage-1 rArgmax body must mask non-max/invalid entries to INT32_MAX")
        else Right ()
      let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) conds)
      let Just (zCand, remConds) = extractEqMax [] flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rArgmax requires z == rMax predicate")
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP remConds
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rArgmax requires col < cV (and optional mask /= 0)")
      let Just tNd = SM.lookup truncId nm
            | Nothing => Left (RejectUnsupportedEpilogue "missing stage-1 rArgmax trunc32 col")
      let (InstCast CastTrunc, [colArg]) = (tNd.instr, tNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 rArgmax must select trunc32(col)")
      if tNd.ty /= TInt W32 Signed || not (rgnIsDescOf rm rLim hdr.bodyRgn.rgnId tNd.home)
         || isNothing (stage1Column nm rm rLim root.rgnId hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv.colId pv.vExt colArg)
        then Left (RejectUnsupportedEpilogue "stage-1 rArgmax trunc32 must truncate global col index")
        else Right ()
      let Just zId = unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv zCand
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rArgmax masked logit guard mismatch")
      pl <- parseLogitExpr nm rm rLim root hdr.bodyRgn mp pChunk hdr.chunkExt hdr.colP pv zId
      checkStage1BodyStmts nm hdr.bodyRgn pl.prod.redId pv.maskLdId
      Right pl
      where
        matchEqMax : UOpId -> Maybe UOpId
        matchEqMax cId = do
          nd <- SM.lookup cId nm
          guard (nd.ty == TBool && rgnIsDescOf rm rLim hdr.bodyRgn.rgnId nd.home)
          (InstAlu AluFEq, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
          if a == rMaxId
            then Just b
            else if b == rMaxId
              then Just a
              else Nothing

        extractEqMax : List UOpId -> List UOpId -> Maybe (UOpId, List UOpId)
        extractEqMax _ [] = Nothing
        extractEqMax revPref (c :: rest) =
          case matchEqMax c of
            Just zC => Just (zC, reverse revPref ++ rest)
            Nothing => extractEqMax (c :: revPref) rest

    verifyStage1Store : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                        RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> Ty ->
                        UOpNode -> Either ContractionReject (Nat, UOpId)
    verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks reqTy stNd = do
      let (InstStore, [bufId, ixId, _]) = (stNd.instr, stNd.src)
            | _ => Left RejectNoOutputStore
      if stNd.home /= rChunk.rgnId then Left RejectNoOutputStore else Right ()
      let Just outSlot = bufferSlot root (Just Unique) reqTy bufId
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 partial stat output must be a Unique buffer")
      let Just outAff = parseAffine2D nm rm rLim root.rgnId rChunk.rgnId mp pChunk ixId
            | Nothing => Left RejectNoOutputStore
      if isJust outAff.rowShift || isJust outAff.colShift || not (eqExtent nm outAff.strideId cNumChunks)
        then Left (RejectUnsupportedEpilogue "stage-1 output index must be pI * cNumChunks + pChunk")
        else Right (outSlot, outAff.strideId)

    sameParsedLogit : SM.SortedMap UOpId UOpNode -> ParsedLogit -> ParsedLogit -> Bool
    sameParsedLogit nm a b =
      eqExtent nm a.vExt b.vExt
      && a.invTempSlot == b.invTempSlot
      && a.softcapSlot == b.softcapSlot
      && map fst a.maskSlot == map fst b.maskSlot
      && a.prod.inTy == b.prod.inTy
      && a.prod.inRounding == b.prod.inRounding
      && eqExtent nm a.prod.kExt b.prod.kExt
      && a.prod.lhsSlot == b.prod.lhsSlot
      && eqExtent nm a.prod.lhsAff.strideId b.prod.lhsAff.strideId
      && a.prod.rhsSlot == b.prod.rhsSlot
      && eqRhsStorage nm a.prod.rhsStorage b.prod.rhsStorage

    chunkCoverageOk : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> UOpId -> Bool
    chunkCoverageOk nm chunkColsId numChunksId vId =
      case (constI64InMap nm chunkColsId, constI64InMap nm numChunksId, constI64InMap nm vId) of
        (Just cc, Just nc, Just vv) => isJust (chunkPadding nc cc vv)
        _                           => True

    parseOnlineVocabStage1 : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                             RegionNode -> RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> UOpId ->
                             List UOpId -> Either ContractionReject ContractionDesc
    parseOnlineVocabStage1 nm rm rLim root rM rChunk mExt cNumChunks mp pChunk stmts = do
      (reds, stores) <- splitChunkStmts 0 stmts [] []
      (rMaxPos, rMaxNd, addAPos, addANd, addBPos, addBNd, rArgPos, rArgNd) <- classifyChunkReds reds
      let isNegInfSeed : UOpId -> Bool
          isNegInfSeed u = constF32Bits nm rm rLim rChunk.rgnId u == Just f32NegInfBits
          isZeroSeed : UOpId -> Bool
          isZeroSeed u = maybe False (zeroInit nm rm rLim rChunk.rgnId) (SM.lookup u nm)
          isI32MaxSeed : UOpId -> Bool
          isI32MaxSeed u = constI32Dom nm rm rLim rChunk.rgnId u == Just int32MaxVal
      hdrMax <- verifyChunkReduceHdr nm rm rLim root rChunk AcMax TF32 isNegInfSeed rMaxNd
      hdrAddA <- verifyChunkReduceHdr nm rm rLim root rChunk AcAdd TF32 isZeroSeed addANd
      hdrAddB <- verifyChunkReduceHdr nm rm rLim root rChunk AcAdd TF32 isZeroSeed addBNd
      hdrArg <- verifyChunkReduceHdr nm rm rLim root rChunk AcMin (TInt W32 Signed) isI32MaxSeed rArgNd
      let cChunkCols = hdrMax.chunkExt
      if not (eqExtent nm cChunkCols hdrAddA.chunkExt
              && eqExtent nm cChunkCols hdrAddB.chunkExt
              && eqExtent nm cChunkCols hdrArg.chunkExt)
        then Left (RejectUnsupportedEpilogue "stage-1 chunk reductions must share identical chunk extent")
        else Right ()
      pMax <- verifyMaxChunkBody nm rm rLim root mp pChunk hdrMax
      let sumWRes : Either ContractionReject ((Nat, ChunkReduceHdr, ParsedLogit), (Nat, ChunkReduceHdr, ParsedLogit))
          sumWRes =
            case (verifySumChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddA,
                  verifyWChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddB) of
              (Right ps, Right pw) => Right ((addAPos, hdrAddA, ps), (addBPos, hdrAddB, pw))
              _ => case (verifySumChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddB,
                         verifyWChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddA) of
                     (Right ps, Right pw) => Right ((addBPos, hdrAddB, ps), (addAPos, hdrAddA, pw))
                     (Left err, _)        => Left err
                     (_, Left err)        => Left err
      ((rSumPos, hdrSum, pSum), (rWPos, hdrW, pW)) <- sumWRes
      pArg <- verifyArgmaxChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrArg
      if not (rMaxPos < rSumPos && rMaxPos < rWPos && rMaxPos < rArgPos)
        then Left (RejectUnsupportedEpilogue "stage-1 rMax must precede rSum, rW, and rArgmax")
        else Right ()
      if not (sameParsedLogit nm pMax pSum && sameParsedLogit nm pMax pW && sameParsedLogit nm pMax pArg)
        then Left (RejectUnsupportedEpilogue "stage-1 chunk reductions must share identical logit and dot-product specification")
        else Right ()
      if not (chunkCoverageOk nm cChunkCols cNumChunks pMax.vExt)
        then Left (RejectUnsupportedEpilogue "stage-1 chunks must cover the columns without overflowing signed i64 indices")
        else Right ()
      let rhsStrideOk = case pMax.prod.rhsStorage of
                          RhsStrided False ldB => checkStaticGe nm ldB pMax.vExt
                          RhsStrided True  ldB => checkStaticGe nm ldB pMax.prod.kExt
                          RhsBlockedN _        => True
      if not (checkStaticGe nm pMax.prod.lhsAff.strideId pMax.prod.kExt && rhsStrideOk)
        then Left (RejectMissingOperand "stride smaller than contraction extent")
        else Right ()
      (stMaxPos, stMaxNd) <- findStoreFor rMaxNd.nodeId stores
      (stSumPos, stSumNd) <- findStoreFor hdrSum.redNd.nodeId stores
      (stWPos,   stWNd)   <- findStoreFor hdrW.redNd.nodeId stores
      (stArgPos, stArgNd) <- findStoreFor rArgNd.nodeId stores
      if not (rMaxPos < stMaxPos && rSumPos < stSumPos && rWPos < stWPos && rArgPos < stArgPos)
        then Left (RejectUnsupportedEpilogue "stage-1 stores must follow their reductions")
        else Right ()
      (partMaxSlot, outStrideId) <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks TF32 stMaxNd
      (partSumSlot, _)           <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks TF32 stSumNd
      (partWSlot, _)             <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks TF32 stWNd
      (partArgmaxSlot, _)        <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks (TInt W32 Signed) stArgNd
      let outSlots : List Nat = [partMaxSlot, partSumSlot, partWSlot, partArgmaxSlot]
          inSlots  : List Nat = pMax.prod.lhsSlot :: pMax.prod.rhsSlot :: maybe [] (\m => [fst m]) pMax.maskSlot
      if hasDupNat outSlots || any (\s => elem s inSlots) outSlots
        then Left (RejectMissingOperand "stage-1 output buffers must be 4 distinct Unique buffers disjoint from inputs")
        else Right ()
      checkRegionAndNodeClosure nm root rM rChunk
        [ hdrMax.bodyRgn, hdrSum.bodyRgn, hdrW.bodyRgn, hdrArg.bodyRgn
        , pMax.prod.rk, pSum.prod.rk, pW.prod.rk, pArg.prod.rk ]
      -- The shared dot and the online updates combine different expressions.
      -- A relaxation on the updates cannot license it in the dot.
      let dotFpc = meetFpContract
                     (meetFpContract pMax.prod.fpContract pSum.prod.fpContract)
                     (meetFpContract pW.prod.fpContract   pArg.prod.fpContract)
          chkFpc = meetFpContract
                     (meetFpContract hdrMax.fpContract hdrSum.fpContract)
                     (meetFpContract hdrW.fpContract   hdrArg.fpContract)
          bodies = [pMax, pSum, pW, pArg]
          reach = \reads => if elem WholeChunks reads then WholeChunks else LogicalColumns
          rhs = reach (map (\p => p.prod.rhsRead) bodies)
          mask = map (\m => (fst m, reach (mapMaybe (map snd . maskSlot) bodies))) pMax.maskSlot
          form = FormOnlineVocabStage1 cNumChunks cChunkCols pMax.invTempSlot pMax.softcapSlot rhs mask
                   partSumSlot partWSlot partArgmaxSlot chkFpc
      Right (productDesc nm mExt pMax.vExt pMax.prod Nothing partMaxSlot outStrideId TF32 form dotFpc)
      where
        hasDupNat : List Nat -> Bool
        hasDupNat []        = False
        hasDupNat (x :: xs) = elem x xs || hasDupNat xs

        splitChunkStmts : Nat -> List UOpId -> List (Nat, UOpNode) -> List (Nat, UOpNode) ->
                          Either ContractionReject (List (Nat, UOpNode), List (Nat, UOpNode))
        splitChunkStmts _ [] rs ss = Right (reverse rs, reverse ss)
        splitChunkStmts idx (sid :: rest) rs ss =
          case SM.lookup sid nm of
            Nothing => Left RejectNoContractionNest
            Just nd => case nd.op of
              OpReduce => splitChunkStmts (S idx) rest ((idx, nd) :: rs) ss
              OpStore => splitChunkStmts (S idx) rest rs ((idx, nd) :: ss)
              OpLoad => Left (unaccountedLoadErr nd)
              OpArrayIndex => Left (unaccountedLoadErr nd)
              _ => Left RejectNoContractionNest

        classifyChunkReds : List (Nat, UOpNode) ->
                            Either ContractionReject
                              (Nat, UOpNode, Nat, UOpNode, Nat, UOpNode, Nat, UOpNode)
        classifyChunkReds reds =
          let matches : AcOp -> Ty -> (Nat, UOpNode) -> Bool
              matches op ty (_, nd) = case viewReduction nd of
                Just step => step.combiner == op && step.accTy == ty
                Nothing => False
              maxs = filter (matches AcMax TF32) reds
              adds = filter (matches AcAdd TF32) reds
              mins = filter (matches AcMin (TInt W32 Signed)) reds
          in case (maxs, adds, mins) of
               ([(pm, rmN)], [(pa, raN), (pb, rbN)], [(pg, rgN)]) =>
                 Right (pm, rmN, pa, raN, pb, rbN, pg, rgN)
               _ => Left RejectNoContractionNest

        findStoreFor : UOpId -> List (Nat, UOpNode) -> Either ContractionReject (Nat, UOpNode)
        findStoreFor targetVal ss =
          case filter (\(_, nd) => case nd.src of [_, _, v] => v == targetVal; _ => False) ss of
            [matchSt] => Right matchSt
            _         => Left RejectNoOutputStore

    parseBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                Either ContractionReject (ContractionDesc, Bits32)
    parseBody nm rm rLim = do
      let Just root = SM.lookup fg.root rm | Nothing => Left RejectNoContractionNest
      if root.kind /= RgnFnBody || isJust root.parent || not (unitReturn nm root)
        then Left RejectNoContractionNest
        else Right ()
      (mExt, rM, mp) <- parseRangeChild nm rm rLim root.rgnId root
      (nExt, rN, np) <- parseRangeChild nm rm rLim root.rgnId rM
      case rN.stmts of
        [redId, storeId] => do
          b <- verifyProdBody nm rm rLim root rN mp (\_, u => guard (u == np) $> LogicalColumns) Nothing redId
          if isJust b.rhsNShift
            then Left (RejectMissingOperand "unexpected rhs shift in single dense contraction")
            else Right ()
          let Just st = SM.lookup storeId nm | Nothing => Left RejectNoOutputStore
          let [outBufId, outIxId, stValId] = st.src | _ => Left RejectNoOutputStore
          if st.instr /= InstStore || st.home /= rN.rgnId
            then Left RejectNoOutputStore
            else Right ()
          outTy <- unwrapSingleStore nm rN.rgnId b.redId b.accTy stValId
          let Just outSlot = bufferSlot root Nothing outTy outBufId | Nothing => Left RejectNoOutputStore
          if outSlot == b.lhsSlot || outSlot == b.rhsSlot
            then Left (RejectMissingOperand "output aliases input buffer")
            else Right ()
          let Just outAff = parseAffine2D nm rm rLim root.rgnId rN.rgnId mp np outIxId
                | Nothing => Left RejectNoOutputStore
          if isJust outAff.colShift then Left RejectNoOutputStore else Right ()
          rowOff <- resolveRowOff root b.lhsAff.rowShift outAff.rowShift
          let rhsStrideOk = case b.rhsStorage of
                              RhsStrided False ldB => checkStaticGe nm ldB nExt
                              RhsStrided True  ldB => checkStaticGe nm ldB b.kExt
                              RhsBlockedN _        => True
          if not (checkStaticGe nm b.lhsAff.strideId b.kExt
                  && rhsStrideOk
                  && checkStaticGe nm outAff.strideId nExt)
            then Left (RejectMissingOperand "stride smaller than contraction extent")
            else Right ()
          checkRegionAndNodeClosure nm root rM rN [b.rk]
          Right (productDesc nm mExt nExt b rowOff outSlot outAff.strideId outTy FormDenseSingle b.fpContract,
                 b.seedBits)

        [red1Id, red2Id, storeId] => do
          b1 <- verifyProdBody nm rm rLim root rN mp (\_, u => guard (u == np) $> LogicalColumns) Nothing red1Id
          b2 <- verifyProdBody nm rm rLim root rN mp (\_, u => guard (u == np) $> LogicalColumns) Nothing red2Id
          if b1.seedBits /= 0 || b2.seedBits /= 0
            then Left (RejectUnsupportedEpilogue "paired reductions require +0 seeds")
            else Right ()
          if b1.rk.rgnId == b2.rk.rgnId
            then Left (RejectUnsupportedEpilogue "paired reductions must use distinct regions")
            else Right ()
          if b1.accTy /= TF32 || b2.accTy /= TF32 || b1.inTy /= b2.inTy || b1.inRounding /= b2.inRounding
            then Left (RejectUnsupportedEpilogue "paired GateUp requires homogeneous inputs with FP32 accumulation")
            else Right ()
          if not (eqExtent nm b1.kExt b2.kExt)
            then Left (RejectUnsupportedEpilogue "paired GateUp reductions must share identical K extent")
            else Right ()
          if b1.lhsSlot /= b2.lhsSlot
             || not (eqExtent nm b1.lhsAff.strideId b2.lhsAff.strideId)
             || isJust b1.lhsAff.rowShift || isJust b2.lhsAff.rowShift
            then Left (RejectMissingOperand "shared lhs across paired gate/up reductions")
            else Right ()
          if b1.rhsSlot /= b2.rhsSlot || not (eqRhsStorage nm b1.rhsStorage b2.rhsStorage)
            then Left (RejectMissingOperand "shared rhs layout across paired gate/up reductions")
            else Right ()
          (gateB, upB, upOffNode) <-
            case (b1.rhsNShift, b2.rhsNShift) of
              (Nothing, Just uOff) => Right (b1, b2, uOff)
              (Just uOff, Nothing) => Right (b2, b1, uOff)
              _                    => Left (RejectMissingOperand "paired gate/up rhs N-shift")
          let upOffOk =
                eqExtent nm upOffNode nExt
                || case (constI64InMap nm upOffNode, constI64InMap nm nExt) of
                     (Just uV, Just nV) => uV >= nV && uV > 0
                     _                  => False
          if not upOffOk
            then Left (RejectMissingOperand "up slice offset must be >= N")
            else Right ()
          let rhsStrideOk =
                case gateB.rhsStorage of
                  RhsStrided True  ldB => checkStaticGe nm ldB gateB.kExt
                  RhsStrided False ldB => checkStaticSumGe nm ldB upOffNode nExt
                  RhsBlockedN _        => True
          if not (checkStaticGe nm gateB.lhsAff.strideId gateB.kExt && rhsStrideOk)
            then Left (RejectMissingOperand "stride too small for paired gate/up slices")
            else Right ()
          let Just st = SM.lookup storeId nm | Nothing => Left RejectNoOutputStore
          let [outBufId, outIxId, stValId] = st.src | _ => Left RejectNoOutputStore
          if st.instr /= InstStore || st.home /= rN.rgnId
            then Left RejectNoOutputStore
            else Right ()
          (coreValId, outTy) <- unwrapGeGluStore nm rN.rgnId stValId
          matchGeGluTanhDag nm rm rLim rN.rgnId gateB.redId upB.redId coreValId
          let Just outSlot = bufferSlot root Nothing outTy outBufId | Nothing => Left RejectNoOutputStore
          if outSlot == gateB.lhsSlot || outSlot == gateB.rhsSlot
            then Left (RejectMissingOperand "output aliases input buffer")
            else Right ()
          let Just outAff = parseAffine2D nm rm rLim root.rgnId rN.rgnId mp np outIxId
                | Nothing => Left RejectNoOutputStore
          if isJust outAff.rowShift || isJust outAff.colShift
             || not (checkStaticGe nm outAff.strideId nExt)
            then Left RejectNoOutputStore
            else Right ()
          checkRegionAndNodeClosure nm root rM rN [gateB.rk, upB.rk]
          let fpc = meetFpContract gateB.fpContract upB.fpContract
          Right (productDesc nm mExt nExt gateB Nothing outSlot outAff.strideId outTy
                   (FormGateUpGeGlu upOffNode) fpc, 0)

        [s0, s1, s2, s3, s4, s5, s6, s7] =>
          map (\vc => (vc, 0)) $
            parseOnlineVocabStage1 nm rm rLim root rM rN mExt nExt mp np [s0, s1, s2, s3, s4, s5, s6, s7]

        _ =>
          case find (\sid => maybe False (\nd => nd.op == OpLoad || nd.op == OpArrayIndex) (SM.lookup sid nm)) rN.stmts
               >>= (\sid => SM.lookup sid nm) of
            Just ld => Left (unaccountedLoadErr ld)
            Nothing => Left RejectNoContractionNest

-- Return the pitch operand only for row * pitch + column. Matching
-- the dependency set would also admit nonlinear functions of the axes.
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
  pure (stride == width || case constI64InMap nm width of
                             Just n => constI64InMap nm stride == Just n
                             Nothing => False)

||| Each SIMD lane owns an independent output accumulated at this precision.
public export
cpuLanes : HwProfile -> Ty -> Nat
cpuLanes hw ty = max 1 (natDiv hw.simdWidthBytes (tyElemBytes ty))

||| Use the same dimensions when the original two free axes are emitted.
export
elementWidth : Nat
elementWidth = 16

candidateContractionSchedules : HwProfile -> ContractionDesc -> List ContractionSchedule
candidateContractionSchedules hw desc =
  let blockN = case desc.rhsStorage of
        RhsBlockedN width => Just width
        RhsStrided {} => Nothing
      mk : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool -> Bool -> Nat -> Nat -> Bool ->
           ContractionTileKind -> Nat -> ContractionSchedule
      mk tm tn tk sm sn tx ty sL sR pad stg swz kind regs =
        MkContractionSchedule tm tn tk sm sn tx ty sL sR pad stg swz kind 0 regs
      exact : Nat -> ContractionSchedule
      exact regs = mk elementWidth elementWidth 8 1 1 elementWidth elementWidth
                      False False 0 1 False TileScalarExact regs
      -- Lanes own independent output columns in either RHS orientation.
      -- Contiguous columns load together, transposed columns load by pitch.
      cpuCands : List ContractionSchedule
      cpuCands =
        let lanes = cpuLanes hw desc.accTy
            block : Nat -> ContractionSchedule
            block rows = mk rows lanes 1 1 1 1 1 False False 0 1 False
                            TileCpuRegBlock (2 * rows + 2)
        in [block 4, block 2, block 1]
      mkMetalMma : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> ContractionSchedule
      mkMetalMma tm tn tk sm sn tx ty =
        let c0 = mk tm tn tk sm sn tx ty False False 0 1 False TileSimdgroupMma 0
        in { regsPerThread := estimateContractionRegs hw desc c0 } c0
      metalCands : Bool -> List ContractionSchedule
      metalCands isM6 =
        let exactCands = [exact 48]
            mmaCands = case desc.form of
              -- The cooperative merge consumes two independent column groups.
              FormOnlineVocabStage1 {} =>
                [ mkMetalMma 64 64 32 2 2 128 1 ]
              _ =>
                let baseMma =
                      [ mkMetalMma 64 64 32 2 2 128 1
                      , mkMetalMma 32 64 32 2 2 128 1
                      , mkMetalMma 64 32 32 2 2 128 1
                      , mkMetalMma 32 32 32 2 2 128 1
                      , mkMetalMma 16 64 32 1 4 128 1
                      ]
                in if isM6 || blockN == Just 128
                     then baseMma ++ [mkMetalMma 64 128 32 2 4 256 1] else baseMma
        in case (blockN, desc.form) of
             (Just width, _) => filter (\s => s.tileN == width) mmaCands
             (_, FormOnlineVocabStage1 {}) => mmaCands
             _ => mmaCands ++ exactCands
  in case hw.hwId of
       HwMetalM2Max => metalCands False
       HwMetalM6    => metalCands True
       HwPtxSm86 =>
         [ mk 64 64 32 2 2 128 1 True True 0 3 True TileAmpereMma 128, exact 96 ]
       HwAppleM6 => cpuCands
       HwAmdZen3 => cpuCands

||| The layout comes from the matched graph. Rank only implementations
||| the backend can construct for it and retain the first on a tie.
export
selectExecution : (hw : HwProfile) -> (vc : ContractionDesc) ->
                  (ValidContractionSchedule hw vc -> Maybe a) -> Maybe a
selectExecution hw vc admit =
  map snd (foldl choose Nothing (candidateContractionSchedules hw vc))
  where
    choose : Maybe (Nat, a) -> ContractionSchedule -> Maybe (Nat, a)
    choose best candidate = do
      let Right checked = checkContractionSchedule hw vc candidate | Left _ => best
          ns = estimateContractionCost hw vc checked.sched
      if maybe False ((<= ns) . fst) best then best else do
        let Just plan = admit checked | Nothing => best
        Just (ns, plan)
