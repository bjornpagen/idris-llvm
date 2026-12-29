-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Extract contractions. Scheduling is explicit at the call site.
module UOp.Schedule.Search

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedSet as SS
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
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
constI64At : (UOpId -> Maybe UOpNode) -> UOpId -> Maybe Integer
constI64At at u = case (.instr) <$> at u of
  Just (InstConst (CBits w s raw)) => Just (interpBits w s raw)
  _ => Nothing

eqExtent : (UOpId -> Maybe UOpNode) -> UOpId -> UOpId -> Bool
eqExtent at a b = a == b || fromMaybe False [| (==) (constI64At at a) (constI64At at b) |]

rootSlot : RegionNode -> UOpId -> Maybe Nat
rootSlot r u = map fst (parameterAt r u)

export
singleInduction : RegionNode -> Maybe UOpId
singleInduction rn = case rn.args of
  [MkBlockArg iv (TInt W64 Signed) Borrow] => Just iv
  _ => Nothing

export
returnedValue : (UOpId -> Maybe UOpNode) -> RegionNode -> Maybe UOpId
returnedValue at rn = do
  ret <- at rn.term
  guard (ret.home == rn.rgnId && ret.instr == InstReturn)
  [v] <- pure ret.src | _ => Nothing
  pure v

export
unitReturn : (UOpId -> Maybe UOpNode) -> RegionNode -> Bool
unitReturn at rn = fromMaybe False $ do
  val <- returnedValue at rn >>= at
  pure (val.ty == TUnit && val.instr == InstConst CUnit && isNil val.src)

-- Structural ancestry queries come directly from A4's sealed `CheckedBody`
-- (`bodyIsSubtree`). Structural ancestry is distinct from dominance.

-- Erased well-founded accessibility over remaining finite regions (zero runtime cost, zero Nat fuel).
public export
data AccLT : Nat -> Type where
  MkAccLT : {0 k : Nat} -> ((m : Nat) -> (0 _ : LT m k) -> AccLT m) -> AccLT k

0 accWeaken : {0 m, k : Nat} -> (0 _ : LTE m k) -> AccLT k -> AccLT m
accWeaken le (MkAccLT step) = MkAccLT (\j, lt => step j (transitive lt le))

export
0 accNat : (k : Nat) -> AccLT k
accNat Z     = MkAccLT (\_, lt => absurd lt)
accNat (S k) = MkAccLT (\_, lt => accWeaken (fromLteSucc lt) (accNat k))

public export
record RegionCut (0 xs : List RegionNode) where
  constructor CutRegion
  picked    : RegionNode
  remaining : List RegionNode
  0 shorter : LT (length remaining) (length xs)

export
takeRegion : (rid : RegionId) -> (xs : List RegionNode) -> Maybe (RegionCut xs)
takeRegion _ [] = Nothing
takeRegion rid (r :: rs) =
  if r.rgnId == rid then Just (CutRegion r rs (LTESucc reflexive))
  else do
    CutRegion found rest lt <- takeRegion rid rs
    Just (CutRegion found (r :: rest) (LTESucc lt))

public export
record SubRegions (0 bound : List RegionNode) (st : Type) where
  constructor DoneRegions
  state : st
  left  : List RegionNode
  0 sub : LTE (length left) (length bound)

public export
record StrictSubRegions (0 bound : List RegionNode) (st : Type) where
  constructor DoneStrict
  state     : st
  left      : List RegionNode
  0 shorter : LT (length left) (length bound)

export
0 subLT : {0 a, b, c : List RegionNode} ->
          (0 _ : LTE (length a) (length b)) -> (0 _ : LT (length b) (length c)) ->
          LT (length a) (length c)
subLT ab bc = transitive (LTESucc ab) bc

export
0 subTrans : {0 a, b, c : List RegionNode} ->
             (0 _ : LTE (length a) (length b)) -> (0 _ : LTE (length b) (length c)) ->
             LTE (length a) (length c)
subTrans x y = transitive x y

-- Shared immutable context threaded through contraction matching.
record SearchCtx where
  constructor MkSearchCtx
  findNode : UOpId -> Maybe UOpNode
  findRgn  : RegionId -> Maybe RegionNode
  isAnc    : RegionId -> RegionId -> Bool
  regions  : List RegionNode
  rootId   : RegionId

domNode : SearchCtx -> RegionId -> Ty -> UOpId -> Maybe UOpNode
domNode ctx useRgn reqTy u = do
  nd <- ctx.findNode u
  guard (nd.ty == reqTy && ctx.isAnc nd.home useRgn) $> nd

pairComm : (a -> a -> Maybe b) -> a -> a -> Maybe b
pairComm f x y = f x y <|> f y x

domBin : SearchCtx -> RegionId -> Ty -> AluOp -> UOpId -> Maybe (UOpId, UOpId)
domBin ctx useRgn reqTy op u = do
  nd <- domNode ctx useRgn reqTy u
  (InstAlu op', [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
  guard (op' == op) $> (a, b)

domWhere : SearchCtx -> RegionId -> Ty -> UOpId -> Maybe (UOpId, UOpId, UOpId)
domWhere ctx useRgn reqTy u = do
  nd <- domNode ctx useRgn reqTy u
  (InstWhere, [c, t, f]) <- pure (nd.instr, nd.src) | _ => Nothing
  pure (c, t, f)

homeBin : SearchCtx -> RegionId -> Ty -> AluOp -> UOpId -> Maybe (UOpId, UOpId)
homeBin ctx rnId reqTy op u = do
  nd <- ctx.findNode u
  (InstAlu op', [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
  guard (nd.home == rnId && nd.ty == reqTy && op' == op) $> (a, b)

record Affine2D where
  constructor MkAffine2D
  rowShift : Maybe UOpId
  strideId : UOpId
  colShift : Maybe UOpId

eqRhsStorage : (UOpId -> Maybe UOpNode) -> RhsStorage UOpId -> RhsStorage UOpId -> Bool
eqRhsStorage at (RhsStrided t1 l1) (RhsStrided t2 l2) = t1 == t2 && eqExtent at l1 l2
eqRhsStorage _ (RhsBlockedN b1) (RhsBlockedN b2) = b1 == b2
eqRhsStorage _ _ _ = False

i64Ty : Ty
i64Ty = TInt W64 Signed

dominatingBound : (Integer -> Bool) -> SearchCtx -> RegionId -> UOpId -> Bool
dominatingBound accepts ctx useRgn uid = case ctx.findNode uid of
  Nothing => fromMaybe False $ do
    root <- ctx.findRgn ctx.rootId
    (_, a) <- parameterAt root uid
    pure (a.argTy == i64Ty && ctx.isAnc ctx.rootId useRgn)
  Just nd =>
    nd.ty == i64Ty && ctx.isAnc nd.home useRgn
    && case nd.instr of
         InstConst (CBits W64 Signed raw) => accepts (interpBits W64 Signed raw)
         _                                => False

isDominatingExtent : SearchCtx -> RegionId -> UOpId -> Bool
isDominatingExtent = dominatingBound (>= 0)

isDominatingPosInt : SearchCtx -> RegionId -> UOpId -> Bool
isDominatingPosInt = dominatingBound (> 0)

domConstI64 : SearchCtx -> RegionId -> UOpId -> Maybe Integer
domConstI64 ctx useRgn uid = do
  nd <- ctx.findNode uid
  guard (ctx.isAnc nd.home useRgn)
  case nd.instr of
    InstConst (CBits W64 s raw) => Just (interpBits W64 s raw)
    _ => Nothing

flattenAdd4 : SearchCtx -> RegionId -> (UOpId -> Bool) -> Nat -> UOpId -> Maybe (List UOpId)
flattenAdd4 ctx useRgn stopPred depth u = do
  Just nd <- pure (ctx.findNode u)
    | Nothing => do
        a <- argument ctx.regions useRgn
        guard (a.argTy == i64Ty) $> [u]
  guard (nd.ty == i64Ty && ctx.isAnc nd.home useRgn)
  if stopPred u then Just [u] else case (nd.instr, nd.src) of
    (InstAlu AluAdd, [a, b]) => case depth of
      Z => Nothing
      S k => do
        la <- flattenAdd4 ctx useRgn stopPred k a
        lb <- flattenAdd4 ctx useRgn stopPred k b
        guard (length la + length lb <= 4) $> (la ++ lb)
    _ => Just [u]
  where
    argument : List RegionNode -> RegionId -> Maybe BlockArg
    argument [] _ = Nothing
    argument (_ :: rest) r = do
      region <- ctx.findRgn r
      maybe (region.parent >>= argument rest) (Just . snd) (parameterAt region u)

parseRowExprWith : SearchCtx -> RegionId -> (UOpId -> Bool) -> UOpId -> Maybe (Maybe UOpId)
parseRowExprWith ctx useRgn isVar expr =
  if isVar expr then Just Nothing else do
    (a, b) <- domBin ctx useRgn i64Ty AluAdd expr
    pairComm (\x, y => guard (isVar x && isDominatingPosInt ctx useRgn y) $> Just y) a b

parseAffine2DWith : SearchCtx -> RegionId -> (UOpId -> Bool) -> (UOpId -> Bool) ->
                    UOpId -> Maybe Affine2D
parseAffine2DWith ctx useRgn isRowVar isColVar ix = do
  terms <- flattenAdd4 ctx useRgn (\u => isRowVar u || isColVar u) 3 ix
  (rSh, strideId, remTerms) <- extractMul [] terms
  MkAffine2D rSh strideId <$> matchCol remTerms
  where
    matchMulRow : UOpId -> Maybe (Maybe UOpId, UOpId)
    matchMulRow termId = do
      (x, y) <- domBin ctx useRgn i64Ty AluMul termId
      pairComm (\r, s => do rSh <- parseRowExprWith ctx useRgn isRowVar r; guard (isDominatingPosInt ctx useRgn s) $> (rSh, s)) x y

    extractMul : List UOpId -> List UOpId -> Maybe (Maybe UOpId, UOpId, List UOpId)
    extractMul _ [] = Nothing
    extractMul revPref (t :: rest) =
      maybe (extractMul (t :: revPref) rest) (\(rSh, sId) => Just (rSh, sId, reverse revPref ++ rest)) (matchMulRow t)

    matchCol : List UOpId -> Maybe (Maybe UOpId)
    matchCol [c] = guard (isColVar c) $> Nothing
    matchCol [c1, c2] =
      if isColVar c1 && isDominatingPosInt ctx useRgn c2 then Just (Just c2)
        else if isColVar c2 && isDominatingPosInt ctx useRgn c1 then Just (Just c1)
        else Nothing
    matchCol _ = Nothing

parseAffine2D : SearchCtx -> RegionId -> UOpId -> UOpId -> UOpId -> Maybe Affine2D
parseAffine2D ctx useRgn rVar cVar = parseAffine2DWith ctx useRgn (== rVar) (== cVar)

blockedShiftFor : Integer -> Maybe (Nat, Integer)
blockedShiftFor 32 = Just (32, 5); blockedShiftFor 64 = Just (64, 6)
blockedShiftFor 128 = Just (128, 7); blockedShiftFor _ = Nothing

unwrapI64SignCast : SearchCtx -> RegionId -> UOpId -> Maybe UOpNode
unwrapI64SignCast ctx useRgn u = do
  nd <- domNode ctx useRgn i64Ty u
  case (nd.instr, nd.src) of
    (InstCast CastBitcast, [inner]) => domNode ctx useRgn (TInt W64 Unsigned) inner
    _ => pure nd

unwrapU64Operand : SearchCtx -> RegionId -> UOpId -> UOpId
unwrapU64Operand ctx useRgn u = case domNode ctx useRgn (TInt W64 Unsigned) u of
  Just nd => case (nd.instr, nd.src) of
    (InstCast CastBitcast, [orig]) => orig
    _ => u
  Nothing => u

||| Parse 64-bit signed tile-blocked RHS index (`bn` in `{32, 64, 128}`).
parseBlockedRhsIndex : SearchCtx -> RegionId -> UOpId -> (UOpId -> Bool) ->
                       Maybe (UOpId, UOpId, Nat) -> UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
parseBlockedRhsIndex ctx useRgn kVar isNVar chunkHint kExt ix = do
  terms <- flattenAdd4 ctx useRgn (\u => u == kVar || isNVar u) 3 ix
  case terms of
    [t0, t1, t2] => tryTriple t0 t1 t2 <|> tryTriple t1 t0 t2 <|> tryTriple t2 t0 t1
    [t0, t1]     => tryFactored t0 t1 <|> tryFactored t1 t0
    _            => Nothing
  where
    domC : UOpId -> Maybe Integer
    domC = domConstI64 ctx useRgn

    unwrapMulByBn : Nat -> UOpId -> Maybe UOpId
    unwrapMulByBn bnVal termId = do
      nd <- domNode ctx useRgn i64Ty termId
      let bnI : Integer = cast bnVal
      case (nd.instr, nd.src) of
        (InstAlu AluMul, [a, b]) =>
          if domC b == Just bnI then Just a else if domC a == Just bnI then Just b else Nothing
        (InstAlu AluShlS, [a, b]) => do
          (_, shVal) <- blockedShiftFor bnI
          guard (domC b == Just shVal) $> a
        _ => Nothing

    rowOf : UOpId -> Maybe (Maybe UOpId)
    rowOf = parseRowExprWith ctx useRgn isNVar

    uRowOf : UOpId -> Maybe (Maybe UOpId)
    uRowOf x = rowOf (unwrapU64Operand ctx useRgn x)

    matchRem : UOpId -> Maybe (Nat, Maybe UOpId)
    matchRem termId = do
      nd <- unwrapI64SignCast ctx useRgn termId
      case (nd.instr, nd.src) of
        (InstAlu AluAnd, [a, b]) =>
          pairComm (\x, y => do (bn, _) <- domC y >>= (\m => blockedShiftFor (m + 1)); (bn,) <$> uRowOf x) a b
        (InstAlu AluEuclidMod, [a, b]) => do (bn, _) <- domC b >>= blockedShiftFor; (bn,) <$> rowOf a
        (InstAlu AluURem, [a, b])      => do (bn, _) <- domC b >>= blockedShiftFor; (bn,) <$> uRowOf a
        _ => Nothing

    matchStrideKbn : Nat -> UOpId -> Bool
    matchStrideKbn bnVal sId =
      let bnI : Integer = cast bnVal
          staticOk = maybe False id [| (\sV, kV => kV > 0 && sV == kV * bnI) (domC sId) (constI64At ctx.findNode kExt) |]
      in staticOk || maybe False (eqExtent ctx.findNode kExt) (unwrapMulByBn bnVal sId)

    matchTile : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchTile bnVal tileId = do
      let bnI : Integer = cast bnVal
      (_, shVal) <- blockedShiftFor bnI
      nd <- unwrapI64SignCast ctx useRgn tileId
      case (nd.instr, nd.src) of
        (InstAlu AluShrS, [a, b])      => guard (domC b == Just shVal) *> rowOf a
        (InstAlu AluShrU, [a, b])      => guard (domC b == Just shVal) *> uRowOf a
        (InstAlu AluEuclidDiv, [a, b]) => guard (domC b == Just bnI) *> rowOf a
        (InstAlu AluUDiv, [a, b])      => guard (domC b == Just bnI) *> uRowOf a
        _ => Nothing

    matchMulPair : (UOpId -> Maybe a) -> (UOpId -> Bool) -> UOpId -> Maybe a
    matchMulPair f g termId = do
      (a, b) <- domBin ctx useRgn i64Ty AluMul termId
      pairComm (\x, y => do r <- f x; guard (g y) $> r) a b

    matchTileBlock : (UOpId -> Maybe a) -> (UOpId -> Bool) -> Nat -> UOpId -> Maybe a
    matchTileBlock lhsPred kPred bnVal termId =
      (unwrapMulByBn bnVal termId >>= matchMulPair lhsPred (\y => eqExtent ctx.findNode y kExt))
      <|> matchMulPair lhsPred kPred termId

    matchKAndTile : (Nat -> UOpId -> Maybe a) -> Nat -> UOpId -> UOpId -> Maybe a
    matchKAndTile tileFn bnVal =
      pairComm (\k, t => (unwrapMulByBn bnVal k >>= (\a => guard (a == kVar))) *> tileFn bnVal t)

    matchFactoredInner : (Nat -> UOpId -> Maybe a) -> Nat -> UOpId -> Maybe a
    matchFactoredInner rhsFn bnVal innerId = do
      (a, b) <- domBin ctx useRgn i64Ty AluAdd innerId
      pairComm (\k, t => guard (k == kVar) *> rhsFn bnVal t) a b

    matchWithHint : ((Nat -> UOpId -> Maybe (Maybe UOpId)) -> Nat -> Maybe (Maybe UOpId)) ->
                    ((Nat -> UOpId -> Maybe ()) -> UOpId -> Nat -> Maybe ()) ->
                    UOpId -> Maybe (Nat, Maybe UOpId)
    matchWithHint normalFn chunkFn remTerm =
      (do (bnVal, remSh) <- matchRem remTerm
          tSh <- normalFn (\bn => matchTileBlock (matchTile bn) (matchStrideKbn bn) bn) bnVal
          guard (case (remSh, tSh) of
                   (Nothing, Nothing) => True
                   (Just a, Just b)   => eqExtent ctx.findNode a b
                   _                  => False)
          pure (bnVal, remSh))
      <|> (do (chVar, cVar, bnVal) <- chunkHint
              guard (remTerm == cVar)
              chunkFn (\bn => matchTileBlock (\x => guard (x == chVar)) (matchStrideKbn bn) bn) chVar bnVal
              pure (bnVal, Nothing))

    tryTriple : UOpId -> UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
    tryTriple remTerm uTerm vTerm =
      matchWithHint
        (\tileFn, bn => matchKAndTile tileFn bn uTerm vTerm)
        (\tileFn, _, bn => matchKAndTile tileFn bn uTerm vTerm)
        remTerm

    tryFactored : UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
    tryFactored remTerm blkTerm =
      matchWithHint
        (\_, bn => unwrapMulByBn bn blkTerm >>= matchFactoredInner (\b => matchMulPair (matchTile b) (\y => eqExtent ctx.findNode y kExt)) bn)
        (\_, chVar, bn => unwrapMulByBn bn blkTerm >>= matchFactoredInner (\_, t =>
          guard (isJust (matchMulPair (\x => guard (x == chVar)) (\y => eqExtent ctx.findNode y kExt) t))) bn)
        remTerm

public export
data OutputIndex = PitchedIndex (Maybe UOpId) UOpId (Maybe UOpId) | InterleavedIndex Nat

export
outputIndex : (UOpId -> Maybe UOpNode) -> (RegionId -> Maybe RegionNode) ->
              (RegionId -> RegionId -> Bool) ->
              List RegionNode -> RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe OutputIndex
outputIndex at findRgn isSubtree rgns root body i j cols ix =
  let ctx = MkSearchCtx at findRgn isSubtree rgns root
  in ((\aff => PitchedIndex aff.rowShift aff.strideId aff.colShift) <$> parseAffine2D ctx body i j ix)
     <|> (do (b, Nothing) <- parseBlockedRhsIndex ctx body j (== i) Nothing cols ix | _ => Nothing
             pure (InterleavedIndex b))

f32ZeroBits, f32HalfBits, f32OneBits, f32TwoBits, f32NegTwoBits, f32NegInfBits, f32GeluCoeffBits, f32Sqrt2OverPiBits : Bits32
f32ZeroBits        = 0x00000000; f32HalfBits        = 0x3F000000
f32OneBits         = 0x3F800000; f32TwoBits         = 0x40000000
f32NegTwoBits      = 0xC0000000; f32NegInfBits      = 0xFF800000
f32GeluCoeffBits   = 0x3D372713; f32Sqrt2OverPiBits = 0x3F4C422A

int32MaxVal : Integer
int32MaxVal = 2147483647

constF32Bits : SearchCtx -> RegionId -> UOpId -> Maybe Bits32
constF32Bits ctx useRgn u = do
  nd <- domNode ctx useRgn TF32 u
  case (nd.instr, nd.src) of
    (InstCast CastNumNarrow, [c64Id]) => do
      c64 <- domNode ctx useRgn TF64 c64Id
      InstConst (CF64 b) <- pure c64.instr | _ => Nothing
      Just (f64BitsToF32Bits b)
    (InstCast CastBitcast, [c32Id]) => do
      c32 <- ctx.findNode c32Id
      guard (ctx.isAnc c32.home useRgn)
      InstConst (CBits W32 _ raw) <- pure c32.instr | _ => Nothing
      Just (cast {to = Bits32} (maskBits W32 raw))
    _ => Nothing

isConstF32 : SearchCtx -> RegionId -> Bits32 -> UOpId -> Bool
isConstF32 ctx useRgn target u = constF32Bits ctx useRgn u == Just target

matchOverflowSafeTanh : SearchCtx -> RegionId -> UOpId -> Maybe UOpId
matchOverflowSafeTanh ctx useRgn thId = do
  (condTh, thT, thF) <- domWhere ctx useRgn TF32 thId
  (tId, thPol) <- pickSigned thT thF
  (numId, denId) <- domBin ctx useRgn TF32 AluFDiv tId
  (oneN, eId) <- domBin ctx useRgn TF32 AluFSub numId
  guard (hasConst f32OneBits oneN)
  (d1, d2) <- domBin ctx useRgn TF32 AluFAdd denId
  guard ((hasConst f32OneBits d1 && d2 == eId) || (hasConst f32OneBits d2 && d1 == eId))
  eNd <- f32Dom eId
  (InstAlu AluExp, [aId]) <- pure (eNd.instr, eNd.src) | _ => Nothing
  (uId, condA, aPol) <- matchNegTwoAbs aId
  guard (matchSignCond condTh uId == Just thPol && matchSignCond condA uId == Just aPol) $> uId
  where
    f32Dom : UOpId -> Maybe UOpNode
    f32Dom = domNode ctx useRgn TF32

    hasConst : Bits32 -> UOpId -> Bool
    hasConst = isConstF32 ctx useRgn

    isFNegOf : UOpId -> UOpId -> Bool
    isFNegOf negId posId = maybe False (\nd => nd.instr == InstAlu AluFNeg && nd.src == [posId]) (f32Dom negId)

    -- True = non-negative polarity (`0 <= x`), False = negative (`x <= 0`).
    pickSigned : UOpId -> UOpId -> Maybe (UOpId, Bool)
    pickSigned t f = if isFNegOf f t then Just (t, True) else if isFNegOf t f then Just (f, False) else Nothing

    matchSignCond : UOpId -> UOpId -> Maybe Bool
    matchSignCond condId xId = do
      nd <- domNode ctx useRgn TBool condId
      (InstAlu op, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      guard (op == AluFLe || op == AluFLt)
      if hasConst f32ZeroBits a && b == xId then Just True
        else if a == xId && hasConst f32ZeroBits b then Just False else Nothing

    matchTwoX : UOpId -> Maybe UOpId
    matchTwoX u = domBin ctx useRgn TF32 AluFMul u >>= uncurry (pairComm (\c, x => guard (hasConst f32TwoBits c) $> x))

    matchNegTwoX : UOpId -> Maybe UOpId
    matchNegTwoX u = do
      nd <- f32Dom u
      let tryNeg = \c, o => guard (hasConst f32TwoBits c) *> f32Dom o >>= (\on =>
            case (on.instr, on.src) of (InstAlu AluFNeg, [x]) => Just x; _ => Nothing)
      case (nd.instr, nd.src) of
        (InstAlu AluFNeg, [posId]) => matchTwoX posId
        (InstAlu AluFMul, [a, b]) =>
          pairComm (\c, x => guard (hasConst f32NegTwoBits c) $> x) a b <|> pairComm tryNeg a b
        _ => Nothing

    matchNegTwoAbs : UOpId -> Maybe (UOpId, UOpId, Bool)
    matchNegTwoAbs aId =
      (do (cA, aT, aF) <- domWhere ctx useRgn TF32 aId
          let branch : Bool -> UOpId -> UOpId -> Maybe (UOpId, UOpId, Bool)
              branch pol neg pos = do
                u <- matchNegTwoX neg
                v <- matchTwoX pos
                guard (u == v) $> (u, cA, pol)
          branch True aT aF <|> branch False aF aT)
        <|> (do (cA, aT, aF) <- matchNegTwoX aId >>= domWhere ctx useRgn TF32
                (u, pol) <- pickSigned aT aF
                pure (u, cA, pol))

||| Structurally verify exact unfused FP32 GeGLU-tanh DAG rooted at `coreValId`.
||| Rejects `AluFma` because Metal/PTX GeGLU emits unfused `mul + add` under `contract(off)`.
matchGeGluTanhDag : SearchCtx -> RegionId -> UOpId -> UOpId -> UOpId -> Either ContractionReject ()
matchGeGluTanhDag ctx rnId gateId upId coreValId =
  maybe (Left (RejectGeGlu coreValId)) Right $ do
    (a, b) <- homeBin ctx rnId TF32 AluFMul coreValId
    pairComm (\geluId, uId => guard (uId == upId) *> matchGeluG geluId) a b
  where
    hasConst : Bits32 -> UOpId -> Bool
    hasConst = isConstF32 ctx rnId

    matchBin : AluOp -> (UOpId -> UOpId -> Bool) -> UOpId -> Bool
    matchBin op p u = maybe False (\(a, b) => p a b || p b a) (homeBin ctx rnId TF32 op u)

    isScaledZ : UOpId -> Bool
    isScaledZ =
      let sq   = matchBin AluFMul (\a, b => a == gateId && b == gateId)
          cube = matchBin AluFMul (\a, b => a == gateId && sq b)
          coef = matchBin AluFMul (\a, b => hasConst f32GeluCoeffBits a && cube b)
          cub  = matchBin AluFAdd (\a, b => a == gateId && coef b)
      in matchBin AluFMul (\a, b => hasConst f32Sqrt2OverPiBits a && cub b)

    isHalfGate : UOpId -> Bool
    isHalfGate = matchBin AluFMul (\a, b => hasConst f32HalfBits a && b == gateId)

    matchOnePlusTanh : UOpId -> Maybe ()
    matchOnePlusTanh u = do
      (a, b) <- homeBin ctx rnId TF32 AluFAdd u
      thId <- pairComm (\c, x => guard (hasConst f32OneBits c) $> x) a b
      guard (isScaledZ !(matchOverflowSafeTanh ctx rnId thId))

    matchGeluG : UOpId -> Maybe ()
    matchGeluG u = do
      (a, b) <- homeBin ctx rnId TF32 AluFMul u
      pairComm (\h, o => guard (isHalfGate h) *> matchOnePlusTanh o) a b
        <|> pairComm (\c, go => guard (hasConst f32HalfBits c) *> do
              (x, y) <- homeBin ctx rnId TF32 AluFMul go
              pairComm (\g, o => guard (g == gateId) *> matchOnePlusTanh o) x y) a b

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
  accTy, inTy : Ty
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

zeroInit : SearchCtx -> RegionId -> UOpNode -> Bool
zeroInit ctx useRgn z =
  ctx.isAnc z.home useRgn
  && case (z.instr, z.src) of
       (InstConst (CBits w s 0), []) => z.ty == TInt w s
       (InstConst (CF64 0), [])      => z.ty == TF64
       (InstCast CastNumNarrow, [u]) =>
         maybe False (\c => isFloatTy z.ty && c.ty == TF64 && c.instr == InstConst (CF64 0)
                            && ctx.isAnc c.home useRgn) (ctx.findNode u)
       (InstCast CastBitcast, [u]) =>
         maybe False (\c => ctx.isAnc c.home useRgn && case (z.ty, c.instr) of
           (TF64,  InstConst (CBits W64 _ raw)) => maskBits W64 raw == 0
           (TF32,  InstConst (CBits W32 _ raw)) => maskBits W32 raw == 0
           (TF16,  InstConst (CBits W16 _ raw)) => maskBits W16 raw == 0
           (TBF16, InstConst (CBits W16 _ raw)) => maskBits W16 raw == 0
           _ => False) (ctx.findNode u)
       _ => False

||| Single seeded contraction matcher consuming A4's sealed `CheckedBody`
||| directly (zero node/region map rebuild, zero duplicate DFS span table).
||| Structural ancestry (`bodyIsSubtree`) stays distinct from dominance.
export
parseSeededContraction :
  {0 ph : Phase} -> {0 ds : Declarations} ->
  CheckedBody ph ds -> Either ContractionReject (ContractionDesc, Bits32)
parseSeededContraction cb =
  if fg.retTy /= TUnit || any (not . null . decls) fg.regions then Left RejectNoContractionNest
  else parseBody (MkSearchCtx (bodyNode cb) (bodyRegion cb) (bodyIsSubtree cb) fg.regions fg.root)
  where
    fg : FnGraph
    fg = checkedGraph cb

    req : ContractionReject -> Maybe a -> Either ContractionReject a
    req e = maybe (Left e) Right

    bufferSlot : RegionNode -> Maybe OwnershipMode -> Ty -> UOpId -> Maybe Nat
    bufferSlot root mode el uid = do
      (slot, p) <- parameterAt root uid
      guard (maybe True (== p.argMode) mode && (p.argTy == TLArray 1 el || p.argTy == TArray 1 el)) $> slot

    scalarParamSlot : RegionNode -> OwnershipMode -> Ty -> UOpId -> Maybe Nat
    scalarParamSlot root reqMode reqTy uid = do
      (slot, p) <- parameterAt root uid
      guard (argSpec p == (reqTy, reqMode)) $> slot

    productLoad : SearchCtx -> RegionId -> Ty -> UOpId -> Maybe (UOpNode, MmaInputRounding)
    productLoad ctx kr accTy uid = do
      v <- ctx.findNode uid
      guard (v.home == kr && v.ty == accTy)
      (ld, rnd) <- case (v.instr, v.src) of
        (InstCast CastNumWiden, [u]) => do
          guard (v.ty == TF32)
          mid <- ctx.findNode u
          guard (mid.home == kr)
          case (mid.ty, mid.instr, mid.src) of
            (TF16, InstCast CastNumNarrow, [wId]) => do
              wNd <- ctx.findNode wId
              guard (wNd.home == kr && wNd.ty == TF32)
              (InstCast CastNumWiden, [rawId]) <- pure (wNd.instr, wNd.src) | _ => Nothing
              raw <- ctx.findNode rawId
              guard (raw.ty == TBF16) $> (raw, InputViaF16)
            (TF16, _, _)  => pure (mid, InputExact)
            (TBF16, _, _) => pure (mid, InputExact)
            _ => Nothing
        _ => Just (v, InputExact)
      guard (ld.instr == InstLoad && ld.home == kr) $> (ld, rnd)

    staticGe : SearchCtx -> UOpId -> UOpId -> Bool
    staticGe ctx sId mId = fromMaybe True [| (>=) (constI64At ctx.findNode sId) (constI64At ctx.findNode mId) |]

    extraOp : UOpNode -> ContractionReject
    extraOp nd = fromMaybe (RejectExtra nd.op nd.nodeId) $ do
      guard (nd.op == OpLoad || nd.op == OpArrayIndex)
      root <- bodyRegion cb fg.root
      RejectUnaccountedLoad <$> (head' nd.src >>= rootSlot root)

    checkStatements : SearchCtx -> RegionNode -> UOpId -> Maybe UOpId -> Either ContractionReject ()
    checkStatements ctx body first second =
      let exact = case body.stmts of
            [a]    => a == first && isNothing second
            [a, b] => (a == first && Just b == second) || (b == first && Just a == second)
            _      => False
      in unless exact $ maybe (Left (RejectSpine body.rgnId)) (Left . extraOp)
           (find (\u => u /= first && Just u /= second) body.stmts >>= ctx.findNode)

    verifyProdBody : SearchCtx -> RegionNode -> RegionNode -> UOpId ->
                     (RegionId -> UOpId -> Maybe ColumnRead) ->
                     Maybe (UOpId, UOpId, Nat) -> UOpId -> Either ContractionReject VerifiedProdBody
    verifyProdBody ctx root rn mp isColVarAt chunkHint redId = do
      red <- req RejectNoContractionNest (ctx.findNode redId)
      step <- req RejectNoContractionNest (viewReduction red)
      let AcAdd = step.combiner | _ => Left RejectNoContractionNest
      let (kr, kExt, initId) = (step.bodyId, step.extent, step.seed)
      when (red.home /= rn.rgnId || not (isDominatingExtent ctx rn.rgnId kExt)) (Left RejectNoContractionNest)
      seed <- req RejectNoContractionNest (ctx.findNode initId)
      seedBits <- req (RejectSeed initId) $
        if red.ty == TF32 then constF32Bits ctx rn.rgnId initId
        else if seed.ty == red.ty && zeroInit ctx rn.rgnId seed then Just 0 else Nothing
      rk <- req RejectNoContractionNest (ctx.findRgn kr)
      kp <- req RejectNoContractionNest (singleInduction rk)
      when (rk.parent /= Just rn.rgnId || rk.kind /= RgnReduceBody) (Left RejectNoContractionNest)
      ret <- req RejectNoContractionNest (ctx.findNode rk.term)
      let [pid] = ret.src | _ => Left RejectNoReductionMul
      when (ret.home /= kr || ret.instr /= InstReturn) (Left RejectNoContractionNest)
      prod <- req RejectNoReductionMul (ctx.findNode pid)
      let [aValId, bValId] = prod.src | _ => Left RejectNoReductionMul
      when (prod.home /= kr || prod.ty /= red.ty || prod.instr /= InstAlu (if isFloatTy red.ty then AluFMul else AluMul))
           (Left RejectNoReductionMul)
      (ld1, rnd1) <- req (RejectLoad aValId) (productLoad ctx kr red.ty aValId)
      (ld2, rnd2) <- req (RejectLoad bValId) (productLoad ctx kr red.ty bValId)
      when (ld1.nodeId == ld2.nodeId || ld1.ty /= ld2.ty || rnd1 /= rnd2) (Left (RejectOperands pid))
      checkStatements ctx rk ld1.nodeId (Just ld2.nodeId)
      let matchLhs : UOpNode -> Maybe (Nat, Affine2D)
          matchLhs ld = do
            [bufId, ixId] <- pure ld.src | _ => Nothing
            sl <- bufferSlot root Nothing ld.ty bufId
            aff <- parseAffine2D ctx kr mp kp ixId
            guard (isNothing aff.colShift) $> (sl, aff)
          matchColumn : UOpNode -> ColumnRead -> Maybe (Nat, RhsStorage UOpId, Maybe UOpId)
          matchColumn ld domain = do
            [bufId, ixId] <- pure ld.src | _ => Nothing
            sl <- bufferSlot root Nothing ld.ty bufId
            let isColVar = \u => isColVarAt kr u == Just domain
                split = if domain == WholeChunks then chunkHint else Nothing
            (do aff <- parseAffine2DWith ctx kr (== kp) isColVar ixId; guard (isNothing aff.rowShift) $> (sl, RhsStrided False aff.strideId, aff.colShift))
              <|> (do aff <- parseAffine2DWith ctx kr isColVar (== kp) ixId; guard (isNothing aff.colShift) $> (sl, RhsStrided True aff.strideId, aff.rowShift))
              <|> (do (bnVal, blkShift) <- parseBlockedRhsIndex ctx kr kp isColVar split kExt ixId; pure (sl, RhsBlockedN bnVal, blkShift))
          matchRhs = \ld => map (LogicalColumns,) (matchColumn ld LogicalColumns) <|> map (WholeChunks,) (matchColumn ld WholeChunks)
      ((lhsSlot, lhsAff), (rhsRead, rhsSlot, rhsStor, rhsNShift)) <- req (RejectIndex redId) $
        (do l <- matchLhs ld1; r <- matchRhs ld2; pure (l, r))
        <|> (do l <- matchLhs ld2; r <- matchRhs ld1; pure (l, r))
      when (lhsSlot == rhsSlot) (Left (RejectAlias lhsSlot))
      Right (MkVerifiedProdBody redId seedBits rk kExt step.accTy ld1.ty rnd1
             (foldArithmetic step.permission) lhsSlot lhsAff rhsSlot rhsStor rhsNShift rhsRead)

    dedupCheck : Ord a => List a -> (Bool, List a)
    dedupCheck = go SS.empty False []
      where
        go : SS.SortedSet a -> Bool -> List a -> List a -> (Bool, List a)
        go _ dup acc [] = (dup, reverse acc)
        go seen dup acc (x :: xs) =
          if SS.contains x seen then go seen True acc xs
          else go (SS.insert x seen) dup (x :: acc) xs

    hasDup : Ord a => List a -> Bool
    hasDup = fst . dedupCheck

    checkRegionAndNodeClosure : RegionNode -> RegionNode -> RegionNode -> List RegionNode -> Either ContractionReject ()
    checkRegionAndNodeClosure root rm rn rks =
      let expIds = root.rgnId :: rm.rgnId :: rn.rgnId :: map (.rgnId) rks
          expSet = foldl (flip SS.insert) SS.empty expIds
          accSet = foldl (\s, r => foldl (flip SS.insert) (SS.insert r.term s) r.stmts) SS.empty (root :: rm :: rn :: rks)
      in if hasDup expIds || hasDup (map (.rgnId) fg.regions) || length fg.regions /= length expIds
            || not (all (\r => SS.contains r.rgnId expSet) fg.regions)
           then Left RejectRegions
           else checkNodes expSet accSet fg.nodes
      where
        checkNodes : SS.SortedSet RegionId -> SS.SortedSet UOpId -> List UOpNode -> Either ContractionReject ()
        checkNodes _ _ [] = Right ()
        checkNodes expSet accSet (nd :: rest) =
          if not (SS.contains nd.home expSet) then Left (RejectOutside nd.nodeId)
          else if opRole nd.op /= RolePure && not (SS.contains nd.nodeId accSet) then Left (extraOp nd)
          else checkNodes expSet accSet rest

    parseRangeChild : SearchCtx -> RegionNode -> Either ContractionReject (UOpId, RegionNode, UOpId)
    parseRangeChild ctx parent = do
      let [rid] = parent.stmts | _ => Left RejectNoContractionNest
      rNd <- req RejectNoContractionNest (ctx.findNode rid)
      let (InstRange ax bodyId, [ext]) = (rNd.instr, rNd.src) | _ => Left RejectNoContractionNest
      when (rNd.home /= parent.rgnId || (ax /= AxisLoop && ax /= AxisGlobal)
            || not (isDominatingExtent ctx parent.rgnId ext)) (Left RejectNoContractionNest)
      child <- req RejectNoContractionNest (ctx.findRgn bodyId)
      iv <- req RejectNoContractionNest (singleInduction child)
      when (child.parent /= Just parent.rgnId || child.kind /= RgnRangeBody || not (unitReturn ctx.findNode child))
           (Left RejectNoContractionNest)
      Right (ext, child, iv)

    unwrapNarrowStore : SearchCtx -> RegionId -> Maybe (UOpId, Ty) -> UOpId -> Either ContractionReject (UOpId, Ty)
    unwrapNarrowStore ctx rnId expected stValId =
      let isNarrow = \nd => nd.home == rnId && nd.instr == InstCast CastNumNarrow && (nd.ty == TF16 || nd.ty == TBF16)
      in case (expected, ctx.findNode stValId) of
           (Just (coreId, coreTy), _) =>
             if stValId == coreId then Right (coreId, coreTy)
             else case ctx.findNode stValId of
               Just nd => if isNarrow nd && nd.src == [coreId] && coreTy == TF32 then Right (coreId, nd.ty)
                          else Left (RejectNarrow stValId)
               Nothing => Left RejectNoOutputStore
           (Nothing, Nothing) => Left RejectNoOutputStore
           (Nothing, Just nd) =>
             if nd.ty == TF32 then Right (stValId, TF32)
             else case (isNarrow nd, nd.src) of
               (True, [innerCore]) => Right (innerCore, nd.ty)
               _                   => Left (RejectNarrow stValId)

    resolveRowOff : RegionNode -> Maybe UOpId -> Maybe UOpId -> Either ContractionReject (Maybe Nat)
    resolveRowOff _ Nothing Nothing = Right Nothing
    resolveRowOff root (Just u) (Just v) =
      if u == v then maybe (Left RejectRowShift) (Right . Just) (rootSlot root u) else Left RejectRowShift
    resolveRowOff _ _ _ = Left RejectRowShift

    -- Structural descent over remaining graph nodes with cycle guard (zero arbitrary fuel).
    flattenBoolAnd : SearchCtx -> RegionId -> List UOpNode -> SS.SortedSet UOpId -> UOpId -> List UOpId
    flattenBoolAnd _   _      []          _    u = [u]
    flattenBoolAnd ctx useRgn (_ :: rest) seen u =
      if SS.contains u seen then [u] else case domNode ctx useRgn TBool u of
        Just nd => case (nd.instr, nd.src) of
          (InstWhere, [a, b, f]) =>
            if maybe False (\fn => fn.instr == InstConst (CBool False)) (domNode ctx useRgn TBool f)
              then let seen' = SS.insert u seen
                   in flattenBoolAnd ctx useRgn rest seen' a ++ flattenBoolAnd ctx useRgn rest seen' b
              else [u]
          _ => [u]
        Nothing => [u]

    unwrapWhereChain : SearchCtx -> RegionId -> (UOpId -> Bool) -> List UOpNode -> SS.SortedSet UOpId -> UOpId -> (List UOpId, UOpId)
    unwrapWhereChain _   _      _    []          _    u = ([], u)
    unwrapWhereChain ctx useRgn isFb (_ :: rest) seen u =
      if SS.contains u seen then ([], u) else case ctx.findNode u of
        Just nd => if ctx.isAnc nd.home useRgn then case (nd.instr, nd.src) of
            (InstWhere, [c, tVal, fVal]) =>
              if isFb fVal
                then let (cs, core) = unwrapWhereChain ctx useRgn isFb rest (SS.insert u seen) tVal
                     in (c :: cs, core)
                else ([], u)
            _ => ([], u)
          else ([], u)
        Nothing => ([], u)

    isExactChunkCol : SearchCtx -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Bool
    isExactChunkCol ctx useRgn pChunk cChunkCols pC u =
      maybe False (\aff => isNothing aff.rowShift && isNothing aff.colShift && eqExtent ctx.findNode aff.strideId cChunkCols)
            (parseAffine2D ctx useRgn pChunk pC u)

    matchInBounds : SearchCtx -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe (UOpId, UOpId)
    matchInBounds ctx useRgn pChunk cChunkCols pC condId = do
      (lhs, rhs) <- domBin ctx useRgn TBool AluSLt condId
      guard (isExactChunkCol ctx useRgn pChunk cChunkCols pC lhs && isDominatingPosInt ctx useRgn rhs) $> (lhs, rhs)

    stage1Column : SearchCtx -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe ColumnRead
    stage1Column ctx useRgn pChunk cChunkCols pC colId vExt candId =
      if candId == colId || isExactChunkCol ctx useRgn pChunk cChunkCols pC candId then Just WholeChunks
      else do
        (cId, tVal, fVal) <- domWhere ctx useRgn i64Ty candId
        (_, cV) <- matchInBounds ctx useRgn pChunk cChunkCols pC cId
        guard (eqExtent ctx.findNode cV vExt
               && (tVal == colId || isExactChunkCol ctx useRgn pChunk cChunkCols pC tVal)
               && domConstI64 ctx useRgn fVal == Just 0) $> LogicalColumns

    matchMaskOk : SearchCtx -> RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe ((Nat, ColumnRead), UOpId)
    matchMaskOk ctx root bodyRgn pChunk cChunkCols pC colId vExt condId = do
      nd <- domNode ctx bodyRgn TBool condId
      case (nd.instr, nd.src) of
        (InstAlu AluNe, [a, b]) => pairComm checkPair a b
        (InstAlu AluNot, [eqId]) => domBin ctx bodyRgn TBool AluEq eqId >>= uncurry (pairComm checkPair)
        _ => Nothing
      where
        unwrapMaskLoad : UOpId -> Maybe (UOpNode, Ty)
        unwrapMaskLoad u = do
          un <- ctx.findNode u
          guard (ctx.isAnc un.home bodyRgn)
          case (un.ty, un.instr, un.src) of
            (TInt W32 Signed, InstCast CastZExt, [srcId]) => do
              ld <- ctx.findNode srcId
              guard (ld.home == bodyRgn && ld.instr == InstLoad && ld.ty == TInt W8 Unsigned) $> (ld, TInt W32 Signed)
            (TInt W8 Unsigned, InstLoad, _) => guard (un.home == bodyRgn) $> (un, TInt W8 Unsigned)
            (TInt W32 Signed, InstLoad, _)  => guard (un.home == bodyRgn) $> (un, TInt W32 Signed)
            _ => Nothing

        checkPair : UOpId -> UOpId -> Maybe ((Nat, ColumnRead), UOpId)
        checkPair ldCand zeroCand = do
          (ld, cmpTy) <- unwrapMaskLoad ldCand
          z <- domNode ctx bodyRgn cmpTy zeroCand
          guard (case (cmpTy, z.instr) of
            (TInt w s, InstConst (CBits cw cs raw)) => w == cw && s == cs && maskBits cw raw == 0
            _ => False)
          [bufId, ixId] <- pure ld.src | _ => Nothing
          sl <- bufferSlot root (Just Borrow) ld.ty bufId
          read <- stage1Column ctx bodyRgn pChunk cChunkCols pC colId vExt ixId
          pure ((sl, read), ld.nodeId)

    parseValidConjuncts : SearchCtx -> RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> List UOpId -> Maybe ParsedValid
    parseValidConjuncts ctx _ bodyRgn pChunk cChunkCols pC [c] =
      (\(colId, vExt) => MkParsedValid colId vExt Nothing Nothing) <$> matchInBounds ctx bodyRgn pChunk cChunkCols pC c
    parseValidConjuncts ctx root bodyRgn pChunk cChunkCols pC [c1, c2] =
      pairComm (\ibC, mkC => do
        (colId, vExt) <- matchInBounds ctx bodyRgn pChunk cChunkCols pC ibC
        (mSlot, mLd) <- matchMaskOk ctx root bodyRgn pChunk cChunkCols pC colId vExt mkC
        pure (MkParsedValid colId vExt (Just mSlot) (Just mLd))) c1 c2
    parseValidConjuncts _ _ _ _ _ _ _ = Nothing

    unwrapFlatConds : SearchCtx -> RegionId -> (UOpId -> Bool) -> UOpId -> (List UOpId, UOpId)
    unwrapFlatConds ctx useRgn isFb u =
      let (conds, core) = unwrapWhereChain ctx useRgn isFb fg.nodes SS.empty u
      in (snd (dedupCheck (concatMap (flattenBoolAnd ctx useRgn fg.nodes SS.empty) conds)), core)

    unwrapOptValid : SearchCtx -> RegionNode -> RegionId -> UOpId -> UOpId -> UOpId ->
                     (UOpId -> Bool) -> ParsedValid -> UOpId -> Maybe UOpId
    unwrapOptValid ctx root bodyRgn pChunk cChunkCols pC isFb pv u =
      case unwrapFlatConds ctx bodyRgn isFb u of
        ([], _) => Just u
        (flat, core) => do
          pv2 <- parseValidConjuncts ctx root bodyRgn pChunk cChunkCols pC flat
          guard (eqExtent ctx.findNode pv2.vExt pv.vExt && pv2.maskSlot == pv.maskSlot && pv2.maskLdId == pv.maskLdId) $> core

    matchDiffFromMax : Bool -> SearchCtx -> RegionId -> UOpId -> UOpId -> Maybe UOpId
    matchDiffFromMax zMinusMax ctx bodyRgn rMaxId u = do
      let pick : Bool -> (UOpId, UOpId) -> Maybe UOpId
          pick fw (a, b) = if zMinusMax == fw then (guard (b == rMaxId) $> a) else (guard (a == rMaxId) $> b)
      nd <- ctx.findNode u
      guard (nd.home == bodyRgn && nd.ty == TF32)
      case (nd.instr, nd.src) of
        (InstAlu AluFSub, [a, b]) => pick True (a, b)
        (InstAlu AluFNeg, [subId]) => homeBin ctx bodyRgn TF32 AluFSub subId >>= pick False
        _ => Nothing

    matchExpZMinusMax : SearchCtx -> RegionId -> UOpId -> UOpId -> Maybe UOpId
    matchExpZMinusMax ctx bodyRgn rMaxId u = do
      eNd <- ctx.findNode u
      guard (eNd.home == bodyRgn && eNd.ty == TF32 && eNd.instr == InstAlu AluExp)
      [argId] <- pure eNd.src | _ => Nothing
      matchDiffFromMax True ctx bodyRgn rMaxId argId

    parseSoftcapCond : SearchCtx -> RegionNode -> RegionId -> UOpId -> Maybe (Nat, UOpId, Bool)
    parseSoftcapCond ctx root bodyRgn condId = do
      cNd <- domNode ctx bodyRgn TBool condId
      let check = \z0, capId, isGt => do
            guard (isConstF32 ctx bodyRgn f32ZeroBits z0)
            scSlot <- scalarParamSlot root Borrow TF32 capId
            pure (scSlot, capId, isGt)
      case (cNd.instr, cNd.src) of
        (InstAlu AluFLt, [z0, capId]) => check z0 capId True
        (InstAlu AluFLe, [capId, z0]) => check z0 capId False
        _ => Nothing

    isSoftcapOrSafe : SearchCtx -> RegionNode -> RegionId -> UOpId -> UOpId -> Bool
    isSoftcapOrSafe ctx root bodyRgn capId candId =
      candId == capId || fromMaybe False (do
        (cId, tVal, fVal) <- domWhere ctx bodyRgn TF32 candId
        (_, cCap, isGt) <- parseSoftcapCond ctx root bodyRgn cId
        guard (cCap == capId)
        pure (if isGt then tVal == capId && isConstF32 ctx bodyRgn f32OneBits fVal
              else fVal == capId && isConstF32 ctx bodyRgn f32OneBits tVal))

    parseLogitExpr : SearchCtx -> RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> UOpId ->
                     ParsedValid -> UOpId -> Either ContractionReject ParsedLogit
    parseLogitExpr ctx root bodyRgn mp pChunk cChunkCols pC pv zLogitId = do
      zNd <- req (RejectSoftcap zLogitId) (ctx.findNode zLogitId)
      let (InstWhere, [condCap, armT, armF]) = (zNd.instr, zNd.src) | _ => Left (RejectSoftcap zLogitId)
      when (zNd.home /= bodyRgn.rgnId || zNd.ty /= TF32) (Left (RejectSoftcap zLogitId))
      (scSlot, capId, isGt) <- req (RejectSoftcap condCap) (parseSoftcapCond ctx root bodyRgn.rgnId condCap)
      let (cappedId, zScaledId) = if isGt then (armT, armF) else (armF, armT)
      (cmA, cmB) <- req (RejectSoftcap cappedId) (homeBin ctx bodyRgn.rgnId TF32 AluFMul cappedId)
      thId <- req (RejectSoftcap cappedId) $
        pairComm (\c, t => guard (isSoftcapOrSafe ctx root bodyRgn.rgnId capId c) $> t) cmA cmB
      tanhArgId <- req (RejectTanh thId) (matchOverflowSafeTanh ctx bodyRgn.rgnId thId)
      (divNum, divDen) <- req (RejectTanh tanhArgId) (homeBin ctx bodyRgn.rgnId TF32 AluFDiv tanhArgId)
      when (divNum /= zScaledId || not (isSoftcapOrSafe ctx root bodyRgn.rgnId capId divDen)) (Left (RejectTanh tanhArgId))
      (smA, smB) <- req (RejectTemperature zScaledId) (homeBin ctx bodyRgn.rgnId TF32 AluFMul zScaledId)
      (invTSlot, dotId) <- req (RejectTemperature zScaledId) $
        pairComm (\s, d => (, d) <$> scalarParamSlot root Borrow TF32 s) smA smB
      let colPred = \r, u => stage1Column ctx r pChunk cChunkCols pC pv.colId pv.vExt u
          chunkHint = do ccVal <- constI64At ctx.findNode cChunkCols; (bnVal, _) <- blockedShiftFor ccVal; pure (pChunk, pC, bnVal)
      prod <- verifyProdBody ctx root bodyRgn mp colPred chunkHint dotId
      when (prod.seedBits /= 0) (Left (RejectSeed dotId))
      when (prod.accTy /= TF32 || isJust prod.lhsAff.rowShift || isJust prod.rhsNShift) (Left (RejectDot dotId))
      when (map Builtin.snd (listNth prod.lhsSlot fg.params) /= Just Borrow) (Left (RejectBorrow prod.lhsSlot))
      when (map Builtin.snd (listNth prod.rhsSlot fg.params) /= Just Borrow) (Left (RejectBorrow prod.rhsSlot))
      Right (MkParsedLogit prod pv.vExt invTSlot scSlot pv.maskSlot)

    verifyChunkReduceHdr : SearchCtx -> RegionNode -> AcOp -> Ty ->
                           (UOpId -> Bool) -> UOpNode -> Either ContractionReject ChunkReduceHdr
    verifyChunkReduceHdr ctx rChunk reqAc reqTy seedOk redNd = do
      step <- req RejectNoContractionNest (viewReduction redNd)
      let (bodyId, chunkExt, initId) = (step.bodyId, step.extent, step.seed)
      when (redNd.home /= rChunk.rgnId || step.combiner /= reqAc || step.accTy /= reqTy) (Left RejectNoContractionNest)
      let chunkFpc = foldArithmetic step.permission
      unless (mayReassociate step.permission && chunkFpc.allowApproxMath) (Left (RejectChunkLaw redNd.nodeId))
      unless (isDominatingPosInt ctx rChunk.rgnId chunkExt) (Left RejectNoContractionNest)
      unless (seedOk initId) (Left (RejectSeed initId))
      bodyRgn <- req RejectNoContractionNest (ctx.findRgn bodyId)
      colP <- req RejectNoContractionNest (singleInduction bodyRgn)
      when (bodyRgn.parent /= Just rChunk.rgnId || bodyRgn.kind /= RgnReduceBody) (Left RejectNoContractionNest)
      retValId <- req RejectNoContractionNest (returnedValue ctx.findNode bodyRgn)
      Right (MkChunkReduceHdr redNd bodyRgn colP chunkExt retValId chunkFpc)

    verifyChunkBody : SearchCtx -> RegionNode -> UOpId -> UOpId -> ChunkReduceHdr ->
                      (UOpId -> Bool) ->
                      (List UOpId -> UOpId -> Either ContractionReject (ParsedValid, UOpId)) ->
                      Either ContractionReject ParsedLogit
    verifyChunkBody ctx root mp pChunk hdr isFb extract = do
      (flat, core) <- case unwrapFlatConds ctx hdr.bodyRgn.rgnId isFb hdr.retValId of
        ([], _) => Left (RejectMask hdr.retValId)
        res     => Right res
      (pv, zId) <- extract flat core
      pl <- parseLogitExpr ctx root hdr.bodyRgn mp pChunk hdr.chunkExt hdr.colP pv zId
      checkStatements ctx hdr.bodyRgn pl.prod.redId pv.maskLdId $> pl

    validOf : SearchCtx -> RegionNode -> UOpId -> ChunkReduceHdr -> List UOpId -> Either ContractionReject ParsedValid
    validOf ctx root pChunk hdr conds =
      req (RejectMask hdr.retValId) (parseValidConjuncts ctx root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP conds)

    rhsStrideCheck : SearchCtx -> VerifiedProdBody -> UOpId -> Bool
    rhsStrideCheck ctx prod nExt = case prod.rhsStorage of
      RhsStrided False ldB => staticGe ctx ldB nExt
      RhsStrided True  ldB => staticGe ctx ldB prod.kExt
      RhsBlockedN _        => True

    verifyStage1Store : SearchCtx -> RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> Ty ->
                        UOpNode -> Either ContractionReject (Nat, UOpId)
    verifyStage1Store ctx root rChunk mp pChunk cNumChunks reqTy stNd = do
      let (InstStore, [bufId, ixId, _]) = (stNd.instr, stNd.src) | _ => Left RejectNoOutputStore
      when (stNd.home /= rChunk.rgnId) (Left RejectNoOutputStore)
      outSlot <- req RejectChunkOutputs (bufferSlot root (Just Unique) reqTy bufId)
      outAff <- req RejectNoOutputStore (parseAffine2D ctx rChunk.rgnId mp pChunk ixId)
      when (isJust outAff.rowShift || isJust outAff.colShift || not (eqExtent ctx.findNode outAff.strideId cNumChunks))
           (Left (RejectChunkIndex ixId))
      Right (outSlot, outAff.strideId)

    sameParsedLogit : (UOpId -> Maybe UOpNode) -> ParsedLogit -> ParsedLogit -> Bool
    sameParsedLogit findN a b =
      eqExtent findN a.vExt b.vExt && a.invTempSlot == b.invTempSlot
      && a.softcapSlot == b.softcapSlot && a.maskSlot == b.maskSlot
      && a.prod.inTy == b.prod.inTy && a.prod.inRounding == b.prod.inRounding
      && a.prod.rhsRead == b.prod.rhsRead && eqExtent findN a.prod.kExt b.prod.kExt
      && a.prod.lhsSlot == b.prod.lhsSlot && eqExtent findN a.prod.lhsAff.strideId b.prod.lhsAff.strideId
      && a.prod.rhsSlot == b.prod.rhsSlot && eqRhsStorage findN a.prod.rhsStorage b.prod.rhsStorage

    parseOnlineVocabStage1 : SearchCtx -> RegionNode -> RegionNode -> RegionNode ->
                             UOpId -> UOpId -> UOpId -> UOpId -> List UOpId ->
                             Either ContractionReject ContractionDesc
    parseOnlineVocabStage1 ctx root rM rChunk mExt cNumChunks mp pChunk stmts = do
      (reds, stores) <- splitChunkStmts 0 stmts [] []
      (rMaxPos, rMaxNd, addAPos, addANd, addBPos, addBNd, rArgPos, rArgNd) <- classifyChunkReds reds
      let isNegInf = \r => isConstF32 ctx r f32NegInfBits
          isZeroF  = \r => isConstF32 ctx r f32ZeroBits
          isZeroN  = \r, u => maybe False (zeroInit ctx r) (ctx.findNode u)
          isMaxI32 = \r, u => (do nd <- domNode ctx r (TInt W32 Signed) u
                                  InstConst (CBits W32 Signed raw) <- pure nd.instr | _ => Nothing
                                  pure (interpBits W32 Signed raw)) == Just int32MaxVal
      hdrMax  <- verifyChunkReduceHdr ctx rChunk AcMax TF32 (isNegInf rChunk.rgnId) rMaxNd
      hdrAddA <- verifyChunkReduceHdr ctx rChunk AcAdd TF32 (isZeroN rChunk.rgnId) addANd
      hdrAddB <- verifyChunkReduceHdr ctx rChunk AcAdd TF32 (isZeroN rChunk.rgnId) addBNd
      hdrArg  <- verifyChunkReduceHdr ctx rChunk AcMin (TInt W32 Signed) (isMaxI32 rChunk.rgnId) rArgNd
      let cChunkCols = hdrMax.chunkExt
      when (not (eqExtent ctx.findNode cChunkCols hdrAddA.chunkExt && eqExtent ctx.findNode cChunkCols hdrAddB.chunkExt && eqExtent ctx.findNode cChunkCols hdrArg.chunkExt))
           (Left RejectChunks)
      let optNeg = \hdr, pv, u => unwrapOptValid ctx root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP (isNegInf hdr.bodyRgn.rgnId) pv u
          checkMax = verifyChunkBody ctx root mp pChunk hdrMax (isNegInf hdrMax.bodyRgn.rgnId) $ \flat, zId =>
            (, zId) <$> validOf ctx root pChunk hdrMax flat
          checkSum = \hdr => verifyChunkBody ctx root mp pChunk hdr (isZeroF hdr.bodyRgn.rgnId) $ \flat, expId => do
            pv <- validOf ctx root pChunk hdr flat
            zCand <- req (RejectStatistic expId) (matchExpZMinusMax ctx hdr.bodyRgn.rgnId rMaxNd.nodeId expId)
            (pv,) <$> req (RejectMask hdr.retValId) (optNeg hdr pv zCand)
          checkW = \hdr => verifyChunkBody ctx root mp pChunk hdr (isZeroF hdr.bodyRgn.rgnId) $ \flat, mulId => do
            pv <- validOf ctx root pChunk hdr flat
            (mA, mB) <- req (RejectStatistic mulId) (homeBin ctx hdr.bodyRgn.rgnId TF32 AluFMul mulId)
            let tryOrd = \eSide, dSide => do
                  eCore <- unwrapOptValid ctx root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP (isZeroF hdr.bodyRgn.rgnId) pv eSide
                  z1 <- matchExpZMinusMax ctx hdr.bodyRgn.rgnId rMaxNd.nodeId eCore >>= optNeg hdr pv
                  z2 <- matchDiffFromMax False ctx hdr.bodyRgn.rgnId rMaxNd.nodeId dSide >>= optNeg hdr pv
                  guard (z1 == z2) $> z1
            (pv,) <$> req (RejectStatistic mulId) (pairComm tryOrd mA mB)
      pMax <- checkMax
      ((rSumPos, hdrSum, pSum), (rWPos, hdrW, pW)) <-
        case (checkSum hdrAddA, checkW hdrAddB) of
          (Right ps, Right pw) => Right ((addAPos, hdrAddA, ps), (addBPos, hdrAddB, pw))
          _ => case (checkSum hdrAddB, checkW hdrAddA) of
                 (Right ps, Right pw) => Right ((addBPos, hdrAddB, ps), (addAPos, hdrAddA, pw))
                 (Left err, _)        => Left err
                 (_, Left err)        => Left err
      pArg <- verifyChunkBody ctx root mp pChunk hdrArg (isMaxI32 hdrArg.bodyRgn.rgnId) $ \flat, truncId => do
        (zCand, remConds) <- req (RejectMask hdrArg.retValId) (extractEqMax rMaxNd.nodeId hdrArg.bodyRgn.rgnId [] flat)
        pv <- validOf ctx root pChunk hdrArg remConds
        tNd <- req (RejectStatistic truncId) (ctx.findNode truncId)
        let (InstCast CastTrunc, [colArg]) = (tNd.instr, tNd.src) | _ => Left (RejectStatistic truncId)
        when (tNd.ty /= TInt W32 Signed || not (ctx.isAnc tNd.home hdrArg.bodyRgn.rgnId)
              || isNothing (stage1Column ctx hdrArg.bodyRgn.rgnId pChunk hdrArg.chunkExt hdrArg.colP pv.colId pv.vExt colArg))
             (Left (RejectStatistic truncId))
        (pv,) <$> req (RejectMask zCand) (optNeg hdrArg pv zCand)
      when (not (rMaxPos < rSumPos && rMaxPos < rWPos && rMaxPos < rArgPos)) (Left RejectChunkOrder)
      when (not (sameParsedLogit ctx.findNode pMax pSum && sameParsedLogit ctx.findNode pMax pW && sameParsedLogit ctx.findNode pMax pArg)) (Left RejectLogits)
      when (not (fromMaybe True [| (\cc, nc, vv => isJust (chunkPadding nc cc vv))
                                    (constI64At ctx.findNode cChunkCols) (constI64At ctx.findNode cNumChunks) (constI64At ctx.findNode pMax.vExt) |]))
           (Left RejectChunks)
      when (not (staticGe ctx pMax.prod.lhsAff.strideId pMax.prod.kExt && rhsStrideCheck ctx pMax.prod pMax.vExt)) (Left RejectStride)
      let checkOutStore : Nat -> UOpId -> Ty -> Either ContractionReject (Nat, UOpId)
          checkOutStore rPos redId reqTy = do
            (stPos, stNd) <- findStoreFor redId stores
            when (not (rPos < stPos)) (Left RejectChunkOrder)
            verifyStage1Store ctx root rChunk mp pChunk cNumChunks reqTy stNd
      (partMaxSlot, outStrideId) <- checkOutStore rMaxPos rMaxNd.nodeId TF32
      (partSumSlot, _)           <- checkOutStore rSumPos hdrSum.redNd.nodeId TF32
      (partWSlot, _)             <- checkOutStore rWPos hdrW.redNd.nodeId TF32
      (partArgmaxSlot, _)        <- checkOutStore rArgPos rArgNd.nodeId (TInt W32 Signed)
      let outSlots = [partMaxSlot, partSumSlot, partWSlot, partArgmaxSlot]
          inSlots  = pMax.prod.lhsSlot :: pMax.prod.rhsSlot :: maybe [] (\m => [fst m]) pMax.maskSlot
      when (hasDup outSlots || any (\s => elem s inSlots) outSlots) (Left RejectChunkOutputs)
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
        splitChunkStmts : Nat -> List UOpId -> List (Nat, UOpNode) -> List (Nat, UOpNode) ->
                          Either ContractionReject (List (Nat, UOpNode), List (Nat, UOpNode))
        splitChunkStmts _ [] rs ss = Right (reverse rs, reverse ss)
        splitChunkStmts idx (sid :: rest) rs ss = case ctx.findNode sid of
          Nothing => Left RejectNoContractionNest
          Just nd => case nd.op of
            OpReduce     => splitChunkStmts (S idx) rest ((idx, nd) :: rs) ss
            OpStore      => splitChunkStmts (S idx) rest rs ((idx, nd) :: ss)
            OpLoad       => Left (extraOp nd)
            OpArrayIndex => Left (extraOp nd)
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

        extractEqMax : UOpId -> RegionId -> List UOpId -> List UOpId -> Maybe (UOpId, List UOpId)
        extractEqMax _ _ _ [] = Nothing
        extractEqMax maxId bodyR rev (c :: rest) =
          let eq = domBin ctx bodyR TBool AluFEq c >>= uncurry (pairComm (\x, y => guard (x == maxId) $> y))
          in maybe (extractEqMax maxId bodyR (c :: rev) rest) (\zC => Just (zC, reverse rev ++ rest)) eq

    verifyProductStore : SearchCtx -> RegionNode -> RegionNode -> UOpId -> UOpId ->
                         UOpId -> VerifiedProdBody -> Maybe (UOpId, Ty) ->
                         (UOpId -> Ty -> Either ContractionReject ()) ->
                         Either ContractionReject (Nat, Affine2D, Ty)
    verifyProductStore ctx root rN mp np storeId prod expectedCore checkCore = do
      st <- req RejectNoOutputStore (ctx.findNode storeId)
      let [outBufId, outIxId, stValId] = st.src | _ => Left RejectNoOutputStore
      when (st.instr /= InstStore || st.home /= rN.rgnId) (Left RejectNoOutputStore)
      (coreValId, outTy) <- unwrapNarrowStore ctx rN.rgnId expectedCore stValId
      checkCore coreValId outTy
      outSlot <- req RejectNoOutputStore (bufferSlot root Nothing outTy outBufId)
      when (outSlot == prod.lhsSlot || outSlot == prod.rhsSlot) (Left (RejectAlias outSlot))
      outAff <- req RejectNoOutputStore (parseAffine2D ctx rN.rgnId mp np outIxId)
      when (isJust outAff.colShift) (Left RejectNoOutputStore)
      Right (outSlot, outAff, outTy)

    parseBody : SearchCtx -> Either ContractionReject (ContractionDesc, Bits32)
    parseBody ctx = do
      root <- req RejectNoContractionNest (ctx.findRgn fg.root)
      when (root.kind /= RgnFnBody || isJust root.parent || not (unitReturn ctx.findNode root)) (Left RejectNoContractionNest)
      (mExt, rM, mp) <- parseRangeChild ctx root
      (nExt, rN, np) <- parseRangeChild ctx rM
      case rN.stmts of
        [redId, storeId] => do
          b <- verifyProdBody ctx root rN mp (\_, u => guard (u == np) $> LogicalColumns) Nothing redId
          when (isJust b.rhsNShift) (Left (RejectIndex redId))
          (outSlot, outAff, outTy) <- verifyProductStore ctx root rN mp np storeId b (Just (b.redId, b.accTy)) (\_, _ => Right ())
          rowOff <- resolveRowOff root b.lhsAff.rowShift outAff.rowShift
          when (not (staticGe ctx b.lhsAff.strideId b.kExt && rhsStrideCheck ctx b nExt && staticGe ctx outAff.strideId nExt))
               (Left RejectStride)
          checkRegionAndNodeClosure root rM rN [b.rk]
          Right (productDesc mExt nExt b rowOff outSlot outAff.strideId outTy FormDenseSingle b.fpContract, b.seedBits)

        [red1Id, red2Id, storeId] => do
          b1 <- verifyProdBody ctx root rN mp (\_, u => guard (u == np) $> LogicalColumns) Nothing red1Id
          b2 <- verifyProdBody ctx root rN mp (\_, u => guard (u == np) $> LogicalColumns) Nothing red2Id
          when (b1.seedBits /= 0 || b2.seedBits /= 0) (Left (RejectSeed (if b1.seedBits /= 0 then red1Id else red2Id)))
          when (b1.rk.rgnId == b2.rk.rgnId) (Left RejectRegions)
          when (b1.accTy /= TF32 || b2.accTy /= TF32 || b1.inTy /= b2.inTy || b1.inRounding /= b2.inRounding) (Left RejectPairInputs)
          when (not (eqExtent ctx.findNode b1.kExt b2.kExt)) (Left RejectPairExtent)
          when (b1.lhsSlot /= b2.lhsSlot || not (eqExtent ctx.findNode b1.lhsAff.strideId b2.lhsAff.strideId)
                || isJust b1.lhsAff.rowShift || isJust b2.lhsAff.rowShift
                || b1.rhsSlot /= b2.rhsSlot || not (eqRhsStorage ctx.findNode b1.rhsStorage b2.rhsStorage)) (Left RejectPairLayout)
          (gateB, upB, upOffNode) <- case (b1.rhsNShift, b2.rhsNShift) of
            (Nothing, Just uOff) => Right (b1, b2, uOff)
            (Just uOff, Nothing) => Right (b2, b1, uOff)
            _                    => Left RejectSlice
          let upOffOk = eqExtent ctx.findNode upOffNode nExt || fromMaybe False
                          [| (\uV, nV => uV >= nV && uV > 0) (constI64At ctx.findNode upOffNode) (constI64At ctx.findNode nExt) |]
          when (not upOffOk) (Left RejectSlice)
          let rhsOk = case gateB.rhsStorage of
                RhsStrided True  ldB => staticGe ctx ldB gateB.kExt
                RhsStrided False ldB => fromMaybe True [| (\sV, aV, bV => sV >= aV + bV)
                                          (constI64At ctx.findNode ldB) (constI64At ctx.findNode upOffNode) (constI64At ctx.findNode nExt) |]
                RhsBlockedN _        => True
          when (not (staticGe ctx gateB.lhsAff.strideId gateB.kExt && rhsOk)) (Left RejectStride)
          (outSlot, outAff, outTy) <- verifyProductStore ctx root rN mp np storeId gateB Nothing
                                        (\coreValId, _ => matchGeGluTanhDag ctx rN.rgnId gateB.redId upB.redId coreValId)
          when (isJust outAff.rowShift || not (staticGe ctx outAff.strideId nExt)) (Left RejectNoOutputStore)
          checkRegionAndNodeClosure root rM rN [gateB.rk, upB.rk]
          Right (productDesc mExt nExt gateB Nothing outSlot outAff.strideId outTy (FormGateUpGeGlu upOffNode)
                   (meetFpContract gateB.fpContract upB.fpContract), 0)

        ss@[_, _, _, _, _, _, _, _] =>
          map (, 0) (parseOnlineVocabStage1 ctx root rM rN mExt nExt mp np ss)

        _ => maybe (Left RejectNoContractionNest) (Left . extraOp)
               (find (\sid => maybe False (\nd => nd.op == OpLoad || nd.op == OpArrayIndex) (ctx.findNode sid)) rN.stmts >>= ctx.findNode)

export
rowPitch : (UOpId -> Maybe UOpNode) -> UOpId -> UOpId -> UOpId -> Maybe UOpId
rowPitch at row col ix = do
  add <- at ix
  [a, b] <- pure add.src | _ => Nothing
  guard (add.instr == InstAlu AluAdd && add.ty == i64Ty && (a == col || b == col))
  mul <- at (if a == col then b else a)
  [x, y] <- pure mul.src | _ => Nothing
  guard (mul.instr == InstAlu AluMul && mul.ty == add.ty && (x == row || y == row))
  pure (if x == row then y else x)

public export
denseIndex : (UOpId -> Maybe UOpNode) -> UOpId -> UOpId -> UOpId -> UOpId -> Bool
denseIndex at row width col ix = maybe False (eqExtent at width) (rowPitch at row col ix)

public export
cpuLanes : CpuProfileId -> Ty -> Nat
cpuLanes cpu ty = max 1 (natDiv (cpuSimdBytes cpu) (tyElemBytes ty))

export
elementWidth : Nat
elementWidth = 16
