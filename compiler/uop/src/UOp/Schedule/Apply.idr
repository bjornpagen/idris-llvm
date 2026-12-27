-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact arithmetic for online sums of gaps. This identity over naturals
||| gives no permission to reorder a floating-point reduction.
module UOp.Schedule.Apply

import Data.Bits
import Data.List
import Data.Nat
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Spec
import UOp.Typed
import UOp.Types

%default total
%hide UOp.TargetProofs.MmaGeom.m
%hide UOp.TargetProofs.MmaGeom.k

public export
i64T : Ty
i64T = TInt W64 Signed

public export
natMax : Nat -> Nat -> Nat
natMax Z     b     = b
natMax (S a) Z     = S a
natMax (S a) (S b) = S (natMax a b)

public export
maxList : Nat -> List Nat -> Nat
maxList acc []        = acc
maxList acc (x :: xs) = maxList (natMax acc x) xs

public export
sumGaps : Nat -> List Nat -> Nat
sumGaps _ []        = 0
sumGaps m (x :: xs) = minus m x + sumGaps m xs

||| Single-pass online step maintaining `(count, runningMax, runningGapSum)`.
public export
onlineStep : (Nat, Nat, Nat) -> Nat -> (Nat, Nat, Nat)
onlineStep (cnt, m, d) x =
  let m' = natMax m x
  in (S cnt, m', d + cnt * minus m' m + minus m' x)

public export
onlineRun : (Nat, Nat, Nat) -> List Nat -> (Nat, Nat, Nat)
onlineRun st []        = st
onlineRun st (x :: xs) = onlineRun (onlineStep st x) xs

0 lteMaxLeft : (a, b : Nat) -> LTE a (natMax a b)
lteMaxLeft Z     _     = LTEZero
lteMaxLeft (S a) Z     = reflexive {rel = LTE}
lteMaxLeft (S a) (S b) = LTESucc (lteMaxLeft a b)

0 lteMaxRight : (a, b : Nat) -> LTE b (natMax a b)
lteMaxRight Z     b     = reflexive {rel = LTE}
lteMaxRight (S _) Z     = LTEZero
lteMaxRight (S a) (S b) = LTESucc (lteMaxRight a b)

0 minusZeroSplit : (m, m' : Nat) -> LTE m m' -> m' = m + minus m' m
minusZeroSplit Z     m'     _           = sym (minusZeroRight m')
minusZeroSplit (S _) Z      p           = absurd p
minusZeroSplit (S m) (S m') (LTESucc p) = cong S (minusZeroSplit m m' p)

0 minusSplit : (x, m, m' : Nat) -> LTE x m -> LTE m m' ->
               minus m' x = minus m x + minus m' m
minusSplit Z     Z     Z      _          _          = Refl
minusSplit Z     Z     (S m') _          _          = Refl
minusSplit Z     (S m) Z      _          q          = absurd q
minusSplit Z     (S m) (S m') _          (LTESucc p) = cong S (minusZeroSplit m m' p)
minusSplit (S _) Z     _      p          _          = absurd p
minusSplit (S _) (S _) Z      _          q          = absurd q
minusSplit (S x) (S m) (S m') (LTESucc p) (LTESucc q) = minusSplit x m m' p q

public export
data AllLte : Nat -> List Nat -> Type where
  ALNil  : AllLte m []
  ALCons : LTE x m -> AllLte m xs -> AllLte m (x :: xs)

0 allLteWeaken : LTE m m' -> AllLte m xs -> AllLte m' xs
allLteWeaken _  ALNil        = ALNil
allLteWeaken le (ALCons h t) = ALCons (transitive h le) (allLteWeaken le t)

0 sumGapsRescale : (m, m' : Nat) -> (xs : List Nat) ->
                   AllLte m xs -> LTE m m' ->
                   sumGaps m' xs = sumGaps m xs + length xs * minus m' m
sumGapsRescale _ _  []        _            _  = Refl
sumGapsRescale m m' (x :: xs) (ALCons h t) le =
  rewrite minusSplit x m m' h le in
  rewrite sumGapsRescale m m' xs t le in
  rewrite sym (plusAssociative (minus m x) (minus m' m) (sumGaps m xs + length xs * minus m' m)) in
  rewrite plusAssociative (minus m' m) (sumGaps m xs) (length xs * minus m' m) in
  rewrite plusCommutative (minus m' m) (sumGaps m xs) in
  rewrite sym (plusAssociative (sumGaps m xs) (minus m' m) (length xs * minus m' m)) in
  plusAssociative (minus m x) (sumGaps m xs) (minus m' m + length xs * minus m' m)

0 onlineRunInv : (seen, rest : List Nat) -> (m : Nat) -> AllLte m seen ->
                 onlineRun (length seen, m, sumGaps m seen) rest =
                 (length seen + length rest, maxList m rest, sumGaps (maxList m rest) (seen ++ rest))
onlineRunInv seen [] m _ =
  rewrite plusZeroRightNeutral (length seen) in
  rewrite appendNilRightNeutral seen in Refl
onlineRunInv seen (x :: xs) m allLe =
  let leM = lteMaxLeft m x
      leX = lteMaxRight m x
      allNext = appendAll (allLteWeaken leM allLe) (ALCons leX ALNil)
      lenEq : (length (seen ++ [x]) = S (length seen))
      lenEq = lenSnoc seen x
      sumEq : (sumGaps m seen + length seen * minus (natMax m x) m + minus (natMax m x) x = sumGaps (natMax m x) (seen ++ [x]))
      sumEq = rewrite sumGapsAppend (natMax m x) seen x in rewrite sumGapsRescale m (natMax m x) seen allLe leM in Refl
      lhsEq : (onlineRun (S (length seen), natMax m x, sumGaps m seen + length seen * minus (natMax m x) m + minus (natMax m x) x) xs
               = onlineRun (length (seen ++ [x]), natMax m x, sumGaps (natMax m x) (seen ++ [x])) xs)
      lhsEq = rewrite lenEq in rewrite sumEq in Refl
      rhsLen : (length (seen ++ [x]) + length xs = length seen + S (length xs))
      rhsLen = rewrite lenEq in plusSuccRightSucc (length seen) (length xs)
      rhsApp : ((seen ++ [x]) ++ xs = seen ++ (x :: xs))
      rhsApp = sym (appendAssociative seen [x] xs)
  in trans lhsEq (rewrite sym rhsLen in rewrite sym rhsApp in onlineRunInv (seen ++ [x]) xs (natMax m x) allNext)
  where
    0 lenSnoc : (as : List a) -> (y : a) -> length (as ++ [y]) = S (length as)
    lenSnoc []        _ = Refl
    lenSnoc (_ :: as) y = cong S (lenSnoc as y)

    0 appendAll : AllLte k as -> AllLte k bs -> AllLte k (as ++ bs)
    appendAll ALNil        bs = bs
    appendAll (ALCons h t) bs = ALCons h (appendAll t bs)

    0 sumGapsAppend : (k : Nat) -> (as : List Nat) -> (y : Nat) ->
                      sumGaps k (as ++ [y]) = sumGaps k as + minus k y
    sumGapsAppend k []        y = plusZeroRightNeutral (minus k y)
    sumGapsAppend k (a :: as) y =
      rewrite sumGapsAppend k as y in plusAssociative (minus k a) (sumGaps k as) (minus k y)

||| A single scan gives the same maximum and gap sum as two passes over naturals.
public export
0 onlineRescaleSound : (xs : List Nat) ->
                       onlineRun (0, 0, 0) xs = (length xs, maxList 0 xs, sumGaps (maxList 0 xs) xs)
onlineRescaleSound xs = onlineRunInv [] xs 0 ALNil

||| Explicit S2 merge boundary witness: the natural-number identity above
||| grants NO permission to reorder strict floating-point reductions.
public export
record OnlineMergeSpec where
  constructor MkOnlineMergeSpec
  chunkContract : FpContract
  0 permitsMerge : (chunkContract.allowReassoc && chunkContract.allowApproxMath) = True
  0 natIdentity  : (xs : List Nat) ->
                   onlineRun (0, 0, 0) xs = (length xs, maxList 0 xs, sumGaps (maxList 0 xs) xs)

-- Array kernels and scheduled kernels use one state thread. Only the
-- instruction emitters can mint references. The type and the reduction
-- index's region are erased once the corresponding instructions exist.
public export
i32T : Ty
i32T = TInt W32 Signed

export
data Operand : Ty -> Type where
  Result : UOpId -> Operand t

export
data IndexParam : RegionId -> Type where
  Counter : BlockArg -> IndexParam r

export
(.ref) : Operand t -> UOpId
(.ref) (Result u) = u

export
(.counter) : IndexParam r -> UOpId
(.counter) (Counter a) = a.argId

export
(.indexArg) : IndexParam r -> BlockArg
(.indexArg) (Counter a) = a

record GraphAcc where
  constructor MkGraphAcc
  nextId   : Bound Definitions
  nextRgn  : Bound Regions
  nodesRev : List UOpNode

export
data BuildM : Type -> Type where
  MkBuildM : (GraphAcc -> (a, GraphAcc)) -> BuildM a

export
Functor BuildM where
  map g (MkBuildM f) = MkBuildM (\s => let (a, s1) = f s in (g a, s1))

export
Applicative BuildM where
  pure x = MkBuildM (\s => (x, s))
  (MkBuildM ff) <*> (MkBuildM fa) = MkBuildM $ \s =>
    let (g, s1) = ff s
        (a, s2) = fa s1
    in (g a, s2)

export
Monad BuildM where
  (MkBuildM fa) >>= k = MkBuildM $ \s =>
    let (a, s1) = fa s
        MkBuildM fb = k a
    in fb s1

fresh : (UOpId -> UOpNode) -> BuildM UOpId
fresh node = MkBuildM $ \st =>
  let (nid, end) = allot st.nextId
  in (nid, { nextId := end, nodesRev $= (node nid ::) } st)

||| Child regions are numbered from 1. `buildFnGraph` owns the root region 0.
export
freshRgn : BuildM RegionId
freshRgn = MkBuildM $ \st => let (r, end) = allot st.nextRgn in (r, { nextRgn := end } st)

emitRecipe : RegionId -> PureKey -> BuildM UOpId
emitRecipe r key = fresh $ \u => recipeNode u r key

emitBits : Width -> Signedness -> Integer -> RegionId -> BuildM UOpId
emitBits w sign n r = emitRecipe r (PKConst (CBits w sign (maskBits w n)))

export
blockParam : Ty -> OwnershipMode -> BuildM BlockArg
blockParam ty mode = MkBuildM $ \st =>
  let (u, end) = allot st.nextId in (MkBlockArg u ty mode, { nextId := end } st)

||| Keep the argument that binds this typed operand beside its use.
export
typedParam : (t : Ty) -> OwnershipMode -> BuildM (BlockArg, Operand t)
typedParam t mode = do
  arg <- blockParam t mode
  pure (arg, Result arg.argId)

export
emitI64 : Integer -> RegionId -> BuildM UOpId
emitI64 = emitBits W64 Signed

export
emitU64 : Integer -> RegionId -> BuildM UOpId
emitU64 = emitBits W64 Unsigned

export
emitU32 : Integer -> RegionId -> BuildM UOpId
emitU32 = emitBits W32 Unsigned

export
extent : Nat -> RegionId -> BuildM (Operand (TInt W64 Signed))
extent n r = Result <$> emitI64 (cast n) r

export
int32 : Integer -> RegionId -> BuildM (Operand (TInt W32 Signed))
int32 v r = Result <$> emitBits W32 Signed v r

export
reductionIndex : (body : RegionId) -> BuildM (IndexParam body)
reductionIndex body = Counter <$> blockParam i64T Borrow

export
emitBool : Bool -> RegionId -> BuildM UOpId
emitBool b r = emitRecipe r (PKConst (CBool b))

export
emitFloatBits : (ty : Ty) -> {auto 0 flt : IsArithFloat ty} -> Bits64 -> RegionId -> BuildM UOpId
emitFloatBits TF64 bits r = emitRecipe r (PKConst (CF64 bits))
emitFloatBits ty {flt} bits r = do
  c64 <- emitRecipe r (PKConst (CF64 bits))
  emitRecipe r (PKCast CastNumNarrow ty c64 {scalar = floatCast CastNumNarrow flt})

export
floatValue : (t : Ty) -> {auto 0 flt : IsArithFloat t} -> Bits64 -> RegionId -> BuildM (Operand t)
floatValue t {flt} bits r = Result <$> emitFloatBits t {flt} bits r

export
emitAlu : (op : AluOp) -> Ty -> RegionId -> (xs : List UOpId) ->
          {auto 0 size : aluArity op = length xs} -> BuildM UOpId
emitAlu op ty r srcs {size} = emitRecipe r (PKAlu op ty srcs {size})

export
emitCast : (cop : CastOp) -> (ty : Ty) -> RegionId -> UOpId ->
           {auto 0 scalar : scalarCast cop ty = True} -> BuildM UOpId
emitCast cop ty r src {scalar} = emitRecipe r (PKCast cop ty src {scalar})

export
emitWhere : (ty : Ty) -> {auto 0 scalar : isManagedTy ty = False} ->
            RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitWhere ty {scalar} r c a b = emitRecipe r (PKWhere ty c a b {scalar})

export
whereValue : (ty : Ty) -> {auto 0 scalar : isManagedTy ty = False} ->
             RegionId -> UOpId -> UOpId -> UOpId -> BuildM (Operand ty)
whereValue t {scalar} r c a b = Result <$> emitWhere t {scalar} r c a b

export
emitBoolAnd : RegionId -> UOpId -> UOpId -> BuildM UOpId
emitBoolAnd r a b = emitBool False r >>= emitWhere TBool r a b

export
rowIndex : RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
rowIndex r i stride j = do
  base <- emitAlu AluMul i64T r [i, stride]
  emitAlu AluAdd i64T r [base, j]

-- Empty domains have no addresses. Keep the physical pitch positive
-- without substituting it for a zero trip count.
export
pitch : Nat -> UOpId -> BuildM UOpId
pitch Z _ = emitI64 1 rootId
pitch (S _) bound = pure bound

export
emitLoad : Ty -> RegionId -> UOpId -> UOpId -> BuildM UOpId
emitLoad ty r buf ix = fresh $ \u => (mkStmtNode u ty r [buf, ix] InstLoad).node

export
emitStore : RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitStore r buf ix val = fresh $ \u => (mkStmtNode u TUnit r [buf, ix, val] InstStore).node

export
emitRange : AxisKind -> RegionId -> UOpId -> RegionId -> BuildM UOpId
emitRange ax r ext bodyR = fresh $ \u => (mkStmtNode u TUnit r [ext] (InstRange ax bodyR)).node

emitReturn : RegionId -> UOpId -> BuildM UOpId
emitReturn r val = fresh $ \u => (mkTermNode u r [val] InstReturn).node

export
emitUnitRet : RegionId -> BuildM UOpId
emitUnitRet r = do
  u <- emitRecipe r (PKConst CUnit)
  emitReturn r u

buildResult : String -> Ty -> BuildM (List RegionNode, a) -> (FnGraph, a)
buildResult nm retT (MkBuildM build) =
  let ((rgns, value), st) = build (MkGraphAcc emptyBound (snd (allot emptyBound)) [])
  in (loneGraph nm retT rootId (reverse st.nodesRev) rgns, value)

export
buildFnGraph : String -> Ty -> BuildM (List RegionNode) -> FnGraph
buildFnGraph nm ty body = fst (buildResult nm ty (map (\rs => (rs, ())) body))

export
aluValue : (op : AluOp) -> (t : Ty) -> RegionId -> (xs : List UOpId) ->
           {auto 0 size : aluArity op = length xs} -> BuildM (Operand t)
aluValue op t r src {size} = Result <$> emitAlu op t r src {size}

export
loadValue : (t : Ty) -> RegionId -> UOpId -> UOpId -> BuildM (Operand t)
loadValue t r buf ix = Result <$> emitLoad t r buf ix

||| Close the body and emit its parent together. The index belongs to this
||| body. Its return and the seed have one type, which determines the result.
export
emitReduce : FpContract -> (ac : AcOp) -> {t : Ty} -> {auto 0 ok : ReduceTyping ac t} ->
             RegionId -> Operand (TInt W64 Signed) -> Operand t -> (body : RegionId) ->
             IndexParam body -> List UOpId -> Operand t -> BuildM (Operand t, RegionNode)
emitReduce contract ac {t} {ok} parent count seed body ix stmts element = do
  ret <- emitReturn body element.ref
  result <- fresh $ \u => mkReduction u contract ac t {ok} parent count.ref seed.ref body
  pure (Result result, MkRegionNode body (Just parent) RgnReduceBody [ix.indexArg] [] stmts ret)

export u64T : Ty
u64T = TInt W64 Unsigned

public export
data FloatDType = DtF32 | DtF16 | DtBF16

export floatTy : FloatDType -> Ty
floatTy DtF32 = TF32
floatTy DtF16 = TF16
floatTy DtBF16 = TBF16

export 0 floatProof : (dt : FloatDType) -> IsArithFloat (Apply.floatTy dt)
floatProof DtF32 = AFF32
floatProof DtF16 = AFF16
floatProof DtBF16 = AFBF16

export convertFloat : CastOp -> FloatDType -> RegionId -> UOpId -> BuildM UOpId
convertFloat op dt r u = emitCast op (floatTy dt) r u {scalar = floatCast op (floatProof dt)}

public export
record DensePrecSpec where
  constructor MkDensePrecSpec
  inDt, accDt, outDt : FloatDType
  rounding : MmaInputRounding

public export
data DensePrec = PrecF32 | PrecF16F32 | PrecF16 | PrecBF16F32 | PrecBF16ViaF16F32
               | PrecF16F32CastF16 | PrecBF16F32CastBF16

public export densePrecSpec : DensePrec -> DensePrecSpec
densePrecSpec PrecF32             = MkDensePrecSpec DtF32  DtF32 DtF32  InputExact
densePrecSpec PrecF16F32          = MkDensePrecSpec DtF16  DtF32 DtF32  InputExact
densePrecSpec PrecF16             = MkDensePrecSpec DtF16  DtF16 DtF16  InputExact
densePrecSpec PrecBF16F32         = MkDensePrecSpec DtBF16 DtF32 DtF32  InputExact
densePrecSpec PrecBF16ViaF16F32   = MkDensePrecSpec DtBF16 DtF32 DtF32  InputViaF16
densePrecSpec PrecF16F32CastF16   = MkDensePrecSpec DtF16  DtF32 DtF16  InputExact
densePrecSpec PrecBF16F32CastBF16 = MkDensePrecSpec DtBF16 DtF32 DtBF16 InputExact

public export isPow2Block : Nat -> Bool
isPow2Block bn = bn == 32 || bn == 64 || bn == 128

public export
data RhsLayout : Type where
  RhsNormal, RhsTransposed : RhsLayout
  RhsBlockedN : (bn : Nat) -> {auto 0 validBn : isPow2Block bn = True} -> RhsLayout

||| Storage is [ceil(N/bn), K, bn]. Only the active lanes of the last block are read.
export
emitBlockedNIndex : (bn : Nat) -> {auto 0 validBn : isPow2Block bn = True} ->
                    RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitBlockedNIndex bn r k j inner = do
  let b : Integer = cast bn
  width <- emitI64 b r
  mask <- emitI64 (b - 1) r
  shift <- emitU64 (if b == 32 then 5 else if b == 64 then 6 else 7) r
  unsigned <- emitCast CastBitcast u64T r j
  upper <- emitAlu AluShrU u64T r [unsigned, shift]
  hi <- emitCast CastBitcast i64T r upper
  row <- rowIndex r hi inner k
  lane <- emitAlu AluAnd i64T r [j, mask]
  rowIndex r row width lane

-- Return the storage map and its address together. A transposed read
-- interchanges the two indices and uses the reduction pitch.
rhsRead : RhsLayout -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> BuildM (RhsStorage UOpId, UOpId)
rhsRead RhsNormal r k j n _ = map (RhsStrided False n,) (rowIndex r k n j)
rhsRead RhsTransposed r k j _ l = map (RhsStrided True l,) (rowIndex r j l k)
rhsRead (RhsBlockedN bn {validBn}) r k j _ l =
  map (Spec.RhsBlockedN bn,) (emitBlockedNIndex bn {validBn} r k j l)

export emitRhsIndex : RhsLayout -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitRhsIndex layout r k j n l = snd <$> rhsRead layout r k j n l

export emitAccumOperand : DensePrecSpec -> RegionId -> UOpId -> BuildM UOpId
emitAccumOperand ps r raw = case ps.rounding of
  InputViaF16 => do
    wide <- emitCast CastNumWiden TF32 r raw
    half <- emitCast CastNumNarrow TF16 r wide
    emitCast CastNumWiden TF32 r half
  InputExact => if floatTy ps.inDt == floatTy ps.accDt then pure raw else convertFloat CastNumWiden ps.accDt r raw

export rootNat : Nat -> BuildM UOpId
rootNat n = emitI64 (cast n) rootId

export rootDims : {0 arity : Nat} -> Vect arity Nat -> BuildM (Vect arity UOpId)
rootDims = traverse rootNat

export gridAxis : BuildM (r : RegionId ** IndexParam r)
gridAxis = do
  r <- freshRgn
  i <- reductionIndex r
  pure (r ** i)

export
globalRange : RegionId -> (r : RegionId) -> UOpId -> IndexParam r ->
              List UOpId -> List RegionNode -> BuildM (UOpId, List RegionNode)
globalRange parent r n i stmts nested = do
  end <- emitUnitRet r
  loop <- emitRange AxisGlobal parent n r
  pure (loop, MkRegionNode r (Just parent) RgnRangeBody [i.indexArg] [] stmts end :: nested)

public export
data RowExtent = FixedRows Nat | ArgumentRows

arrayBody : {0 arity : Nat} -> String -> RowExtent -> Vect arity (Ty, OwnershipMode) ->
            (Vect arity UOpId -> UOpId -> BuildM ((UOpId, List RegionNode), a)) -> (FnGraph, a)
arrayBody nm rows buffers body = buildResult nm TUnit $ do
  ps <- traverse (uncurry blockParam) buffers
  (bound, root) <- case rows of
    FixedRows m => do c <- rootNat m; pure (c, toList ps)
    ArgumentRows => do p <- blockParam i64T Borrow; pure (p.argId, toList ps ++ [p])
  ((loop, regions), value) <- body (map argId ps) bound
  ret <- emitUnitRet rootId
  pure (MkRegionNode rootId Nothing RgnFnBody root [] [loop] ret :: regions, value)

export
arrayKernel : {0 arity : Nat} -> String -> RowExtent -> Vect arity (Ty, OwnershipMode) ->
              (Vect arity UOpId -> UOpId -> BuildM (UOpId, List RegionNode)) -> FnGraph
arrayKernel nm rows ps f = fst (arrayBody nm rows ps (\args,m => map (\rs => (rs, ())) (f args m)))

-- Closed construction algebra unifying dense matrix products and typed
-- non-matrix array kernels. Only `constructKernel` (and `denseProduct`)
-- attach a `KernelConstruction` witness; `generalKernel` licenses nothing.
public export
data RowResultSpec = RawRowOut | ScaledRowOut Bits64 | BothRowOut Bits64

public export
data KernelConstruction
  = ConstructDenseProduct String RowExtent Nat Nat DensePrec RhsLayout FpContract Bits64
  | ConstructRowScale String RowExtent Nat Nat Nat Nat Bits64
  | ConstructRowSum String RowExtent Nat Nat Nat Nat FpContract Bits64 RowResultSpec
  | ConstructWeightedRows String RowExtent Bits64

||| Emitted site witness for a `KernelConstruction`. The construction spec lives
||| once on `Generated` so spec and claim can never disagree.
public export
data ConstructionClaim
  = ProductClaim (ContractionDesc, Bits32, UOpId, UOpId)
  | ArrayClaim UOpId UOpId

export
data KernelSource
  = Incoming FnGraph
  | Generated KernelConstruction FnGraph (Either ContractionReject ConstructionClaim)

export generalKernel : FnGraph -> KernelSource
generalKernel = Incoming

export sourceGraph : KernelSource -> FnGraph
sourceGraph (Incoming g) = g
sourceGraph (Generated _ g _) = g

export constructionClaim : KernelSource -> Maybe (KernelConstruction, Either ContractionReject ConstructionClaim)
constructionClaim (Incoming _) = Nothing
constructionClaim (Generated c _ claim) = Just (c, claim)

export productClaim : KernelSource -> Maybe (Either ContractionReject (ContractionDesc, Bits32, UOpId, UOpId))
productClaim (Generated (ConstructDenseProduct {}) _ (Right (ProductClaim d))) = Just (Right d)
productClaim (Generated (ConstructDenseProduct {}) _ (Left e)) = Just (Left e)
productClaim _ = Nothing

export kernelConstruction : KernelSource -> Maybe KernelConstruction
kernelConstruction (Incoming _) = Nothing
kernelConstruction (Generated c _ _) = Just c

export
0 generalKernelUnlicensed : (g : FnGraph) -> kernelConstruction (generalKernel g) = Nothing
generalKernelUnlicensed _ = Refl

export
0 incomingUnclaimed : (g : FnGraph) -> constructionClaim (generalKernel g) = Nothing
incomingUnclaimed _ = Refl

extentClaim : List Nat -> a -> Either ContractionReject a
extentClaim dims val =
  let longest = foldl max 0 dims
  in if longest > 0x7FFFFFFFFFFFFFFF then Left (RejectExtent longest) else Right val

rowExtentDims : RowExtent -> List Nat
rowExtentDims (FixedRows m) = [m]
rowExtentDims ArgumentRows = []

scaleInto : RegionId -> UOpId -> Bits64 -> UOpId -> UOpId -> BuildM UOpId
scaleInto r dst bits index val = do
  factor <- emitFloatBits TF32 bits r
  scaled <- emitAlu AluFMul TF32 r [val, factor]
  emitStore r dst index scaled

data RowBody = MapBody UOpId Bits64
             | FoldBody FpContract Bits64 (RegionId -> UOpId -> Operand TF32 -> BuildM (List UOpId))

buildRowGraph : String -> RowExtent -> (Nat, Nat, Nat, Nat) ->
                Either Bits64 (FpContract, Bits64, RowResultSpec) -> (FnGraph, (UOpId, UOpId))
buildRowGraph nm rows (cols, rsNat, csNat, offNat) action =
  let src = (TLArray 1 TF32, Borrow)
      out = (TLArray 1 TF32, Unique)
  in case action of
       Left f => arrayBody nm rows [src, out] $ \[b, d], m => build b (MapBody d f) m
       Right (c, s, RawRowOut) => arrayBody nm rows [src, out] $ \[b, d], m =>
         build b (FoldBody c s (\r, i, rd => pure <$> emitStore r d i rd.ref)) m
       Right (c, s, ScaledRowOut f) => arrayBody nm rows [src, out] $ \[b, d], m =>
         build b (FoldBody c s (\r, i, rd => pure <$> scaleInto r d f i rd.ref)) m
       Right (c, s, BothRowOut f) => arrayBody nm rows [src, out, out] $ \[b, raw, dst], m =>
         build b (FoldBody c s (\r, i, rd => [| emitStore r raw i rd.ref :: (pure <$> scaleInto r dst f i rd.ref) |])) m
  where
    build : UOpId -> RowBody -> UOpId -> BuildM ((UOpId, List RegionNode), (UOpId, UOpId))
    build src body m = do
       n <- extent cols rootId
       let samePitch = rsNat == cols
           directColumn = offNat == 0 && csNat == 1
       rs <- if samePitch then pure n.ref else rootNat rsNat
       (row ** idx) <- gridAxis
       let i = idx.counter
       (col ** j) <- gridAxis
       ix <- if directColumn
         then rowIndex col i rs j.counter
         else do
           [cs, off] <- rootDims [csNat, offNat]
           cj <- emitAlu AluMul i64T col [j.counter, cs]
           base <- rowIndex col i rs cj
           emitAlu AluAdd i64T col [base, off]
       val <- loadValue TF32 col src ix
       (stmts, inner, site) <- case body of
         MapBody dst bits => do
           out <- if samePitch && directColumn then pure ix else rowIndex col i n.ref j.counter
           store <- scaleInto col dst bits out val.ref
           (loop, children) <- globalRange row col n.ref j [val.ref, store] []
           pure (the (List UOpId) [loop], children, loop)
         FoldBody contract bits write => do
           seed <- floatValue TF32 bits row
           (red, fold) <- emitReduce contract AcAdd row n seed col j [val.ref] val
           stores <- write row i red
           pure (red.ref :: stores, [fold], red.ref)
       rs' <- globalRange rootId row m idx stmts inner
       pure (rs', (fst rs', site))

buildWeightedRows : String -> RowExtent -> Bits64 -> (FnGraph, (UOpId, UOpId))
buildWeightedRows nm rows bits =
  let ix = (TLArray 1 i64T, Borrow)
      src = (TLArray 1 TF32, Borrow)
  in arrayBody nm rows [ix, ix, src, src, (TLArray 1 TF32, Unique)] $
        \[offsets, indices, weights, samples, dst], m => do
          one <- rootNat 1
          (row ** rowArg) <- gridAxis
          let i = rowArg.counter
          next <- emitAlu AluAdd i64T row [i, one]
          lo <- emitLoad i64T row offsets i
          hi <- emitLoad i64T row offsets next
          count <- aluValue AluSub i64T row [hi, lo]
          (col ** j) <- gridAxis
          p <- emitAlu AluAdd i64T col [lo, j.counter]
          idx <- emitLoad i64T col indices p
          w <- emitLoad TF32 col weights p
          x <- emitLoad TF32 col samples idx
          term <- aluValue AluFMul TF32 col [x, w]
          seed <- floatValue TF32 bits row
          (red, fold) <- emitReduce fpContractStrict AcAdd row count seed col j [idx, w, x] term
          st <- emitStore row dst i red.ref
          rs <- globalRange rootId row m rowArg [lo, hi, red.ref, st] [fold]
          pure (rs, (fst rs, red.ref))

buildKernel : KernelConstruction -> (FnGraph, Either ContractionReject ConstructionClaim)
buildKernel (ConstructDenseProduct name rows cols inner prec layout law seed) =
  let ps = densePrecSpec prec
      t = floatTy ps.inDt
      out = floatTy ps.outDt
      acc = floatTy ps.accDt
      src = (TLArray 1 t, Borrow)
      built = arrayBody name rows [src, src, (TLArray 1 out, Unique)] $ \[x,w,y], height => do
        n <- rootNat cols
        k <- extent inner rootId
        ldN <- pitch cols n
        ldK <- pitch inner k.ref
        (row ** i) <- gridAxis
        (col ** j) <- gridAxis
        init <- floatValue (floatTy ps.accDt) {flt = floatProof ps.accDt} seed col
        (term ** z) <- gridAxis
        a <- rowIndex term i.counter ldK z.counter >>= emitLoad t term x
        (rhs, index) <- rhsRead layout term z.counter j.counter ldN ldK
        b <- emitLoad t term w index
        lhs <- emitAccumOperand ps term a
        weight <- emitAccumOperand ps term b
        mul <- aluValue AluFMul (floatTy ps.accDt) term [lhs, weight]
        (red, dot) <- emitReduce law AcAdd {ok = ReduceFAdd {flt = floatProof ps.accDt}} col k init term z [a,b] mul
        value <- if acc == out then pure red.ref else convertFloat CastNumNarrow ps.outDt col red.ref
        cell <- rowIndex col i.counter ldN j.counter
        store <- emitStore col y cell value
        (c, children) <- globalRange row col n j [red.ref, store] [dot]
        (r, rs) <- globalRange rootId row height i [c] children
        let d = MkContractionDesc height n k.ref ldK ldN rhs Nothing 0 1 2 t out acc ps.rounding FormDenseSingle law
        let fact : (ContractionDesc, Bits32, UOpId, UOpId) = (d, f64BitsToF32Bits seed, r, c)
        pure ((r,rs), fact)
      claim = if acc /= TF32 && seed /= 0 then Left (RejectSeedBits seed)
              else extentClaim (rowExtentDims rows ++ [cols, inner]) (ProductClaim (snd built))
  in (fst built, claim)
buildKernel (ConstructRowScale name rows cols rs cs off bits) =
  let built = buildRowGraph name rows (cols, rs, cs, off) (Left bits)
  in (fst built, extentClaim (rowExtentDims rows ++ [cols, rs, cs, off]) (ArrayClaim (fst (snd built)) (snd (snd built))))
buildKernel (ConstructRowSum name rows cols rs cs off contract bits res) =
  let built = buildRowGraph name rows (cols, rs, cs, off) (Right (contract, bits, res))
  in (fst built, extentClaim (rowExtentDims rows ++ [cols, rs, cs, off]) (ArrayClaim (fst (snd built)) (snd (snd built))))
buildKernel (ConstructWeightedRows name rows bits) =
  let built = buildWeightedRows name rows bits
  in (fst built, extentClaim (rowExtentDims rows) (ArrayClaim (fst (snd built)) (snd (snd built))))

export
constructKernel : KernelConstruction -> KernelSource
constructKernel c =
  let built = buildKernel c
  in Generated c (fst built) (snd built)

export
denseProduct : String -> RowExtent -> Nat -> Nat -> DensePrec -> RhsLayout -> FpContract -> Bits64 -> KernelSource
denseProduct name rows cols inner prec layout law seed =
  constructKernel (ConstructDenseProduct name rows cols inner prec layout law seed)

export
0 constructKernelOrigin : (c : KernelConstruction) -> kernelConstruction (constructKernel c) = Just c
constructKernelOrigin _ = Refl

export
0 constructKernelClaimed : (c : KernelConstruction) -> isJust (constructionClaim (constructKernel c)) = True
constructKernelClaimed _ = Refl

export
data ConstructedKernel : KernelConstruction -> Type where
  AdmittedConstruction : (c : KernelConstruction) ->
                         (claim : ConstructionClaim) ->
                         (0 claimed : constructionClaim (constructKernel c) = Just (c, Right claim)) ->
                         ConstructedKernel c

export
constructedClaim : {0 c : KernelConstruction} -> ConstructedKernel c -> ConstructionClaim
constructedClaim (AdmittedConstruction _ claim _) = claim

export
0 constructedValid : {0 c : KernelConstruction} -> (ck : ConstructedKernel c) ->
                     constructionClaim (constructKernel c) = Just (c, Right (constructedClaim ck))
constructedValid (AdmittedConstruction _ _ eq) = eq

export
constructClaimed : (c : KernelConstruction) -> Either ContractionReject (ConstructedKernel c)
constructClaimed c with (snd (buildKernel c)) proof eq
  _ | Left err    = Left err
  _ | Right claim = Right (AdmittedConstruction c claim (cong (\r => Just (c, r)) eq))
