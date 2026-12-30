-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone erased theorems for `UOp.TargetProofs`: target enumeration and
||| round-trips, Blackwell `tcgen05` dense geometry separation, limits/caps
||| consistency, non-multiple tail-grid coverage, GPU scalar/parameter storage
||| safety, and parallel tree/butterfly reduction laws.
|||
||| Contains zero runtime definitions; every top-level binding is quantity `0`.
module UOp.Proofs.TargetProofs

import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import UOp.Op
import UOp.TargetProofs
import UOp.Types

%default total

public export
0 concreteTargetCount : length UOp.TargetProofs.allConcreteTargets = 21
concreteTargetCount = Refl

public export
0 concreteTargetCodeRoundtrip : (t : ConcreteTarget) -> concreteTargetFromCode (concreteTargetCode t) = Just t
concreteTargetCodeRoundtrip (TgtMac MacHost)                          = Refl
concreteTargetCodeRoundtrip (TgtMac MacM1)                            = Refl
concreteTargetCodeRoundtrip (TgtMac MacM2)                            = Refl
concreteTargetCodeRoundtrip (TgtMac MacM3)                            = Refl
concreteTargetCodeRoundtrip (TgtMac MacM4)                            = Refl
concreteTargetCodeRoundtrip (TgtMac MacM5)                            = Refl
concreteTargetCodeRoundtrip (TgtMac MacM6)                            = Refl
concreteTargetCodeRoundtrip (TgtIos IosIPad)                          = Refl
concreteTargetCodeRoundtrip (TgtIos IosIPhone18Pro)                   = Refl
concreteTargetCodeRoundtrip (TgtArm64Linux Arm64Linux4K)              = Refl
concreteTargetCodeRoundtrip (TgtArm64Linux Arm64Linux16K)             = Refl
concreteTargetCodeRoundtrip (TgtX86 Zen3)                             = Refl
concreteTargetCodeRoundtrip (TgtX86 Zen4)                             = Refl
concreteTargetCodeRoundtrip (TgtX86 Zen5)                             = Refl
concreteTargetCodeRoundtrip TgtWasm64                                 = Refl
concreteTargetCodeRoundtrip (TgtGpu (ProfMetal MetalM2))              = Refl
concreteTargetCodeRoundtrip (TgtGpu (ProfMetal (MetalFamily Apple10))) = Refl
concreteTargetCodeRoundtrip (TgtGpu (ProfMetal (MetalFamily Apple11))) = Refl
concreteTargetCodeRoundtrip (TgtGpu (ProfPtx PtxSm86))                 = Refl
concreteTargetCodeRoundtrip (TgtGpu (ProfPtx (PtxBlackwell Sm100a)))   = Refl
concreteTargetCodeRoundtrip (TgtGpu (ProfPtx (PtxBlackwell Sm103a)))   = Refl

public export
0 tcgen05DenseKNotSparseK : Not (UOp.TargetProofs.tcgen05DenseK = UOp.TargetProofs.tcgen05SparseK)
tcgen05DenseKNotSparseK Refl impossible

public export
0 tcgen05DenseRejects16x16x16 : Not (Tcgen05DenseM 16)
tcgen05DenseRejects16x16x16 TcM64  impossible
tcgen05DenseRejects16x16x16 TcM128 impossible

public export
0 tcgen05DenseMIs64Or128 : {0 m : Nat} -> Tcgen05DenseM m -> Either (m = 64) (m = 128)
tcgen05DenseMIs64Or128 TcM64  = Left Refl
tcgen05DenseMIs64Or128 TcM128 = Right Refl

public export
0 tcgen05DenseNBounds : {0 n : Nat} -> Tcgen05DenseN n -> (LTE 8 n, LTE n 256)
tcgen05DenseNBounds (MkTcgen05DenseN _ lo hi exact) =
  rewrite exact in (multMono lo, multMono hi)
  where
    0 multMono : {0 a, b : Nat} -> LTE a b -> LTE (a * 8) (b * 8)
    multMono LTEZero     = LTEZero
    multMono (LTESucc p) = plusLteMonotoneLeft 8 _ _ (multMono p)

||| Witness separating the hardware dense instruction (M=128, N=64, K=16) from
||| logical tile granularity (K=16 single-step vs K=32 two-step) and proving
||| 16x16x16 cannot inhabit `Tcgen05DenseM`.
public export
0 tcgen05LogicalTileDiffersFromInstr :
  ( Tcgen05LogicalTileFits UOp.TargetProofs.ptxBlackwellEmittedDense (MkLogicalTile 128 64 16 2 2)
  , Tcgen05LogicalTileFits UOp.TargetProofs.ptxBlackwellEmittedDense (MkLogicalTile 128 64 32 2 2)
  , Not (Tcgen05DenseM 16)
  , Not (UOp.TargetProofs.tcgen05DenseK = UOp.TargetProofs.tcgen05SparseK) )
tcgen05LogicalTileDiffersFromInstr =
  ( MkTcgen05LogicalTileFits 1 1 1 (LTESucc LTEZero) (LTESucc LTEZero) (LTESucc LTEZero) Refl Refl Refl Refl
  , MkTcgen05LogicalTileFits 1 1 2 (LTESucc LTEZero) (LTESucc LTEZero) (LTESucc LTEZero) Refl Refl Refl Refl
  , tcgen05DenseRejects16x16x16
  , tcgen05DenseKNotSparseK )

public export
0 allGpuLimitsConsistent :
  ( maxStaticSharedOf (gpuLimits (ProfPtx PtxSm86)).shared = 49152
  , maxBlockSharedOf (gpuLimits (ProfPtx PtxSm86)).shared = 101376
  , isJust (gpuLimits (ProfPtx PtxSm86)).tmem = False
  , (a : BlackwellArch) ->
    ( maxBlockSharedOf (gpuLimits (ProfPtx (PtxBlackwell a))).shared = 232448
    , isJust (gpuLimits (ProfPtx (PtxBlackwell a))).tmem = True
    , (gpuLimits (ProfPtx (PtxBlackwell a))).mma = MmaTcgen05Dense UOp.TargetProofs.ptxBlackwellEmittedDense 16 Refl )
  , (t : MetalTier) ->
    ( maxStaticSharedOf (gpuLimits (ProfMetal t)).shared = 32768
    , (gpuLimits (ProfMetal t)).group.allowsCrossBlockSpin = False ) )
allGpuLimitsConsistent =
  ( Refl, Refl, Refl
  , \case Sm100a => (Refl, Refl, Refl); Sm103a => (Refl, Refl, Refl)
  , \case MetalM2 => (Refl, Refl); MetalFamily Apple10 => (Refl, Refl); MetalFamily Apple11 => (Refl, Refl) )

public export
0 targetCapsMatchGpuLimits :
  ( (t : MetalTier) -> (gpuCapsOfProfile (ProfMetal t)).warpWidth = (gpuLimits (ProfMetal t)).group.subgroupWidth
  , (t : MetalTier) -> (gpuCapsOfProfile (ProfMetal t)).sharedMemBytes = maxBlockSharedOf (gpuLimits (ProfMetal t)).shared
  , (t : MetalTier) -> (gpuCapsOfProfile (ProfMetal t)).mma = (gpuLimits (ProfMetal t)).mma
  , (t : PtxTier)   -> (gpuCapsOfProfile (ProfPtx t)).warpWidth = (gpuLimits (ProfPtx t)).group.subgroupWidth
  , (t : PtxTier)   -> (gpuCapsOfProfile (ProfPtx t)).sharedMemBytes = maxBlockSharedOf (gpuLimits (ProfPtx t)).shared
  , (t : PtxTier)   -> (gpuCapsOfProfile (ProfPtx t)).mma = (gpuLimits (ProfPtx t)).mma )
targetCapsMatchGpuLimits =
  ( \case MetalM2 => Refl; MetalFamily Apple10 => Refl; MetalFamily Apple11 => Refl
  , \case MetalM2 => Refl; MetalFamily Apple10 => Refl; MetalFamily Apple11 => Refl
  , \case MetalM2 => Refl; MetalFamily Apple10 => Refl; MetalFamily Apple11 => Refl
  , \case PtxSm86 => Refl; PtxBlackwell Sm100a => Refl; PtxBlackwell Sm103a => Refl
  , \case PtxSm86 => Refl; PtxBlackwell Sm100a => Refl; PtxBlackwell Sm103a => Refl
  , \case PtxSm86 => Refl; PtxBlackwell Sm100a => Refl; PtxBlackwell Sm103a => Refl )

||| Distinct language/architecture flags across GPU profiles (MetalM2 stays on Metal 3.2).
public export
0 gpuProfileCpuFlagsDistinct :
  ( targetCpuFlag (TgtGpu (ProfMetal MetalM2)) = "metal3.2"
  , targetCpuFlag (TgtGpu (ProfMetal (MetalFamily Apple10))) = "metal4.0"
  , targetCpuFlag (TgtGpu (ProfMetal (MetalFamily Apple11))) = "metal4.0"
  , targetCpuFlag (TgtGpu (ProfPtx PtxSm86)) = "sm_86"
  , targetCpuFlag (TgtGpu (ProfPtx (PtxBlackwell Sm100a))) = "sm_100a"
  , targetCpuFlag (TgtGpu (ProfPtx (PtxBlackwell Sm103a))) = "sm_103a" )
gpuProfileCpuFlagsDistinct = (Refl, Refl, Refl, Refl, Refl, Refl)

-- Non-multiple tail-guarded grid coverage & injectivity

0 divModStepMono : (tm : Nat) -> (s : TileSplit tm k) -> LTE s.blockIdx (divModStep tm s).blockIdx
divModStepMono tm (MkTileSplit q r eq) with (finStep tm r)
  _ | StepNext _ _ = reflexive {x = q}
  _ | StepWrap _   = lteSuccRight (reflexive {x = q})

0 blockIdxStepMono : (tm, k : Nat) -> LTE (divModTile tm k).blockIdx (divModTile tm (S k)).blockIdx
blockIdxStepMono tm k = divModStepMono tm (divModTile tm k)

0 blockIdxAddMono : (tm, i, d : Nat) -> LTE (divModTile tm i).blockIdx (divModTile tm (i + d)).blockIdx
blockIdxAddMono tm i Z     = rewrite plusZeroRight i in reflexive
blockIdxAddMono tm i (S d) =
  rewrite plusSuccRight i d in
  transitive (blockIdxAddMono tm i d) (blockIdxStepMono tm (i + d))

0 lteToAdd : LTE i j -> (d ** i + d = j)
lteToAdd LTEZero       = (_ ** Refl)
lteToAdd (LTESucc lte) = let (d ** eq) = lteToAdd lte in (d ** cong S eq)

0 divModBlockMono : (tm, i, j : Nat) -> LTE i j -> LTE (divModTile tm i).blockIdx (divModTile tm j).blockIdx
divModBlockMono tm i j lte =
  let (d ** eq) = lteToAdd lte
  in rewrite sym eq in blockIdxAddMono tm i d

public export
0 tileGridCoversExtent : (tm, n, i : Nat) -> LTE (S i) n ->
                         LTE (S (divModTile tm i).blockIdx) (ceilDivTile tm n)
tileGridCoversExtent _  Z     _ lte         = absurd lte
tileGridCoversExtent tm (S k) i (LTESucc p) = LTESucc (divModBlockMono tm i k p)

0 finToNatNatToFinLT : (x, n : Nat) -> (0 lt : LTE (S x) n) -> finToNat (natToFinLT x {prf = lt}) = x
finToNatNatToFinLT _     Z     lt           = absurd lt
finToNatNatToFinLT Z     (S _) (LTESucc _)  = Refl
finToNatNatToFinLT (S x) (S n) (LTESucc lt) = cong S (finToNatNatToFinLT x n lt)

public export
0 tailGuardCoversAll : (tm, n, i : Nat) -> LTE (S i) n ->
                       (g : Fin (ceilDivTile tm n) **
                        (l : Fin (S tm) ** finToNat g * S tm + finToNat l = i))
tailGuardCoversAll tm n i lt =
  let gl = tileGridCoversExtent tm n i lt
  in (natToFinLT (divModTile tm i).blockIdx {prf = gl} **
      ((divModTile tm i).laneIdx **
       trans (cong (\x => x * S tm + finToNat (divModTile tm i).laneIdx)
                   (finToNatNatToFinLT (divModTile tm i).blockIdx (ceilDivTile tm n) gl))
             (divModTile tm i).exact))

public export
0 tailGuardInjective : (tm, n, g1, g2 : Nat) -> (l1, l2 : Fin (S tm)) ->
                       LTE (S (g1 * S tm + finToNat l1)) n ->
                       LTE (S (g2 * S tm + finToNat l2)) n ->
                       g1 * S tm + finToNat l1 = g2 * S tm + finToNat l2 ->
                       (g1 = g2, l1 = l2)
tailGuardInjective tm _ g1 g2 l1 l2 _ _ = tileSplitInjective tm g1 g2 l1 l2

-- GPU scalar & parameter storage safety

public export
0 gpuScalarTyStorage : (tenv : TypeEnv) -> GpuScalarTy t -> (isSendTy tenv t = True, isManagedTy t = False)
gpuScalarTyStorage _ GSUnit        = (Refl, Refl)
gpuScalarTyStorage _ GSBool        = (Refl, Refl)
gpuScalarTyStorage _ (GSInt _ _)   = (Refl, Refl)
gpuScalarTyStorage _ GSF64         = (Refl, Refl)
gpuScalarTyStorage _ GSF32         = (Refl, Refl)
gpuScalarTyStorage _ GSF16         = (Refl, Refl)
gpuScalarTyStorage _ GSBF16        = (Refl, Refl)
gpuScalarTyStorage _ GSF8E4M3      = (Refl, Refl)
gpuScalarTyStorage _ GSF8E5M2      = (Refl, Refl)
gpuScalarTyStorage _ (GSPacked4 _) = (Refl, Refl)
gpuScalarTyStorage e (GSVec _ g)   = gpuScalarTyStorage e g

public export
0 gpuScalarStorage : (tenv : TypeEnv) -> (t : Ty) ->
                     isGpuScalarTy t = True -> (isSendTy tenv t = True, isManagedTy t = False)
gpuScalarStorage tenv t ok with (decideGpuScalarTy t)
  _ | Just g  = gpuScalarTyStorage tenv g
  _ | Nothing = absurd ok

public export
0 gpuParamTyStorage : (tenv : TypeEnv) -> GpuParamTy t ->
                      (isSendTy tenv t = True, isManagedTy (deviceElement t) = False)
gpuParamTyStorage e (GpuParamScalar g) =
  let (s, m) = gpuScalarTyStorage e g
  in case g of
    GSUnit        => (s, m)
    GSBool        => (s, m)
    GSInt _ _     => (s, m)
    GSF64         => (s, m)
    GSF32         => (s, m)
    GSF16         => (s, m)
    GSBF16        => (s, m)
    GSF8E4M3      => (s, m)
    GSF8E5M2      => (s, m)
    GSPacked4 _   => (s, m)
    GSVec _ _     => (s, m)
gpuParamTyStorage e (GpuParamArray _ g)  = gpuScalarTyStorage e g
gpuParamTyStorage e (GpuParamLArray _ g) = gpuScalarTyStorage e g

public export
0 gpuParamStorage : (tenv : TypeEnv) -> (t : Ty) ->
                    isGpuParamTy t = True -> (isSendTy tenv t = True, isManagedTy (deviceElement t) = False)
gpuParamStorage tenv t ok with (decideGpuParamTy t)
  _ | Just p  = gpuParamTyStorage tenv p
  _ | Nothing = absurd ok

-- Parallel reduction tree & butterfly permutation laws

0 foldlApp : (op : a -> a -> a) -> (acc : a) -> (xs, ys : List a) ->
             foldl op acc (xs ++ ys) = foldl op (foldl op acc xs) ys
foldlApp _  _   []        _  = Refl
foldlApp op acc (x :: xs) ys = foldlApp op (op acc x) xs ys

public export
0 treeReduceSemiFold : (s : ReduceSemigroup a) -> (acc : a) -> (t : ReduceTree a) ->
                       foldl s.op acc (flattenTree t) = s.op acc (evalTree s.op t)
treeReduceSemiFold _ _   (RTLeaf _)   = Refl
treeReduceSemiFold s acc (RTNode l r) =
  rewrite foldlApp s.op acc (flattenTree l) (flattenTree r) in
  rewrite treeReduceSemiFold s acc l in
  rewrite treeReduceSemiFold s (s.op acc (evalTree s.op l)) r in
  s.assoc acc (evalTree s.op l) (evalTree s.op r)

public export
0 treeReduceEqSeqFold : (m : ReduceMonoid a) -> (t : ReduceTree a) ->
                        evalTree m.semi.op t = foldl m.semi.op m.ident (flattenTree t)
treeReduceEqSeqFold m t =
  rewrite treeReduceSemiFold m.semi m.ident t in sym (m.leftId (evalTree m.semi.op t))

0 evalAllIdent : (m : ReduceMonoid a) -> (p : ReduceTree a) -> allIdentTree m.ident p ->
                 evalTree m.semi.op p = m.ident
evalAllIdent _ (RTLeaf _)   eq       = eq
evalAllIdent m (RTNode l r) (pl, pr) =
  rewrite evalAllIdent m l pl in
  rewrite evalAllIdent m r pr in
  m.leftId m.ident

public export
0 paddedTreeReduceSound : (m : ReduceMonoid a) -> (active, pad : ReduceTree a) ->
                          allIdentTree m.ident pad ->
                          evalTree m.semi.op (RTNode active pad) =
                          foldl m.semi.op m.ident (flattenTree active)
paddedTreeReduceSound m active pad okPad =
  rewrite evalAllIdent m pad okPad in
  rewrite m.rightId (evalTree m.semi.op active) in
  treeReduceEqSeqFold m active

public export
0 butterflyPermSound : (cm : CommReduceMonoid a) -> (mask : List Bool) -> (t : ReduceTree a) ->
                       evalTree cm.mon.semi.op (butterflySwap mask t) =
                       foldl cm.mon.semi.op cm.mon.ident (flattenTree t)
butterflyPermSound cm []            t            = treeReduceEqSeqFold cm.mon t
butterflyPermSound cm (_ :: _)      (RTLeaf x)   = sym (cm.mon.leftId x)
butterflyPermSound cm (False :: ms) (RTNode l r) =
  rewrite butterflyPermSound cm ms l in
  rewrite butterflyPermSound cm ms r in
  rewrite sym (treeReduceEqSeqFold cm.mon l) in
  rewrite sym (treeReduceEqSeqFold cm.mon r) in
  treeReduceEqSeqFold cm.mon (RTNode l r)
butterflyPermSound cm (True  :: ms) (RTNode l r) =
  rewrite butterflyPermSound cm ms r in
  rewrite butterflyPermSound cm ms l in
  rewrite sym (treeReduceEqSeqFold cm.mon r) in
  rewrite sym (treeReduceEqSeqFold cm.mon l) in
  rewrite cm.comm (evalTree cm.mon.semi.op r) (evalTree cm.mon.semi.op l) in
  treeReduceEqSeqFold cm.mon (RTNode l r)
