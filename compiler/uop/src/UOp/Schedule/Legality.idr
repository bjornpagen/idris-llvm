-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Check a concrete contraction schedule and retain erased resource bounds.
module UOp.Schedule.Legality

import Data.List
import Data.Nat
import UOp.Bits
import UOp.Op
import UOp.TargetProofs
import UOp.Schedule.Spec
import UOp.Types

%default total


||| Runtime-free witness lifting an O(1) boolean decision to an erased (`0`) proof.
public export
data BoolDec : Bool -> Type where
  IsTrue  : (0 prf : b = True)  -> BoolDec b
  IsFalse : (0 prf : b = False) -> BoolDec b

public export
decideBool : (b : Bool) -> BoolDec b
decideBool True  = IsTrue Refl
decideBool False = IsFalse Refl

public export
0 lteBoolSound : (a, b : Nat) -> (a <= b) = True -> LTE a b
lteBoolSound Z     _     _ = LTEZero
lteBoolSound (S _) Z     h = absurd h
lteBoolSound (S a) (S b) h = LTESucc (lteBoolSound a b h)

public export
0 natEqZeroSound : (a : Nat) -> (a == 0) = True -> a = 0
natEqZeroSound Z     _ = Refl
natEqZeroSound (S _) h = absurd h


public export
data LegalErr
  = ErrBadTileFactor Nat
  | ErrThreadsOverflow Nat Nat
  | ErrWarpMisaligned Nat Nat
  | ErrSharedUnsupported
  | ErrSharedOverflow Nat Nat
  | ErrRegsOverflow Nat Nat
  | ErrCpAsyncUnsupported
  | ErrBadPipelineStages Nat
  | ErrDoubleBufferNeedsShared
  | ErrTensorCoreUnsupported
  | ErrKernelNotMmaCompatible
  | ErrFpContractRequired
  | ErrContractionGeometry ContractionTileKind Nat Nat

public export
Eq LegalErr where
  ErrBadTileFactor a == ErrBadTileFactor b = a == b
  ErrThreadsOverflow a1 b1 == ErrThreadsOverflow a2 b2 = a1 == a2 && b1 == b2
  ErrWarpMisaligned a1 b1 == ErrWarpMisaligned a2 b2 = a1 == a2 && b1 == b2
  ErrSharedUnsupported == ErrSharedUnsupported = True
  ErrSharedOverflow a1 b1 == ErrSharedOverflow a2 b2 = a1 == a2 && b1 == b2
  ErrRegsOverflow a1 b1 == ErrRegsOverflow a2 b2 = a1 == a2 && b1 == b2
  ErrCpAsyncUnsupported == ErrCpAsyncUnsupported = True
  ErrBadPipelineStages a1 == ErrBadPipelineStages a2 = a1 == a2
  ErrDoubleBufferNeedsShared == ErrDoubleBufferNeedsShared = True
  ErrTensorCoreUnsupported == ErrTensorCoreUnsupported = True
  ErrKernelNotMmaCompatible == ErrKernelNotMmaCompatible = True
  ErrFpContractRequired == ErrFpContractRequired = True
  ErrContractionGeometry k x y == ErrContractionGeometry k' x' y' = k == k' && x == x' && y == y'
  _ == _ = False

public export
Show LegalErr where
  show (ErrBadTileFactor f) = "expected positive tile size, got " ++ show f
  show (ErrThreadsOverflow got lim) = "threads/group " ++ show got ++ " > max " ++ show lim
  show (ErrWarpMisaligned got w) = "threads/group " ++ show got ++ " not multiple of warp " ++ show w
  show ErrSharedUnsupported = "shared memory unsupported on target"
  show (ErrSharedOverflow got lim) = "shared memory " ++ show got ++ "B > max " ++ show lim ++ "B"
  show (ErrRegsOverflow got lim) = "registers/thread " ++ show got ++ " > max " ++ show lim
  show ErrCpAsyncUnsupported = "cp.async double-buffering unsupported on target"
  show (ErrBadPipelineStages s) = "pipeline stages " ++ show s ++ " outside [1, 4]"
  show ErrDoubleBufferNeedsShared = "multiple pipeline stages require shared storage"
  show ErrTensorCoreUnsupported = "tensor core MMA unsupported on target"
  show ErrKernelNotMmaCompatible = "kernel shape does not support MMA"
  show ErrFpContractRequired = "matrix operation or scale movement lacks arithmetic permission"
  show (ErrContractionGeometry kind x y) = "invalid " ++ show kind ++ " launch geometry for " ++ show x ++ "x" ++ show y ++ " threads"


||| Shared-memory bank index (0..31) for row `r` when a power-of-2 row stride
||| `32 * k` is padded by `+1` element (`stride = 32 * k + 1`).
public export
paddedBank32 : (k : Nat) -> (r : Nat) -> Nat
paddedBank32 k r = Builtin.snd (divModTile 31 (r * (32 * k + 1)))

0 paddedBank32Id : (k, r : Nat) -> LTE (S r) 32 -> paddedBank32 k r = r
paddedBank32Id k r rLt32 =
  let addr : Nat
      addr = r * (32 * k + 1)
      decomp : (r * (32 * k + 1) = (r * k) * 32 + r)
      decomp = rewrite multDistributesOverPlusRight r (32 * k) 1 in
               rewrite multOneRightNeutral r in
               rewrite multCommutative 32 k in
               rewrite multAssociative r k 32 in Refl
      eq2 : (Builtin.fst (divModTile 31 addr) * 32 + Builtin.snd (divModTile 31 addr) = (r * k) * 32 + r)
      eq2 = trans (tileSplitRoundtrip 31 addr) decomp
  in Builtin.snd (tileSplitInjective 31
                    (Builtin.fst (divModTile 31 addr))
                    (Builtin.snd (divModTile 31 addr))
                    (r * k) r
                    (tileSplitModLt 31 addr) rLt32 eq2)

||| Universal 32-bank conflict-freedom theorem for padded shared-memory tiles:
||| for ANY multiple `32 * k` and ANY two rows `r1, r2 < 32`, hitting the same
||| shared-memory bank implies `r1 = r2` (provably zero 32-way bank conflicts!).
public export
0 padStrideBankFree : (k, r1, r2 : Nat) ->
                      LTE (S r1) 32 -> LTE (S r2) 32 ->
                      paddedBank32 k r1 = paddedBank32 k r2 -> r1 = r2
padStrideBankFree k r1 r2 lt1 lt2 eq =
  trans (sym (paddedBank32Id k r1 lt1)) (trans eq (paddedBank32Id k r2 lt2))

-- Universal 5-bit (32-bank) XOR Swizzle Bijectivity Theorem

||| Exact 5-bit shared-memory bank coordinate (0..31) for 32-bank XOR swizzling.
public export
record BankIdx32 where
  constructor MkBankIdx32
  b0, b1, b2, b3, b4 : Bool

public export
Eq BankIdx32 where
  a == b = a.b0 == b.b0 && a.b1 == b.b1 && a.b2 == b.b2 && a.b3 == b.b3 && a.b4 == b.b4

xorBool : Bool -> Bool -> Bool
xorBool False y = y
xorBool True  y = not y

0 xorBoolInv : (x, y : Bool) -> xorBool x (xorBool x y) = y
xorBoolInv False False = Refl
xorBoolInv False True  = Refl
xorBoolInv True  False = Refl
xorBoolInv True  True  = Refl

||| Bank-conflict-free 32-bank XOR swizzle: `swizzledCol = row XOR col`.
public export
xorBank : BankIdx32 -> BankIdx32 -> BankIdx32
xorBank r c = MkBankIdx32
  (xorBool r.b0 c.b0) (xorBool r.b1 c.b1) (xorBool r.b2 c.b2)
  (xorBool r.b3 c.b3) (xorBool r.b4 c.b4)

0 xorSwizzleInv : (row, col : BankIdx32) -> xorBank row (xorBank row col) = col
xorSwizzleInv (MkBankIdx32 r0 r1 r2 r3 r4) (MkBankIdx32 c0 c1 c2 c3 c4) =
  rewrite xorBoolInv r0 c0 in
  rewrite xorBoolInv r1 c1 in
  rewrite xorBoolInv r2 c2 in
  rewrite xorBoolInv r3 c3 in
  rewrite xorBoolInv r4 c4 in Refl

||| Universal 32-bank XOR swizzle bijectivity theorem: for ANY row, distinct
||| columns `c1, c2` map to strictly distinct shared-memory banks (0 bank conflicts!).
public export
0 xorSwizzleBankFree : (row, c1, c2 : BankIdx32) ->
                       xorBank row c1 = xorBank row c2 -> c1 = c2
xorSwizzleBankFree row c1 c2 eq =
  trans (sym (xorSwizzleInv row c1))
    (trans (cong (xorBank row) eq) (xorSwizzleInv row c2))

-- Matrix hardware changes contraction and summation order. Moving
-- a scale out of that sum needs its own independent permission.
public export
contractionFpLegal : FpContract -> ContractionSchedule -> Bool
contractionFpLegal fp sched =
  (not (isMmaTileKind sched.tileKind) || fpContractAllowsMma fp) &&
  (not sched.factorGroupScale || (fpContractAllowsMma fp && fp.allowScaleFactor))

-- Ampere stages native halves. Metal stages half for two f16 inputs,
-- but a Metal tier without native bf16 expands those inputs to float.
public export
mmaInputBytes : ContractionDesc -> ContractionTileKind -> Nat
mmaInputBytes _ TileAmpereMma = 2
mmaInputBytes desc TileSimdgroupMma =
  if desc.lhs.repr == ReprDense TF16 False && desc.rhs.repr == desc.lhs.repr then 2 else 4
mmaInputBytes _ _ = 0

public export
contractionSharedBytes : ContractionDesc -> ContractionSchedule -> Nat
contractionSharedBytes desc sched =
  let elemB = mmaInputBytes desc sched.tileKind
      lhsB  = if sched.stageLhsSmem then sched.tileM * (sched.tileK + sched.smemPadElems) * elemB else 0
      rhsB  = if sched.stageRhsSmem then sched.tileK * (sched.tileN + sched.smemPadElems) * elemB else 0
      -- Each column simdgroup contributes three floats and one index per
      -- row. Row simdgroups divide those rows between them.
      mergeB = case (sched.tileKind, desc.epilogue) of
        (TileSimdgroupMma, CEpiSoftcapOnlineVocab {}) =>
          sched.tileM * sched.sgN * (3 * tyElemBytes TF32 + tyElemBytes (TInt W32 Signed))
        _ => 0
  in (lhsB + rhsB) * max 1 sched.pipelineStages + mergeB

-- MMA assigns whole warps to subtiles. Scalar kernels use a thread per output.
contractionGeometry : HwProfile -> ContractionSchedule -> Bool
contractionGeometry hw s =
  let staged = s.stageLhsSmem || s.stageRhsSmem
      divides : Nat -> Nat -> Bool
      divides d n = d > 0 && natMod n d == 0
      mma = hw.isGpu && s.threadsX * s.threadsY == s.sgM * s.sgN * hw.warpWidth
            && divides (s.sgM * hw.mmaM) s.tileM && divides (s.sgN * hw.mmaN) s.tileN
            && divides hw.mmaK s.tileK
  in case s.tileKind of
       TileCpuRegBlock => not hw.isGpu && not staged && s.threadsX == 1 && s.threadsY == 1
       TileScalarExact => hw.isGpu && not staged && s.threadsX == s.tileN && s.threadsY == s.tileM
       TileSimdgroupMma => hw.target.backend == BackendMetal && mma
       TileAmpereMma => hw.target.backend == BackendPTX && mma

public export
record ValidContractionSchedule (0 hw : HwProfile) (0 desc : ContractionDesc) where
  constructor MkValidContractionSchedule
  sched           : ContractionSchedule
  0 fitsShared    : LTE sched.sharedBytes hw.maxSharedBytes
  0 fitsThreads   : LTE (sched.threadsX * sched.threadsY) hw.maxThreadsPerGroup
  0 fitsRegs      : LTE sched.regsPerThread hw.maxRegsPerThread
  0 positiveThrds : LTE 1 (sched.threadsX * sched.threadsY)
  0 warpAligned   : (hw.warpWidth > 1) = True -> natMod (sched.threadsX * sched.threadsY) hw.warpWidth = 0
  0 permissionsSound   : contractionFpLegal desc.fpContract sched = True

public export
checkContractionSchedule : (hw : HwProfile) -> (desc : ContractionDesc) -> ContractionSchedule ->
                           Either LegalErr (ValidContractionSchedule hw desc)
checkContractionSchedule hw desc s0 =
  let shB    = contractionSharedBytes desc s0
      sched  = { sharedBytes := shB } s0
  in if sched.tileM == 0 || sched.tileN == 0 || sched.tileK == 0 then
       Left (ErrBadTileFactor 0)
     else if isMmaTileKind sched.tileKind && not hw.supportsTensorCore then
       Left ErrTensorCoreUnsupported
     else if not hw.isGpu && (sched.stageLhsSmem || sched.stageRhsSmem) then
       Left ErrSharedUnsupported
     else if sched.pipelineStages == 0 || sched.pipelineStages > 4 then
       Left (ErrBadPipelineStages sched.pipelineStages)
     else if sched.pipelineStages > 1 && not (sched.stageLhsSmem || sched.stageRhsSmem) then
       Left ErrDoubleBufferNeedsShared
     else if sched.pipelineStages > 1 && (not hw.supportsCpAsync || sched.tileKind /= TileAmpereMma) then
       Left ErrCpAsyncUnsupported
     else if desc.kElemsPerIter == 0 || natMod sched.tileK desc.kElemsPerIter /= 0
             || not (contractionGeometry hw sched) then
       Left (ErrContractionGeometry sched.tileKind sched.threadsX sched.threadsY)
     else case decideBool (contractionFpLegal desc.fpContract sched) of
       IsFalse _ => Left ErrFpContractRequired
       IsTrue fpOk =>
         case decideBool (sched.sharedBytes <= hw.maxSharedBytes) of
           IsFalse _ => Left (ErrSharedOverflow sched.sharedBytes hw.maxSharedBytes)
           IsTrue shOk =>
             case decideBool (sched.threadsX * sched.threadsY <= hw.maxThreadsPerGroup) of
               IsFalse _ => Left (ErrThreadsOverflow (sched.threadsX * sched.threadsY) hw.maxThreadsPerGroup)
               IsTrue thOk =>
                 case decideBool (1 <= sched.threadsX * sched.threadsY) of
                   IsFalse _ => Left (ErrThreadsOverflow 0 hw.maxThreadsPerGroup)
                   IsTrue posOk =>
                     case decideBool (sched.regsPerThread <= hw.maxRegsPerThread) of
                       IsFalse _ => Left (ErrRegsOverflow sched.regsPerThread hw.maxRegsPerThread)
                       IsTrue regOk =>
                         case decideBool (hw.warpWidth > 1) of
                           IsFalse noWarp =>
                             Right (MkValidContractionSchedule sched
                               (lteBoolSound _ _ shOk)
                               (lteBoolSound _ _ thOk)
                               (lteBoolSound _ _ regOk)
                               (lteBoolSound _ _ posOk)
                               (\h => void (trueNotFalse (trans (sym h) noWarp)))
                               fpOk)
                           IsTrue _ =>
                             case decideBool (natMod (sched.threadsX * sched.threadsY) hw.warpWidth == 0) of
                               IsFalse _ => Left (ErrWarpMisaligned (sched.threadsX * sched.threadsY) hw.warpWidth)
                               IsTrue wOk =>
                                 Right (MkValidContractionSchedule sched
                                   (lteBoolSound _ _ shOk)
                                   (lteBoolSound _ _ thOk)
                                   (lteBoolSound _ _ regOk)
                                   (lteBoolSound _ _ posOk)
                                   (\_ => natEqZeroSound _ wOk)
                                   fpOk)
  where
    0 trueNotFalse : True = False -> Void
    trueNotFalse Refl impossible
