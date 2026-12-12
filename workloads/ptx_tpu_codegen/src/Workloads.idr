-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verified closed-45-op `UOp.Arena.FnGraph` workload builders covering all
||| four production PTX (`sm_86`) and TPU StableHLO codegen scenarios plus
||| negative boundary contrasts:
|||   1. Aligned dense contractions (`f16->f32`, `bf16->f32`, `bf16`, `f32`,
|||      swapped operands, `i32`).
|||   2. Permitted tails (`65x72x40`: `M` arbitrary, `N % 8 == 0`, `K % 8 == 0`)
|||      and unpermitted tail contrast (`65x70x36`).
|||   3. Strict FP reductions (no `nfFpContract`) vs contracted reductions
|||      (`nfFpContract`, `AcAdd` / `AcMax`).
|||   4. Indexed packed4 contractions (`AddrRowIndexed` + `ReprPacked4 P4E2M1`
|||      with `ScaleF8E4M3` and `ScaleF32`).
module Workloads

import Data.Bits
import Data.List
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.Typed
import UOp.Types

%default total

-- 1. Closed Workload Classification & Contract Expectation ADTs

public export
data WorkloadCategory
  = CatAlignedDense
  | CatPermittedTail
  | CatStrictReduce
  | CatIndexedPacked
  | CatIsaEdge

public export
Show WorkloadCategory where
  show CatAlignedDense  = "1-aligned-dense"
  show CatPermittedTail = "2-permitted-tail"
  show CatStrictReduce  = "3-strict-reduce"
  show CatIndexedPacked = "4-indexed-packed"
  show CatIsaEdge       = "5-isa-edge"

public export
data PtxExpectation
  = PtxExpectAmpereMma String          -- "f16" or "bf16"
  | PtxExpectAmpereMmaTail String      -- "f16" or "bf16" with tail guards
  | PtxExpectScalarNoMma               -- valid scalar PTX, no mma.sync / cp.async.cg
  | PtxExpectStrictReduce              -- valid PTX, no shfl.sync.bfly (exact FP32 order)
  | PtxExpectStrictReduceF64           -- valid PTX, no shfl.sync.bfly (exact FP64 order)
  | PtxExpectWarpReduce                -- valid PTX, shfl.sync.bfly.b32 + .reqntid
  | PtxExpectFNeUnordered              -- valid PTX, setp.neu.f32 (unordered NaN !=), never setp.ne.f32
  | PtxExpectScalarOrRefusalNoMma      -- never Ampere dense MMA; scalar PTX or clean refusal

public export
data TpuExpectation
  = TpuExpectDotGeneral (List Nat) String (List Nat) String (List Nat) String
  | TpuExpectDotOrRefusal (List Nat) String (List Nat) String (List Nat) String String
  | TpuExpectReduce (List Nat) (List Nat) String String
  | TpuExpectReduceOrRefusal (List Nat) (List Nat) String String String
  | TpuExpectRefusal String

public export
data ContractionParseExpectation
  = ParseNotContraction
  | ParseExpectDense FpContractMode
  | ParseExpectIndexedPacked4 Packed4Kind Nat

public export
record WorkloadCase where
  constructor MkWorkloadCase
  caseId      : String
  category    : WorkloadCategory
  description : String
  graph       : FnGraph
  parseExpect : ContractionParseExpectation
  ptxExpect   : PtxExpectation
  tpuExpect   : TpuExpectation

-- 2. Monotonic Flat-Arena Builder (Zero Hand-Numbered Node or Region IDs)

record ArenaB where
  constructor MkArenaB
  nextNode : UOpId
  nextRgn  : RegionId
  nodesRev : List UOpNode
  rgnsRev  : List RegionNode

initArenaB : ArenaB
initArenaB = MkArenaB 0 0 [] []

addN : Bits16 -> Ty -> RegionId -> List UOpId -> Instruction -> ArenaB -> (UOpId, ArenaB)
addN fl ty rgn srcs ins b =
  let uid = b.nextNode
  in (uid, { nextNode := S uid, nodesRev := MkUOpNode uid fl ty rgn srcs ins :: b.nodesRev } b)

addRgnId : ArenaB -> (RegionId, ArenaB)
addRgnId b = (b.nextRgn, { nextRgn := S b.nextRgn } b)

finishRgn : RegionId -> Maybe RegionId -> RegionKind -> List UOpId -> List UOpId -> UOpId -> ArenaB -> ArenaB
finishRgn rid par kind ps stmts term b =
  { rgnsRev := MkRegionNode rid par kind ps stmts term :: b.rgnsRev } b

constI64 : RegionId -> Integer -> ArenaB -> (UOpId, ArenaB)
constI64 r v = addN 0 (TInt W64 Signed) r [] (InstConst (CBits W64 Signed (maskBits W64 v)))

constU64 : RegionId -> Integer -> ArenaB -> (UOpId, ArenaB)
constU64 r v = addN 0 (TInt W64 Unsigned) r [] (InstConst (CBits W64 Unsigned (maskBits W64 v)))

constU32 : RegionId -> Integer -> ArenaB -> (UOpId, ArenaB)
constU32 r v = addN 0 (TInt W32 Unsigned) r [] (InstConst (CBits W32 Unsigned (maskBits W32 v)))

constI32 : RegionId -> Integer -> ArenaB -> (UOpId, ArenaB)
constI32 r v = addN 0 (TInt W32 Signed) r [] (InstConst (CBits W32 Signed (maskBits W32 v)))

constUnit : RegionId -> ArenaB -> (UOpId, ArenaB)
constUnit r = addN 0 TUnit r [] (InstConst CUnit)

constFloatSeed : RegionId -> Ty -> Bits64 -> ArenaB -> (UOpId, ArenaB)
constFloatSeed r TF64 bits b = addN 0 TF64 r [] (InstConst (CF64 bits)) b
constFloatSeed r ty   bits b =
  let (c64, b1) = addN 0 TF64 r [] (InstConst (CF64 bits)) b
  in addN 0 ty r [c64] (InstCast CastNumNarrow) b1

constZeroOf : RegionId -> Ty -> ArenaB -> (UOpId, ArenaB)
constZeroOf r (TInt W32 Signed) b = constI32 r 0 b
constZeroOf r (TInt W64 Signed) b = constI64 r 0 b
constZeroOf r ty                b = constFloatSeed r ty f64PosZeroBits b

idx2D : RegionId -> UOpId -> UOpId -> UOpId -> ArenaB -> (UOpId, ArenaB)
idx2D r row stride col b0 =
  let (mulId, b1) = addN 0 (TInt W64 Signed) r [row, stride] (InstAlu AluMul) b0
  in addN 0 (TInt W64 Signed) r [mulId, col] (InstAlu AluAdd) b1

-- 3. Dense Contraction Graph Builder (`C[m, n] = sum_k A[m, k] * B[k, n]`)

mkDenseContractionGraph :
  (name : String) ->
  (inTy : Ty) ->
  (accTy : Ty) ->
  (m, n, k : Nat) ->
  (allowContract : Bool) ->
  (swapInputSlots : Bool) ->
  FnGraph
mkDenseContractionGraph name inTy accTy m n k allowContract swapInputSlots =
  let (rRoot, b0)  = addRgnId initArenaB
      (rM,    b1)  = addRgnId b0
      (rN,    b2)  = addRgnId b1
      (rK,    b3)  = addRgnId b2
      -- Root parameters: slot 0, slot 1 (inputs, Borrow), slot 2 (output, Unique)
      (p0,    b4)  = addN 0 (TLArray 1 inTy)  rRoot [] (InstParam 0 Borrow) b3
      (p1,    b5)  = addN 0 (TLArray 1 inTy)  rRoot [] (InstParam 1 Borrow) b4
      (pOut,  b6)  = addN 0 (TLArray 1 accTy) rRoot [] (InstParam 2 Unique) b5
      pA           = if swapInputSlots then p1 else p0
      pB           = if swapInputSlots then p0 else p1
      -- Root static extents, unit return value, and reduction zero seed
      (cM,    b7)  = constI64 rRoot (cast m) b6
      (cN,    b8)  = constI64 rRoot (cast n) b7
      (cK,    b9)  = constI64 rRoot (cast k) b8
      (cUnit, b10) = constUnit rRoot b9
      (cZero, b11) = constZeroOf rRoot accTy b10
      -- Induction params for M, N, K
      (iM,    b12) = addN 0 (TInt W64 Signed) rM [] (InstParam 0 Borrow) b11
      (iN,    b13) = addN 0 (TInt W64 Signed) rN [] (InstParam 0 Borrow) b12
      (iK,    b14) = addN 0 (TInt W64 Signed) rK [] (InstParam 0 Borrow) b13
      -- Reduce body (rK): load A[m*K + k], load B[k*N + n], widen if needed, multiply
      (ia,    b15) = idx2D rK iM cK iK b14
      (ldA,   b16) = addN 0 inTy rK [pA, ia] (InstLoad LoadBorrow) b15
      (valA,  b17) = if inTy == accTy
                       then (ldA, b16)
                       else addN 0 accTy rK [ldA] (InstCast CastNumWiden) b16
      (ib,    b18) = idx2D rK iK cN iN b17
      (ldB,   b19) = addN 0 inTy rK [pB, ib] (InstLoad LoadBorrow) b18
      (valB,  b20) = if inTy == accTy
                       then (ldB, b19)
                       else addN 0 accTy rK [ldB] (InstCast CastNumWiden) b19
      mulOp        = if isFloatTy accTy then AluFMul else AluMul
      (prod,  b21) = addN 0 accTy rK [valA, valB] (InstAlu mulOp) b20
      (retK,  b22) = addN 0 TUnit rK [prod] InstReturn b21
      b23          = finishRgn rK (Just rN) RgnReduceBody [iK] [ldA, ldB] retK b22
      -- Inner spatial range body (rN): reduce + store C[m*N + n]
      redFl        = if allowContract then nfFpContract else 0
      (redId, b24) = addN redFl accTy rN [cK, cZero] (InstReduce AcAdd rK) b23
      (ic,    b25) = idx2D rN iM cN iN b24
      (stC,   b26) = addN 0 TUnit rN [pOut, ic, redId] (InstStore StoreRaw) b25
      (retN,  b27) = addN 0 TUnit rN [cUnit] InstReturn b26
      b28          = finishRgn rN (Just rM) RgnRangeBody [iN] [redId, stC] retN b27
      -- Outer spatial range body (rM)
      (rngN,  b29) = addN 0 TUnit rM [cN] (InstRange AxisGlobal rN) b28
      (retM,  b30) = addN 0 TUnit rM [cUnit] InstReturn b29
      b31          = finishRgn rM (Just rRoot) RgnRangeBody [iM] [rngN] retM b30
      -- Root region (rRoot)
      (rngM,  b32) = addN 0 TUnit rRoot [cM] (InstRange AxisGlobal rM) b31
      (retR,  b33) = addN 0 TUnit rRoot [cUnit] InstReturn b32
      b34          = finishRgn rRoot Nothing RgnFnBody [p0, p1, pOut] [rngM] retR b33
  in MkFnGraph name
       [(TLArray 1 inTy, Borrow), (TLArray 1 inTy, Borrow), (TLArray 1 accTy, Unique)]
       TUnit rRoot (reverse b34.nodesRev) (reverse b34.rgnsRev)

-- 4. Row Reduction Graph Builder (`Out[r] = reduce_c X[r * cols + c]`)

mkRowReduceGraph :
  (name : String) ->
  (elemTy : Ty) ->
  (ac : AcOp) ->
  (seedBits : Bits64) ->
  (rows, cols : Nat) ->
  (allowContract : Bool) ->
  FnGraph
mkRowReduceGraph name elemTy ac seedBits rows cols allowContract =
  let (rRoot, b0)  = addRgnId initArenaB
      (rRow,  b1)  = addRgnId b0
      (rCol,  b2)  = addRgnId b1
      (pX,    b3)  = addN 0 (TLArray 1 elemTy) rRoot [] (InstParam 0 Borrow) b2
      (pOut,  b4)  = addN 0 (TLArray 1 elemTy) rRoot [] (InstParam 1 Unique) b3
      (cRows, b5)  = constI64 rRoot (cast rows) b4
      (cCols, b6)  = constI64 rRoot (cast cols) b5
      (cUnit, b7)  = constUnit rRoot b6
      (cSeed, b8)  = constFloatSeed rRoot elemTy seedBits b7
      (iRow,  b9)  = addN 0 (TInt W64 Signed) rRow [] (InstParam 0 Borrow) b8
      (iCol,  b10) = addN 0 (TInt W64 Signed) rCol [] (InstParam 0 Borrow) b9
      -- Reduce body (rCol): load X[row * cols + col]
      (ix,    b11) = idx2D rCol iRow cCols iCol b10
      (ldX,   b12) = addN 0 elemTy rCol [pX, ix] (InstLoad LoadBorrow) b11
      (retC,  b13) = addN 0 TUnit rCol [ldX] InstReturn b12
      b14          = finishRgn rCol (Just rRow) RgnReduceBody [iCol] [ldX] retC b13
      -- Row range body (rRow): reduce + store Out[row]
      redFl        = if allowContract then nfFpContract else 0
      (redId, b15) = addN redFl elemTy rRow [cCols, cSeed] (InstReduce ac rCol) b14
      (stOut, b16) = addN 0 TUnit rRow [pOut, iRow, redId] (InstStore StoreRaw) b15
      (retRw, b17) = addN 0 TUnit rRow [cUnit] InstReturn b16
      b18          = finishRgn rRow (Just rRoot) RgnRangeBody [iRow] [redId, stOut] retRw b17
      -- Root region
      (rngR,  b19) = addN 0 TUnit rRoot [cRows] (InstRange AxisGlobal rRow) b18
      (retRt, b20) = addN 0 TUnit rRoot [cUnit] InstReturn b19
      b21          = finishRgn rRoot Nothing RgnFnBody [pX, pOut] [rngR] retRt b20
  in MkFnGraph name
       [(TLArray 1 elemTy, Borrow), (TLArray 1 elemTy, Unique)]
       TUnit rRoot (reverse b21.nodesRev) (reverse b21.rgnsRev)

-- 5. Indexed Packed-4 Contraction Graph Builder (`AddrRowIndexed` + `ReprPacked4 P4E2M1`)

||| Builds a verified contraction with:
||| - p0: packed 4-bit E2M1 weights (`TLArray 1 (TInt W32 Unsigned)`), indexed by `idx[m] * kWords + kw`
||| - p1: group scales (`scaleTy` = `TF8E4M3` or `TF32`, `gSize = 16`, 1 scale per 2 u32 words -> `kw >> 1`)
||| - p2: row index table `idx[m]` (`TLArray 1 (TInt W64 Signed)`)
||| - p3: dense RHS (`TLArray 1 TF32`), indexed by `kw * N + n`
||| - p4: output (`TLArray 1 TF32`, `Unique`), written at `m * N + n`
mkIndexedPacked4Graph :
  (name : String) ->
  (scaleTy : Ty) ->
  (m, n, kWords : Nat) ->
  FnGraph
mkIndexedPacked4Graph name scaleTy m n kWords =
  let kScales : Nat = max 1 (natDiv kWords 2)
      (rRoot, b0)  = addRgnId initArenaB
      (rM,    b1)  = addRgnId b0
      (rN,    b2)  = addRgnId b1
      (rK,    b3)  = addRgnId b2
      -- Params
      (pW,    b4)  = addN 0 (TLArray 1 (TInt W32 Unsigned)) rRoot [] (InstParam 0 Borrow) b3
      (pSc,   b5)  = addN 0 (TLArray 1 scaleTy)             rRoot [] (InstParam 1 Borrow) b4
      (pIdx,  b6)  = addN 0 (TLArray 1 (TInt W64 Signed))   rRoot [] (InstParam 2 Borrow) b5
      (pRhs,  b7)  = addN 0 (TLArray 1 TF32)                rRoot [] (InstParam 3 Borrow) b6
      (pOut,  b8)  = addN 0 (TLArray 1 TF32)                rRoot [] (InstParam 4 Unique) b7
      -- Constants
      (cM,    b9)  = constI64 rRoot (cast m) b8
      (cN,    b10) = constI64 rRoot (cast n) b9
      (cKW,   b11) = constI64 rRoot (cast kWords) b10
      (cKS,   b12) = constI64 rRoot (cast kScales) b11
      (cSh1,  b13) = constI64 rRoot 1 b12
      (cSh0,  b14) = constU32 rRoot 0 b13
      (cMsk,  b15) = constU32 rRoot 15 b14
      (cUnit, b16) = constUnit rRoot b15
      (cZero, b17) = constZeroOf rRoot TF32 b16
      -- Induction params
      (iM,    b18) = addN 0 (TInt W64 Signed) rM [] (InstParam 0 Borrow) b17
      (iN,    b19) = addN 0 (TInt W64 Signed) rN [] (InstParam 0 Borrow) b18
      (iK,    b20) = addN 0 (TInt W64 Signed) rK [] (InstParam 0 Borrow) b19
      -- Outer M-loop gathers row index: rowIdx = pIdx[iM]
      (rowIx, b21) = addN 0 (TInt W64 Signed) rM [pIdx, iM] (InstLoad LoadBorrow) b20
      -- Reduce body (rK):
      -- 1) packed word load pW[rowIdx * kWords + iK] + nibble shift/mask unpack
      (wIx,   b22) = idx2D rK rowIx cKW iK b21
      (wWord, b23) = addN 0 (TInt W32 Unsigned) rK [pW, wIx] (InstLoad LoadBorrow) b22
      (wShr,  b24) = addN 0 (TInt W32 Unsigned) rK [wWord, cSh0] (InstAlu AluShrU) b23
      (wNib,  b25) = addN 0 (TInt W32 Unsigned) rK [wShr, cMsk] (InstAlu AluAnd) b24
      (wF32,  b26) = addN 0 TF32 rK [wNib] (InstCast CastUIToFP) b25
      -- 2) group scale load pSc[rowIdx * kScales + (iK >> 1)]
      (grpK,  b27) = addN 0 (TInt W64 Signed) rK [iK, cSh1] (InstAlu AluShrS) b26
      (scIx,  b28) = idx2D rK rowIx cKS grpK b27
      (scRaw, b29) = addN 0 scaleTy rK [pSc, scIx] (InstLoad LoadBorrow) b28
      (scF32, b30) = if scaleTy == TF32
                       then (scRaw, b29)
                       else addN 0 TF32 rK [scRaw] (InstCast CastNumWiden) b29
      (wSc,   b31) = addN 0 TF32 rK [wF32, scF32] (InstAlu AluFMul) b30
      -- 3) dense RHS load pRhs[iK * N + iN]
      (rIx,   b32) = idx2D rK iK cN iN b31
      (rhsV,  b33) = addN 0 TF32 rK [pRhs, rIx] (InstLoad LoadBorrow) b32
      (prod,  b34) = addN 0 TF32 rK [wSc, rhsV] (InstAlu AluFMul) b33
      (retK,  b35) = addN 0 TUnit rK [prod] InstReturn b34
      b36          = finishRgn rK (Just rN) RgnReduceBody [iK] [wWord, scRaw, rhsV] retK b35
      -- Inner N-loop: reduce + store pOut[iM * N + iN]
      (redId, b37) = addN nfFpContract TF32 rN [cKW, cZero] (InstReduce AcAdd rK) b36
      (outIx, b38) = idx2D rN iM cN iN b37
      (stOut, b39) = addN 0 TUnit rN [pOut, outIx, redId] (InstStore StoreRaw) b38
      (retN,  b40) = addN 0 TUnit rN [cUnit] InstReturn b39
      b41          = finishRgn rN (Just rM) RgnRangeBody [iN] [redId, stOut] retN b40
      -- Outer M-loop: gather rowIx, then N-range
      (rngN,  b42) = addN 0 TUnit rM [cN] (InstRange AxisGlobal rN) b41
      (retM,  b43) = addN 0 TUnit rM [cUnit] InstReturn b42
      b44          = finishRgn rM (Just rRoot) RgnRangeBody [iM] [rowIx, rngN] retM b43
      -- Root region
      (rngM,  b45) = addN 0 TUnit rRoot [cM] (InstRange AxisGlobal rM) b44
      (retR,  b46) = addN 0 TUnit rRoot [cUnit] InstReturn b45
      b47          = finishRgn rRoot Nothing RgnFnBody [pW, pSc, pIdx, pRhs, pOut] [rngM] retR b46
  in MkFnGraph name
       [ (TLArray 1 (TInt W32 Unsigned), Borrow)
       , (TLArray 1 scaleTy, Borrow)
       , (TLArray 1 (TInt W64 Signed), Borrow)
       , (TLArray 1 TF32, Borrow)
       , (TLArray 1 TF32, Unique)
       ]
       TUnit rRoot (reverse b47.nodesRev) (reverse b47.rgnsRev)

-- 5b. Focused ISA & MLIR Edge Workload Builders

||| Elementwise `AluFNe` (`a[i] != b[i] ? 1.0f : 0.0f`) verifying IEEE-754
||| unordered float inequality (`setp.neu.f32`, never ordered `setp.ne.f32`).
mkFNeEdgeGraph : (name : String) -> (n : Nat) -> FnGraph
mkFNeEdgeGraph name n =
  let (rRoot, b0)  = addRgnId initArenaB
      (rI,    b1)  = addRgnId b0
      (pA,    b2)  = addN 0 (TLArray 1 TF32) rRoot [] (InstParam 0 Borrow) b1
      (pB,    b3)  = addN 0 (TLArray 1 TF32) rRoot [] (InstParam 1 Borrow) b2
      (pOut,  b4)  = addN 0 (TLArray 1 TF32) rRoot [] (InstParam 2 Unique) b3
      (cN,    b5)  = constI64 rRoot (cast n) b4
      (cUnit, b6)  = constUnit rRoot b5
      (cOne,  b7)  = constFloatSeed rRoot TF32 0x3FF0000000000000 b6
      (cZero, b8)  = constFloatSeed rRoot TF32 f64PosZeroBits b7
      (iI,    b9)  = addN 0 (TInt W64 Signed) rI [] (InstParam 0 Borrow) b8
      (vA,    b10) = addN 0 TF32 rI [pA, iI] (InstLoad LoadBorrow) b9
      (vB,    b11) = addN 0 TF32 rI [pB, iI] (InstLoad LoadBorrow) b10
      (cmp,   b12) = addN 0 TBool rI [vA, vB] (InstAlu AluFNe) b11
      (sel,   b13) = addN 0 TF32 rI [cmp, cOne, cZero] InstWhere b12
      (stO,   b14) = addN 0 TUnit rI [pOut, iI, sel] (InstStore StoreRaw) b13
      (retI,  b15) = addN 0 TUnit rI [cUnit] InstReturn b14
      b16          = finishRgn rI (Just rRoot) RgnRangeBody [iI] [vA, vB, stO] retI b15
      (rng,   b17) = addN 0 TUnit rRoot [cN] (InstRange AxisGlobal rI) b16
      (retR,  b18) = addN 0 TUnit rRoot [cUnit] InstReturn b17
      b19          = finishRgn rRoot Nothing RgnFnBody [pA, pB, pOut] [rng] retR b18
  in MkFnGraph name
       [(TLArray 1 TF32, Borrow), (TLArray 1 TF32, Borrow), (TLArray 1 TF32, Unique)]
       TUnit rRoot (reverse b19.nodesRev) (reverse b19.rgnsRev)

||| Exercises `CastZExt`, `CastSExt`, `CastSIToFP`, `CastUIToFP` (32-bit & 64-bit),
||| `CastNumWiden` (`f32->f64`), `CastNumNarrow` (`f64->f32`), `CastFPToSI`, and `CastTrunc`.
mkCastsEdgeGraph : (name : String) -> (n : Nat) -> FnGraph
mkCastsEdgeGraph name n =
  let (rRoot, b0)  = addRgnId initArenaB
      (rI,    b1)  = addRgnId b0
      (pU32,  b2)  = addN 0 (TLArray 1 (TInt W32 Unsigned)) rRoot [] (InstParam 0 Borrow) b1
      (pI32,  b3)  = addN 0 (TLArray 1 (TInt W32 Signed))   rRoot [] (InstParam 1 Borrow) b2
      (pOut,  b4)  = addN 0 (TLArray 1 (TInt W32 Signed))   rRoot [] (InstParam 2 Unique) b3
      (cN,    b5)  = constI64 rRoot (cast n) b4
      (cUnit, b6)  = constUnit rRoot b5
      (iI,    b7)  = addN 0 (TInt W64 Signed) rI [] (InstParam 0 Borrow) b6
      (vU32,  b8)  = addN 0 (TInt W32 Unsigned) rI [pU32, iI] (InstLoad LoadBorrow) b7
      (vI32,  b9)  = addN 0 (TInt W32 Signed)   rI [pI32, iI] (InstLoad LoadBorrow) b8
      (vU64,  b10) = addN 0 (TInt W64 Unsigned) rI [vU32] (InstCast CastZExt) b9
      (vI64,  b11) = addN 0 (TInt W64 Signed)   rI [vI32] (InstCast CastSExt) b10
      (fI64,  b12) = addN 0 TF32 rI [vI64] (InstCast CastSIToFP) b11
      (fU32,  b13) = addN 0 TF32 rI [vU32] (InstCast CastUIToFP) b12
      (fU64,  b14) = addN 0 TF32 rI [vU64] (InstCast CastUIToFP) b13
      (s1,    b15) = addN 0 TF32 rI [fI64, fU32] (InstAlu AluFAdd) b14
      (s2,    b16) = addN 0 TF32 rI [s1, fU64] (InstAlu AluFAdd) b15
      (d64,   b17) = addN 0 TF64 rI [s2] (InstCast CastNumWiden) b16
      (fBack, b18) = addN 0 TF32 rI [d64] (InstCast CastNumNarrow) b17
      (i64B,  b19) = addN 0 (TInt W64 Signed) rI [fBack] (InstCast CastFPToSI) b18
      (i32O,  b20) = addN 0 (TInt W32 Signed) rI [i64B] (InstCast CastTrunc) b19
      (stO,   b21) = addN 0 TUnit rI [pOut, iI, i32O] (InstStore StoreRaw) b20
      (retI,  b22) = addN 0 TUnit rI [cUnit] InstReturn b21
      b23          = finishRgn rI (Just rRoot) RgnRangeBody [iI] [vU32, vI32, stO] retI b22
      (rng,   b24) = addN 0 TUnit rRoot [cN] (InstRange AxisGlobal rI) b23
      (retR,  b25) = addN 0 TUnit rRoot [cUnit] InstReturn b24
      b26          = finishRgn rRoot Nothing RgnFnBody [pU32, pI32, pOut] [rng] retR b25
  in MkFnGraph name
       [ (TLArray 1 (TInt W32 Unsigned), Borrow)
       , (TLArray 1 (TInt W32 Signed), Borrow)
       , (TLArray 1 (TInt W32 Signed), Unique)
       ]
       TUnit rRoot (reverse b26.nodesRev) (reverse b26.rgnsRev)

||| Exercises 64-bit `AluPopcnt`, `AluClz`, `AluCtz`, `AluShlU`, `AluShrU`, and
||| `AluShrS` (verifying 32-bit `popc.b64`/`clz.b64` dst & 32-bit shift count!).
mkBitops64EdgeGraph : (name : String) -> (n : Nat) -> FnGraph
mkBitops64EdgeGraph name n =
  let (rRoot, b0)  = addRgnId initArenaB
      (rI,    b1)  = addRgnId b0
      (pU64,  b2)  = addN 0 (TLArray 1 (TInt W64 Unsigned)) rRoot [] (InstParam 0 Borrow) b1
      (pI64,  b3)  = addN 0 (TLArray 1 (TInt W64 Signed))   rRoot [] (InstParam 1 Borrow) b2
      (pOut,  b4)  = addN 0 (TLArray 1 (TInt W64 Signed))   rRoot [] (InstParam 2 Unique) b3
      (cN,    b5)  = constI64 rRoot (cast n) b4
      (c3u,   b6)  = constU64 rRoot 3 b5
      (c2s,   b7)  = constI64 rRoot 2 b6
      (cUnit, b8)  = constUnit rRoot b7
      (iI,    b9)  = addN 0 (TInt W64 Signed) rI [] (InstParam 0 Borrow) b8
      (xU64,  b10) = addN 0 (TInt W64 Unsigned) rI [pU64, iI] (InstLoad LoadBorrow) b9
      (xI64,  b11) = addN 0 (TInt W64 Signed)   rI [pI64, iI] (InstLoad LoadBorrow) b10
      (pc,    b12) = addN 0 (TInt W64 Unsigned) rI [xU64] (InstAlu AluPopcnt) b11
      (lz,    b13) = addN 0 (TInt W64 Unsigned) rI [xU64] (InstAlu AluClz) b12
      (tz,    b14) = addN 0 (TInt W64 Unsigned) rI [xU64] (InstAlu AluCtz) b13
      (sl,    b15) = addN 0 (TInt W64 Unsigned) rI [pc, c3u] (InstAlu AluShlU) b14
      (sru,   b16) = addN 0 (TInt W64 Unsigned) rI [lz, c3u] (InstAlu AluShrU) b15
      (srs,   b17) = addN 0 (TInt W64 Signed)   rI [xI64, c2s] (InstAlu AluShrS) b16
      (u1,    b18) = addN 0 (TInt W64 Unsigned) rI [sl, sru] (InstAlu AluAdd) b17
      (u2,    b19) = addN 0 (TInt W64 Unsigned) rI [u1, tz] (InstAlu AluAdd) b18
      (u2s,   b20) = addN 0 (TInt W64 Signed)   rI [u2] (InstCast CastBitcast) b19
      (res,   b21) = addN 0 (TInt W64 Signed)   rI [u2s, srs] (InstAlu AluAdd) b20
      (stO,   b22) = addN 0 TUnit rI [pOut, iI, res] (InstStore StoreRaw) b21
      (retI,  b23) = addN 0 TUnit rI [cUnit] InstReturn b22
      b24          = finishRgn rI (Just rRoot) RgnRangeBody [iI] [xU64, xI64, stO] retI b23
      (rng,   b25) = addN 0 TUnit rRoot [cN] (InstRange AxisGlobal rI) b24
      (retR,  b26) = addN 0 TUnit rRoot [cUnit] InstReturn b25
      b27          = finishRgn rRoot Nothing RgnFnBody [pU64, pI64, pOut] [rng] retR b26
  in MkFnGraph name
       [ (TLArray 1 (TInt W64 Unsigned), Borrow)
       , (TLArray 1 (TInt W64 Signed), Borrow)
       , (TLArray 1 (TInt W64 Signed), Unique)
       ]
       TUnit rRoot (reverse b27.nodesRev) (reverse b27.rgnsRev)

-- 6. Production Workload Suite (All 4 Required Scenarios + ISA/MLIR Edge Cases)

public export
allWorkloads : List WorkloadCase
allWorkloads =
  [ -- (1) Aligned dense contraction
    MkWorkloadCase
      "w1a_aligned_dense_f16_f32_64x64x32"
      CatAlignedDense
      "Aligned 64x64x32 TF16->TF32 dense contraction (nfFpContract)"
      (mkDenseContractionGraph "aligned_dense_f16_f32_64x64x32" TF16 TF32 64 64 32 True False)
      (ParseExpectDense FpAllowFmaReassoc)
      (PtxExpectAmpereMma "f16")
      (TpuExpectRefusal "TF16 unsupported on TPU without silent bf16 coercion")

  , MkWorkloadCase
      "w1b_aligned_dense_bf16_f32_64x64x32"
      CatAlignedDense
      "Aligned 64x64x32 TBF16->TF32 mixed-precision dense contraction (nfFpContract)"
      (mkDenseContractionGraph "aligned_dense_bf16_f32_64x64x32" TBF16 TF32 64 64 32 True False)
      (ParseExpectDense FpAllowFmaReassoc)
      (PtxExpectAmpereMma "bf16")
      (TpuExpectDotOrRefusal [64, 32] "bf16" [32, 64] "bf16" [64, 64] "f32"
        "mixed bf16->f32 dense dot (accepted if mixed dot_general enabled, else clean refusal)")

  , MkWorkloadCase
      "w1c_aligned_dense_bf16_bf16_64x64x32"
      CatAlignedDense
      "Aligned 64x64x32 TBF16->TBF16 dense contraction (nfFpContract)"
      (mkDenseContractionGraph "aligned_dense_bf16_bf16_64x64x32" TBF16 TBF16 64 64 32 True False)
      (ParseExpectDense FpAllowFmaReassoc)
      PtxExpectScalarNoMma
      (TpuExpectDotGeneral [64, 32] "bf16" [32, 64] "bf16" [64, 64] "bf16")

  , MkWorkloadCase
      "w1d_aligned_dense_f32_f32_64x64x32"
      CatAlignedDense
      "Aligned 64x64x32 TF32->TF32 dense contraction (nfFpContract)"
      (mkDenseContractionGraph "aligned_dense_f32_f32_64x64x32" TF32 TF32 64 64 32 True False)
      (ParseExpectDense FpAllowFmaReassoc)
      PtxExpectScalarNoMma
      (TpuExpectDotGeneral [64, 32] "f32" [32, 64] "f32" [64, 64] "f32")

  , MkWorkloadCase
      "w1e_aligned_dense_swapped_f32_64x64x32"
      CatAlignedDense
      "Aligned 64x64x32 TF32 dense contraction with swapped input param slots (RHS=p0, LHS=p1)"
      (mkDenseContractionGraph "aligned_dense_swapped_f32_64x64x32" TF32 TF32 64 64 32 True True)
      (ParseExpectDense FpAllowFmaReassoc)
      PtxExpectScalarNoMma
      (TpuExpectDotOrRefusal [64, 32] "f32" [32, 64] "f32" [64, 64] "f32"
        "swapped operand slots (accepted only if dot_general binds %arg1 lhs / %arg0 rhs, else clean refusal)")

  , MkWorkloadCase
      "w1f_aligned_dense_i32_64x64x32"
      CatAlignedDense
      "Aligned 64x64x32 i32 dense contraction (verifies integer dot_general precision_config)"
      (mkDenseContractionGraph "aligned_dense_i32_64x64x32" (TInt W32 Signed) (TInt W32 Signed) 64 64 32 False False)
      (ParseExpectDense FpExactOrder)
      PtxExpectScalarNoMma
      (TpuExpectDotGeneral [64, 32] "i32" [32, 64] "i32" [64, 64] "i32")

    -- (2) Permitted tails + unpermitted tail contrast
  , MkWorkloadCase
      "w2a_tail_permitted_f16_f32_65x72x40"
      CatPermittedTail
      "Permitted-tail 65x72x40 TF16->TF32 dense contraction (M=65, N=72 % 8 == 0, K=40 % 8 == 0)"
      (mkDenseContractionGraph "tail_permitted_f16_f32_65x72x40" TF16 TF32 65 72 40 True False)
      (ParseExpectDense FpAllowFmaReassoc)
      (PtxExpectAmpereMmaTail "f16")
      (TpuExpectRefusal "TF16 unsupported on TPU without silent bf16 coercion")

  , MkWorkloadCase
      "w2b_tail_permitted_bf16_bf16_65x72x40"
      CatPermittedTail
      "Permitted-tail 65x72x40 TBF16 dense contraction for TPU StableHLO"
      (mkDenseContractionGraph "tail_permitted_bf16_bf16_65x72x40" TBF16 TBF16 65 72 40 True False)
      (ParseExpectDense FpAllowFmaReassoc)
      PtxExpectScalarNoMma
      (TpuExpectDotGeneral [65, 40] "bf16" [40, 72] "bf16" [65, 72] "bf16")

  , MkWorkloadCase
      "w2c_tail_permitted_f32_f32_65x72x40"
      CatPermittedTail
      "Permitted-tail 65x72x40 TF32 dense contraction for TPU StableHLO"
      (mkDenseContractionGraph "tail_permitted_f32_f32_65x72x40" TF32 TF32 65 72 40 True False)
      (ParseExpectDense FpAllowFmaReassoc)
      PtxExpectScalarNoMma
      (TpuExpectDotGeneral [65, 40] "f32" [40, 72] "f32" [65, 72] "f32")

  , MkWorkloadCase
      "w2d_tail_unpermitted_f16_f32_65x70x36"
      CatPermittedTail
      "Unpermitted-tail 65x70x36 TF16->TF32 (N=70, K=36 not mult of 8: must reject Ampere MMA cleanly)"
      (mkDenseContractionGraph "tail_unpermitted_f16_f32_65x70x36" TF16 TF32 65 70 36 True False)
      (ParseExpectDense FpAllowFmaReassoc)
      PtxExpectScalarNoMma
      (TpuExpectRefusal "TF16 unsupported on TPU without silent bf16 coercion")

    -- (3) Strict reduction + contracted reduction contrasts
  , MkWorkloadCase
      "w3a_strict_reduce_negzero_f32_16x64"
      CatStrictReduce
      "Strict FP32 row sum 16x64 seeded with -0.0, NO nfFpContract (FpExactOrder)"
      (mkRowReduceGraph "strict_reduce_negzero_f32_16x64" TF32 AcAdd f64NegZeroBits 16 64 False)
      ParseNotContraction
      PtxExpectStrictReduce
      (TpuExpectRefusal "strict FP reduction forbids stablehlo.reduce tree reordering")

  , MkWorkloadCase
      "w3b_strict_reduce_poszero_f32_16x64"
      CatStrictReduce
      "Strict FP32 row sum 16x64 seeded with +0.0, NO nfFpContract (FpExactOrder)"
      (mkRowReduceGraph "strict_reduce_poszero_f32_16x64" TF32 AcAdd f64PosZeroBits 16 64 False)
      ParseNotContraction
      PtxExpectStrictReduce
      (TpuExpectRefusal "strict FP reduction forbids stablehlo.reduce tree reordering")

  , MkWorkloadCase
      "w3c_contracted_reduce_add_f32_16x64"
      CatStrictReduce
      "Contracted FP32 row sum 16x64 seeded with +0.0, WITH nfFpContract"
      (mkRowReduceGraph "contracted_reduce_add_f32_16x64" TF32 AcAdd f64PosZeroBits 16 64 True)
      ParseNotContraction
      PtxExpectWarpReduce
      (TpuExpectReduce [16, 64] [16] "f32" "stablehlo.add")

  , MkWorkloadCase
      "w3d_contracted_reduce_max_f32_16x64"
      CatStrictReduce
      "Contracted FP32 row max 16x64 seeded with -inf, WITH nfFpContract"
      (mkRowReduceGraph "contracted_reduce_max_f32_16x64" TF32 AcMax f64NegInfBits 16 64 True)
      ParseNotContraction
      PtxExpectWarpReduce
      (TpuExpectReduce [16, 64] [16] "f32" "stablehlo.maximum")

  , MkWorkloadCase
      "w3e_contracted_reduce_max_bf16_16x64"
      CatStrictReduce
      "Contracted BF16 row max 16x64 seeded with -inf, WITH nfFpContract (checks 16-bit hex literal)"
      (mkRowReduceGraph "contracted_reduce_max_bf16_16x64" TBF16 AcMax f64NegInfBits 16 64 True)
      ParseNotContraction
      PtxExpectWarpReduce
      (TpuExpectReduceOrRefusal [16, 64] [16] "bf16" "stablehlo.maximum"
        "bf16 max reduction (must emit 16-bit 0xFF80 literal if accepted, never 32-bit 0xFF800000)")

    -- (4) Indexed packed input (`AddrRowIndexed` + `ReprPacked4 P4E2M1`)
  , MkWorkloadCase
      "w4a_indexed_packed4_f8scale_16x32x64"
      CatIndexedPacked
      "Row-indexed packed4 E2M1 + ScaleF8E4M3 (g=16) contraction 16x32x64 (nfFpContract)"
      (mkIndexedPacked4Graph "indexed_packed4_f8scale_16x32x64" TF8E4M3 16 32 8)
      (ParseExpectIndexedPacked4 P4E2M1 2)
      PtxExpectScalarOrRefusalNoMma
      (TpuExpectRefusal "indexed packed4 contraction must never lower to dense dot_general")

  , MkWorkloadCase
      "w4b_indexed_packed4_f32scale_16x32x64"
      CatIndexedPacked
      "Row-indexed packed4 E2M1 + ScaleF32 (g=16) contraction 16x32x64 (nfFpContract)"
      (mkIndexedPacked4Graph "indexed_packed4_f32scale_16x32x64" TF32 16 32 8)
      (ParseExpectIndexedPacked4 P4E2M1 2)
      PtxExpectScalarNoMma
      (TpuExpectRefusal "indexed packed4 contraction must never lower to dense dot_general")

    -- (5) Focused ISA & MLIR edge cases (unordered NaN FNe, casts, 64-bit bitops/shifts, f64, bf16/fp8 hex literals)
  , MkWorkloadCase
      "w5a_edge_fne_nan_f32"
      CatIsaEdge
      "Elementwise AluFNe + OpWhere on TF32 (must emit unordered setp.neu.f32, never setp.ne.f32)"
      (mkFNeEdgeGraph "edge_fne_nan_f32" 64)
      ParseNotContraction
      PtxExpectFNeUnordered
      (TpuExpectRefusal "AluFNe + OpWhere elementwise map is outside StableHLO binaryMap subset")

  , MkWorkloadCase
      "w5b_edge_casts_i32_i64_f32_f64"
      CatIsaEdge
      "CastZExt/CastSExt/CastSIToFP/CastUIToFP/CastNumWiden/CastNumNarrow/CastFPToSI/CastTrunc kernel"
      (mkCastsEdgeGraph "edge_casts_i32_i64_f32_f64" 64)
      ParseNotContraction
      PtxExpectScalarNoMma
      (TpuExpectRefusal "multi-cast kernel is outside StableHLO binaryMap subset")

  , MkWorkloadCase
      "w5c_edge_bitops64_popc_clz_shl_shr"
      CatIsaEdge
      "64-bit AluPopcnt/AluClz/AluCtz/AluShlU/AluShrU/AluShrS (checks 32-bit popc/clz dst & shift count)"
      (mkBitops64EdgeGraph "edge_bitops64_popc_clz_shl_shr" 64)
      ParseNotContraction
      PtxExpectScalarNoMma
      (TpuExpectRefusal "64-bit bitops kernel is outside StableHLO binaryMap subset")

  , MkWorkloadCase
      "w5d_edge_strict_reduce_f64_16x64"
      CatIsaEdge
      "Strict FP64 row sum 16x64 seeded with -0.0, NO nfFpContract (checks .f64 §5.2.3 typing + TPU refusal)"
      (mkRowReduceGraph "edge_strict_reduce_f64_16x64" TF64 AcAdd f64NegZeroBits 16 64 False)
      ParseNotContraction
      PtxExpectStrictReduceF64
      (TpuExpectRefusal "strict FP64 reduction forbids stablehlo.reduce reordering and f64 unsupported")

  , MkWorkloadCase
      "w5e_edge_contracted_reduce_min_bf16_16x64"
      CatIsaEdge
      "Contracted BF16 row min 16x64 seeded with +inf (must emit 16-bit 0x7F80 if accepted, never 0x7F800000)"
      (mkRowReduceGraph "edge_contracted_reduce_min_bf16_16x64" TBF16 AcMin f64PosInfBits 16 64 True)
      ParseNotContraction
      PtxExpectWarpReduce
      (TpuExpectReduceOrRefusal [16, 64] [16] "bf16" "stablehlo.minimum"
        "bf16 min reduction (must emit 16-bit 0x7F80 literal if accepted, never 32-bit 0x7F800000)")

  , MkWorkloadCase
      "w5f_edge_contracted_reduce_max_f8e4m3_16x64"
      CatIsaEdge
      "Contracted F8E4M3FN row max 16x64 (f8E4M3FN has NO infinities: must refuse or use <=8-bit finite literal)"
      (mkRowReduceGraph "edge_contracted_reduce_max_f8e4m3_16x64" TF8E4M3 AcMax f64NegInfBits 16 64 True)
      ParseNotContraction
      PtxExpectScalarOrRefusalNoMma
      (TpuExpectReduceOrRefusal [16, 64] [16] "f8E4M3FN" "stablehlo.maximum"
        "f8E4M3FN has no infinity (must never emit 32-bit 0xFF800000 or NaN 0xFF)")
  ]
