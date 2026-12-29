-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| First GPUCC-style compiler column batch over checked `UOp` graphs:
||| immutable aligned `I32` columns spanning BOTH `UOpNode`s and `BlockArg`s with
||| strict per-function spans and `RowEntry (fnId, defId)` ownership,
||| compiler-emitted M2 Max Metal add-zero + use-count kernels built solely via
||| `UOp.Schedule.Apply` checked constructors (zero `MkUOpNode` / `MkFnGraph`),
||| no-write sentinel decoding, type-separated prepared vs physical dispatch
||| receipts, independent mathematical CPU oracle, A5 sole-editor validation
||| hook, and end-to-end N/2N/4N crossover cost accounting.
module UOp.Emit.GpuBatch

import Array as Arr
import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Pipeline
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.Target
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

public export
data DigestKind = PlanDigest | RequestsDigest | BuildDigest

public export
Show DigestKind where
  show PlanDigest     = "plan"
  show RequestsDigest = "requests"
  show BuildDigest    = "build"

||| Typed errors for GPUCC column-batch extraction, receipt checks, decoding,
||| and A5 sole-editor validation (zero `Either String`).
public export
data BatchError
  = BatchRowOverflow Nat
  | BatchLengthMismatch Nat Nat
  | BatchSentinelUncleared Nat
  | BatchInvalidCode Nat Int32
  | BatchRowOutOfRange Nat Nat
  | BatchDuplicateRow Nat
  | BatchDuplicateFn FnId
  | BatchMissingFn FnId
  | BatchWrongFunction FnId FnId
  | BatchCrossFunctionRow Nat FnId
  | BatchForgedRow Nat
  | BatchStaleRevision Bits64 Bits64
  | BatchWrongDevice GpuProfileId GpuProfileId
  | BatchWrongRegistry Bits64 Bits64
  | BatchBadDigest DigestKind
  | BatchRowCountMismatch Nat Nat
  | BatchTransferBytesMismatch Nat Nat Nat Nat
  | BatchInputMismatch Bits64 Bits64
  | BatchMissingDispatch
  | BatchInvalidTimestamps Double Double
  | BatchInvalidProposal UOpId UOpId
  | BatchMissingNode UOpId
  | BatchMissingDef UOpId
  | BatchVerify VerifyError

public export
Show BatchError where
  show (BatchRowOverflow n)        = "column batch row count overflows I32: " ++ show n
  show (BatchLengthMismatch e g)   = "proposal buffer length " ++ show g ++ " /= expected " ++ show e
  show (BatchSentinelUncleared r)  = "output slot " ++ show r ++ " retained no-write sentinel -1"
  show (BatchInvalidCode r c)      = "output slot " ++ show r ++ " holds invalid proposal code " ++ show c
  show (BatchRowOutOfRange r n)    = "row " ++ show r ++ " outside [0, " ++ show n ++ ")"
  show (BatchDuplicateRow r)       = "duplicate proposal for row " ++ show r
  show (BatchDuplicateFn f)        = "duplicate function id " ++ show f ++ " in column batch"
  show (BatchMissingFn f)          = "proposal references missing function id " ++ show f
  show (BatchWrongFunction e g)    = "proposal function id " ++ show g ++ " /= span owner " ++ show e
  show (BatchCrossFunctionRow r f) = "operand row " ++ show r ++ " escapes function " ++ show f ++ " span"
  show (BatchForgedRow r)          = "proposal row " ++ show r ++ " is not a node row within any function span"
  show (BatchStaleRevision e g)    = "stale revision " ++ show g ++ " /= expected " ++ show e
  show (BatchWrongDevice e g)      = "wrong device " ++ show g ++ " /= expected " ++ show e
  show (BatchWrongRegistry e g)    = "wrong device registry id " ++ show g ++ " /= expected " ++ show e
  show (BatchBadDigest k)          = "invalid or mismatched " ++ show k ++ " digest"
  show (BatchRowCountMismatch e g) = "receipt row count " ++ show g ++ " /= expected " ++ show e
  show (BatchTransferBytesMismatch eh gh ed gd) = "transfer bytes mismatch h2d=" ++ show gh ++ "/" ++ show eh ++ " d2h=" ++ show gd ++ "/" ++ show ed
  show (BatchInputMismatch e g)    = "column batch digest mismatch " ++ show g ++ " /= expected " ++ show e
  show BatchMissingDispatch        = "receipt carries zero physical dispatches (prepared code only)"
  show (BatchInvalidTimestamps s e)= "invalid GPU timestamps start=" ++ show s ++ " end=" ++ show e
  show (BatchInvalidProposal u s)  = "A5 rejected add-zero proposal v" ++ show u ++ " -> v" ++ show s
  show (BatchMissingNode u)        = "proposal references missing node v" ++ show u
  show (BatchMissingDef u)         = "proposal references missing surviving def v" ++ show u
  show (BatchVerify e)             = "A5 checked editor verification failed: " ++ show e

public export
noWriteSentinel : Int32
noWriteSentinel = -1

||| Dense function span `[startRow, endRow)` within an immutable `ColumnBatch`:
||| `[startRow, nodeEnd)` are `UOpNode`s; `[nodeEnd, endRow)` are `BlockArg`s.
public export
record FnSpan where
  constructor MkFnSpan
  fnId     : FnId
  startRow : Nat
  nodeEnd  : Nat
  endRow   : Nat

||| Function-qualified identity for one row of a `ColumnBatch`.
||| Carries its owning `FnSpan` directly for O(1) ownership checks.
public export
record RowEntry where
  constructor MkRowEntry
  fnId  : FnId
  defId : UOpId
  span  : FnSpan

||| Immutable aligned dense `Arr.Vector` columns extracted from checked `UOp`
||| graphs. Operand indices are resolved STRICTLY within each function's own
||| `ById` row map (absent operands point at the trailing sentinel row `defCount`).
public export
record ColumnBatch where
  constructor MkColumnBatch
  revisionId : Bits64
  fnSpans    : List FnSpan
  defCount   : Nat
  rowMeta    : Arr.Vector defCount RowEntry
  opTag      : Arr.Vector (S defCount) Int32   -- 1 iff pure non-pinned integer `InstAlu AluAdd`, else 0
  intWidth   : Arr.Vector (S defCount) Int32   -- 8 | 16 | 32 | 64 for `TInt w _`, else 0
  lhsRow     : Arr.Vector (S defCount) Int32   -- per-function dense row of operand 0, or `cast defCount`
  rhsRow     : Arr.Vector (S defCount) Int32   -- per-function dense row of operand 1, or `cast defCount`
  isZeroInt  : Arr.Vector (S defCount) Int32   -- 1 iff `InstConst (CBits w _ raw)` with `maskBits w raw == 0`

vecAt : {n : Nat} -> Nat -> Arr.Vector n a -> Maybe a
vecAt {n} i v = map (Arr.index1 v) (Arr.checkIndex n i)

0 mapLength : (f : a -> b) -> (xs : List a) -> length (map f xs) = length xs
mapLength _ [] = Refl
mapLength f (_ :: xs) = cong S (mapLength f xs)

0 snocLength : (xs : List a) -> (x : a) -> length (xs ++ [x]) = S (length xs)
snocLength [] _ = Refl
snocLength (_ :: xs) x = cong S (snocLength xs x)

vecOfLen : (xs : List a) -> {0 n : Nat} -> (0 eq : length xs = n) -> Arr.Vector n a
vecOfLen xs Refl = Arr.fromList xs

intWidthCode : Ty -> Int32
intWidthCode (TInt W8  _) = 8
intWidthCode (TInt W16 _) = 16
intWidthCode (TInt W32 _) = 32
intWidthCode (TInt W64 _) = 64
intWidthCode _            = 0

isZeroIntConst : UOpNode -> Bool
isZeroIntConst nd = case (nd.ty, nd.instr) of
  (TInt w _, InstConst (CBits cw _ raw)) => w == cw && maskBits w raw == 0
  _                                      => False

isEligibleAdd : KernelChecked -> UOpNode -> Bool
isEligibleAdd kc nd =
  not (kcHasPosition kc nd.nodeId)
  && nd.instr == InstAlu AluAdd
  && intWidthCode nd.ty > 0
  && length nd.src == 2

||| Extract an immutable dense `ColumnBatch` in O(N) with zero prefix copies,
||| using A4's `kcHasPosition` and sparse-safe `ById` row lookup strictly local
||| to each function so identical local `UOpId`s never cross-alias.
export
extractColumnBatch : Bits64 -> List (FnId, KernelChecked) -> Either BatchError ColumnBatch
extractColumnBatch rev items = do
  (spansRev, totalDefs, rowsRev) <- go 0 SS.empty [] [] items
  when (totalDefs >= 2147483647) (Left (BatchRowOverflow totalDefs))
  let rows     = reverse rowsRev
      sentinel : Int32 = cast totalDefs
      fixSent  = \r => fromMaybe sentinel r
      mkCol : (RowTuple -> Int32) -> Int32 -> Arr.Vector (S (length rows)) Int32
      mkCol f sentVal =
        let ys = map (f . snd) rows
        in vecOfLen (ys ++ [sentVal]) (trans (snocLength ys sentVal) (cong S (mapLength (f . snd) rows)))
      metaVec = vecOfLen (map fst rows) (mapLength fst rows)
  Right $ MkColumnBatch rev (reverse spansRev) (length rows) metaVec
    (mkCol (\(t, _, _, _, _) => t) 0)
    (mkCol (\(_, w, _, _, _) => w) 0)
    (mkCol (\(_, _, l, _, _) => fixSent l) sentinel)
    (mkCol (\(_, _, _, r, _) => fixSent r) sentinel)
    (mkCol (\(_, _, _, _, z) => z) 0)
  where
    RowTuple : Type
    RowTuple = (Int32, Int32, Maybe Int32, Maybe Int32, Int32)

    numberNodes : Nat -> List UOpNode -> List (UOpId, Int32) -> (Nat, List (UOpId, Int32))
    numberNodes c [] acc = (c, acc)
    numberNodes c (nd :: ns) acc = numberNodes (S c) ns ((nd.nodeId, cast c) :: acc)

    numberArgs : Nat -> List BlockArg -> List (UOpId, Int32) -> (Nat, List (UOpId, Int32))
    numberArgs c [] acc = (c, acc)
    numberArgs c (a :: as) acc = numberArgs (S c) as ((a.argId, cast c) :: acc)

    encodeFn : Nat -> FnId -> KernelChecked -> List (RowEntry, RowTuple) ->
               (FnSpan, Nat, List (RowEntry, RowTuple))
    encodeFn cursor fid kc rowsAcc =
      let fg            = kcGraph kc
          fnNodes       = fg.nodes
          fnArgs        = concatMap (.args) fg.regions
          (nodeEnd, p1) = numberNodes cursor fnNodes []
          (endRow, p2)  = numberArgs nodeEnd fnArgs p1
          sp            = MkFnSpan fid cursor nodeEnd endRow
          -- Strictly function-local ID -> global dense row map (A4 sparse-safe ById).
          rowOf         = byIdFromPairsWithSize (minus endRow cursor) p2
          pushNode = \acc, n =>
            let lhs = case n.src of (a :: _) => atId a rowOf; [] => Nothing
                rhs = case n.src of (_ :: b :: _) => atId b rowOf; _ => Nothing
                row = ( if isEligibleAdd kc n then the Int32 1 else 0
                      , intWidthCode n.ty, lhs, rhs
                      , if isZeroIntConst n then the Int32 1 else 0 )
            in (MkRowEntry fid n.nodeId sp, row) :: acc
          pushArg  = \acc, a =>
            (MkRowEntry fid a.argId sp, (the Int32 0, intWidthCode a.argTy, Nothing, Nothing, the Int32 0)) :: acc
          withNodes = foldl pushNode rowsAcc fnNodes
          withArgs  = foldl pushArg withNodes fnArgs
      in (sp, endRow, withArgs)

    go : Nat -> SS.SortedSet FnId -> List FnSpan -> List (RowEntry, RowTuple) ->
         List (FnId, KernelChecked) ->
         Either BatchError (List FnSpan, Nat, List (RowEntry, RowTuple))
    go cursor _ spans rowsRev [] = Right (spans, cursor, rowsRev)
    go cursor seen spans rowsRev ((fid, kc) :: rest) = do
      when (SS.contains fid seen) (Left (BatchDuplicateFn fid))
      let (sp, endRow, rowsRev') = encodeFn cursor fid kc rowsRev
      go endRow (SS.insert fid seen) (sp :: spans) rowsRev' rest

||| Dense 1-to-1 add-zero detector kernel built solely via `UOp.Schedule.Apply`
||| checked constructors (zero `MkUOpNode`, zero `MkFnGraph`).
||| Canonical tie-break matches `UOp.Pass.Rewrite.Pure.idr:407`:
|||   rhs zero -> 1 (keep lhsRow), else lhs zero -> 2 (keep rhsRow), else 0.
export
addZeroBatchGraph : (rowCount : Nat) -> FnGraph
addZeroBatchGraph rowCount =
  let arrI = TLArray 1 i32T
  in arrayKernel "gpucc_add_zero_batch" (FixedRows rowCount)
       [(arrI, Borrow), (arrI, Borrow), (arrI, Borrow), (arrI, Borrow), (arrI, Borrow), (arrI, Unique)] $
       \[opTag, intW, lhsR, rhsR, isZ, out], nRows => do
         (r ** ix) <- gridAxis
         let i = ix.counter
         c0 <- int32 0 r
         c1 <- int32 1 r
         c2 <- int32 2 r
         op <- emitLoad i32T r opTag i
         w  <- emitLoad i32T r intW i
         lr <- emitLoad i32T r lhsR i
         rr <- emitLoad i32T r rhsR i
         lr64 <- emitCast CastSExt i64T r lr
         rr64 <- emitCast CastSExt i64T r rr
         lz <- emitLoad i32T r isZ lr64
         rz <- emitLoad i32T r isZ rr64
         lw <- emitLoad i32T r intW lr64
         rw <- emitLoad i32T r intW rr64
         opOk <- emitAlu AluEq TBool r [op, c1.ref]
         rzOk <- emitAlu AluEq TBool r [rz, c1.ref]
         rwOk <- emitAlu AluEq TBool r [rw, w]
         lzOk <- emitAlu AluEq TBool r [lz, c1.ref]
         lwOk <- emitAlu AluEq TBool r [lw, w]
         rPair  <- emitBoolAnd r rzOk rwOk
         rMatch <- emitBoolAnd r opOk rPair
         lPair  <- emitBoolAnd r lzOk lwOk
         lMatch <- emitBoolAnd r opOk lPair
         lSel <- emitWhere i32T r lMatch c2.ref c0.ref
         code <- emitWhere i32T r rMatch c1.ref lSel
         st   <- emitStore r out i code
         globalRange rootId r nRows ix [op, w, lr, rr, lz, rz, lw, rw, st] []

||| Second-step resident growth kernel built solely via `UOp.Schedule.Apply`
||| checked constructors (zero `MkUOpNode`, zero `MkFnGraph`).
export
useCountBatchGraph : (rowCount : Nat) -> FnGraph
useCountBatchGraph rowCount =
  let arrI = TLArray 1 i32T
  in arrayKernel "gpucc_operand_arity_batch" (FixedRows rowCount)
       [(arrI, Borrow), (arrI, Borrow), (arrI, Unique)] $
       \[lhsR, rhsR, out], nRows => do
         (r ** ix) <- gridAxis
         let i = ix.counter
         lim <- int32 (cast rowCount) r
         c1  <- int32 1 r
         c0  <- int32 0 r
         lr  <- emitLoad i32T r lhsR i
         rr  <- emitLoad i32T r rhsR i
         lOk <- emitAlu AluSLt TBool r [lr, lim.ref]
         rOk <- emitAlu AluSLt TBool r [rr, lim.ref]
         lBit <- emitWhere i32T r lOk c1.ref c0.ref
         rBit <- emitWhere i32T r rOk c1.ref c0.ref
         arity <- emitAlu AluAdd i32T r [lBit, rBit]
         st <- emitStore r out i arity
         globalRange rootId r nRows ix [lr, rr, st] []

mix64 : Bits64 -> Bits64 -> Bits64
mix64 h v = (xor h v) * 0x100000001b3

||| Deterministic 64-bit FNV-1a fingerprint binding a `ColumnBatch`'s exact
||| revision, function spans, row metadata, and aligned column contents.
export
columnBatchDigest : ColumnBatch -> Bits64
columnBatchDigest b =
  let h0 = mix64 (mix64 0xcbf29ce484222325 b.revisionId) (cast b.defCount)
      h1 = foldl (\h, sp => mix64 (mix64 (mix64 (mix64 h (cast sp.fnId.ordinal)) (cast sp.startRow)) (cast sp.nodeEnd)) (cast sp.endRow)) h0 b.fnSpans
      h2 = Arr.foldlArray (\h, rm => mix64 (mix64 h (cast rm.fnId.ordinal)) (cast rm.defId.ordinal)) h1 b.rowMeta
      hCol : Bits64 -> Arr.Vector (S b.defCount) Int32 -> Bits64
      hCol h0c col = Arr.foldlArray (\h, v => mix64 h (cast {to = Bits64} (cast {to = Integer} v))) (mix64 h0c 0x9e3779b97f4a7c15) col
  in hCol (hCol (hCol (hCol (hCol h2 b.opTag) b.intWidth) b.lhsRow) b.rhsRow) b.isZeroInt

isHex64 : String -> Bool
isHex64 s =
  let cs = unpack s
      isHex = \c => (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
  in length cs == 64 && all isHex cs

||| Receipt for prepared code (`MetalSession::prepare()`). Cannot be converted
||| into a `PhysicalDispatchReceipt` because `dispatches == 0`.
public export
record PreparedCodeReceipt where
  constructor MkPreparedCodeReceipt
  revisionId     : Bits64
  deviceTarget   : GpuProfileId
  registryId     : Bits64
  planDigest     : String
  requestsDigest : String
  buildDigest    : String
  batchDigest    : Bits64

||| Expected physical job descriptor binding a receipt to one exact batch,
||| device, registry, digests, row count, transfer sizes, and input fingerprint.
public export
record ExpectedDispatchJob where
  constructor MkExpectedDispatchJob
  revisionId     : Bits64
  deviceTarget   : GpuProfileId
  registryId     : Bits64
  planDigest     : String
  requestsDigest : String
  buildDigest    : String
  rowCount       : Nat
  h2dBytes       : Nat
  d2hBytes       : Nat
  batchDigest    : Bits64

export expectedAddZeroH2dBytes : Nat -> Nat
expectedAddZeroH2dBytes rows = 5 * (S rows) * 4

export expectedAddZeroD2hBytes : Nat -> Nat
expectedAddZeroD2hBytes rows = rows * 4

export
expectedAddZeroJob :
  (dev : GpuProfileId) -> (registryId : Bits64) ->
  (planDigest, requestsDigest, buildDigest : String) ->
  (batch : ColumnBatch) -> ExpectedDispatchJob
expectedAddZeroJob dev reg planDig reqDig bldDig batch =
  MkExpectedDispatchJob batch.revisionId dev reg planDig reqDig bldDig
    batch.defCount (expectedAddZeroH2dBytes batch.defCount)
    (expectedAddZeroD2hBytes batch.defCount) (columnBatchDigest batch)

||| Authenticated receipt for a completed physical GPU dispatch (`MetalSession::execute()`).
public export
record PhysicalDispatchReceipt where
  constructor MkPhysicalDispatchReceipt
  revisionId      : Bits64
  deviceTarget    : GpuProfileId
  registryId      : Bits64
  planDigest      : String
  requestsDigest  : String
  buildDigest     : String
  dispatchOrdinal : Nat
  gpuStartSec     : Double
  gpuEndSec       : Double
  h2dBytes        : Nat
  d2hBytes        : Nat
  rowCount        : Nat
  batchDigest     : Bits64
  sentinelCleared : Bool

export
verifyDispatchReceipt : ExpectedDispatchJob -> ColumnBatch ->
                        PhysicalDispatchReceipt -> Either BatchError ()
verifyDispatchReceipt job batch r = do
  when (batch.revisionId /= job.revisionId) (Left (BatchStaleRevision job.revisionId batch.revisionId))
  when (r.revisionId /= job.revisionId) (Left (BatchStaleRevision job.revisionId r.revisionId))
  when (r.deviceTarget /= job.deviceTarget) (Left (BatchWrongDevice job.deviceTarget r.deviceTarget))
  when (job.registryId == 0 || r.registryId /= job.registryId) (Left (BatchWrongRegistry job.registryId r.registryId))
  when (not (isHex64 job.planDigest) || r.planDigest /= job.planDigest) (Left (BatchBadDigest PlanDigest))
  when (not (isHex64 job.requestsDigest) || r.requestsDigest /= job.requestsDigest) (Left (BatchBadDigest RequestsDigest))
  when (not (isHex64 job.buildDigest) || r.buildDigest /= job.buildDigest) (Left (BatchBadDigest BuildDigest))
  when (batch.defCount /= job.rowCount) (Left (BatchRowCountMismatch job.rowCount batch.defCount))
  when (r.rowCount /= job.rowCount) (Left (BatchRowCountMismatch job.rowCount r.rowCount))
  when (r.h2dBytes /= job.h2dBytes || r.d2hBytes /= job.d2hBytes)
       (Left (BatchTransferBytesMismatch job.h2dBytes r.h2dBytes job.d2hBytes r.d2hBytes))
  let actualDig = columnBatchDigest batch
  when (job.batchDigest /= actualDig) (Left (BatchInputMismatch job.batchDigest actualDig))
  when (r.batchDigest /= actualDig) (Left (BatchInputMismatch actualDig r.batchDigest))
  when (r.dispatchOrdinal == 0) (Left BatchMissingDispatch)
  when (not (r.gpuStartSec > 0.0 && r.gpuEndSec > r.gpuStartSec))
       (Left (BatchInvalidTimestamps r.gpuStartSec r.gpuEndSec))
  when (not r.sentinelCleared) (Left (BatchSentinelUncleared 0))
  Right ()

||| One function-qualified candidate rewrite from the GPU batch or CPU oracle.
public export
record AddZeroProposal where
  constructor MkAddZeroProposal
  revisionId       : Bits64
  fnId             : FnId
  row              : Nat
  nodeId           : UOpId
  survivingOperand : UOpId
  candidateBits    : Bits32  -- 1 = rhs-zero (keep lhs), 2 = lhs-zero (keep rhs)

public export
Eq AddZeroProposal where
  a == b = a.revisionId == b.revisionId && a.fnId == b.fnId && a.row == b.row
        && a.nodeId == b.nodeId && a.survivingOperand == b.survivingOperand
        && a.candidateBits == b.candidateBits

public export
Show AddZeroProposal where
  show p = "AddZero(rev=" ++ show p.revisionId ++ ", fn=" ++ show p.fnId ++ ", row=" ++ show p.row
        ++ ", v" ++ show p.nodeId ++ " -> v" ++ show p.survivingOperand
        ++ ", code=" ++ show p.candidateBits ++ ")"

||| Decode dense GPU output slots in O(N) via O(1) `Arr.Vector` lookups and
||| embedded per-row `FnSpan`. Rejects length mismatch, uncleared sentinel `-1`,
||| invalid codes, BlockArg/out-of-span rows, and cross-function operand refs.
export
decodeProposals : ColumnBatch -> List Int32 -> Either BatchError (List AddZeroProposal)
decodeProposals batch raw = do
  when (length raw /= batch.defCount) (Left (BatchLengthMismatch batch.defCount (length raw)))
  go 0 raw []
  where
    go : Nat -> List Int32 -> List AddZeroProposal -> Either BatchError (List AddZeroProposal)
    go _ [] acc = Right (reverse acc)
    go r (c :: cs) acc
      | c == noWriteSentinel = Left (BatchSentinelUncleared r)
      | c == 0               = go (S r) cs acc
      | c == 1 || c == 2     = do
          Just (MkRowEntry rowFn nid sp) <- pure (vecAt r batch.rowMeta) | Nothing => Left (BatchForgedRow r)
          when (r < sp.startRow || r >= sp.nodeEnd) (Left (BatchForgedRow r))
          when (rowFn /= sp.fnId) (Left (BatchWrongFunction sp.fnId rowFn))
          let col = if c == 1 then batch.lhsRow else batch.rhsRow
          Just sRow <- pure (vecAt r col) | Nothing => Left (BatchRowOutOfRange r batch.defCount)
          when (sRow < 0) (Left (BatchRowOutOfRange r batch.defCount))
          let sIdx : Nat = cast sRow
          when (sIdx < sp.startRow || sIdx >= sp.endRow) (Left (BatchCrossFunctionRow sIdx sp.fnId))
          Just (MkRowEntry sFn sid _) <- pure (vecAt sIdx batch.rowMeta)
            | Nothing => Left (BatchRowOutOfRange sIdx batch.defCount)
          when (sFn /= sp.fnId) (Left (BatchWrongFunction sp.fnId sFn))
          go (S r) cs (MkAddZeroProposal batch.revisionId sp.fnId r nid sid (cast c) :: acc)
      | otherwise            = Left (BatchInvalidCode r c)

||| Independent pure mathematical CPU reference oracle over the exact same
||| dense `Arr.Vector` algebra and per-function span boundaries (structurally total O(N)).
export
referenceAddZeroBatch : ColumnBatch -> List AddZeroProposal
referenceAddZeroBatch batch = go 0 batch.defCount []
  where
    inSpan : FnSpan -> Nat -> Bool
    inSpan sp i = i >= sp.startRow && i < sp.endRow

    go : Nat -> Nat -> List AddZeroProposal -> List AddZeroProposal
    go _ Z acc = reverse acc
    go r (S left) acc =
      let next = fromMaybe acc $ do
            MkRowEntry rmFn rmDef sp <- vecAt r batch.rowMeta
            guard (r >= sp.startRow && r < sp.nodeEnd && rmFn == sp.fnId)
            op <- vecAt r batch.opTag
            w  <- vecAt r batch.intWidth
            guard (op == 1 && w > 0)
            lRaw <- vecAt r batch.lhsRow
            rRaw <- vecAt r batch.rhsRow
            guard (lRaw >= 0 && rRaw >= 0)
            let lr : Nat = cast lRaw
                rr : Nat = cast rRaw
                trySide = \cand, surv, code => do
                  guard (inSpan sp cand && inSpan sp surv)
                  cz <- vecAt cand batch.isZeroInt
                  cw <- vecAt cand batch.intWidth
                  guard (cz == 1 && cw == w)
                  MkRowEntry sFn sDef _ <- vecAt surv batch.rowMeta
                  guard (sFn == sp.fnId)
                  pure (MkAddZeroProposal batch.revisionId sp.fnId r rmDef sDef code :: acc)
            trySide rr lr 1 <|> trySide lr rr 2
      in go (S r) left next

public export
record ProposalDiff where
  constructor MkProposalDiff
  falsePositives : List AddZeroProposal
  omissions      : List AddZeroProposal

export
compareProposals : (gpu, oracle : List AddZeroProposal) -> ProposalDiff
compareProposals gpu oracle =
  MkProposalDiff (filter (\x => not (elem x oracle)) gpu)
                 (filter (\x => not (elem x gpu)) oracle)

||| A5 sole-editor validation hook: verifies full `ExpectedDispatchJob` receipt
||| binding (revision, device, registry, 64-hex digests, row count, transfer
||| bytes, input fingerprint, dispatch ordinal, timestamps, sentinel), row
||| uniqueness, O(1) `Arr.Vector` span & `rowMeta` ownership, canonical
||| `candidateBits` (`1` rhs-zero -> lhs, `2` lhs-zero -> rhs), and independently
||| re-checks each `(fnId, nodeId, survivingOperand)` directly against A4's sealed
||| `CheckedBody` (`KernelChecked`). Never mutates IR.
export
validateProposalsForEditor :
  List (FnId, KernelChecked) -> ExpectedDispatchJob ->
  PhysicalDispatchReceipt -> ColumnBatch -> List AddZeroProposal ->
  Either BatchError (List (FnId, UOpId, UOpId))
validateProposalsForEditor bodies job receipt batch props = do
  verifyDispatchReceipt job batch receipt
  let bodyMap = byIdFromPairsWithSize (length bodies) bodies
  go bodyMap SS.empty props []
  where
    go : ById FnId KernelChecked -> SS.SortedSet Nat -> List AddZeroProposal ->
         List (FnId, UOpId, UOpId) -> Either BatchError (List (FnId, UOpId, UOpId))
    go _ _ [] σ@_ = Right (reverse σ)
    go bodyMap seen (p :: ps) σ@_ = do
      when (p.revisionId /= job.revisionId) (Left (BatchStaleRevision job.revisionId p.revisionId))
      when (SS.contains p.row seen) (Left (BatchDuplicateRow p.row))
      Just (MkRowEntry rmFn rmId sp) <- pure (vecAt p.row batch.rowMeta) | Nothing => Left (BatchForgedRow p.row)
      when (sp.fnId /= p.fnId) (Left (BatchWrongFunction sp.fnId p.fnId))
      when (p.row < sp.startRow || p.row >= sp.nodeEnd || rmFn /= p.fnId || rmId /= p.nodeId)
           (Left (BatchForgedRow p.row))
      Just kc <- pure (atId p.fnId bodyMap) | Nothing => Left (BatchMissingFn p.fnId)
      Just nd <- pure (kcNode kc p.nodeId) | Nothing => Left (BatchMissingNode p.nodeId)
      when (kcHasPosition kc p.nodeId) (Left (BatchInvalidProposal p.nodeId p.survivingOperand))
      let (InstAlu AluAdd, TInt w _, [a, b]) = (nd.instr, nd.ty, nd.src)
            | _ => Left (BatchInvalidProposal p.nodeId p.survivingOperand)
      let zeroNode : UOpId -> Bool
          zeroNode u = case kcNode kc u of
            Just z => case (z.ty, z.instr) of
              (TInt zw _, InstConst (CBits cw _ raw)) => zw == w && cw == w && maskBits w raw == 0
              _                                       => False
            Nothing => False
      let expected = if zeroNode b then Just (the Bits32 1, a)
                     else if zeroNode a then Just (the Bits32 2, b)
                     else Nothing
      unless (expected == Just (p.candidateBits, p.survivingOperand) && isJust (kcDef kc p.survivingOperand))
             (Left (BatchInvalidProposal p.nodeId p.survivingOperand))
      go bodyMap (SS.insert p.row seen) ps ((p.fnId, p.nodeId, p.survivingOperand) :: σ)

-- Chase transitive add-zero chains within one function's substitution σ
-- structurally bounded by the function's node list (zero fuel).
resolveSubst : List UOpNode -> SM.SortedMap UOpId UOpId -> UOpId -> UOpId
resolveSubst [] _ u = u
resolveSubst (_ :: rest) σ@_ u = case SM.lookup u σ of
  Nothing => u
  Just v  => if v == u then u else resolveSubst rest σ v

export
extractLinkedColumnBatch :
  {0 imports : RustRegistry} -> {0 m : UIRModule} ->
  Bits64 -> LinkedProof PhPostArrays imports m -> Either BatchError ColumnBatch
extractLinkedColumnBatch rev lp =
  extractColumnBatch rev (map (\cb => ((checkedGraph cb).fnId, MkKernelChecked cb)) (linkedBodies lp))

||| Route validated GPU add-zero proposals through A5's single checked editor
||| (`UOp.Pass.Body.editCheckedBodies`) and `checkRevision`, preserving untouched
||| functions, target distinction, exact `FnId` identity, and full physical
||| dispatch receipt verification (zero synthetic device pass).
export
applyValidatedAddZero :
  {0 imports : RustRegistry} -> (m : UIRModule) ->
  (lp : LinkedProof PhPostArrays imports m) ->
  ExpectedDispatchJob -> PhysicalDispatchReceipt -> ColumnBatch -> List AddZeroProposal ->
  Either BatchError (out : UIRModule ** LinkedProof PhPostArrays imports out)
applyValidatedAddZero m lp job receipt batch props = do
  let bodies = map (\cb => ((checkedGraph cb).fnId, MkKernelChecked cb)) (linkedBodies lp)
  validated <- validateProposalsForEditor bodies job receipt batch props
  let fnSubst = foldl (\acc, (fid, fromId, toId) =>
        let prev = fromMaybe SM.empty (SM.lookup fid acc)
        in SM.insert fid (SM.insert fromId toId prev) acc) SM.empty validated
      visit : (cb : CheckedBody PhPostArrays (linkedDeclarations lp)) ->
              Either VerifyError (BodyAction (\_ => ()) (checkedGraph cb))
      visit cb =
        let fg = checkedGraph cb
        in case SM.lookup fg.fnId fnSubst of
             Nothing => Right (Preserve ())
             Just σ@_ =>
               let repl   = resolveSubst fg.nodes σ
                   kept   = filter (\nd => isNothing (SM.lookup nd.nodeId σ)) fg.nodes
                   nodes' = map (\nd => withNodeSrc nd (remapSrc repl nd.src)) kept
                   g      = { nodes := nodes' } fg
               in case sameSignatureDec g fg of
                    Yes ok => Right (Recheck g ok)
                    No _   => Left (ErrInFunction fg.fnName (ErrBadRootRegion g.root))
      editRes : Either VerifyError (BodyRevision (\_ => ()) m.fns)
      editRes = runST $ \_ => editCheckedBodies lp (\cb => pure (visit cb))
  rev <- mapFst BatchVerify editRes
  lp' <- mapFst BatchVerify (checkRevision PhPostArrays imports m lp rev)
  Right (revisedModule m rev ** lp')

||| End-to-end M2 Max crossover accounting separating cold compile from resident
||| amortized dispatch across N / 2N / 4N scaled batches.
public export
record CrossoverSample where
  constructor MkCrossoverSample
  rowCount         : Nat
  coldCompile      : Bool
  extractUs        : Double
  h2dUs            : Double
  compileOrCacheUs : Double
  dispatchUs       : Double
  gpuUs            : Double
  d2hUs            : Double
  decodeValidateUs : Double
  cpuOracleUs      : Double

export
totalGpuWallUs : CrossoverSample -> Double
totalGpuWallUs s =
  s.extractUs + s.h2dUs + s.compileOrCacheUs + s.dispatchUs + s.gpuUs + s.d2hUs + s.decodeValidateUs

export
gpuBeatsCpu : CrossoverSample -> Bool
gpuBeatsCpu s = totalGpuWallUs s < s.cpuOracleUs
