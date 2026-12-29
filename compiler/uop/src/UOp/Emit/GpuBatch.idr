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

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.Target
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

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
  | BatchMissingDispatch
  | BatchInvalidTimestamps Double Double
  | BatchInvalidProposal UOpId UOpId
  | BatchMissingNode UOpId
  | BatchMissingDef UOpId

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
  show BatchMissingDispatch        = "receipt carries zero physical dispatches (prepared code only)"
  show (BatchInvalidTimestamps s e)= "invalid GPU timestamps start=" ++ show s ++ " end=" ++ show e
  show (BatchInvalidProposal u s)  = "A5 rejected add-zero proposal v" ++ show u ++ " -> v" ++ show s
  show (BatchMissingNode u)        = "proposal references missing node v" ++ show u
  show (BatchMissingDef u)         = "proposal references missing surviving def v" ++ show u

public export
noWriteSentinel : Int32
noWriteSentinel = -1

||| Function-qualified identity for one row of a `ColumnBatch`.
||| Prevents local `UOpId` collisions across distinct functions in one batch.
public export
record RowEntry where
  constructor MkRowEntry
  fnId  : FnId
  defId : UOpId

||| Dense function span `[startRow, endRow)` within an immutable `ColumnBatch`:
||| `[startRow, nodeEnd)` are `UOpNode`s; `[nodeEnd, endRow)` are `BlockArg`s.
public export
record FnSpan where
  constructor MkFnSpan
  fnId     : FnId
  startRow : Nat
  nodeEnd  : Nat
  endRow   : Nat

spanForRow : List FnSpan -> Nat -> Maybe FnSpan
spanForRow [] _ = Nothing
spanForRow (sp :: rest) r =
  if r >= sp.startRow && r < sp.endRow then Just sp else spanForRow rest r

||| Immutable aligned `I32` columns extracted from checked `UOp` graphs.
||| Operand indices are resolved STRICTLY within each function's own `rowOf` map
||| (absent operands point at the trailing sentinel row `defCount`).
public export
record ColumnBatch where
  constructor MkColumnBatch
  revisionId : Bits64
  fnSpans    : List FnSpan
  defCount   : Nat
  rowMeta    : List RowEntry
  opTag      : List Int32   -- 1 iff pure non-pinned integer `InstAlu AluAdd`, else 0
  intWidth   : List Int32   -- 8 | 16 | 32 | 64 for `TInt w _`, else 0
  lhsRow     : List Int32   -- per-function dense row of operand 0, or `cast defCount`
  rhsRow     : List Int32   -- per-function dense row of operand 1, or `cast defCount`
  isZeroInt  : List Int32   -- 1 iff `InstConst (CBits w _ raw)` with `maskBits w raw == 0`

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

isEligibleAdd : SS.SortedSet UOpId -> UOpNode -> Bool
isEligibleAdd pinned nd =
  not (SS.contains nd.nodeId pinned)
  && nd.instr == InstAlu AluAdd
  && intWidthCode nd.ty > 0
  && length nd.src == 2

||| Extract an immutable `ColumnBatch` from checked `(FnId, KernelChecked)` pairs.
||| Rejects duplicate `FnId`s and keeps `rowOf` strictly local to each function so
||| two functions sharing local `UOpId`s can never cross-alias operand rows.
export
extractColumnBatch : Bits64 -> List (FnId, KernelChecked) -> Either BatchError ColumnBatch
extractColumnBatch rev items = do
  (spansRev, totalDefs, metaAcc, rawCols) <- go 0 SS.empty [] [] [] items
  when (totalDefs >= 2147483647) (Left (BatchRowOverflow totalDefs))
  let sentinel : Int32 = cast totalDefs
      fixSent  = \r => fromMaybe sentinel r
      allCols  = map (\(t, w, l, r, z) => (t, w, fixSent l, fixSent r, z)) rawCols
                 ++ [(the Int32 0, the Int32 0, sentinel, sentinel, the Int32 0)]
  Right $ MkColumnBatch rev (reverse spansRev) totalDefs metaAcc
    (map (\(t, _, _, _, _) => t) allCols)
    (map (\(_, w, _, _, _) => w) allCols)
    (map (\(_, _, l, _, _) => l) allCols)
    (map (\(_, _, _, r, _) => r) allCols)
    (map (\(_, _, _, _, z) => z) allCols)
  where
    RowTuple : Type
    RowTuple = (Int32, Int32, Maybe Int32, Maybe Int32, Int32)

    encodeFn : Nat -> FnId -> KernelChecked -> (FnSpan, Nat, List RowEntry, List RowTuple)
    encodeFn cursor fid kc =
      let fg      = kcGraph kc
          pinned  = foldl (\s, r => foldl (flip SS.insert) s r.stmts) SS.empty fg.regions
          fnNodes = fg.nodes
          fnArgs  = concatMap (.args) fg.regions
          nodeEnd = cursor + length fnNodes
          endRow  = nodeEnd + length fnArgs
          sp      = MkFnSpan fid cursor nodeEnd endRow
          fnIds   = map (.nodeId) fnNodes ++ map (.argId) fnArgs
          meta    = map (MkRowEntry fid) fnIds
          -- Strictly function-local ID -> global dense row map.
          rowOf   = foldl (\m, (i, u) => SM.insert u (cast {to = Int32} i) m)
                          SM.empty (zip [cursor..endRow] fnIds)
          encNode = \n =>
            let lhs = case n.src of (a :: _) => SM.lookup a rowOf; [] => Nothing
                rhs = case n.src of (_ :: b :: _) => SM.lookup b rowOf; _ => Nothing
            in ( if isEligibleAdd pinned n then the Int32 1 else 0
               , intWidthCode n.ty, lhs, rhs
               , if isZeroIntConst n then the Int32 1 else 0 )
          encArg  = \a => (the Int32 0, intWidthCode a.argTy, Nothing, Nothing, the Int32 0)
      in (sp, endRow, meta, map encNode fnNodes ++ map encArg fnArgs)

    go : Nat -> SS.SortedSet FnId -> List FnSpan -> List RowEntry -> List RowTuple ->
         List (FnId, KernelChecked) ->
         Either BatchError (List FnSpan, Nat, List RowEntry, List RowTuple)
    go cursor _ spans meta cols [] = Right (spans, cursor, meta, cols)
    go cursor seen spans meta cols ((fid, kc) :: rest) = do
      when (SS.contains fid seen) (Left (BatchDuplicateFn fid))
      let (sp, endRow, fMeta, fCols) = encodeFn cursor fid kc
      go endRow (SS.insert fid seen) (sp :: spans) (meta ++ fMeta) (cols ++ fCols) rest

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
  sentinelCleared : Bool

export
verifyDispatchReceipt : (expectedRev : Bits64) -> (expectedDev : GpuProfileId) ->
                        PhysicalDispatchReceipt -> Either BatchError ()
verifyDispatchReceipt expRev expDev r = do
  when (r.revisionId /= expRev) (Left (BatchStaleRevision expRev r.revisionId))
  when (r.deviceTarget /= expDev) (Left (BatchWrongDevice expDev r.deviceTarget))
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

elemAtNat : Nat -> List a -> Maybe a
elemAtNat _ []            = Nothing
elemAtNat Z (x :: _)      = Just x
elemAtNat (S k) (_ :: xs) = elemAtNat k xs

||| Decode dense GPU output slots into function-qualified `AddZeroProposal`s.
||| Rejects length mismatch, uncleared `noWriteSentinel` (`-1`), invalid codes,
||| BlockArg/out-of-span rows, and any cross-function operand reference.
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
          Just sp <- pure (spanForRow batch.fnSpans r) | Nothing => Left (BatchForgedRow r)
          when (r >= sp.nodeEnd) (Left (BatchForgedRow r))
          Just (MkRowEntry rowFn nid) <- pure (elemAtNat r batch.rowMeta)
            | Nothing => Left (BatchRowOutOfRange r batch.defCount)
          when (rowFn /= sp.fnId) (Left (BatchWrongFunction sp.fnId rowFn))
          let col = if c == 1 then batch.lhsRow else batch.rhsRow
          Just sRow <- pure (elemAtNat r col) | Nothing => Left (BatchRowOutOfRange r batch.defCount)
          when (sRow < 0) (Left (BatchRowOutOfRange r batch.defCount))
          let sIdx : Nat = cast sRow
          when (sIdx < sp.startRow || sIdx >= sp.endRow) (Left (BatchCrossFunctionRow sIdx sp.fnId))
          Just (MkRowEntry sFn sid) <- pure (elemAtNat sIdx batch.rowMeta)
            | Nothing => Left (BatchRowOutOfRange sIdx batch.defCount)
          when (sFn /= sp.fnId) (Left (BatchWrongFunction sp.fnId sFn))
          go (S r) cs (MkAddZeroProposal batch.revisionId sp.fnId r nid sid (cast c) :: acc)
      | otherwise            = Left (BatchInvalidCode r c)

||| Independent pure mathematical CPU reference oracle over the exact same
||| `ColumnBatch` algebra and per-function span boundaries.
export
referenceAddZeroBatch : ColumnBatch -> List AddZeroProposal
referenceAddZeroBatch batch = go 0 []
  where
    inSpan : FnSpan -> Nat -> Bool
    inSpan sp i = i >= sp.startRow && i < sp.endRow

    go : Nat -> List AddZeroProposal -> List AddZeroProposal
    go r acc =
      if r >= batch.defCount then reverse acc
      else
        let next = fromMaybe acc $ do
              sp <- spanForRow batch.fnSpans r
              guard (r < sp.nodeEnd)
              op <- elemAtNat r batch.opTag
              w  <- elemAtNat r batch.intWidth
              guard (op == 1 && w > 0)
              lRaw <- elemAtNat r batch.lhsRow
              rRaw <- elemAtNat r batch.rhsRow
              guard (lRaw >= 0 && rRaw >= 0)
              let lr : Nat = cast lRaw
                  rr : Nat = cast rRaw
              rm <- elemAtNat r batch.rowMeta
              guard (rm.fnId == sp.fnId)
              let trySide = \cand, surv, code => do
                    guard (inSpan sp cand && inSpan sp surv)
                    cz <- elemAtNat cand batch.isZeroInt
                    cw <- elemAtNat cand batch.intWidth
                    guard (cz == 1 && cw == w)
                    sm <- elemAtNat surv batch.rowMeta
                    guard (sm.fnId == sp.fnId)
                    pure (MkAddZeroProposal batch.revisionId sp.fnId r rm.defId sm.defId code :: acc)
              trySide rr lr 1 <|> trySide lr rr 2
        in go (S r) next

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

||| A5 sole-editor validation hook: verifies dispatch receipt, revision pin,
||| row uniqueness, function span & `rowMeta` ownership, exact canonical
||| `candidateBits` (`1` rhs-zero -> lhs, `2` lhs-zero -> rhs), and independently
||| re-checks each `(fnId, nodeId, survivingOperand)` directly against A4's sealed
||| `CheckedBody` (`KernelChecked`). Never mutates IR.
export
validateProposalsForEditor :
  List (FnId, KernelChecked) -> (expectedRev : Bits64) -> (expectedDev : GpuProfileId) ->
  PhysicalDispatchReceipt -> ColumnBatch -> List AddZeroProposal ->
  Either BatchError (List (FnId, UOpId, UOpId))
validateProposalsForEditor bodies expRev expDev receipt batch props = do
  verifyDispatchReceipt expRev expDev receipt
  when (batch.revisionId /= expRev) (Left (BatchStaleRevision expRev batch.revisionId))
  let bodyMap = foldl (\m, (f, k) => SM.insert f k m) SM.empty bodies
  go bodyMap SS.empty props []
  where
    go : SM.SortedMap FnId KernelChecked -> SS.SortedSet Nat -> List AddZeroProposal ->
         List (FnId, UOpId, UOpId) -> Either BatchError (List (FnId, UOpId, UOpId))
    go _ _ [] acc = Right (reverse acc)
    go bodyMap seen (p :: ps) acc = do
      when (p.revisionId /= expRev) (Left (BatchStaleRevision expRev p.revisionId))
      when (SS.contains p.row seen) (Left (BatchDuplicateRow p.row))
      Just sp <- pure (spanForRow batch.fnSpans p.row) | Nothing => Left (BatchForgedRow p.row)
      when (p.row >= sp.nodeEnd) (Left (BatchForgedRow p.row))
      when (sp.fnId /= p.fnId) (Left (BatchWrongFunction sp.fnId p.fnId))
      Just (MkRowEntry rmFn rmId) <- pure (elemAtNat p.row batch.rowMeta)
        | Nothing => Left (BatchRowOutOfRange p.row batch.defCount)
      when (rmFn /= p.fnId || rmId /= p.nodeId) (Left (BatchForgedRow p.row))
      Just kc <- pure (SM.lookup p.fnId bodyMap) | Nothing => Left (BatchMissingFn p.fnId)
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
      go bodyMap (SS.insert p.row seen) ps ((p.fnId, p.nodeId, p.survivingOperand) :: acc)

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
