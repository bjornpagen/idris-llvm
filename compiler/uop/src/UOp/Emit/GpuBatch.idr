-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| First GPUCC-style compiler column batch over checked `UOp` graphs:
||| immutable aligned `I32` columns spanning BOTH `BlockArg`s and `UOpNode`s,
||| compiler-emitted M2 Max Metal add-zero + use-count growth kernels,
||| no-write sentinel decoding, type-separated prepared vs physical dispatch
||| receipts, independent mathematical CPU oracle, A5 sole-editor validation
||| hook, and end-to-end N/2N/4N crossover cost accounting.
module UOp.Emit.GpuBatch

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Arena
import UOp.Bits
import UOp.Op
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
  show (BatchStaleRevision e g)    = "stale revision " ++ show g ++ " /= expected " ++ show e
  show (BatchWrongDevice e g)      = "wrong device " ++ show g ++ " /= expected " ++ show e
  show BatchMissingDispatch        = "receipt carries zero physical dispatches (prepared code only)"
  show (BatchInvalidTimestamps s e)= "invalid GPU timestamps start=" ++ show s ++ " end=" ++ show e
  show (BatchInvalidProposal u s)  = "A5 rejected add-zero proposal v" ++ show u ++ " -> v" ++ show s
  show (BatchMissingNode u)        = "proposal references missing node v" ++ show u
  show (BatchMissingDef u)         = "proposal references missing surviving def v" ++ show u

||| Sentinel written to every output slot before physical GPU dispatch.
||| Any slot retaining `-1` after GPU completion proves a skipped write.
public export
noWriteSentinel : Int32
noWriteSentinel = -1

||| Dense function span `[startRow, endRow)` within an immutable `ColumnBatch`.
public export
record FnSpan where
  constructor MkFnSpan
  fnId     : FnId
  startRow : Nat
  nodeEnd  : Nat
  endRow   : Nat

||| Immutable aligned `I32` columns extracted from checked `UOp` graphs.
||| Rows `0 .. defCount - 1` index BOTH `UOpNode`s (`[startRow, nodeEnd)`) and
||| `BlockArg`s (`[nodeEnd, endRow)`), preventing `BlockArg` collisions (as in
||| `pull2x2Before`) and avoiding GPUP `I64` read-only `IndexLaw` rejections.
||| Absent operands point at the trailing sentinel row `defCount`.
public export
record ColumnBatch where
  constructor MkColumnBatch
  revisionId : Bits64
  fnSpans    : List FnSpan
  defCount   : Nat
  rowToId    : List UOpId
  opTag      : List Int32   -- 1 iff pure non-pinned integer `InstAlu AluAdd`, else 0
  intWidth   : List Int32   -- 8 | 16 | 32 | 64 for `TInt w _`, else 0
  lhsRow     : List Int32   -- dense row of operand 0, or `cast defCount`
  rhsRow     : List Int32   -- dense row of operand 1, or `cast defCount`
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

||| Extract an immutable `ColumnBatch` from a list of `(FnId, KernelChecked)` pairs.
||| Each function occupies one contiguous span `[startRow, nodeEnd)` (nodes) +
||| `[nodeEnd, endRow)` (block args). Appends one trailing sentinel row at `defCount`.
export
extractColumnBatch : Bits64 -> List (FnId, KernelChecked) -> Either BatchError ColumnBatch
extractColumnBatch rev items = do
  let (spansRev, totalDefs, idsAcc, colsAcc) = go 0 [] [] [] items
      spans = reverse spansRev
  when (totalDefs >= 2147483647) (Left (BatchRowOverflow totalDefs))
  let sentinel : Int32 = cast totalDefs
      rowOf    = foldl (\m, (i, u) => SM.insert u (cast {to = Int32} i) m) SM.empty (zip [0..totalDefs] idsAcc)
      lookupR  = \u => fromMaybe sentinel (SM.lookup u rowOf)
      encode   = \c => case c of
        Left (pinned, n) =>
          let lhs = case n.src of (a :: _) => lookupR a; [] => sentinel
              rhs = case n.src of (_ :: b :: _) => lookupR b; _ => sentinel
          in ( if isEligibleAdd pinned n then the Int32 1 else 0
             , intWidthCode n.ty
             , lhs
             , rhs
             , if isZeroIntConst n then the Int32 1 else 0 )
        Right a => (the Int32 0, intWidthCode a.argTy, sentinel, sentinel, the Int32 0)
      sentCol  = (the Int32 0, the Int32 0, sentinel, sentinel, the Int32 0)
      allCols  = map encode colsAcc ++ [sentCol]
  Right $ MkColumnBatch rev spans totalDefs idsAcc
    (map (\(t, _, _, _, _) => t) allCols)
    (map (\(_, w, _, _, _) => w) allCols)
    (map (\(_, _, l, _, _) => l) allCols)
    (map (\(_, _, _, r, _) => r) allCols)
    (map (\(_, _, _, _, z) => z) allCols)
  where
    go : Nat -> List FnSpan -> List UOpId -> List (Either (SS.SortedSet UOpId, UOpNode) BlockArg) ->
         List (FnId, KernelChecked) ->
         (List FnSpan, Nat, List UOpId, List (Either (SS.SortedSet UOpId, UOpNode) BlockArg))
    go cursor spans ids cols [] = (spans, cursor, ids, cols)
    go cursor spans ids cols ((fid, kc) :: rest) =
      let fg      = kcGraph kc
          pinned  = foldl (\s, r => foldl (flip SS.insert) s r.stmts) SS.empty fg.regions
          fnNodes = fg.nodes
          fnArgs  = concatMap (.args) fg.regions
          nodeEnd = cursor + length fnNodes
          endRow  = nodeEnd + length fnArgs
          sp      = MkFnSpan fid cursor nodeEnd endRow
          fnIds   = map (.nodeId) fnNodes ++ map (.argId) fnArgs
          fnCols  = map (Left . (pinned,)) fnNodes ++ map Right fnArgs
      in go endRow (sp :: spans) (ids ++ fnIds) (cols ++ fnCols) rest

||| Build the real `UOp` `FnGraph` for the dense 1-to-1 add-zero detector kernel
||| compiled through `UOp.Emit.Metal` + GPUP v2 (zero scatter, zero barriers).
||| Canonical tie-break matches `UOp.Pass.Rewrite.Pure.idr:407`:
|||   rhs zero -> 1 (keep lhsRow), else lhs zero -> 2 (keep rhsRow), else 0.
export
addZeroBatchGraph : (rowCount : Nat) -> FnGraph
addZeroBatchGraph rowCount =
  let i32  = TInt W32 Signed
      i64  = TInt W64 Signed
      arrI = TLArray 1 i32
      rootArgs =
        [ MkBlockArg (idAt 0) arrI Borrow   -- opTag
        , MkBlockArg (idAt 1) arrI Borrow   -- intWidth
        , MkBlockArg (idAt 2) arrI Borrow   -- lhsRow
        , MkBlockArg (idAt 3) arrI Borrow   -- rhsRow
        , MkBlockArg (idAt 4) arrI Borrow   -- isZeroInt
        , MkBlockArg (idAt 5) arrI Unique ] -- proposal out
      nodes =
        [ MkUOpNode (idAt 6)  0 (TInt W64 Signed) OpConst (InstConst (CBits W64 Signed (cast rowCount))) []
        , MkUOpNode (idAt 7)  0 TUnit OpRange (InstRange AxisGlobal (idAt 1)) [idAt 6]
        , MkUOpNode (idAt 8)  0 TUnit OpConst (InstConst CUnit) []
        , MkUOpNode (idAt 9)  0 TUnit OpReturn InstReturn [idAt 8]
        -- body region 1 with induction var `idAt 10`
        , MkUOpNode (idAt 11) 1 i32 OpConst (InstConst (CBits W32 Signed 1)) []
        , MkUOpNode (idAt 12) 1 i32 OpConst (InstConst (CBits W32 Signed 2)) []
        , MkUOpNode (idAt 13) 1 i32 OpConst (InstConst (CBits W32 Signed 0)) []
        , MkUOpNode (idAt 14) 1 i32 OpLoad InstLoad [idAt 0, idAt 10]      -- op = opTag[i]
        , MkUOpNode (idAt 15) 1 i32 OpLoad InstLoad [idAt 1, idAt 10]      -- w  = intWidth[i]
        , MkUOpNode (idAt 16) 1 i32 OpLoad InstLoad [idAt 2, idAt 10]      -- lr = lhsRow[i]
        , MkUOpNode (idAt 17) 1 i32 OpLoad InstLoad [idAt 3, idAt 10]      -- rr = rhsRow[i]
        , MkUOpNode (idAt 18) 1 i64 OpCast (InstCast CastSExt) [idAt 16]   -- (i64)lr
        , MkUOpNode (idAt 19) 1 i64 OpCast (InstCast CastSExt) [idAt 17]   -- (i64)rr
        , MkUOpNode (idAt 20) 1 i32 OpLoad InstLoad [idAt 4, idAt 18]      -- lz = isZeroInt[lr]
        , MkUOpNode (idAt 21) 1 i32 OpLoad InstLoad [idAt 4, idAt 19]      -- rz = isZeroInt[rr]
        , MkUOpNode (idAt 22) 1 i32 OpLoad InstLoad [idAt 1, idAt 18]      -- lw = intWidth[lr]
        , MkUOpNode (idAt 23) 1 i32 OpLoad InstLoad [idAt 1, idAt 19]      -- rw = intWidth[rr]
        , MkUOpNode (idAt 24) 1 TBool OpAlu (InstAlu AluEq) [idAt 14, idAt 11] -- op == 1
        , MkUOpNode (idAt 25) 1 TBool OpAlu (InstAlu AluEq) [idAt 21, idAt 11] -- rz == 1
        , MkUOpNode (idAt 26) 1 TBool OpAlu (InstAlu AluEq) [idAt 23, idAt 15] -- rw == w
        , MkUOpNode (idAt 27) 1 TBool OpAlu (InstAlu AluEq) [idAt 20, idAt 11] -- lz == 1
        , MkUOpNode (idAt 28) 1 TBool OpAlu (InstAlu AluEq) [idAt 22, idAt 15] -- lw == w
        , MkUOpNode (idAt 29) 1 TBool OpAlu (InstAlu AluAnd) [idAt 25, idAt 26]
        , MkUOpNode (idAt 30) 1 TBool OpAlu (InstAlu AluAnd) [idAt 24, idAt 29] -- rhsMatch
        , MkUOpNode (idAt 31) 1 TBool OpAlu (InstAlu AluAnd) [idAt 27, idAt 28]
        , MkUOpNode (idAt 32) 1 TBool OpAlu (InstAlu AluAnd) [idAt 24, idAt 31] -- lhsMatch
        , MkUOpNode (idAt 33) 1 i32 OpWhere InstWhere [idAt 32, idAt 12, idAt 13]
        , MkUOpNode (idAt 34) 1 i32 OpWhere InstWhere [idAt 30, idAt 11, idAt 33] -- rhs wins
        , MkUOpNode (idAt 35) 1 TUnit OpStore InstStore [idAt 5, idAt 10, idAt 34]
        , MkUOpNode (idAt 36) 1 TUnit OpConst (InstConst CUnit) []
        , MkUOpNode (idAt 37) 1 TUnit OpReturn InstReturn [idAt 36] ]
      rgns =
        [ MkRegionNode (idAt 0) Nothing RgnFnBody rootArgs [] [idAt 7] (idAt 9)
        , MkRegionNode (idAt 1) (Just (idAt 0)) RgnRangeBody [MkBlockArg (idAt 10) i64 Borrow] []
                       [idAt 14, idAt 15, idAt 16, idAt 17, idAt 20, idAt 21, idAt 22, idAt 23, idAt 35] (idAt 37) ]
  in MkFnGraph (idAt 0) "gpucc_add_zero_batch" TUnit (idAt 0) rgns nodes

||| Second-step resident growth kernel: flags direct binary operand rows
||| over the same immutable `lhsRow`/`rhsRow` columns (zero scatter, 1-to-1).
export
useCountBatchGraph : (rowCount : Nat) -> FnGraph
useCountBatchGraph rowCount =
  let i32  = TInt W32 Signed
      i64  = TInt W64 Signed
      arrI = TLArray 1 i32
      rootArgs =
        [ MkBlockArg (idAt 0) arrI Borrow   -- lhsRow
        , MkBlockArg (idAt 1) arrI Borrow   -- rhsRow
        , MkBlockArg (idAt 2) arrI Unique ] -- arityOut
      nodes =
        [ MkUOpNode (idAt 3)  0 i64 OpConst (InstConst (CBits W64 Signed (cast rowCount))) []
        , MkUOpNode (idAt 4)  0 TUnit OpRange (InstRange AxisGlobal (idAt 1)) [idAt 3]
        , MkUOpNode (idAt 5)  0 TUnit OpConst (InstConst CUnit) []
        , MkUOpNode (idAt 6)  0 TUnit OpReturn InstReturn [idAt 5]
        , MkUOpNode (idAt 8)  1 i32 OpConst (InstConst (CBits W32 Signed (cast rowCount))) []
        , MkUOpNode (idAt 9)  1 i32 OpConst (InstConst (CBits W32 Signed 1)) []
        , MkUOpNode (idAt 10) 1 i32 OpConst (InstConst (CBits W32 Signed 0)) []
        , MkUOpNode (idAt 11) 1 i32 OpLoad InstLoad [idAt 0, idAt 7]
        , MkUOpNode (idAt 12) 1 i32 OpLoad InstLoad [idAt 1, idAt 7]
        , MkUOpNode (idAt 13) 1 TBool OpAlu (InstAlu AluSLt) [idAt 11, idAt 8]
        , MkUOpNode (idAt 14) 1 TBool OpAlu (InstAlu AluSLt) [idAt 12, idAt 8]
        , MkUOpNode (idAt 15) 1 i32 OpWhere InstWhere [idAt 13, idAt 9, idAt 10]
        , MkUOpNode (idAt 16) 1 i32 OpWhere InstWhere [idAt 14, idAt 9, idAt 10]
        , MkUOpNode (idAt 17) 1 i32 OpAlu (InstAlu AluAdd) [idAt 15, idAt 16]
        , MkUOpNode (idAt 18) 1 TUnit OpStore InstStore [idAt 2, idAt 7, idAt 17]
        , MkUOpNode (idAt 19) 1 TUnit OpConst (InstConst CUnit) []
        , MkUOpNode (idAt 20) 1 TUnit OpReturn InstReturn [idAt 19] ]
      rgns =
        [ MkRegionNode (idAt 0) Nothing RgnFnBody rootArgs [] [idAt 4] (idAt 6)
        , MkRegionNode (idAt 1) (Just (idAt 0)) RgnRangeBody [MkBlockArg (idAt 7) i64 Borrow] []
                       [idAt 11, idAt 12, idAt 18] (idAt 20) ]
  in MkFnGraph (idAt 0) "gpucc_operand_arity_batch" TUnit (idAt 0) rgns nodes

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

||| One candidate rewrite returned from the GPU batch or CPU reference oracle.
public export
record AddZeroProposal where
  constructor MkAddZeroProposal
  revisionId       : Bits64
  row              : Nat
  nodeId           : UOpId
  survivingOperand : UOpId
  candidateBits    : Bits32  -- 1 = rhs-zero (keep lhs), 2 = lhs-zero (keep rhs)

public export
Eq AddZeroProposal where
  a == b = a.revisionId == b.revisionId && a.row == b.row
        && a.nodeId == b.nodeId && a.survivingOperand == b.survivingOperand
        && a.candidateBits == b.candidateBits

public export
Show AddZeroProposal where
  show p = "AddZero(rev=" ++ show p.revisionId ++ ", row=" ++ show p.row
        ++ ", v" ++ show p.nodeId ++ " -> v" ++ show p.survivingOperand
        ++ ", code=" ++ show p.candidateBits ++ ")"

elemAtNat : Nat -> List a -> Maybe a
elemAtNat _ []        = Nothing
elemAtNat Z (x :: _)  = Just x
elemAtNat (S k) (_ :: xs) = elemAtNat k xs

||| Decode dense GPU output slots into `AddZeroProposal`s. Rejects wrong length,
||| any surviving `noWriteSentinel` (`-1`), and any code outside `{0, 1, 2}`.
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
          Just nid <- pure (elemAtNat r batch.rowToId) | Nothing => Left (BatchRowOutOfRange r batch.defCount)
          let col = if c == 1 then batch.lhsRow else batch.rhsRow
          Just sRow <- pure (elemAtNat r col) | Nothing => Left (BatchRowOutOfRange r batch.defCount)
          when (sRow < 0) (Left (BatchRowOutOfRange r batch.defCount))
          let sIdx : Nat = cast sRow
          Just sid <- pure (elemAtNat sIdx batch.rowToId) | Nothing => Left (BatchRowOutOfRange sIdx batch.defCount)
          go (S r) cs (MkAddZeroProposal batch.revisionId r nid sid (cast c) :: acc)
      | otherwise            = Left (BatchInvalidCode r c)

||| Independent pure mathematical CPU reference oracle over the exact same
||| `ColumnBatch` algebra (rhs-zero wins over lhs-zero, matching `Rewrite/Pure.idr:407`).
export
referenceAddZeroBatch : ColumnBatch -> List AddZeroProposal
referenceAddZeroBatch batch = go 0 []
  where
    go : Nat -> List AddZeroProposal -> List AddZeroProposal
    go r acc =
      if r >= batch.defCount then reverse acc
      else
        let op = fromMaybe 0 (elemAtNat r batch.opTag)
            w  = fromMaybe 0 (elemAtNat r batch.intWidth)
            lr = cast {to = Nat} (fromMaybe (cast batch.defCount) (elemAtNat r batch.lhsRow))
            rr = cast {to = Nat} (fromMaybe (cast batch.defCount) (elemAtNat r batch.rhsRow))
            lz = fromMaybe 0 (elemAtNat lr batch.isZeroInt)
            rz = fromMaybe 0 (elemAtNat rr batch.isZeroInt)
            lw = fromMaybe 0 (elemAtNat lr batch.intWidth)
            rw = fromMaybe 0 (elemAtNat rr batch.intWidth)
            next = if op == 1 && w > 0 && rz == 1 && rw == w then
                     case (elemAtNat r batch.rowToId, elemAtNat lr batch.rowToId) of
                       (Just nid, Just sid) => MkAddZeroProposal batch.revisionId r nid sid 1 :: acc
                       _                    => acc
                   else if op == 1 && w > 0 && lz == 1 && lw == w then
                     case (elemAtNat r batch.rowToId, elemAtNat rr batch.rowToId) of
                       (Just nid, Just sid) => MkAddZeroProposal batch.revisionId r nid sid 2 :: acc
                       _                    => acc
                   else acc
        in go (S r) next

||| Exact symmetric difference between GPU proposals and CPU oracle proposals.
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
||| row uniqueness, and independently re-checks every proposed `(nodeId, surviving)`
||| directly against A4's sealed `CheckedBody` (`KernelChecked`). Never mutates IR.
export
validateProposalsForEditor : KernelChecked -> (expectedRev : Bits64) -> (expectedDev : GpuProfileId) ->
                             PhysicalDispatchReceipt -> ColumnBatch -> List AddZeroProposal ->
                             Either BatchError (List (UOpId, UOpId))
validateProposalsForEditor kc expRev expDev receipt batch props = do
  verifyDispatchReceipt expRev expDev receipt
  when (batch.revisionId /= expRev) (Left (BatchStaleRevision expRev batch.revisionId))
  go SS.empty props []
  where
    go : SS.SortedSet Nat -> List AddZeroProposal -> List (UOpId, UOpId) -> Either BatchError (List (UOpId, UOpId))
    go _ [] acc = Right (reverse acc)
    go seen (p :: ps) acc = do
      when (p.revisionId /= expRev) (Left (BatchStaleRevision expRev p.revisionId))
      when (SS.contains p.row seen) (Left (BatchDuplicateRow p.row))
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
      let expected = if zeroNode b then Just a else if zeroNode a then Just b else Nothing
      unless (expected == Just p.survivingOperand && isJust (kcDef kc p.survivingOperand))
             (Left (BatchInvalidProposal p.nodeId p.survivingOperand))
      go (SS.insert p.row seen) ps ((p.nodeId, p.survivingOperand) :: acc)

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
