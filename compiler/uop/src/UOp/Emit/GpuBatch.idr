-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| First GPUCC-style compiler column batch over checked `UOp` graphs:
||| immutable aligned `I32` columns spanning BOTH `UOpNode`s and `BlockArg`s with
||| strict per-function spans and `RowEntry (fnId, defId)` ownership,
||| compiler-emitted M2 Max Metal add-zero + use-count kernels built solely via
||| `UOp.Schedule.Apply` checked constructors (zero `MkUOpNode` / `MkFnGraph`),
||| no-write sentinel decoding, type-separated prepared vs physical dispatch
||| receipts, strict job/receipt file boundary parsers, and a sealed
||| `ValidatedAddZeroBatch` interface backed by HB 05's `resolveChainST` and
||| `editCheckedBodies` (zero second rewrite semantics, zero bundled CPU oracle).
module UOp.Emit.GpuBatch

import Array as Arr
import Data.Bits
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedSet as SS
import Data.String
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Inline.Util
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
||| file parsing, and A5 sole-editor validation (zero `Either String`).
public export
data BatchError
  = BatchRowOverflow Nat
  | BatchLengthMismatch Nat Nat
  | BatchSentinelUncleared Nat
  | BatchInvalidCode Nat Int32
  | BatchRowOutOfRange Nat Nat
  | BatchDuplicateRow Nat
  | BatchNonCanonicalRow Nat Nat
  | BatchProposalMismatch Nat Nat Nat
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
  | BatchOutputMismatch Bits64 Bits64
  | BatchMissingDispatch
  | BatchInvalidTimestamps Double Double
  | BatchMalformedJob String
  | BatchMalformedReceipt String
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
  show (BatchNonCanonicalRow p g)  = "non-canonical proposal row " ++ show g ++ " follows row " ++ show p
  show (BatchProposalMismatch r fp om) = "proposal mismatch starting at row " ++ show r ++ " (fp=" ++ show fp ++ ", om=" ++ show om ++ ")"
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
  show (BatchOutputMismatch e g)   = "completed output digest mismatch " ++ show g ++ " /= observed " ++ show e
  show BatchMissingDispatch        = "receipt carries zero physical dispatches (prepared code only)"
  show (BatchInvalidTimestamps s e)= "invalid GPU timestamps start=" ++ show s ++ " end=" ++ show e
  show (BatchMalformedJob msg)     = "malformed expected dispatch job: " ++ msg
  show (BatchMalformedReceipt msg) = "malformed runner receipt: " ++ msg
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

||| O(1) bounds-checked vector lookup shared with `UOp.Emit.GpuBatch.Oracle`.
export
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

fnvOffset64 : Bits64
fnvOffset64 = 0xcbf29ce484222325

fnvU64LE : Bits64 -> Bits64 -> Bits64
fnvU64LE h0 v = go 8 h0 v
  where
    go : Nat -> Bits64 -> Bits64 -> Bits64
    go Z h _ = h
    go (S k) h cur = go k (mix64 h (cur .&. 0xFF)) (shiftR cur 8)

fnvInt32LE : Bits64 -> Int32 -> Bits64
fnvInt32LE h0 v =
  let w : Bits64 = cast {to = Bits64} (cast {to = Integer} v) .&. 0xFFFFFFFF
      h1 = mix64 h0 (w .&. 0xFF)
      h2 = mix64 h1 (shiftR w 8 .&. 0xFF)
      h3 = mix64 h2 (shiftR w 16 .&. 0xFF)
  in mix64 h3 (shiftR w 24 .&. 0xFF)

fnvNameAndLen : Bits64 -> String -> Nat -> Bits64
fnvNameAndLen h0 name byteLen =
  let cs = unpack name
      h1 = fnvU64LE h0 (cast (length cs))
      h2 = foldl (\h, c => mix64 h (cast {to = Bits64} (ord c) .&. 0xFF)) h1 cs
  in fnvU64LE h2 (cast byteLen)

fnvNamedInt32Vec : {n : Nat} -> Bits64 -> String -> Arr.Vector n Int32 -> Bits64
fnvNamedInt32Vec {n} h0 name col =
  Arr.foldlArray fnvInt32LE (fnvNameAndLen h0 name (n * 4)) col

fnvNamedInt32List : Bits64 -> String -> List Int32 -> Bits64
fnvNamedInt32List h0 name xs =
  foldl fnvInt32LE (fnvNameAndLen h0 name (length xs * 4)) xs

||| Exact byte-for-byte FNV-1a fingerprint matching `Runner.mm::hashNamedBuffers`
||| over the 5 canonical input buffers sorted lexicographically by id:
||| `intWidth`, `isZeroInt`, `lhsRow`, `opTag`, `rhsRow`.
export
columnInputsHash : ColumnBatch -> Bits64
columnInputsHash b =
  let h1 = fnvNamedInt32Vec fnvOffset64 "intWidth"  b.intWidth
      h2 = fnvNamedInt32Vec h1          "isZeroInt" b.isZeroInt
      h3 = fnvNamedInt32Vec h2          "lhsRow"    b.lhsRow
      h4 = fnvNamedInt32Vec h3          "opTag"     b.opTag
  in fnvNamedInt32Vec h4 "rhsRow" b.rhsRow

||| Exact byte-for-byte FNV-1a fingerprint matching `Runner.mm::hashNamedBuffers`
||| over the single canonical completed output buffer `"out"`.
export
outputSlotsHash : List Int32 -> Bits64
outputSlotsHash = fnvNamedInt32List fnvOffset64 "out"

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

export
isHex64 : String -> Bool
isHex64 s =
  let cs = unpack s
      isHex = \c => (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
  in length cs == 64 && all isHex cs

hexDigitVal : Char -> Maybe Bits64
hexDigitVal c =
  if c >= '0' && c <= '9' then Just (cast (ord c - ord '0'))
  else if c >= 'a' && c <= 'f' then Just (cast (10 + ord c - ord 'a'))
  else if c >= 'A' && c <= 'F' then Just (cast (10 + ord c - ord 'A'))
  else Nothing

parseNatStrict : String -> Maybe Nat
parseNatStrict s =
  let cs = unpack s
  in if null cs || not (all isDigit cs) then Nothing
     else case parseInteger {a = Integer} s of
       Just n => if n >= 0 then Just (cast n) else Nothing
       Nothing => Nothing

parseBits64Dec : String -> Maybe Bits64
parseBits64Dec s =
  let cs = unpack s
  in if null cs || not (all isDigit cs) then Nothing
     else case parseInteger {a = Integer} s of
       Just n => if n >= 0 && n <= 18446744073709551615 then Just (cast n) else Nothing
       Nothing => Nothing

parseHexBits64 : String -> Maybe Bits64
parseHexBits64 s = case unpack s of
  '0' :: 'x' :: ds@(_ :: _) =>
    if length ds > 16 then Nothing else foldHex 0 ds
  _ => Nothing
  where
    foldHex : Bits64 -> List Char -> Maybe Bits64
    foldHex acc [] = Just acc
    foldHex acc (c :: cs) = do
      d <- hexDigitVal c
      foldHex (acc * 16 + d) cs

pow10Double : Nat -> Double
pow10Double Z = 1.0
pow10Double (S k) = 10.0 * pow10Double k

parseDecimalDouble : String -> Maybe Double
parseDecimalDouble s = case forget (Data.String.split (== '.') s) of
  [whole] => do
    w <- parseIntegerDigits whole
    Just (cast w)
  [whole, frac] => do
    w <- parseIntegerDigits whole
    let fs = unpack frac
    if null fs || not (all isDigit fs) then Nothing
      else do
        f <- parseIntegerDigits frac
        Just (cast w + cast f / pow10Double (length fs))
  _ => Nothing
  where
    parseIntegerDigits : String -> Maybe Integer
    parseIntegerDigits str =
      let cs = unpack str
      in if null cs || not (all isDigit cs) then Nothing else parseInteger {a = Integer} str

hexNibble : Bits64 -> Char
hexNibble v =
  let n : Int = cast (v .&. 0xF)
  in chr (if n < 10 then ord '0' + n else ord 'a' + (n - 10))

export
hex16 : Bits64 -> String
hex16 w = "0x" ++ pack (go 16 [] w)
  where
    go : Nat -> List Char -> Bits64 -> List Char
    go Z acc _ = acc
    go (S k) acc cur = go k (hexNibble cur :: acc) (shiftR cur 4)

||| Receipt for prepared code (`MetalSession::prepare()`). Cannot be converted
||| into an `ObservedDispatchReceipt` because `dispatches == 0`.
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

||| Shared preparation-phase metadata (`PREPARED_UNRUN`). Distinct constructor
||| from `ExpectedDispatchJob`, `ObservedDispatchReceipt`, and `CompletedBatchOutput`.
public export
record PreparedBatchMeta where
  constructor MkPreparedBatchMeta
  revisionId   : Bits64
  deviceTarget : GpuProfileId
  rowCount     : Nat
  h2dBytes     : Nat
  d2hBytes     : Nat
  inputsHash   : Bits64
  batchDigest  : Bits64

export
preparedBatchMeta : GpuProfileId -> ColumnBatch -> PreparedBatchMeta
preparedBatchMeta dev batch =
  MkPreparedBatchMeta batch.revisionId dev batch.defCount
    (expectedAddZeroH2dBytes batch.defCount) (expectedAddZeroD2hBytes batch.defCount)
    (columnInputsHash batch) (columnBatchDigest batch)

export
preparedMetaHeader : String
preparedMetaHeader =
  "revision_id\tdevice_target\trow_count\th2d_bytes\td2h_bytes\tinputs_hash\tbatch_digest\tschedule\tfp_contract\tdispatch_status"

export
formatPreparedMetaTsv : PreparedBatchMeta -> String
formatPreparedMetaTsv m =
  preparedMetaHeader ++ "\n"
  ++ joinBy "\t"
       [ show m.revisionId, show m.deviceTarget, show m.rowCount
       , show m.h2dBytes, show m.d2hBytes, hex16 m.inputsHash, hex16 m.batchDigest
       , "ReqElement", "strict", "PREPARED_UNRUN" ]
  ++ "\n"

export
parsePreparedMetaTsv : String -> Either BatchError PreparedBatchMeta
parsePreparedMetaTsv txt = case filter (/= "") (lines txt) of
  [hdr, row] =>
    if hdr /= preparedMetaHeader
      then Left (BatchMalformedJob "prepared metadata header mismatch")
      else case forget (Data.String.split (== '\t') row) of
        [revS, devS, rowsS, h2dS, d2hS, inHS, digS, "ReqElement", "strict", "PREPARED_UNRUN"] => do
          Just rev  <- pure (parseBits64Dec revS) | Nothing => Left (BatchMalformedJob "invalid revision_id")
          Just dev  <- pure (parseGpuProfile devS) | Nothing => Left (BatchMalformedJob "invalid device_target")
          Just rows <- pure (parseNatStrict rowsS) | Nothing => Left (BatchMalformedJob "invalid row_count")
          Just h2d  <- pure (parseNatStrict h2dS)  | Nothing => Left (BatchMalformedJob "invalid h2d_bytes")
          Just d2h  <- pure (parseNatStrict d2hS)  | Nothing => Left (BatchMalformedJob "invalid d2h_bytes")
          Just inH  <- pure (parseHexBits64 inHS)  | Nothing => Left (BatchMalformedJob "invalid inputs_hash")
          Just dig  <- pure (parseHexBits64 digS)  | Nothing => Left (BatchMalformedJob "invalid batch_digest")
          Right (MkPreparedBatchMeta rev dev rows h2d d2h inH dig)
        _ => Left (BatchMalformedJob "invalid prepared metadata row")
  _ => Left (BatchMalformedJob "expected prepared metadata header and single row")

||| Expected physical job descriptor binding a receipt to one exact batch,
||| device, registry, digests, row count, transfer sizes, raw input buffer hash,
||| and full batch fingerprint.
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
  inputsHash     : Bits64
  batchDigest    : Bits64

export
expectedAddZeroJob :
  (dev : GpuProfileId) -> (registryId : Bits64) ->
  (planDigest, requestsDigest, buildDigest : String) ->
  (batch : ColumnBatch) -> ExpectedDispatchJob
expectedAddZeroJob dev reg planDig reqDig bldDig batch =
  MkExpectedDispatchJob batch.revisionId dev reg planDig reqDig bldDig
    batch.defCount (expectedAddZeroH2dBytes batch.defCount)
    (expectedAddZeroD2hBytes batch.defCount)
    (columnInputsHash batch) (columnBatchDigest batch)

export
expectedJobHeader : String
expectedJobHeader =
  "revision_id\tdevice_target\tregistry_id\tplan_digest\trequests_digest\tbuild_digest\trow_count\th2d_bytes\td2h_bytes\tinputs_hash\tbatch_digest"

export
formatExpectedJobTsv : ExpectedDispatchJob -> String
formatExpectedJobTsv j =
  expectedJobHeader ++ "\n"
  ++ joinBy "\t"
       [ show j.revisionId, show j.deviceTarget, hex16 j.registryId
       , j.planDigest, j.requestsDigest, j.buildDigest
       , show j.rowCount, show j.h2dBytes, show j.d2hBytes
       , hex16 j.inputsHash, hex16 j.batchDigest ]
  ++ "\n"

export
parseExpectedJobTsv : String -> Either BatchError ExpectedDispatchJob
parseExpectedJobTsv txt = case filter (/= "") (lines txt) of
  [hdr, row] =>
    if hdr /= expectedJobHeader
      then Left (BatchMalformedJob "header mismatch")
      else case forget (Data.String.split (== '\t') row) of
        [revS, devS, regS, planS, reqS, bldS, rowsS, h2dS, d2hS, inHS, digS] => do
          Just rev  <- pure (parseBits64Dec revS) | Nothing => Left (BatchMalformedJob "invalid revision_id")
          Just dev  <- pure (parseGpuProfile devS) | Nothing => Left (BatchMalformedJob "invalid device_target")
          Just reg  <- pure (parseHexBits64 regS) | Nothing => Left (BatchMalformedJob "invalid registry_id")
          when (not (isHex64 planS)) (Left (BatchMalformedJob "invalid plan_digest"))
          when (not (isHex64 reqS))  (Left (BatchMalformedJob "invalid requests_digest"))
          when (not (isHex64 bldS))  (Left (BatchMalformedJob "invalid build_digest"))
          Just rows <- pure (parseNatStrict rowsS) | Nothing => Left (BatchMalformedJob "invalid row_count")
          Just h2d  <- pure (parseNatStrict h2dS)  | Nothing => Left (BatchMalformedJob "invalid h2d_bytes")
          Just d2h  <- pure (parseNatStrict d2hS)  | Nothing => Left (BatchMalformedJob "invalid d2h_bytes")
          Just inH  <- pure (parseHexBits64 inHS)  | Nothing => Left (BatchMalformedJob "invalid inputs_hash")
          Just dig  <- pure (parseHexBits64 digS)  | Nothing => Left (BatchMalformedJob "invalid batch_digest")
          Right (MkExpectedDispatchJob rev dev reg planS reqS bldS rows h2d d2h inH dig)
        _ => Left (BatchMalformedJob "expected 11 tab-separated columns")
  _ => Left (BatchMalformedJob "expected header and single job row")

||| Observed runner receipt parsed strictly from `Runner.mm`'s `[receipt]` line.
||| Carries ONLY facts actually measured and printed by the runner — never copies
||| expected revision, row count, batch digest, or a hardcoded sentinel flag.
public export
record ObservedDispatchReceipt where
  constructor MkObservedDispatchReceipt
  deviceTarget      : GpuProfileId
  registryId        : Bits64
  planDigest        : String
  requestsDigest    : String
  buildDigest       : String
  dispatchOrdinal   : Nat
  dispatches        : Nat
  gpuStartSec       : Double
  gpuEndSec         : Double
  h2dBytes          : Nat
  d2hBytes          : Nat
  outputsDownloaded : Nat
  outputsTotal      : Nat
  inputsHash        : Bits64
  outputsHash       : Bits64

||| Completed output observation derived strictly from the downloaded output buffer.
public export
record CompletedBatchOutput where
  constructor MkCompletedBatchOutput
  observedRowCount       : Nat
  observedOutBytes       : Nat
  outputsHash            : Bits64
  firstUnclearedSentinel : Maybe Nat
  rawSlots               : List Int32

export
observeBatchOutput : List Int32 -> CompletedBatchOutput
observeBatchOutput raw =
  let n = length raw
  in MkCompletedBatchOutput n (n * 4) (outputSlotsHash raw) (findSentinel 0 raw) raw
  where
    findSentinel : Nat -> List Int32 -> Maybe Nat
    findSentinel _ [] = Nothing
    findSentinel r (x :: xs) = if x == noWriteSentinel then Just r else findSentinel (S r) xs

splitKeyVal : String -> Either BatchError (String, String)
splitKeyVal tok = case break (== '=') (unpack tok) of
  (k@(_ :: _), '=' :: v@(_ :: _)) => Right (pack k, pack v)
  _ => Left (BatchMalformedReceipt ("invalid key=value token: " ++ tok))

parseReceiptKvs : List String -> SS.SortedSet String -> List (String, String) ->
                  Either BatchError (List (String, String))
parseReceiptKvs [] _ acc = Right (reverse acc)
parseReceiptKvs (tok :: rest) seen acc = do
  (k, v) <- splitKeyVal tok
  when (SS.contains k seen) (Left (BatchMalformedReceipt ("duplicate key: " ++ k)))
  parseReceiptKvs rest (SS.insert k seen) ((k, v) :: acc)

reqReceiptKey : String -> List (String, String) -> Either BatchError String
reqReceiptKey k kvs = case lookup k kvs of
  Just v  => Right v
  Nothing => Left (BatchMalformedReceipt ("missing key: " ++ k))

||| Parse exact `[receipt] ...` lines emitted by `packages/device-hosts/Ml/Runner.mm`.
||| Takes ZERO expected arguments: accepts optional `phase=prepare` lines and
||| requires exactly one `phase=execute` line with `dispatches > 0`,
||| `outputs=DL/TOT` (`1 <= DL <= TOT`), and measured `inputs_hash` / `outputs_hash`.
export
parseRunnerReceipt : String -> Either BatchError ObservedDispatchReceipt
parseRunnerReceipt txt = do
  execs <- collect (lines txt) []
  case execs of
    []     => Left BatchMissingDispatch
    [kvs]  => decodeExec kvs
    _      => Left (BatchMalformedReceipt "ambiguous multiple execute receipts")
  where
    collect : List String -> List (List (String, String)) ->
              Either BatchError (List (List (String, String)))
    collect [] acc = Right (reverse acc)
    collect (line :: rest) acc = case words line of
      "[receipt]" :: fields => do
        kvs <- parseReceiptKvs fields SS.empty []
        phase <- reqReceiptKey "phase" kvs
        case phase of
          "prepare" => collect rest acc
          "execute" => collect rest (kvs :: acc)
          other     => Left (BatchMalformedReceipt ("unknown phase: " ++ other))
      _ => collect rest acc

    decodeExec : List (String, String) -> Either BatchError ObservedDispatchReceipt
    decodeExec kvs = do
      tgtS  <- reqReceiptKey "target" kvs
      Just tgt <- pure (parseGpuProfile tgtS) | Nothing => Left (BatchMalformedReceipt ("unsupported target: " ++ tgtS))
      regS  <- reqReceiptKey "registry_id" kvs
      Just reg <- pure (parseHexBits64 regS) | Nothing => Left (BatchMalformedReceipt "invalid registry_id")
      planS <- reqReceiptKey "plan" kvs
      reqS  <- reqReceiptKey "requests" kvs
      bldS  <- reqReceiptKey "build" kvs
      ordS  <- reqReceiptKey "dispatch_ordinal" kvs
      Just ord <- pure (parseNatStrict ordS) | Nothing => Left (BatchMalformedReceipt "invalid dispatch_ordinal")
      dspS  <- reqReceiptKey "dispatches" kvs
      Just dsp <- pure (parseNatStrict dspS) | Nothing => Left (BatchMalformedReceipt "invalid dispatches")
      when (dsp == 0) (Left BatchMissingDispatch)
      stS   <- reqReceiptKey "gpu_start_s" kvs
      Just stSec <- pure (parseDecimalDouble stS) | Nothing => Left (BatchMalformedReceipt "invalid gpu_start_s")
      enS   <- reqReceiptKey "gpu_end_s" kvs
      Just enSec <- pure (parseDecimalDouble enS) | Nothing => Left (BatchMalformedReceipt "invalid gpu_end_s")
      h2dS  <- reqReceiptKey "h2d" kvs
      Just h2d <- pure (parseNatStrict h2dS) | Nothing => Left (BatchMalformedReceipt "invalid h2d")
      d2hS  <- reqReceiptKey "d2h" kvs
      Just d2h <- pure (parseNatStrict d2hS) | Nothing => Left (BatchMalformedReceipt "invalid d2h")
      inHS  <- reqReceiptKey "inputs_hash" kvs
      Just inH <- pure (parseHexBits64 inHS) | Nothing => Left (BatchMalformedReceipt "invalid inputs_hash")
      outHS <- reqReceiptKey "outputs_hash" kvs
      Just outH <- pure (parseHexBits64 outHS) | Nothing => Left (BatchMalformedReceipt "invalid outputs_hash")
      outS  <- reqReceiptKey "outputs" kvs
      case forget (Data.String.split (== '/') outS) of
        [dlS, totS] => do
          Just dl  <- pure (parseNatStrict dlS)  | Nothing => Left (BatchMalformedReceipt "invalid outputs downloaded count")
          Just tot <- pure (parseNatStrict totS) | Nothing => Left (BatchMalformedReceipt "invalid outputs total count")
          when (dl == 0 || dl > tot) (Left (BatchMalformedReceipt "missing downloaded output"))
          Right (MkObservedDispatchReceipt tgt reg planS reqS bldS ord dsp stSec enSec h2d d2h dl tot inH outH)
        _ => Left (BatchMalformedReceipt "invalid outputs field")

||| Non-tautological cross-boundary check joining:
|||   (1) expected dispatch job (`ExpectedDispatchJob`),
|||   (2) current extracted graph batch (`ColumnBatch`),
|||   (3) actual runner observation (`ObservedDispatchReceipt`), and
|||   (4) actual completed output buffer (`CompletedBatchOutput`).
export
verifyDispatchCompletion :
  ExpectedDispatchJob -> ColumnBatch ->
  ObservedDispatchReceipt -> CompletedBatchOutput ->
  Either BatchError ()
verifyDispatchCompletion job batch obs completed = do
  when (batch.revisionId /= job.revisionId) (Left (BatchStaleRevision job.revisionId batch.revisionId))
  when (batch.defCount /= job.rowCount) (Left (BatchRowCountMismatch job.rowCount batch.defCount))
  let actualDig = columnBatchDigest batch
      actualInH = columnInputsHash batch
  when (job.batchDigest /= actualDig) (Left (BatchInputMismatch job.batchDigest actualDig))
  when (job.inputsHash /= actualInH) (Left (BatchInputMismatch job.inputsHash actualInH))
  when (obs.deviceTarget /= job.deviceTarget) (Left (BatchWrongDevice job.deviceTarget obs.deviceTarget))
  when (job.registryId == 0 || obs.registryId /= job.registryId) (Left (BatchWrongRegistry job.registryId obs.registryId))
  when (not (isHex64 job.planDigest) || obs.planDigest /= job.planDigest) (Left (BatchBadDigest PlanDigest))
  when (not (isHex64 job.requestsDigest) || obs.requestsDigest /= job.requestsDigest) (Left (BatchBadDigest RequestsDigest))
  when (not (isHex64 job.buildDigest) || obs.buildDigest /= job.buildDigest) (Left (BatchBadDigest BuildDigest))
  when (obs.dispatchOrdinal == 0 || obs.dispatches == 0) (Left BatchMissingDispatch)
  when (not (obs.gpuStartSec > 0.0 && obs.gpuEndSec > obs.gpuStartSec))
       (Left (BatchInvalidTimestamps obs.gpuStartSec obs.gpuEndSec))
  when (obs.outputsDownloaded == 0 || obs.outputsDownloaded > obs.outputsTotal)
       (Left (BatchMalformedReceipt "missing downloaded output"))
  when (obs.h2dBytes /= job.h2dBytes || obs.d2hBytes /= job.d2hBytes)
       (Left (BatchTransferBytesMismatch job.h2dBytes obs.h2dBytes job.d2hBytes obs.d2hBytes))
  when (obs.inputsHash == 0 || obs.inputsHash /= job.inputsHash)
       (Left (BatchInputMismatch job.inputsHash obs.inputsHash))
  when (completed.observedRowCount /= job.rowCount)
       (Left (BatchRowCountMismatch job.rowCount completed.observedRowCount))
  when (completed.observedOutBytes /= obs.d2hBytes)
       (Left (BatchTransferBytesMismatch job.h2dBytes obs.h2dBytes obs.d2hBytes completed.observedOutBytes))
  when (obs.outputsHash == 0 || completed.outputsHash /= obs.outputsHash)
       (Left (BatchOutputMismatch obs.outputsHash completed.outputsHash))
  case completed.firstUnclearedSentinel of
    Just r  => Left (BatchSentinelUncleared r)
    Nothing => Right ()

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

||| Per-function pre-flattened add-zero rewrite candidates verified against
||| A4's `CheckedBody`. Every eliminated node maps directly to its final
||| live survivor (disjoint from domain, zero chain chasing).
public export
record FnAddZeroCandidates where
  constructor MkFnAddZeroCandidates
  fnId          : FnId
  substCount    : Nat
  finalSurvivor : ById UOpId UOpId

export
lookupFinalSurvivor : FnAddZeroCandidates -> UOpId -> Maybe UOpId
lookupFinalSurvivor c u = atId u c.finalSurvivor

||| Sealed candidate batch constructible ONLY by `validateProposalsForEditor`
||| after full `ExpectedDispatchJob` physical receipt verification, canonical
||| strictly-increasing row verification, A4 `CheckedBody` per-node validation,
||| and single-pass O(N) final-survivor flattening via HB 05's `resolveChainST`.
export
data ValidatedAddZeroBatch : (0 rev : Bits64) -> (0 dev : GpuProfileId) -> (0 m : UIRModule) -> Type where
  MkValidatedAddZeroBatch :
    (fnCandidates : ById FnId FnAddZeroCandidates) ->
    (totalAccepted : Nat) ->
    ValidatedAddZeroBatch rev dev m

export
validatedCount : ValidatedAddZeroBatch rev dev m -> Nat
validatedCount (MkValidatedAddZeroBatch _ n) = n

export
validatedForFn : ValidatedAddZeroBatch rev dev m -> FnId -> Maybe FnAddZeroCandidates
validatedForFn (MkValidatedAddZeroBatch m _) fid = atId fid m

-- Pre-flatten one function's validated substitution σ : UOpId -> UOpId in O(k)
-- amortized time using HB 05's path-compressing `UOp.Pass.Inline.Util.resolveChainST`.
flattenFnSubst : KernelChecked -> List (UOpId, UOpId) -> Either BatchError FnAddZeroCandidates
flattenFnSubst kc pairs =
  let fg  = kcGraph kc
      cap = definitionCapacity fg
  in runST $ \s => do
       substσ     <- newSTTable {s} cap
       eliminated <- newSTBitSet {s} cap
       vis        <- newSTBitSet {s} cap
       forEachST pairs $ \(fromId, toId) => do
         insertNatMap substσ fromId toId
         setBitST eliminated fromId
       res <- foldListST (step cap substσ eliminated vis) (Right []) pairs
       pure $ case res of
         Left err => Left err
         Right flatRev =>
           let flat = reverse flatRev
           in Right (MkFnAddZeroCandidates fg.fnId (length flat) (byIdFromPairsWithSize (length flat) flat))
  where
    step : Bound Definitions -> STMap UOpId s UOpId -> STSet UOpId s -> STSet UOpId s ->
           Either BatchError (List (UOpId, UOpId)) -> (UOpId, UOpId) ->
           ST s (Either BatchError (List (UOpId, UOpId)))
    step _ _ _ _ (Left err) _ = pure (Left err)
    step cap substσ eliminated vis (Right acc) (fromId, _) = do
      resolved <- resolveChainST cap substσ vis (\u => map not (testBitST eliminated u)) fromId
      pure $ case resolved of
        Left bad   => Left (BatchInvalidProposal fromId bad)
        Right root => Right ((fromId, root) :: acc)

||| A5 sole-editor validation hook: verifies full `ExpectedDispatchJob` receipt
||| binding (revision, device, registry, 64-hex digests, row count, transfer
||| bytes, input fingerprint, dispatch ordinal, timestamps, sentinel), strictly
||| increasing canonical row order, O(1) `Arr.Vector` span & `rowMeta` ownership,
||| canonical `candidateBits` (`1` rhs-zero -> lhs, `2` lhs-zero -> rhs),
||| independently re-checks each `(fnId, nodeId, survivingOperand)` against A4's
||| `CheckedBody` (`KernelChecked`), and flattens final survivors once per
||| changed node in O(k) via HB 05's `resolveChainST`. Never mutates IR.
export
validateProposalsForEditor :
  {0 imports : RustRegistry} -> {0 m : UIRModule} ->
  (lp : LinkedProof PhPostArrays imports m) ->
  (job : ExpectedDispatchJob) ->
  ObservedDispatchReceipt -> CompletedBatchOutput ->
  ColumnBatch -> List AddZeroProposal ->
  Either BatchError (ValidatedAddZeroBatch job.revisionId job.deviceTarget m)
validateProposalsForEditor lp job receipt completed batch props = do
  verifyDispatchCompletion job batch receipt completed
  let bodies  = map (\cb => ((checkedGraph cb).fnId, MkKernelChecked cb)) (linkedBodies lp)
      bodyMap = byIdFromPairsWithSize (length bodies) bodies
  (fnList, totalAcc) <- go bodyMap Nothing SS.empty Nothing [] 0 props
  let fnById = byIdFromPairsWithSize (length fnList) fnList
  Right (MkValidatedAddZeroBatch fnById totalAcc)
  where
    flush : Maybe (FnId, KernelChecked, List (UOpId, UOpId)) ->
            List (FnId, FnAddZeroCandidates) ->
            Either BatchError (List (FnId, FnAddZeroCandidates))
    flush Nothing acc = Right acc
    flush (Just (fid, kc, pairsRev)) acc = do
      cand <- flattenFnSubst kc (reverse pairsRev)
      Right ((fid, cand) :: acc)

    checkRowOrder : Maybe Nat -> Nat -> Either BatchError ()
    checkRowOrder Nothing _ = Right ()
    checkRowOrder (Just prev) cur =
      if cur == prev then Left (BatchDuplicateRow cur)
      else if cur < prev then Left (BatchNonCanonicalRow prev cur)
      else Right ()

    go : ById FnId KernelChecked -> Maybe Nat -> SS.SortedSet FnId ->
         Maybe (FnId, KernelChecked, List (UOpId, UOpId)) ->
         List (FnId, FnAddZeroCandidates) -> Nat -> List AddZeroProposal ->
         Either BatchError (List (FnId, FnAddZeroCandidates), Nat)
    go _ _ _ cur acc totalAcc [] = do
      done <- flush cur acc
      Right (reverse done, totalAcc)
    go bodyMap prevRow seenFns cur acc totalAcc (p :: ps) = do
      when (p.revisionId /= job.revisionId) (Left (BatchStaleRevision job.revisionId p.revisionId))
      checkRowOrder prevRow p.row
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
      let pair = (p.nodeId, p.survivingOperand)
      case cur of
        Nothing =>
          go bodyMap (Just p.row) seenFns (Just (p.fnId, kc, [pair])) acc (S totalAcc) ps
        Just (curFn, curKc, pairsRev) =>
          if curFn == p.fnId
            then go bodyMap (Just p.row) seenFns (Just (curFn, curKc, pair :: pairsRev)) acc (S totalAcc) ps
            else do
              when (SS.contains p.fnId seenFns) (Left (BatchDuplicateFn p.fnId))
              acc' <- flush cur acc
              go bodyMap (Just p.row) (SS.insert curFn seenFns) (Just (p.fnId, kc, [pair])) acc' (S totalAcc) ps

export
extractLinkedColumnBatch :
  {0 imports : RustRegistry} -> {0 m : UIRModule} ->
  Bits64 -> LinkedProof PhPostArrays imports m -> Either BatchError ColumnBatch
extractLinkedColumnBatch rev lp =
  extractColumnBatch rev (map (\cb => ((checkedGraph cb).fnId, MkKernelChecked cb)) (linkedBodies lp))

||| Route a sealed `ValidatedAddZeroBatch` through A5's single checked editor
||| (`UOp.Pass.Body.editCheckedBodies`) and `checkRevision`. Remaps each kept
||| node's operands in O(1) from pre-flattened final survivors (zero chain
||| chasing, zero second optimizer). Untouched functions are preserved verbatim.
export
applyValidatedAddZero :
  {0 imports : RustRegistry} -> {0 rev : Bits64} -> {0 dev : GpuProfileId} ->
  (m : UIRModule) -> (lp : LinkedProof PhPostArrays imports m) ->
  ValidatedAddZeroBatch rev dev m ->
  Either BatchError (out : UIRModule ** LinkedProof PhPostArrays imports out)
applyValidatedAddZero m lp validated = do
  let visit : (cb : CheckedBody PhPostArrays (linkedDeclarations lp)) ->
              Either VerifyError (BodyAction (\_ => ()) (checkedGraph cb))
      visit cb =
        let fg = checkedGraph cb
        in case validatedForFn validated fg.fnId of
             Nothing => Right (Preserve ())
             Just cand =>
               let repl   = \u => fromMaybe u (lookupFinalSurvivor cand u)
                   kept   = filter (\nd => isNothing (lookupFinalSurvivor cand nd.nodeId)) fg.nodes
                   nodes' = map (\nd => withNodeSrc nd (remapSrc repl nd.src)) kept
                   g      = { nodes := nodes' } fg
               in case sameSignatureDec g fg of
                    Yes ok => Right (Recheck g ok)
                    No _   => Left (ErrInFunction fg.fnName (ErrBadRootRegion g.root))
      editRes : Either VerifyError (BodyRevision (\_ => ()) m.fns)
      editRes = runST $ \_ => editCheckedBodies lp (\cb => pure (visit cb))
  revEd <- mapFst BatchVerify editRes
  lp' <- mapFst BatchVerify (checkRevision PhPostArrays imports m lp revEd)
  Right (revisedModule m revEd ** lp')
