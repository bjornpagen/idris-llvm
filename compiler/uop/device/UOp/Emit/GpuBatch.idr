-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| GPUCC-style compiler column batch over checked `UOp` graphs:
||| sealed module-indexed aligned `I32` columns (`ColumnBatch rev m`) encoding
||| width AND signedness with strict per-function spans and `RowEntry (fnId, defId)`
||| ownership, compiler-emitted add-zero discovery kernel built solely via
||| `UOp.Schedule.Apply` with indirect-gather bounds clamping to the trailing
||| sentinel slot, sealed `CompletedBatchOutput`, sealed `CheckedCompletion`
||| coupling verified receipt + raw buffer decode inside one boundary, and
||| sealed `ValidatedAddZeroBatch` delegating validation, single-pass
||| compressed graph replacement, and sparse verification exclusively to
||| `UOp.Pass.Body.editAddZeroBatch` (backed by `UOp.Arena.Edit.admitAddZeroBatch`).
||| Retains exact `BodyRevision` + `LinkedProof` and records
||| `BatchEditAccounting` separately from output node count. Zero duplicate
||| validation, zero duplicate body walker, zero per-row graph copy, zero
||| bundled CPU oracle.
module UOp.Emit.GpuBatch

import Array as Arr
import Array.Core as AC
import Data.Bits
import Data.Vect
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedSet as SS
import Data.String
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Pipeline
import UOp.Schedule.Apply
import UOp.Target
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total
%hide UOp.SumIndex.ImmWork.rev
%hide UOp.TargetProofs.MmaGeom.m
%hide UOp.TargetProofs.Tcgen05DenseInstr.m

public export
data DigestKind = PlanDigest | RequestsDigest | BuildDigest

public export
Show DigestKind where
  show PlanDigest     = "plan"
  show RequestsDigest = "requests"
  show BuildDigest    = "build"

||| Typed errors for GPUCC column-batch extraction, receipt checks, decoding,
||| file parsing, and lawful `BodyLaw` validation (zero `Either String`).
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
  | BatchWrongGrant FpContract FpContract
  | BatchWrongRegistry Bits64 Bits64
  | BatchWrongOrdinal Nat Nat
  | BatchWrongDispatchCount Nat Nat
  | BatchWrongDestination String String
  | BatchInvalidPlan String
  | BatchBadDigest DigestKind
  | BatchRowCountMismatch Nat Nat
  | BatchTransferBytesMismatch Nat Nat Nat Nat
  | BatchInputMismatch Bits64 Bits64
  | BatchOutputMismatch Bits64 Bits64
  | BatchMissingDispatch
  | BatchInvalidTimestamps Double Double
  | BatchMalformedJob String
  | BatchMalformedReceipt String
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
  show (BatchWrongGrant e g)       = "wrong fp contract grant " ++ fpContractName g ++ " /= expected " ++ fpContractName e
  show (BatchWrongRegistry e g)    = "wrong device registry id " ++ show g ++ " /= expected " ++ show e
  show (BatchWrongOrdinal e g)     = "wrong dispatch ordinal " ++ show g ++ " /= expected " ++ show e
  show (BatchWrongDispatchCount e g) = "wrong dispatch count " ++ show g ++ " /= expected " ++ show e
  show (BatchWrongDestination e g) = "wrong destination " ++ g ++ " /= expected " ++ e
  show (BatchInvalidPlan msg)      = "invalid installed plan: " ++ msg
  show (BatchBadDigest k)          = "invalid or mismatched " ++ show k ++ " digest"
  show (BatchRowCountMismatch e g) = "receipt row count " ++ show g ++ " /= expected " ++ show e
  show (BatchTransferBytesMismatch eh gh ed gd) = "transfer bytes mismatch h2d=" ++ show gh ++ "/" ++ show eh ++ " d2h=" ++ show gd ++ "/" ++ show ed
  show (BatchInputMismatch e g)    = "column batch digest mismatch " ++ show g ++ " /= expected " ++ show e
  show (BatchOutputMismatch e g)   = "completed output digest mismatch " ++ show g ++ " /= observed " ++ show e
  show BatchMissingDispatch        = "receipt carries zero physical dispatches (prepared code only)"
  show (BatchInvalidTimestamps s e)= "invalid GPU timestamps start=" ++ show s ++ " end=" ++ show e
  show (BatchMalformedJob msg)     = "malformed expected dispatch job: " ++ msg
  show (BatchMalformedReceipt msg) = "malformed runner receipt: " ++ msg
  show (BatchVerify e)             = "checked editor verification failed: " ++ show e

public export
noWriteSentinel : Int32
noWriteSentinel = -1

public export
expectedAddZeroH2dBytes : Nat -> Nat
expectedAddZeroH2dBytes rowCount = 5 * S rowCount * 4

public export
expectedAddZeroD2hBytes : Nat -> Nat
expectedAddZeroD2hBytes rowCount = rowCount * 4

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

||| Sealed, module- and revision-indexed aligned dense `AC.Vector` columns for
||| OPTIONAL pure binary integer add-zero discovery only (NOT a complete
||| reverse-use graph). Constructor is private: only `extractLinkedColumnBatch`
||| can build a `ColumnBatch rev m`.
export
data ColumnBatch : (0 rev : Bits64) -> (0 m : UIRModule) -> Type where
  MkColumnBatch :
    (revisionId : Bits64) ->
    (0 revProof : revisionId = rev) ->
    (fnSpans    : List FnSpan) ->
    (defCount   : Nat) ->
    (rowMeta    : AC.Vector defCount RowEntry) ->
    (opTag      : AC.Vector (S defCount) Int32) -> -- 1 iff pure non-pinned integer `InstAlu AluAdd`, else 0
    (intWidth   : AC.Vector (S defCount) Int32) -> -- signed: 8|16|32|64, unsigned: 108|116|132|164, non-int/float: 0
    (lhsRow     : AC.Vector (S defCount) Int32) -> -- per-function dense row of operand 0, or `cast defCount`
    (rhsRow     : AC.Vector (S defCount) Int32) -> -- per-function dense row of operand 1, or `cast defCount`
    (isZeroInt  : AC.Vector (S defCount) Int32) -> -- 1 iff `TInt w s` `InstConst (CBits w s raw)` with `maskBits w raw == 0`
    ColumnBatch rev m

export batchRevision  : ColumnBatch rev m -> Bits64
batchRevision (MkColumnBatch r _ _ _ _ _ _ _ _ _) = r

export 0 batchRevisionEq : (b : ColumnBatch rev m) -> batchRevision b = rev
batchRevisionEq (MkColumnBatch _ prf _ _ _ _ _ _ _ _) = prf

export batchFnSpans   : ColumnBatch rev m -> List FnSpan
batchFnSpans (MkColumnBatch _ _ s _ _ _ _ _ _ _) = s

export batchDefCount  : ColumnBatch rev m -> Nat
batchDefCount (MkColumnBatch _ _ _ n _ _ _ _ _ _) = n

export batchRowMeta   : (b : ColumnBatch rev m) -> AC.Vector (batchDefCount b) RowEntry
batchRowMeta (MkColumnBatch _ _ _ _ rm _ _ _ _ _) = rm

export batchOpTag     : (b : ColumnBatch rev m) -> AC.Vector (S (batchDefCount b)) Int32
batchOpTag (MkColumnBatch _ _ _ _ _ op _ _ _ _) = op

export batchIntWidth  : (b : ColumnBatch rev m) -> AC.Vector (S (batchDefCount b)) Int32
batchIntWidth (MkColumnBatch _ _ _ _ _ _ w _ _ _) = w

export batchLhsRow    : (b : ColumnBatch rev m) -> AC.Vector (S (batchDefCount b)) Int32
batchLhsRow (MkColumnBatch _ _ _ _ _ _ _ l _ _) = l

export batchRhsRow    : (b : ColumnBatch rev m) -> AC.Vector (S (batchDefCount b)) Int32
batchRhsRow (MkColumnBatch _ _ _ _ _ _ _ _ r _) = r

export batchIsZeroInt : (b : ColumnBatch rev m) -> AC.Vector (S (batchDefCount b)) Int32
batchIsZeroInt (MkColumnBatch _ _ _ _ _ _ _ _ _ z) = z

||| O(1) bounds-checked vector lookup shared with `UOp.Emit.GpuBatch.Oracle`.
export
vecAt : {n : Nat} -> Nat -> AC.Vector n a -> Maybe a
vecAt {n} i v = map (AC.index1 v) (Arr.checkIndex n i)

vecOfLen : (xs : List a) -> {0 n : Nat} -> (0 eq : length xs = n) -> AC.Vector n a
vecOfLen xs Refl = Arr.fromList xs

||| Bijective positive code preserving BOTH integer width and signedness in the
||| existing 5-buffer `Int32` ABI. Every non-integer type (including all floats
||| `TF16`, `TBF16`, `TF32`, `TF64`, `TF8E4M3`, `TF8E5M2`) maps to `0`.
intTypeCode : Ty -> Int32
intTypeCode (TInt W8  Signed)   = 8
intTypeCode (TInt W16 Signed)   = 16
intTypeCode (TInt W32 Signed)   = 32
intTypeCode (TInt W64 Signed)   = 64
intTypeCode (TInt W8  Unsigned) = 108
intTypeCode (TInt W16 Unsigned) = 116
intTypeCode (TInt W32 Unsigned) = 132
intTypeCode (TInt W64 Unsigned) = 164
intTypeCode _                   = 0

isZeroIntConst : UOpNode -> Bool
isZeroIntConst nd = case (nd.ty, nd.instr) of
  (TInt w s, InstConst (CBits cw cs raw)) => w == cw && s == cs && maskBits w raw == 0
  _                                       => False

isEligibleAdd : {0 ds : Declarations} -> CheckedBody PhPostArrays ds -> UOpNode -> Bool
isEligibleAdd cb nd =
  not (bodyHasPosition cb nd.nodeId)
  && nd.instr == InstAlu AluAdd
  && intTypeCode nd.ty > 0
  && length nd.src == 2

||| Sole module-indexed producer of `ColumnBatch rev m`. Extracts aligned dense
||| columns in O(N) using `bodyHasPosition` and strictly function-local `ById`
||| row maps so identical local `UOpId`s never cross-alias.
export
extractLinkedColumnBatch :
  {0 imports : RustRegistry} -> {0 m : UIRModule} ->
  (rev : Bits64) -> LinkedProof PhPostArrays imports m ->
  Either BatchError (ColumnBatch rev m)
extractLinkedColumnBatch rev lp = do
  (spansRev, totalDefs, rowsRev) <- go 0 SS.empty [] [] (linkedBodies lp)
  when (totalDefs >= 2147483647) (Left (BatchRowOverflow totalDefs))
  let sentinel : Int32 = cast totalDefs
  Right (packCols rev Refl (reverse spansRev) sentinel 0 [] Refl [0] [0] [sentinel] [sentinel] [0]
           Refl Refl Refl Refl Refl rowsRev)
  where
    RowTuple : Type
    RowTuple = (Int32, Int32, Maybe Int32, Maybe Int32, Int32)

    packCols :
      {0 rIdx : Bits64} -> {0 mIdx : UIRModule} ->
      (rVal : Bits64) -> (0 rEq : rVal = rIdx) -> (spans : List FnSpan) -> (sent : Int32) ->
      (n : Nat) ->
      (meta : List RowEntry) -> (0 mEq : length meta = n) ->
      (ops, ws, ls, rs, zs : List Int32) ->
      (0 opEq : length ops = S n) -> (0 wEq : length ws = S n) ->
      (0 lEq : length ls = S n) -> (0 rEqL : length rs = S n) ->
      (0 zEq : length zs = S n) ->
      List (RowEntry, RowTuple) -> ColumnBatch rIdx mIdx
    packCols rVal rEq spans _ n meta mEq ops ws ls rs zs opEq wEq lEq rEqL zEq [] =
      MkColumnBatch rVal rEq spans n
        (vecOfLen meta mEq)
        (vecOfLen ops opEq)
        (vecOfLen ws wEq)
        (vecOfLen ls lEq)
        (vecOfLen rs rEqL)
        (vecOfLen zs zEq)
    packCols rVal rEq spans sent n meta mEq ops ws ls rs zs opEq wEq lEq rEqL zEq ((entry, (t, w, l, r, z)) :: rest) =
      packCols rVal rEq spans sent (S n)
        (entry :: meta) (cong S mEq)
        (t :: ops) (w :: ws) (fromMaybe sent l :: ls) (fromMaybe sent r :: rs) (z :: zs)
        (cong S opEq) (cong S wEq) (cong S lEq) (cong S rEqL) (cong S zEq)
        rest

    numberNodes : Nat -> List UOpNode -> List (UOpId, Int32) -> (Nat, List (UOpId, Int32))
    numberNodes c [] acc = (c, acc)
    numberNodes c (nd :: ns) acc = numberNodes (S c) ns ((nd.nodeId, cast c) :: acc)

    numberArgs : Nat -> List BlockArg -> List (UOpId, Int32) -> (Nat, List (UOpId, Int32))
    numberArgs c [] acc = (c, acc)
    numberArgs c (a :: as) acc = numberArgs (S c) as ((a.argId, cast c) :: acc)

    encodeFn : Nat -> CheckedBody PhPostArrays (linkedDeclarations lp) ->
               List (RowEntry, RowTuple) ->
               (FnSpan, Nat, List (RowEntry, RowTuple))
    encodeFn cursor cb rowsAcc =
      let fg            = checkedGraph cb
          fid           = fg.fnId
          fnNodes       = fg.nodes
          fnArgs        = concatMap (.args) fg.regions
          (nodeEnd, p1) = numberNodes cursor fnNodes []
          (endRow, p2)  = numberArgs nodeEnd fnArgs p1
          sp            = MkFnSpan fid cursor nodeEnd endRow
          rowOf         = byIdFromPairsWithSize (minus endRow cursor) p2
          pushNode = \acc, n =>
            let lhs = case n.src of (a :: _) => atId a rowOf; [] => Nothing
                rhs = case n.src of (_ :: b :: _) => atId b rowOf; _ => Nothing
                row = ( if isEligibleAdd cb n then the Int32 1 else 0
                      , intTypeCode n.ty, lhs, rhs
                      , if isZeroIntConst n then the Int32 1 else 0 )
            in (MkRowEntry fid n.nodeId sp, row) :: acc
          pushArg  = \acc, a =>
            (MkRowEntry fid a.argId sp, (the Int32 0, intTypeCode a.argTy, Nothing, Nothing, the Int32 0)) :: acc
          withNodes = foldl pushNode rowsAcc fnNodes
          withArgs  = foldl pushArg withNodes fnArgs
      in (sp, endRow, withArgs)

    go : Nat -> SS.SortedSet FnId -> List FnSpan -> List (RowEntry, RowTuple) ->
         List (CheckedBody PhPostArrays (linkedDeclarations lp)) ->
         Either BatchError (List FnSpan, Nat, List (RowEntry, RowTuple))
    go cursor _ spans rowsRev [] = Right (spans, cursor, rowsRev)
    go cursor seen spans rowsRev (cb :: rest) = do
      let fid = (checkedGraph cb).fnId
      when (SS.contains fid seen) (Left (BatchDuplicateFn fid))
      let (sp, endRow, rowsRev') = encodeFn cursor cb rowsRev
      go endRow (SS.insert fid seen) (sp :: spans) rowsRev' rest

||| Dense 1-to-1 OPTIONAL integer add-zero discovery kernel built solely via
||| `UOp.Schedule.Apply` checked constructors using `ArgumentRows` so one
||| compiled Metal/PTX pipeline is reusable across every batch size `N`.
||| Clamps indirect gathers into `[0, nRows]` (mapping out-of-range indices to
||| the trailing sentinel slot `nRows`, where `intWidth[nRows] == 0` and
||| `isZeroInt[nRows] == 0`) and requires BOTH operands' packed width+signedness
||| codes to equal the add node's code (`lw == w && rw == w`).
||| Canonical tie-break matches `UOp.Pass.Rewrite.Pure`:
|||   rhs zero -> 1 (keep lhsRow), else lhs zero -> 2 (keep rhsRow), else 0.
export
addZeroBatchGraph : FnGraph
addZeroBatchGraph =
  let arrI = TLArray 1 i32T
  in arrayKernel "gpucc_add_zero_batch" ArgumentRows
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
         zero64 <- emitI64 0 r
         lrNeg  <- emitAlu AluSLt TBool r [lr64, zero64]
         lrHi   <- emitAlu AluSLt TBool r [nRows, lr64]
         lrLo   <- emitWhere i64T r lrNeg nRows lr64
         lrSafe <- emitWhere i64T r lrHi  nRows lrLo
         rrNeg  <- emitAlu AluSLt TBool r [rr64, zero64]
         rrHi   <- emitAlu AluSLt TBool r [nRows, rr64]
         rrLo   <- emitWhere i64T r rrNeg nRows rr64
         rrSafe <- emitWhere i64T r rrHi  nRows rrLo
         lz <- emitLoad i32T r isZ  lrSafe
         rz <- emitLoad i32T r isZ  rrSafe
         lw <- emitLoad i32T r intW lrSafe
         rw <- emitLoad i32T r intW rrSafe
         opOk   <- emitAlu AluEq TBool r [op, c1.ref]
         lwOk   <- emitAlu AluEq TBool r [lw, w]
         rwOk   <- emitAlu AluEq TBool r [rw, w]
         bothW  <- emitBoolAnd r lwOk rwOk
         baseOk <- emitBoolAnd r opOk bothW
         rzOk   <- emitAlu AluEq TBool r [rz, c1.ref]
         lzOk   <- emitAlu AluEq TBool r [lz, c1.ref]
         rMatch <- emitBoolAnd r baseOk rzOk
         lMatch <- emitBoolAnd r baseOk lzOk
         lSel <- emitWhere i32T r lMatch c2.ref c0.ref
         code <- emitWhere i32T r rMatch c1.ref lSel
         st   <- emitStore r out i code
         globalRange rootId r nRows ix [op, w, lr, rr, lz, rz, lw, rw, st] []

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

fnvNamedInt32Vec : {n : Nat} -> Bits64 -> String -> AC.Vector n Int32 -> Bits64
fnvNamedInt32Vec {n} h0 name col =
  AC.foldlArray fnvInt32LE (fnvNameAndLen h0 name (n * 4)) col

fnvNamedInt32List : Bits64 -> String -> List Int32 -> Bits64
fnvNamedInt32List h0 name xs =
  foldl fnvInt32LE (fnvNameAndLen h0 name (length xs * 4)) xs

||| Exact byte-for-byte FNV-1a fingerprint matching `Runner.mm::hashNamedBuffers`
||| over the 5 canonical input buffers sorted lexicographically by id:
||| `intWidth`, `isZeroInt`, `lhsRow`, `opTag`, `rhsRow`.
export
columnInputsHash : ColumnBatch rev m -> Bits64
columnInputsHash b =
  let h1 = fnvNamedInt32Vec fnvOffset64 "intWidth"  (batchIntWidth b)
      h2 = fnvNamedInt32Vec h1          "isZeroInt" (batchIsZeroInt b)
      h3 = fnvNamedInt32Vec h2          "lhsRow"    (batchLhsRow b)
      h4 = fnvNamedInt32Vec h3          "opTag"     (batchOpTag b)
  in fnvNamedInt32Vec h4 "rhsRow" (batchRhsRow b)

||| Exact byte-for-byte FNV-1a fingerprint matching `Runner.mm::hashNamedBuffers`
||| over the single canonical completed output buffer `"out"`.
export
outputSlotsHash : List Int32 -> Bits64
outputSlotsHash = fnvNamedInt32List fnvOffset64 "out"

||| Deterministic 64-bit FNV-1a fingerprint assisting comparison of a batch's
||| revision, function spans, row metadata, and aligned column contents.
export
columnBatchDigest : ColumnBatch rev m -> Bits64
columnBatchDigest b =
  let h0 = mix64 (mix64 (mix64 0xcbf29ce484222325 (batchRevision b)) (cast (batchDefCount b)))
                 (cast (length (batchFnSpans b)))
      h1 = foldl (\h, sp => mix64 (mix64 (mix64 (mix64 h (cast sp.fnId.ordinal)) (cast sp.startRow)) (cast sp.nodeEnd)) (cast sp.endRow))
                 (mix64 h0 0x1111111111111111) (batchFnSpans b)
      h2 = AC.foldlArray (\h, rm => mix64 (mix64 h (cast rm.fnId.ordinal)) (cast rm.defId.ordinal))
                         (mix64 h1 0x2222222222222222) (batchRowMeta b)
      hCol : Bits64 -> AC.Vector (S (batchDefCount b)) Int32 -> Bits64
      hCol h0c col = AC.foldlArray (\h, v => mix64 h (cast {to = Bits64} (cast {to = Integer} v))) (mix64 h0c 0x9e3779b97f4a7c15) col
  in hCol (hCol (hCol (hCol (hCol (mix64 h2 0x3333333333333333) (batchOpTag b)) (batchIntWidth b)) (batchLhsRow b)) (batchRhsRow b)) (batchIsZeroInt b)

export
isHex64 : String -> Bool
isHex64 s =
  let cs = unpack s
      isHexLower = \c => (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')
  in length cs == 64 && all isHexLower cs && any (/= '0') cs

hexDigitVal : Char -> Maybe Bits64
hexDigitVal c =
  if c >= '0' && c <= '9' then Just (cast (ord c - ord '0'))
  else if c >= 'a' && c <= 'f' then Just (cast (10 + ord c - ord 'a'))
  else if c >= 'A' && c <= 'F' then Just (cast (10 + ord c - ord 'A'))
  else Nothing

parseBoundedDec : Maybe Integer -> Maybe Integer -> String -> Maybe Integer
parseBoundedDec lo hi s =
  let cs = unpack s
  in if null cs || not (all isDigit cs) then Nothing
     else case parseInteger {a = Integer} s of
       Just n => if maybe True (n >=) lo && maybe True (n <=) hi then Just n else Nothing
       Nothing => Nothing

export
parseBatchNat : String -> Maybe Nat
parseBatchNat = map cast . parseBoundedDec (Just 0) Nothing

export
parseBatchBits64 : String -> Maybe Bits64
parseBatchBits64 = map cast . parseBoundedDec (Just 0) (Just 18446744073709551615)

hexLowerDigitVal : Char -> Maybe Bits64
hexLowerDigitVal c =
  if c >= '0' && c <= '9' then Just (cast (ord c - ord '0'))
  else if c >= 'a' && c <= 'f' then Just (cast (10 + ord c - ord 'a'))
  else Nothing

export
parseBatchHexBits64 : String -> Maybe Bits64
parseBatchHexBits64 s = case unpack s of
  '0' :: 'x' :: ds@(_ :: _) =>
    if length ds > 16 then Nothing else foldHex 0 ds
  _ => Nothing
  where
    foldHex : Bits64 -> List Char -> Maybe Bits64
    foldHex acc [] = Just acc
    foldHex acc (c :: cs) = do
      d <- hexDigitVal c
      foldHex (acc * 16 + d) cs

export
parseHex16Lower : String -> Maybe Bits64
parseHex16Lower s = case unpack s of
  '0' :: 'x' :: ds =>
    if length ds /= 16 then Nothing else foldHex 0 ds
  _ => Nothing
  where
    foldHex : Bits64 -> List Char -> Maybe Bits64
    foldHex acc [] = Just acc
    foldHex acc (c :: cs) = do
      d <- hexLowerDigitVal c
      foldHex (acc * 16 + d) cs

parseGrantCode : String -> Maybe FpContract
parseGrantCode s = do
  n <- parseBatchNat s
  if n > 255 then Nothing else fpFromCode (cast n)

pow10Double : Nat -> Double
pow10Double Z = 1.0
pow10Double (S k) = 10.0 * pow10Double k

parseDecimalDouble : String -> Maybe Double
parseDecimalDouble s = case forget (Data.String.split (== '.') s) of
  [whole] =>
    if length (unpack whole) > 18 then Nothing
    else cast <$> parseBoundedDec (Just 0) (Just 999999999999999999) whole
  [whole, frac] =>
    if length (unpack whole) > 18 || length (unpack frac) > 12 then Nothing
    else do
      w <- parseBoundedDec (Just 0) (Just 999999999999999999) whole
      f <- parseBoundedDec (Just 0) Nothing frac
      Just (cast w + cast f / pow10Double (length (unpack frac)))
  _ => Nothing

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

||| Sealed pin extracted from a verified installed `plan.gpup` binary
||| (and its commit destination). Constructor is private: only
||| `verifyInstalledPlanPin` (called by `Array.Device.GpuPlan` or controls)
||| can construct it.
export
data InstalledPlanPin : Type where
  MkInstalledPlanPin :
    (profile        : GpuProfileId) ->
    (grant          : FpContract) ->
    (planDigest     : String) ->
    (requestsDigest : String) ->
    (buildDigest    : String) ->
    (dispatches     : Nat) ->
    (rowCount       : Nat) ->
    (h2dBytes       : Nat) ->
    (d2hBytes       : Nat) ->
    (destination    : String) ->
    InstalledPlanPin

export planProfile        : InstalledPlanPin -> GpuProfileId
planProfile (MkInstalledPlanPin p _ _ _ _ _ _ _ _ _) = p

export planGrant          : InstalledPlanPin -> FpContract
planGrant (MkInstalledPlanPin _ g _ _ _ _ _ _ _ _) = g

export planPlanDigest     : InstalledPlanPin -> String
planPlanDigest (MkInstalledPlanPin _ _ d _ _ _ _ _ _ _) = d

export planRequestsDigest : InstalledPlanPin -> String
planRequestsDigest (MkInstalledPlanPin _ _ _ d _ _ _ _ _ _) = d

export planBuildDigest    : InstalledPlanPin -> String
planBuildDigest (MkInstalledPlanPin _ _ _ _ d _ _ _ _ _) = d

export planDispatches     : InstalledPlanPin -> Nat
planDispatches (MkInstalledPlanPin _ _ _ _ _ k _ _ _ _) = k

export planRowCount       : InstalledPlanPin -> Nat
planRowCount (MkInstalledPlanPin _ _ _ _ _ _ n _ _ _) = n

export planH2dBytes       : InstalledPlanPin -> Nat
planH2dBytes (MkInstalledPlanPin _ _ _ _ _ _ _ h _ _) = h

export planD2hBytes       : InstalledPlanPin -> Nat
planD2hBytes (MkInstalledPlanPin _ _ _ _ _ _ _ _ d _) = d

export planDestination    : InstalledPlanPin -> String
planDestination (MkInstalledPlanPin _ _ _ _ _ _ _ _ _ dst) = dst

export
Eq InstalledPlanPin where
  a == b = planProfile a == planProfile b
        && planGrant a == planGrant b
        && planPlanDigest a == planPlanDigest b
        && planRequestsDigest a == planRequestsDigest b
        && planBuildDigest a == planBuildDigest b
        && planDispatches a == planDispatches b
        && planRowCount a == planRowCount b
        && planH2dBytes a == planH2dBytes b
        && planD2hBytes a == planD2hBytes b
        && planDestination a == planDestination b

export
Show InstalledPlanPin where
  show p = "InstalledPlanPin(profile=" ++ show (planProfile p)
        ++ ", grant=" ++ fpContractName (planGrant p)
        ++ ", plan=" ++ planPlanDigest p
        ++ ", requests=" ++ planRequestsDigest p
        ++ ", build=" ++ planBuildDigest p
        ++ ", dispatches=" ++ show (planDispatches p)
        ++ ", rows=" ++ show (planRowCount p)
        ++ ", h2d=" ++ show (planH2dBytes p)
        ++ ", d2h=" ++ show (planD2hBytes p)
        ++ ", dst=" ++ planDestination p ++ ")"

validDestination : String -> Bool
validDestination s =
  let cs = unpack s
  in not (null cs) && all (\c => c /= '\0' && c /= '\t' && c /= '\n' && c /= '\r') cs

||| Sole issuer of `InstalledPlanPin`. Enforces valid 64-hex digests, strict
||| `fpContractStrict` grant, single dispatch (`dispatches == 1`), positive
||| bounded row count, exact H2D/D2H byte counts, and clean destination string.
export
verifyInstalledPlanPin :
  (profile : GpuProfileId) -> (grant : FpContract) ->
  (planDigest, requestsDigest, buildDigest : String) ->
  (dispatches, rowCount, h2dBytes, d2hBytes : Nat) ->
  (destination : String) ->
  Either BatchError InstalledPlanPin
verifyInstalledPlanPin profile grant planDig reqDig bldDig dispatches rowCount h2d d2h dst = do
  when (not (isHex64 planDig)) (Left (BatchBadDigest PlanDigest))
  when (not (isHex64 reqDig))  (Left (BatchBadDigest RequestsDigest))
  when (not (isHex64 bldDig))  (Left (BatchBadDigest BuildDigest))
  when (grant /= fpContractStrict) (Left (BatchWrongGrant fpContractStrict grant))
  when (dispatches /= 1) (Left (BatchWrongDispatchCount 1 dispatches))
  when (rowCount == 0) (Left (BatchRowCountMismatch 1 0))
  when (rowCount >= 2147483647) (Left (BatchRowOverflow rowCount))
  let expH2d = expectedAddZeroH2dBytes rowCount
      expD2h = expectedAddZeroD2hBytes rowCount
  when (h2d /= expH2d || d2h /= expD2h)
       (Left (BatchTransferBytesMismatch expH2d h2d expD2h d2h))
  when (not (validDestination dst)) (Left (BatchInvalidPlan "invalid destination path"))
  Right (MkInstalledPlanPin profile grant planDig reqDig bldDig dispatches rowCount h2d d2h dst)

parseJobField : (String -> Maybe a) -> String -> String -> Either BatchError a
parseJobField parse msg s = maybe (Left (BatchMalformedJob msg)) Right (parse s)

parseTsvSingleRow : String -> String -> String -> String -> Either BatchError (List String)
parseTsvSingleRow expectedHdr hdrErr rowErr txt = case filter (/= "") (lines txt) of
  [hdr, row] =>
    if hdr /= expectedHdr then Left (BatchMalformedJob hdrErr)
    else Right (forget (Data.String.split (== '\t') row))
  _ => Left (BatchMalformedJob rowErr)

||| The sealed job retains its installed pin. The profile, grant, plan
||| identities, shape and destination all come from that same index.
export
data ExpectedDispatchJob : (0 plan : InstalledPlanPin) -> (0 rev : Bits64) -> (0 m : UIRModule) -> Type where
  MkExpectedDispatchJob :
    (pin : InstalledPlanPin) -> (revisionId, registryId : Bits64) ->
    (expectedDispatchOrdinal : Nat) -> (inputsHash, batchDigest : Bits64) ->
    (0 revEq : revisionId = rev) -> ExpectedDispatchJob pin rev m

jobPin : ExpectedDispatchJob plan rev m -> InstalledPlanPin
jobPin (MkExpectedDispatchJob p _ _ _ _ _ _) = p

export jobRevisionId : ExpectedDispatchJob plan rev m -> Bits64
jobRevisionId (MkExpectedDispatchJob _ r _ _ _ _ _) = r

export jobRegistryId : ExpectedDispatchJob plan rev m -> Bits64
jobRegistryId (MkExpectedDispatchJob _ _ r _ _ _ _) = r

export jobExpectedOrdinal : ExpectedDispatchJob plan rev m -> Nat
jobExpectedOrdinal (MkExpectedDispatchJob _ _ _ o _ _ _) = o

export jobInputsHash : ExpectedDispatchJob plan rev m -> Bits64
jobInputsHash (MkExpectedDispatchJob _ _ _ _ h _ _) = h

export jobBatchDigest : ExpectedDispatchJob plan rev m -> Bits64
jobBatchDigest (MkExpectedDispatchJob _ _ _ _ _ d _) = d

0 jobRevisionEq : (j : ExpectedDispatchJob plan rev m) -> jobRevisionId j = rev
jobRevisionEq (MkExpectedDispatchJob _ _ _ _ _ _ prf) = prf

0 jobPinEq : (j : ExpectedDispatchJob plan rev m) -> jobPin j = plan
jobPinEq (MkExpectedDispatchJob _ _ _ _ _ _ _) = Refl

export
Eq (ExpectedDispatchJob plan rev m) where
  a == b = jobPin a == jobPin b
        && jobRevisionId a == jobRevisionId b
        && jobRegistryId a == jobRegistryId b
        && jobExpectedOrdinal a == jobExpectedOrdinal b
        && jobInputsHash a == jobInputsHash b
        && jobBatchDigest a == jobBatchDigest b

export
Show (ExpectedDispatchJob plan rev m) where
  show j = let pin = jobPin j in
    "ExpectedDispatchJob(rev=" ++ show (jobRevisionId j)
        ++ ", device=" ++ show (planProfile pin)
        ++ ", grant=" ++ fpContractName (planGrant pin)
        ++ ", reg=" ++ hex16 (jobRegistryId j)
        ++ ", ord=" ++ show (jobExpectedOrdinal j)
        ++ ", dispatches=" ++ show (planDispatches pin)
        ++ ", rows=" ++ show (planRowCount pin)
        ++ ", dst=" ++ planDestination pin ++ ")"

export
expectedAddZeroJob :
  {0 rev : Bits64} -> {0 m : UIRModule} ->
  (plan : InstalledPlanPin) ->
  (registryId : Bits64) ->
  (expectedDispatchOrdinal : Nat) ->
  (batch : ColumnBatch rev m) ->
  Either BatchError (ExpectedDispatchJob plan rev m)
expectedAddZeroJob plan reg ord batch = do
  when (reg == 0) (Left (BatchWrongRegistry 1 0))
  when (ord == 0) (Left BatchMissingDispatch)
  let n = batchDefCount batch
  when (n /= planRowCount plan) (Left (BatchRowCountMismatch (planRowCount plan) n))
  Right (MkExpectedDispatchJob plan (batchRevision batch) reg ord
            (columnInputsHash batch) (columnBatchDigest batch) (batchRevisionEq batch))

export
expectedJobHeader : String
expectedJobHeader =
  "revision_id\tdevice_target\tgrant\tregistry_id\tdispatch_ordinal\texpected_dispatches\tplan_digest\trequests_digest\tbuild_digest\trow_count\th2d_bytes\td2h_bytes\tinputs_hash\tbatch_digest\tdestination\tdispatch_status"

export
formatExpectedJobTsv : ExpectedDispatchJob plan rev m -> String
formatExpectedJobTsv j =
  let pin = jobPin j in
  expectedJobHeader ++ "\n"
  ++ joinBy "\t"
       [ show (jobRevisionId j), show (planProfile pin), show (fpCode (planGrant pin))
       , hex16 (jobRegistryId j), show (jobExpectedOrdinal j), show (planDispatches pin)
       , planPlanDigest pin, planRequestsDigest pin, planBuildDigest pin
       , show (planRowCount pin), show (planH2dBytes pin), show (planD2hBytes pin)
       , hex16 (jobInputsHash j), hex16 (jobBatchDigest j), planDestination pin, "PREPARED_UNRUN" ]
  ++ "\n"

||| Strictly parse a 16-column job TSV and bind every single field against the
||| installed validated `plan` and live `batch` before returning a sealed
||| `ExpectedDispatchJob plan rev m`.
export
parseBoundExpectedJobTsv :
  {0 rev : Bits64} -> {0 m : UIRModule} ->
  (plan : InstalledPlanPin) ->
  (batch : ColumnBatch rev m) ->
  String ->
  Either BatchError (ExpectedDispatchJob plan rev m)
parseBoundExpectedJobTsv plan batch txt = do
  cols <- parseTsvSingleRow expectedJobHeader "header mismatch" "expected header and single job row" txt
  case cols of
    [revS, devS, grS, regS, ordS, dspS, planS, reqS, bldS, rowsS, h2dS, d2hS, inHS, digS, dstS, "PREPARED_UNRUN"] => do
      revVal <- parseJobField parseBatchBits64    "invalid revision_id"         revS
      dev    <- parseJobField parseGpuProfile     "invalid device_target"       devS
      grant  <- parseJobField parseGrantCode      "invalid grant"               grS
      reg    <- parseJobField parseBatchHexBits64 "invalid registry_id"         regS
      ord    <- parseJobField parseBatchNat       "invalid dispatch_ordinal"    ordS
      expDsp <- parseJobField parseBatchNat       "invalid expected_dispatches" dspS
      when (not (isHex64 planS)) (Left (BatchMalformedJob "invalid plan_digest"))
      when (not (isHex64 reqS))  (Left (BatchMalformedJob "invalid requests_digest"))
      when (not (isHex64 bldS))  (Left (BatchMalformedJob "invalid build_digest"))
      rows   <- parseJobField parseBatchNat       "invalid row_count"           rowsS
      h2d    <- parseJobField parseBatchNat       "invalid h2d_bytes"           h2dS
      d2h    <- parseJobField parseBatchNat       "invalid d2h_bytes"           d2hS
      inH    <- parseJobField parseHex16Lower     "invalid inputs_hash"         inHS
      dig    <- parseJobField parseHex16Lower     "invalid batch_digest"        digS
      when (not (validDestination dstS)) (Left (BatchMalformedJob "invalid destination"))
      Yes _ <- pure (decEq revVal (batchRevision batch))
        | No _ => Left (BatchStaleRevision (batchRevision batch) revVal)
      Yes _ <- pure (decEq dev (planProfile plan))
        | No _ => Left (BatchWrongDevice (planProfile plan) dev)
      when (grant /= planGrant plan) (Left (BatchWrongGrant (planGrant plan) grant))
      when (reg == 0) (Left (BatchWrongRegistry 1 0))
      when (ord == 0) (Left BatchMissingDispatch)
      Yes _ <- pure (decEq expDsp (planDispatches plan))
        | No _ => Left (BatchWrongDispatchCount (planDispatches plan) expDsp)
      when (planS /= planPlanDigest plan)     (Left (BatchBadDigest PlanDigest))
      when (reqS  /= planRequestsDigest plan) (Left (BatchBadDigest RequestsDigest))
      when (bldS  /= planBuildDigest plan)    (Left (BatchBadDigest BuildDigest))
      when (rows /= planRowCount plan)        (Left (BatchRowCountMismatch (planRowCount plan) rows))
      when (rows /= batchDefCount batch)      (Left (BatchRowCountMismatch (batchDefCount batch) rows))
      when (h2d /= planH2dBytes plan || d2h /= planD2hBytes plan)
           (Left (BatchTransferBytesMismatch (planH2dBytes plan) h2d (planD2hBytes plan) d2h))
      job <- expectedAddZeroJob plan reg ord batch
      when (inH /= jobInputsHash job) (Left (BatchInputMismatch (jobInputsHash job) inH))
      when (dig /= jobBatchDigest job) (Left (BatchInputMismatch (jobBatchDigest job) dig))
      when (dstS /= planDestination plan) (Left (BatchWrongDestination (planDestination plan) dstS))
      Right job
    _ => Left (BatchMalformedJob "expected 16 tab-separated columns ending in PREPARED_UNRUN")

||| Sealed runner receipt parsed strictly from `Runner.mm`'s `[receipt]` line.
||| Constructor is private: only `parseRunnerReceipt` can build it.
export
data ObservedDispatchReceipt : Type where
  MkObservedDispatchReceipt :
    (deviceTarget      : GpuProfileId) ->
    (grant             : FpContract) ->
    (registryId        : Bits64) ->
    (planDigest        : String) ->
    (requestsDigest    : String) ->
    (buildDigest       : String) ->
    (dispatchOrdinal   : Nat) ->
    (dispatches        : Nat) ->
    (skippedEmpty      : Nat) ->
    (gpuStartSec       : Double) ->
    (gpuEndSec         : Double) ->
    (compileMs         : Double) ->
    (transferMs        : Double) ->
    (gpuMs             : Double) ->
    (readbackMs        : Double) ->
    (wallMs            : Double) ->
    (h2dBytes          : Nat) ->
    (d2hBytes          : Nat) ->
    (outputsDownloaded : Nat) ->
    (outputsTotal      : Nat) ->
    (inputsHash        : Bits64) ->
    (outputsHash       : Bits64) ->
    ObservedDispatchReceipt

export receiptDeviceTarget      : ObservedDispatchReceipt -> GpuProfileId
receiptDeviceTarget (MkObservedDispatchReceipt d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = d

export receiptGrant             : ObservedDispatchReceipt -> FpContract
receiptGrant (MkObservedDispatchReceipt _ g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = g

export receiptRegistryId        : ObservedDispatchReceipt -> Bits64
receiptRegistryId (MkObservedDispatchReceipt _ _ r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = r

export receiptPlanDigest        : ObservedDispatchReceipt -> String
receiptPlanDigest (MkObservedDispatchReceipt _ _ _ p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = p

export receiptRequestsDigest    : ObservedDispatchReceipt -> String
receiptRequestsDigest (MkObservedDispatchReceipt _ _ _ _ r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = r

export receiptBuildDigest       : ObservedDispatchReceipt -> String
receiptBuildDigest (MkObservedDispatchReceipt _ _ _ _ _ b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = b

export receiptDispatchOrdinal   : ObservedDispatchReceipt -> Nat
receiptDispatchOrdinal (MkObservedDispatchReceipt _ _ _ _ _ _ o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = o

export receiptDispatches        : ObservedDispatchReceipt -> Nat
receiptDispatches (MkObservedDispatchReceipt _ _ _ _ _ _ _ d _ _ _ _ _ _ _ _ _ _ _ _ _ _) = d

export receiptSkippedEmpty      : ObservedDispatchReceipt -> Nat
receiptSkippedEmpty (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ s _ _ _ _ _ _ _ _ _ _ _ _ _) = s

export receiptGpuStartSec       : ObservedDispatchReceipt -> Double
receiptGpuStartSec (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ _ _ _ _ _) = x

export receiptGpuEndSec         : ObservedDispatchReceipt -> Double
receiptGpuEndSec (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ _ _ _ _) = x

export receiptCompileMs         : ObservedDispatchReceipt -> Double
receiptCompileMs (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ _ _ _) = x

export receiptTransferMs        : ObservedDispatchReceipt -> Double
receiptTransferMs (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ _ _) = x

export receiptGpuMs             : ObservedDispatchReceipt -> Double
receiptGpuMs (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ _) = x

export receiptReadbackMs        : ObservedDispatchReceipt -> Double
receiptReadbackMs (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _) = x

export receiptWallMs            : ObservedDispatchReceipt -> Double
receiptWallMs (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _) = x

export receiptH2dBytes          : ObservedDispatchReceipt -> Nat
receiptH2dBytes (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _) = h

export receiptD2hBytes          : ObservedDispatchReceipt -> Nat
receiptD2hBytes (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ _ _) = d

export receiptOutputsDownloaded : ObservedDispatchReceipt -> Nat
receiptOutputsDownloaded (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dl _ _ _) = dl

export receiptOutputsTotal      : ObservedDispatchReceipt -> Nat
receiptOutputsTotal (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tot _ _) = tot

export receiptInputsHash        : ObservedDispatchReceipt -> Bits64
receiptInputsHash (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _) = h

export receiptOutputsHash       : ObservedDispatchReceipt -> Bits64
receiptOutputsHash (MkObservedDispatchReceipt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h) = h

export
Eq ObservedDispatchReceipt where
  a == b = receiptDeviceTarget a == receiptDeviceTarget b
        && receiptGrant a == receiptGrant b
        && receiptRegistryId a == receiptRegistryId b
        && receiptPlanDigest a == receiptPlanDigest b
        && receiptRequestsDigest a == receiptRequestsDigest b
        && receiptBuildDigest a == receiptBuildDigest b
        && receiptDispatchOrdinal a == receiptDispatchOrdinal b
        && receiptDispatches a == receiptDispatches b
        && receiptSkippedEmpty a == receiptSkippedEmpty b
        && receiptGpuStartSec a == receiptGpuStartSec b
        && receiptGpuEndSec a == receiptGpuEndSec b
        && receiptCompileMs a == receiptCompileMs b
        && receiptTransferMs a == receiptTransferMs b
        && receiptGpuMs a == receiptGpuMs b
        && receiptReadbackMs a == receiptReadbackMs b
        && receiptWallMs a == receiptWallMs b
        && receiptH2dBytes a == receiptH2dBytes b
        && receiptD2hBytes a == receiptD2hBytes b
        && receiptOutputsDownloaded a == receiptOutputsDownloaded b
        && receiptOutputsTotal a == receiptOutputsTotal b
        && receiptInputsHash a == receiptInputsHash b
        && receiptOutputsHash a == receiptOutputsHash b

export
Show ObservedDispatchReceipt where
  show o = "ObservedDispatchReceipt(target=" ++ show (receiptDeviceTarget o)
        ++ ", grant=" ++ fpContractName (receiptGrant o)
        ++ ", reg=" ++ hex16 (receiptRegistryId o)
        ++ ", ord=" ++ show (receiptDispatchOrdinal o)
        ++ ", dispatches=" ++ show (receiptDispatches o)
        ++ ", skipped=" ++ show (receiptSkippedEmpty o) ++ ")"

||| Sealed completed output observation derived strictly from the downloaded
||| output buffer via `observeBatchOutput`. Constructor is private so callers
||| cannot forge `observedRowCount`, `outputsHash`, or `firstUnclearedSentinel`.
export
data CompletedBatchOutput : Type where
  MkCompletedBatchOutput :
    (observedRowCount       : Nat) ->
    (observedOutBytes       : Nat) ->
    (outputsHash            : Bits64) ->
    (firstUnclearedSentinel : Maybe Nat) ->
    (rawSlots               : List Int32) ->
    CompletedBatchOutput

export completedRowCount      : CompletedBatchOutput -> Nat
completedRowCount (MkCompletedBatchOutput n _ _ _ _) = n

export completedOutBytes      : CompletedBatchOutput -> Nat
completedOutBytes (MkCompletedBatchOutput _ b _ _ _) = b

export completedOutputsHash   : CompletedBatchOutput -> Bits64
completedOutputsHash (MkCompletedBatchOutput _ _ h _ _) = h

export completedFirstSentinel : CompletedBatchOutput -> Maybe Nat
completedFirstSentinel (MkCompletedBatchOutput _ _ _ s _) = s

export completedRawSlots      : CompletedBatchOutput -> List Int32
completedRawSlots (MkCompletedBatchOutput _ _ _ _ rs) = rs

export
observeBatchOutput : List Int32 -> CompletedBatchOutput
observeBatchOutput raw =
  let n = length raw
  in MkCompletedBatchOutput n (expectedAddZeroD2hBytes n) (outputSlotsHash raw) (findSentinel 0 raw) raw
  where
    findSentinel : Nat -> List Int32 -> Maybe Nat
    findSentinel _ [] = Nothing
    findSentinel r (x :: xs) = if x == noWriteSentinel then Just r else findSentinel (S r) xs

splitKeyVal : String -> Either BatchError (String, String)
splitKeyVal tok = case break (== '=') (unpack tok) of
  (k@(_ :: _), '=' :: v@(_ :: _)) => Right (pack k, pack v)
  _ => Left (BatchMalformedReceipt ("invalid key=value token: " ++ tok))

allowedReceiptKeys : SS.SortedSet String
allowedReceiptKeys = SS.fromList
  [ "phase", "target", "registry_id", "plan", "requests", "build", "grant"
  , "dispatch_ordinal", "dispatches", "skipped_empty"
  , "gpu_start_s", "gpu_end_s", "compile_ms", "h2d_ms", "gpu_ms", "d2h_ms", "wall_ms"
  , "h2d", "d2h", "allocs", "compiles", "outputs", "inputs_hash", "outputs_hash" ]

parseReceiptKvs : List String -> SS.SortedSet String -> List (String, String) ->
                  Either BatchError (List (String, String))
parseReceiptKvs [] _ acc = Right (reverse acc)
parseReceiptKvs (tok :: rest) seen acc = do
  (k, v) <- splitKeyVal tok
  when (not (SS.contains k allowedReceiptKeys)) (Left (BatchMalformedReceipt ("unknown key: " ++ k)))
  when (SS.contains k seen) (Left (BatchMalformedReceipt ("duplicate key: " ++ k)))
  parseReceiptKvs rest (SS.insert k seen) ((k, v) :: acc)

reqReceiptKey : String -> List (String, String) -> Either BatchError String
reqReceiptKey k kvs = case lookup k kvs of
  Just v  => Right v
  Nothing => Left (BatchMalformedReceipt ("missing key: " ++ k))

parseOutputsPair : String -> Either BatchError (Nat, Nat)
parseOutputsPair outS = case forget (Data.String.split (== '/') outS) of
  [dlS, totS] => do
    Just dl  <- pure (parseBatchNat dlS)  | Nothing => Left (BatchMalformedReceipt "invalid outputs downloaded count")
    Just tot <- pure (parseBatchNat totS) | Nothing => Left (BatchMalformedReceipt "invalid outputs total count")
    Right (dl, tot)
  _ => Left (BatchMalformedReceipt "invalid outputs field")

checkPrepareMatchesExec : List (String, String) -> ObservedDispatchReceipt -> Either BatchError ()
checkPrepareMatchesExec kvs exec = do
  let reqField : {0 a : Type} -> String -> (String -> Maybe a) -> String -> Either BatchError a
      reqField k parse msg = reqReceiptKey k kvs >>= maybe (Left (BatchMalformedReceipt msg)) Right . parse
      reqTgt = \v => maybe (Left (BatchMalformedReceipt ("unsupported target: " ++ v))) Right (parseGpuProfile v)
  tgt    <- reqReceiptKey "target" kvs >>= reqTgt
  grant  <- reqField "grant"            parseGrantCode      "invalid prepare grant"
  reg    <- reqField "registry_id"      parseBatchHexBits64 "invalid prepare registry_id"
  planS  <- reqReceiptKey "plan" kvs
  reqS   <- reqReceiptKey "requests" kvs
  bldS   <- reqReceiptKey "build" kvs
  ord    <- reqField "dispatch_ordinal" parseBatchNat       "invalid prepare dispatch_ordinal"
  dsp    <- reqField "dispatches"       parseBatchNat       "invalid prepare dispatches"
  skip   <- reqField "skipped_empty"    parseBatchNat       "invalid prepare skipped_empty"
  _      <- reqField "gpu_start_s"      parseDecimalDouble  "invalid prepare gpu_start_s"
  _      <- reqField "gpu_end_s"        parseDecimalDouble  "invalid prepare gpu_end_s"
  _      <- reqField "compile_ms"       parseDecimalDouble  "invalid prepare compile_ms"
  _      <- reqField "h2d_ms"           parseDecimalDouble  "invalid prepare h2d_ms"
  _      <- reqField "gpu_ms"           parseDecimalDouble  "invalid prepare gpu_ms"
  _      <- reqField "d2h_ms"           parseDecimalDouble  "invalid prepare d2h_ms"
  _      <- reqField "wall_ms"          parseDecimalDouble  "invalid prepare wall_ms"
  h2d    <- reqField "h2d"              parseBatchNat       "invalid prepare h2d"
  d2h    <- reqField "d2h"              parseBatchNat       "invalid prepare d2h"
  _      <- reqField "allocs"           parseBatchNat       "invalid prepare allocs"
  _      <- reqField "compiles"         parseBatchNat       "invalid prepare compiles"
  inH    <- reqField "inputs_hash"      parseHex16Lower     "invalid prepare inputs_hash"
  outH   <- reqField "outputs_hash"     parseHex16Lower     "invalid prepare outputs_hash"
  (dl, tot) <- reqReceiptKey "outputs" kvs >>= parseOutputsPair
  when (tgt /= receiptDeviceTarget exec || grant /= receiptGrant exec
        || reg /= receiptRegistryId exec || planS /= receiptPlanDigest exec
        || reqS /= receiptRequestsDigest exec || bldS /= receiptBuildDigest exec
        || ord /= 0 || dsp /= 0 || skip /= 0 || dl /= 0 || tot /= receiptOutputsTotal exec
        || h2d /= 0 || d2h /= 0 || inH /= 0 || outH /= 0)
       (Left (BatchMalformedReceipt "prepare/execute metadata mismatch"))

||| Parse exact `[receipt] ...` lines emitted by `packages/device-hosts/Ml/Runner.mm`.
||| Takes ZERO expected arguments: rejects any line containing `PREPARED_UNRUN`,
||| rejects unknown or duplicate keys, requires exactly one `phase=execute` line
||| with `dispatches > 0`, `outputs=DL/TOT` (`1 <= DL == TOT`), and validates
||| any `phase=prepare` line against the execute line.
export
parseRunnerReceipt : String -> Either BatchError ObservedDispatchReceipt
parseRunnerReceipt txt = do
  (preps, execs) <- collect (lines txt) [] []
  case execs of
    []     => Left BatchMissingDispatch
    [kvs]  => do
      obs <- decodeExec kvs
      traverse_ (\p => checkPrepareMatchesExec p obs) preps
      Right obs
    _      => Left (BatchMalformedReceipt "ambiguous multiple execute receipts")
  where
    collect : List String -> List (List (String, String)) -> List (List (String, String)) ->
              Either BatchError (List (List (String, String)), List (List (String, String)))
    collect [] preps execs = Right (reverse preps, reverse execs)
    collect (line :: rest) preps execs =
      if isInfixOf "PREPARED_UNRUN" line
        then Left BatchMissingDispatch
        else case words line of
          "[receipt]" :: fields => do
            kvs <- parseReceiptKvs fields SS.empty []
            phase <- reqReceiptKey "phase" kvs
            case phase of
              "prepare" => collect rest (kvs :: preps) execs
              "execute" => collect rest preps (kvs :: execs)
              other     => Left (BatchMalformedReceipt ("unknown phase: " ++ other))
          _ => collect rest preps execs

    decodeExec : List (String, String) -> Either BatchError ObservedDispatchReceipt
    decodeExec kvs = do
      let reqField : {0 a : Type} -> String -> (String -> Maybe a) -> String -> Either BatchError a
          reqField k parse msg = reqReceiptKey k kvs >>= maybe (Left (BatchMalformedReceipt msg)) Right . parse
          reqTgt = \v => maybe (Left (BatchMalformedReceipt ("unsupported target: " ++ v))) Right (parseGpuProfile v)
      tgt    <- reqReceiptKey "target" kvs >>= reqTgt
      grant  <- reqField "grant"            parseGrantCode      "invalid grant"
      reg    <- reqField "registry_id"      parseBatchHexBits64 "invalid registry_id"
      planS  <- reqReceiptKey "plan" kvs
      reqS   <- reqReceiptKey "requests" kvs
      bldS   <- reqReceiptKey "build" kvs
      ord    <- reqField "dispatch_ordinal" parseBatchNat       "invalid dispatch_ordinal"
      dsp    <- reqField "dispatches"       parseBatchNat       "invalid dispatches"
      skip   <- reqField "skipped_empty"    parseBatchNat       "invalid skipped_empty"
      when (dsp == 0) (Left BatchMissingDispatch)
      stSec  <- reqField "gpu_start_s"      parseDecimalDouble  "invalid gpu_start_s"
      enSec  <- reqField "gpu_end_s"        parseDecimalDouble  "invalid gpu_end_s"
      cmpMs  <- reqField "compile_ms"       parseDecimalDouble  "invalid compile_ms"
      h2dMs  <- reqField "h2d_ms"           parseDecimalDouble  "invalid h2d_ms"
      gpuMs  <- reqField "gpu_ms"           parseDecimalDouble  "invalid gpu_ms"
      d2hMs  <- reqField "d2h_ms"           parseDecimalDouble  "invalid d2h_ms"
      wallMs <- reqField "wall_ms"          parseDecimalDouble  "invalid wall_ms"
      h2d    <- reqField "h2d"              parseBatchNat       "invalid h2d"
      d2h    <- reqField "d2h"              parseBatchNat       "invalid d2h"
      _      <- reqField "allocs"           parseBatchNat       "invalid allocs"
      _      <- reqField "compiles"         parseBatchNat       "invalid compiles"
      inH    <- reqField "inputs_hash"      parseHex16Lower     "invalid inputs_hash"
      outH   <- reqField "outputs_hash"     parseHex16Lower     "invalid outputs_hash"
      (dl, tot) <- reqReceiptKey "outputs" kvs >>= parseOutputsPair
      when (dl == 0 || dl /= tot) (Left (BatchMalformedReceipt "missing downloaded output"))
      Right (MkObservedDispatchReceipt tgt grant reg planS reqS bldS ord dsp skip stSec enSec cmpMs h2dMs gpuMs d2hMs wallMs h2d d2h dl tot inH outH)

||| Cross-boundary check joining a plan-bound expected dispatch job, indexed
||| column batch, actual runner observation, and sealed completed output buffer.
export
verifyDispatchCompletion :
  {0 plan : InstalledPlanPin} -> {0 rev : Bits64} -> {0 m : UIRModule} ->
  ExpectedDispatchJob plan rev m -> ColumnBatch rev m ->
  ObservedDispatchReceipt -> CompletedBatchOutput ->
  Either BatchError ()
verifyDispatchCompletion job batch obs completed = do
  let pin = jobPin job
      bLen = batchDefCount batch
  when (bLen /= planRowCount pin) (Left (BatchRowCountMismatch (planRowCount pin) bLen))
  let expH2d = expectedAddZeroH2dBytes (planRowCount pin)
      expD2h = expectedAddZeroD2hBytes (planRowCount pin)
  when (planH2dBytes pin /= expH2d || planD2hBytes pin /= expD2h)
       (Left (BatchTransferBytesMismatch expH2d (planH2dBytes pin) expD2h (planD2hBytes pin)))
  let actualDig = columnBatchDigest batch
      actualInH = columnInputsHash batch
  when (jobBatchDigest job /= actualDig) (Left (BatchInputMismatch (jobBatchDigest job) actualDig))
  when (jobInputsHash job /= actualInH) (Left (BatchInputMismatch (jobInputsHash job) actualInH))
  when (receiptDeviceTarget obs /= planProfile pin) (Left (BatchWrongDevice (planProfile pin) (receiptDeviceTarget obs)))
  when (receiptGrant obs /= planGrant pin) (Left (BatchWrongGrant (planGrant pin) (receiptGrant obs)))
  when (jobRegistryId job == 0 || receiptRegistryId obs /= jobRegistryId job) (Left (BatchWrongRegistry (jobRegistryId job) (receiptRegistryId obs)))
  when (not (isHex64 (planPlanDigest pin)) || receiptPlanDigest obs /= planPlanDigest pin) (Left (BatchBadDigest PlanDigest))
  when (not (isHex64 (planRequestsDigest pin)) || receiptRequestsDigest obs /= planRequestsDigest pin) (Left (BatchBadDigest RequestsDigest))
  when (not (isHex64 (planBuildDigest pin)) || receiptBuildDigest obs /= planBuildDigest pin) (Left (BatchBadDigest BuildDigest))
  when (jobExpectedOrdinal job == 0 || receiptDispatchOrdinal obs == 0 || receiptDispatches obs == 0) (Left BatchMissingDispatch)
  when (receiptDispatches obs /= planDispatches pin)
       (Left (BatchWrongDispatchCount (planDispatches pin) (receiptDispatches obs)))
  when (receiptSkippedEmpty obs /= 0)
       (Left (BatchWrongDispatchCount (planDispatches pin) (receiptDispatches obs)))
  when (receiptDispatchOrdinal obs /= jobExpectedOrdinal job)
       (Left (BatchWrongOrdinal (jobExpectedOrdinal job) (receiptDispatchOrdinal obs)))
  when (not (receiptGpuStartSec obs > 0.0 && receiptGpuEndSec obs > receiptGpuStartSec obs))
       (Left (BatchInvalidTimestamps (receiptGpuStartSec obs) (receiptGpuEndSec obs)))
  when (receiptOutputsDownloaded obs == 0 || receiptOutputsDownloaded obs /= receiptOutputsTotal obs)
       (Left (BatchMalformedReceipt "missing downloaded output"))
  when (receiptH2dBytes obs /= planH2dBytes pin || receiptD2hBytes obs /= planD2hBytes pin)
       (Left (BatchTransferBytesMismatch (planH2dBytes pin) (receiptH2dBytes obs) (planD2hBytes pin) (receiptD2hBytes obs)))
  when (receiptInputsHash obs == 0 || receiptInputsHash obs /= jobInputsHash job)
       (Left (BatchInputMismatch (jobInputsHash job) (receiptInputsHash obs)))
  when (completedRowCount completed /= planRowCount pin)
       (Left (BatchRowCountMismatch (planRowCount pin) (completedRowCount completed)))
  when (completedOutBytes completed /= receiptD2hBytes obs)
       (Left (BatchTransferBytesMismatch (planH2dBytes pin) (receiptH2dBytes obs) (receiptD2hBytes obs) (completedOutBytes completed)))
  when (receiptOutputsHash obs == 0 || completedOutputsHash completed /= receiptOutputsHash obs)
       (Left (BatchOutputMismatch (receiptOutputsHash obs) (completedOutputsHash completed)))
  case completedFirstSentinel completed of
    Just r  => Left (BatchSentinelUncleared r)
    Nothing => Right ()

||| One function-qualified candidate rewrite decoded from a checked GPU completion
||| or produced by the independent test-only CPU oracle.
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

-- Strictly private structural decoder called ONLY inside `checkCompletion`
-- after `verifyDispatchCompletion` succeeds. Rejects cross-function operand
-- rows, verifies both `sIdx` and `zIdx` `meta` owners, and enforces canonical
-- `0 + 0` tie-breaking (code 2 rejected when `sIdx` is also zero).
decodeProposalsInternal : ColumnBatch rev m -> List Int32 -> Either BatchError (List AddZeroProposal)
decodeProposalsInternal batch raw =
  go (batchDefCount batch) (batchRevision batch) (batchRowMeta batch) (batchLhsRow batch) (batchRhsRow batch) (batchIsZeroInt batch) 0 raw []
  where
    go : (bLen : Nat) -> Bits64 -> AC.Vector bLen RowEntry ->
         AC.Vector (S bLen) Int32 -> AC.Vector (S bLen) Int32 -> AC.Vector (S bLen) Int32 ->
         Nat -> List Int32 -> List AddZeroProposal -> Either BatchError (List AddZeroProposal)
    go _ _ _ _ _ _ _ [] acc = Right (reverse acc)
    go bLen bRev meta lhs rhs isZ r (c :: cs) acc =
      if c == 0 then go bLen bRev meta lhs rhs isZ (S r) cs acc
      else if c == 1 || c == 2 then do
          Just (MkRowEntry rowFn nid sp) <- pure (vecAt r meta) | Nothing => Left (BatchForgedRow r)
          when (r < sp.startRow || r >= sp.nodeEnd) (Left (BatchForgedRow r))
          when (rowFn /= sp.fnId) (Left (BatchWrongFunction sp.fnId rowFn))
          let (sCol, zCol) = if c == 1 then (lhs, rhs) else (rhs, lhs)
          Just sRow <- pure (vecAt r sCol) | Nothing => Left (BatchRowOutOfRange r bLen)
          Just zRow <- pure (vecAt r zCol) | Nothing => Left (BatchRowOutOfRange r bLen)
          when (sRow < 0 || zRow < 0) (Left (BatchRowOutOfRange r bLen))
          let sIdx : Nat = cast sRow
              zIdx : Nat = cast zRow
          when (sIdx < sp.startRow || sIdx >= sp.endRow) (Left (BatchCrossFunctionRow sIdx sp.fnId))
          when (zIdx < sp.startRow || zIdx >= sp.endRow) (Left (BatchCrossFunctionRow zIdx sp.fnId))
          Just (MkRowEntry sFn sid _) <- pure (vecAt sIdx meta)
            | Nothing => Left (BatchRowOutOfRange sIdx bLen)
          when (sFn /= sp.fnId) (Left (BatchWrongFunction sp.fnId sFn))
          Just (MkRowEntry zFn _ _) <- pure (vecAt zIdx meta)
            | Nothing => Left (BatchRowOutOfRange zIdx bLen)
          when (zFn /= sp.fnId) (Left (BatchWrongFunction sp.fnId zFn))
          when (c == 2 && vecAt sIdx isZ == Just 1 && vecAt zIdx isZ == Just 1)
            (Left (BatchInvalidCode r c))
          go bLen bRev meta lhs rhs isZ (S r) cs (MkAddZeroProposal bRev sp.fnId r nid sid (cast c) :: acc)
      else Left (BatchInvalidCode r c)

||| Only proposals decoded from the exact verified buffer survive at runtime.
||| The job, receipt and raw buffer are erased after checking and decoding.
export
data CheckedCompletion :
  (0 plan : InstalledPlanPin) -> (0 rev : Bits64) -> (0 dev : GpuProfileId) ->
  (0 m : UIRModule) -> (0 batch : ColumnBatch rev m) -> Type where
  MkCheckedCompletion :
    (0 job : ExpectedDispatchJob plan rev m) ->
    (0 obs : ObservedDispatchReceipt) ->
    (0 completed : CompletedBatchOutput) ->
    (decoded : List AddZeroProposal) ->
    (0 revEq : jobRevisionId job = rev) ->
    (0 devEq : planProfile (jobPin job) = dev) ->
    CheckedCompletion plan rev dev m batch

export checkedProposals : CheckedCompletion plan rev dev m batch -> List AddZeroProposal
checkedProposals (MkCheckedCompletion _ _ _ ps _ _) = ps

||| Sole boundary turning raw completed GPU output into a `CheckedCompletion`
||| bound to `plan`, `job`, `batch`, `obs`, and `completed`.
export
checkCompletion :
  {0 plan : InstalledPlanPin} -> {0 rev : Bits64} -> {0 m : UIRModule} ->
  (job : ExpectedDispatchJob plan rev m) ->
  (batch : ColumnBatch rev m) ->
  (obs : ObservedDispatchReceipt) ->
  (completed : CompletedBatchOutput) ->
  Either BatchError (CheckedCompletion plan rev (planProfile plan) m batch)
checkCompletion job batch obs completed = do
  verifyDispatchCompletion job batch obs completed
  decoded <- decodeProposalsInternal batch (completedRawSlots completed)
  Right (MkCheckedCompletion job obs completed decoded (jobRevisionEq job) (cong planProfile (jobPinEq job)))

||| Separate work accounting for one batched add-zero edit: measures input
||| edge count, HB2 04's `BatchEditMetrics` (exact compressed edge visits and
||| body rebuild count), and untouched bodies separately from total
||| input/output node counts.
public export
record BatchEditAccounting where
  constructor MkBatchEditAccounting
  inputEdges      : Nat
  editMetrics     : BatchEditMetrics
  untouchedBodies : Nat
  inputNodeCount  : Nat
  outputNodeCount : Nat

public export
Eq BatchEditAccounting where
  a == b = a.inputEdges == b.inputEdges
        && a.editMetrics.inputEdgeVisits == b.editMetrics.inputEdgeVisits
        && a.editMetrics.bodyRebuilds == b.editMetrics.bodyRebuilds
        && a.untouchedBodies == b.untouchedBodies
        && a.inputNodeCount == b.inputNodeCount
        && a.outputNodeCount == b.outputNodeCount

public export
Show BatchEditAccounting where
  show a = "BatchEditAccounting(edges=" ++ show a.inputEdges
        ++ ", visits=" ++ show a.editMetrics.inputEdgeVisits
        ++ ", rebuilds=" ++ show a.editMetrics.bodyRebuilds
        ++ ", untouched=" ++ show a.untouchedBodies
        ++ ", inNodes=" ++ show a.inputNodeCount
        ++ ", outNodes=" ++ show a.outputNodeCount ++ ")"

moduleNodeCount : List FnGraph -> Nat
moduleNodeCount = foldl (\acc, fg => acc + length fg.nodes) 0

||| Sealed candidate batch constructible ONLY by `validateProposalsForEditor`
||| from a `CheckedCompletion rev dev m batch` and the exact matching
||| `LinkedProof PhPostArrays imports m`. Retains the exact `BodyRevision`,
||| post-edit `LinkedProof`, and separate `BatchEditAccounting` produced by
||| `UOp.Pass.Body.editAddZeroBatchMeasured`.
export
data ValidatedAddZeroBatch :
  (0 imports : RustRegistry) -> (0 rev : Bits64) -> (0 dev : GpuProfileId) ->
  (0 m : UIRModule) -> Type where
  MkValidatedAddZeroBatch :
    (bodyRev    : BodyRevision PhPostArrays (\_ => ()) m.fns) ->
    (linked     : LinkedProof PhPostArrays imports (revisedModule m bodyRev)) ->
    (accounting : BatchEditAccounting) ->
    ValidatedAddZeroBatch imports rev dev m

export
validatedAccounting : ValidatedAddZeroBatch imports rev dev m -> BatchEditAccounting
validatedAccounting (MkValidatedAddZeroBatch _ _ acc) = acc

export
validatedRevision : ValidatedAddZeroBatch imports rev dev m -> BodyRevision PhPostArrays (\_ => ()) m.fns
validatedRevision (MkValidatedAddZeroBatch r _ _) = r

||| Sole validator hook: accepts ONLY a sealed `CheckedCompletion rev dev m batch`
||| over the exact matching `(m, lp)` (no separate caller-supplied proposal
||| list!). Groups decoded raw `(nodeId, survivingOperand)` requests by function
||| enforcing canonical strictly increasing row order and non-reappearing `FnId`,
||| then delegates ALL semantic validation, single-pass compressed graph
||| replacement, and sparse verification exclusively to HB2 04's shared
||| `UOp.Pass.Body.editAddZeroBatchMeasured`. Zero duplicate validation, zero duplicate
||| body walker, zero per-row graph copy.
export
validateProposalsForEditor :
  {0 imports : RustRegistry} -> {0 plan : InstalledPlanPin} -> {0 rev : Bits64} -> {0 dev : GpuProfileId} ->
  (m : UIRModule) -> (lp : LinkedProof PhPostArrays imports m) ->
  {0 batch : ColumnBatch rev m} ->
  CheckedCompletion plan rev dev m batch ->
  Either BatchError (ValidatedAddZeroBatch imports rev dev m)
validateProposalsForEditor m lp (MkCheckedCompletion _ _ _ props _ _) = do
  (fnList, totalEdges) <- groupProps Nothing SS.empty Nothing [] 0 props
  let reqMap = byIdFromPairsWithSize (length fnList) fnList
      requestsFor : CheckedBody PhPostArrays (linkedDeclarations lp) -> List AddZeroRequest
      requestsFor cb = fromMaybe [] (atId (checkedGraph cb).fnId reqMap)
  (bodyRev ** (lp', metrics)) <- mapFst BatchVerify (editAddZeroBatchMeasured PhPostArrays m lp requestsFor)
  let totalFns   = length bodyRev.bodies
      untouched  = minus totalFns metrics.bodyRebuilds
      inNodes    = moduleNodeCount m.fns
      outNodes   = moduleNodeCount bodyRev.bodies
      accounting = MkBatchEditAccounting totalEdges metrics untouched inNodes outNodes
  Right (MkValidatedAddZeroBatch bodyRev lp' accounting)
  where
    flush : Maybe (FnId, List AddZeroRequest) ->
            List (FnId, List AddZeroRequest) ->
            List (FnId, List AddZeroRequest)
    flush Nothing acc = acc
    flush (Just (fid, reqsRev)) acc = (fid, reverse reqsRev) :: acc

    checkRowOrder : Maybe Nat -> Nat -> Either BatchError ()
    checkRowOrder Nothing _ = Right ()
    checkRowOrder (Just prev) cur =
      if cur == prev then Left (BatchDuplicateRow cur)
      else if cur < prev then Left (BatchNonCanonicalRow prev cur)
      else Right ()

    groupProps : Maybe Nat -> SS.SortedSet FnId ->
                 Maybe (FnId, List AddZeroRequest) ->
                 List (FnId, List AddZeroRequest) -> Nat -> List AddZeroProposal ->
                 Either BatchError (List (FnId, List AddZeroRequest), Nat)
    groupProps _ _ cur acc totalAcc [] = Right (reverse (flush cur acc), totalAcc)
    groupProps prevRow seenFns cur acc totalAcc (p :: ps) = do
      checkRowOrder prevRow p.row
      when (isNothing (linkedBody lp p.fnId)) (Left (BatchMissingFn p.fnId))
      let req = MkAddZeroRequest p.nodeId p.survivingOperand
      case cur of
        Nothing =>
          groupProps (Just p.row) seenFns (Just (p.fnId, [req])) acc (S totalAcc) ps
        Just (curFn, reqsRev) =>
          if curFn == p.fnId
            then groupProps (Just p.row) seenFns (Just (curFn, req :: reqsRev)) acc (S totalAcc) ps
            else do
              when (SS.contains p.fnId seenFns) (Left (BatchDuplicateFn p.fnId))
              groupProps (Just p.row) (SS.insert curFn seenFns) (Just (p.fnId, [req])) (flush cur acc) (S totalAcc) ps

||| Return the exact retained `(BodyRevision, LinkedProof)` already validated
||| and sparse-verified once inside `validateProposalsForEditor` (zero second
||| `checkRevision` pass or graph copy).
export
applyValidatedAddZero :
  {0 imports : RustRegistry} -> {0 rev : Bits64} -> {0 dev : GpuProfileId} ->
  {0 m : UIRModule} ->
  ValidatedAddZeroBatch imports rev dev m ->
  (bodyRev : BodyRevision PhPostArrays (\_ => ()) m.fns **
   LinkedProof PhPostArrays imports (revisedModule m bodyRev))
applyValidatedAddZero (MkValidatedAddZeroBatch bodyRev lp' _) = (bodyRev ** lp')
