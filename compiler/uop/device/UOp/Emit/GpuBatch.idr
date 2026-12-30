-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| GPUCC-style compiler column batch over checked `UOp` graphs:
||| sealed module-indexed aligned `I32` columns (`ColumnBatch rev m`),
||| compiler-emitted add-zero discovery kernel built via `UOp.Schedule.Apply`,
||| sealed `CompletedBatchOutput`, `CheckedCompletion`, and
||| `ValidatedAddZeroBatch` delegating validation and sparse verification to
||| `UOp.Pass.Body.editAddZeroBatchMeasured`.
module UOp.Emit.GpuBatch

import Array as Arr
import Array.Core as AC
import Data.Bits
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedSet as SS
import Data.String
import Data.Vect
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

check : Bool -> BatchError -> Either BatchError ()
check ok err = if ok then Right () else Left err

reqJust : BatchError -> Maybe a -> Either BatchError a
reqJust err = maybe (Left err) Right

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
public export
record RowEntry where
  constructor MkRowEntry
  fnId  : FnId
  defId : UOpId
  span  : FnSpan

||| Sealed module- and revision-indexed aligned dense `AC.Vector` columns for
||| pure binary integer add-zero discovery. Constructor is private.
export
data ColumnBatch : (0 rev : Bits64) -> (0 m : UIRModule) -> Type where
  MkColumnBatch :
    (revisionId : Bits64) -> (0 revProof : revisionId = rev) ->
    (fnSpans : List FnSpan) -> (defCount : Nat) ->
    (rowMeta : AC.Vector defCount RowEntry) ->
    (opTag, intWidth, lhsRow, rhsRow, isZeroInt : AC.Vector (S defCount) Int32) ->
    ColumnBatch rev m

export batchRevision  : ColumnBatch rev m -> Bits64;  batchRevision  (MkColumnBatch r _ _ _ _ _ _ _ _ _) = r
export 0 batchRevisionEq : (b : ColumnBatch rev m) -> batchRevision b = rev
batchRevisionEq (MkColumnBatch _ prf _ _ _ _ _ _ _ _) = prf
export batchFnSpans   : ColumnBatch rev m -> List FnSpan; batchFnSpans (MkColumnBatch _ _ s _ _ _ _ _ _ _) = s
export batchDefCount  : ColumnBatch rev m -> Nat;     batchDefCount  (MkColumnBatch _ _ _ n _ _ _ _ _ _) = n
export batchRowMeta   : (b : ColumnBatch rev m) -> AC.Vector (batchDefCount b) RowEntry
batchRowMeta   (MkColumnBatch _ _ _ _ rm _ _ _ _ _) = rm
export batchOpTag     : (b : ColumnBatch rev m) -> AC.Vector (S (batchDefCount b)) Int32
batchOpTag     (MkColumnBatch _ _ _ _ _ op _ _ _ _) = op
export batchIntWidth  : (b : ColumnBatch rev m) -> AC.Vector (S (batchDefCount b)) Int32
batchIntWidth  (MkColumnBatch _ _ _ _ _ _ w _ _ _) = w
export batchLhsRow    : (b : ColumnBatch rev m) -> AC.Vector (S (batchDefCount b)) Int32
batchLhsRow    (MkColumnBatch _ _ _ _ _ _ _ l _ _) = l
export batchRhsRow    : (b : ColumnBatch rev m) -> AC.Vector (S (batchDefCount b)) Int32
batchRhsRow    (MkColumnBatch _ _ _ _ _ _ _ _ r _) = r
export batchIsZeroInt : (b : ColumnBatch rev m) -> AC.Vector (S (batchDefCount b)) Int32
batchIsZeroInt (MkColumnBatch _ _ _ _ _ _ _ _ _ z) = z

||| O(1) bounds-checked vector lookup shared with `UOp.Emit.GpuBatch.Oracle`.
export
vecAt : {n : Nat} -> Nat -> AC.Vector n a -> Maybe a
vecAt {n} i v = map (AC.index1 v) (Arr.checkIndex n i)

vecOfLen : (xs : List a) -> {0 n : Nat} -> (0 eq : length xs = n) -> AC.Vector n a
vecOfLen xs Refl = Arr.fromList xs

intTypeCode : Ty -> Int32
intTypeCode (TInt w s) = (if s == Unsigned then 100 else 0) + cast (widthBits w)
intTypeCode _          = 0

isZeroIntConst : UOpNode -> Bool
isZeroIntConst nd = case (nd.ty, nd.instr) of
  (TInt w s, InstConst (CBits cw cs raw)) => w == cw && s == cs && maskBits w raw == 0
  _                                       => False

isEligibleAdd : {0 ds : Declarations} -> CheckedBody PhPostArrays ds -> UOpNode -> Bool
isEligibleAdd cb nd =
  not (bodyHasPosition cb nd.nodeId) && nd.instr == InstAlu AluAdd
  && intTypeCode nd.ty > 0 && length nd.src == 2

||| Sole module-indexed producer of `ColumnBatch rev m`.
export
extractLinkedColumnBatch :
  {0 imports : RustRegistry} -> {0 m : UIRModule} ->
  (rev : Bits64) -> LinkedProof PhPostArrays imports m ->
  Either BatchError (ColumnBatch rev m)
extractLinkedColumnBatch rev lp = do
  (spansRev, totalDefs, rowsRev) <- go 0 SS.empty [] [] (linkedBodies lp)
  check (totalDefs < 2147483647) (BatchRowOverflow totalDefs)
  let sent : Int32 = cast totalDefs
  Right (packCols rev Refl (reverse spansRev) sent 0 [] Refl [0] [0] [sent] [sent] [0]
           Refl Refl Refl Refl Refl rowsRev)
  where
    RowTuple : Type
    RowTuple = (Int32, Int32, Maybe Int32, Maybe Int32, Int32)

    packCols :
      {0 rIdx : Bits64} -> {0 mIdx : UIRModule} ->
      (rVal : Bits64) -> (0 rEq : rVal = rIdx) -> List FnSpan -> Int32 -> (n : Nat) ->
      (meta : List RowEntry) -> (0 _ : length meta = n) ->
      (ops, ws, ls, rs, zs : List Int32) ->
      (0 _ : length ops = S n) -> (0 _ : length ws = S n) ->
      (0 _ : length ls = S n) -> (0 _ : length rs = S n) -> (0 _ : length zs = S n) ->
      List (RowEntry, RowTuple) -> ColumnBatch rIdx mIdx
    packCols rVal rEq spans _ n meta mEq ops ws ls rs zs opEq wEq lEq rEqL zEq [] =
      MkColumnBatch rVal rEq spans n (vecOfLen meta mEq) (vecOfLen ops opEq)
        (vecOfLen ws wEq) (vecOfLen ls lEq) (vecOfLen rs rEqL) (vecOfLen zs zEq)
    packCols rVal rEq spans sent n meta mEq ops ws ls rs zs opEq wEq lEq rEqL zEq ((e, (t, w, l, r, z)) :: rest) =
      packCols rVal rEq spans sent (S n) (e :: meta) (cong S mEq)
        (t :: ops) (w :: ws) (fromMaybe sent l :: ls) (fromMaybe sent r :: rs) (z :: zs)
        (cong S opEq) (cong S wEq) (cong S lEq) (cong S rEqL) (cong S zEq) rest

    numberWith : (a -> UOpId) -> Nat -> List a -> List (UOpId, Int32) -> (Nat, List (UOpId, Int32))
    numberWith _ c [] acc = (c, acc)
    numberWith keyOf c (x :: xs) acc = numberWith keyOf (S c) xs ((keyOf x, cast c) :: acc)

    encodeFn : Nat -> CheckedBody PhPostArrays (linkedDeclarations lp) ->
               List (RowEntry, RowTuple) -> (FnSpan, Nat, List (RowEntry, RowTuple))
    encodeFn cursor cb rowsAcc =
      let fg            = checkedGraph cb
          fid           = fg.fnId
          fnArgs        = concatMap (.args) fg.regions
          (nodeEnd, p1) = numberWith (.nodeId) cursor fg.nodes []
          (endRow, p2)  = numberWith (.argId) nodeEnd fnArgs p1
          sp            = MkFnSpan fid cursor nodeEnd endRow
          rowOf         = byIdFromPairsWithSize (minus endRow cursor) p2
          pushNode : List (RowEntry, RowTuple) -> UOpNode -> List (RowEntry, RowTuple)
          pushNode acc n =
            let lhs = case n.src of (a :: _) => atId a rowOf; [] => Nothing
                rhs = case n.src of (_ :: b :: _) => atId b rowOf; _ => Nothing
                row : RowTuple
                row = ( if isEligibleAdd cb n then 1 else 0
                      , intTypeCode n.ty, lhs, rhs
                      , if isZeroIntConst n then 1 else 0 )
            in (MkRowEntry fid n.nodeId sp, row) :: acc
          pushArg : List (RowEntry, RowTuple) -> BlockArg -> List (RowEntry, RowTuple)
          pushArg acc a = (MkRowEntry fid a.argId sp, (0, intTypeCode a.argTy, Nothing, Nothing, 0)) :: acc
      in (sp, endRow, foldl pushArg (foldl pushNode rowsAcc fg.nodes) fnArgs)

    go : Nat -> SS.SortedSet FnId -> List FnSpan -> List (RowEntry, RowTuple) ->
         List (CheckedBody PhPostArrays (linkedDeclarations lp)) ->
         Either BatchError (List FnSpan, Nat, List (RowEntry, RowTuple))
    go cursor _ spans rowsRev [] = Right (spans, cursor, rowsRev)
    go cursor seen spans rowsRev (cb :: rest) = do
      let fid = (checkedGraph cb).fnId
      check (not (SS.contains fid seen)) (BatchDuplicateFn fid)
      let (sp, endRow, rowsRev') = encodeFn cursor cb rowsRev
      go endRow (SS.insert fid seen) (sp :: spans) rowsRev' rest

||| Dense 1-to-1 integer add-zero discovery kernel built via `UOp.Schedule.Apply`.
||| Clamps indirect gathers into `[0, nRows]` (sentinel slot `nRows`) and checks
||| both operand width+signedness codes match the add node.
export
addZeroBatchGraph : FnGraph
addZeroBatchGraph =
  let arrI = TLArray 1 i32T
      clamp : RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
      clamp r nRows zero64 raw = do
        i64 <- emitCast CastSExt i64T r raw
        neg <- emitAlu AluSLt TBool r [i64, zero64]
        hi  <- emitAlu AluSLt TBool r [nRows, i64]
        lo  <- emitWhere i64T r neg nRows i64
        emitWhere i64T r hi nRows lo
  in arrayKernel "gpucc_add_zero_batch" ArgumentRows
       [(arrI, Borrow), (arrI, Borrow), (arrI, Borrow), (arrI, Borrow), (arrI, Borrow), (arrI, Unique)] $
       \[opTag, intW, lhsR, rhsR, isZ, out], nRows => do
         (r ** ix) <- gridAxis
         let i = ix.counter
         c0 <- int32 0 r; c1 <- int32 1 r; c2 <- int32 2 r
         op <- emitLoad i32T r opTag i; w <- emitLoad i32T r intW i
         lr <- emitLoad i32T r lhsR i;  rr <- emitLoad i32T r rhsR i
         zero64 <- emitI64 0 r
         lrSafe <- clamp r nRows zero64 lr
         rrSafe <- clamp r nRows zero64 rr
         lz <- emitLoad i32T r isZ  lrSafe; rz <- emitLoad i32T r isZ  rrSafe
         lw <- emitLoad i32T r intW lrSafe; rw <- emitLoad i32T r intW rrSafe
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
mix64 h v = xor h v * 0x100000001b3

fnvOffset64 : Bits64
fnvOffset64 = 0xcbf29ce484222325

fnvLE : Nat -> Bits64 -> Bits64 -> Bits64
fnvLE Z h _ = h
fnvLE (S k) h cur = fnvLE k (mix64 h (cur .&. 0xFF)) (shiftR cur 8)

fnvInt32LE : Bits64 -> Int32 -> Bits64
fnvInt32LE h v = fnvLE 4 h (cast {to = Bits64} (cast {to = Integer} v) .&. 0xFFFFFFFF)

fnvNameAndLen : Bits64 -> String -> Nat -> Bits64
fnvNameAndLen h0 name byteLen =
  let cs = unpack name
      h1 = fnvLE 8 h0 (cast (length cs))
      h2 = foldl (\h, c => mix64 h (cast {to = Bits64} (ord c) .&. 0xFF)) h1 cs
  in fnvLE 8 h2 (cast byteLen)

fnvNamedVec : {n : Nat} -> Bits64 -> String -> AC.Vector n Int32 -> Bits64
fnvNamedVec {n} h0 name = AC.foldlArray fnvInt32LE (fnvNameAndLen h0 name (n * 4))

||| Byte-for-byte FNV-1a matching `Runner.mm::hashNamedBuffers` over the 5
||| canonical input buffers sorted lexicographically by id.
export
columnInputsHash : ColumnBatch rev m -> Bits64
columnInputsHash b =
  fnvNamedVec (fnvNamedVec (fnvNamedVec (fnvNamedVec (fnvNamedVec fnvOffset64
    "intWidth" (batchIntWidth b)) "isZeroInt" (batchIsZeroInt b))
    "lhsRow" (batchLhsRow b)) "opTag" (batchOpTag b)) "rhsRow" (batchRhsRow b)

||| Byte-for-byte FNV-1a matching `Runner.mm::hashNamedBuffers` over `"out"`.
export
outputSlotsHash : List Int32 -> Bits64
outputSlotsHash xs = foldl fnvInt32LE (fnvNameAndLen fnvOffset64 "out" (length xs * 4)) xs

||| Deterministic 64-bit FNV-1a fingerprint over batch metadata and columns.
export
columnBatchDigest : ColumnBatch rev m -> Bits64
columnBatchDigest b =
  let h0 = mix64 (mix64 (mix64 fnvOffset64 (batchRevision b)) (cast (batchDefCount b)))
                 (cast (length (batchFnSpans b)))
      h1 = foldl (\h, sp => mix64 (mix64 (mix64 (mix64 h (cast sp.fnId.ordinal)) (cast sp.startRow)) (cast sp.nodeEnd)) (cast sp.endRow))
                 (mix64 h0 0x1111111111111111) (batchFnSpans b)
      h2 = AC.foldlArray (\h, rm => mix64 (mix64 h (cast rm.fnId.ordinal)) (cast rm.defId.ordinal))
                         (mix64 h1 0x2222222222222222) (batchRowMeta b)
      hCol : Bits64 -> AC.Vector (S (batchDefCount b)) Int32 -> Bits64
      hCol hc = AC.foldlArray (\h, v => mix64 h (cast {to = Bits64} (cast {to = Integer} v))) (mix64 hc 0x9e3779b97f4a7c15)
  in hCol (hCol (hCol (hCol (hCol (mix64 h2 0x3333333333333333)
       (batchOpTag b)) (batchIntWidth b)) (batchLhsRow b)) (batchRhsRow b)) (batchIsZeroInt b)

hexDigit : Bool -> Char -> Maybe Bits64
hexDigit allowUpper c =
  if c >= '0' && c <= '9' then Just (cast (ord c - ord '0'))
  else if c >= 'a' && c <= 'f' then Just (cast (10 + ord c - ord 'a'))
  else if allowUpper && c >= 'A' && c <= 'F' then Just (cast (10 + ord c - ord 'A'))
  else Nothing

export
isHex64 : String -> Bool
isHex64 s =
  let cs = unpack s
  in length cs == 64 && all (isJust . hexDigit False) cs && any (/= '0') cs

parseBoundedDec : Maybe Integer -> Maybe Integer -> String -> Maybe Integer
parseBoundedDec lo hi s =
  let cs = unpack s
  in if null cs || not (all isDigit cs) then Nothing
     else case parseInteger {a = Integer} s of
       Just n  => if maybe True (n >=) lo && maybe True (n <=) hi then Just n else Nothing
       Nothing => Nothing

export
parseBatchNat : String -> Maybe Nat
parseBatchNat = map cast . parseBoundedDec (Just 0) Nothing

export
parseBatchBits64 : String -> Maybe Bits64
parseBatchBits64 = map cast . parseBoundedDec (Just 0) (Just 18446744073709551615)

parseHexPrefixed : (exactLen : Maybe Nat) -> Bool -> String -> Maybe Bits64
parseHexPrefixed exactLen allowUpper s = case unpack s of
  '0' :: 'x' :: ds@(_ :: _) =>
    let len = length ds
    in if maybe (len <= 16) (== len) exactLen then foldHex 0 ds else Nothing
  _ => Nothing
  where
    foldHex : Bits64 -> List Char -> Maybe Bits64
    foldHex acc [] = Just acc
    foldHex acc (c :: cs) = do d <- hexDigit allowUpper c; foldHex (acc * 16 + d) cs

export
parseBatchHexBits64 : String -> Maybe Bits64
parseBatchHexBits64 = parseHexPrefixed Nothing True

export
parseHex16Lower : String -> Maybe Bits64
parseHex16Lower = parseHexPrefixed (Just 16) False

parseGrantCode : String -> Maybe FpContract
parseGrantCode s = parseBatchNat s >>= \n => if n > 255 then Nothing else fpFromCode (cast n)

parseDecimalDouble : String -> Maybe Double
parseDecimalDouble s =
  let pow10 : Nat -> Double
      pow10 Z = 1.0
      pow10 (S k) = 10.0 * pow10 k
      maxW : Maybe Integer
      maxW = Just 999999999999999999
  in case forget (Data.String.split (== '.') s) of
    [whole] =>
      if length (unpack whole) > 18 then Nothing
      else cast <$> parseBoundedDec (Just 0) maxW whole
    [whole, frac] =>
      let flen = length (unpack frac)
      in if length (unpack whole) > 18 || flen > 12 then Nothing else do
           w <- parseBoundedDec (Just 0) maxW whole
           f <- parseBoundedDec (Just 0) Nothing frac
           Just (cast w + cast f / pow10 flen)
    _ => Nothing

export
hex16 : Bits64 -> String
hex16 w = "0x" ++ pack (go 16 [] w)
  where
    nibble : Bits64 -> Char
    nibble v = let n : Int = cast (v .&. 0xF) in chr (if n < 10 then ord '0' + n else ord 'a' + (n - 10))
    go : Nat -> List Char -> Bits64 -> List Char
    go Z acc _ = acc
    go (S k) acc cur = go k (nibble cur :: acc) (shiftR cur 4)

-- Shared sealed pin / receipt identity fields.
record DispatchMeta where
  constructor MkDispatchMeta
  profile        : GpuProfileId
  grant          : FpContract
  planDigest     : String
  requestsDigest : String
  buildDigest    : String

Eq DispatchMeta where
  a == b = a.profile == b.profile && a.grant == b.grant
        && a.planDigest == b.planDigest && a.requestsDigest == b.requestsDigest
        && a.buildDigest == b.buildDigest

record PinData where
  constructor MkPinData
  meta        : DispatchMeta
  dispatches  : Nat
  rowCount    : Nat
  h2dBytes    : Nat
  d2hBytes    : Nat
  destination : String

Eq PinData where
  a == b = a.meta == b.meta && a.dispatches == b.dispatches
        && a.rowCount == b.rowCount && a.h2dBytes == b.h2dBytes
        && a.d2hBytes == b.d2hBytes && a.destination == b.destination

||| Sealed pin extracted from a verified installed `plan.gpup` binary.
export
data InstalledPlanPin : Type where
  MkInstalledPlanPin : PinData -> InstalledPlanPin

export planProfile        : InstalledPlanPin -> GpuProfileId; planProfile        (MkInstalledPlanPin p) = p.meta.profile
export planGrant          : InstalledPlanPin -> FpContract;   planGrant          (MkInstalledPlanPin p) = p.meta.grant
export planPlanDigest     : InstalledPlanPin -> String;       planPlanDigest     (MkInstalledPlanPin p) = p.meta.planDigest
export planRequestsDigest : InstalledPlanPin -> String;       planRequestsDigest (MkInstalledPlanPin p) = p.meta.requestsDigest
export planBuildDigest    : InstalledPlanPin -> String;       planBuildDigest    (MkInstalledPlanPin p) = p.meta.buildDigest
export planDispatches     : InstalledPlanPin -> Nat;          planDispatches     (MkInstalledPlanPin p) = p.dispatches
export planRowCount       : InstalledPlanPin -> Nat;          planRowCount       (MkInstalledPlanPin p) = p.rowCount
export planH2dBytes       : InstalledPlanPin -> Nat;          planH2dBytes       (MkInstalledPlanPin p) = p.h2dBytes
export planD2hBytes       : InstalledPlanPin -> Nat;          planD2hBytes       (MkInstalledPlanPin p) = p.d2hBytes
export planDestination    : InstalledPlanPin -> String;       planDestination    (MkInstalledPlanPin p) = p.destination

export
Eq InstalledPlanPin where
  MkInstalledPlanPin a == MkInstalledPlanPin b = a == b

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

||| Sole issuer of `InstalledPlanPin`.
export
verifyInstalledPlanPin :
  (profile : GpuProfileId) -> (grant : FpContract) ->
  (planDigest, requestsDigest, buildDigest : String) ->
  (dispatches, rowCount, h2dBytes, d2hBytes : Nat) ->
  (destination : String) -> Either BatchError InstalledPlanPin
verifyInstalledPlanPin profile grant planDig reqDig bldDig dispatches rowCount h2d d2h dst = do
  check (isHex64 planDig) (BatchBadDigest PlanDigest)
  check (isHex64 reqDig)  (BatchBadDigest RequestsDigest)
  check (isHex64 bldDig)  (BatchBadDigest BuildDigest)
  check (grant == fpContractStrict) (BatchWrongGrant fpContractStrict grant)
  check (dispatches == 1) (BatchWrongDispatchCount 1 dispatches)
  check (rowCount /= 0) (BatchRowCountMismatch 1 0)
  check (rowCount < 2147483647) (BatchRowOverflow rowCount)
  let expH2d = expectedAddZeroH2dBytes rowCount
      expD2h = expectedAddZeroD2hBytes rowCount
  check (h2d == expH2d && d2h == expD2h) (BatchTransferBytesMismatch expH2d h2d expD2h d2h)
  check (validDestination dst) (BatchInvalidPlan "invalid destination path")
  Right (MkInstalledPlanPin (MkPinData (MkDispatchMeta profile grant planDig reqDig bldDig) dispatches rowCount h2d d2h dst))

||| Sealed job bound to its installed pin, revision, registry, and digests.
export
data ExpectedDispatchJob : (0 plan : InstalledPlanPin) -> (0 rev : Bits64) -> (0 m : UIRModule) -> Type where
  MkExpectedDispatchJob :
    (pin : InstalledPlanPin) -> (revisionId, registryId : Bits64) ->
    (expectedDispatchOrdinal : Nat) -> (inputsHash, batchDigest : Bits64) ->
    (0 revEq : revisionId = rev) -> ExpectedDispatchJob pin rev m

jobPin : ExpectedDispatchJob plan rev m -> InstalledPlanPin
jobPin (MkExpectedDispatchJob p _ _ _ _ _ _) = p
export jobRevisionId      : ExpectedDispatchJob plan rev m -> Bits64; jobRevisionId      (MkExpectedDispatchJob _ r _ _ _ _ _) = r
export jobRegistryId      : ExpectedDispatchJob plan rev m -> Bits64; jobRegistryId      (MkExpectedDispatchJob _ _ r _ _ _ _) = r
export jobExpectedOrdinal : ExpectedDispatchJob plan rev m -> Nat;    jobExpectedOrdinal (MkExpectedDispatchJob _ _ _ o _ _ _) = o
export jobInputsHash      : ExpectedDispatchJob plan rev m -> Bits64; jobInputsHash      (MkExpectedDispatchJob _ _ _ _ h _ _) = h
export jobBatchDigest     : ExpectedDispatchJob plan rev m -> Bits64; jobBatchDigest     (MkExpectedDispatchJob _ _ _ _ _ d _) = d
0 jobRevisionEq : (j : ExpectedDispatchJob plan rev m) -> jobRevisionId j = rev
jobRevisionEq (MkExpectedDispatchJob _ _ _ _ _ _ prf) = prf
0 jobPinEq : (j : ExpectedDispatchJob plan rev m) -> jobPin j = plan
jobPinEq (MkExpectedDispatchJob _ _ _ _ _ _ _) = Refl

export
Eq (ExpectedDispatchJob plan rev m) where
  a == b = jobPin a == jobPin b && jobRevisionId a == jobRevisionId b
        && jobRegistryId a == jobRegistryId b && jobExpectedOrdinal a == jobExpectedOrdinal b
        && jobInputsHash a == jobInputsHash b && jobBatchDigest a == jobBatchDigest b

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
  (plan : InstalledPlanPin) -> (registryId : Bits64) ->
  (expectedDispatchOrdinal : Nat) -> (batch : ColumnBatch rev m) ->
  Either BatchError (ExpectedDispatchJob plan rev m)
expectedAddZeroJob plan reg ord batch = do
  check (reg /= 0) (BatchWrongRegistry 1 0)
  check (ord /= 0) BatchMissingDispatch
  let n = batchDefCount batch
  check (n == planRowCount plan) (BatchRowCountMismatch (planRowCount plan) n)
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

||| Strictly parse a 16-column job TSV and bind every field against `plan` and `batch`.
export
parseBoundExpectedJobTsv :
  {0 rev : Bits64} -> {0 m : UIRModule} ->
  (plan : InstalledPlanPin) -> (batch : ColumnBatch rev m) ->
  String -> Either BatchError (ExpectedDispatchJob plan rev m)
parseBoundExpectedJobTsv plan batch txt = do
  cols <- case filter (/= "") (lines txt) of
    [hdr, row] => check (hdr == expectedJobHeader) (BatchMalformedJob "header mismatch")
               $> forget (Data.String.split (== '\t') row)
    _ => Left (BatchMalformedJob "expected header and single job row")
  let fld : {0 a : Type} -> (String -> Maybe a) -> String -> String -> Either BatchError a
      fld p nm = reqJust (BatchMalformedJob ("invalid " ++ nm)) . p
      chkHex : String -> String -> Either BatchError ()
      chkHex nm s = check (isHex64 s) (BatchMalformedJob ("invalid " ++ nm))
  case cols of
    [revS, devS, grS, regS, ordS, dspS, planS, reqS, bldS, rowsS, h2dS, d2hS, inHS, digS, dstS, "PREPARED_UNRUN"] => do
      revVal <- fld parseBatchBits64    "revision_id"         revS
      dev    <- fld parseGpuProfile     "device_target"       devS
      grant  <- fld parseGrantCode      "grant"               grS
      reg    <- fld parseBatchHexBits64 "registry_id"         regS
      ord    <- fld parseBatchNat       "dispatch_ordinal"    ordS
      expDsp <- fld parseBatchNat       "expected_dispatches" dspS
      chkHex "plan_digest" planS; chkHex "requests_digest" reqS; chkHex "build_digest" bldS
      rows   <- fld parseBatchNat       "row_count"           rowsS
      h2d    <- fld parseBatchNat       "h2d_bytes"           h2dS
      d2h    <- fld parseBatchNat       "d2h_bytes"           d2hS
      inH    <- fld parseHex16Lower     "inputs_hash"         inHS
      dig    <- fld parseHex16Lower     "batch_digest"        digS
      check (validDestination dstS) (BatchMalformedJob "invalid destination")
      check (revVal == batchRevision batch) (BatchStaleRevision (batchRevision batch) revVal)
      check (dev == planProfile plan)       (BatchWrongDevice (planProfile plan) dev)
      check (grant == planGrant plan)       (BatchWrongGrant (planGrant plan) grant)
      check (reg /= 0)                      (BatchWrongRegistry 1 0)
      check (ord /= 0)                      BatchMissingDispatch
      check (expDsp == planDispatches plan) (BatchWrongDispatchCount (planDispatches plan) expDsp)
      check (planS == planPlanDigest plan)     (BatchBadDigest PlanDigest)
      check (reqS  == planRequestsDigest plan) (BatchBadDigest RequestsDigest)
      check (bldS  == planBuildDigest plan)    (BatchBadDigest BuildDigest)
      check (rows == planRowCount plan)        (BatchRowCountMismatch (planRowCount plan) rows)
      check (rows == batchDefCount batch)      (BatchRowCountMismatch (batchDefCount batch) rows)
      check (h2d == planH2dBytes plan && d2h == planD2hBytes plan)
            (BatchTransferBytesMismatch (planH2dBytes plan) h2d (planD2hBytes plan) d2h)
      job <- expectedAddZeroJob plan reg ord batch
      check (inH == jobInputsHash job)  (BatchInputMismatch (jobInputsHash job) inH)
      check (dig == jobBatchDigest job) (BatchInputMismatch (jobBatchDigest job) dig)
      check (dstS == planDestination plan) (BatchWrongDestination (planDestination plan) dstS)
      Right job
    _ => Left (BatchMalformedJob "expected 16 tab-separated columns ending in PREPARED_UNRUN")

record ReceiptData where
  constructor MkReceiptData
  meta              : DispatchMeta
  registryId        : Bits64
  dispatchOrdinal   : Nat
  dispatches        : Nat
  skippedEmpty      : Nat
  gpuStartSec       : Double
  gpuEndSec         : Double
  compileMs         : Double
  transferMs        : Double
  gpuMs             : Double
  readbackMs        : Double
  wallMs            : Double
  h2dBytes          : Nat
  d2hBytes          : Nat
  outputsDownloaded : Nat
  outputsTotal      : Nat
  inputsHash        : Bits64
  outputsHash       : Bits64

Eq ReceiptData where
  a == b = a.meta == b.meta && a.registryId == b.registryId
        && a.dispatchOrdinal == b.dispatchOrdinal && a.dispatches == b.dispatches
        && a.skippedEmpty == b.skippedEmpty && a.gpuStartSec == b.gpuStartSec
        && a.gpuEndSec == b.gpuEndSec && a.compileMs == b.compileMs
        && a.transferMs == b.transferMs && a.gpuMs == b.gpuMs
        && a.readbackMs == b.readbackMs && a.wallMs == b.wallMs
        && a.h2dBytes == b.h2dBytes && a.d2hBytes == b.d2hBytes
        && a.outputsDownloaded == b.outputsDownloaded && a.outputsTotal == b.outputsTotal
        && a.inputsHash == b.inputsHash && a.outputsHash == b.outputsHash

||| Sealed runner receipt parsed strictly from `Runner.mm`'s `[receipt]` line.
export
data ObservedDispatchReceipt : Type where
  MkObservedDispatchReceipt : ReceiptData -> ObservedDispatchReceipt

export receiptDeviceTarget      : ObservedDispatchReceipt -> GpuProfileId; receiptDeviceTarget      (MkObservedDispatchReceipt r) = r.meta.profile
export receiptGrant             : ObservedDispatchReceipt -> FpContract;   receiptGrant             (MkObservedDispatchReceipt r) = r.meta.grant
export receiptRegistryId        : ObservedDispatchReceipt -> Bits64;       receiptRegistryId        (MkObservedDispatchReceipt r) = r.registryId
export receiptPlanDigest        : ObservedDispatchReceipt -> String;       receiptPlanDigest        (MkObservedDispatchReceipt r) = r.meta.planDigest
export receiptRequestsDigest    : ObservedDispatchReceipt -> String;       receiptRequestsDigest    (MkObservedDispatchReceipt r) = r.meta.requestsDigest
export receiptBuildDigest       : ObservedDispatchReceipt -> String;       receiptBuildDigest       (MkObservedDispatchReceipt r) = r.meta.buildDigest
export receiptDispatchOrdinal   : ObservedDispatchReceipt -> Nat;          receiptDispatchOrdinal   (MkObservedDispatchReceipt r) = r.dispatchOrdinal
export receiptDispatches        : ObservedDispatchReceipt -> Nat;          receiptDispatches        (MkObservedDispatchReceipt r) = r.dispatches
export receiptSkippedEmpty      : ObservedDispatchReceipt -> Nat;          receiptSkippedEmpty      (MkObservedDispatchReceipt r) = r.skippedEmpty
export receiptGpuStartSec       : ObservedDispatchReceipt -> Double;       receiptGpuStartSec       (MkObservedDispatchReceipt r) = r.gpuStartSec
export receiptGpuEndSec         : ObservedDispatchReceipt -> Double;       receiptGpuEndSec         (MkObservedDispatchReceipt r) = r.gpuEndSec
export receiptCompileMs         : ObservedDispatchReceipt -> Double;       receiptCompileMs         (MkObservedDispatchReceipt r) = r.compileMs
export receiptTransferMs        : ObservedDispatchReceipt -> Double;       receiptTransferMs        (MkObservedDispatchReceipt r) = r.transferMs
export receiptGpuMs             : ObservedDispatchReceipt -> Double;       receiptGpuMs             (MkObservedDispatchReceipt r) = r.gpuMs
export receiptReadbackMs        : ObservedDispatchReceipt -> Double;       receiptReadbackMs        (MkObservedDispatchReceipt r) = r.readbackMs
export receiptWallMs            : ObservedDispatchReceipt -> Double;       receiptWallMs            (MkObservedDispatchReceipt r) = r.wallMs
export receiptH2dBytes          : ObservedDispatchReceipt -> Nat;          receiptH2dBytes          (MkObservedDispatchReceipt r) = r.h2dBytes
export receiptD2hBytes          : ObservedDispatchReceipt -> Nat;          receiptD2hBytes          (MkObservedDispatchReceipt r) = r.d2hBytes
export receiptOutputsDownloaded : ObservedDispatchReceipt -> Nat;          receiptOutputsDownloaded (MkObservedDispatchReceipt r) = r.outputsDownloaded
export receiptOutputsTotal      : ObservedDispatchReceipt -> Nat;          receiptOutputsTotal      (MkObservedDispatchReceipt r) = r.outputsTotal
export receiptInputsHash        : ObservedDispatchReceipt -> Bits64;       receiptInputsHash        (MkObservedDispatchReceipt r) = r.inputsHash
export receiptOutputsHash       : ObservedDispatchReceipt -> Bits64;       receiptOutputsHash       (MkObservedDispatchReceipt r) = r.outputsHash

export
Eq ObservedDispatchReceipt where
  MkObservedDispatchReceipt a == MkObservedDispatchReceipt b = a == b

export
Show ObservedDispatchReceipt where
  show o = "ObservedDispatchReceipt(target=" ++ show (receiptDeviceTarget o)
        ++ ", grant=" ++ fpContractName (receiptGrant o)
        ++ ", reg=" ++ hex16 (receiptRegistryId o)
        ++ ", ord=" ++ show (receiptDispatchOrdinal o)
        ++ ", dispatches=" ++ show (receiptDispatches o)
        ++ ", skipped=" ++ show (receiptSkippedEmpty o) ++ ")"

||| Sealed completed output observation derived from the downloaded output buffer.
export
data CompletedBatchOutput : Type where
  MkCompletedBatchOutput :
    (observedRowCount, observedOutBytes : Nat) -> (outputsHash : Bits64) ->
    (firstUnclearedSentinel : Maybe Nat) -> (rawSlots : List Int32) ->
    CompletedBatchOutput

export completedRowCount      : CompletedBatchOutput -> Nat;        completedRowCount      (MkCompletedBatchOutput n _ _ _ _) = n
export completedOutBytes      : CompletedBatchOutput -> Nat;        completedOutBytes      (MkCompletedBatchOutput _ b _ _ _) = b
export completedOutputsHash   : CompletedBatchOutput -> Bits64;     completedOutputsHash   (MkCompletedBatchOutput _ _ h _ _) = h
export completedFirstSentinel : CompletedBatchOutput -> Maybe Nat;  completedFirstSentinel (MkCompletedBatchOutput _ _ _ s _) = s
export completedRawSlots      : CompletedBatchOutput -> List Int32; completedRawSlots      (MkCompletedBatchOutput _ _ _ _ rs) = rs

export
observeBatchOutput : List Int32 -> CompletedBatchOutput
observeBatchOutput raw =
  let n = length raw
  in MkCompletedBatchOutput n (expectedAddZeroD2hBytes n) (outputSlotsHash raw) (findSentinel 0 raw) raw
  where
    findSentinel : Nat -> List Int32 -> Maybe Nat
    findSentinel _ [] = Nothing
    findSentinel r (x :: xs) = if x == noWriteSentinel then Just r else findSentinel (S r) xs

allowedReceiptKeys : SS.SortedSet String
allowedReceiptKeys = SS.fromList
  [ "phase", "target", "registry_id", "plan", "requests", "build", "grant"
  , "dispatch_ordinal", "dispatches", "skipped_empty"
  , "gpu_start_s", "gpu_end_s", "compile_ms", "h2d_ms", "gpu_ms", "d2h_ms", "wall_ms"
  , "h2d", "d2h", "allocs", "compiles", "outputs", "inputs_hash", "outputs_hash" ]

parseReceiptKvs : List String -> SS.SortedSet String -> List (String, String) ->
                  Either BatchError (List (String, String))
parseReceiptKvs [] _ acc = Right (reverse acc)
parseReceiptKvs (tok :: rest) seen acc = case break (== '=') (unpack tok) of
  (ks@(_ :: _), '=' :: vs@(_ :: _)) => do
    let k = pack ks
    check (SS.contains k allowedReceiptKeys) (BatchMalformedReceipt ("unknown key: " ++ k))
    check (not (SS.contains k seen)) (BatchMalformedReceipt ("duplicate key: " ++ k))
    parseReceiptKvs rest (SS.insert k seen) ((k, pack vs) :: acc)
  _ => Left (BatchMalformedReceipt ("invalid key=value token: " ++ tok))

decodeReceiptData : String -> List (String, String) -> Either BatchError ReceiptData
decodeReceiptData pfx kvs = do
  let reqS : String -> Either BatchError String
      reqS k = reqJust (BatchMalformedReceipt ("missing key: " ++ k)) (lookup k kvs)
      reqF : {0 a : Type} -> String -> (String -> Maybe a) -> Either BatchError a
      reqF k p = reqS k >>= reqJust (BatchMalformedReceipt ("invalid " ++ pfx ++ k)) . p
      parseOut : String -> Maybe (Nat, Nat)
      parseOut s = case forget (Data.String.split (== '/') s) of
        [dlS, totS] => [| MkPair (parseBatchNat dlS) (parseBatchNat totS) |]
        _ => Nothing
  tgt  <- reqS "target" >>= \v => reqJust (BatchMalformedReceipt ("unsupported target: " ++ v)) (parseGpuProfile v)
  gr   <- reqF "grant"            parseGrantCode
  reg  <- reqF "registry_id"      parseBatchHexBits64
  plS  <- reqS "plan"; reqStr <- reqS "requests"; bldS <- reqS "build"
  ord  <- reqF "dispatch_ordinal" parseBatchNat
  dsp  <- reqF "dispatches"       parseBatchNat
  skip <- reqF "skipped_empty"    parseBatchNat
  stS  <- reqF "gpu_start_s"      parseDecimalDouble
  enS  <- reqF "gpu_end_s"        parseDecimalDouble
  cMs  <- reqF "compile_ms"       parseDecimalDouble
  hMs  <- reqF "h2d_ms"           parseDecimalDouble
  gMs  <- reqF "gpu_ms"           parseDecimalDouble
  dMs  <- reqF "d2h_ms"           parseDecimalDouble
  wMs  <- reqF "wall_ms"          parseDecimalDouble
  h2d  <- reqF "h2d"              parseBatchNat
  d2h  <- reqF "d2h"              parseBatchNat
  _    <- reqF "allocs"           parseBatchNat
  _    <- reqF "compiles"         parseBatchNat
  inH  <- reqF "inputs_hash"      parseHex16Lower
  outH <- reqF "outputs_hash"     parseHex16Lower
  (dl, tot) <- reqF "outputs"     parseOut
  Right (MkReceiptData (MkDispatchMeta tgt gr plS reqStr bldS) reg ord dsp skip
           stS enS cMs hMs gMs dMs wMs h2d d2h dl tot inH outH)

||| Parse exact `[receipt] ...` lines emitted by `Runner.mm`.
export
parseRunnerReceipt : String -> Either BatchError ObservedDispatchReceipt
parseRunnerReceipt txt = do
  (preps, execs) <- collect (lines txt) [] []
  case execs of
    []    => Left BatchMissingDispatch
    [kvs] => do
      ex <- decodeReceiptData "" kvs
      check (ex.dispatches /= 0) BatchMissingDispatch
      check (ex.outputsDownloaded /= 0 && ex.outputsDownloaded == ex.outputsTotal)
            (BatchMalformedReceipt "missing downloaded output")
      traverse_ (\pkvs => do
        pr <- decodeReceiptData "prepare " pkvs
        check (pr.meta == ex.meta && pr.registryId == ex.registryId
               && pr.dispatchOrdinal == 0 && pr.dispatches == 0 && pr.skippedEmpty == 0
               && pr.outputsDownloaded == 0 && pr.outputsTotal == ex.outputsTotal
               && pr.h2dBytes == 0 && pr.d2hBytes == 0
               && pr.inputsHash == 0 && pr.outputsHash == 0)
              (BatchMalformedReceipt "prepare/execute metadata mismatch")) preps
      Right (MkObservedDispatchReceipt ex)
    _     => Left (BatchMalformedReceipt "ambiguous multiple execute receipts")
  where
    collect : List String -> List (List (String, String)) -> List (List (String, String)) ->
              Either BatchError (List (List (String, String)), List (List (String, String)))
    collect [] preps execs = Right (reverse preps, reverse execs)
    collect (line :: rest) preps execs =
      if isInfixOf "PREPARED_UNRUN" line then Left BatchMissingDispatch
      else case words line of
        "[receipt]" :: fields => do
          kvs <- parseReceiptKvs fields SS.empty []
          phase <- reqJust (BatchMalformedReceipt "missing key: phase") (lookup "phase" kvs)
          case phase of
            "prepare" => collect rest (kvs :: preps) execs
            "execute" => collect rest preps (kvs :: execs)
            other     => Left (BatchMalformedReceipt ("unknown phase: " ++ other))
        _ => collect rest preps execs

||| Cross-boundary check joining plan-bound job, column batch, receipt, and output buffer.
export
verifyDispatchCompletion :
  {0 plan : InstalledPlanPin} -> {0 rev : Bits64} -> {0 m : UIRModule} ->
  ExpectedDispatchJob plan rev m -> ColumnBatch rev m ->
  ObservedDispatchReceipt -> CompletedBatchOutput -> Either BatchError ()
verifyDispatchCompletion job batch obs completed = do
  let pin = jobPin job
      expH2d = expectedAddZeroH2dBytes (planRowCount pin)
      expD2h = expectedAddZeroD2hBytes (planRowCount pin)
      actualDig = columnBatchDigest batch
      actualInH = columnInputsHash batch
  check (batchDefCount batch == planRowCount pin) (BatchRowCountMismatch (planRowCount pin) (batchDefCount batch))
  check (planH2dBytes pin == expH2d && planD2hBytes pin == expD2h)
        (BatchTransferBytesMismatch expH2d (planH2dBytes pin) expD2h (planD2hBytes pin))
  check (jobBatchDigest job == actualDig) (BatchInputMismatch (jobBatchDigest job) actualDig)
  check (jobInputsHash job == actualInH)  (BatchInputMismatch (jobInputsHash job) actualInH)
  check (receiptDeviceTarget obs == planProfile pin) (BatchWrongDevice (planProfile pin) (receiptDeviceTarget obs))
  check (receiptGrant obs == planGrant pin)          (BatchWrongGrant (planGrant pin) (receiptGrant obs))
  check (jobRegistryId job /= 0 && receiptRegistryId obs == jobRegistryId job)
        (BatchWrongRegistry (jobRegistryId job) (receiptRegistryId obs))
  check (isHex64 (planPlanDigest pin) && receiptPlanDigest obs == planPlanDigest pin) (BatchBadDigest PlanDigest)
  check (isHex64 (planRequestsDigest pin) && receiptRequestsDigest obs == planRequestsDigest pin) (BatchBadDigest RequestsDigest)
  check (isHex64 (planBuildDigest pin) && receiptBuildDigest obs == planBuildDigest pin) (BatchBadDigest BuildDigest)
  check (jobExpectedOrdinal job /= 0 && receiptDispatchOrdinal obs /= 0 && receiptDispatches obs /= 0)
        BatchMissingDispatch
  check (receiptDispatches obs == planDispatches pin && receiptSkippedEmpty obs == 0)
        (BatchWrongDispatchCount (planDispatches pin) (receiptDispatches obs))
  check (receiptDispatchOrdinal obs == jobExpectedOrdinal job)
        (BatchWrongOrdinal (jobExpectedOrdinal job) (receiptDispatchOrdinal obs))
  check (receiptGpuStartSec obs > 0.0 && receiptGpuEndSec obs > receiptGpuStartSec obs)
        (BatchInvalidTimestamps (receiptGpuStartSec obs) (receiptGpuEndSec obs))
  check (receiptOutputsDownloaded obs /= 0 && receiptOutputsDownloaded obs == receiptOutputsTotal obs)
        (BatchMalformedReceipt "missing downloaded output")
  check (receiptH2dBytes obs == planH2dBytes pin && receiptD2hBytes obs == planD2hBytes pin)
        (BatchTransferBytesMismatch (planH2dBytes pin) (receiptH2dBytes obs) (planD2hBytes pin) (receiptD2hBytes obs))
  check (receiptInputsHash obs /= 0 && receiptInputsHash obs == jobInputsHash job)
        (BatchInputMismatch (jobInputsHash job) (receiptInputsHash obs))
  check (completedRowCount completed == planRowCount pin)
        (BatchRowCountMismatch (planRowCount pin) (completedRowCount completed))
  check (completedOutBytes completed == receiptD2hBytes obs)
        (BatchTransferBytesMismatch (planH2dBytes pin) (receiptH2dBytes obs) (receiptD2hBytes obs) (completedOutBytes completed))
  check (receiptOutputsHash obs /= 0 && completedOutputsHash completed == receiptOutputsHash obs)
        (BatchOutputMismatch (receiptOutputsHash obs) (completedOutputsHash completed))
  maybe (Right ()) (Left . BatchSentinelUncleared) (completedFirstSentinel completed)

||| One function-qualified candidate rewrite decoded from a checked GPU completion.
public export
record AddZeroProposal where
  constructor MkAddZeroProposal
  revisionId       : Bits64
  fnId             : FnId
  row              : Nat
  nodeId           : UOpId
  survivingOperand : UOpId
  candidateBits    : Bits32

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

decodeProposalsInternal : ColumnBatch rev m -> List Int32 -> Either BatchError (List AddZeroProposal)
decodeProposalsInternal batch raw =
  go (batchDefCount batch) (batchRevision batch) (batchRowMeta batch)
     (batchLhsRow batch) (batchRhsRow batch) (batchIsZeroInt batch) 0 raw []
  where
    checkOperand : (bLen : Nat) -> FnSpan -> AC.Vector bLen RowEntry -> Nat -> Either BatchError RowEntry
    checkOperand bLen sp meta idx = do
      check (idx >= sp.startRow && idx < sp.endRow) (BatchCrossFunctionRow idx sp.fnId)
      ent <- reqJust (BatchRowOutOfRange idx bLen) (vecAt idx meta)
      check (ent.fnId == sp.fnId) (BatchWrongFunction sp.fnId ent.fnId)
      Right ent

    go : (bLen : Nat) -> Bits64 -> AC.Vector bLen RowEntry ->
         AC.Vector (S bLen) Int32 -> AC.Vector (S bLen) Int32 -> AC.Vector (S bLen) Int32 ->
         Nat -> List Int32 -> List AddZeroProposal -> Either BatchError (List AddZeroProposal)
    go _ _ _ _ _ _ _ [] acc = Right (reverse acc)
    go bLen bRev meta lhs rhs isZ r (c :: cs) acc =
      if c == 0 then go bLen bRev meta lhs rhs isZ (S r) cs acc
      else if c == 1 || c == 2 then do
        MkRowEntry rowFn nid sp <- reqJust (BatchForgedRow r) (vecAt r meta)
        check (r >= sp.startRow && r < sp.nodeEnd) (BatchForgedRow r)
        check (rowFn == sp.fnId) (BatchWrongFunction sp.fnId rowFn)
        let (sCol, zCol) = if c == 1 then (lhs, rhs) else (rhs, lhs)
        sRow <- reqJust (BatchRowOutOfRange r bLen) (vecAt r sCol)
        zRow <- reqJust (BatchRowOutOfRange r bLen) (vecAt r zCol)
        check (sRow >= 0 && zRow >= 0) (BatchRowOutOfRange r bLen)
        let sIdx : Nat = cast sRow; zIdx : Nat = cast zRow
        sEnt <- checkOperand bLen sp meta sIdx
        _    <- checkOperand bLen sp meta zIdx
        check (not (c == 2 && vecAt sIdx isZ == Just 1 && vecAt zIdx isZ == Just 1)) (BatchInvalidCode r c)
        go bLen bRev meta lhs rhs isZ (S r) cs (MkAddZeroProposal bRev sp.fnId r nid sEnt.defId (cast c) :: acc)
      else Left (BatchInvalidCode r c)

||| Only proposals decoded from the exact verified buffer survive at runtime.
export
data CheckedCompletion :
  (0 plan : InstalledPlanPin) -> (0 rev : Bits64) -> (0 dev : GpuProfileId) ->
  (0 m : UIRModule) -> (0 batch : ColumnBatch rev m) -> Type where
  MkCheckedCompletion :
    (0 job : ExpectedDispatchJob plan rev m) -> (0 obs : ObservedDispatchReceipt) ->
    (0 completed : CompletedBatchOutput) -> (decoded : List AddZeroProposal) ->
    (0 revEq : jobRevisionId job = rev) -> (0 devEq : planProfile (jobPin job) = dev) ->
    CheckedCompletion plan rev dev m batch

export checkedProposals : CheckedCompletion plan rev dev m batch -> List AddZeroProposal
checkedProposals (MkCheckedCompletion _ _ _ ps _ _) = ps

||| Sole boundary turning raw completed GPU output into a `CheckedCompletion`.
export
checkCompletion :
  {0 plan : InstalledPlanPin} -> {0 rev : Bits64} -> {0 m : UIRModule} ->
  (job : ExpectedDispatchJob plan rev m) -> (batch : ColumnBatch rev m) ->
  (obs : ObservedDispatchReceipt) -> (completed : CompletedBatchOutput) ->
  Either BatchError (CheckedCompletion plan rev (planProfile plan) m batch)
checkCompletion job batch obs completed = do
  verifyDispatchCompletion job batch obs completed
  decoded <- decodeProposalsInternal batch (completedRawSlots completed)
  Right (MkCheckedCompletion job obs completed decoded (jobRevisionEq job) (cong planProfile (jobPinEq job)))

||| Separate work accounting for one batched add-zero edit.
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

||| Sealed candidate batch constructible only by `validateProposalsForEditor`.
export
data ValidatedAddZeroBatch :
  (0 imports : RustRegistry) -> (0 rev : Bits64) -> (0 dev : GpuProfileId) ->
  (0 m : UIRModule) -> Type where
  MkValidatedAddZeroBatch :
    (bodyRev : BodyRevision m.fns) ->
    (linked : LinkedProof PhPostArrays imports (revisedModule m bodyRev)) ->
    (accounting : BatchEditAccounting) -> ValidatedAddZeroBatch imports rev dev m

export validatedAccounting : ValidatedAddZeroBatch imports rev dev m -> BatchEditAccounting
validatedAccounting (MkValidatedAddZeroBatch _ _ acc) = acc
export validatedRevision : ValidatedAddZeroBatch imports rev dev m -> BodyRevision m.fns
validatedRevision (MkValidatedAddZeroBatch r _ _) = r

||| Validate and apply decoded add-zero proposals via `editAddZeroBatchMeasured`.
export
validateProposalsForEditor :
  {0 imports : RustRegistry} -> {0 plan : InstalledPlanPin} -> {0 rev : Bits64} -> {0 dev : GpuProfileId} ->
  (m : UIRModule) -> (lp : LinkedProof PhPostArrays imports m) ->
  {0 batch : ColumnBatch rev m} -> CheckedCompletion plan rev dev m batch ->
  Either BatchError (ValidatedAddZeroBatch imports rev dev m)
validateProposalsForEditor m lp (MkCheckedCompletion _ _ _ props _ _) = do
  (fnList, totalEdges) <- groupProps Nothing SS.empty Nothing [] 0 props
  let reqMap = byIdFromPairsWithSize (length fnList) fnList
      requestsFor : CheckedBody PhPostArrays (linkedDeclarations lp) -> List AddZeroRequest
      requestsFor cb = fromMaybe [] (atId (checkedGraph cb).fnId reqMap)
  (bodyRev ** (lp', metrics)) <- mapFst BatchVerify (editAddZeroBatchMeasured PhPostArrays m lp requestsFor)
  let accounting = MkBatchEditAccounting totalEdges metrics
                     (minus (length bodyRev.bodies) metrics.bodyRebuilds)
                     (moduleNodeCount m.fns) (moduleNodeCount bodyRev.bodies)
  Right (MkValidatedAddZeroBatch bodyRev lp' accounting)
  where
    flush : Maybe (FnId, List AddZeroRequest) -> List (FnId, List AddZeroRequest) -> List (FnId, List AddZeroRequest)
    flush Nothing acc = acc
    flush (Just (fid, reqsRev)) acc = (fid, reverse reqsRev) :: acc

    groupProps : Maybe Nat -> SS.SortedSet FnId -> Maybe (FnId, List AddZeroRequest) ->
                 List (FnId, List AddZeroRequest) -> Nat -> List AddZeroProposal ->
                 Either BatchError (List (FnId, List AddZeroRequest), Nat)
    groupProps _ _ cur acc totalAcc [] = Right (reverse (flush cur acc), totalAcc)
    groupProps prevRow seenFns cur acc totalAcc (p :: ps) = do
      case prevRow of
        Nothing   => Right ()
        Just prev => do
          check (p.row /= prev) (BatchDuplicateRow p.row)
          check (p.row > prev)  (BatchNonCanonicalRow prev p.row)
      check (isJust (linkedBody lp p.fnId)) (BatchMissingFn p.fnId)
      let req = MkAddZeroRequest p.nodeId p.survivingOperand
      case cur of
        Nothing => groupProps (Just p.row) seenFns (Just (p.fnId, [req])) acc (S totalAcc) ps
        Just (curFn, reqsRev) =>
          if curFn == p.fnId
            then groupProps (Just p.row) seenFns (Just (curFn, req :: reqsRev)) acc (S totalAcc) ps
            else do
              check (not (SS.contains p.fnId seenFns)) (BatchDuplicateFn p.fnId)
              groupProps (Just p.row) (SS.insert curFn seenFns) (Just (p.fnId, [req])) (flush cur acc) (S totalAcc) ps

||| Return the exact retained `(BodyRevision, LinkedProof)`.
export
applyValidatedAddZero :
  {0 imports : RustRegistry} -> {0 rev : Bits64} -> {0 dev : GpuProfileId} ->
  {0 m : UIRModule} -> ValidatedAddZeroBatch imports rev dev m ->
  (bodyRev : BodyRevision m.fns **
   LinkedProof PhPostArrays imports (revisedModule m bodyRev))
applyValidatedAddZero (MkValidatedAddZeroBatch bodyRev lp' _) = (bodyRev ** lp')
