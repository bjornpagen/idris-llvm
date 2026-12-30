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
import Data.Nat
import Data.SortedSet as SS
import Data.String
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Codec
import UOp.ExtSym
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Pass.Pipeline
import UOp.Schedule.Apply
import UOp.Target
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total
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
  | BatchSentinelUncleared Nat
  | BatchInvalidCode Nat Int32
  | BatchRowOutOfRange Nat Nat
  | BatchDuplicateRow Nat
  | BatchNonCanonicalRow Nat Nat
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
  show (BatchSentinelUncleared r)  = "output slot " ++ show r ++ " retained no-write sentinel -1"
  show (BatchInvalidCode r c)      = "output slot " ++ show r ++ " holds invalid proposal code " ++ show c
  show (BatchRowOutOfRange r n)    = "row " ++ show r ++ " outside [0, " ++ show n ++ ")"
  show (BatchDuplicateRow r)       = "duplicate proposal for row " ++ show r
  show (BatchNonCanonicalRow p g)  = "non-canonical proposal row " ++ show g ++ " follows row " ++ show p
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

export batchDefCount  : ColumnBatch rev m -> Nat;     batchDefCount  (MkColumnBatch _ _ _ n _ _ _ _ _ _) = n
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

||| O(1) bounds-checked vector lookup.
export
vecAt : {n : Nat} -> Nat -> AC.Vector n a -> Maybe a
vecAt {n} i v = map (AC.index1 v) (Arr.checkIndex n i)

revFill : (a -> b) -> (xs : List a) -> (tail : List b) -> AC.Vector (length tail + length xs) b
revFill f xs tail = go xs tail Refl
  where
    go : (rem : List a) -> (acc : List b) -> (0 _ : length acc + length rem = length tail + length xs) -> AC.Vector (length tail + length xs) b
    go [] acc eq = replace {p = \k => AC.Vector k b} (trans (sym (plusZeroRightNeutral (length acc))) eq) (Arr.fromList acc)
    go (y :: ys) acc eq = go ys (f y :: acc) (trans (plusSuccRightSucc (length acc) (length ys)) eq)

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

record RowCols where
  constructor MkRowCols
  opTag, intW : Int32
  lhs, rhs    : Maybe Int32
  isZ         : Int32

||| Sole module-indexed producer of `ColumnBatch rev m`.
export
extractLinkedColumnBatch :
  {0 imports : RustRegistry} -> {0 m : UIRModule} ->
  (rev : Bits64) -> LinkedProof PhPostArrays imports m ->
  Either BatchError (ColumnBatch rev m)
extractLinkedColumnBatch rev lp = do
  (spansRev, rowsRev) <- go 0 SS.empty [] [] (linkedBodies lp)
  check (length rowsRev < 2147483647) (BatchRowOverflow (length rowsRev))
  let sent : Int32 = cast (length rowsRev)
  Right (MkColumnBatch rev Refl (reverse spansRev) (length rowsRev) (revFill fst rowsRev [])
           (revFill ((.opTag) . snd) rowsRev [0]) (revFill ((.intW) . snd) rowsRev [0])
           (revFill (fromMaybe sent . (.lhs) . snd) rowsRev [sent])
           (revFill (fromMaybe sent . (.rhs) . snd) rowsRev [sent])
           (revFill ((.isZ) . snd) rowsRev [0]))
  where
    numberWith : (a -> UOpId) -> Nat -> List a -> List (UOpId, Int32) -> (Nat, List (UOpId, Int32))
    numberWith _ c [] acc = (c, acc)
    numberWith keyOf c (x :: xs) acc = numberWith keyOf (S c) xs ((keyOf x, cast c) :: acc)

    encodeFn : Nat -> CheckedBody PhPostArrays (linkedDeclarations lp) ->
               List (RowEntry, RowCols) -> (FnSpan, Nat, List (RowEntry, RowCols))
    encodeFn cursor cb rowsAcc =
      let fg            = checkedGraph cb
          fid           = fg.fnId
          fnArgs        = concatMap (.args) fg.regions
          (nodeEnd, p1) = numberWith (.nodeId) cursor fg.nodes []
          (endRow, p2)  = numberWith (.argId) nodeEnd fnArgs p1
          sp            = MkFnSpan fid cursor nodeEnd endRow
          rowOf         = byIdFromPairsWithSize (minus endRow cursor) p2
          pushNode : List (RowEntry, RowCols) -> UOpNode -> List (RowEntry, RowCols)
          pushNode acc n =
            let lhs = case n.src of (a :: _) => atId a rowOf; [] => Nothing
                rhs = case n.src of (_ :: b :: _) => atId b rowOf; _ => Nothing
                row = MkRowCols (if isEligibleAdd cb n then 1 else 0) (intTypeCode n.ty) lhs rhs (if isZeroIntConst n then 1 else 0)
            in (MkRowEntry fid n.nodeId sp, row) :: acc
          pushArg : List (RowEntry, RowCols) -> BlockArg -> List (RowEntry, RowCols)
          pushArg acc a = (MkRowEntry fid a.argId sp, MkRowCols 0 (intTypeCode a.argTy) Nothing Nothing 0) :: acc
      in (sp, endRow, foldl pushArg (foldl pushNode rowsAcc fg.nodes) fnArgs)

    go : Nat -> SS.SortedSet FnId -> List FnSpan -> List (RowEntry, RowCols) ->
         List (CheckedBody PhPostArrays (linkedDeclarations lp)) ->
         Either BatchError (List FnSpan, List (RowEntry, RowCols))
    go _ _ spans rowsRev [] = Right (spans, rowsRev)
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
columnInputsHash : ColumnBatch rev m -> Bits64
columnInputsHash (MkColumnBatch _ _ _ _ _ opTag intW lhs rhs isZ) =
  fnvNamedVec (fnvNamedVec (fnvNamedVec (fnvNamedVec (fnvNamedVec fnvOffset64
    "intWidth" intW) "isZeroInt" isZ) "lhsRow" lhs) "opTag" opTag) "rhsRow" rhs

||| Byte-for-byte FNV-1a matching `Runner.mm::hashNamedBuffers` over `"out"`.
outputSlotsHash : List Int32 -> Bits64
outputSlotsHash xs = foldl fnvInt32LE (fnvNameAndLen fnvOffset64 "out" (length xs * 4)) xs

||| Deterministic 64-bit FNV-1a fingerprint over batch metadata and columns.
columnBatchDigest : ColumnBatch rev m -> Bits64
columnBatchDigest (MkColumnBatch rev _ spans defCount meta opTag intW lhs rhs isZ) =
  let h0 = mix64 (mix64 (mix64 fnvOffset64 rev) (cast defCount)) (cast (length spans))
      h1 = foldl (\h, sp => mix64 (mix64 (mix64 (mix64 h (cast {to = Bits64} sp.fnId.raw)) (cast sp.startRow)) (cast sp.nodeEnd)) (cast sp.endRow))
                 (mix64 h0 0x1111111111111111) spans
      h2 = AC.foldlArray (\h, rm => mix64 (mix64 h (cast {to = Bits64} rm.fnId.raw)) (cast {to = Bits64} rm.defId.raw))
                         (mix64 h1 0x2222222222222222) meta
      hCol : Bits64 -> AC.Vector (S defCount) Int32 -> Bits64
      hCol hc = AC.foldlArray (\h, v => mix64 h (cast {to = Bits64} (cast {to = Integer} v))) (mix64 hc 0x9e3779b97f4a7c15)
  in hCol (hCol (hCol (hCol (hCol (mix64 h2 0x3333333333333333) opTag) intW) lhs) rhs) isZ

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
hex16 w = "0x" ++ pack (hexDigits 16 w [])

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

||| Sealed pin extracted from a verified installed `plan.gpup` binary.
export
data InstalledPlanPin : Type where
  MkInstalledPlanPin : PinData -> InstalledPlanPin

export planProfile        : InstalledPlanPin -> GpuProfileId; planProfile        (MkInstalledPlanPin p) = p.meta.profile
export planPlanDigest     : InstalledPlanPin -> String;       planPlanDigest     (MkInstalledPlanPin p) = p.meta.planDigest
export planRequestsDigest : InstalledPlanPin -> String;       planRequestsDigest (MkInstalledPlanPin p) = p.meta.requestsDigest
export planBuildDigest    : InstalledPlanPin -> String;       planBuildDigest    (MkInstalledPlanPin p) = p.meta.buildDigest
export planRowCount       : InstalledPlanPin -> Nat;          planRowCount       (MkInstalledPlanPin p) = p.rowCount
export planH2dBytes       : InstalledPlanPin -> Nat;          planH2dBytes       (MkInstalledPlanPin p) = p.h2dBytes
export planD2hBytes       : InstalledPlanPin -> Nat;          planD2hBytes       (MkInstalledPlanPin p) = p.d2hBytes

checkMeta : DispatchMeta -> DispatchMeta -> Either BatchError ()
checkMeta want got = do
  check (got.profile == want.profile) (BatchWrongDevice want.profile got.profile)
  check (got.grant == want.grant) (BatchWrongGrant want.grant got.grant)
  check (isHex64 want.planDigest && got.planDigest == want.planDigest) (BatchBadDigest PlanDigest)
  check (isHex64 want.requestsDigest && got.requestsDigest == want.requestsDigest) (BatchBadDigest RequestsDigest)
  check (isHex64 want.buildDigest && got.buildDigest == want.buildDigest) (BatchBadDigest BuildDigest)

checkTransfers : Nat -> Nat -> Nat -> Nat -> Either BatchError ()
checkTransfers expH2d gotH2d expD2h gotD2h =
  check (gotH2d == expH2d && gotD2h == expD2h) (BatchTransferBytesMismatch expH2d gotH2d expD2h gotD2h)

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
  checkTransfers (expectedAddZeroH2dBytes rowCount) h2d (expectedAddZeroD2hBytes rowCount) d2h
  check (validDestination dst) (BatchInvalidPlan "invalid destination path")
  Right (MkInstalledPlanPin (MkPinData (MkDispatchMeta profile grant planDig reqDig bldDig) dispatches rowCount h2d d2h dst))

||| Sealed job bound to its installed pin, revision, registry, and digests.
export
data ExpectedDispatchJob : (0 plan : InstalledPlanPin) -> (0 rev : Bits64) -> (0 m : UIRModule) -> Type where
  MkExpectedDispatchJob :
    (pin : InstalledPlanPin) -> (revisionId, registryId : Bits64) ->
    (expectedDispatchOrdinal : Nat) -> (inputsHash, batchDigest : Bits64) ->
    (0 revEq : revisionId = rev) -> ExpectedDispatchJob pin rev m

export jobRevisionId      : ExpectedDispatchJob plan rev m -> Bits64; jobRevisionId      (MkExpectedDispatchJob _ r _ _ _ _ _) = r
export jobRegistryId      : ExpectedDispatchJob plan rev m -> Bits64; jobRegistryId      (MkExpectedDispatchJob _ _ r _ _ _ _) = r
export jobExpectedOrdinal : ExpectedDispatchJob plan rev m -> Nat;    jobExpectedOrdinal (MkExpectedDispatchJob _ _ _ o _ _ _) = o
export jobInputsHash      : ExpectedDispatchJob plan rev m -> Bits64; jobInputsHash      (MkExpectedDispatchJob _ _ _ _ h _ _) = h
export jobBatchDigest     : ExpectedDispatchJob plan rev m -> Bits64; jobBatchDigest     (MkExpectedDispatchJob _ _ _ _ _ d _) = d

export
expectedAddZeroJob :
  {0 rev : Bits64} -> {0 m : UIRModule} ->
  (plan : InstalledPlanPin) -> (registryId : Bits64) ->
  (expectedDispatchOrdinal : Nat) -> (batch : ColumnBatch rev m) ->
  Either BatchError (ExpectedDispatchJob plan rev m)
expectedAddZeroJob (MkInstalledPlanPin p) reg ord batch@(MkColumnBatch rVal revEq _ n _ _ _ _ _ _) = do
  check (reg /= 0) (BatchWrongRegistry 1 0)
  check (ord /= 0) BatchMissingDispatch
  check (n == p.rowCount) (BatchRowCountMismatch p.rowCount n)
  Right (MkExpectedDispatchJob (MkInstalledPlanPin p) rVal reg ord (columnInputsHash batch) (columnBatchDigest batch) revEq)

expectedJobHeader : String
expectedJobHeader =
  "revision_id\tdevice_target\tgrant\tregistry_id\tdispatch_ordinal\texpected_dispatches\tplan_digest\trequests_digest\tbuild_digest\trow_count\th2d_bytes\td2h_bytes\tinputs_hash\tbatch_digest\tdestination\tdispatch_status"

export
formatExpectedJobTsv : ExpectedDispatchJob plan rev m -> String
formatExpectedJobTsv (MkExpectedDispatchJob (MkInstalledPlanPin p) rVal reg ord inH dig _) =
  expectedJobHeader ++ "\n"
  ++ joinBy "\t"
       [ show rVal, show p.meta.profile, show (fpCode p.meta.grant)
       , hex16 reg, show ord, show p.dispatches
       , p.meta.planDigest, p.meta.requestsDigest, p.meta.buildDigest
       , show p.rowCount, show p.h2dBytes, show p.d2hBytes
       , hex16 inH, hex16 dig, p.destination, "PREPARED_UNRUN" ]
  ++ "\n"

||| Strictly parse a 16-column job TSV and bind every field against `plan` and `batch`.
export
parseBoundExpectedJobTsv :
  {0 rev : Bits64} -> {0 m : UIRModule} ->
  (plan : InstalledPlanPin) -> (batch : ColumnBatch rev m) ->
  String -> Either BatchError (ExpectedDispatchJob plan rev m)
parseBoundExpectedJobTsv (MkInstalledPlanPin p) batch@(MkColumnBatch bRev _ _ _ _ _ _ _ _ _) txt = do
  cols <- case filter (/= "") (lines txt) of
    [hdr, row] => check (hdr == expectedJobHeader) (BatchMalformedJob "header mismatch")
               $> forget (Data.String.split (== '\t') row)
    _ => Left (BatchMalformedJob "expected header and single job row")
  let fld : {0 a : Type} -> (String -> Maybe a) -> String -> String -> Either BatchError a
      fld pr nm = reqJust (BatchMalformedJob ("invalid " ++ nm)) . pr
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
      check (validDestination dstS)  (BatchMalformedJob "invalid destination")
      check (revVal == bRev)         (BatchStaleRevision bRev revVal)
      checkMeta p.meta (MkDispatchMeta dev grant planS reqS bldS)
      check (expDsp == p.dispatches) (BatchWrongDispatchCount p.dispatches expDsp)
      check (rows == p.rowCount)     (BatchRowCountMismatch p.rowCount rows)
      checkTransfers p.h2dBytes h2d p.d2hBytes d2h
      job <- expectedAddZeroJob (MkInstalledPlanPin p) reg ord batch
      check (inH == jobInputsHash job)  (BatchInputMismatch (jobInputsHash job) inH)
      check (dig == jobBatchDigest job) (BatchInputMismatch (jobBatchDigest job) dig)
      check (dstS == p.destination)     (BatchWrongDestination p.destination dstS)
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
  transferMs        : Double
  gpuMs             : Double
  readbackMs        : Double
  h2dBytes          : Nat
  d2hBytes          : Nat
  outputsDownloaded : Nat
  outputsTotal      : Nat
  inputsHash        : Bits64
  outputsHash       : Bits64

||| Sealed runner receipt parsed strictly from `Runner.mm`'s `[receipt]` line.
export
data ObservedDispatchReceipt : Type where
  MkObservedDispatchReceipt : ReceiptData -> ObservedDispatchReceipt

export receiptTransferMs : ObservedDispatchReceipt -> Double; receiptTransferMs (MkObservedDispatchReceipt r) = r.transferMs
export receiptGpuMs      : ObservedDispatchReceipt -> Double; receiptGpuMs      (MkObservedDispatchReceipt r) = r.gpuMs
export receiptReadbackMs : ObservedDispatchReceipt -> Double; receiptReadbackMs (MkObservedDispatchReceipt r) = r.readbackMs

||| Sealed completed output observation derived from the downloaded output buffer.
export
data CompletedBatchOutput : Type where
  MkCompletedBatchOutput :
    (observedRowCount, observedOutBytes : Nat) -> (outputsHash : Bits64) ->
    (firstUnclearedSentinel : Maybe Nat) -> (rawSlots : List Int32) ->
    CompletedBatchOutput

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
  _    <- reqF "compile_ms"       parseDecimalDouble
  hMs  <- reqF "h2d_ms"           parseDecimalDouble
  gMs  <- reqF "gpu_ms"           parseDecimalDouble
  dMs  <- reqF "d2h_ms"           parseDecimalDouble
  _    <- reqF "wall_ms"          parseDecimalDouble
  h2d  <- reqF "h2d"              parseBatchNat
  d2h  <- reqF "d2h"              parseBatchNat
  _    <- reqF "allocs"           parseBatchNat
  _    <- reqF "compiles"         parseBatchNat
  inH  <- reqF "inputs_hash"      parseHex16Lower
  outH <- reqF "outputs_hash"     parseHex16Lower
  (dl, tot) <- reqF "outputs"     parseOut
  Right (MkReceiptData (MkDispatchMeta tgt gr plS reqStr bldS) reg ord dsp skip
           stS enS hMs gMs dMs h2d d2h dl tot inH outH)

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

decodeProposalsInternal : ColumnBatch rev m -> List Int32 -> Either BatchError (List AddZeroProposal)
decodeProposalsInternal (MkColumnBatch bRev _ _ bLen meta _ _ lhs rhs isZ) raw =
  go bLen bRev meta lhs rhs isZ 0 raw []
  where
    checkOperand : (n : Nat) -> FnSpan -> AC.Vector n RowEntry -> Nat -> Either BatchError RowEntry
    checkOperand n sp meta idx = do
      check (idx >= sp.startRow && idx < sp.endRow) (BatchCrossFunctionRow idx sp.fnId)
      ent <- reqJust (BatchRowOutOfRange idx n) (vecAt idx meta)
      check (ent.fnId == sp.fnId) (BatchWrongFunction sp.fnId ent.fnId)
      Right ent

    go : (n : Nat) -> Bits64 -> AC.Vector n RowEntry ->
         AC.Vector (S n) Int32 -> AC.Vector (S n) Int32 -> AC.Vector (S n) Int32 ->
         Nat -> List Int32 -> List AddZeroProposal -> Either BatchError (List AddZeroProposal)
    go _ _ _ _ _ _ _ [] acc = Right (reverse acc)
    go n bRev meta lhs rhs isZ r (c :: cs) acc =
      if c == 0 then go n bRev meta lhs rhs isZ (S r) cs acc
      else if c == 1 || c == 2 then do
        MkRowEntry rowFn nid sp <- reqJust (BatchForgedRow r) (vecAt r meta)
        check (r >= sp.startRow && r < sp.nodeEnd) (BatchForgedRow r)
        check (rowFn == sp.fnId) (BatchWrongFunction sp.fnId rowFn)
        let (sCol, zCol) = if c == 1 then (lhs, rhs) else (rhs, lhs)
        sRow <- reqJust (BatchRowOutOfRange r n) (vecAt r sCol)
        zRow <- reqJust (BatchRowOutOfRange r n) (vecAt r zCol)
        check (sRow >= 0 && zRow >= 0) (BatchRowOutOfRange r n)
        let sIdx : Nat = cast sRow; zIdx : Nat = cast zRow
        sEnt <- checkOperand n sp meta sIdx
        _    <- checkOperand n sp meta zIdx
        check (not (c == 2 && vecAt sIdx isZ == Just 1 && vecAt zIdx isZ == Just 1)) (BatchInvalidCode r c)
        go n bRev meta lhs rhs isZ (S r) cs (MkAddZeroProposal bRev sp.fnId r nid sEnt.defId (cast c) :: acc)
      else Left (BatchInvalidCode r c)

||| Only proposals decoded from the exact verified buffer survive at runtime.
export
data CheckedCompletion :
  (0 plan : InstalledPlanPin) -> (0 rev : Bits64) -> (0 dev : GpuProfileId) ->
  (0 m : UIRModule) -> (0 batch : ColumnBatch rev m) -> Type where
  MkCheckedCompletion :
    (0 job : ExpectedDispatchJob plan rev m) -> (0 obs : ObservedDispatchReceipt) ->
    (0 completed : CompletedBatchOutput) -> (decoded : List AddZeroProposal) ->
    CheckedCompletion plan rev (planProfile plan) m batch

||| Sole boundary turning raw completed GPU output into a `CheckedCompletion`,
||| checking plan-bound job, column batch, runner receipt, and output buffer.
export
checkCompletion :
  {0 plan : InstalledPlanPin} -> {0 rev : Bits64} -> {0 m : UIRModule} ->
  (job : ExpectedDispatchJob plan rev m) -> (batch : ColumnBatch rev m) ->
  (obs : ObservedDispatchReceipt) -> (completed : CompletedBatchOutput) ->
  Either BatchError (CheckedCompletion plan rev (planProfile plan) m batch)
checkCompletion job batch obs completed = do
  let MkExpectedDispatchJob (MkInstalledPlanPin pin) _ jReg jOrd jInH jDig _ = job
      MkColumnBatch _ _ _ n _ _ _ _ _ _ = batch
      MkObservedDispatchReceipt r = obs
      MkCompletedBatchOutput outRows outBytes outHash firstSent rawSlots = completed
      actualDig = columnBatchDigest batch
      actualInH = columnInputsHash batch
  check (n == pin.rowCount) (BatchRowCountMismatch pin.rowCount n)
  checkTransfers (expectedAddZeroH2dBytes pin.rowCount) pin.h2dBytes (expectedAddZeroD2hBytes pin.rowCount) pin.d2hBytes
  check (jDig == actualDig) (BatchInputMismatch jDig actualDig)
  check (jInH == actualInH) (BatchInputMismatch jInH actualInH)
  checkMeta pin.meta r.meta
  check (jReg /= 0 && r.registryId == jReg) (BatchWrongRegistry jReg r.registryId)
  check (jOrd /= 0 && r.dispatchOrdinal /= 0 && r.dispatches /= 0) BatchMissingDispatch
  check (r.dispatches == pin.dispatches && r.skippedEmpty == 0)
        (BatchWrongDispatchCount pin.dispatches r.dispatches)
  check (r.dispatchOrdinal == jOrd) (BatchWrongOrdinal jOrd r.dispatchOrdinal)
  check (r.gpuStartSec > 0.0 && r.gpuEndSec > r.gpuStartSec)
        (BatchInvalidTimestamps r.gpuStartSec r.gpuEndSec)
  check (r.outputsDownloaded /= 0 && r.outputsDownloaded == r.outputsTotal)
        (BatchMalformedReceipt "missing downloaded output")
  checkTransfers pin.h2dBytes r.h2dBytes pin.d2hBytes r.d2hBytes
  check (r.inputsHash /= 0 && r.inputsHash == jInH) (BatchInputMismatch jInH r.inputsHash)
  check (outRows == pin.rowCount) (BatchRowCountMismatch pin.rowCount outRows)
  check (outBytes == r.d2hBytes)
        (BatchTransferBytesMismatch pin.h2dBytes r.h2dBytes r.d2hBytes outBytes)
  check (r.outputsHash /= 0 && outHash == r.outputsHash) (BatchOutputMismatch r.outputsHash outHash)
  maybe (Right ()) (Left . BatchSentinelUncleared) firstSent
  decoded <- decodeProposalsInternal batch rawSlots
  Right (MkCheckedCompletion job obs completed decoded)

||| Separate work accounting for one batched add-zero edit.
public export
record BatchEditAccounting where
  constructor MkBatchEditAccounting
  inputEdges      : Nat
  editMetrics     : BatchEditMetrics
  untouchedBodies : Nat
  inputNodeCount  : Nat
  outputNodeCount : Nat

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

||| Validate and apply decoded add-zero proposals via `editAddZeroBatchMeasured`.
export
validateProposalsForEditor :
  {0 imports : RustRegistry} -> {0 plan : InstalledPlanPin} -> {0 rev : Bits64} -> {0 dev : GpuProfileId} ->
  (m : UIRModule) -> (lp : LinkedProof PhPostArrays imports m) ->
  {0 batch : ColumnBatch rev m} -> CheckedCompletion plan rev dev m batch ->
  Either BatchError (ValidatedAddZeroBatch imports rev dev m)
validateProposalsForEditor m lp (MkCheckedCompletion _ _ _ props) = do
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
