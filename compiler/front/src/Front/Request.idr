-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A request is a claim about one checked translation. Only fresh lowering
||| supplies a source graph. No bytes from disk become an instruction.
module Front.Request
import UOp.Typed

import Control.Monad.Identity
import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.String
import Decidable.Equality
import Front
import Front.Builder
import Front.Kernel.Equality
import Concurrent.Process
import Hash.KT128
import UOp.Arena
import UOp.Contract
import UOp.ExtSym
import UOp.HashName
import UOp.Module
import UOp.Op
import UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types
import UOp.Wire
import UOp.WireProofs

%default total

||| Independent request envelope version (`UIRQ 22`). Body encoding stays `UIRM 19`.
public export
requestVersion : Bits8
requestVersion = 22

public export
uirReqMagic : List Bits8
uirReqMagic = [0x55, 0x49, 0x52, 0x51, requestVersion]

public export
data RequestError
  = ErrRequestWire WireError
  | ErrUnboundPlacement String
  | ErrUnsupportedRequestVersion Bits8
  | ErrMalformedRequestSection Bits8
  | ErrMismatchedRequestRoots
  | ErrRequestVerify VerifyError

public export
Eq RequestError where
  ErrRequestWire a == ErrRequestWire b = a == b
  ErrUnboundPlacement a == ErrUnboundPlacement b = a == b
  ErrUnsupportedRequestVersion a == ErrUnsupportedRequestVersion b = a == b
  ErrMalformedRequestSection a == ErrMalformedRequestSection b = a == b
  ErrMismatchedRequestRoots == ErrMismatchedRequestRoots = True
  ErrRequestVerify a == ErrRequestVerify b = a == b
  _ == _ = False

public export
Show RequestError where
  show (ErrRequestWire e) = show e
  show (ErrUnboundPlacement f) =
    "obsolete placement symbol @" ++ f ++ " has no checked domain; rebuild the request from source"
  show (ErrUnsupportedRequestVersion v) =
    "unsupported UIRQ version " ++ show v ++ "; expected " ++ show requestVersion ++ " (rebuild from source)"
  show (ErrMalformedRequestSection tag) = "malformed UIRQ framed section " ++ show tag
  show ErrMismatchedRequestRoots = "UIRQ claim roots do not match embedded UIRM body roots"
  show (ErrRequestVerify e) = show e

-- Collapse duplicate slashes and trailing slash without stripping directories,
-- so `/dirA/Main.idr` and `/dirB/Main.idr` remain distinct origins.
normalizeOrigin : String -> String
normalizeOrigin s = pack (trimTrailing (collapse (unpack s)))
  where
    collapse : List Char -> List Char
    collapse ('/' :: '/' :: rest) = collapse ('/' :: rest)
    collapse (c :: rest) = c :: collapse rest
    collapse [] = []

    trimTrailing : List Char -> List Char
    trimTrailing cs = case reverse cs of
      ('/' :: more@(_ :: _)) => reverse more
      _                      => cs

public export
frameSection : Bits8 -> List Bits8 -> List Bits8
frameSection tag body = tag :: encodeNat (length body) ++ body

||| Exact invertible section decomposition of the `UIRQ 22` claim prefix.
public export
record ClaimSections where
  constructor MkClaimSections
  abi       : Maybe (List Bits8)
  closure   : List Bits8
  carrier   : List Bits8
  equations : List Bits8
  layout    : List Bits8
  numeric   : List Bits8
  effects   : List Bits8
  grant     : List Bits8

public export
encodeAbi : Maybe (List Bits8) -> List Bits8
encodeAbi Nothing    = [0]
encodeAbi (Just api) = 1 :: libraryMagic ++ encodeNat (length api) ++ api

public export
encodeClaimSections : ClaimSections -> List Bits8
encodeClaimSections s =
  uirReqMagic ++
  (encodeAbi s.abi ++
   (frameSection 1 s.closure ++
    (frameSection 2 s.carrier ++
     (frameSection 3 s.equations ++
      (frameSection 4 s.layout ++
       (frameSection 5 s.numeric ++
        (frameSection 6 s.effects ++
         frameSection 7 s.grant)))))))

encodeProducer : (String, Bits64, Bits64, Bits64, Bits64) -> List Bits8
encodeProducer (name, a, b, c, d) = encodeString name ++ concatMap encodeBits64LE [a, b, c, d]

encodeRowExtent : RowExtent -> List Bits8
encodeRowExtent (FixedRows m) = 0 :: encodeNat m
encodeRowExtent ArgumentRows  = [1]

encodeConstruction : KernelConstruction -> List Bits8
encodeConstruction (ConstructDenseProduct name rows cols inner prec layout law seed) =
  0 :: encodeString name ++ encodeRowExtent rows ++ encodeNat cols ++ encodeNat inner ++
  densePrecCode prec ::
  (case layout of
     RhsNormal => [0]; RhsTransposed => [1]; RhsBlockedN bn => 2 :: encodeNat bn) ++
  fpCode law :: encodeBits64LE seed
encodeConstruction (ConstructRowScale name rows cols rs cs off bits) =
  1 :: encodeString name ++ encodeRowExtent rows ++ concatMap encodeNat [cols, rs, cs, off] ++ encodeBits64LE bits
encodeConstruction (ConstructRowSum name rows cols rs cs off law bits res) =
  2 :: encodeString name ++ encodeRowExtent rows ++ concatMap encodeNat [cols, rs, cs, off] ++
  fpCode law :: encodeBits64LE bits ++
  (case res of RawRowOut => [0]; ScaledRowOut b => 1 :: encodeBits64LE b; BothRowOut b => 2 :: encodeBits64LE b)
encodeConstruction (ConstructWeightedRows name rows bits) =
  3 :: encodeString name ++ encodeRowExtent rows ++ encodeBits64LE bits

encodeDesc : ContractionDesc -> List Bits8
encodeDesc d =
  concatMap encodeId [d.mExtent, d.nExtent, d.kExtent, d.lhsStride, d.outStride] ++
  (case d.rhsStorage of RhsStrided t p => 0 :: encodeBool t ++ encodeId p; RhsBlockedN bn => 1 :: encodeNat bn) ++
  encodeMaybe encodeNat d.rowOffSlot ++ concatMap encodeNat [d.lhsSlot, d.rhsSlot, d.outBufSlot] ++
  concatMap encodeTy [d.inputTy, d.outTy, d.accTy] ++
  (case d.inputRounding of InputExact => 0; InputViaF16 => 1) ::
  (case d.form of
     FormDenseSingle => [0]
     FormGateUpGeGlu u => 1 :: encodeId u
     FormOnlineVocabStage1 nc cc invT sc rhs msk pSum pW pArg ccFpc =>
       2 :: encodeId nc ++ encodeId cc ++ encodeNat invT ++ encodeNat sc ++
       colRead rhs :: encodeMaybe (\(m, r) => encodeNat m ++ [colRead r]) msk ++
       concatMap encodeNat [pSum, pW, pArg] ++ [fpCode ccFpc]) ++
  [fpCode d.fpContract]
  where
    colRead : ColumnRead -> Bits8
    colRead LogicalColumns = 0
    colRead WholeChunks = 1

encodeConstructionClaim : Maybe (KernelConstruction, Either ContractionReject ConstructionClaim) -> List Bits8
encodeConstructionClaim Nothing = [0]
encodeConstructionClaim (Just (spec, Left rej)) = 1 :: encodeConstruction spec ++ encodeString (show rej)
encodeConstructionClaim (Just (spec, Right (ProductClaim (d, seed, r, c)))) =
  2 :: encodeConstruction spec ++ encodeDesc d ++ encodeBits64LE (cast seed) ++ encodeId r ++ encodeId c
encodeConstructionClaim (Just (spec, Right (ArrayClaim r c))) =
  3 :: encodeConstruction spec ++ encodeId r ++ encodeId c

public export
discharge : CarrierOutcome -> List Bits8
discharge use =
  let home = (carrierOrigin use).occFn
      bs = carrierBytes use
  in encodeId home ++ encodeNat (length bs) ++ bs

encodeKernelSite : KernelSite -> List Bits8
encodeKernelSite s = encodeLoc s.loc ++ encodeNat s.ordinal ++ encodeProducer s.producer

-- Version the claim independently of `UIRM 19`. Seven length-framed sections
-- separate closure, normalized carrier + kernel site, mandatory equations,
-- physical layout, numerical mode, effects/providers, and process grant.
public export
claimSections : (hw : HwTarget) -> SourceGraph hw imports -> ClaimSections
claimSections hw src =
  let t = hwTargetId hw
      abi = case src.product of
              ProgramImage => Nothing
              LibraryImage api => Just api
      facts = src.interpretation
      run = src.intent
      kernelFp = case run.artifact of EmitKernel _ (Grid _ _ g) => [1, fpCode g]; _ => [0]
      closureSec =
        encodeList encodeProducer facts.producers ++ encodeString (normalizeOrigin src.origin) ++
        encodeString run.programName ++ encodeRoots src.input.mod.roots
      carrierSec = encodeList discharge facts.uses ++ encodeMaybe encodeKernelSite facts.kernelOrigin
      equationsSec = encodeBool run.improve ++ encodeList encodeString run.rules
      layoutSec =
        concreteTargetCode t :: maybe [] (\p => [gpuProfileCode p]) (executionProfile t) ++
        encodeNat run.units ++ encodeBool run.debug ++ encodeBool run.thin ++ output run.artifact
      numericSec = encodeBool run.checked ++ kernelFp
      effectsSec = encodeList encodeString run.providers
      grantSec = encodeMaybe (encodeNat . budgetProcesses) run.tools
  in MkClaimSections abi closureSec carrierSec equationsSec layoutSec numericSec effectsSec grantSec
  where
    gpu : PlanRequest p -> List Bits8
    gpu ReqElement = [0]
    gpu ReqWarpReduce = [1]
    gpu ReqGroupReduce = [2]
    gpu (ReqMatrixFixed s) =
      [3, tileKindCode s.tileKind] ++
      concatMap encodeNat [s.tileM, s.tileN, s.tileK, s.sgM, s.sgN, s.threadsX, s.threadsY,
                           s.smemPadElems, s.pipelineStages, s.tmemCols, s.clusterBlocks, s.splitK, s.sharedBytes] ++
      concatMap encodeBool [s.stageLhsSmem, s.stageRhsSmem, s.useXorSwizzle, s.dynamicSharedOptIn]

    order : KernelOrder -> List Bits8
    order (Rows _ CPUArray) = [0]
    order (Rows _ (CPUMatrix m n)) = 1 :: (encodeNat m ++ encodeNat n)
    order (Grid p req grant) = [2, gpuProfileCode p, fpCode grant] ++ gpu req

    output : EmitKind -> List Bits8
    output EmitExe = [0]; output EmitObj = [1]; output EmitLlvm = [2]
    output EmitAsm = [3]; output EmitUir = [4]
    output (EmitKernel k o) =
      [7, concreteTargetCode (hwTargetId (kernelHardware o))] ++
      encodeConstructionClaim (constructionClaim k) ++ order o

public export
claim : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
claim hw src = encodeClaimSections (claimSections hw src)

public export
encodeRequestHeader : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
encodeRequestHeader hw src = claim hw src ++ encodeModuleHeader src.input.mod []

public export
requestBytes : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
requestBytes hw src = encodeRequestHeader hw src ++ encodeListElems encodeFnBody src.input.mod.fns

public export
CanonicalCapture : (hw : HwTarget) -> SourceGraph hw imports -> Type
CanonicalCapture hw src =
  let m = src.input.mod in
  (requestBytes hw src = claim hw src ++ encodeModule m, decodeModule (encodeModule m) = Right m)

public export
foldChunksM : Monad f => (a -> List Bits8) -> (acc -> List Bits8 -> f acc) -> acc -> List a -> f acc
foldChunksM _ _ acc [] = pure acc
foldChunksM enc step acc (x :: xs) =
  step acc (enc x) >>= \next => foldChunksM enc step next xs

||| Single canonical streaming fold over the checked `UIRQ 22` request:
||| emits the framed header chunk followed by each encoded `FnGraph` body in
||| exact module order. Consumed by `Delivery` (`Save` / `Revalidate`) and
||| `GpuPlan` with bounded live scratch buffers (zero whole-request copy).
public export
foldRequestChunksM : Monad f => (acc -> List Bits8 -> f acc) -> acc ->
                     (hw : HwTarget) -> SourceGraph hw imports -> f acc
foldRequestChunksM step init hw src =
  step init (encodeRequestHeader hw src) >>= \a0 => foldChunksM encodeFnBody step a0 src.input.mod.fns

||| Pure specialization of `foldRequestChunksM` under `Identity` (exact same
||| single traversal, zero duplicated ordering or encoding logic).
public export
foldRequestChunks : (acc -> List Bits8 -> acc) -> acc ->
                    (hw : HwTarget) -> SourceGraph hw imports -> acc
foldRequestChunks step init hw src =
  runIdentity (foldRequestChunksM {f = Identity} (\a, bs => Id (step a bs)) init hw src)

||| Stream the canonical `UIRQ 22` request chunk by chunk via `foldRequestChunksM`.
export
feedRequestChunks : Monad f => (List Bits8 -> f ()) -> (hw : HwTarget) -> SourceGraph hw imports -> f ()
feedRequestChunks emit = foldRequestChunksM (\(), chunk => emit chunk) ()

||| Exact byte length computed via the single `foldRequestChunks` traversal
||| (zero whole-request byte-list materialization).
export
requestByteLength : (hw : HwTarget) -> SourceGraph hw imports -> Nat
requestByteLength = foldRequestChunks (\acc, chunk => acc + length chunk) 0

0 lengthAppend : (xs, ys : List a) -> length (xs ++ ys) = length xs + length ys
lengthAppend [] _ = Refl
lengthAppend (_ :: xs) ys = cong S (lengthAppend xs ys)

-- Both consumers respect concatenation. Prove the traversal once without
-- expanding the body codec or allocating a second list of chunks.
0 foldMeasure : (enc : a -> List Bits8) -> (step : t -> List Bits8 -> t) ->
                (0 done : (z : t) -> step z [] = z) ->
                (0 split : (z : t) -> (xs, ys : List Bits8) -> step z (xs ++ ys) = step (step z xs) ys) ->
                (z : t) -> (xs : List a) ->
                runIdentity (foldChunksM {f=Identity} enc (\v, bs => Id (step v bs)) z xs) =
                step z (encodeListElems enc xs)
foldMeasure _ _ done _ z [] = sym (done z)
foldMeasure enc step done split z (x :: xs) =
  trans (foldMeasure enc step done split (step z (enc x)) xs)
        (sym (split z (enc x) (encodeListElems enc xs)))

export
0 foldRequestConcat : (hw : HwTarget) -> (src : SourceGraph hw imports) ->
                      foldRequestChunks (++) [] hw src = requestBytes hw src
foldRequestConcat hw src = foldMeasure encodeFnBody (++) appendNilRightNeutral appendAssociative
                                      (encodeRequestHeader hw src) src.input.mod.fns

export
0 foldRequestCanonical : (hw : HwTarget) -> (src : SourceGraph hw imports) ->
                         CanonicalCapture hw src ->
                         foldRequestChunks (++) [] hw src = claim hw src ++ encodeModule src.input.mod
foldRequestCanonical hw src (eq, _) = trans (foldRequestConcat hw src) eq

export
0 requestByteLengthExact : (hw : HwTarget) -> (src : SourceGraph hw imports) ->
                           requestByteLength hw src = length (requestBytes hw src)
requestByteLengthExact hw src =
  trans (foldMeasure encodeFnBody (\n, bs => n + length bs) plusZeroRightNeutral split
                     (length (encodeRequestHeader hw src)) src.input.mod.fns)
        (sym (lengthAppend (encodeRequestHeader hw src) (encodeListElems encodeFnBody src.input.mod.fns)))
  where
    0 split : (n : Nat) -> (xs, ys : List Bits8) -> n + length (xs ++ ys) = (n + length xs) + length ys
    split n xs ys = trans (cong (n +) (lengthAppend xs ys)) (plusAssociative n (length xs) (length ys))

export
0 requestByteLengthCanonical : (hw : HwTarget) -> (src : SourceGraph hw imports) ->
                               CanonicalCapture hw src ->
                               requestByteLength hw src = length (claim hw src ++ encodeModule src.input.mod)
requestByteLengthCanonical hw src (eq, _) =
  trans (requestByteLengthExact hw src) (cong length eq)

||| Parsed kernel dispatch order from `UIRQ 22` Section 4.
public export
data CheckedKernelOrder
  = OrderCpuArray
  | OrderCpuMatrix Nat Nat
  | OrderGpuGrid GpuProfileId FpContract

||| Parsed target artifact kind from `UIRQ 22` Section 4.
public export
data CheckedArtifactKind
  = ArtifactExe
  | ArtifactObj
  | ArtifactLlvm
  | ArtifactAsm
  | ArtifactUir
  | ArtifactKernel ConcreteTarget CheckedKernelOrder

||| Parsed and validated physical layout section (`UIRQ 22` Section 4).
public export
record CheckedLayoutSection where
  constructor MkCheckedLayoutSection
  target   : ConcreteTarget
  profile  : Maybe GpuProfileId
  units    : Nat
  debug    : Bool
  thin     : Bool
  artifact : CheckedArtifactKind

||| Parsed and validated `UIRQ 22` claim sections (replaces Unit-blind
||| `checkClaimSections` so parsed fields are retained once at admission).
public export
record CheckedClaimSections where
  constructor MkCheckedClaimSections
  discharges    : List (FnId, List Bits8)
  hasKernelSite : Bool
  improve       : Bool
  rules         : List String
  layout        : CheckedLayoutSection
  checked       : Bool
  kernelFp      : Maybe FpContract
  providers     : List String
  grant         : Maybe Nat

||| Verification evidence minted once at `decodeRequestEnvelope` (inspection-only;
||| cannot manufacture a `SourceGraph` or bypass `FromSource`).
public export
data EnvelopeVerification : (0 decoded : UIRModule) -> Type where
  VerifiedNoRust   : LinkedProof PhPreDefunc UOp.ExtSym.noImports decoded -> EnvelopeVerification decoded
  VerifiedRustHost : (0 decoded : UIRModule) -> EnvelopeVerification decoded

||| Inspection-only view of a decoded `UIRQ 22` envelope (grants NO authority).
public export
record RequestEnvelope where
  constructor MkRequestEnvelope
  version         : Bits8
  libraryContract : Maybe (List Bits8)
  roots           : List1 FnId
  claims          : CheckedClaimSections
  grant           : Maybe Nat
  grantBytes      : List Bits8
  decoded         : UIRModule
  verified        : EnvelopeVerification decoded
  bodyBytes       : List Bits8

public export
readFramedTake : Bits8 -> Nat -> (List Bits8, List Bits8) -> Either RequestError (List Bits8, List Bits8)
readFramedTake tag len (sec, more) =
  if length sec == len then Right (sec, more) else Left (ErrMalformedRequestSection tag)

public export
readFramed : Bits8 -> List Bits8 -> Either RequestError (List Bits8, List Bits8)
readFramed tag bs = case mapFst ErrRequestWire (decodeNat bs) of
  Left err => Left err
  Right (len, payload) => readFramedTake tag len (splitAt len payload)

public export
readSection : Bits8 -> List Bits8 -> Either RequestError (List Bits8, List Bits8)
readSection expected (tag :: rest) =
  if tag == expected then readFramed expected rest else Left (ErrMalformedRequestSection expected)
readSection expected [] = Left (ErrMalformedRequestSection expected)

public export
readAbi : List Bits8 -> Either RequestError (Maybe (List Bits8), List Bits8)
readAbi (0 :: rest) = Right (Nothing, rest)
readAbi (1 :: rest) = case mapFst ErrRequestWire (readWirePrefix (ErrBadMagic ContainerLibrary) libraryMagic rest) of
  Left err => Left err
  Right after => map (mapFst Just) (readFramed 0 after)
readAbi _ = Left (ErrMalformedRequestSection 0)

public export
readClaimPrefix : List Bits8 -> Either RequestError (ClaimSections, List Bits8)
readClaimPrefix (0x55 :: 0x49 :: 0x52 :: 0x51 :: ver :: rest) =
  if ver /= requestVersion then Left (ErrUnsupportedRequestVersion ver)
  else case readAbi rest of
    Left e => Left e
    Right (abi, r0) => case readSection 1 r0 of
      Left e => Left e
      Right (c1, r1) => case readSection 2 r1 of
        Left e => Left e
        Right (c2, r2) => case readSection 3 r2 of
          Left e => Left e
          Right (c3, r3) => case readSection 4 r3 of
            Left e => Left e
            Right (c4, r4) => case readSection 5 r4 of
              Left e => Left e
              Right (c5, r5) => case readSection 6 r5 of
                Left e => Left e
                Right (c6, r6) => case readSection 7 r6 of
                  Left e => Left e
                  Right (c7, body) => Right (MkClaimSections abi c1 c2 c3 c4 c5 c6 c7, body)
readClaimPrefix _ = Left (ErrRequestWire (ErrBadMagic ContainerRequest))

readProducer : List Bits8 -> Either WireError ((String, Bits64, Bits64, Bits64, Bits64), List Bits8)
readProducer bs =
  bindE (decodeString bs) $ \(nm, a0) =>
  bindE (decodeBits64LE a0) $ \(a, a1) =>
  bindE (decodeBits64LE a1) $ \(b, a2) =>
  bindE (decodeBits64LE a2) $ \(c, a3) =>
  bindE (decodeBits64LE a3) $ \(d, rest) => Right ((nm, a, b, c, d), rest)

readKernelSite : List Bits8 -> Either WireError ((), List Bits8)
readKernelSite bs =
  bindE (decodeLoc bs) $ \(_, r1) =>
  bindE (decodeNat r1) $ \(_, r2) =>
  bindE (readProducer r2) $ \(_, r3) =>
  Right ((), r3)

readClosureRoots : List Bits8 -> Either RequestError (List1 FnId)
readClosureRoots sec = do
  (_, r1) <- mapFst ErrRequestWire (decodeList readProducer sec)
  (_, r2) <- mapFst ErrRequestWire (decodeString r1)
  (_, r3) <- mapFst ErrRequestWire (decodeString r2)
  (roots, []) <- mapFst ErrRequestWire (decodeRoots r3) | _ => Left (ErrMalformedRequestSection 1)
  Right roots

checkPlacements : UIRModule -> Either RequestError ()
checkPlacements m = case find (\f => fastHasPrefix "idris_batch_" f.fnName || fastHasPrefix "idris_at_home_" f.fnName) m.fns of
  Just f => Left (ErrUnboundPlacement f.fnName)
  Nothing => Right ()

public export
readDischarge : List Bits8 -> Either RequestError ((FnId, List Bits8), List Bits8)
readDischarge bs = case mapFst ErrRequestWire (decodeId bs) of
  Left err => Left err
  Right (fn, r1) => case readFramed 2 r1 of
    Left err => Left err
    Right (payload, rest) => Right ((fn, payload), rest)

public export
readDischargesGo : Nat -> List Bits8 -> Either RequestError (List (FnId, List Bits8), List Bits8)
readDischargesGo Z r = Right ([], r)
readDischargesGo (S k) r = case readDischarge r of
  Left err => Left err
  Right (item, r1) => case readDischargesGo k r1 of
    Left err => Left err
    Right (items, r2) => Right (item :: items, r2)

public export
readDischarges : List Bits8 -> Either RequestError (List (FnId, List Bits8), List Bits8)
readDischarges bs = case mapFst ErrRequestWire (decodeNat bs) of
  Left err => Left err
  Right (n, r0) => readDischargesGo n r0

readByte4 : List Bits8 -> Either RequestError (Bits8, List Bits8)
readByte4 (b :: rest) = Right (b, rest)
readByte4 []          = Left (ErrMalformedRequestSection 4)

skipMany4 : Nat -> (List Bits8 -> Either RequestError (a, List Bits8)) -> List Bits8 -> Either RequestError (List Bits8)
skipMany4 Z _ rest = Right rest
skipMany4 (S k) dec bs = do
  (_, r1) <- dec bs
  skipMany4 k dec r1

skipNats4 : Nat -> List Bits8 -> Either RequestError (List Bits8)
skipNats4 k = skipMany4 k (mapFst ErrRequestWire . decodeNat)

skipIds4 : Nat -> List Bits8 -> Either RequestError (List Bits8)
skipIds4 k = skipMany4 k (mapFst ErrRequestWire . decodeId {space = Definitions})

requireFp4 : List Bits8 -> Either RequestError (FpContract, List Bits8)
requireFp4 bs = do
  (b, rest) <- readByte4 bs
  case fpFromCode b of
    Just fp => Right (fp, rest)
    Nothing => Left (ErrMalformedRequestSection 4)

requireColRead4 : List Bits8 -> Either RequestError (List Bits8)
requireColRead4 (0 :: rest) = Right rest
requireColRead4 (1 :: rest) = Right rest
requireColRead4 _           = Left (ErrMalformedRequestSection 4)

gpuProfileFromCode4 : Bits8 -> Maybe GpuProfileId
gpuProfileFromCode4 b = find (\p => gpuProfileCode p == b) allGpuProfiles

skipRowExtent4 : List Bits8 -> Either RequestError (List Bits8)
skipRowExtent4 (0 :: rest) = map snd (mapFst ErrRequestWire (decodeNat rest))
skipRowExtent4 (1 :: rest) = Right rest
skipRowExtent4 _           = Left (ErrMalformedRequestSection 4)

skipConstruction4 : List Bits8 -> Either RequestError (List Bits8)
skipConstruction4 (0 :: rest) = do
  (_, r1) <- mapFst ErrRequestWire (decodeString rest)
  r2 <- skipRowExtent4 r1
  r3 <- skipNats4 2 r2
  (prec, r4) <- readByte4 r3
  unless (prec <= 6) (Left (ErrMalformedRequestSection 4))
  r5 <- case r4 of
    0 :: more => Right more
    1 :: more => Right more
    2 :: more => do
      (bn, after) <- mapFst ErrRequestWire (decodeNat more)
      unless (isPow2Block bn) (Left (ErrMalformedRequestSection 4))
      Right after
    _         => Left (ErrMalformedRequestSection 4)
  (_, r6) <- requireFp4 r5
  map snd (mapFst ErrRequestWire (decodeBits64LE r6))
skipConstruction4 (1 :: rest) = do
  (_, r1) <- mapFst ErrRequestWire (decodeString rest)
  r2 <- skipRowExtent4 r1
  r3 <- skipNats4 4 r2
  map snd (mapFst ErrRequestWire (decodeBits64LE r3))
skipConstruction4 (2 :: rest) = do
  (_, r1) <- mapFst ErrRequestWire (decodeString rest)
  r2 <- skipRowExtent4 r1
  r3 <- skipNats4 4 r2
  (_, r4) <- requireFp4 r3
  (_, r5) <- mapFst ErrRequestWire (decodeBits64LE r4)
  case r5 of
    0 :: more => Right more
    1 :: more => map snd (mapFst ErrRequestWire (decodeBits64LE more))
    2 :: more => map snd (mapFst ErrRequestWire (decodeBits64LE more))
    _         => Left (ErrMalformedRequestSection 4)
skipConstruction4 (3 :: rest) = do
  (_, r1) <- mapFst ErrRequestWire (decodeString rest)
  r2 <- skipRowExtent4 r1
  map snd (mapFst ErrRequestWire (decodeBits64LE r2))
skipConstruction4 _ = Left (ErrMalformedRequestSection 4)

skipDesc4 : List Bits8 -> Either RequestError (List Bits8)
skipDesc4 bs = do
  r1 <- skipIds4 5 bs
  r2 <- case r1 of
    0 :: more => do
      (_, a) <- mapFst ErrRequestWire (decodeBool more)
      skipIds4 1 a
    1 :: more => map snd (mapFst ErrRequestWire (decodeNat more))
    _         => Left (ErrMalformedRequestSection 4)
  (_, r3) <- mapFst ErrRequestWire (decodeMaybe decodeNat r2)
  r4 <- skipNats4 3 r3
  r5 <- skipMany4 3 (mapFst ErrRequestWire . decodeTy) r4
  (rnd, r6) <- readByte4 r5
  unless (rnd == 0 || rnd == 1) (Left (ErrMalformedRequestSection 4))
  r7 <- case r6 of
    0 :: more => Right more
    1 :: more => skipIds4 1 more
    2 :: more => do
      a1 <- skipIds4 2 more
      a2 <- skipNats4 2 a1
      a3 <- requireColRead4 a2
      a4 <- case a3 of
        0 :: rest => Right rest
        1 :: rest => do
          (_, b1) <- mapFst ErrRequestWire (decodeNat rest)
          requireColRead4 b1
        _         => Left (ErrMalformedRequestSection 4)
      a5 <- skipNats4 3 a4
      map snd (requireFp4 a5)
    _         => Left (ErrMalformedRequestSection 4)
  map snd (requireFp4 r7)

skipConstructionClaim4 : List Bits8 -> Either RequestError (List Bits8)
skipConstructionClaim4 (0 :: rest) = Right rest
skipConstructionClaim4 (1 :: rest) = do
  r1 <- skipConstruction4 rest
  map snd (mapFst ErrRequestWire (decodeString r1))
skipConstructionClaim4 (2 :: rest) = do
  r1 <- skipConstruction4 rest
  r2 <- skipDesc4 r1
  (_, r3) <- mapFst ErrRequestWire (decodeBits64LE r2)
  skipIds4 2 r3
skipConstructionClaim4 (3 :: rest) = do
  r1 <- skipConstruction4 rest
  skipIds4 2 r1
skipConstructionClaim4 _ = Left (ErrMalformedRequestSection 4)

skipGpuReq4 : GpuProfileId -> List Bits8 -> Either RequestError (List Bits8)
skipGpuReq4 _ (0 :: rest) = Right rest
skipGpuReq4 _ (1 :: rest) = Right rest
skipGpuReq4 (ProfMetal _) (2 :: rest) = Right rest
skipGpuReq4 _ (3 :: tk :: rest) = do
  unless (isJust (tileKindFromCode tk)) (Left (ErrMalformedRequestSection 4))
  r1 <- skipNats4 13 rest
  skipMany4 4 (mapFst ErrRequestWire . decodeBool) r1
skipGpuReq4 _ _ = Left (ErrMalformedRequestSection 4)

readKernelOrder4 : ConcreteTarget -> List Bits8 -> Either RequestError (CheckedKernelOrder, List Bits8)
readKernelOrder4 kTgt (0 :: rest) = do
  unless (kTgt /= TgtWasm64 && isNothing (executionProfile kTgt)) (Left (ErrMalformedRequestSection 4))
  Right (OrderCpuArray, rest)
readKernelOrder4 kTgt (1 :: rest) = do
  unless (kTgt /= TgtWasm64 && isNothing (executionProfile kTgt)) (Left (ErrMalformedRequestSection 4))
  (m, r0) <- mapFst ErrRequestWire (decodeNat rest)
  (n, r1) <- mapFst ErrRequestWire (decodeNat r0)
  Right (OrderCpuMatrix m n, r1)
readKernelOrder4 kTgt (2 :: pByte :: fpByte :: rest) = do
  Just p <- pure (gpuProfileFromCode4 pByte) | Nothing => Left (ErrMalformedRequestSection 4)
  unless (kTgt == TgtGpu p) (Left (ErrMalformedRequestSection 4))
  Just fp <- pure (fpFromCode fpByte) | Nothing => Left (ErrMalformedRequestSection 4)
  r1 <- skipGpuReq4 p rest
  Right (OrderGpuGrid p fp, r1)
readKernelOrder4 _ _ = Left (ErrMalformedRequestSection 4)

readArtifact4 : List Bits8 -> Either RequestError (CheckedArtifactKind, List Bits8)
readArtifact4 (0 :: rest) = Right (ArtifactExe, rest)
readArtifact4 (1 :: rest) = Right (ArtifactObj, rest)
readArtifact4 (2 :: rest) = Right (ArtifactLlvm, rest)
readArtifact4 (3 :: rest) = Right (ArtifactAsm, rest)
readArtifact4 (4 :: rest) = Right (ArtifactUir, rest)
readArtifact4 (7 :: kTgtByte :: rest) = do
  Just kTgt <- pure (concreteTargetFromCode kTgtByte) | Nothing => Left (ErrMalformedRequestSection 4)
  r1 <- skipConstructionClaim4 rest
  (ord, r2) <- readKernelOrder4 kTgt r1
  Right (ArtifactKernel kTgt ord, r2)
readArtifact4 _ = Left (ErrMalformedRequestSection 4)

||| Semantically parse and validate `UIRQ 22` Section 4 (target, GPU profile,
||| units, flags, artifact, kernel construction claim, order, and trailing bytes).
public export
parseLayoutSection : List Bits8 -> Either RequestError CheckedLayoutSection
parseLayoutSection bs = do
  (tByte, r0) <- readByte4 bs
  Just tgt <- pure (concreteTargetFromCode tByte) | Nothing => Left (ErrMalformedRequestSection 4)
  (mProf, r1) <- case executionProfile tgt of
    Nothing => Right (Nothing, r0)
    Just expP => do
      (pByte, rP) <- readByte4 r0
      Just p <- pure (gpuProfileFromCode4 pByte) | Nothing => Left (ErrMalformedRequestSection 4)
      unless (p == expP) (Left (ErrMalformedRequestSection 4))
      Right (Just p, rP)
  (units, r2) <- mapFst ErrRequestWire (decodeNat r1)
  (dbg, r3) <- mapFst ErrRequestWire (decodeBool r2)
  (thin, r4) <- mapFst ErrRequestWire (decodeBool r3)
  (art, rEnd) <- readArtifact4 r4
  unless (null rEnd) (Left (ErrMalformedRequestSection 4))
  Right (MkCheckedLayoutSection tgt mProf units dbg thin art)

parseClaimSections : ClaimSections -> Either RequestError CheckedClaimSections
parseClaimSections secs = do
  (dischs, cr1) <- readDischarges secs.carrier
  (mSite, crEnd) <- mapFst ErrRequestWire (decodeMaybe readKernelSite cr1)
  unless (null crEnd) (Left (ErrMalformedRequestSection 2))
  (imp, eq1) <- mapFst ErrRequestWire (decodeBool secs.equations)
  (rules, eqEnd) <- mapFst ErrRequestWire (decodeList decodeString eq1)
  unless (null eqEnd) (Left (ErrMalformedRequestSection 3))
  lay <- parseLayoutSection secs.layout
  (chk, num1) <- mapFst ErrRequestWire (decodeBool secs.numeric)
  kFp <- case num1 of
    [0]    => Right Nothing
    [1, b] => maybe (Left (ErrMalformedRequestSection 5)) (Right . Just) (fpFromCode b)
    _      => Left (ErrMalformedRequestSection 5)
  let layFp : Maybe FpContract
      layFp = case lay.artifact of
        ArtifactKernel _ (OrderGpuGrid _ fp) => Just fp
        _ => Nothing
  unless (kFp == layFp) (Left (ErrMalformedRequestSection 5))
  (effs, effEnd) <- mapFst ErrRequestWire (decodeList decodeString secs.effects)
  unless (null effEnd) (Left (ErrMalformedRequestSection 6))
  (gr, grEnd) <- mapFst ErrRequestWire (decodeMaybe decodeNat secs.grant)
  unless (null grEnd) (Left (ErrMalformedRequestSection 7))
  Right (MkCheckedClaimSections dischs (maybe False (const True) mSite) imp rules lay chk kFp effs gr)

||| Validate and inspect a `UIRQ 22` byte stream without minting any executable
||| graph. Refuses `UIRQ <= 21`, truncated/reordered section frames, malformed
||| section payloads, modified late body bytes, root mismatches, duplicate labels,
||| multi-root program images, and trailing bytes.
export
decodeRequestEnvelope : List Bits8 -> Either RequestError RequestEnvelope
decodeRequestEnvelope bytes = do
  (secs, bodyBytes) <- readClaimPrefix bytes
  claimRoots <- readClosureRoots secs.closure
  claims <- parseClaimSections secs
  decoded <- mapFst ErrRequestWire (decodeModule bodyBytes)
  checkPlacements decoded
  unless (claimRoots == decoded.roots) (Left ErrMismatchedRequestRoots)
  case secs.abi of
    Nothing => case forget decoded.roots of
      [_] => Right ()
      _   => Left (ErrMalformedRequestSection 1)
    Just contractBytes => do
      let findRoot = \fn => find (\f => f.fnId == fn) decoded.fns
      Just rootFns <- pure (traverse findRoot (forget decoded.roots))
        | Nothing => Left (ErrMalformedRequestSection 0)
      _ <- mapFst (const (ErrMalformedRequestSection 0)) (admitLibraryContract contractBytes decoded.sums rootFns)
      Right ()
  link <- mapFst ErrRequestVerify (inspectPreDefunc decoded)
  let verified = maybe (VerifiedRustHost decoded) VerifiedNoRust link
  Right (MkRequestEnvelope requestVersion secs.abi claimRoots claims claims.grant secs.grant decoded verified bodyBytes)

0 pushed : (as : List Bits8) -> {0 bs, tail, all : List Bits8} -> bs ++ tail = all -> (as ++ bs) ++ tail = as ++ all
pushed as {bs} {tail} same = trans (sym (appendAssociative as bs tail)) (cong (as ++) same)

export
captureProof : (hw : HwTarget) -> (src : SourceGraph hw imports) -> Either RequestError (Proven (CanonicalCapture hw src))
captureProof hw src = do
  checkPlacements src.input.mod
  traverse_ (\s => mapFst ErrRequestWire (const () <$> wireStringRoundtrip s))
    (normalizeOrigin src.origin :: src.intent.programName :: src.intent.rules ++ src.intent.providers ++ map fst src.interpretation.producers)
  Because body <- mapFst ErrRequestWire (wireModuleRoundtrip src.input.mod)
  Right (Because (pushed (claim hw src) {bs = encodeModuleHeader src.input.mod []} $
    cong (uirModMagic ++) $ pushed (encodeRoots src.input.mod.roots) $
    pushed (encodeList encodeSumDecl src.input.mod.sums) $ pushed (encodeList encodeClosSig src.input.mod.closures) $
    pushed (encodeNat (length src.input.mod.fns)) Refl, body))

-- 100% erased receipt non-borrowing theorems over the exact `UIRQ 22` bytes.
0 splitAtAppend : (xs, ys : List a) -> splitAt (length xs) (xs ++ ys) = (xs, ys)
splitAtAppend [] _ = Refl
splitAtAppend (x :: xs) ys = rewrite splitAtAppend xs ys in Refl

0 readFramedRoundtrip : (tag : Bits8) -> (body, rest : List Bits8) ->
                        readFramed tag (encodeNat (length body) ++ (body ++ rest)) = Right (body, rest)
readFramedRoundtrip tag body rest =
  rewrite decodeNatLaw (length body) (body ++ rest) in
  rewrite splitAtAppend body rest in
  rewrite natEqSelf (length body) in Refl

0 readSectionRoundtrip : (tag : Bits8) -> (0 tagSelf : (tag == tag) = True) -> (body, rest : List Bits8) ->
                         readSection tag (frameSection tag body ++ rest) = Right (body, rest)
readSectionRoundtrip tag tagSelf body rest =
  rewrite tagSelf in
  rewrite sym (appendAssociative (encodeNat (length body)) body rest) in
  readFramedRoundtrip tag body rest

0 readAbiRoundtrip : (abi : Maybe (List Bits8)) -> (rest : List Bits8) ->
                     readAbi (encodeAbi abi ++ rest) = Right (abi, rest)
readAbiRoundtrip Nothing _ = Refl
readAbiRoundtrip (Just api) rest =
  rewrite sym (appendAssociative (encodeNat (length api)) api rest) in
  rewrite readFramedRoundtrip 0 api rest in Refl

0 frameAppend : (xs, ys, rest : List Bits8) -> (xs ++ ys) ++ rest = xs ++ (ys ++ rest)
frameAppend xs ys rest = sym (appendAssociative xs ys rest)

0 readAnother : (tag : Bits8) -> (0 ok : (tag == tag) = True) -> (body, more, rest : List Bits8) ->
                readSection tag ((frameSection tag body ++ more) ++ rest) = Right (body, more ++ rest)
readAnother tag ok body more rest =
  trans (cong (readSection tag) (frameAppend (frameSection tag body) more rest))
        (readSectionRoundtrip tag ok body (more ++ rest))

0 readClaimPrefixRoundtrip : (s : ClaimSections) -> (rest : List Bits8) ->
                             readClaimPrefix (encodeClaimSections s ++ rest) = Right (s, rest)
readClaimPrefixRoundtrip (MkClaimSections abi c1 c2 c3 c4 c5 c6 c7) rest =
  trans (cong (\bytes => readClaimPrefix (uirReqMagic ++ bytes)) (frameAppend (encodeAbi abi) (frameSection 1 c1 ++ (frameSection 2 c2 ++ (frameSection 3 c3 ++ (frameSection 4 c4 ++ (frameSection 5 c5 ++ (frameSection 6 c6 ++ (frameSection 7 c7))))))) rest)) $
     rewrite readAbiRoundtrip abi ((frameSection 1 c1 ++ (frameSection 2 c2 ++ (frameSection 3 c3 ++ (frameSection 4 c4 ++ (frameSection 5 c5 ++ (frameSection 6 c6 ++ (frameSection 7 c7))))))) ++ rest) in
     rewrite readAnother 1 Refl c1 (frameSection 2 c2 ++ (frameSection 3 c3 ++ (frameSection 4 c4 ++ (frameSection 5 c5 ++ (frameSection 6 c6 ++ (frameSection 7 c7)))))) rest in
     rewrite readAnother 2 Refl c2 (frameSection 3 c3 ++ (frameSection 4 c4 ++ (frameSection 5 c5 ++ (frameSection 6 c6 ++ (frameSection 7 c7))))) rest in
     rewrite readAnother 3 Refl c3 (frameSection 4 c4 ++ (frameSection 5 c5 ++ (frameSection 6 c6 ++ (frameSection 7 c7)))) rest in
     rewrite readAnother 4 Refl c4 (frameSection 5 c5 ++ (frameSection 6 c6 ++ (frameSection 7 c7))) rest in
     rewrite readAnother 5 Refl c5 (frameSection 6 c6 ++ (frameSection 7 c7)) rest in
     rewrite readAnother 6 Refl c6 (frameSection 7 c7) rest in
     rewrite readSectionRoundtrip 7 Refl c7 rest in Refl

0 readDischargeRoundtrip : (fn : FnId) -> (bs, rest : List Bits8) ->
                           readDischarge (encodeId fn ++ (encodeNat (length bs) ++ (bs ++ rest))) = Right ((fn, bs), rest)
readDischargeRoundtrip fn bs rest =
  rewrite decodeIdLaw fn (encodeNat (length bs) ++ (bs ++ rest)) in
  rewrite readFramedRoundtrip 2 bs rest in Refl

public export
dischargePayload : CarrierOutcome -> (FnId, List Bits8)
dischargePayload u = ((carrierOrigin u).occFn, carrierBytes u)

0 readDischargesElemsRoundtrip : (xs : List CarrierOutcome) -> (rest : List Bits8) ->
                                 readDischargesGo (length xs) (encodeListElems Request.discharge xs ++ rest) =
                                 Right (map Request.dischargePayload xs, rest)
readDischargesElemsRoundtrip [] _ = Refl
readDischargesElemsRoundtrip (u :: xs) rest =
  rewrite frameAppend (Request.discharge u) (encodeListElems Request.discharge xs) rest in
  rewrite one (carrierOrigin u).occFn (carrierBytes u) (encodeListElems Request.discharge xs ++ rest) in
  rewrite readDischargesElemsRoundtrip xs rest in Refl
  where
    0 one : (fn : FnId) -> (bs, more : List Bits8) ->
            readDischarge ((encodeId fn ++ encodeNat (length bs) ++ bs) ++ more) = Right ((fn, bs), more)
    one fn bs more =
      rewrite frameAppend (encodeId fn) (encodeNat (length bs) ++ bs) more in
      rewrite frameAppend (encodeNat (length bs)) bs more in readDischargeRoundtrip fn bs more

0 readDischargesRoundtrip : (xs : List CarrierOutcome) -> (rest : List Bits8) ->
                            readDischarges (encodeList Request.discharge xs ++ rest) =
                            Right (map Request.dischargePayload xs, rest)
readDischargesRoundtrip xs rest =
  rewrite frameAppend (encodeNat (length xs)) (encodeListElems Request.discharge xs) rest in
  rewrite decodeNatLaw (length xs) (encodeListElems Request.discharge xs ++ rest) in
  readDischargesElemsRoundtrip xs rest

0 sameRight : {0 a, b : t} -> the (Either e t) (Right a) = Right b -> a = b
sameRight Refl = Refl

export
0 requestBytesInjective : {0 hw1, hw2 : HwTarget} -> {0 i1, i2 : RustRegistry} ->
                          {0 src1 : SourceGraph hw1 i1} -> {0 src2 : SourceGraph hw2 i2} ->
                          CanonicalCapture hw1 src1 -> CanonicalCapture hw2 src2 ->
                          requestBytes hw1 src1 = requestBytes hw2 src2 ->
                          (claimSections hw1 src1 = claimSections hw2 src2, src1.input.mod = src2.input.mod)
requestBytesInjective {hw1} {hw2} {src1} {src2} (eq1, dec1) (eq2, dec2) sameBytes =
  let joined : (claim hw1 src1 ++ encodeModule src1.input.mod = claim hw2 src2 ++ encodeModule src2.input.mod)
      joined = trans (sym eq1) (trans sameBytes eq2)
      parsed = cong readClaimPrefix joined
      both : (the (Either RequestError (ClaimSections, List Bits8))
                 (Right (claimSections hw1 src1, encodeModule src1.input.mod)) =
             Right (claimSections hw2 src2, encodeModule src2.input.mod))
      both = trans (sym (readClaimPrefixRoundtrip (claimSections hw1 src1) (encodeModule src1.input.mod)))
                   (trans parsed (readClaimPrefixRoundtrip (claimSections hw2 src2) (encodeModule src2.input.mod)))
  in (cong fst (sameRight both), sameRight (trans (sym dec1) (trans (cong decodeModule (cong snd (sameRight both))) dec2)))

export
0 changedBodyCannotBorrowReceipt : {0 hw1, hw2 : HwTarget} -> {0 i1, i2 : RustRegistry} ->
                                   {0 src1 : SourceGraph hw1 i1} -> {0 src2 : SourceGraph hw2 i2} ->
                                   CanonicalCapture hw1 src1 -> CanonicalCapture hw2 src2 ->
                                   Not (src1.input.mod = src2.input.mod) ->
                                   Not (requestBytes hw1 src1 = requestBytes hw2 src2)
changedBodyCannotBorrowReceipt c1 c2 neq eq = neq (snd (requestBytesInjective c1 c2 eq))

export
0 reorderedFnsCannotBorrowReceipt : {0 hw1, hw2 : HwTarget} -> {0 i1, i2 : RustRegistry} ->
                                    {0 src1 : SourceGraph hw1 i1} -> {0 src2 : SourceGraph hw2 i2} ->
                                    CanonicalCapture hw1 src1 -> CanonicalCapture hw2 src2 ->
                                    Not (src1.input.mod.fns = src2.input.mod.fns) ->
                                    Not (requestBytes hw1 src1 = requestBytes hw2 src2)
reorderedFnsCannotBorrowReceipt c1 c2 neq eq = neq (cong (.fns) (snd (requestBytesInjective c1 c2 eq)))

export
0 reorderedRootsCannotBorrowReceipt : {0 hw1, hw2 : HwTarget} -> {0 i1, i2 : RustRegistry} ->
                                      {0 src1 : SourceGraph hw1 i1} -> {0 src2 : SourceGraph hw2 i2} ->
                                      CanonicalCapture hw1 src1 -> CanonicalCapture hw2 src2 ->
                                      Not (src1.input.mod.roots = src2.input.mod.roots) ->
                                      Not (requestBytes hw1 src1 = requestBytes hw2 src2)
reorderedRootsCannotBorrowReceipt c1 c2 neq eq = neq (cong (.roots) (snd (requestBytesInjective c1 c2 eq)))

export
0 staleClaimCannotBorrowReceipt : {0 hw1, hw2 : HwTarget} -> {0 i1, i2 : RustRegistry} ->
                                  {0 src1 : SourceGraph hw1 i1} -> {0 src2 : SourceGraph hw2 i2} ->
                                  CanonicalCapture hw1 src1 -> CanonicalCapture hw2 src2 ->
                                  Not (claimSections hw1 src1 = claimSections hw2 src2) ->
                                  Not (requestBytes hw1 src1 = requestBytes hw2 src2)
staleClaimCannotBorrowReceipt c1 c2 neq eq = neq (fst (requestBytesInjective c1 c2 eq))

export
0 staleContractCannotBorrowReceipt : {0 hw1, hw2 : HwTarget} -> {0 i1, i2 : RustRegistry} ->
                                     {0 src1 : SourceGraph hw1 i1} -> {0 src2 : SourceGraph hw2 i2} ->
                                     CanonicalCapture hw1 src1 -> CanonicalCapture hw2 src2 ->
                                     Not ((claimSections hw1 src1).abi = (claimSections hw2 src2).abi) ->
                                     Not (requestBytes hw1 src1 = requestBytes hw2 src2)
staleContractCannotBorrowReceipt c1 c2 neq eq = neq (cong (.abi) (fst (requestBytesInjective c1 c2 eq)))

export
0 staleClosureCannotBorrowReceipt : {0 hw1, hw2 : HwTarget} -> {0 i1, i2 : RustRegistry} ->
                                    {0 src1 : SourceGraph hw1 i1} -> {0 src2 : SourceGraph hw2 i2} ->
                                    CanonicalCapture hw1 src1 -> CanonicalCapture hw2 src2 ->
                                    Not ((claimSections hw1 src1).closure = (claimSections hw2 src2).closure) ->
                                    Not (requestBytes hw1 src1 = requestBytes hw2 src2)
staleClosureCannotBorrowReceipt c1 c2 neq eq = neq (cong (.closure) (fst (requestBytesInjective c1 c2 eq)))

export
0 changedOccurrencesCannotBorrowReceipt : {0 hw1, hw2 : HwTarget} -> {0 i1, i2 : RustRegistry} ->
                                          {0 src1 : SourceGraph hw1 i1} -> {0 src2 : SourceGraph hw2 i2} ->
                                          CanonicalCapture hw1 src1 -> CanonicalCapture hw2 src2 ->
                                          Not (map Request.dischargePayload src1.interpretation.uses =
                                               map Request.dischargePayload src2.interpretation.uses) ->
                                          Not (requestBytes hw1 src1 = requestBytes hw2 src2)
changedOccurrencesCannotBorrowReceipt {hw1} {hw2} {src1} {src2} c1 c2 neq eq =
  neq (sameUses src1.interpretation.uses src2.interpretation.uses
    (encodeMaybe encodeKernelSite src1.interpretation.kernelOrigin)
    (encodeMaybe encodeKernelSite src2.interpretation.kernelOrigin)
    (cong (.carrier) (fst (requestBytesInjective c1 c2 eq))))
  where
    0 sameUses : (xs, ys : List CarrierOutcome) -> (r1, r2 : List Bits8) ->
                 encodeList Request.discharge xs ++ r1 = encodeList Request.discharge ys ++ r2 ->
                 map Request.dischargePayload xs = map Request.dischargePayload ys
    sameUses xs ys r1 r2 prf =
      cong fst (sameRight (trans (sym (readDischargesRoundtrip xs r1))
                          (trans (cong readDischarges prf) (readDischargesRoundtrip ys r2))))
