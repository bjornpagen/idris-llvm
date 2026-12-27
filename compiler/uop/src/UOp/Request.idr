-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A request is a claim about one checked translation. Only fresh lowering
||| supplies a source graph. No bytes from disk become an instruction.
module UOp.Request

import Data.List
import Data.List1
import Data.String
import Front
import Front.Builder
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

normalizeOrigin : String -> String
normalizeOrigin s = if isPrefixOf "/" s then basename (unpack s) [] else s
  where
    basename : List Char -> List Char -> String
    basename [] acc = pack (reverse acc)
    basename ('/' :: cs) _ = basename cs []
    basename (c :: cs) acc = basename cs (c :: acc)

frameSection : Bits8 -> List Bits8 -> List Bits8
frameSection tag body = tag :: encodeNat (length body) ++ body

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

-- Version the claim independently of `UIRM 19`. Seven length-framed sections
-- separate closure, normalized carrier + kernel site, mandatory equations,
-- physical layout, numerical mode, effects/providers, and process grant.
claim : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
claim hw src =
  let t = hwTargetId hw
      abi = case src.product of
              ProgramImage => [0]
              LibraryImage api => 1 :: libraryMagic ++ encodeNat (length api) ++ api
      facts = src.interpretation
      run = src.intent
      kernelFp = case run.artifact of EmitKernel _ (Grid _ _ g) => [1, fpCode g]; _ => [0]
      closureSec = frameSection 1 $
        encodeList encodeProducer facts.producers ++ encodeString (normalizeOrigin src.origin) ++
        encodeString run.programName ++ encodeRoots src.input.mod.roots
      carrierSec = frameSection 2 $
        encodeList discharge facts.uses ++
        encodeMaybe (\s => encodeLoc s.loc ++ encodeNat s.ordinal ++ encodeProducer s.producer) facts.kernelOrigin
      equationsSec = frameSection 3 $ encodeBool run.improve ++ encodeList encodeString run.rules
      layoutSec = frameSection 4 $
        concreteTargetCode t :: maybe [] (\p => [gpuProfileCode p]) (executionProfile t) ++
        encodeNat run.units ++ encodeBool run.debug ++ encodeBool run.thin ++ output run.artifact
      numericSec = frameSection 5 $ encodeBool run.checked ++ kernelFp
      effectsSec = frameSection 6 $ encodeList encodeString run.providers
      grantSec = frameSection 7 $ encodeMaybe (encodeNat . budgetProcesses) run.tools
  in uirReqMagic ++ abi ++ closureSec ++ carrierSec ++ equationsSec ++ layoutSec ++ numericSec ++ effectsSec ++ grantSec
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

    discharge : (FnId, CarrierOutcome) -> List Bits8
    discharge (home, use) =
      let bs = carrierBytesAt home use
      in encodeId home ++ encodeNat (length bs) ++ bs

export
encodeRequestHeader : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
encodeRequestHeader hw src = claim hw src ++ encodeModuleHeader src.input.mod []

||| Stream the canonical `UIRQ 22` request chunk by chunk without materializing
||| a single whole-module byte list.
export
feedRequestChunks : Monad f => (List Bits8 -> f ()) -> (hw : HwTarget) -> SourceGraph hw imports -> f ()
feedRequestChunks emit hw src = emit (encodeRequestHeader hw src) >> traverse_ (emit . encodeFnBody) src.input.mod.fns

export
requestByteLength : (hw : HwTarget) -> SourceGraph hw imports -> Nat
requestByteLength hw src =
  length (encodeRequestHeader hw src) + foldl (\acc, fg => acc + length (encodeFnBody fg)) 0 src.input.mod.fns

||| Streaming KT128 digest binding the complete framed `UIRQ 22` claim and every
||| byte of the `UIRM 19` body.
export
requestDigest : (HasIO io, Monad io) => (hw : HwTarget) -> SourceGraph hw imports -> io Digest
requestDigest hw src = snd <$> withTtcInput (\_, h => feedRequestChunks (feed h) hw src)
  where
    feed : Hasher s -> List Bits8 -> io ()
    feed _ [] = pure ()
    feed h (b :: bs) = updateU8 h b >> feed h bs

||| Inspection-only view of a decoded `UIRQ 22` envelope (grants NO authority).
public export
record RequestEnvelope where
  constructor MkRequestEnvelope
  version : Bits8
  libraryContract : Maybe (List Bits8)
  roots : List1 FnId
  grantBytes : List Bits8
  bodyBytes : List Bits8

readFramed : Bits8 -> List Bits8 -> Either RequestError (List Bits8, List Bits8)
readFramed tag bs = do
  (len, payload) <- mapFst ErrRequestWire (decodeNat bs)
  let (sec, more) = splitAt len payload
  if length sec == len then Right (sec, more) else Left (ErrMalformedRequestSection tag)

readSection : Bits8 -> List Bits8 -> Either RequestError (List Bits8, List Bits8)
readSection expected (tag :: rest) =
  if tag /= expected then Left (ErrMalformedRequestSection expected) else readFramed expected rest
readSection expected [] = Left (ErrMalformedRequestSection expected)

readAbi : List Bits8 -> Either RequestError (Maybe (List Bits8), List Bits8)
readAbi (0 :: rest) = Right (Nothing, rest)
readAbi (1 :: rest) = do
  after <- mapFst ErrRequestWire (readWirePrefix (ErrBadMagic ContainerLibrary) libraryMagic rest)
  mapFst Just <$> readFramed 0 after
readAbi _ = Left (ErrMalformedRequestSection 0)

readClosureRoots : List Bits8 -> Either RequestError (List1 FnId)
readClosureRoots sec = do
  (_, r1) <- mapFst ErrRequestWire (decodeList readProducer sec)
  (_, r2) <- mapFst ErrRequestWire (decodeString r1)
  (_, r3) <- mapFst ErrRequestWire (decodeString r2)
  (roots, []) <- mapFst ErrRequestWire (decodeRoots r3) | _ => Left (ErrMalformedRequestSection 1)
  Right roots
  where
    readProducer : List Bits8 -> Either WireError ((String, Bits64, Bits64, Bits64, Bits64), List Bits8)
    readProducer bs =
      bindE (decodeString bs) $ \(nm, a0) =>
      bindE (decodeBits64LE a0) $ \(a, a1) =>
      bindE (decodeBits64LE a1) $ \(b, a2) =>
      bindE (decodeBits64LE a2) $ \(c, a3) =>
      bindE (decodeBits64LE a3) $ \(d, rest) => Right ((nm, a, b, c, d), rest)

||| Validate and inspect a `UIRQ 22` byte stream without minting any executable
||| graph. Refuses `UIRQ <= 21`, truncated/reordered section frames, modified
||| late body bytes, root mismatches, and trailing bytes.
export
decodeRequestEnvelope : List Bits8 -> Either RequestError RequestEnvelope
decodeRequestEnvelope (0x55 :: 0x49 :: 0x52 :: 0x51 :: ver :: rest) = do
  unless (ver == requestVersion) (Left (ErrUnsupportedRequestVersion ver))
  (abi, r0) <- readAbi rest
  (closureSec, r1) <- readSection 1 r0
  (_, r2) <- readSection 2 r1; (_, r3) <- readSection 3 r2; (_, r4) <- readSection 4 r3
  (_, r5) <- readSection 5 r4; (_, r6) <- readSection 6 r5; (grantSec, bodyBytes) <- readSection 7 r6
  claimRoots <- readClosureRoots closureSec
  decoded <- mapFst ErrRequestWire (decodeModule bodyBytes)
  unless (claimRoots == decoded.roots) (Left ErrMismatchedRequestRoots)
  traverse_ (\fg => traverse_ (mapFst (ErrRequestVerify . ErrInFunction fg.fnName) . checkNodePhase PhPreDefunc) fg.nodes) decoded.fns
  case abi of
    Nothing => Right ()
    Just contractBytes => do
      (ops, _) <- mapFst (const (ErrMalformedRequestSection 0)) (decodeRelease contractBytes)
      let findRoot = \fn => find (\f => f.fnId == fn) decoded.fns
      Just rootFns <- pure (traverse findRoot (forget decoded.roots))
        | Nothing => Left (ErrMalformedRequestSection 0)
      mapFst (const (ErrMalformedRequestSection 0)) (verifyExportOrder ops rootFns)
  Right (MkRequestEnvelope ver abi claimRoots grantSec bodyBytes)
decodeRequestEnvelope _ = Left (ErrRequestWire (ErrBadMagic ContainerRequest))

0 pushed : (as : List Bits8) -> {0 bs, tail, all : List Bits8} -> bs ++ tail = all -> (as ++ bs) ++ tail = as ++ all
pushed as {bs} {tail} same = trans (sym (appendAssociative as bs tail)) (cong (as ++) same)

public export
CanonicalCapture : (hw : HwTarget) -> SourceGraph hw imports -> Type
CanonicalCapture hw src =
  let m = src.input.mod in
  (encodeRequestHeader hw src ++ encodeListElems encodeFnBody m.fns = claim hw src ++ encodeModule m,
   decodeModule (encodeModule m) = Right m)

export
captureProof : (hw : HwTarget) -> (src : SourceGraph hw imports) -> Either RequestError (Proven (CanonicalCapture hw src))
captureProof hw src = do
  Nothing <- pure (find (\f => fastHasPrefix "idris_batch_" f.fnName || fastHasPrefix "idris_at_home_" f.fnName) src.input.mod.fns)
    | Just f => Left (ErrUnboundPlacement f.fnName)
  traverse_ (\s => mapFst ErrRequestWire (const () <$> wireStringRoundtrip s))
    (normalizeOrigin src.origin :: src.intent.programName :: src.intent.rules ++ src.intent.providers ++ map fst src.interpretation.producers)
  Because body <- mapFst ErrRequestWire (wireModuleRoundtrip src.input.mod)
  Right (Because (pushed (claim hw src) {bs = encodeModuleHeader src.input.mod []} $
    cong (uirModMagic ++) $ pushed (encodeRoots src.input.mod.roots) $
    pushed (encodeList encodeSumDecl src.input.mod.sums) $ pushed (encodeList encodeClosSig src.input.mod.closures) $
    pushed (encodeNat (length src.input.mod.fns)) Refl, body))
