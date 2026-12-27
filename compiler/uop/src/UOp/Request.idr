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
  | ErrTrailingRequestBytes

public export
Eq RequestError where
  ErrRequestWire a == ErrRequestWire b = a == b
  ErrUnboundPlacement a == ErrUnboundPlacement b = a == b
  ErrUnsupportedRequestVersion a == ErrUnsupportedRequestVersion b = a == b
  ErrMalformedRequestSection a == ErrMalformedRequestSection b = a == b
  ErrMismatchedRequestRoots == ErrMismatchedRequestRoots = True
  ErrTrailingRequestBytes == ErrTrailingRequestBytes = True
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
  show ErrTrailingRequestBytes = "trailing bytes after UIRQ body"

-- Strip host-local directory prefixes so replay identity is independent of
-- build machine mount paths while keeping relative source paths intact.
normalizeOrigin : String -> String
normalizeOrigin s =
  if isPrefixOf "/" s then basename (unpack s) [] else s
  where
    basename : List Char -> List Char -> String
    basename [] acc = pack (reverse acc)
    basename ('/' :: cs) _ = basename cs []
    basename (c :: cs) acc = basename cs (c :: acc)

frameSection : Bits8 -> List Bits8 -> List Bits8
frameSection tag body = tag :: encodeNat (length body) ++ body

-- Version the claim independently of the body codec (`UIRM 19`). Seven
-- explicitly length-framed sections separate declaration closure, normalized
-- carrier, mandatory equations, physical layout, numerical mode, effects/
-- providers, and explicit process grant evidence.
claim : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
claim hw src =
  let t = hwTargetId hw
      abi = case src.product of
              ProgramImage => [0]
              LibraryImage api => 1 :: libraryMagic ++ encodeNat (length api) ++ api
      facts = src.interpretation
      run = src.intent
      kernelFp = case run.artifact of
                   EmitKernel _ (Grid _ _ grant) => [1, fpCode grant]
                   _ => [0]
      closureSec = frameSection 1 $
        encodeList producer facts.producers ++
        encodeString (normalizeOrigin src.origin) ++
        encodeString run.programName ++
        encodeRoots src.input.mod.roots
      carrierSec = frameSection 2 $
        encodeList discharge facts.uses
      equationsSec = frameSection 3 $
        encodeBool run.improve ++
        encodeList encodeString run.rules
      layoutSec = frameSection 4 $
        concreteTargetCode t ::
        maybe [] (\p => [gpuProfileCode p]) (executionProfile t) ++
        encodeNat run.units ++
        encodeBool run.debug ++
        encodeBool run.thin ++
        output run.artifact
      numericSec = frameSection 5 $
        encodeBool run.checked ++ kernelFp
      effectsSec = frameSection 6 $
        encodeList encodeString run.providers
      grantSec = frameSection 7 $
        encodeMaybe (encodeNat . budgetProcesses) run.tools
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

    encodeDesc : ContractionDesc -> List Bits8
    encodeDesc d =
      encodeId d.mExtent ++ encodeId d.nExtent ++ encodeId d.kExtent ++
      encodeId d.lhsStride ++ encodeId d.outStride ++
      encodeString (show d.rhsStorage) ++
      encodeMaybe encodeNat d.rowOffSlot ++
      encodeNat d.lhsSlot ++ encodeNat d.rhsSlot ++ encodeNat d.outBufSlot ++
      encodeTy d.inputTy ++ encodeTy d.outTy ++ encodeTy d.accTy ++
      encodeString (show d.inputRounding) ++
      encodeString (show d.form) ++
      [fpCode d.fpContract]

    encodeProductClaim : Maybe (Either ContractionReject (ContractionDesc, Bits32, UOpId, UOpId)) -> List Bits8
    encodeProductClaim Nothing = [0]
    encodeProductClaim (Just (Left rej)) = 1 :: encodeString (show rej)
    encodeProductClaim (Just (Right (d, seed, r, c))) =
      2 :: encodeDesc d ++ encodeBits64LE (cast seed) ++ encodeId r ++ encodeId c

    output : EmitKind -> List Bits8
    output EmitExe = [0]
    output EmitObj = [1]
    output EmitLlvm = [2]
    output EmitAsm = [3]
    output EmitUir = [4]
    output (EmitKernel k o) =
      [7, concreteTargetCode (hwTargetId (kernelHardware o))] ++
      encodeProductClaim (productClaim k) ++ order o

    discharge : (FnId, CarrierOutcome) -> List Bits8
    discharge (home, use) =
      let bs = carrierBytes use
      in encodeId home ++ encodeNat (length bs) ++ bs

    producer : (String, Bits64, Bits64, Bits64, Bits64) -> List Bits8
    producer (name, a, b, c, d) =
      encodeString name ++ encodeBits64LE a ++ encodeBits64LE b ++ encodeBits64LE c ++ encodeBits64LE d

export
encodeRequestHeader : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
encodeRequestHeader hw src = claim hw src ++ encodeModuleHeader src.input.mod []

||| Streaming KT128 digest binding the complete framed `UIRQ 22` claim AND every
||| byte of the `UIRM 19` body. A header-only match cannot yield the same digest.
export
requestDigest : HasIO io => (hw : HwTarget) -> SourceGraph hw imports -> io Digest
requestDigest hw src = snd <$> withTtcInput (\_, h => feed h (claim hw src ++ encodeModule src.input.mod))
  where
    feed : HasIO io => Hasher s -> List Bits8 -> io ()
    feed _ [] = pure ()
    feed h (b :: bs) = updateU8 h b >> feed h bs

||| Inspection-only view of a decoded `UIRQ 22` envelope. Grants NO execution,
||| `SourceGraph`, `VerifiedModule`, or `Permission` authority.
public export
record RequestEnvelope where
  constructor MkRequestEnvelope
  version : Bits8
  libraryContract : Maybe (List Bits8)
  roots : List1 FnId
  grantBytes : List Bits8
  bodyBytes : List Bits8

readSection : Bits8 -> List Bits8 -> Either RequestError (List Bits8, List Bits8)
readSection expected (tag :: rest) =
  if tag /= expected then Left (ErrMalformedRequestSection expected)
  else case decodeNat rest of
    Left err => Left (ErrRequestWire err)
    Right (len, payload) =>
      let (sec, more) = splitAt len payload
      in if length sec == len then Right (sec, more) else Left (ErrMalformedRequestSection expected)
readSection expected [] = Left (ErrMalformedRequestSection expected)

readAbi : List Bits8 -> Either RequestError (Maybe (List Bits8), List Bits8)
readAbi (0 :: rest) = Right (Nothing, rest)
readAbi (1 :: rest) = do
  after <- mapFst ErrRequestWire (readWirePrefix (ErrBadMagic ContainerLibrary) libraryMagic rest)
  (len, payload) <- mapFst ErrRequestWire (decodeNat after)
  let (api, more) = splitAt len payload
  if length api == len then Right (Just api, more) else Left (ErrMalformedRequestSection 0)
readAbi _ = Left (ErrMalformedRequestSection 0)

readClosureRoots : List Bits8 -> Either RequestError (List1 FnId)
readClosureRoots sec = do
  (_, r1) <- mapFst ErrRequestWire (decodeList readProducer sec)
  (_, r2) <- mapFst ErrRequestWire (decodeString r1)
  (_, r3) <- mapFst ErrRequestWire (decodeString r2)
  (roots, []) <- mapFst ErrRequestWire (decodeRoots r3)
    | _ => Left (ErrMalformedRequestSection 1)
  Right roots
  where
    readProducer : List Bits8 -> Either WireError ((String, Bits64, Bits64, Bits64, Bits64), List Bits8)
    readProducer bs =
      bindE (decodeString bs) $ \(nm, a0) =>
      bindE (decodeBits64LE a0) $ \(a, a1) =>
      bindE (decodeBits64LE a1) $ \(b, a2) =>
      bindE (decodeBits64LE a2) $ \(c, a3) =>
      bindE (decodeBits64LE a3) $ \(d, rest) =>
      Right ((nm, a, b, c, d), rest)

||| Validate and inspect a `UIRQ 22` byte stream without minting any executable
||| graph. Refuses `UIRQ <= 21`, truncated/reordered section frames, modified
||| late body bytes, root mismatches, and trailing bytes.
export
decodeRequestEnvelope : List Bits8 -> Either RequestError RequestEnvelope
decodeRequestEnvelope (0x55 :: 0x49 :: 0x52 :: 0x51 :: ver :: rest) = do
  unless (ver == requestVersion) (Left (ErrUnsupportedRequestVersion ver))
  (abi, r0) <- readAbi rest
  (closureSec, r1) <- readSection 1 r0
  (_, r2) <- readSection 2 r1
  (_, r3) <- readSection 3 r2
  (_, r4) <- readSection 4 r3
  (_, r5) <- readSection 5 r4
  (_, r6) <- readSection 6 r5
  (grantSec, bodyBytes) <- readSection 7 r6
  claimRoots <- readClosureRoots closureSec
  decoded <- mapFst ErrRequestWire (decodeModule bodyBytes)
  unless (claimRoots == decoded.roots) (Left ErrMismatchedRequestRoots)
  Right (MkRequestEnvelope ver abi claimRoots grantSec bodyBytes)
decodeRequestEnvelope _ = Left (ErrRequestWire (ErrBadMagic ContainerRequest))

0 pushed : (as : List Bits8) -> {0 bs, tail, all : List Bits8} -> bs ++ tail = all -> (as ++ bs) ++ tail = as ++ all
pushed as {bs} {tail} same = trans (sym (appendAssociative as bs tail)) (cong (as ++) same)

-- The writer streams each body separately. Preserve the independent module
-- round trip, without treating a successful decode as permission to run.
public export
CanonicalCapture : (hw : HwTarget) -> SourceGraph hw imports -> Type
CanonicalCapture hw src =
  let m = src.input.mod in
  (encodeRequestHeader hw src ++ encodeListElems encodeFnBody m.fns = claim hw src ++ encodeModule m,
   decodeModule (encodeModule m) = Right m)

checkStrings : List String -> Either RequestError ()
checkStrings [] = Right ()
checkStrings (s :: ss) = do
  _ <- mapFst ErrRequestWire (wireStringRoundtrip s)
  checkStrings ss

export
captureProof : (hw : HwTarget) -> (src : SourceGraph hw imports) -> Either RequestError (Proven (CanonicalCapture hw src))
captureProof hw src = do
  let m = src.input.mod
  Nothing <- pure (find (\f => fastHasPrefix "idris_batch_" f.fnName || fastHasPrefix "idris_at_home_" f.fnName) m.fns)
    | Just f => Left (ErrUnboundPlacement f.fnName)
  _ <- mapFst ErrRequestWire (wireStringRoundtrip (normalizeOrigin src.origin))
  _ <- mapFst ErrRequestWire (wireStringRoundtrip src.intent.programName)
  checkStrings src.intent.rules
  checkStrings src.intent.providers
  checkStrings (map fst src.interpretation.producers)
  Because body <- mapFst ErrRequestWire (wireModuleRoundtrip m)
  Right (Because (pushed (claim hw src) {bs = encodeModuleHeader m []} $
    cong (uirModMagic ++) $ pushed (encodeRoots m.roots) $
    pushed (encodeList encodeSumDecl m.sums) $ pushed (encodeList encodeClosSig m.closures) $
    pushed (encodeNat (length m.fns)) Refl, body))
