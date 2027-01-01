-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A request is a claim about one checked translation. Only fresh lowering
||| supplies a source graph. No bytes from disk become an instruction.
module Front.Request

import Concurrent.Process
import Control.Monad.Identity
import Data.List
import Data.Maybe
import Data.String
import Front
import Front.Kernel.Equality
import UOp.Arena
import UOp.Contract
import UOp.ExtSym
import UOp.HashName
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

||| Independent request envelope version (`UIRQ 23`). Body encoding stays `UIRM 20`.
public export
requestVersion : Bits8
requestVersion = 23

public export
uirReqMagic : List Bits8
uirReqMagic = [0x55, 0x49, 0x52, 0x51, requestVersion]

public export
data RequestError = ErrUnboundPlacement String

public export
Eq RequestError where
  ErrUnboundPlacement a == ErrUnboundPlacement b = a == b

public export
Show RequestError where
  show (ErrUnboundPlacement f) =
    "obsolete placement symbol @" ++ f ++ " has no checked domain; rebuild the request from source"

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

frameSection : Bits8 -> List Bits8 -> List Bits8
frameSection tag body = tag :: encodeNat (length body) ++ body

encodeAbi : Maybe (List Bits8) -> List Bits8
encodeAbi Nothing    = [0]
encodeAbi (Just api) = 1 :: libraryMagic ++ encodeNat (length api) ++ api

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

encodeKernelSite : KernelSite -> List Bits8
encodeKernelSite s = encodeLoc s.loc ++ encodeNat s.ordinal ++ encodeProducer s.producer

-- Version the claim independently of `UIRM 20`. Seven length-framed sections
-- separate closure, kernel site, optimization flag, physical layout,
-- numerical mode, effects/providers, and process grant.
export
claim : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
claim hw src =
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
      carrierSec = encodeMaybe encodeKernelSite facts.kernelOrigin
      equationsSec = encodeBool run.improve
      layoutSec =
        concreteTargetCode t :: maybe [] (\p => [gpuProfileCode p]) (executionProfile t) ++
        encodeNat run.units ++ encodeBool run.debug ++ encodeBool run.tracy ++ encodeBool run.thin ++ output run.artifact
      numericSec = encodeBool run.checked ++ kernelFp
      effectsSec = encodeList encodeString run.providers
      grantSec = encodeMaybe (encodeNat . budgetProcesses) run.tools
  in uirReqMagic ++
     (encodeAbi abi ++
      (frameSection 1 closureSec ++
       (frameSection 2 carrierSec ++
        (frameSection 3 equationsSec ++
         (frameSection 4 layoutSec ++
          (frameSection 5 numericSec ++
           (frameSection 6 effectsSec ++
            frameSection 7 grantSec)))))))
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

encodeRequestHeader : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
encodeRequestHeader hw src = claim hw src ++ encodeModuleHeader src.input.mod []

foldChunksM : Monad f => (a -> List Bits8) -> (acc -> List Bits8 -> f acc) -> acc -> List a -> f acc
foldChunksM _ _ acc [] = pure acc
foldChunksM enc step acc (x :: xs) =
  step acc (enc x) >>= \next => foldChunksM enc step next xs

||| Single canonical streaming fold over the checked `UIRQ 23` request:
||| emits the framed header chunk followed by each encoded `FnGraph` body in
||| exact module order. Consumed by `Delivery` (`Save` / `Revalidate`) and
||| `GpuPlan` with bounded live scratch buffers (zero whole-request copy).
export
foldRequestChunksM : Monad f => (acc -> List Bits8 -> f acc) -> acc ->
                     (hw : HwTarget) -> SourceGraph hw imports -> f acc
foldRequestChunksM step init hw src =
  step init (encodeRequestHeader hw src) >>= \a0 => foldChunksM encodeFnBody step a0 src.input.mod.fns

||| Pure specialization of `foldRequestChunksM` under `Identity` (exact same
||| single traversal, zero duplicated ordering or encoding logic).
foldRequestChunks : (acc -> List Bits8 -> acc) -> acc ->
                    (hw : HwTarget) -> SourceGraph hw imports -> acc
foldRequestChunks step init hw src =
  runIdentity (foldRequestChunksM {f = Identity} (\a, bs => Id (step a bs)) init hw src)

||| Stream the canonical `UIRQ 23` request chunk by chunk via `foldRequestChunksM`.
export
feedRequestChunks : Monad f => (List Bits8 -> f ()) -> (hw : HwTarget) -> SourceGraph hw imports -> f ()
feedRequestChunks emit = foldRequestChunksM (\(), chunk => emit chunk) ()

||| Exact byte length computed via the single `foldRequestChunks` traversal
||| (zero whole-request byte-list materialization).
export
requestByteLength : (hw : HwTarget) -> SourceGraph hw imports -> Nat
requestByteLength = foldRequestChunks (\acc, chunk => acc + length chunk) 0

export
checkPlacements : UIRModule -> Either RequestError ()
checkPlacements m = case find (\f => fastHasPrefix "idris_batch_" f.fnName || fastHasPrefix "idris_at_home_" f.fnName) m.fns of
  Just f => Left (ErrUnboundPlacement f.fnName)
  Nothing => Right ()
