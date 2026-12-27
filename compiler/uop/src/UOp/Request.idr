-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A request is a claim about one checked translation. Only fresh lowering
||| supplies a source graph. No bytes from disk become an instruction.
module UOp.Request

import Data.List
import Front
import Concurrent.Process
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

public export
data RequestError = ErrRequestWire WireError | ErrUnboundPlacement String

public export
Eq RequestError where
  ErrRequestWire a == ErrRequestWire b = a == b
  ErrUnboundPlacement a == ErrUnboundPlacement b = a == b
  _ == _ = False

public export
Show RequestError where
  show (ErrRequestWire e) = show e
  show (ErrUnboundPlacement f) =
    "obsolete placement symbol @" ++ f ++ " has no checked domain; rebuild the request from source"

-- Version the claim independently of the body codec. Every variable-length
-- field is framed, including each use, so boundaries cannot slide on replay.
claim : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
claim hw src =
  let t = hwTargetId hw
      abi = case src.product of
              ProgramImage => []
              LibraryImage api => libraryMagic ++ encodeNat (length api) ++ api
      facts = src.interpretation
      run = src.intent in
  abi ++ [0x55, 0x49, 0x52, 0x51, 20, concreteTargetCode t] ++ output run.artifact ++
  encodeString run.programName ++
  maybe [] (\p => [gpuProfileCode p]) (executionProfile t) ++ encodeString src.origin ++
  encodeNat run.units ++ encodeMaybe (encodeNat . budgetProcesses) run.tools ++
  encodeBool run.checked ++ encodeBool run.improve ++ encodeBool run.debug ++ encodeBool run.thin ++
  encodeList encodeString run.rules ++ encodeList encodeString run.providers ++
  encodeList producer facts.producers ++ encodeList discharge facts.uses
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
    output EmitExe = [0]
    output EmitObj = [1]
    output EmitLlvm = [2]
    output EmitAsm = [3]
    output EmitUir = [4]
    output EmitMetal = [5]
    output EmitPtx = [6]
    output (EmitKernel k o) = [7, concreteTargetCode (hwTargetId (kernelHardware o))] ++
      encodeBool (isJust (productClaim k)) ++ order o

    discharge : Discharge -> List Bits8
    discharge d = encodeId d.home ++ encodeList (\b => [b]) (force d.law)

    producer : (String, Bits64, Bits64, Bits64, Bits64) -> List Bits8
    producer (name,a,b,c,d) = encodeString name ++ encodeBits64LE a ++ encodeBits64LE b ++ encodeBits64LE c ++ encodeBits64LE d

export
encodeRequestHeader : (hw : HwTarget) -> SourceGraph hw imports -> List Bits8
encodeRequestHeader hw src = claim hw src ++ encodeModuleHeader src.input.mod []

0 pushed : (as : List Bits8) -> {0 bs, tail, all : List Bits8} -> bs ++ tail = all -> (as ++ bs) ++ tail = as ++ all
pushed as {bs} {tail} same = trans (sym (appendAssociative as bs tail)) (cong (as ++) same)

-- The writer streams each body separately. Preserve the independent module
-- round trip, without treating a successful decode as permission to run.
public export
CanonicalCapture : (hw : HwTarget) -> SourceGraph hw imports -> Type
CanonicalCapture hw src =
  let m = src.input.mod in
  (encodeRequestHeader hw src ++ encodeListElems (encodeFnBody (moduleBodies m)) m.fns = claim hw src ++ encodeModule m,
   decodeModule (encodeModule m) = Right m)

export
captureProof : (hw : HwTarget) -> (src : SourceGraph hw imports) -> Either RequestError (Proven (CanonicalCapture hw src))
captureProof hw src = do
  let m = src.input.mod
  Nothing <- pure (find (\f => fastHasPrefix "idris_batch_" f.fnName || fastHasPrefix "idris_at_home_" f.fnName) m.fns)
    | Just f => Left (ErrUnboundPlacement f.fnName)
  _ <- mapFst ErrRequestWire (wireStringRoundtrip src.origin)
  _ <- mapFst ErrRequestWire (wireStringRoundtrip src.intent.programName)
  Because body <- mapFst ErrRequestWire (wireModuleRoundtrip m)
  Right (Because (pushed (claim hw src) {bs = encodeModuleHeader m []} $
    cong (uirModMagic ++) $ pushed (encodeFnRef (moduleBodies m) m.entry) $
    pushed (encodeList encodeSumDecl m.sums) $ pushed (encodeList encodeClosSig m.closures) $
    pushed (encodeNat (length m.fns)) Refl, body))
