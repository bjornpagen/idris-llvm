-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone production artifact generator and independent contract verifier
||| for NVIDIA PTX ISA 8.0 (`sm_86`) and OpenXLA StableHLO (`tpu-v7`).
|||
||| Verifies every `FnGraph` with `UOp.Arena.verifyFn PhPostArrays`, checks
||| `extractContractionChecked` parsing, emits `.ptx` / `.mlir` / `.refusal.txt`
||| artifacts into the output directory, and validates each artifact against
||| structural & semantic ISA/MLIR contracts.
module Main

import Data.List
import Data.Maybe
import Data.String
import System
import System.File
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.PTX
import UOp.Emit.TPU.StableHLO
import UOp.Emit.TPU.Types
import UOp.Module
import UOp.Op
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types
import UOp.Wire
import Contracts
import Workloads

%default total

record CaseReport where
  constructor MkCaseReport
  caseId        : String
  category      : String
  uopOk         : Bool
  parseOk       : Bool
  parseDetail   : String
  ptxStatus     : String
  ptxContractOk : Bool
  ptxDetail     : String
  tpuStatus     : String
  tpuContractOk : Bool
  tpuDetail     : String

caseAllOk : CaseReport -> Bool
caseAllOk r = r.uopOk && r.parseOk && r.ptxContractOk && r.tpuContractOk

checkParseExpect : ContractionParseExpectation -> FnGraph -> (Bool, String)
checkParseExpect ParseNotContraction fg =
  case extractContractionChecked fg of
    Left r  => (True, "non-contraction (" ++ show r ++ ")")
    Right _ => (False, "unexpectedly parsed non-contraction as ContractionDesc")
checkParseExpect (ParseExpectDense expFp) fg =
  case extractContractionChecked fg of
    Left r  => (False, "extractContractionChecked failed: " ++ show r)
    Right d =>
      case checkDenseContraction fg d of
        Left r   => (False, "checkDenseContraction failed: " ++ show r)
        Right () =>
          if d.fpMode == expFp
            then (True, "dense(" ++ show d.mHint ++ "x" ++ show d.nHint ++ "x" ++ show d.kElemsHint
                        ++ ", " ++ show d.fpMode ++ ")")
            else (False, "fpMode mismatch: expected " ++ show expFp ++ ", got " ++ show d.fpMode)
checkParseExpect (ParseExpectIndexedPacked4 expFmt expIdxSlot) fg =
  case extractContractionChecked fg of
    Left r  => (False, "extractContractionChecked failed: " ++ show r)
    Right d =>
      let addrOk = d.lhs.addr == AddrRowIndexed expIdxSlot
          reprOk = case d.lhs.repr of
                     ReprPacked4 fmt _ _ _ _ => fmt == expFmt
                     _                       => False
      in if addrOk && reprOk
           then (True, "AddrRowIndexed(p" ++ show expIdxSlot ++ ") + ReprPacked4("
                       ++ show expFmt ++ ", kElems=" ++ show d.kElemsHint ++ ")")
           else (False, "expected AddrRowIndexed(" ++ show expIdxSlot ++ ") + ReprPacked4("
                        ++ show expFmt ++ "), got lhs.bufSlot=" ++ show d.lhs.bufSlot)

ptxRefusalAllowed : PtxExpectation -> Bool
ptxRefusalAllowed PtxExpectScalarOrRefusalNoMma = True
ptxRefusalAllowed _                             = False

tpuRefusalAllowed : TpuExpectation -> Bool
tpuRefusalAllowed (TpuExpectRefusal _)                = True
tpuRefusalAllowed (TpuExpectDotOrRefusal _ _ _ _ _ _ _) = True
tpuRefusalAllowed (TpuExpectReduceOrRefusal _ _ _ _ _)  = True
tpuRefusalAllowed _                                   = False

formatSummaryFailures : ContractSummary -> String
formatSummaryFailures cs =
  case failedItems cs of
    [] => "all " ++ show (length cs.items) ++ " checks passed"
    fs => show (length fs) ++ "/" ++ show (length cs.items) ++ " FAILED: "
          ++ fastConcat (intersperse " | " (map (\i => i.label ++ " [" ++ i.detail ++ "]") fs))

writeArtifact : String -> String -> IO (Either String ())
writeArtifact path content = do
  res <- writeFile path content
  pure $ case res of
    Right () => Right ()
    Left err => Left ("write failed for " ++ path ++ ": " ++ show err)

runOneCase : String -> WorkloadCase -> IO CaseReport
runOneCase outDir wc = do
  let fg = wc.graph
      -- Stage A: UOp.Arena.verifyFn PhPostArrays
      (uopOk, uopMsg) = case verifyFn PhPostArrays emptyTypeEnv [] fg of
                          Right _  => (True, "PASS")
                          Left err => (False, "FAIL: " ++ show err)
      -- Stage B: Contraction extraction / classification check
      (parseOk, parseMsg) = checkParseExpect wc.parseExpect fg
      -- Stage C: NVIDIA PTX sm_86 emission
      mod = MkUIRModule fg.fnName [] [fg]
  (ptxStatus, ptxOk, ptxDetail) <-
    case extractGpuKernelFromFn targetPtxSm86 fg of
      Nothing => do
        let msg = "extractGpuKernelFromFn returned Nothing for " ++ fg.fnName
        _ <- writeArtifact (outDir ++ "/" ++ wc.caseId ++ ".ptx.refusal.txt") (msg ++ "\n")
        pure ("REFUSED(extract)", False, msg)
      Just spec =>
        case emitPTX mod [spec] targetPtxSm86 of
          Right res => do
            let ptxPath = outDir ++ "/" ++ wc.caseId ++ ".ptx"
            wr <- writeArtifact ptxPath res.ptxSource
            let cs = checkPtxContract wc spec res.ptxSource
                modeTag = if spec.usesTensorMma then "ampere-mma"
                          else if spec.usesWarpReduce then "warp-reduce"
                          else "scalar"
                lineCnt = length (lines res.ptxSource)
                stStr = "EMITTED(" ++ modeTag ++ "," ++ show lineCnt ++ "L)"
            case wr of
              Left wErr => pure (stStr, False, wErr)
              Right ()  => pure (stStr, allPassed cs, formatSummaryFailures cs)
          Left err => do
            let refPath = outDir ++ "/" ++ wc.caseId ++ ".ptx.refusal.txt"
            _ <- writeArtifact refPath ("PTX REFUSAL: " ++ err ++ "\n")
            let ok = ptxRefusalAllowed wc.ptxExpect
            pure ("REFUSED", ok, (if ok then "clean refusal: " else "UNEXPECTED REFUSAL: ") ++ err)
  -- Stage D: TPU StableHLO emission
  (tpuStatus, tpuOk, tpuDetail) <-
    case lowerUOpToStableHlo fg [] of
      Right mlir => do
        let mlirPath = outDir ++ "/" ++ wc.caseId ++ ".mlir"
        wr <- writeArtifact mlirPath mlir
        let cs = checkShloContract wc mlir
            lineCnt = length (lines mlir)
            stStr = "EMITTED(" ++ show lineCnt ++ "L)"
        case wr of
          Left wErr => pure (stStr, False, wErr)
          Right ()  => pure (stStr, allPassed cs, formatSummaryFailures cs)
      Left err => do
        let refPath = outDir ++ "/" ++ wc.caseId ++ ".mlir.refusal.txt"
            errStr  = show err
        _ <- writeArtifact refPath ("TPU STABLEHLO REFUSAL: " ++ errStr ++ "\n")
        let ok = tpuRefusalAllowed wc.tpuExpect
        pure ("REFUSED", ok, (if ok then "clean refusal: " else "UNEXPECTED REFUSAL: ") ++ errStr)
  putStrLn ("[" ++ show wc.category ++ "] " ++ wc.caseId)
  putStrLn ("  desc:   " ++ wc.description)
  putStrLn ("  uop:    " ++ uopMsg ++ " | parse: " ++ (if parseOk then "PASS" else "FAIL") ++ " (" ++ parseMsg ++ ")")
  putStrLn ("  ptx:    " ++ ptxStatus ++ " | contract=" ++ (if ptxOk then "PASS" else "FAIL") ++ " | " ++ ptxDetail)
  putStrLn ("  tpu:    " ++ tpuStatus ++ " | contract=" ++ (if tpuOk then "PASS" else "FAIL") ++ " | " ++ tpuDetail)
  pure (MkCaseReport wc.caseId (show wc.category) uopOk parseOk parseMsg ptxStatus ptxOk ptxDetail tpuStatus tpuOk tpuDetail)

runAll : String -> List WorkloadCase -> IO (List CaseReport)
runAll _ [] = pure []
runAll outDir (w :: ws) = do
  r  <- runOneCase outDir w
  rs <- runAll outDir ws
  pure (r :: rs)

formatManifestLine : CaseReport -> String
formatManifestLine r =
  fastConcat $ intersperse "\t"
    [ r.caseId
    , r.category
    , if r.uopOk then "PASS" else "FAIL"
    , if r.parseOk then "PASS" else "FAIL"
    , r.ptxStatus
    , if r.ptxContractOk then "PASS" else "FAIL"
    , r.tpuStatus
    , if r.tpuContractOk then "PASS" else "FAIL"
    ]

export
main : IO ()
main = do
  args <- getArgs
  let outDir = case drop 1 args of
                 (d :: _) => d
                 []       => "workloads/ptx_tpu_codegen/build/out"
  putStrLn "=== PTX (sm_86) & TPU StableHLO Production Artifact Generator ==="
  putStrLn ("Output directory: " ++ outDir)
  putStrLn ""
  reports <- runAll outDir allWorkloads
  let hdr      = "case_id\tcategory\tuop_verify\tparse\tptx_emit\tptx_contract\ttpu_emit\ttpu_contract"
      manifest = fastUnlines (hdr :: map formatManifestLine reports)
  _ <- writeArtifact (outDir ++ "/manifest.tsv") manifest
  let totalCnt = length reports
      uopCnt   = length (filter (.uopOk) reports)
      parseCnt = length (filter (.parseOk) reports)
      ptxCnt   = length (filter (.ptxContractOk) reports)
      tpuCnt   = length (filter (.tpuContractOk) reports)
      allOk    = all caseAllOk reports
  putStrLn ""
  putStrLn ("SUMMARY: cases=" ++ show totalCnt
            ++ " uop_verified=" ++ show uopCnt ++ "/" ++ show totalCnt
            ++ " parse_ok=" ++ show parseCnt ++ "/" ++ show totalCnt
            ++ " ptx_contract=" ++ show ptxCnt ++ "/" ++ show totalCnt
            ++ " tpu_contract=" ++ show tpuCnt ++ "/" ++ show totalCnt)
  if allOk
    then putStrLn "CONTRACT STATUS: ALL PASS"
    else do
      putStrLn "CONTRACT STATUS: FAILURES DETECTED (see details above)"
      exitFailure
