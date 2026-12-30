-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed synchronous IPC bridge to the persistent live Apple Silicon Metal
||| differential oracle (`metal_oracle.mm --server`) with `Oracle.withinUlp`
||| verification.
module MetalBridge

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import System.File
import System.File.Process
import System.File.ReadWrite
import Test.Search.Oracle

%default total

------------------------------------------------------------------------------
-- Typed Oracle Responses
------------------------------------------------------------------------------

public export
record MetalServer where
  constructor MkMetalServer
  proc : SubProcess

public export
record MetalTensorRes where
  constructor MkMetalTensorRes
  totalElems    : Nat
  detOk         : Bool
  nanInfCount   : Nat
  maxUlp        : Bits64
  maxAbsErr     : Double
  worstIdx      : Nat
  worstGpu      : Double
  worstRef      : Double
  psoMaxThreads : Nat
  psoSimdWidth  : Nat
  psoTgMem      : Nat

------------------------------------------------------------------------------
-- Server Lifecycle (Spawn Once per Test Process)
------------------------------------------------------------------------------

sendCmd : MetalServer -> String -> IO (Either String String)
sendCmd srv payload = do
  Right () <- fPutStr srv.proc.input (payload ++ "\n") | Left err => pure (Left ("IPC write failed: " ++ show err))
  fflush srv.proc.input
  map (map trim) (fGetLine srv.proc.output) >>= \case
    Left err => pure (Left ("IPC read failed: " ++ show err))
    Right s  => pure (Right s)

export
covering
startMetalServer : String -> IO (Either String MetalServer)
startMetalServer binPath = do
  let True = isPrefixOf "/" binPath && not (isInfixOf "'" binPath)
    | False => pure (Left "expected an absolute Metal peer path without apostrophes")
  Right sp <- popen2 ("exec '" ++ binPath ++ "' --server")
    | Left err => pure (Left ("failed to launch metal_oracle: " ++ show err))
  let srv = MkMetalServer sp
  Right "PONG" <- sendCmd srv "PING"
    | Left err => pure (Left ("metal_oracle PING failed: " ++ err))
    | Right other => pure (Left ("unexpected metal_oracle handshake: " ++ other))
  pure (Right srv)

export
covering
queryMetalStats : MetalServer -> IO String
queryMetalStats srv = either ("STATS error: " ++) id <$> sendCmd srv "STATS"

export
covering
stopMetalServer : MetalServer -> IO Bool
stopMetalServer srv = do
  ans <- sendCmd srv "QUIT"
  closeFile srv.proc.input; closeFile srv.proc.output
  status <- popen2Wait srv.proc
  pure (ans == Right "BYE" && status == 0)

runRpcSync : MetalServer -> String -> String -> Either String String
runRpcSync srv header mslSrc = unsafePerformIO (sendCmd srv (header ++ "\n" ++ mslSrc))

parseNatTok : String -> Maybe Nat
parseNatTok s = do
  guard (not (null (unpack s)) && all isDigit (unpack s))
  parsePositive {a = Nat} s <|> (if s == "0" then Just 0 else Nothing)

parseBits64Tok : String -> Maybe Bits64
parseBits64Tok s = do
  n <- parseNatTok s
  guard (cast {to = Integer} n <= 18446744073709551615)
  pure (cast n)

------------------------------------------------------------------------------
-- Tensor & Decide Live GPU Execution
------------------------------------------------------------------------------

public export
execTensorSync :
  MetalServer ->
  (kind : String) -> (dtype : String) -> (fnName : String) ->
  (m, n, k : Nat) -> (seed : Bits64) -> (auxA, auxB : Double) ->
  (chain : String) -> (tgX, tgY, gridX, gridY : Nat) -> (mslVer : Nat) -> Double ->
  (mslSrc : String) ->
  Either String MetalTensorRes
execTensorSync srv kind dtype fnName m n k seed auxA auxB chain tgX tgY gridX gridY mslVer absFloor mslSrc =
  let hdr = unwords
        [ "TENSOR", kind, dtype, fnName
        , show m, show n, show k, show seed
        , show auxA, show auxB
        , if null chain then "-" else chain
        , show tgX, show tgY, show gridX, show gridY
        , show mslVer, show absFloor, show (length mslSrc)
        ]
  in do
    line <- runRpcSync srv hdr mslSrc
    case words line of
      [sTot, sDet, sNan, sUlp, sAbs, sIdx, sGpu, sRef, sTh, sSw, sMem] =>
        let parsed = [| MkMetalTensorRes (parseNatTok sTot) (map (== 1) (parseNatTok sDet))
                          (parseNatTok sNan) (parseBits64Tok sUlp) (parseDouble sAbs)
                          (parseNatTok sIdx) (parseDouble sGpu) (parseDouble sRef)
                          (parseNatTok sTh) (parseNatTok sSw) (parseNatTok sMem) |]
        in maybe (Left ("malformed TENSOR response: " ++ line)) Right parsed
      ("ERR" :: rest) => Left (unwords rest)
      _               => Left ("unexpected TENSOR response: " ++ line)

------------------------------------------------------------------------------
-- Contract Oracle Judgment (`Oracle.withinUlp` + `DET=1` + Zero NaN/Inf)
------------------------------------------------------------------------------

||| Binary64 ULPs per single dtype ULP:
||| - F32 (23 mantissa bits): 2^(52 - 23) = 2^29 = 536,870,912
||| - F16 (10 mantissa bits): 2^(52 - 10) = 2^42 = 4,398,046,511,104
f64UlpsPerUnit : Bool -> Bits64
f64UlpsPerUnit True  = 4398046511104
f64UlpsPerUnit False = 536870912

||| Check every contract promised by a live Metal tensor kernel execution:
||| 1. Bit-exact determinism across 2 consecutive GPU dispatches (`DET=1`)
||| 2. Zero NaN / Inf across every output element
||| 3. Live PSO invariants (`simdWidth == 32`, `tgMem <= 32768`)
||| 4. Tight per-dtype ULP tolerance across ALL elements AND `Oracle.withinUlp`
|||    differential agreement on `(worstGpu, worstRef)`.
public export
judgeTensorRes :
  (label : String) -> (isF16Out : Bool) -> (ulpTol : Bits64) -> (absFloor : Double) ->
  MetalTensorRes -> Either String ()
judgeTensorRes lbl isF16 ulpTol absFloor res =
  if not res.detOk then
    Left (lbl ++ ": nondeterministic GPU output across 2 consecutive dispatches (DET=0)")
  else if res.nanInfCount > 0 then
    Left (lbl ++ ": " ++ show res.nanInfCount ++ " NaN/Inf output(s), first at idx=" ++ show res.worstIdx)
  else if res.psoSimdWidth /= 32 then
    Left (lbl ++ ": unexpected threadExecutionWidth=" ++ show res.psoSimdWidth)
  else if res.psoTgMem > 32768 then
    Left (lbl ++ ": threadgroup SRAM overflow " ++ show res.psoTgMem ++ "B > 32768B")
  else
    -- Standard IEEE-754 cancellation-aware ULP oracle:
    -- 1. If `maxAbsErr <= absFloor` (<= 1.5e-6 F32 / 6e-3 F16, i.e. <= ~12 input-scale ULPs),
    --    small subtraction-cancellation outputs near 0 are exact within rounding.
    -- 2. Otherwise EVERY element must satisfy `maxUlp <= ulpTol` AND `Oracle.withinUlp`
    --    directly on `(worstGpu, worstRef)` with ZERO escape hatch.
    if res.maxAbsErr <= absFloor then
      Right ()
    else if res.maxUlp > ulpTol then
      Left (lbl ++ ": FP64 oracle ULP mismatch at idx=" ++ show res.worstIdx
            ++ " (got=" ++ show res.worstGpu ++ ", ref=" ++ show res.worstRef
            ++ ", maxUlp=" ++ show res.maxUlp ++ " > " ++ show ulpTol
            ++ ", maxAbsErr=" ++ show res.maxAbsErr ++ ")")
    else
      let f64Tol = (ulpTol + 2) * f64UlpsPerUnit isF16
      in case agree (withinUlp f64Tol) (MkSides ("metal-m2-max", res.worstGpu) ("cpu-fp64-ref", res.worstRef) []) of
           Right () => Right ()
           Left dis => Left (lbl ++ " (idx=" ++ show res.worstIdx ++ "): " ++ show dis)
