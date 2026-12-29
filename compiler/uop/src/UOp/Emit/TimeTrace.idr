-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Emit the checker and backend timeline as Chrome Trace Events.
module UOp.Emit.TimeTrace

import public Core.Trace

import Data.Bits
import Data.IORef
import Data.List
import Data.String
import System.File
import UOp.Emit.Error

%default total

export
startTracer : HasIO io => Maybe FileName -> io TimeTracer
startTracer Nothing = pure TracerOff
startTracer (Just path) = do
  t0 <- nowMicros
  ref <- newIORef (the (List TraceSpan) [])
  counters <- newIORef zeroWorkDone
  pure (TracerOn (Recording path.text t0 ref counters))

export
traceIO : HasIO io => TimeTracer -> String -> String -> List (String, String) -> io a -> io a
traceIO TracerOff _ _ _ act = act
traceIO (TracerOn tr) name cat detail act = do
  t0 <- nowMicros
  res <- act
  t1 <- nowMicros
  recordSpanUs tr name cat t0 t1 detail
  pure res

export
tracePure : HasIO io => TimeTracer -> String -> String -> List (String, String) -> (() -> a) -> io a
tracePure TracerOff _ _ _ f = pure (f ())
tracePure (TracerOn tr) name cat detail f = do
  t0 <- nowMicros
  let res = f ()
  t1 <- nowMicros
  recordSpanUs tr name cat t0 t1 detail
  pure res

hexChar : Int -> Char
hexChar n =
  let d = n .&. 15
  in if d < 10 then chr (ord '0' + d) else chr (ord 'a' + (d - 10))

escapeJson : String -> String
escapeJson s = pack (concatMap esc (unpack s))
  where
    esc : Char -> List Char
    esc '"'  = ['\\', '"']
    esc '\\' = ['\\', '\\']
    esc '\n' = ['\\', 'n']
    esc '\r' = ['\\', 'r']
    esc '\t' = ['\\', 't']
    esc c    =
      let code = ord c
      in if code < 32
           then ['\\', 'u', '0', '0', hexChar (shiftR code 4), hexChar code]
           else [c]

joinParts : String -> List String -> String
joinParts sep = fastConcat . intersperse sep

renderArgs : List (String, String) -> String
renderArgs [] = ""
renderArgs kvs =
  ",\"args\":{" ++ joinParts "," (map (\(k, v) => "\"" ++ escapeJson k ++ "\":\"" ++ escapeJson v ++ "\"") kvs) ++ "}"

renderSpan : TraceSpan -> String
renderSpan sp =
  "{\"name\":\"" ++ escapeJson sp.name
  ++ "\",\"cat\":\"" ++ escapeJson sp.cat
  ++ "\",\"ph\":\"X\",\"ts\":" ++ show sp.startUs
  ++ ",\"dur\":" ++ show sp.durUs
  ++ ",\"pid\":1,\"tid\":" ++ show sp.tid
  ++ renderArgs sp.detail ++ "}"

public export
renderChromeTrace : List TraceSpan -> String
renderChromeTrace spans =
  "{\"traceEvents\":[\n" ++ joinParts ",\n" (map renderSpan spans) ++ "\n]}\n"

formatMs : Integer -> String
formatMs us =
  let whole = div us 1000
      tenths = div (mod us 1000) 100
  in show whole ++ "." ++ show tenths ++ " ms"

export
finishTraceWith : HasIO io => TimeTracer -> Bool -> io ()
finishTraceWith TracerOff _ = pure ()
finishTraceWith (TracerOn (Recording path originUs ref counters)) success = do
  tEnd <- nowMicros
  spans <- readIORef ref
  w <- readIORef counters
  writeIORef ref []
  let totalUs = max 0 (tEnd - originUs)
      status = if success then "ok" else "error"
      root = MkTraceSpan "total" "compiler" 1 0 totalUs
        [ ("status", status)
        , ("searches", show w.searches)
        , ("coverageTrees", show w.coverageTrees)
        , ("typeDecodes", show w.typeDecodes)
        , ("definitionRuns", show w.definitionRuns)
        , ("constraintJoinWork", show w.constraintJoinWork)
        , ("worldFreezeDecodes", show w.worldFreezeDecodes)
        , ("modulesElaborated", show w.modulesElaborated)
        , ("modulesReusedMem", show w.modulesReusedMem)
        , ("modulesReusedDisk", show w.modulesReusedDisk)
        , ("deniedReuse", show w.deniedReuse)
        , ("fencedStale", show w.fencedStale)
        , ("cacheEvictions", show w.cacheEvictions)
        , ("sharedInFlightHits", show w.sharedInFlightHits)
        , ("maxReadyWidth", show w.maxReadyWidth)
        ]
      ordered = sortBy (\a,b => compare (a.startUs, b.durUs) (b.startUs, a.durUs)) spans
  res <- writeFile path (renderChromeTrace (root :: ordered))
  case res of
    Left err => ignore (fPutStrLn stderr ("idris-llvm: warning: cannot write time-trace '" ++ path ++ "': " ++ show err))
    Right () => ignore (fPutStrLn stderr ("time-trace: " ++ path ++ " (" ++ status ++ ", " ++ formatMs totalUs ++ ", " ++ show (length spans) ++ " spans)"))
