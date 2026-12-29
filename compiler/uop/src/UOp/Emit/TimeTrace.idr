-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Emit the checker and backend timeline as Chrome Trace Events.
module UOp.Emit.TimeTrace

import public Core.Trace

import Concurrent.Process
import Data.Bits
import Data.Buffer
import Data.IORef
import Data.List
import Data.Maybe
import Data.String
import System
import System.File
import UOp.Emit.Delivery
import UOp.Emit.Error

%default total

export
startTracer : HasIO io => Maybe FileName -> io TimeTracer
startTracer Nothing = pure TracerOff
startTracer (Just path) = do
  now <- nowMicros
  ref <- newIORef (the (List TraceSpan) [])
  counters <- newIORef zeroWorkDone
  pure (TracerOn (Recording path.text now now ref counters))

hexChar : Int -> Char
hexChar n = let d = n .&. 15 in if d < 10 then chr (ord '0' + d) else chr (ord 'a' + (d - 10))

escapeJson : String -> String
escapeJson = pack . concatMap esc . unpack
  where
    esc : Char -> List Char
    esc '"'  = ['\\', '"']
    esc '\\' = ['\\', '\\']
    esc '\n' = ['\\', 'n']
    esc '\r' = ['\\', 'r']
    esc '\t' = ['\\', 't']
    esc c = let code = ord c in if code < 32 then ['\\', 'u', '0', '0', hexChar (shiftR code 4), hexChar code] else [c]

joinParts : String -> List String -> String
joinParts sep = fastConcat . intersperse sep

renderArgs : List (String, String) -> String
renderArgs [] = ""
renderArgs kvs =
  ",\"args\":{" ++ joinParts "," (map (\(k, v) => "\"" ++ escapeJson k ++ "\":\"" ++ escapeJson v ++ "\"") kvs) ++ "}"

data JsonText = MkJsonText String

jsonEvent : Int -> Nat -> String -> String -> String -> List String -> List (String, String) -> String
jsonEvent pid tid name ph cat extra args =
  "{\"name\":\"" ++ escapeJson name ++ "\""
  ++ (if cat == "" then "" else ",\"cat\":\"" ++ escapeJson cat ++ "\"")
  ++ ",\"ph\":\"" ++ ph ++ "\""
  ++ fastConcat (map ("," ++) extra)
  ++ ",\"pid\":" ++ show pid ++ ",\"tid\":" ++ show tid ++ renderArgs args ++ "}"

renderSpan : Int -> TraceSpan -> String
renderSpan pid sp = jsonEvent pid sp.tid sp.name "X" sp.cat ["\"ts\":" ++ show sp.startUs, "\"dur\":" ++ show sp.durUs] sp.detail

renderChromeTraceFull : Int -> List TraceSpan -> String
renderChromeTraceFull pid spans =
  let meta = [ jsonEvent pid 1 "thread_name" "M" "" [] [("name", "compiler")]
             , jsonEvent pid 2 "thread_name" "M" "" [] [("name", "tools")] ]
      body = meta ++ map (renderSpan pid) spans
  in "{\"traceEvents\":[\n" ++ joinParts ",\n" body ++ "\n]}\n"

export
ingestProcessReceipts : HasIO io => ActiveTrace -> Nat -> String -> List StepReceipt -> io ()
ingestProcessReceipts tr tid groupName receipts = for_ receipts $ \r =>
  recordSpanTidUs tr tid (groupName ++ "." ++ show r.jobIdx ++ "." ++ show r.stepIdx) "process" r.startUs r.endUs
    [("pid", show r.pid), ("userUs", show r.userUs), ("sysUs", show r.sysUs), ("maxRssKib", show r.maxRssKib), ("exit", show r.exitCode)]

startsWithChars : List Char -> List Char -> Bool
startsWithChars [] _ = True
startsWithChars (_ :: _) [] = False
startsWithChars (p :: ps) (c :: cs) = p == c && startsWithChars ps cs

findJsonAfter : List Char -> List Char -> Maybe (List Char)
findJsonAfter _ [] = Nothing
findJsonAfter needle cs@(_ :: rest) =
  if startsWithChars needle cs then Just (drop (length needle) cs) else findJsonAfter needle rest

extractJsonNat : String -> String -> Maybe Integer
extractJsonNat key line = do
  after <- findJsonAfter (unpack ("\"" ++ key ++ "\":")) (unpack line)
  parseInteger (pack (takeWhile (\c => isDigit c || c == '-') (dropWhile (== ' ') after)))

extractJsonStr : String -> String -> Maybe JsonText
extractJsonStr key line = map (MkJsonText . pack . takeStr) (findJsonAfter (unpack ("\"" ++ key ++ "\":\"")) (unpack line))
  where
    takeStr : List Char -> List Char
    takeStr ('\\' :: c :: cs) = c :: takeStr cs
    takeStr ('"' :: _) = []
    takeStr (c :: cs) = c :: takeStr cs
    takeStr [] = []

||| Ingest `lld --time-trace=<file>` JSON events, clamping every timestamp and
||| duration inside the parent `clang` `StepReceipt` window `[winStart, winEnd]`.
export
ingestLldTimeTrace : HasIO io => ActiveTrace -> String -> Integer -> Integer -> io ()
ingestLldTimeTrace tr path winStart winEnd = do
  Right txt <- liftIO (withFile path Read pure $ \h => do
    Right n <- fileSize h | Left err => pure (Left err)
    if n <= 0 then pure (Left FileReadError) else do
      Right s <- fGetChars h n | Left e => pure (Left e)
      pure (if stringByteLength s == n then Right s else Left FileReadError))
    | Left _ => pure ()
  let spanΔ = max 0 (winEnd - winStart)
      parseRow : String -> Maybe (String, Integer, Integer)
      parseRow row = do
        if not (Data.String.isInfixOf "\"ph\":\"X\"" row) then Nothing else do
          MkJsonText nm <- extractJsonStr "name" row
          ts <- extractJsonNat "ts" row
          dur <- extractJsonNat "dur" row
          let s = winStart + max 0 (min spanΔ ts)
          pure (nm, s, min winEnd (s + max 0 dur))
  for_ (mapMaybe parseRow (lines txt)) $ \(nm, s, e) => recordSpanTidUs tr 2 ("lld." ++ nm) "lld" s e []

formatMs : Integer -> String
formatMs us = show (div us 1000) ++ "." ++ show (div (mod us 1000) 100) ++ " ms"

||| Atomically write the Chrome Trace JSON via `Delivery.atomicWriteRaw`.
export
finishTraceWith : HasIO io => TimeTracer -> Bool -> io ()
finishTraceWith TracerOff _ = pure ()
finishTraceWith (TracerOn (Recording path originUs startedUs ref counters)) success = do
  tEnd <- nowMicros
  spans <- readIORef ref
  w <- readIORef counters
  writeIORef ref []
  pid <- liftIO getPID
  let startOff = max 0 (startedUs - originUs)
      totalΔ = max 0 (tEnd - startedUs)
      status = if success then "ok" else "error"
      root = MkTraceSpan "total" "compiler" 1 startOff totalΔ
        [ ("status", status), ("searches", show w.searches), ("coverageTrees", show w.coverageTrees)
        , ("typeDecodes", show w.typeDecodes), ("definitionRuns", show w.definitionRuns)
        , ("constraintJoinWork", show w.constraintJoinWork), ("spineTraversals", show w.spineTraversals)
        , ("allocations", show w.allocations), ("worldFreezeDecodes", show w.worldFreezeDecodes)
        , ("modulesElaborated", show w.modulesElaborated), ("modulesReusedMem", show w.modulesReusedMem)
        , ("modulesReusedDisk", show w.modulesReusedDisk), ("deniedReuse", show w.deniedReuse)
        , ("fencedStale", show w.fencedStale), ("cacheEvictions", show w.cacheEvictions)
        , ("sharedInFlightHits", show w.sharedInFlightHits), ("maxReadyWidth", show w.maxReadyWidth) ]
      ordered = sortBy (\a, b => compare (a.startUs, b.durUs) (b.startUs, a.durUs)) spans
      payload = renderChromeTraceFull pid (root :: ordered)
  case !(liftIO (atomicWriteRaw ".idris-trace" path payload)) of
    Right () =>
      ignore (fPutStrLn stderr ("time-trace: " ++ path ++ " (" ++ status ++ ", " ++ formatMs totalΔ ++ ", " ++ show (length spans) ++ " spans)"))
    Left err =>
      ignore (fPutStrLn stderr ("idris-llvm: warning: cannot write time-trace '" ++ path ++ "': " ++ show err))
