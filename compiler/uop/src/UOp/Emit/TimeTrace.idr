-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Emit the checker and backend timeline as Chrome Trace Events.
module UOp.Emit.TimeTrace

import public Core.Trace

import Concurrent.Process
import Data.Bits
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
  mOrigin <- liftIO (getEnv "IDRIS_LLVM_TRACE_ORIGIN_US")
  ref <- newIORef (the (List TraceSpan) [])
  counters <- newIORef zeroWorkDone
  pure (TracerOn (Recording path.text (fromMaybe now (mOrigin >>= parseInteger)) now ref counters))

||| Environment bindings propagated to child compiler invocations so their
||| spans align on the parent's monotonic origin and carry causal parent ID.
export
traceChildEnv : HasIO io => TimeTracer -> io (List (String, String))
traceChildEnv TracerOff = pure []
traceChildEnv (TracerOn (Recording _ originUs _ _ _)) = do
  pid <- liftIO getPID
  pure [("IDRIS_LLVM_TRACE_ORIGIN_US", show originUs), ("IDRIS_LLVM_TRACE_PARENT", show pid ++ ":1")]

export
traceIO : HasIO io => TimeTracer -> String -> String -> List (String, String) -> io a -> io a
traceIO tr n c d = traceLazyIO tr n c d

export
tracePure : HasIO io => TimeTracer -> String -> String -> List (String, String) -> (() -> a) -> io a
tracePure tr n c d = traceLazyPure tr n c d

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

data EventCat = NoCat | Cat String
data TraceParent = NoParent | ParentLink String
data JsonText = MkJsonText String

jsonEvent : Int -> Nat -> String -> String -> EventCat -> List String -> List (String, String) -> String
jsonEvent pid tid name ph cat extra args =
  "{\"name\":\"" ++ escapeJson name ++ "\""
  ++ (case cat of
        NoCat => ""
        Cat c => ",\"cat\":\"" ++ escapeJson c ++ "\"")
  ++ ",\"ph\":\"" ++ ph ++ "\""
  ++ fastConcat (map ("," ++) extra)
  ++ ",\"pid\":" ++ show pid ++ ",\"tid\":" ++ show tid ++ renderArgs args ++ "}"

renderSpan : Int -> TraceSpan -> String
renderSpan pid sp = jsonEvent pid sp.tid sp.name "X" (Cat sp.cat) ["\"ts\":" ++ show sp.startUs, "\"dur\":" ++ show sp.durUs] sp.detail

renderChromeTraceFull : Int -> TraceParent -> List TraceSpan -> String
renderChromeTraceFull pid parent spans =
  let meta = [ jsonEvent pid 1 "thread_name" "M" NoCat [] [("name", "compiler")]
             , jsonEvent pid 2 "thread_name" "M" NoCat [] [("name", "tools")] ]
      flow = case parent of
               NoParent => []
               ParentLink par =>
                 [ jsonEvent pid 1 "parent_link" "i" (Cat "event") ["\"s\":\"t\"", "\"ts\":0"] [("parent", par)]
                 , jsonEvent pid 1 "causal" "s" (Cat "flow") ["\"id\":\"" ++ escapeJson par ++ "\"", "\"ts\":0"] []
                 , jsonEvent pid 1 "causal" "f" (Cat "flow") ["\"id\":\"" ++ escapeJson par ++ "\"", "\"ts\":0"] [] ]
      body = meta ++ flow ++ map (renderSpan pid) spans
  in "{\"traceEvents\":[\n" ++ joinParts ",\n" body ++ "\n]}\n"

public export
renderChromeTrace : List TraceSpan -> String
renderChromeTrace spans = "{\"traceEvents\":[\n" ++ joinParts ",\n" (map (renderSpan 1) spans) ++ "\n]}\n"

export
ingestProcessReceipts : HasIO io => ActiveTrace -> Nat -> String -> List StepReceipt -> io ()
ingestProcessReceipts tr tid prefix receipts = for_ receipts $ \r =>
  recordSpanTidUs tr tid (prefix ++ "." ++ show r.jobIdx ++ "." ++ show r.stepIdx) "process" r.startUs r.endUs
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
  Right txt <- liftIO (readFile path) | Left _ => pure ()
  let spanDur = max 0 (winEnd - winStart)
      parseRow : String -> Maybe (String, Integer, Integer)
      parseRow row = do
        if not (Data.String.isInfixOf "\"ph\":\"X\"" row) then Nothing else do
          MkJsonText nm <- extractJsonStr "name" row
          ts <- extractJsonNat "ts" row
          dur <- extractJsonNat "dur" row
          let s = winStart + max 0 (min spanDur ts)
          pure (nm, s, min winEnd (s + max 0 dur))
  for_ (mapMaybe parseRow (lines txt)) $ \(nm, s, e) => recordSpanTidUs tr 2 ("lld." ++ nm) "lld" s e []

||| Standalone offline critical-path / top-duration summary (outside `traceEvents`).
export
analyzeCausalTrace : List TraceSpan -> List (String, Integer)
analyzeCausalTrace = take 16 . sortBy (\a, b => compare (snd b) (snd a)) . map (\sp => (sp.name, sp.durUs))

formatMs : Integer -> String
formatMs us = show (div us 1000) ++ "." ++ show (div (mod us 1000) 100) ++ " ms"

||| Atomically write the Chrome Trace JSON via `Delivery.atomicWriteRaw`.
export
finishTraceStrict : HasIO io => TimeTracer -> Bool -> io (Either FileError ())
finishTraceStrict TracerOff _ = pure (Right ())
finishTraceStrict (TracerOn (Recording path originUs startedUs ref counters)) success = do
  tEnd <- nowMicros
  spans <- readIORef ref
  w <- readIORef counters
  writeIORef ref []
  pid <- liftIO getPID
  mParent <- liftIO (getEnv "IDRIS_LLVM_TRACE_PARENT")
  let startOff = max 0 (startedUs - originUs)
      totalUs = max 0 (tEnd - startedUs)
      status = if success then "ok" else "error"
      root = MkTraceSpan "total" "compiler" 1 startOff totalUs
        [ ("status", status), ("searches", show w.searches), ("coverageTrees", show w.coverageTrees)
        , ("typeDecodes", show w.typeDecodes), ("definitionRuns", show w.definitionRuns)
        , ("constraintJoinWork", show w.constraintJoinWork), ("spineTraversals", show w.spineTraversals)
        , ("allocations", show w.allocations), ("worldFreezeDecodes", show w.worldFreezeDecodes)
        , ("modulesElaborated", show w.modulesElaborated), ("modulesReusedMem", show w.modulesReusedMem)
        , ("modulesReusedDisk", show w.modulesReusedDisk), ("deniedReuse", show w.deniedReuse)
        , ("fencedStale", show w.fencedStale), ("cacheEvictions", show w.cacheEvictions)
        , ("sharedInFlightHits", show w.sharedInFlightHits), ("maxReadyWidth", show w.maxReadyWidth) ]
      ordered = sortBy (\a, b => compare (a.startUs, b.durUs) (b.startUs, a.durUs)) spans
      payload = renderChromeTraceFull pid (maybe NoParent ParentLink mParent) (root :: ordered)
  res <- liftIO (atomicWriteRaw ".idris-trace" path payload)
  case res of
    Right () => do
      ignore (fPutStrLn stderr ("time-trace: " ++ path ++ " (" ++ status ++ ", " ++ formatMs totalUs ++ ", " ++ show (length spans) ++ " spans)"))
      pure (Right ())
    Left err => pure (Left err)

export
finishTraceWith : HasIO io => TimeTracer -> Bool -> io ()
finishTraceWith TracerOff _ = pure ()
finishTraceWith tr@(TracerOn (Recording path _ _ _ _)) success = case !(finishTraceStrict tr success) of
  Left err => ignore (fPutStrLn stderr ("idris-llvm: warning: cannot write time-trace '" ++ path ++ "': " ++ show err))
  Right () => pure ()
