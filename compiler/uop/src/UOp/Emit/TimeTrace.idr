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
import System.Directory
import System.File
import UOp.Emit.Error

%default total

export
startTracer : HasIO io => Maybe FileName -> io TimeTracer
startTracer Nothing = pure TracerOff
startTracer (Just path) = do
  now <- nowMicros
  mOrigin <- liftIO (getEnv "IDRIS_LLVM_TRACE_ORIGIN_US")
  let t0 = fromMaybe now (mOrigin >>= parseInteger)
  ref <- newIORef (the (List TraceSpan) [])
  counters <- newIORef zeroWorkDone
  pure (TracerOn (Recording path.text t0 ref counters))

||| Environment bindings propagated to child compiler invocations so their
||| spans align on the parent's monotonic origin and carry causal parent ID.
export
traceChildEnv : HasIO io => TimeTracer -> io (List (String, String))
traceChildEnv TracerOff = pure []
traceChildEnv (TracerOn (Recording _ originUs _ _)) = do
  pid <- liftIO getPID
  pure [ ("IDRIS_LLVM_TRACE_ORIGIN_US", show originUs)
       , ("IDRIS_LLVM_TRACE_PARENT", show pid ++ ":1") ]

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

renderSpan : Int -> TraceSpan -> String
renderSpan pid sp =
  "{\"name\":\"" ++ escapeJson sp.name
  ++ "\",\"cat\":\"" ++ escapeJson sp.cat
  ++ "\",\"ph\":\"X\",\"ts\":" ++ show sp.startUs
  ++ ",\"dur\":" ++ show sp.durUs
  ++ ",\"pid\":" ++ show pid
  ++ ",\"tid\":" ++ show sp.tid
  ++ renderArgs sp.detail ++ "}"

renderMeta : Int -> Nat -> String -> String
renderMeta pid tid label =
  "{\"name\":\"thread_name\",\"ph\":\"M\",\"pid\":" ++ show pid
  ++ ",\"tid\":" ++ show tid
  ++ ",\"args\":{\"name\":\"" ++ escapeJson label ++ "\"}}"

renderFlow : Int -> Nat -> String -> String -> Integer -> String
renderFlow pid tid ph fid ts =
  "{\"name\":\"causal\",\"cat\":\"flow\",\"ph\":\"" ++ ph
  ++ "\",\"id\":\"" ++ escapeJson fid
  ++ "\",\"ts\":" ++ show ts
  ++ ",\"pid\":" ++ show pid
  ++ ",\"tid\":" ++ show tid ++ "}"

renderInstant : Int -> Nat -> String -> Integer -> List (String, String) -> String
renderInstant pid tid name ts args =
  "{\"name\":\"" ++ escapeJson name
  ++ "\",\"cat\":\"event\",\"ph\":\"i\",\"s\":\"t\",\"ts\":" ++ show ts
  ++ ",\"pid\":" ++ show pid
  ++ ",\"tid\":" ++ show tid
  ++ renderArgs args ++ "}"

public export
renderChromeTrace : List TraceSpan -> String
renderChromeTrace spans =
  "{\"traceEvents\":[\n" ++ joinParts ",\n" (map (renderSpan 1) spans) ++ "\n]}\n"

renderChromeTraceFull : Int -> Maybe String -> List TraceSpan -> String
renderChromeTraceFull pid mParent spans =
  let meta = [renderMeta pid 1 "compiler", renderMeta pid 2 "tools"]
      flow = case mParent of
        Nothing => []
        Just par =>
          [ renderInstant pid 1 "parent_link" 0 [("parent", par)]
          , renderFlow pid 1 "s" par 0
          , renderFlow pid 1 "f" par 0 ]
      body = meta ++ flow ++ map (renderSpan pid) spans
  in "{\"traceEvents\":[\n" ++ joinParts ",\n" body ++ "\n]}\n"

||| Ingest compact numeric subprocess receipts from `runJobsTraced` /
||| `runCommandTraced` on lane `tid`.
export
ingestProcessReceipts : HasIO io => ActiveTrace -> Nat -> String -> List StepReceipt -> io ()
ingestProcessReceipts tr tid prefix receipts =
  for_ receipts $ \r =>
    recordSpanTidUs tr tid (prefix ++ "." ++ show r.jobIdx ++ "." ++ show r.stepIdx) "process"
      r.startUs r.endUs
      [ ("pid", show r.pid)
      , ("userUs", show r.userUs)
      , ("sysUs", show r.sysUs)
      , ("maxRssKib", show r.maxRssKib)
      , ("exit", show r.exitCode) ]

startsWithChars : List Char -> List Char -> Bool
startsWithChars [] _ = True
startsWithChars (_ :: _) [] = False
startsWithChars (p :: ps) (c :: cs) = p == c && startsWithChars ps cs

extractJsonNat : String -> String -> Maybe Integer
extractJsonNat key line =
  findAfter (unpack ("\"" ++ key ++ "\":")) (unpack line)
  where
    takeDigits : List Char -> List Char
    takeDigits [] = []
    takeDigits (c :: cs) = if isDigit c || c == '-' then c :: takeDigits cs else []

    findAfter : List Char -> List Char -> Maybe Integer
    findAfter _ [] = Nothing
    findAfter needle cs@(_ :: rest) =
      if startsWithChars needle cs
        then let after = dropWhile (== ' ') (drop (length needle) cs)
             in parseInteger (pack (takeDigits after))
        else findAfter needle rest

extractJsonStr : String -> String -> Maybe String
extractJsonStr key line =
  findAfter (unpack ("\"" ++ key ++ "\":\"")) (unpack line)
  where
    takeStr : List Char -> List Char
    takeStr [] = []
    takeStr ('\\' :: c :: cs) = c :: takeStr cs
    takeStr ('"' :: _) = []
    takeStr (c :: cs) = c :: takeStr cs

    findAfter : List Char -> List Char -> Maybe String
    findAfter _ [] = Nothing
    findAfter needle cs@(_ :: rest) =
      if startsWithChars needle cs
        then Just (pack (takeStr (drop (length needle) cs)))
        else findAfter needle rest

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
          nm <- extractJsonStr "name" row
          ts <- extractJsonNat "ts" row
          dur <- extractJsonNat "dur" row
          let s = winStart + max 0 (min spanDur ts)
              e = min winEnd (s + max 0 dur)
          pure (nm, s, e)
  for_ (mapMaybe parseRow (lines txt)) $ \(nm, s, e) =>
    recordSpanTidUs tr 2 ("lld." ++ nm) "lld" s e []

||| Standalone offline critical-path / top-duration summary (never emitted
||| inside Chrome Trace `traceEvents`).
export
analyzeCausalTrace : List TraceSpan -> List (String, Integer)
analyzeCausalTrace spans =
  take 16 (sortBy (\a, b => compare (snd b) (snd a)) (map (\sp => (sp.name, sp.durUs)) spans))

traceParentDir : String -> String
traceParentDir path =
  case break (== '/') (reverse (unpack path)) of
    (_, '/' :: revDir) => let d = pack (reverse revDir) in if d == "" then "/" else d
    _ => "."

formatMs : Integer -> String
formatMs us =
  let whole = div us 1000
      tenths = div (mod us 1000) 100
  in show whole ++ "." ++ show tenths ++ " ms"

||| Atomically write the Chrome Trace JSON via `mktemp` + `mv`, propagating
||| write errors to callers that care.
export
finishTraceStrict : HasIO io => TimeTracer -> Bool -> io (Either FileError ())
finishTraceStrict TracerOff _ = pure (Right ())
finishTraceStrict (TracerOn (Recording path originUs ref counters)) success = do
  tEnd <- nowMicros
  spans <- readIORef ref
  w <- readIORef counters
  writeIORef ref []
  pid <- liftIO getPID
  mParent <- liftIO (getEnv "IDRIS_LLVM_TRACE_PARENT")
  let totalUs = max 0 (tEnd - originUs)
      status = if success then "ok" else "error"
      root = MkTraceSpan "total" "compiler" 1 0 totalUs
        [ ("status", status)
        , ("searches", show w.searches)
        , ("coverageTrees", show w.coverageTrees)
        , ("typeDecodes", show w.typeDecodes)
        , ("definitionRuns", show w.definitionRuns)
        , ("constraintJoinWork", show w.constraintJoinWork)
        , ("spineTraversals", show w.spineTraversals)
        , ("allocations", show w.allocations)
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
      payload = renderChromeTraceFull pid mParent (root :: ordered)
  tmpRes <- liftIO (runCommand "allocate temp trace" "" ["mktemp", traceParentDir path ++ "/.idris-trace.XXXXXX"])
  case tmpRes of
    Left _ => pure (Left FileWriteError)
    Right rawTmp => do
      let tmp = trim rawTmp
      wRes <- liftIO (writeFile tmp payload)
      case wRes of
        Left err => liftIO (ignore (removeFile tmp)) >> pure (Left err)
        Right () => do
          mvRes <- liftIO (runCommand "publish trace" "" ["/bin/mv", "-f", "--", tmp, path])
          case mvRes of
            Left _ => liftIO (ignore (removeFile tmp)) >> pure (Left FileWriteError)
            Right _ => do
              ignore (fPutStrLn stderr ("time-trace: " ++ path ++ " (" ++ status ++ ", " ++ formatMs totalUs ++ ", " ++ show (length spans) ++ " spans)"))
              pure (Right ())

export
finishTraceWith : HasIO io => TimeTracer -> Bool -> io ()
finishTraceWith TracerOff _ = pure ()
finishTraceWith tr@(TracerOn (Recording path _ _ _)) success = do
  res <- finishTraceStrict tr success
  case res of
    Left err => ignore (fPutStrLn stderr ("idris-llvm: warning: cannot write time-trace '" ++ path ++ "': " ++ show err))
    Right () => pure ()
