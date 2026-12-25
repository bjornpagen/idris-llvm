-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lightweight monotonic compiler phase tracer writing Chrome Trace Event JSON
||| (compatible with Perfetto UI, Speedscope, and Tracy's `import-chrome`) with
||| zero runtime overhead when disabled.
module UOp.Emit.TimeTrace

import Data.Bits
import Data.IORef
import Data.List
import Data.String
import System.Clock
import System.File
import UOp.Emit.Error

%default total

public export
record TraceSpan where
  constructor MkTraceSpan
  name    : String
  cat     : String
  startUs : Integer
  durUs   : Integer
  detail  : List (String, String)

||| Active or disabled compiler trace sink. Making the disabled state a bare
||| constructor avoids checking a nullable path or allocating clock state.
public export
data TimeTracer
  = TracerOff
  | TracerOn String Integer (IORef (List TraceSpan))

export
nowMicros : HasIO io => io Integer
nowMicros = do
  t <- liftIO (clockTime Monotonic)
  pure (seconds t * 1000000 + div (nanoseconds t) 1000)

export
startTracer : HasIO io => Maybe FileName -> io TimeTracer
startTracer Nothing = pure TracerOff
startTracer (Just path) = do
  t0 <- nowMicros
  ref <- newIORef (the (List TraceSpan) [])
  pure (TracerOn path.text t0 ref)

export
recordSpanUs : HasIO io => TimeTracer -> String -> String -> Integer -> Integer -> List (String, String) -> io ()
recordSpanUs TracerOff _ _ _ _ _ = pure ()
recordSpanUs (TracerOn _ originUs ref) name cat t0 t1 detail =
  let s = if t0 >= originUs then t0 - originUs else 0
      d = if t1 >= t0 then t1 - t0 else 0
  in modifyIORef ref (MkTraceSpan name cat s d detail ::)

export
traceIO : HasIO io => TimeTracer -> String -> String -> List (String, String) -> io a -> io a
traceIO TracerOff _ _ _ act = act
traceIO tr@(TracerOn _ _ _) name cat detail act = do
  t0 <- nowMicros
  res <- act
  t1 <- nowMicros
  recordSpanUs tr name cat t0 t1 detail
  pure res

export
tracePure : HasIO io => TimeTracer -> String -> String -> List (String, String) -> (() -> a) -> io a
tracePure TracerOff _ _ _ f = pure (f ())
tracePure tr@(TracerOn _ _ _) name cat detail f = do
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

joinFast : String -> List String -> String
joinFast _ [] = ""
joinFast _ [x] = x
joinFast sep (x :: xs) = fastConcat (x :: go xs)
  where
    go : List String -> List String
    go [] = []
    go (y :: ys) = sep :: y :: go ys

renderArgs : List (String, String) -> String
renderArgs [] = ""
renderArgs kvs =
  ",\"args\":{" ++ joinFast "," (map (\(k, v) => "\"" ++ escapeJson k ++ "\":\"" ++ escapeJson v ++ "\"") kvs) ++ "}"

renderSpan : TraceSpan -> String
renderSpan sp =
  "{\"name\":\"" ++ escapeJson sp.name
  ++ "\",\"cat\":\"" ++ escapeJson sp.cat
  ++ "\",\"ph\":\"X\",\"ts\":" ++ show sp.startUs
  ++ ",\"dur\":" ++ show sp.durUs
  ++ ",\"pid\":1,\"tid\":1"
  ++ renderArgs sp.detail ++ "}"

public export
renderChromeTrace : List TraceSpan -> String
renderChromeTrace spans =
  "{\"traceEvents\":[\n" ++ joinFast ",\n" (map renderSpan spans) ++ "\n]}\n"

formatMs : Integer -> String
formatMs us =
  let whole = div us 1000
      tenths = div (mod us 1000) 100
  in show whole ++ "." ++ show tenths ++ " ms"

formatPct : Integer -> Integer -> String
formatPct _ 0 = "0.0%"
formatPct dur totalUs =
  let permille = div (dur * 1000) totalUs
  in show (div permille 10) ++ "." ++ show (mod permille 10) ++ "%"

formatDetail : List (String, String) -> String
formatDetail [] = ""
formatDetail kvs = " [" ++ joinFast ", " (map (\(k, v) => k ++ "=" ++ v) kvs) ++ "]"

export
finishTracer : HasIO io => TimeTracer -> io ()
finishTracer TracerOff = pure ()
finishTracer (TracerOn path originUs ref) = do
  tEnd <- nowMicros
  revSpans <- readIORef ref
  let totalUs = if tEnd >= originUs then tEnd - originUs else 0
      ordered = reverse revSpans
      allSpans = MkTraceSpan "total" "compiler" 0 totalUs [] :: ordered
      json = renderChromeTrace allSpans
  res <- writeFile path json
  case res of
    Left err =>
      ignore (fPutStrLn stderr ("idris-llvm: warning: cannot write time-trace '" ++ path ++ "': " ++ show err))
    Right () => do
      ignore (fPutStrLn stderr ("time-trace: " ++ path ++ " (total " ++ formatMs totalUs ++ ", " ++ show (length ordered) ++ " spans)"))
      for_ ordered $ \sp =>
        ignore (fPutStrLn stderr ("  " ++ sp.name ++ ": " ++ formatMs sp.durUs
                                  ++ " (" ++ formatPct sp.durUs totalUs ++ ")" ++ formatDetail sp.detail))
