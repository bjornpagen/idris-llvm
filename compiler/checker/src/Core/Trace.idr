-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| One monotonic timeline per invocation across the checker and backend.
module Core.Trace

import Data.IORef
import System.Clock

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
recordSpanUs : HasIO io => TimeTracer -> String -> String -> Integer -> Integer -> List (String, String) -> io ()
recordSpanUs TracerOff _ _ _ _ _ = pure ()
recordSpanUs (TracerOn _ originUs ref) name cat t0 t1 detail =
  let s = if t0 >= originUs then t0 - originUs else 0
      d = if t1 >= t0 then t1 - t0 else 0
  in modifyIORef ref (MkTraceSpan name cat s d detail ::)
