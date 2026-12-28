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

||| Monotonic counts from the checker, shared across module resets.
public export
record WorkDone where
  constructor MkWorkDone
  searches, coverageTrees, typeDecodes, definitionRuns, constraintJoinWork : Nat

public export
record ActiveTrace where
  constructor Recording
  destination : String
  originUs : Integer
  intervals : IORef (List TraceSpan)
  counters : IORef WorkDone

||| Active or disabled compiler trace sink. Making the disabled state a bare
||| constructor avoids checking a nullable path or allocating clock state.
public export
data TimeTracer
  = TracerOff
  | TracerOn ActiveTrace

export
nowMicros : HasIO io => io Integer
nowMicros = do
  t <- liftIO (clockTime Monotonic)
  pure (seconds t * 1000000 + div (nanoseconds t) 1000)

export
recordSpanUs : HasIO io => ActiveTrace -> String -> String -> Integer -> Integer -> List (String, String) -> io ()
recordSpanUs (Recording _ originUs ref _) name cat t0 t1 detail =
  let s = if t0 >= originUs then t0 - originUs else 0
      d = if t1 >= t0 then t1 - t0 else 0
  in modifyIORef ref (MkTraceSpan name cat s d detail ::)
