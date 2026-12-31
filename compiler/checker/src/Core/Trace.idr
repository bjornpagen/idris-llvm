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
  tid     : Nat
  startUs : Integer
  durUs   : Integer
  detail  : List (String, String)

||| Monotonic counts from the checker, shared across module resets.
public export
record WorkDone where
  constructor MkWorkDone
  searches, coverageTrees, typeDecodes, definitionRuns, constraintJoinWork : Nat
  spineTraversals, allocations : Nat
  worldFreezeDecodes, modulesElaborated, modulesReusedMem, modulesReusedDisk : Nat
  deniedReuse, maxReadyWidth : Nat

public export
zeroWorkDone : WorkDone
zeroWorkDone = MkWorkDone 0 0 0 0 0 0 0 0 0 0 0 0 0

-- The counts of the work done since an earlier reading, as a trace shows them.
export
workSince : (before, after : WorkDone) -> List (String, String)
workSince before after = map (\(name, count) => (name, show (minus (count after) (count before))))
  [ ("searches", searches), ("coverageTrees", coverageTrees), ("typeDecodes", typeDecodes)
  , ("definitionRuns", definitionRuns), ("constraintJoinWork", constraintJoinWork)
  , ("spineTraversals", spineTraversals), ("allocations", allocations)
  , ("worldFreezeDecodes", worldFreezeDecodes), ("modulesElaborated", modulesElaborated)
  , ("modulesReusedMem", modulesReusedMem), ("modulesReusedDisk", modulesReusedDisk)
  , ("deniedReuse", deniedReuse) ]

public export
record ActiveTrace where
  constructor Recording
  destination : String
  originUs : Integer
  startedUs : Integer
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
recordSpanTidUs : HasIO io => ActiveTrace -> Nat -> String -> String -> Integer -> Integer -> List (String, String) -> io ()
recordSpanTidUs (Recording _ originUs _ ref _) tid name cat t0 t1 detail =
  let s = if t0 >= originUs then t0 - originUs else 0
      d = if t1 >= t0 then t1 - t0 else 0
  in modifyIORef ref (MkTraceSpan name cat tid s d detail ::)

export
recordSpanUs : HasIO io => ActiveTrace -> String -> String -> Integer -> Integer -> List (String, String) -> io ()
recordSpanUs tr = recordSpanTidUs tr 1

export
%inline
traceLazyIO : HasIO io => TimeTracer -> String -> String -> Lazy (List (String, String)) -> io a -> io a
traceLazyIO TracerOff _ _ _ act = act
traceLazyIO (TracerOn tr) name cat detail act = do
  t0 <- nowMicros
  res <- act
  t1 <- nowMicros
  recordSpanUs tr name cat t0 t1 detail
  pure res

export
%inline
traceLazyPure : HasIO io => TimeTracer -> String -> String -> Lazy (List (String, String)) -> (() -> a) -> io a
traceLazyPure TracerOff _ _ _ f = pure (f ())
traceLazyPure (TracerOn tr) name cat detail f = do
  t0 <- nowMicros
  let res = f ()
  t1 <- nowMicros
  recordSpanUs tr name cat t0 t1 detail
  pure res
