-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Context.Log

import public Core.Context
import Core.Options
import Core.Trace

import Data.String

import System.Clock

%default total

-- if this function is called, then logging must be enabled.
%inline
export
logString : String -> Nat -> String -> Core ()
logString "" n msg = coreLift $ putStrLn
    $ "LOG " ++ show n ++ ": " ++ msg
logString str n msg = coreLift $ putStrLn
    $ "LOG " ++ str ++ ":" ++ show n ++ ": " ++ msg

export
isLogEnabled : {auto c : Ref Ctxt Defs} -> Core Bool
isLogEnabled = do
    opts <- getSession
    pure (logEnabled opts)

unverifiedLogging : {auto c : Ref Ctxt Defs} ->
                    String -> Nat -> Core Bool
unverifiedLogging str Z = pure True
unverifiedLogging str n = do
    opts <- getSession
    pure $ logEnabled opts && keepLog (mkUnverifiedLogLevel str n) (logLevel opts)

%inline
export
logging : {auto c : Ref Ctxt Defs} ->
          LogTopic -> Nat -> Core Bool
logging s n = unverifiedLogging s.topic n

export
logTermSlow : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              LogTopic -> Nat -> Lazy String -> Term vars -> Core ()
logTermSlow s n msg tm
    = when !(logging s n)
        $ do tm' <- toFullNames tm
             logString s.topic n $ msg ++ ": " ++ show tm'

||| Log message with a term, translating back to human readable names first.
%inline
export
logTerm : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          LogTopic -> Nat -> Lazy String -> Term vars -> Core ()
logTerm s Z msg tm = logTermSlow s Z msg tm
logTerm s n msg tm
    = do True <- isLogEnabled | False => pure ()
         logTermSlow s n msg tm

export
logSlow : {auto c : Ref Ctxt Defs} ->
          LogTopic -> Nat -> Lazy String -> Core ()
logSlow s n msg
    = when !(logging s n)
        $ logString s.topic n msg

||| Log a message with the given log level. Use increasingly
||| high log level numbers for more granular logging.
|||
||| If you want to use some `Core` computation to produce a message string, use `logC`.
||| I.e. instead of `log "topic" 10 "message \{show !(toFullNames fn)}"` use
||| `logC "topic" 10 $ do pure ""message \{show !(toFullNames fn)}""`.
||| This will enfore that additional computation happends only when needed.
||| `do` before `pure` in this case ensures the correct bounds.
%inline
export
log : {auto c : Ref Ctxt Defs} ->
      LogTopic -> Nat -> Lazy String -> Core ()
log s Z msg = logString s.topic Z msg
log s n msg
    = do True <- isLogEnabled | False => pure ()
         logSlow s n msg

export
unverifiedLogC : {auto c : Ref Ctxt Defs} ->
                 String -> Nat -> Core String -> Core ()
unverifiedLogC str n cmsg
    = when !(unverifiedLogging str n)
        $ do msg <- cmsg
             logString str n msg

%inline
export
logC : {auto c : Ref Ctxt Defs} ->
       LogTopic -> Nat -> Core String -> Core ()
logC s Z cmsg = unverifiedLogC s.topic Z cmsg
logC s n cmsg
    = do True <- isLogEnabled | False => pure ()
         unverifiedLogC s.topic n cmsg

nano : Integer
nano = 1000000000

micro : Integer
micro = 1000000

-- A time in nanoseconds, shown in seconds to the millisecond. Both
-- divisors are the constants above, so no division meets zero.
showSeconds : Integer -> String
showSeconds time
    = show (time `div` nano) ++ "." ++
      addZeros (unpack (show ((time `mod` nano) `div` micro))) ++ "s"
  where
    addZeros : List Char -> String
    addZeros [] = "000"
    addZeros [x] = "00" ++ cast x
    addZeros [x,y] = "0" ++ cast x ++ cast y
    addZeros str = pack str

timed : Maybe Nat -> Nat -> Lazy String -> Core a -> Core a
timed limit lvl str act
    = do let True = maybe False (lvl <=) limit
           | False => act
         clock <- coreLift (clockTime Process)
         let t = seconds clock * nano + nanoseconds clock
         res <- act
         clock <- coreLift (clockTime Process)
         let t' = seconds clock * nano + nanoseconds clock
         let time = t' - t
         coreLift $ do
           let header = "TIMING " ++ replicate lvl '+' ++ ifThenElse (0 < lvl) " " ""
           putStrLn $ header ++ str ++ ": " ++ showSeconds time
         pure res

-- Retain just the session tally across a context reset. Close every span,
-- including a failing one, before propagating its result.
measure : ActiveTrace -> String -> String ->
          (Integer -> Bool -> Core (Maybe (List (String, String)))) -> Core a -> Core a
measure tracer name category finish act = do
  before <- coreLift (readIORef tracer.counters)
  start <- coreLift nowMicros
  result <- breakpointCore act
  end <- coreLift nowMicros
  let failed = case result of
                 Left _ => True
                 Right _ => False
  whenJust !(finish (end - start) failed) $ \details => do
    after <- coreLift (readIORef tracer.counters)
    let optCounter : String -> Nat -> List (String, String)
        optCounter k n = if n > 0 then [(k, show n)] else []
        extra = optCounter "worldFreezeDecodes" (minus after.worldFreezeDecodes before.worldFreezeDecodes)
             ++ optCounter "modulesElaborated" (minus after.modulesElaborated before.modulesElaborated)
             ++ optCounter "modulesReusedMem" (minus after.modulesReusedMem before.modulesReusedMem)
             ++ optCounter "modulesReusedDisk" (minus after.modulesReusedDisk before.modulesReusedDisk)
             ++ optCounter "deniedReuse" (minus after.deniedReuse before.deniedReuse)
             ++ optCounter "fencedStale" (minus after.fencedStale before.fencedStale)
             ++ optCounter "maxReadyWidth" (if after.maxReadyWidth > before.maxReadyWidth then after.maxReadyWidth else 0)
    coreLift $ recordSpanUs tracer name category start end $
      [ ("searches", show (minus after.searches before.searches))
      , ("coverageTrees", show (minus after.coverageTrees before.coverageTrees))
      , ("typeDecodes", show (minus after.typeDecodes before.typeDecodes))
      , ("definitionRuns", show (minus after.definitionRuns before.definitionRuns))
      , ("constraintJoinWork", show (minus after.constraintJoinWork before.constraintJoinWork))
      , ("spineTraversals", show (minus after.spineTraversals before.spineTraversals))
      , ("allocations", show (minus after.allocations before.allocations))
      ] ++ extra ++ (if failed then [("outcome", "throw")] else []) ++ details
  either throw pure result

-- An action that outlives the checker needs only the session's trace.
export
traceSession : TimeTracer -> String -> String -> List (String, String) -> Core a -> Core a
traceSession TracerOff _ _ _ act = act
traceSession (TracerOn tracer) name category details act =
  measure tracer name category (\_, _ => pure (Just details)) act

export
traceCore : {auto c : Ref Ctxt Defs} ->
            (name : String) -> (category : String) -> (details : List (String, String)) ->
            Core a -> Core a
traceCore name category details act =
  traceSession (gamma !(get Ctxt)).sessionTrace name category details act

detailMinUs : Integer
detailMinUs = 2000

||| Each module owns a single accumulator, including its nested declarations.
export
traceModule : {auto c : Ref Ctxt Defs} -> List (String, String) -> Core a -> Core a
traceModule details act = do
  defs <- get Ctxt
  let opts = defs.options.session
  case defs.gamma.sessionTrace of
    TracerOff => act
    TracerOn tracer => do
      totals <- the (Core TraceDetails) (coreLift (newIORef (0, [])))
      updateSession { traceDetails := Just (tracer, totals) }
      measure tracer "checker.process" "checker" (\_, _ => do
        updateSession { traceDetails := opts.traceDetails }
        (_, small) <- coreLift (readIORef totals)
        pure (Just (("detailMinUs", show detailMinUs) :: (details ++ concatMap summary small)))) act
  where
    summary : (String, Nat, Integer) -> List (String, String)
    summary (name, count, us) =
      [(name ++ ".omittedCount", show count), (name ++ ".omittedSelfUs", show us)]

-- On return, nested intervals have already charged their own time. Replace
-- their contribution by the enclosing duration, so each microsecond belongs
-- to exactly one detail whether the leaf or its parent is displayed.
detail : ActiveTrace -> TraceDetails ->
         String -> Lazy String -> Core a -> Core a
detail tracer totals name site act = do
  base <- fst <$> coreLift (readIORef totals)
  measure tracer name "checker" (\elapsed, failed => do
    (charged, small) <- coreLift (readIORef totals)
    let own = elapsed - (charged - base)
        keep = failed || elapsed >= detailMinUs
    coreLift (writeIORef totals (base + elapsed, if keep then small else recordSmall own small))
    pure (if keep then Just [("site", force site), ("selfUs", show own)] else Nothing)) act
  where
    recordSmall : Integer -> List (String, Nat, Integer) -> List (String, Nat, Integer)
    recordSmall us [] = [(name, 1, us)]
    recordSmall us (x@(k, n, t) :: xs) =
      if k == name then (k, S n, t + us) :: xs else x :: recordSmall us xs

||| Choose the uninstrumented traversal once for the entire batch.
export
traceEach : {auto c : Ref Ctxt Defs} -> String -> (a -> String) ->
            (a -> Core b) -> List a -> Core (List b)
traceEach name label run xs = do
  defs <- get Ctxt
  let Just (tracer, totals) = defs.options.session.traceDetails | Nothing => traverse run xs
  traverse (\x => detail tracer totals name (label x) (run x)) xs

export
logTime : {auto c : Ref Ctxt Defs} ->
          String -> Nat -> Lazy String -> Core a -> Core a
logTime name lvl label act = do
  defs <- get Ctxt
  let opts = defs.options.session
      run = timed opts.logTimings lvl label act
  case opts.traceDetails of
    Nothing => run
    Just (tracer, totals) => detail tracer totals name label run

export
logPhase : {auto c : Ref Ctxt Defs} ->
           String -> Nat -> Lazy String -> Core a -> Core a
logPhase name lvl label act = traceCore name "checker" [] $ do
  opts <- getSession
  timed opts.logTimings lvl label act
