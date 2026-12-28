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

export
logTime : {auto c : Ref Ctxt Defs} ->
          Nat -> Lazy String -> Core a -> Core a
logTime lvl str act
    = do opts <- getSession
         let True = maybe False (lvl <=) (logTimings opts)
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

-- Retain just the session tally across the action. A context reset replaces
-- the definitions but preserves that cell, including work done before a throw.
export
traceCore : {auto c : Ref Ctxt Defs} ->
            (name : String) -> (category : String) -> (details : List (String, String)) ->
            Core a -> Core a
traceCore name category details act = do
  defs <- get Ctxt
  case defs.options.session.sessionTracer of
    TracerOff => act
    tracer => measure tracer defs.gamma.workDone
  where
    measure : TimeTracer -> Ref Tally WorkDone -> Core a
    measure tracer tally = do
      before <- get Tally @{tally}
      start <- coreLift nowMicros
      result <- breakpointCore act
      end <- coreLift nowMicros
      after <- get Tally @{tally}
      let outcome = case result of
                      Left _ => [("outcome", "throw")]
                      Right _ => []
      coreLift $ recordSpanUs tracer name category start end $
        [ ("searches", show (minus after.searches before.searches))
        , ("coverageTrees", show (minus after.coverageTrees before.coverageTrees))
        , ("typeDecodes", show (minus after.typeDecodes before.typeDecodes))
        , ("definitionRuns", show (minus after.definitionRuns before.definitionRuns))
        , ("constraintJoinWork", show (minus after.constraintJoinWork before.constraintJoinWork))
        ] ++ outcome ++ details
      either throw pure result

-- Only module phases enter the trace. Declaration-level logTime calls still
-- obey the standalone checker's CPU timing level.
export
logPhase : {auto c : Ref Ctxt Defs} ->
           String -> Nat -> Lazy String -> Core a -> Core a
logPhase name lvl label act = traceCore name "checker" [] (logTime lvl label act)
