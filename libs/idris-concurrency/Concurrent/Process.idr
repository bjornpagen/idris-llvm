-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Process

import Data.String

%default total

||| Explicit caller-requested positive tool-process count; never from capacity.
export
data ProcessRequest : Type where
  RequestBudget : (extra : Nat) -> ProcessRequest

public export
requestedProcesses : ProcessRequest -> Nat
requestedProcesses (RequestBudget n) = S n

||| Why a tool budget was not granted. The host reports a negative error code.
public export
data BudgetError
  = EmptyCount | MalformedCount String | ZeroCount | CountTooLarge String
  | NoCapacity Int | OverCapacity Nat Nat

export
Show BudgetError where
  show EmptyCount = "empty tool process count"
  show (MalformedCount raw) = "malformed tool process count: " ++ raw
  show ZeroCount = "explicit positive tool process count required (got 0)"
  show (CountTooLarge digits) = "tool process count exceeds u32 (" ++ digits ++ ")"
  show (NoCapacity code) = "host CPU capacity unavailable (" ++ show code ++ ")"
  show (OverCapacity want available) = "requested " ++ show want ++ " exceeds available capacity " ++ show available

export
parseProcessRequest : String -> Either BudgetError ProcessRequest
parseProcessRequest raw = do
  let digits = dropWhile (== '0') (unpack raw)
  unless (all isDigit digits) (Left (MalformedCount raw))
  S n <- pure (the Nat (cast (pack (take 11 digits)))) | Z => Left (if raw == "" then EmptyCount else ZeroCount)
  if n >= 4294967295 then Left (CountTooLarge (pack digits)) else Right (RequestBudget n)

||| Admitted tool-process budget; private constructor prevents placeholders.
export
data ProcessBudget : Type where
  AdmittedBudget : (extra : Nat) -> ProcessBudget

public export
budgetProcesses : ProcessBudget -> Nat
budgetProcesses (AdmittedBudget n) = S n

public export
data Capture = Together | SaveStderr String | SaveStdout String

public export
record Invocation where
  constructor Invoke
  args : List String
  capture : Capture

public export
record ParallelJob where
  constructor MkParallelJob
  jobLabel, errLog : String
  hashPath : Maybe String
  first : Invocation
  rest : List Invocation

public export
data Fingerprints = NoFingerprints | FromSeed String (List String)

%foreign "idris-llvm:idris_rt_io_grant"
         "scheme,chez:(lambda () ((foreign-procedure \"idris_rt_io_grant\" () integer-64)))"
prim__grant : PrimIO Int

%foreign "idris-llvm:idris_rt_io_jobs"
         """
         scheme,chez:(lambda (s)
           (let* ((b (string->utf8 s))
                  (run (foreign-procedure __collect_safe "idris_rt_chez_jobs" (u8* uptr) void*))
                  (p (dynamic-wind (lambda () (lock-object b))
                       (lambda () (run b (bytevector-length b)))
                       (lambda () (unlock-object b)))))
             (if (= p 0) "!cannot attach process supervisor"
                 (dynamic-wind (lambda () #f)
                   (lambda ()
                     (let* ((n (foreign-ref 'uptr p 0)) (v (make-bytevector n)))
                       ((foreign-procedure "memcpy" (u8* void* uptr) void*) v (+ p 8) n)
                       (utf8->string v)))
                   (lambda () ((foreign-procedure "idris_rt_release" (void*) void) p))))))
         """
prim__jobs : String -> PrimIO String

export
checkBudget : (available : Int) -> ProcessRequest -> Either BudgetError Nat
checkBudget available req =
  let want = requestedProcesses req in
  if available <= 0 then Left (NoCapacity available)
  else if want <= cast available then Right want
  else Left (OverCapacity want (cast available))

||| Measured host capacity may refuse a request. It never selects a width.
export
admitProcessBudget : ProcessRequest -> IO (Either BudgetError ProcessBudget)
admitProcessBudget req@(RequestBudget extra) = do
  available <- primIO prim__grant
  pure (AdmittedBudget extra <$ checkBudget available req)

||| What the supervisor wrote about a step that failed. It names the step, its
||| exit status and its output, and only a dispatched step can make one.
export
data ToolFailure : Type where
  Reported : String -> ToolFailure

export
Show ToolFailure where
  show (Reported text) = text

field : String -> String
field s = show (length s) ++ ":" ++ s

batch : (a -> String) -> List a -> String
batch encode xs = show (length xs) ++ ":" ++ concatMap encode xs

dispatch : String -> IO (Either ToolFailure String)
dispatch req = do
  result <- primIO (prim__jobs req)
  let body = substr 1 (length result) result
  pure $ if isPrefixOf "+" result then Right body else Left (Reported (trim body))

export
runCommand : String -> (stdin : String) -> List String -> IO (Either ToolFailure String)
runCommand label input args =
  dispatch ("C" ++ field label ++ field input ++ batch field args)

export
runJobs : ProcessBudget -> Fingerprints -> List ParallelJob -> IO (Either ToolFailure (List String))
runJobs _ _ [] = pure (Right [])
runJobs budget hashes jobs = do
  output <- dispatch req
  pure (map (lines . trim) output)
  where
    envStr : Fingerprints -> String
    envStr NoFingerprints = field ""
    envStr (FromSeed seed inputs) = field seed ++ batch field inputs
    step : Invocation -> String
    step (Invoke args dest) =
      let (out, err) = case dest of
            Together => ("", "")
            SaveStderr path => ("", path)
            SaveStdout path => (path, "")
      in field out ++ field err ++ batch field args
    encodeJob : ParallelJob -> String
    encodeJob j = field j.jobLabel ++ field j.errLog ++ field (maybe "" id j.hashPath) ++
                  batch step (j.first :: j.rest)
    req : String
    req = "B" ++ show (budgetProcesses budget) ++ ":" ++ field ""
          ++ envStr hashes ++ batch encodeJob jobs
