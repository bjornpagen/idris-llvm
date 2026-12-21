-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Process

import Data.String
import Data.Maybe

%default total

||| Explicit caller-requested positive tool-process count; never from capacity.
export
data ProcessRequest : Type where
  RequestBudget : (extra : Nat) -> ProcessRequest

public export
requestedProcesses : ProcessRequest -> Nat
requestedProcesses (RequestBudget n) = S n

export
requestProcesses : Nat -> Either String ProcessRequest
requestProcesses Z = Left "explicit positive tool process count required (got 0)"
requestProcesses (S n) =
  if S n > 4294967295 then Left ("tool process count exceeds u32 (" ++ show (S n) ++ ")")
  else Right (RequestBudget n)

export
parseProcessRequest : String -> Either String ProcessRequest
parseProcessRequest raw = case unpack raw of
  [] => Left "empty tool process count"
  cs => if all (\c => c >= '0' && c <= '9') cs
          then maybe (Left ("malformed tool process count: " ++ raw)) requestProcesses (parsePositive {a = Nat} raw)
          else Left ("malformed tool process count: " ++ raw)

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

||| Host capacity measurement only; may refuse a request, never select width.
export
availableCapacity : IO (Either String Nat)
availableCapacity = do
  n <- primIO prim__grant
  pure $ if n > 0 then Right (cast n) else Left ("host CPU capacity unavailable (" ++ show n ++ ")")

export
checkBudget : (available : Nat) -> ProcessRequest -> Either String Nat
checkBudget Z _ = Left "host CPU capacity unavailable (0)"
checkBudget avail req =
  let want = requestedProcesses req in
  if want <= avail then Right want
  else Left ("requested " ++ show want ++ " exceeds available capacity " ++ show avail)

||| Refuse absent authority before querying host capacity or issuing jobs.
export
admitProcessBudget : Maybe ProcessRequest -> IO (Either String ProcessBudget)
admitProcessBudget Nothing = pure (Left "missing tool process budget request")
admitProcessBudget (Just req@(RequestBudget extra)) = do
  Right avail <- availableCapacity | Left err => pure (Left err)
  pure (AdmittedBudget extra <$ checkBudget avail req)

field : String -> String
field s = show (length s) ++ ":" ++ s

batch : (a -> String) -> List a -> String
batch encode xs = show (length xs) ++ ":" ++ concatMap encode xs

dispatch : String -> IO (Either String String)
dispatch req = do
  result <- primIO (prim__jobs req)
  let body = substr 1 (length result) result
  pure $ if isPrefixOf "+" result then Right body else Left (trim body)

export
runCommand : String -> Maybe String -> List String -> IO (Either String String)
runCommand label input args =
  dispatch ("C" ++ field label ++ field (fromMaybe "" input) ++ batch field args)

export
runJobs : ProcessBudget -> Maybe Nat -> Fingerprints -> List ParallelJob -> IO (Either String (List String))
runJobs _ _ _ [] = pure (Right [])
runJobs budget timeout hashes jobs = do
  Right output <- dispatch req | Left err => pure (Left err)
  pure (Right (lines (trim output)))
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
    encodeJob j = field j.jobLabel ++ field j.errLog ++ field (fromMaybe "" j.hashPath) ++
                  batch step (j.first :: j.rest)
    req : String
    req = "B" ++ show (budgetProcesses budget) ++ ":" ++ field (maybe "" show timeout)
          ++ envStr hashes ++ batch encodeJob jobs
