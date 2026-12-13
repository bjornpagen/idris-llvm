-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Process

import Data.String
import Data.Maybe

%default total

||| A batch lends at most its grant to independent child processes. A chain
||| retains its place until every command in the chain has completed.
public export
data CpuGrant = PrimaryPlus Nat

public export
processors : CpuGrant -> Nat
processors (PrimaryPlus n) = S n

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
  jobLabel : String
  errLog : String
  hashPath : Maybe String
  first : Invocation
  rest : List Invocation

public export
data Fingerprints = NoFingerprints | FromSeed String (List String)

%foreign "idris-llvm:idris_rt_io_grant"
         "scheme,chez:(lambda () ((foreign-procedure \"idris_rt_io_grant\" () integer-64)))"
prim__grant : PrimIO Int

-- Borrow only a pinned UTF-8 bytevector while Chez can collect. The result
-- is independent of the moving heap until the copy releases it.
%foreign "idris-llvm:idris_rt_io_jobs"
         """
         scheme,chez:(lambda (s)
           (let* ((b (string->utf8 s))
                  (run (foreign-procedure __collect_safe "idris_rt_chez_jobs" (u8* uptr) void*))
                  (p (dynamic-wind
                       (lambda () (lock-object b))
                       (lambda () (run b (bytevector-length b)))
                       (lambda () (unlock-object b)))))
             (if (= p 0)
                 "!cannot attach process supervisor"
                 (dynamic-wind
                   (lambda () #f)
                   (lambda ()
                     (let* ((n (foreign-ref 'uptr p 0)) (v (make-bytevector n)))
                       ((foreign-procedure "memcpy" (u8* void* uptr) void*) v (+ p 8) n)
                       (utf8->string v)))
                   (lambda () ((foreign-procedure "idris_rt_release" (void*) void) p))))))
         """
prim__jobs : String -> PrimIO String

export
discoverGrant : IO (Either String CpuGrant)
discoverGrant = do
  n <- primIO prim__grant
  pure $ case the Nat (cast n) of
    S k => Right (PrimaryPlus k)
    Z => Left ("CPU admission refused (" ++ show n ++ ")")

-- Field lengths count Unicode scalars. No shell parses the argument list.
field : String -> String
field s = show (length s) ++ ":" ++ s

batch : (a -> String) -> List a -> String
batch encode xs = show (length xs) ++ ":" ++ concatMap encode xs

dispatch : String -> IO (Either String String)
dispatch request = do
  result <- primIO (prim__jobs request)
  let body = substr 1 (length result) result
  pure $ if isPrefixOf "+" result then Right body else Left (trim body)

||| Capture both streams verbatim. Input defaults to the null device.
export
runCommand : String -> Maybe String -> List String -> IO (Either String String)
runCommand label input args =
  dispatch ("C" ++ field label ++ field (fromMaybe "" input) ++ batch field args)

request : CpuGrant -> Maybe Nat -> Fingerprints -> List ParallelJob -> String
request grant timeout hashes jobs =
  "B" ++ show (processors grant) ++ ":" ++ field (maybe "" show timeout)
      ++ environment hashes ++ batch encodeJob jobs
  where
    environment : Fingerprints -> String
    environment NoFingerprints = field ""
    environment (FromSeed seed inputs) = field seed ++ batch field inputs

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

||| A deadline in milliseconds cancels the batch, terminates the active
||| process groups and consumes each child before reporting failure.
||| Other failures leave independent chains runnable. Diagnostics and
||| fingerprints arrive in submission order.
export
runJobs : CpuGrant -> Maybe Nat -> Fingerprints -> List ParallelJob -> IO (Either String (List String))
runJobs _ _ _ [] = pure (Right [])
runJobs grant timeout hashes jobs = do
  Right output <- dispatch (request grant timeout hashes jobs)
    | Left err => pure (Left err)
  pure (Right (lines (trim output)))
