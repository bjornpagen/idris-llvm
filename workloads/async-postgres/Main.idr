-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Rust.Portal
import System

%default total

Result : Type
Result = Either Int32 Int64

consume : Nat -> Int64 -> (1 portal : Portal s) -> LinearAction (Closed s Result)
consume Z expected portal = bindAction (commit portal) $ \answer =>
  case answer of
    End receipt => finish receipt (Left (-10))
    More result rest => closePortal rest (map (const (expected - 1)) result)
consume (S left) expected portal =
  bindAction (readRow portal 2000000000) $ \answer =>
    case answer of
      End receipt => finish receipt (Left (-10))
      More (Left err) rest => closePortal rest (Left err)
      More (Right value) rest =>
        if value == expected
           then consume left (expected + 1) rest
           else closePortal rest (Left (-11))

once : Bits64 -> (1 portal : Portal s) -> LinearAction (Closed s Result)
once nanos portal = bindAction (readRow portal nanos) $ \answer =>
  case answer of
    More result rest => closePortal rest result
    End receipt => finish receipt (Left (-10))

stop : (1 portal : Portal s) -> LinearAction (Closed s Result)
stop portal =
  bindAction (withReadRow portal 2000000000 $ \task =>
    bindAction (poll task) $ \step =>
      case step of
        Pending waiting => bindAction (requestCancel waiting) join
        Ready ready => join ready) $ \answer =>
          case answer of
            More result rest => closePortal rest result
            End receipt => finish receipt (Left (-10))

quiescent : IO ()
quiescent = do
  0 <- live | _ => die "unretired session or execution credit"
  pure ()

main : IO ()
main = do
  [_, path] <- getArgs | _ => die "pass a private PostgreSQL Unix socket path"
  True <- verifyLoadedContract | False => die "provider mismatch"
  Completed (Right (Right 128)) <- openPortal path 128 0.0 (consume 128 1)
    | Completed (Left e) => die ("open failed " ++ show e)
    | Completed (Right (Left e)) => die ("query failed " ++ show e)
    | _ => die "transaction failed"
  quiescent
  putStrLn "128 ordered int8 rows, committed and idle"
  Completed (Right (Left (-4))) <- openPortal path 1 0.25 (once 1000000)
    | _ => die "deadline failed"
  quiescent
  Cancelled <- openPortal path 1 0.25 stop | _ => die "cancel failed"
  quiescent
  putStrLn "deadline and cancellation drained locally, remote outcome unknown"
  Completed (Right (Right 1)) <- openPortal path 2 0.0 (once 2000000000)
    | _ => die "early close failed"
  quiescent
  Completed (Left _) <- openPortal (path ++ ".missing") 1 0.0 stop
    | _ => die "missing socket was accepted"
  quiescent
  putStrLn "early close and missing socket drained"
