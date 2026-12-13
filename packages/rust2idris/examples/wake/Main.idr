-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Rust.Timers
import System

%default total

finish : (1 step : Step s k a) -> LinearAction (Receipt s k a)
finish (Pending task) = bindAction (liftAction (putStrLn "pending")) (\() => await task)
finish (Ready task) = join task

stop : (1 step : Step s k a) -> LinearAction (Receipt s k a)
stop (Pending task) = bindAction (requestCancel task) join
stop (Ready task) = join task

main : IO ()
main = do
  True <- verifyLoadedContract | False => die "contract mismatch"
  Completed n <- withDeferValue (-7) (\t => bindAction (poll t) finish)
    | _ => die "defer failed"
  printLn n
  Completed (Right value) <- delayValue 1000000 42
    | _ => die "timer failed"
  printLn value
  Cancelled <- withDelayValue 60000000000 9 (\t => bindAction (poll t) stop)
    | _ => die "timer was not cancelled"
  putStrLn "cancelled"
