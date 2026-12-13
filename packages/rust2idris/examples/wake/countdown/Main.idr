-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Rust.Countdown
import System

%default total

takeSum : Nat -> Bits64 -> (1 cursor : Cursor s) -> LinearAction (Closed s Bits64)
takeSum Z acc cursor = closeCursor cursor acc
takeSum (S n) acc cursor = bindAction (nextItem cursor) $ \step =>
  case step of
    More item rest => takeSum n (acc + item) rest
    End done => finish done acc

stop : (1 cursor : Cursor s) -> LinearAction (Closed s ())
stop cursor = bindAction (withPause cursor $ \task => bindAction (poll task) $ \step =>
  case step of
    Pending live => bindAction (requestCancel live) join
    Ready ready => join ready) $ \result =>
      case result of
        More _ rest => closeCursor rest ()
        End done => finish done ()

main : IO ()
main = do
  True <- verifyLoadedContract | False => die "contract mismatch"
  Completed all <- countdown 10 0 (takeSum 11 0) | _ => die "stream failed"
  Completed some <- countdown 11 0 (takeSum 2 0) | _ => die "early close failed"
  Cancelled <- countdown 8 60000000000 stop | _ => die "pause did not cancel"
  printLn (all, some)
