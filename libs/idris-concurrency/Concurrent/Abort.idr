-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Abort

import Concurrent.Gate

%default total

public export
data Verdict = Success | Failure | Cancelled

public export
data Outcome : (0 verdict : Verdict) -> Type -> Type -> Type where
  Completed : a -> Outcome Success e a
  Failed : e -> Outcome Failure e a
  Aborted : Outcome Cancelled e a

||| A subscription can be copied. Only the matching active task can
||| honor a request. It grants no join or release right.
export
data Abort : (0 scope : Type) -> (0 generation : Nat) -> Type where
  Requested : Abort scope generation

export
subscribe : (1 ticket : Ticket scope key) -> Res (Abort scope key) (\_ => Ticket scope key)
subscribe ticket = Requested # ticket
