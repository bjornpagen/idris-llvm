-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Stream

import public Concurrent.Permit

%default total

||| The sole continuation travels with the next item. Terminal states
||| consume the source and restore demand immediately.
public export
data Next : Type -> Type -> Type -> Type where
  End : Next st e a
  Refused : e -> Next st e a
  Yield : (1 value : a) -> (1 state : st) -> Next st e a

export
data Item : (0 epoch : Type) -> Type -> Type where
  Held : (1 unit : Permit epoch) -> (1 value : a) -> Item epoch a

public export
data Receive : (0 epoch : Type) -> (0 free : Nat) -> Type -> Type -> Type -> Type where
  Finished : (1 demand : Window epoch (S n)) -> Receive epoch n st e a
  Failed : e -> (1 demand : Window epoch (S n)) -> Receive epoch n st e a
  Received : (1 item : Item epoch a) -> (1 state : st) -> (1 demand : Window epoch n) ->
             Receive epoch n st e a

export
pull : (1 demand : Window epoch (S n)) -> (1 source : st) ->
       (1 read : (1 state : st) -> Next st e a) -> Receive epoch n st e a
pull demand source read =
  case read source of
    End => Finished demand
    Refused err => Failed err demand
    Yield value state =>
      let unit # free = Permit.take demand in Received (Held unit value) state free

export
consume : (1 item : Item epoch a) -> (1 demand : Window epoch n) ->
          (1 use : (1 value : a) -> b) -> LPair b (Window epoch (S n))
consume (Held unit value) demand use = use value # putBack unit demand
