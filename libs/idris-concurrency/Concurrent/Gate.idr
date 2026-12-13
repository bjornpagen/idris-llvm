-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Gate

import Data.Nat

%default total

||| Remove exactly this reservation, regardless of completion order.
public export
data Return : Nat -> List Nat -> List Nat -> Type where
  First : Return key (key :: rest) rest
  Later : Return key xs ys -> Return key (other :: xs) (other :: ys)

||| Each outstanding identity is strictly smaller than its predecessor.
||| Gaps represent receipts already returned, including out of order.
public export
data Issued : Nat -> List Nat -> Type where
  Empty : Issued next []
  Older : LT key next -> Issued key rest -> Issued next (key :: rest)

export
0 returned : Issued next live -> Return key live rest -> Issued next rest
returned (Older lt Empty) First = Empty
returned (Older lt (Older prev tail)) First =
  Older (transitive prev (lteSuccLeft lt)) tail
returned (Older lt xs) (Later receipt) = Older lt (returned xs receipt)

public export
data Admission = Open | Closed

||| Each issue advances the identity even when earlier reservations have
||| been returned. The live ledger and its accounting are erased.
export
data Gate : (0 scope : Type) -> (0 phase : Admission) ->
            (0 next : Nat) -> (0 live : List Nat) -> Type where
  Ledger : (0 issued : Issued next live) -> Gate scope phase next live

export
data Ticket : (0 scope : Type) -> (0 generation : Nat) -> Type where
  Reserved : Ticket scope generation

export
data Settled : (0 scope : Type) -> Type -> Type where
  Done : a -> Settled scope a

export
withGate : (1 use : (0 scope : Type) -> (1 gate : Gate scope Open Z []) ->
                    Settled scope a) -> a
withGate use = let Done x = use () (Ledger Empty) in x

export
admit : (1 gate : Gate scope Open next live) ->
        LPair (Ticket scope next) (Gate scope Open (S next) (next :: live))
admit (Ledger prior) = Reserved # Ledger (Older reflexive prior)

export
close : (1 gate : Gate scope Open next live) -> Gate scope Closed next live
close (Ledger live) = Ledger live

export
collect : (1 ticket : Ticket scope key) -> (1 gate : Gate scope phase next live) ->
          (0 receipt : Return key live rest) -> Gate scope phase next rest
collect Reserved (Ledger live) receipt = Ledger (returned live receipt)

export
settle : (1 gate : Gate scope Closed next []) -> a -> Settled scope a
settle (Ledger _) x = Done x
