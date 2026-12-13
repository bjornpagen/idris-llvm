-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Shard

import Data.Fin
import public Concurrent.Gate

%default total

||| Logical homes in one scope. Physical placement still needs an
||| admissible worker grant. A number cannot be used as a Shard.
export
data Domain : (0 domain : Type) -> (0 n : Nat) -> Type where
  Grant : (n : Nat) -> Domain domain n

export
data Shard : (0 domain : Type) -> (0 n : Nat) -> (0 home : Nat) -> Type where
  Place : (i : Fin n) -> Shard domain n (finToNat i)

export
withShards : (others : Nat) ->
             (1 use : (0 domain : Type) -> Domain domain (S others) ->
                      (1 gate : Gate domain Open Z []) -> Settled domain a) -> a
withShards others use = withGate (\domain => use domain (Grant (S others)))

export
locate : Domain domain n -> (i : Fin n) -> Shard domain n (finToNat i)
locate _ = Place

export
ordinal : Shard domain n home -> Fin n
ordinal (Place i) = i

export
width : Domain domain n -> Nat
width (Grant n) = n
