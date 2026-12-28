-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Shard

import Data.Fin
import public Concurrent.Gate

%default total

||| Logical homes in one scope. Grants zero physical workers.
export
data Domain : (0 domain : Type) -> (0 n : Nat) -> Type where
  Logical : (n : Nat) -> Domain domain n

export
data Shard : (0 domain : Type) -> (0 n : Nat) -> (0 home : Nat) -> Type where
  Place : (i : Fin n) -> Shard domain n (finToNat i)

export
withShards : (others : Nat) ->
             (1 use : (0 domain : Type) -> Domain domain (S others) ->
                      (1 gate : Gate domain Open Z []) -> Settled domain a) -> a
withShards others use = withGate (\domain => use domain (Logical (S others)))

export
locate : Domain domain n -> (i : Fin n) -> Shard domain n (finToNat i)
locate _ = Place

export
ordinal : Shard domain n home -> Fin n
ordinal (Place i) = i

export
width : Domain domain n -> Nat
width (Logical n) = n

||| Root-admitted physical worker capability of nonzero width `S extra`.
||| Private constructor: neither logical domains nor library code can forge workers.
export
data PhysicalDomain : (0 root : Type) -> (0 w : Nat) -> Type where
  Admitted : (extra : Nat) -> PhysicalDomain root (S extra)

export
physicalWidth : PhysicalDomain root w -> Nat
physicalWidth (Admitted extra) = S extra

export
0 nonzeroPhysical : PhysicalDomain root Z -> Void
nonzeroPhysical (Admitted _) impossible

||| Physical home strictly below the admitted width (`home < w`), bound to `root`.
export
data PhysicalHome : (0 root : Type) -> (0 w, home : Nat) -> Type where
  AtHome : (i : Fin w) -> PhysicalHome root w (finToNat i)

export
physicalHome : PhysicalDomain root w -> (i : Fin w) -> PhysicalHome root w (finToNat i)
physicalHome _ = AtHome

export
checkPhysicalHome : PhysicalDomain root w -> Nat ->
                    Maybe (h : Nat ** PhysicalHome root w h)
checkPhysicalHome (Admitted extra) h =
  map (\i => (finToNat i ** AtHome i)) (natToFin h (S extra))

export
physicalOrdinal : PhysicalHome root w home -> Fin w
physicalOrdinal (AtHome i) = i

public export
data PhysicalRefusal = MissingCompilerLink | WidthRefused | DuplicateRoot | BusyDomain | AttachFailed | Cancelled

||| Only scalar input and reply lanes can cross a physical worker boundary.
public export
data Transfer : (0 input, reply : Type) -> Type where
  OnWord : Transfer Bits64 Bits64
  OnPacked : Transfer Bits32 Double

||| Dispatch consumes the closed, drained gate of the same physical root.
export
data Addressed : (0 root : Type) -> (0 w : Nat) -> (0 reply : Type) -> Type where
  Dispatch : (1 gate : Gate root Closed next []) -> Fin w ->
             Transfer a b -> (a -> b) -> a -> Addressed root w b

||| Rank-scoped physical root requiring exact nonzero width (`S extra`).
||| Stops at a refusal with zero kernel work when the typed compiler link is absent.
export
withPhysicalDomain :
  (extra : Nat) ->
  (use : (0 root : Type) -> PhysicalDomain root (S extra) ->
         (1 gate : Gate root Open Z []) -> Addressed root (S extra) a) ->
  IO (Either PhysicalRefusal a)
withPhysicalDomain _ _ = pure (Left MissingCompilerLink)

||| Same-domain physical home dispatch; cross-domain homes are rejected by `root`.
export
atPhysicalHome : PhysicalDomain root w -> PhysicalHome root w home ->
                 (1 gate : Gate root Closed next []) ->
                 Transfer a b -> (a -> b) -> a -> Addressed root w b
atPhysicalHome _ (AtHome i) gate channel kernel input = Dispatch gate i channel kernel input
