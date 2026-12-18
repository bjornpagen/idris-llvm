-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Sharded

import Data.Fin
import Data.Vect
import public Concurrent.Shard
import public Concurrent.Abort

%default total

||| One service state per logical home. The outstanding ticket keeps
||| the enclosing scope open until all instances have stopped.
export
data Sharded : (0 domain : Type) -> (0 n, key : Nat) -> Type -> Type where
  Instances : (1 ticket : Ticket domain key) -> Vect n a -> Sharded domain n key a

export
start : {n : Nat} -> Domain domain n -> (1 ticket : Ticket domain key) ->
        ((0 home : Nat) -> Shard domain n home -> a) -> Sharded domain n key a
start grant ticket init = Instances ticket (tabulate (\i => init _ (locate grant i)))

export
invoke : Shard domain n home -> (a -> (b, a)) ->
         (1 services : Sharded domain n key a) -> Res b (\_ => Sharded domain n key a)
invoke dst f (Instances ticket xs) =
  let i = ordinal dst
      (result, val) = f (index i xs)
  in result # Instances ticket (replaceAt i val xs)

export
stop : (1 services : Sharded domain n key a) -> (1 gate : Gate domain Closed next live) ->
       (0 receipt : Return key live rest) -> (a -> b) ->
       Res (Vect n b) (\_ => Gate domain Closed next rest)
stop (Instances ticket xs) gate receipt finish = map finish xs # collect ticket gate receipt

||| A closed register transition. Set uses scale zero and increment
||| uses scale one. Its operands travel by value to the designated home.
public export
record WordUpdate where
  constructor Affine
  scale : Bits64
  offset : Bits64

private
at : Bits32 -> (Bits64 -> Bits64) -> Bits64 -> Bits64
at _ op state = op state

private
applyWord : Bits32 -> Bits64 -> Bits64 -> Bits64 -> Bits64
applyWord address factor delta state =
  at address (\x => prim__add_Bits64 (prim__mul_Bits64 x factor) delta) state

-- The largest unsigned index is outside every representable grant.
-- A wider natural cannot silently wrap onto an unrelated service.
private
address : Fin n -> Bits32
address i = cast (min (cast {to = Integer} (finToNat i)) 4294967295)

private
applyAt : Shard d n home -> WordUpdate -> (1 services : Sharded d n key Bits64) ->
          Res Bits64 (\_ => Sharded d n key Bits64)
applyAt dst (Affine factor delta) (Instances ticket states) =
  let i = ordinal dst
      result = applyWord (address i) factor delta (index i states)
  in result # Instances ticket (replaceAt i result states)

public export
data Stage = Offered | Applied

||| A pending request owns the service capability and its own distinct
||| gate ticket. The result after a claim is already committed at home.
export
data Request : (0 d : Type) -> (0 n, home, key, call : Nat) -> (0 stage : Stage) -> Type where
  WaitingAt : (1 pending : Ticket d call) -> Shard d n home -> WordUpdate ->
              (1 services : Sharded d n key Bits64) -> Request d n home key call Offered
  AnswerAt : (1 pending : Ticket d call) -> Bits64 ->
             (1 services : Sharded d n key Bits64) -> Request d n home key call Applied

export
requestAt : (1 gate : Gate d Open call live) -> Shard d n home -> WordUpdate ->
            (1 services : Sharded d n key Bits64) ->
            Res (Abort d call) (\_ => LPair (Request d n home key call Offered)
                                          (Gate d Open (S call) (call :: live)))
requestAt gate dst change services =
  let ticket # later = admit gate
      signal # fresh = subscribe ticket
  in signal # (WaitingAt fresh dst change services # later)

export
claimAt : (1 request : Request d n home key call Offered) -> Request d n home key call Applied
claimAt (WaitingAt ticket dst change services) =
  let value # updated = applyAt dst change services
  in AnswerAt ticket value updated

export
joinAt : (1 request : Request d n home key call Applied) ->
         (1 gate : Gate d phase next live) -> (0 receipt : Return call live rest) ->
         Res Bits64 (\_ => LPair (Sharded d n key Bits64) (Gate d phase next rest))
joinAt (AnswerAt ticket value services) gate receipt =
  value # (services # collect ticket gate receipt)

||| A withdrawal before the claim performs no update. After a claim the
||| indivisible home operation won, so its state and result are retained.
public export
data Withdrawal = Withdrawn | AlreadyApplied Bits64

export
abortAt : Abort d call -> (1 request : Request d n home key call stage) ->
          (1 gate : Gate d phase next live) -> (0 receipt : Return call live rest) ->
          Res Withdrawal (\_ => LPair (Sharded d n key Bits64) (Gate d phase next rest))
abortAt _ (WaitingAt ticket _ _ services) gate receipt =
  Withdrawn # (services # collect ticket gate receipt)
abortAt _ (AnswerAt ticket value services) gate receipt =
  AlreadyApplied value # (services # collect ticket gate receipt)

||| Reserve and join one update. A closed gate permits draining an earlier
||| request but can no longer issue one, including via this direct form.
export
updateAt : (1 gate : Gate d Open call live) -> Shard d n home -> WordUpdate ->
           (1 services : Sharded d n key Bits64) ->
           Res Bits64 (\_ => LPair (Sharded d n key Bits64) (Gate d Open (S call) live))
updateAt gate dst change services =
  let _ # (pending # later) = requestAt gate dst change services
  in joinAt (claimAt pending) later First
