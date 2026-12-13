-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Task

import public Concurrent.Abort
import public Concurrent.Shard
import Data.Nat

%default total

||| A completed operation retains its state for the finalizer. Neither
||| cancellation nor successful completion can bypass outstanding readers.
public export
data Step : Type -> Type -> Type -> Type where
  Pending : (1 state : st) -> Step st e a
  Ready : Outcome v e a -> (1 state : st) -> Step st e a

export
data Queued : (0 scope : Type) -> (0 key, home : Nat) -> Type -> Type -> Type -> Type where
  Placed : (1 ticket : Ticket scope key) -> (1 state : st) ->
           ((1 state : st) -> Step st e a) -> ((1 state : st) -> ()) ->
           Queued scope key home st e a

public export
data Activity = Active | Retiring Verdict

data Action : (0 phase : Activity) -> Type -> Type -> Type -> Type where
  Polling : ((1 state : st) -> Step st e a) -> Action Active st e a
  Decided : Outcome v e a -> Action (Retiring v) st e a

export
data Task : (0 scope : Type) -> (0 key, home : Nat) ->
            (0 phase : Activity) -> (0 next : Nat) -> (0 live : List Nat) ->
            Type -> Type -> Type -> Type where
  Claimed : (0 issued : Issued next live) -> (1 ticket : Ticket scope key) -> (1 state : st) ->
            Action phase st e a -> ((1 state : st) -> ()) ->
            Task scope key home phase next live st e a

export
queue : Shard scope n home -> (1 ticket : Ticket scope key) -> (1 state : st) ->
        ((1 state : st) -> Step st e a) -> ((1 state : st) -> ()) ->
        Queued scope key home st e a
queue _ ticket state step drop = Placed ticket state step drop

export
move : Shard scope n dest -> (1 job : Queued scope key src st e a) ->
       Queued scope key dest st e a
move _ (Placed ticket state step drop) = Placed ticket state step drop

export
claim : Shard scope n home -> (1 job : Queued scope key home st e a) ->
        Task scope key home Active Z [] st e a
claim _ (Placed ticket state step drop) = Claimed Empty ticket state (Polling step) drop

||| The reservation key is never reused in a scope. Within one task
||| the next loan ordinal advances even when all loans have returned.
export
data Loan : (0 scope : Type) -> (0 key, home, slot : Nat) -> Type where
  Lent : Loan scope key home slot

export
lend : (1 job : Task scope key home Active next live st e a) ->
       LPair (Loan scope key home next)
             (Task scope key home Active (S next) (next :: live) st e a)
lend (Claimed prior ticket state action drop) =
  Lent # Claimed (Older reflexive prior) ticket state action drop

export
returnLoan : (1 loan : Loan scope key home slot) ->
             (1 job : Task scope key home phase next live st e a) ->
             (0 receipt : Return slot live rest) ->
             Task scope key home phase next rest st e a
returnLoan Lent (Claimed prior ticket state action drop) receipt =
  Claimed (returned prior receipt) ticket state action drop

public export
data Progress : (0 scope : Type) -> (0 key, home, next : Nat) -> (0 live : List Nat) ->
                Type -> Type -> Type -> Type where
  Suspended : (1 job : Task scope key home Active next live st e a) ->
              Progress scope key home next live st e a
  Draining : (1 job : Task scope key home (Retiring v) next live st e a) ->
             Progress scope key home next live st e a

export
poll : (1 job : Task scope key home Active next live st e a) ->
       Progress scope key home next live st e a
poll (Claimed prior ticket state (Polling step) drop) =
  case step state of
    Pending later => Suspended (Claimed prior ticket later (Polling step) drop)
    Ready answer final => Draining (Claimed prior ticket final (Decided answer) drop)

export
abort : Abort scope key -> (1 job : Task scope key home Active next live st e a) ->
        Task scope key home (Retiring Cancelled) next live st e a
abort _ (Claimed prior ticket state _ drop) = Claimed prior ticket state (Decided Aborted) drop

||| Only the owner can retire the last state. Joining publishes the
||| outcome and consumes the precise admission slot in one transition.
export
join : Shard scope n home ->
       (1 job : Task scope key home (Retiring v) next [] st e a) ->
       (1 gate : Gate scope phase fresh live) -> (0 receipt : Return key live rest) ->
       Res (Outcome v e a) (\_ => Gate scope phase fresh rest)
join _ (Claimed _ ticket state (Decided result) drop) gate receipt =
  let () = drop state in result # collect ticket gate receipt
