-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Proof

import Concurrent.Gate
import Data.Nat
import Data.Nat.Order
import Data.Maybe
import Control.Relation
import Decidable.Equality

%default total

public export
record Inside (lo, hi, i : Nat) where
  constructor Within
  0 fromStart : LTE lo i
  0 beforeEnd : LT i hi

export
0 disjoint : Inside lo cut i -> Inside cut hi i -> Void
disjoint (Within _ lt) (Within ge _) = succNotLTEpred (transitive lt ge)

export
0 cover : (cut, i : Nat) -> Inside lo hi i -> Either (Inside lo cut i) (Inside cut hi i)
cover cut i (Within start stop) = case isLTE cut i of
  Yes ge => Right (Within ge stop)
  No later => Left (Within start (notLTEImpliesGT later))

export
0 beforeNext : Issued next live -> Return key live rest -> LT key next
beforeNext (Older lt _) First = lt
beforeNext (Older lt earlier) (Later later) =
  transitive (beforeNext earlier later) (lteSuccLeft lt)

||| A second return for this identity cannot consume another reader's
||| slot, even when the two returns occur out of issue order.
export
0 noRepeat : Issued next live -> Return key live rest -> Return key rest more -> Void
noRepeat (Older _ prior) First later = succNotLTEpred (beforeNext prior later)
noRepeat (Older _ prior) (Later first) First = succNotLTEpred (beforeNext prior first)
noRepeat (Older _ prior) (Later first) (Later later) = noRepeat prior first later

export
0 cardinality : Return key live rest -> length live = S (length rest)
cardinality First = Refl
cardinality (Later later) = cong S (cardinality later)

public export
data Verdict = Success | Failure | Cancelled

public export
data Activity = Active | Retiring Verdict

||| Histories refine the same ledger as Gate and Task. A claim fixes
||| the worker, and decision leaves exactly the outstanding receipts.
public export
data State = Waiting Nat | Held Nat Activity Nat (List Nat) | Published Nat Verdict

public export
data Run : State -> State -> Type where
  Stop : Run s s
  Move : Run (Waiting b) end -> Run (Waiting a) end
  Claim : Run (Held w Active Z []) end -> Run (Waiting w) end
  Lend : Run (Held w Active (S n) (n :: xs)) end -> Run (Held w Active n xs) end
  Repay : Return key xs ys -> Run (Held w p n ys) end -> Run (Held w p n xs) end
  Decide : Run (Held w (Retiring v) n xs) end -> Run (Held w Active n xs) end
  Publish : Run (Published w v) end -> Run (Held w (Retiring v) n []) end

public export
0 claims : Run s t -> Nat
claims Stop = 0
claims (Move h) = claims h
claims (Claim h) = S (claims h)
claims (Lend h) = claims h
claims (Repay _ h) = claims h
claims (Decide h) = claims h
claims (Publish h) = claims h

export
0 oncePinned : (h : Run (Held w phase n xs) (Published u v)) -> (w = u, claims h = Z)
oncePinned (Lend h) = oncePinned h
oncePinned (Repay _ h) = oncePinned h
oncePinned (Decide h) = oncePinned h
oncePinned (Publish Stop) = (Refl, Refl)

export
0 claimedOnce : (h : Run (Waiting w) (Published u v)) -> claims h = 1
claimedOnce (Move h) = claimedOnce h
claimedOnce (Claim h) = cong S (snd (oncePinned h))

namespace Credit
  ||| Each scope reserves two independent prefixes, one for tasks and
  ||| one for receipts. The latter records the immutable charge at each
  ||| index. Task tickets have zero byte charge. Returning either leaves
  ||| its index spent for the rest of the scope.
  public export
  data History : (charge : Nat -> Nat) ->
                 (limit, totalBytes, issued, available : Nat) -> List Nat -> Type where
    Reserve : History charge limit totalBytes Z totalBytes []
    Issue : LT n limit -> History charge limit totalBytes n (charge n + free) live ->
            History charge limit totalBytes (S n) free (n :: live)
    Refund : Return key live rest -> History charge limit totalBytes n free live ->
             History charge limit totalBytes n (charge key + free) rest

  public export
  0 balance : (Nat -> Nat) -> Nat -> List Nat -> Nat
  balance charge free [] = free
  balance charge free (key :: live) = balance charge (charge key + free) live

  0 swap : (x, y, z : Nat) -> x + (y + z) = y + (x + z)
  swap x y z = trans (plusAssociative x y z)
    (trans (cong (+ z) (plusCommutative x y)) (sym (plusAssociative y x z)))

  export
  0 restore : (charge : Nat -> Nat) -> (free : Nat) -> Return key live rest ->
              balance charge free live = balance charge (charge key + free) rest
  restore _ _ First = Refl
  restore {key} charge free (Later {other, ys} receipt) =
    trans (restore charge (charge other + free) receipt)
          (cong (\n => balance charge n ys) (swap (charge key) (charge other) free))

  ||| Even out-of-order repayments conserve the original byte grant.
  ||| Once the live set is empty, the free balance is the full grant.
  export
  0 conserved : History charge limit totalBytes n free live ->
                (LTE n limit, Issued n live, balance charge free live = totalBytes)
  conserved Reserve = (LTEZero, Empty, Refl)
  conserved (Issue fits prior) =
    let (_, ledger, exact) = conserved prior in (fits, Older reflexive ledger, exact)
  conserved (Refund receipt prior) =
    let (bound, ledger, exact) = conserved prior in
      (bound, returned ledger receipt, trans (sym (restore _ _ receipt)) exact)

namespace Reactor
  ||| The task generation includes its admission epoch. A suspended
  ||| operation keeps its own key even when its slot is recycled.
  public export
  Address : Type
  Address = (Nat, Nat)

  public export
  data Event = Notify | Resolve | Cancel | BreakDriver | Destroy | Take

  public export
  data Stage = Dropping | Returned | Taken

  public export
  data Result = Live | Decided Verdict Stage

  public export
  retire : Stage -> Event -> Stage
  retire Dropping Destroy = Returned
  retire Returned Take = Taken
  retire phase _ = phase

  ||| Owner events are linearized under one gate. A notification only
  ||| enables polling. Destruction of a loser precedes the resume.
  public export
  advance : Result -> Event -> Result
  advance Live Resolve = Decided Success Returned
  advance Live Cancel = Decided Cancelled Dropping
  advance Live BreakDriver = Decided Failure Dropping
  advance Live _ = Live
  advance (Decided v phase) event = Decided v (retire phase event)

  public export
  deliver : Address -> Result -> (Address, Event) -> Result
  deliver here state (source, event) = case decEq here source of
    Yes _ => advance state event
    No _ => state

  public export
  drive : Address -> Result -> List (Address, Event) -> Result
  drive here state [] = state
  drive here state (event :: rest) = drive here (deliver here state event) rest

  export
  0 late : (here, old : Address) -> Not (here = old) ->
           (state : Result) -> (event : Event) -> deliver here state (old, event) = state
  late here old differ state event with (decEq here old)
    _ | Yes same = void (differ same)
    _ | No _ = Refl

  ||| Once either completion, cancellation or a driver fault wins, no
  ||| subsequent interleaving can change the outcome.
  export
  0 stable : (here : Address) -> (phase : Stage) -> (trace : List (Address, Event)) ->
             (next ** drive here (Decided v phase) trace = Decided v next)
  stable here phase [] = (phase ** Refl)
  stable here phase ((source, event) :: rest) with (decEq here source)
    _ | Yes _ = stable here (retire phase event) rest
    _ | No _ = stable here phase rest

  export
  0 final : (here : Address) -> (trace : List (Address, Event)) ->
            drive here (Decided v Taken) trace = Decided v Taken
  final here [] = Refl
  final here ((source, event) :: rest) with (decEq here source)
    _ | Yes _ = final here rest
    _ | No _ = final here rest

  ||| Abort does not need another poll. The owner drops the loser, then
  ||| the original claimant consumes the matching terminal receipt.
  export
  0 abortDrains : (here : Address) -> (rest : List (Address, Event)) ->
                  drive here Live ((here, Cancel) :: (here, Destroy) :: (here, Take) :: rest)
                    = Decided Cancelled Taken
  abortDrains here rest with (decEq here here)
    _ | Yes _ = final here rest
    _ | No different = void (different Refl)

  ||| A task can discharge a live lease only with the matching typed
  ||| receipt. Publication uses the empty set, regardless of result.
  public export
  data Receipt : Nat -> Address -> Result -> List Nat -> List Nat -> Type where
    Joined : Return key live rest -> Receipt task (task, key) (Decided v Taken) live rest

  export
  0 exact : Receipt task address result live rest ->
            (fst address = task, length live = S (length rest))
  exact (Joined reservation) = (Refl, cardinality reservation)

  export
  0 once : Issued next live -> Receipt task address result live rest ->
           Receipt task address another rest more -> Void
  once ledger (Joined first) (Joined second) = noRepeat ledger first second

  ||| Left n represents -(n+1) on the owner ABI. Only a pending poll
  ||| can return zero. A cancellation request never collects a receipt.
  public export
  0 collectionCode : Maybe Verdict -> Nat -> Either Nat Nat
  collectionCode Nothing _ = Right 0
  collectionCode (Just Success) _ = Right 1
  collectionCode (Just Cancelled) _ = Right 2
  collectionCode (Just Failure) err = Left err

  0 meaning : Either Nat Nat -> Maybe (Maybe Verdict)
  meaning (Left _) = Just (Just Failure)
  meaning (Right 0) = Just Nothing
  meaning (Right 1) = Just (Just Success)
  meaning (Right 2) = Just (Just Cancelled)
  meaning _ = Nothing

  0 preserves : (v : Maybe Verdict) -> (e : Nat) -> meaning (collectionCode v e) = Just v
  preserves Nothing _ = Refl
  preserves (Just Success) _ = Refl
  preserves (Just Failure) _ = Refl
  preserves (Just Cancelled) _ = Refl

  ||| A code identifies one outcome even when the error number varies.
  export
  0 unambiguous : (x,y : Maybe Verdict) -> (a,b : Nat) ->
                  collectionCode x a = collectionCode y b -> x = y
  unambiguous x y a b eq =
    injective (trans (sym (preserves x a)) (trans (cong meaning eq) (preserves y b)))

  ||| Collection consumes one live right at its exact generation. The
  ||| receipt cannot be mistaken for pending or altered by late events.
  export
  0 collected : (here : Address) -> (v : Verdict) -> (err : Nat) ->
                (trace : List (Address, Event)) ->
                Receipt task here (Decided v Taken) live rest ->
                (fst here = task, length live = S (length rest),
                 drive here (Decided v Taken) trace = Decided v Taken,
                 Not (collectionCode (Just v) err = Right 0))
  collected here v err trace receipt =
    let (taskKey, count) = exact receipt in
        (taskKey, count, final here trace, terminal)
    where
      terminal : collectionCode (Just v) err = Right 0 -> Void
      terminal eq = case unambiguous (Just v) Nothing err 0 eq of
        Refl impossible

namespace Children
  ||| Direct uncompleted children, newest first. The parent's own ticket
  ||| is the oldest entry. Deleting a child never spends the parent.
  0 younger : (live : List Nat) -> Issued next (live ++ [parent]) ->
              LT parent next
  younger [] (Older bound _) = bound
  younger (_ :: more) (Older bound earlier) =
    transitive (younger more earlier) (lteSuccLeft bound)

  0 aboveParent : Return child live rest ->
                  Return child (live ++ [parent]) (rest ++ [parent])
  aboveParent First = First
  aboveParent (Later remove) = Later (aboveParent remove)

  ||| Any child that can unblock a join has a strictly later ticket.
  ||| This rank concerns only child joins, never arbitrary external events.
  export
  0 laterTicket : Return child live rest -> Issued next (live ++ [parent]) ->
                  LT parent child
  laterTicket {rest} First (Older _ earlier) = younger rest earlier
  laterTicket (Later remove) (Older _ earlier) = laterTicket remove earlier

  ||| Count and identity move together at child publication. In particular
  ||| the last child leaves zero, even when a reader is still outstanding.
  export
  0 published : Return child live rest -> Issued next (live ++ [parent]) ->
                (Issued next (rest ++ [parent]), length live = S (length rest),
                 (more : List Nat) -> Return child rest more -> Void)
  published remove prior =
    let took = aboveParent {parent} remove
        remaining = returned prior took in
      (remaining, cardinality remove,
       \_, again => noRepeat prior took (aboveParent again))

  ||| A nonzero count has a live witness. Loan and future receipts have
  ||| separate ledgers and cannot supply a witness for this wait.
  export
  0 park : (live : List Nat) -> Issued next (live ++ [parent]) ->
           Either (length live = Z)
                  (child ** rest ** (Return child live rest, LT parent child))
  park [] _ = Left Refl
  park (child :: rest) prior = Right (child ** rest ** (First, laterTicket First prior))
