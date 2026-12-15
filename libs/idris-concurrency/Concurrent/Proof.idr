-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Proof

import Concurrent.Gate
import Concurrent.Task
import Concurrent.Parallel
import Data.Nat
import Data.Nat.Order
import Data.Maybe
import Control.Relation
import Decidable.Equality

%hide Concurrent.Parallel.Verdict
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

namespace Retirement
  -- A worker can take nonadjacent claims. The gate sees one minimum
  -- per worker, in retirement order. The ticket identifies a claim
  -- even when two workers return the same word.
  public export
  data Drain : (limit : Nat) -> (report : Nat -> Nat) ->
               (live, remaining : List Nat) -> (word : Nat) -> Type where
    Idle : Drain limit report live live (S limit)
    Paid : (0 take : Return key live rest) ->
           (0 later : Drain limit report rest remaining acc) ->
           Drain limit report live remaining (earlier (report key) acc)
    Flush : (0 lane : Drain limit report live rest a) ->
            (0 others : Drain limit report rest remaining b) ->
            Drain limit report live remaining (earlier a b)

  0 asMin : (x,y : Nat) -> earlier x y = minimum x y
  asMin Z _ = Refl
  asMin (S _) Z = Refl
  asMin (S x) (S y) = trans (shiftMin x y) (cong S (asMin x y))

  0 regroup : (x,y,z : Nat) -> earlier x (earlier y z) = earlier (earlier x y) z
  regroup x y z =
    rewrite asMin x (earlier y z) in
    rewrite asMin (earlier x y) z in
    rewrite asMin y z in
    rewrite asMin x y in minimumAssociative x y z

  0 exchange : (x,y,z : Nat) -> earlier x (earlier y z) = earlier y (earlier x z)
  exchange x y z =
    let swap = trans (asMin x y) (trans (minimumCommutative x y) (sym (asMin y x))) in
      trans (regroup x y z) (trans (cong (\v => earlier v z) swap) (sym (regroup y x z)))

  0 neutral : (limit : Nat) -> earlier (S limit) (S limit) = S limit
  neutral limit = trans (asMin _ _) (minimumIdempotent (S limit))

  0 idleLeft : (limit : Nat) -> (xs : List Nat) ->
               earlier (S limit) (foldWords limit xs) = foldWords limit xs
  idleLeft limit [] = neutral limit
  idleLeft limit (x :: xs) =
    trans (exchange _ _ _) (cong (earlier x) (idleLeft limit xs))

  0 extract : (limit : Nat) -> (report : Nat -> Nat) -> Return key live rest ->
              foldWords limit (map report live) =
              earlier (report key) (foldWords limit (map report rest))
  extract _ _ First = Refl
  extract limit report (Later {other} removed) =
    trans (cong (earlier (report other)) (extract limit report removed)) (exchange _ _ _)

  -- Outstanding words stay in the equation until their own return.
  -- In particular an empty lane cannot stand for a missing claim.
  export
  0 balance : Drain limit report live remaining word ->
              earlier word (foldWords limit (map report remaining)) =
              foldWords limit (map report live)
  balance {limit} {report} {live} Idle = idleLeft limit (map report live)
  balance {limit} {report} (Paid {key} take later) =
    trans (sym (regroup _ _ _))
          (trans (cong (earlier (report key)) (balance later)) (sym (extract limit report take)))
  balance (Flush {a} lane rest) =
    trans (sym (regroup _ _ _)) (trans (cong (earlier a) (balance rest)) (balance lane))

  0 idleRight : Drain limit report live remaining word -> earlier word (S limit) = word
  idleRight {limit} Idle = neutral limit
  idleRight {report} (Paid {key} _ later) =
    trans (sym (regroup _ _ _)) (cong (earlier (report key)) (idleRight later))
  idleRight (Flush {a} _ rest) =
    trans (sym (regroup _ _ _)) (cong (earlier a) (idleRight rest))

  export
  0 drained : Drain limit report live [] word -> word = foldWords limit (map report live)
  drained run = trans (sym (idleRight run)) (balance run)

  public export
  0 checkBit : (a -> Bool) -> a -> Either () ()
  checkBit f x = if f x then Right () else Left ()

  export
  0 scanExactBool : {0 p : a -> Type} -> (f : a -> Bool) -> (lo, limit : Nat) ->
                    (xs : List a) -> (bound : LTE (endAt lo xs) limit) ->
                    (reflects : (x : a) -> Reflects (p x) (f x)) ->
                    scanOrdinal {p} f lo limit xs bound reflects =
                    encode limit (firstFailure (checkBit f) lo xs)
  scanExactBool f lo limit [] _ _ = Refl
  scanExactBool {p} f lo limit (x :: xs) bound reflects with (f x)
    _ | False = Refl
    _ | True = scanExactBool {p} f (S lo) limit xs bound reflects

  -- The generated row loop can publish only at a rejection or at
  -- the right edge. The successor is both the next cursor and the
  -- shifted rejection word. No decision is needed after a rejection.
  public export
  data RowLoop : (f : a -> Bool) -> (lo, limit : Nat) -> List a -> Nat -> Type where
    RejectHere : (0 stopped : f x = False) -> RowLoop f lo limit (x :: more) (S lo)
    LastPassed : (0 passed : f x = True) -> RowLoop f lo limit [x] (S limit)
    Advance : (0 passed : f x = True) ->
              (0 next : RowLoop f (S lo) limit (y :: more) word) ->
              RowLoop f lo limit (x :: y :: more) word

  0 headWord : (f : a -> Bool) -> (lo, limit : Nat) -> (x : a) -> (xs : List a) ->
               S (encode limit (firstFailure (checkBit f) lo (x :: xs))) =
               (if f x then S (encode limit (firstFailure (checkBit f) (S lo) xs)) else S lo)
  headWord f lo limit x xs with (f x)
    _ | False = Refl
    _ | True = Refl

  0 earned : RowLoop f lo limit xs word ->
             word = S (encode limit (firstFailure (checkBit f) lo xs))
  earned {f} {lo} {limit} (RejectHere {x} {more} stopped) =
    rewrite headWord f lo limit x more in rewrite stopped in Refl
  earned {f} {lo} {limit} (LastPassed {x} passed) =
    rewrite headWord f lo limit x [] in rewrite passed in Refl
  earned {f} {lo} {limit} (Advance {x} {y} {more} passed next) =
    rewrite headWord f lo limit x (y :: more) in rewrite passed in earned next

  -- A ticket is the left edge of a nonempty claim. Advancing by
  -- precisely its input rules out overlaps, gaps and duplicate keys.
  -- Its word is relative to the whole batch, never the claim's end.
  public export
  data Covers : {0 additional : Nat -> Nat} -> (f : a -> Bool) -> (limit : Nat) ->
                (report : Nat -> Nat) -> (lo : Nat) -> List a -> List Nat -> Type where
    EmptyBatch : {0 additional : Nat -> Nat} -> Covers {additional} f limit report lo [] []
    Interval : {0 additional : Nat -> Nat} -> {0 x : a} -> {0 rows, ys : List a} ->
               (0 span : S (additional lo) + lo = endAt (S lo) rows) ->
               (0 paid : RowLoop f lo limit (x :: rows) (report lo)) ->
               (0 suffix : Covers {additional} f limit report (endAt (S lo) rows) ys keys) ->
               Covers {additional} f limit report lo (x :: (rows ++ ys)) (lo :: keys)

  -- The runtime counts rows. The ticket proof counts intervals. Reuse
  -- the credit equation so a flush can refund precisely the rows it took.
  0 initialRows : {0 additional : Nat -> Nat} -> Covers {additional} f limit report lo xs keys ->
                  Credit.balance (S . additional) lo keys = endAt lo xs
  initialRows EmptyBatch = Refl
  initialRows {lo} {additional} (Interval {rows} {ys} {keys} span _ suffix) =
    trans (cong (\i => Credit.balance (S . additional) i keys) span)
          (trans (initialRows suffix) (sym (adjacent (S lo) rows ys)))

  public export
  0 refunded : (additional : Nat -> Nat) -> Nat -> Drain limit report live remaining word -> Nat
  refunded _ pos Idle = pos
  refunded additional pos (Paid {key} _ later) =
    refunded additional (S (additional key) + pos) later
  refunded additional pos (Flush lane rest) =
    refunded additional (refunded additional pos lane) rest

  0 afterDrain : (additional : Nat -> Nat) -> (pos : Nat) ->
                 (run : Drain limit report live remaining word) ->
                 Credit.balance (S . additional) (refunded additional pos run) remaining =
                 Credit.balance (S . additional) pos live
  afterDrain _ _ Idle = Refl
  afterDrain additional pos (Paid {key} take later) =
    trans (afterDrain additional (S (additional key) + pos) later)
          (sym (Credit.restore (S . additional) pos take))
  afterDrain additional pos (Flush lane rest) =
    trans (afterDrain additional (refunded additional pos lane) rest)
          (afterDrain additional pos lane)

  0 addRows : (pos, n : Nat) -> LTE pos (n + pos)
  addRows pos n = replace {p = LTE pos} (plusCommutative pos n) (lteAddRight pos)

  0 floorRows : (extra : Nat -> Nat) -> (pos : Nat) -> (keys : List Nat) ->
                LTE pos (Credit.balance (S . extra) pos keys)
  floorRows extra pos [] = reflexive
  floorRows extra pos (k :: ks) =
    transitive (addRows pos (S (extra k))) (floorRows extra (S (extra k) + pos) ks)

  0 unpaid : (extra : Nat -> Nat) -> (pos, k : Nat) -> (ks : List Nat) ->
             Credit.balance (S . extra) pos (k :: ks) = pos -> Void
  unpaid extra pos k ks full =
    succNotLTEpred (replace {p = LTE (S pos)} full
      (transitive (LTESucc (addRows pos (extra k)))
                  (floorRows extra (S (extra k) + pos) ks)))

  export
  0 zeroCharge : {0 additional : Nat -> Nat} -> Covers {additional} f limit report lo xs keys ->
                 (run : Drain limit report keys remaining word) ->
                 refunded additional lo run = endAt lo xs -> remaining = []
  zeroCharge {remaining = []} _ _ _ = Refl
  zeroCharge {additional} {lo} {remaining = k :: ks} parts run eq =
    void (unpaid additional (refunded additional lo run) k ks
      (trans (afterDrain additional lo run) (trans (initialRows parts) (sym eq))))

  0 coverage : {0 additional : Nat -> Nat} -> Covers {additional} f limit report lo xs keys ->
               LTE (endAt lo xs) limit ->
               foldWords limit (map report keys) = S (encode limit (firstFailure (checkBit f) lo xs))
  coverage EmptyBatch _ = Refl
  coverage {f} {lo} {limit} (Interval {x} {rows} {ys} _ paid suffix) bound =
    let next = replace {p = \i => LTE i limit} (adjacent (S lo) rows ys) bound
    in trans (cong2 earlier (earned paid) (coverage suffix next))
             (wordJoin (checkBit f) lo (x :: rows) ys limit next)

  -- Keep the hit position already tagged. Each pass adds two. Only
  -- exhaustion changes parity, including exhaustion at the first cell.
  public export
  0 walkWord : (a -> Bool) -> Nat -> List a -> Nat
  walkWord _ word [] = S word
  walkWord f word (x :: xs) =
    if f x then walkWord f (S (S word)) xs else word

  0 walked : (f : a -> Bool) -> (i : Nat) -> (xs : List a) ->
             walkWord f (S (i+i)) xs =
             ownerCode (endAt i xs) (firstFailure (checkBit f) i xs)
  walked f i [] = Refl
  walked f i (x :: xs) with (f x)
    _ | False = Refl
    _ | True = rewrite plusSuccRightSucc i i in walked f (S i) xs

  -- A local cursor creates no epoch, claim or acknowledgement.
  public export
  data Answer : (f : a -> Bool) -> List a -> Maybe Nat -> Type where
    Direct : Answer f xs (Just (walkWord f 1 xs))
    Handoff : {0 xs : List a} -> {0 report, additional : Nat -> Nat} ->
              (0 multiple : LTE 2 (length xs)) ->
              (0 pieces : Covers {additional} f (length xs) report 0 xs keys) ->
              (0 run : Drain (length xs) report keys remaining word) ->
              (0 paid : refunded additional 0 run = endAt 0 xs) ->
              Answer f xs (finishWord (length xs) word)

  -- Coverage follows input order. Neither the gate nor the stealing
  -- workers have to observe that order. A missing reply cannot qualify.
  export
  0 answerCode : (f : a -> Bool) -> (xs : List a) -> Answer f xs reply ->
                 reply = Just (ownerCode (length xs) (firstFailure (checkBit f) 0 xs))
  answerCode f xs Direct =
    rewrite sym (fullExtent xs) in cong Just (walked f 0 xs)
  answerCode f xs (Handoff {report} {keys} {word} _ pieces run paid) =
    let done = replace {p = \rest => Drain (length xs) report keys rest word}
                       (zeroCharge pieces run paid) run
        physical : LTE (endAt 0 xs) (length xs)
        physical = rewrite fullExtent xs in reflexive
        exact = trans (drained done) (coverage pieces physical)
    in trans (cong (finishWord (length xs)) exact)
             (cong (\hit => Just (ownerCode (length xs) hit))
                   (exactOrdinal (checkBit f) 0 xs (length xs) physical))

  -- Only positions use natural numbers. The caller's counter can
  -- start negative, and the value returned on exhaustion is arbitrary.
  public export
  0 search : (a -> Bool) -> (s -> s) -> (s -> s) -> s -> List a -> s
  search _ _ done z [] = done z
  search f step done z (x :: xs) =
    if f x then search f step done (step z) xs else z

  public export
  0 advanceBy : (s -> s) -> s -> Nat -> s
  advanceBy _ z Z = z
  advanceBy step z (S i) = step (advanceBy step z i)

  -- The owner may compute the displacement with one addition. Its
  -- action need only preserve the initial state and each successor.
  export
  0 displacement : (step : s -> s) -> (add : s -> Nat -> s) ->
                   (base : (z : s) -> add z 0 = z) ->
                   (next : (z : s) -> (i : Nat) -> add z (S i) = step (add z i)) ->
                   (z : s) -> (i : Nat) -> add z i = advanceBy step z i
  displacement step add base next z Z = base z
  displacement step add base next z (S i) =
    trans (next z i) (cong step (displacement step add base next z i))

  export
  0 natOffset : (z, i : Nat) -> z + i = advanceBy S z i
  natOffset = displacement S (+) plusZeroRightNeutral (\z,i => sym (plusSuccRightSucc z i))

  public export
  0 selectAt : (s -> s) -> (s -> s) -> s -> Nat -> Maybe Nat -> s
  selectAt step done z n Nothing = done (advanceBy step z n)
  selectAt step _ z _ (Just i) = advanceBy step z i

  0 suffixAt : (f : a -> Bool) -> (step, done : s -> s) -> (z : s) ->
               (i : Nat) -> (xs : List a) ->
               selectAt step done z (endAt i xs) (firstFailure (checkBit f) i xs) =
               search f step done (advanceBy step z i) xs
  suffixAt f step done z i [] = Refl
  suffixAt f step done z i (x :: xs) with (f x)
    _ | False = Refl
    _ | True = suffixAt f step done z (S i) xs

  export
  0 byOffset : (f : a -> Bool) -> (step, done : s -> s) -> (z : s) ->
               (xs : List a) ->
               selectAt step done z (length xs) (firstFailure (checkBit f) 0 xs) =
               search f step done z xs
  byOffset f step done z xs =
    rewrite sym (fullExtent xs) in suffixAt f step done z 0 xs

  export
  0 checkedSearch : {0 p : a -> Type} -> (f : a -> Bool) -> (lo, limit : Nat) ->
                    (xs : List a) -> (bound : LTE (endAt lo xs) limit) ->
                    (reflects : (x : a) -> Reflects (p x) (f x)) ->
                    search f S (const limit) lo xs = scanOrdinal {p} f lo limit xs bound reflects
  checkedSearch _ _ _ [] _ _ = Refl
  checkedSearch {p} f lo limit (x :: xs) bound reflects with (f x)
    _ | False = Refl
    _ | True = checkedSearch {p} f (S lo) limit xs bound reflects
