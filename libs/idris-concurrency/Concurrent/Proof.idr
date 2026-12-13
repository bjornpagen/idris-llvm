-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Proof

import Concurrent.Gate
import Concurrent.Task
import Concurrent.Parallel
import Data.Nat
import Data.Nat.Order
import Control.Relation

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
