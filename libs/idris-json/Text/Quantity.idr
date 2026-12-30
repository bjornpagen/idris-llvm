-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady, University of St Andrews

module Text.Quantity

%default total

||| A quantity bounded by a minimum and, optionally, a maximum.
||| It can be used in certain lexers or parsers to specify
||| how many times an item is expected to appear.
public export
record Quantity where
  constructor Qty
  ||| Minimum number of occurrences.
  min : Nat
  ||| Optional maximum number of occurrences.
  max : Maybe Nat

||| Create a `Quantity` requiring an exact number of occurrences. {n}
public export
exactly : Nat -> Quantity
exactly n = Qty n (Just n)
