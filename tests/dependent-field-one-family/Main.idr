-- expect-stdout: 4: headless\n3: unsettled\n2: List at 8\n1: implementation at 7\n
module Main

import Prelude
import Data.List.Quantifiers
import Data.SortedMap.Dependent

-- base's `All p xs` holds a `p x` for each `x` of `xs`, an erased index
-- its `(::)` binds. Here `p` matches on `x`, as what the frontend's growth
-- solve carries beside each heading does (`EntryRead`), and each of its
-- cases is one family at other indices, so the field is that family
-- whatever `x` is; so is a dependent pair's second half, and a dependent
-- map's value. The candidates go through a dependent map, each entry once
-- with its last read, and then into a seen list one pair at a time, each
-- `x` a value no type fixes where its read is held; the seen list is read
-- back by matching on both lists.

data Splitting = ByImplementation | ByTypeConstructor

data Heading : Splitting -> Type where
  HeadedBy : Int -> Heading k
  Headless : Heading k
  Unsettled : Heading ByImplementation

Eq (Heading k) where
  HeadedBy a == HeadedBy b = a == b
  Headless == Headless = True
  Unsettled == Unsettled = True
  _ == _ = False

Ord (Heading k) where
  compare Headless Headless = EQ
  compare Headless _ = LT
  compare (HeadedBy _) Headless = GT
  compare (HeadedBy a) (HeadedBy b) = compare a b
  compare (HeadedBy _) Unsettled = LT
  compare Unsettled Unsettled = EQ
  compare Unsettled _ = GT

data KindedHeading = ImplementationHeading (Heading ByImplementation) | TypeConstructorHeading (Heading ByTypeConstructor)

Eq KindedHeading where
  ImplementationHeading h == ImplementationHeading h' = h == h'
  TypeConstructorHeading h == TypeConstructorHeading h' = h == h'
  _ == _ = False

Ord KindedHeading where
  compare (ImplementationHeading h) (ImplementationHeading h') = compare h h'
  compare (ImplementationHeading _) (TypeConstructorHeading _) = LT
  compare (TypeConstructorHeading _) (ImplementationHeading _) = GT
  compare (TypeConstructorHeading h) (TypeConstructorHeading h') = compare h h'

data HeadingRead : (k : Splitting) -> Heading k -> Type where
  ImplementationRead : HeadingRead ByImplementation (HeadedBy a)
  TypeConstructorRead : String -> HeadingRead ByTypeConstructor (HeadedBy a)
  HeadlessRead : HeadingRead k Headless
  UnsettledRead : HeadingRead ByImplementation Unsettled

Entry : Type
Entry = (Int, KindedHeading)

EntryRead : Entry -> Type
EntryRead (_, ImplementationHeading h) = HeadingRead ByImplementation h
EntryRead (_, TypeConstructorHeading h) = HeadingRead ByTypeConstructor h

describe : (k : Splitting) -> (h : Heading k) -> HeadingRead k h -> String
describe ByImplementation (HeadedBy a) ImplementationRead = "implementation at " ++ show a
describe ByTypeConstructor (HeadedBy a) (TypeConstructorRead n) = n ++ " at " ++ show a
describe _ Headless HeadlessRead = "headless"
describe ByImplementation Unsettled UnsettledRead = "unsettled"

-- Each entry once, in order, with the last read given for it.
distinct : List (x : Entry ** EntryRead x) -> List (x : Entry ** EntryRead x)
distinct cs = Data.SortedMap.Dependent.toList (Data.SortedMap.Dependent.fromList {v = EntryRead} cs)

-- Keeps each candidate whose slot the seen list does not hold yet, with
-- what it carries, the last kept first.
drain : (seen : List Entry) -> All EntryRead seen -> List (x : Entry ** EntryRead x) -> (s : List Entry ** All EntryRead s)
drain seen reads [] = (seen ** reads)
drain seen reads ((x ** r) :: xs) =
  if any (\e => fst e == fst x) seen then drain seen reads xs else drain (x :: seen) (r :: reads) xs

-- Each entry with what is carried beside it.
described : (es : List Entry) -> All EntryRead es -> List String
described [] [] = []
described ((s, ImplementationHeading h) :: es) (r :: rs) = (show s ++ ": " ++ describe ByImplementation h r) :: described es rs
described ((s, TypeConstructorHeading h) :: es) (r :: rs) = (show s ++ ": " ++ describe ByTypeConstructor h r) :: described es rs

candidates : List (x : Entry ** EntryRead x)
candidates =
  [ ((2, TypeConstructorHeading (HeadedBy 8)) ** TypeConstructorRead "Vect")
  , ((1, ImplementationHeading (HeadedBy 7)) ** ImplementationRead)
  , ((4, TypeConstructorHeading Headless) ** HeadlessRead)
  , ((1, TypeConstructorHeading Headless) ** HeadlessRead)
  , ((3, ImplementationHeading Unsettled) ** UnsettledRead)
  , ((2, TypeConstructorHeading (HeadedBy 8)) ** TypeConstructorRead "List")
  ]

main : IO ()
main = do
  let (seen ** reads) = drain [] [] (distinct candidates)
  traverse_ putStrLn (described seen reads)
