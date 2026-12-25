-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The one result of every contract check. A failure keeps the values it
||| saw. Only the runner turns it into text.
module UOp.Check

%default total

public export
data Failed : Type where
  Unequal : Show a => (claim : String) -> (expected, actual : a) -> Failed
  Refused : Show e => (step : String) -> e -> Failed
  Broken  : (claim : String) -> Failed

export
Show Failed where
  show (Unequal claim x y) = "FAIL: " ++ claim ++ "\n  expected: " ++ show x ++ "\n  actual:   " ++ show y
  show (Refused step why)  = "FAIL: " ++ step ++ " -> " ++ show why
  show (Broken claim)      = "FAIL: " ++ claim

public export
Tested : Type -> Type
Tested = Either Failed

export
expect : (Eq a, Show a) => String -> a -> a -> Tested ()
expect claim x y = if x == y then Right () else Left (Unequal claim x y)

export
assertEq : (Eq a, Show a) => String -> a -> a -> Tested String
assertEq claim x y = ("PASS: " ++ claim) <$ expect claim x y

export
assertOk : Show e => String -> Either e a -> Tested a
assertOk step = either (Left . Refused step) Right
