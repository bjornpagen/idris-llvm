-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The one result of every contract check. Its text is made where the types are still known.
module UOp.Check

import Data.String

%default total

public export
data Failed = Broken String

export
Show Failed where
  show (Broken claim) = "FAIL: " ++ claim

export
Refused : Show e => (step : String) -> e -> Failed
Refused step why = Broken (step ++ " -> " ++ show why)

public export
Tested : Type -> Type
Tested = Either Failed

export
expect : (Eq a, Show a) => String -> a -> a -> Tested ()
expect claim x y = if x == y then Right () else
  Left (Broken (claim ++ "\n  expected: " ++ show x ++ "\n  actual:   " ++ show y))

export
assertEq : (Eq a, Show a) => String -> a -> a -> Tested String
assertEq claim x y = ("PASS: " ++ claim) <$ expect claim x y

export
assertOk : Show e => String -> Either e a -> Tested a
assertOk step = either (Left . Refused step) Right

export
balancedBraces : String -> Bool
balancedBraces s = go (unpack s) 0
  where
    go : List Char -> Integer -> Bool
    go [] d = d == 0
    go ('{' :: cs) d = go cs (d + 1)
    go ('}' :: cs) d = d > 0 && go cs (d - 1)
    go (_ :: cs) d = go cs d

export
assertHas : String -> String -> String -> Tested String
assertHas lbl needle hay = assertEq (lbl ++ " has `" ++ needle ++ "`") True (isInfixOf needle hay)

export
assertNo : String -> String -> String -> Tested String
assertNo lbl needle hay = assertEq (lbl ++ " omits `" ++ needle ++ "`") False (isInfixOf needle hay)
