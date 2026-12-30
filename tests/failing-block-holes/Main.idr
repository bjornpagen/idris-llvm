-- stdin:
-- expect-stdout: 41\n7\n
module Main

-- A `failing` block elaborates speculatively and is discarded once it fails,
-- so holes (`?hole`) and escape hatches (`assert_total`, `believe_me`) inside
-- a `failing` block never enter the compiled module and must not trip the
-- source-spelling audit.

import Prelude

%default total

data Sealed : Nat -> Type where
  MkSealed : (n : Nat) -> Sealed n

-- Top-level indented failing block with holes and an undefined constructor.
failing "ForgedCtor"
  forged : Nat -> Sealed 1
  forged k = ForgedCtor ?held k

-- Top-level failing block containing both a hole and `assert_total`.
failing "Mismatch between"
  badEscape : Int
  badEscape = assert_total (the String ?escapeHole)

-- Qualified escape hatch and `believe_me` inside a failing block.
failing "Mismatch between"
  badQualified : Int
  badQualified = Builtin.assert_total (the String (believe_me ?belHole))

-- Bare failing block without an expected message substring.
failing
  bareFail : Int
  bareFail = assert_total (the String ?bareHole)

-- Braced failing block on one line.
failing "Mismatch between" { bracedFail : Int; bracedFail = assert_total (the String ?bracedHole) }

-- Failing block nested inside a namespace.
namespace Inner
  failing "Mismatch between"
    nsFail : Int
    nsFail = assert_total (the String ?nsHole)

  export
  double : Int -> Int
  double x = x + x

-- Failing block nested inside a mutual block.
mutual
  failing "Mismatch between"
    mutualFail : Int
    mutualFail = assert_total (the String ?mutualHole)

  bump : Int -> Int
  bump x = x + 1

-- Failing block nested inside a parameters block.
parameters (k : Int)
  failing "Mismatch between"
    paramFail : Int
    paramFail = assert_total (the String ?paramHole)

  addK : Int -> Int
  addK x = x + k

-- Failing blocks inside a `where` clause and a `let` block.
compute : Int -> Int
compute x =
  let failing
        letFail : Int
        letFail = assert_total (the String ?letHole)
  in addK (bump 0) (Inner.double x)
  where
    failing
      whereFail : Int
      whereFail = assert_total (the String ?whereHole)

unwrap : Sealed n -> Nat
unwrap (MkSealed n) = n

main : IO ()
main = do
  printLn (compute 20)
  printLn (unwrap (MkSealed 7))
