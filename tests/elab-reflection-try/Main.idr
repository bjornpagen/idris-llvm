-- stdin:
-- expect-stdout: first-ok\nrecovered-fail\nrecovered-type-err\nrecovered-search\n2\nid\npending:id\ninner-fallback+outer-fallback\nyes/none\nfrom-alt\n
module Main

-- Contract test for `Language.Reflection.Try` (`try`, `catch`, `(<|>)`):
-- 1. Succeeding first branch commits and skips the fallback.
-- 2. Explicit `fail` rolls back and runs the fallback.
-- 3. Type error in `check` rolls back and runs the fallback.
-- 4. Delayed proof search (`BySearch`) that fails at `solveConstraintsAfter`
--    rolls back cleanly without leaking unsolved searches into the caller.
-- 5. Speculative unification of an outer metavariable (`k = 1`) followed by
--    `fail` rolls back so the fallback can unify the same metavariable (`k = 2`).
-- 6. A stuck script blocked on an abstract heading (Grizzle's `scan`
--    pattern) falls back cleanly to `Pending`, while a known heading takes the
--    first branch (`Found`).
-- 7. Nested `try` and `catch` commit and roll back across nested branches.

import Prelude
import Language.Reflection

%language ElabReflection
%default total

%macro
tryFirstOk : Elab String
tryFirstOk = try (pure "first-ok") (pure "fallback")

%macro
tryRecoverFail : Elab String
tryRecoverFail = try (fail "intentional failure") (pure "recovered-fail")

%macro
tryRecoverTypeErr : Elab String
tryRecoverTypeErr =
  try (do _ <- check {expected = Nat} `(the String "not-a-nat")
          pure "unreachable")
      (pure "recovered-type-err")

data NoProof : Type where

needNoProof : {auto p : NoProof} -> Nat
needNoProof = 1

%macro
tryRecoverSearch : Elab String
tryRecoverSearch =
  try (do _ <- check {expected = Nat} `(Main.needNoProof)
          pure "unreachable")
      (pure "recovered-search")

data Tag : Nat -> Type where
  MkTag : (k : Nat) -> Tag k

tagVal : {0 k : Nat} -> Tag k -> Nat
tagVal (MkTag n) = n

makeOne : Tag 1
makeOne = MkTag 1

makeTwo : Tag 2
makeTwo = MkTag 2

%macro
tryRollbackMeta : {k : Nat} -> Elab (Tag k)
tryRollbackMeta =
  try (do _ <- check {expected = Tag k} `(Main.makeOne)
          fail "rollback after unifying k = 1")
      (check {expected = Tag k} `(Main.makeTwo))

public export
data Heading = MkHeading (List String)

public export
SampleHeading : Heading
SampleHeading = MkHeading ["id", "title"]

public export
hasAttr : String -> List String -> Bool
hasAttr _ [] = False
hasAttr target (a :: as) = if a == target then True else hasAttr target as

public export
data ScanResult = ScanFound | ScanMissing | ScanPending

public export
headingAttrs : Heading -> List String
headingAttrs (MkHeading attrs) = attrs

public export
scanHeading : Heading -> String -> Elab ScanResult
scanHeading h name =
  try (if hasAttr name (headingAttrs h) then pure ScanFound else pure ScanMissing)
      (pure ScanPending)

data Col : (0 h : Heading) -> String -> Type where
  MkCol : (label : String) -> Col h n

colLabel : Col h n -> String
colLabel (MkCol s) = s

data Row : (0 h : Heading) -> Type where
  MkRow : Row h

colPending : (n : String) -> Col h n
colPending n = MkCol ("pending:" ++ n)

%macro
col : {h : Heading} -> Row h -> (n : String) -> Elab (Col h n)
col _ n = do
  res <- scanHeading h n
  nT <- quote n
  case res of
    ScanFound => check `(Main.MkCol ~(nT))
    ScanMissing => fail ("missing attribute: " ++ n)
    ScanPending => check `(Main.colPending ~(nT))

withKnownRow : (Row SampleHeading -> Col SampleHeading "id") -> Col SampleHeading "id"
withKnownRow f = f MkRow

withAbstractHeading : {h : Heading} -> Row h -> Col h "id"
withAbstractHeading r = col r "id"

%macro
tryNested : Elab String
tryNested =
  try (do a <- try (fail "inner") (pure "inner-fallback")
          b <- try (try (pure "committed") (pure "unused") *> fail "outer-rollback")
                   (pure "outer-fallback")
          pure (a ++ "+" ++ b))
      (pure "unexpected")

%macro
tryCatchHelper : Elab String
tryCatchHelper = do
  a <- catch (pure "yes")
  b <- catch (fail {a = String} "no")
  pure (maybe "none" id a ++ "/" ++ maybe "none" id b)

%macro
tryAlt : Elab String
tryAlt = fail "left" <|> pure "from-alt"

main : IO ()
main = do
  putStrLn tryFirstOk
  putStrLn tryRecoverFail
  putStrLn tryRecoverTypeErr
  putStrLn tryRecoverSearch
  putStrLn (show (tagVal tryRollbackMeta))
  putStrLn (colLabel (withKnownRow (\r => col r "id")))
  putStrLn (colLabel (withAbstractHeading {h = SampleHeading} MkRow))
  putStrLn tryNested
  putStrLn tryCatchHelper
  putStrLn tryAlt
