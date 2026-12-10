-- expect: escape hatch, line 63
-- message: Builtin.assert_smaller
-- A view of terms and its helper for applications, in the shape of base's
-- Deriving.Traversable (typeView, typeAppView): a clause names its argument
-- by an as-pattern, `t@(App _ (App l1 f arg1) arg2)`, writes a wildcard
-- inside it, and calls the helper back on a part it asserts smaller than
-- `t`. The helper calls the view on its own arguments, so the view's
-- termination rests on that assertion. A wildcard is left to unification;
-- the left-hand side is still the term the clause wrote, which the
-- termination check reads, with nothing inside the as-pattern that keeps
-- it from finding the asserted part smaller than `t`. The assertion is the
-- user's escape hatch, refused where the program reaches it. Idris checks
-- totality first and refuses a definition it cannot prove total with its
-- own message, so this refusal, the only error, says the check found the
-- view total. The near program writes the part as the subterm it is, with
-- no assertion, and is total by the same reading of the as-pattern.
module Main

import Prelude

%default total

data Loc = NoLoc | At Nat

-- Two variables the same, with the proof.
same : (a, b : Nat) -> Maybe (a = b)
same Z Z = Just Refl
same (S a) (S b) = map (\prf => cong S prf) (same a b)
same _ _ = Nothing

data Term = Var Nat | App Loc Term Term | Ty Loc

data FreeOf : Nat -> Term -> Type where
  IsFree : FreeOf a t

data Holds : (x : Nat) -> Term -> Type where
  Here : Holds x (Var x)
  Under : FreeOf x f -> Holds x arg -> Holds x (App l f arg)

parameters (x : Nat)

  View : Term -> Type
  View t = Either (Holds x t) (FreeOf x t)

  view : (t : Term) -> Either String (View t)

  appView : {l : Loc} -> {f : Term} -> FreeOf x f -> (arg : Term) ->
            Either String (View (App l f arg))
  appView {l, f} fo arg = do
    va <- view arg
    case va of
      Left h => pure (Left (Under fo h))
      Right _ => do
        Right _ <- view f
          | Left _ => Left "the function holds it"
        pure (Right IsFree)

  view (Var y) = case same x y of
    Just Refl => pure (Left Here)
    Nothing => pure (Right IsFree)
  view t@(App _ (App l1 f arg1) arg2) = do
    va1 <- view arg1
    case va1 of
      Right _ => appView {f = assert_smaller t (App _ f arg1)} IsFree arg2
      Left _ => Left "a binary application holds it"
  view (App _ f arg) = appView IsFree arg
  view (Ty _) = pure (Right IsFree)

describe : Either String (Either a b) -> String
describe (Left e) = "refused: " ++ e
describe (Right (Left _)) = "holds"
describe (Right (Right _)) = "free"

main : IO ()
main = do
  putStrLn (describe (view 0 (App NoLoc (Var 1) (Var 0))))
  putStrLn (describe (view 0 (App (At 3) (App NoLoc (Var 2) (Var 3)) (Ty NoLoc))))
  putStrLn (describe (view 0 (App NoLoc (Var 0) (Var 3))))
  putStrLn (describe (view 0 (App NoLoc (App NoLoc (Var 2) (Var 0)) (Ty NoLoc))))
