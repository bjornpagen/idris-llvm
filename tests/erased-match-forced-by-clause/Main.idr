-- case: one	x\n	Just ["#0", "#0"]\n["b", "a", "c"]\n[1, 2] N 7\nNothing\nJust 1\n
-- case: three	xyz\n	Nothing\n[]\n[2] V\nNothing\nJust 3\n
-- case: two	xy\n	Just ["#1", "#0"]\n["c", "a", "b"]\n[2] V\nNothing\nJust 2\n
-- case: zero		Just ["#0"]\n["a", "b", "c"]\n[1, 2] V\nNothing\nJust 0\n
module Main

import Prelude
import Data.Fin

-- An erased value a constructor binds, which the tree matches beside a
-- default for the clauses after: the type it has there is only a list's
-- or a natural's, but the patterns on runtime values above the match
-- force it. Under the constructor's alternative the tree reaches the clause
-- that took the value apart, at once or through matches on runtime values
-- that name every constructor, so that clause's patterns on runtime values
-- all hold there, and its pattern on the erased value holds with them. The
-- shapes of the checker's `removeArgVars` (the element's type fixes
-- `Loc`'s scope), `shuffleVars` (the runtime index fixes the proof, and
-- the proof the clause's scope) and `popped` (`Refl` and the cons fix the
-- scope), and base's `strengthen` (the bound fixes `FZ`'s and `FS`'s).
-- Every value is built from the input's length.

%default total

data IsVar : a -> Nat -> List a -> Type where
  First : IsVar n Z (n :: ns)
  Later : IsVar n i ns -> IsVar n (S i) (m :: ns)

isVar : (i : Nat) -> (vs : List Nat) -> Maybe (n ** IsVar n i vs)
isVar Z (v :: _) = Just (v ** First)
isVar (S k) (_ :: vs) = map (\(n ** p) => (n ** Later p)) (isVar k vs)
isVar _ [] = Nothing

dropLater : IsVar n (S k) (m :: ns) -> IsVar n k ns
dropLater (Later p) = p

-- removeArgVars: every reference to the outermost variable goes, and the
-- others move out one; any other term refuses.
data Tm : List Nat -> Type where
  Loc : (idx : Nat) -> (0 p : IsVar name idx vs) -> Tm vs
  Lit : Nat -> Tm vs

removeVars : List (Tm (n :: vs)) -> Maybe (List (Tm vs))
removeVars [] = pure []
removeVars (Loc (S k) p :: args) = do
  args' <- removeVars args
  pure (Loc k (dropLater p) :: args')
removeVars (Loc Z p :: args) = removeVars args
removeVars (a :: args) = Nothing

shown : Tm vs -> String
shown (Loc i _) = "#" ++ show i
shown (Lit k) = show k

locAt : (vs : List Nat) -> Nat -> Tm vs
locAt vs i = case isVar i vs of
  Just (_ ** p) => Loc i p
  Nothing => Lit i

-- shuffleVars: the column at a position moved first, the clause unchanged
-- at position 0.
dropIsVar : (ns : List a) -> {idx : Nat} -> (0 p : IsVar name idx ns) -> List a
dropIsVar (_ :: xs) First = xs
dropIsVar (n :: xs) (Later p) = n :: dropIsVar xs p

data Pats : List Nat -> Type where
  Nil : Pats []
  (::) : String -> Pats ns -> Pats (n :: ns)

getPat : {idx : Nat} -> (0 el : IsVar nm idx ps) -> Pats ps -> String
getPat First (x :: xs) = x
getPat (Later p) (x :: xs) = getPat p xs

dropPat : {idx : Nat} -> (0 el : IsVar nm idx ps) -> Pats ps -> Pats (dropIsVar ps el)
dropPat First (x :: xs) = xs
dropPat (Later p) (x :: xs) = x :: dropPat p xs

data Clause : List Nat -> Type where
  MkClause : List Nat -> Pats todo -> Nat -> Clause todo

shuffle : {idx : Nat} -> (0 el : IsVar nm idx todo) -> Clause todo -> Clause (nm :: dropIsVar todo el)
shuffle First orig@(MkClause pvars lhs pid) = orig
shuffle el (MkClause pvars lhs pid) = MkClause pvars (getPat el lhs :: dropPat el lhs) pid

pats : Clause todo -> List String
pats (MkClause _ ps _) = go ps
  where
    go : Pats ns -> List String
    go [] = []
    go (p :: ps) = p :: go ps

-- popped: a scope's cover, from below its binder.
data Thin : List a -> List a -> Type where
  Refl : Thin xs xs
  Drop : Thin xs ys -> Thin xs (y :: ys)
  Keep : Thin xs ys -> Thin (x :: xs) (x :: ys)

data Term : List Nat -> Type where
  V : Term (x :: xs)
  N : Nat -> Term xs

Covered : (List Nat -> Type) -> List Nat -> Type
Covered t vars = (kept : List Nat ** (Thin kept vars, t kept))

popped : {vars : List Nat} -> Covered Term (x :: vars) -> (kept : List Nat ** (Thin kept vars, Term (x :: kept)))
popped (_ ** (Refl, sc)) = (vars ** (Refl, sc))
popped (kept ** (Drop th, sc)) = (kept ** (th, N 7))
popped ((_ :: kept) ** (Keep th, sc)) = (kept ** (th, sc))

describe : (kept : List Nat ** (Thin kept vars, Term (x :: kept))) -> String
describe (kept ** (_, V)) = show kept ++ " V"
describe (kept ** (_, N k)) = show kept ++ " N " ++ show k

covered : Nat -> Covered Term [0, 1, 2]
covered Z = ([0, 1, 2] ** (Refl, V))
covered (S Z) = ([1, 2] ** (Drop Refl, N 3))
covered _ = ([0, 2] ** (Keep (Drop Refl), V))

-- Each function at the input's length: the reference it removes, the
-- column it moves first, the cover it pops, and the bound it strengthens
-- by one.
main : IO ()
main = do
  line <- getLine
  let k = length line
  printLn (map (map shown) (removeVars [locAt [0, 1, 2] k, locAt [0, 1, 2] 0, locAt [0, 1, 2] 1]))
  printLn (case isVar k [5, 6, 7] of
             Just (_ ** el) => pats (shuffle el (MkClause [] ["a", "b", "c"] 0))
             Nothing => [])
  putStrLn (describe (popped {x = 0} {vars = [1, 2]} (covered k)))
  printLn (map finToNat (strengthen {n = k} last))
  printLn (map finToNat (strengthen {n = S k} (weaken last)))
