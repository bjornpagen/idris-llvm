-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| upstream/179-idris-quote-solved-holes's reproducer: a macro quotes a
||| value built from its string argument, whose literal's FromString
||| instance is a solved metavariable, and checks the quoted term. Quote
||| reads back with no definitions unfolded, under which a solved
||| metavariable whose solution is not a simple term stays a metavariable,
||| reflected as the named hole `?__con`; `long`'s term names it once per
||| character, and checking it fails "Main.__con is already defined".
||| Patched, Quote reflects a solved metavariable as its solution, and
||| `idris2 --check Reproducer.idr` passes.
module Main

import Language.Reflection

%language ElabReflection
%default total

public export
data R : Type where
  Lit : Char -> R
  Cat : R -> R -> R

public export
build : List Char -> R
build [] = Lit 'z'
build [c] = Lit c
build (c :: cs) = Cat (Lit c) (build cs)

public export
record P where
  constructor MkP
  src : String
  tree : R

%macro
lit : String -> Elab P
lit s = do
  srcT <- quote s
  treeT <- quote (build (unpack s))
  check `(Main.MkP ~(srcT) ~(treeT))

short : P
short = lit "abc"

long : P
long = lit "abcdefghij"
