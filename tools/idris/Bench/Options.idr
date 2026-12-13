-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Bench.Options

import Data.List
import Data.List1
import Data.String

%default total

public export
record Options where
  constructor Settings
  suite : String
  selected, compilers : List String
  jobs, runs, warmups, slow, timeout, chez, compile : Nat
  work, recordDir : String
  prebuilt, report : Maybe String

export
defaults : Options
defaults = Settings "all" [] ["idris-llvm","c","rust"] 1 3 1 5 600 300 300
                    "build/bench" "" Nothing Nothing

-- Inventory is independent of local files. A missing executable or input
-- must show up in the requested group, including on a prebuilt-only host.
public export
Spec : Type
Spec = (String, String, String)

inventory : List Spec
inventory =
  [ ("binary-trees", "official", "Allocate, walk, and free perfect binary trees (Perceus / snmalloc)")
  ,     ("fannkuch-redux", "official", "Indexed prefix-reversal permutation search over unboxed buffers")
  ,     ("fasta", "official", "Generate ALU and cumulative-probability random DNA sequences")
  ,     ("k-nucleotide", "official", "Count k-mer frequencies in 125M DNA bases via resizing hash table")
  ,     ("mandelbrot", "official", "Render 16000x16000 Mandelbrot PBM bitmap (50 iterations/pixel)")
  ,     ("n-body", "official", "Symplectic Euler 5-body solar system integration (50M steps)")
  ,     ("pidigits", "official", "Unbounded streaming spigot for 10,000 digits of pi (GMP bigints)")
  ,     ("regex-redux", "official", "Compiled byte-buffer DFA regex matching and replacement on 50 MB DNA")
  ,     ("reverse-complement", "official", "Reverse-complement 250 MB FASTA DNA stream in 60-byte lines")
  ,     ("spectral-norm", "official", "Power-method eigenvalue of infinite matrix A (N=5500)")
  ,     ("fannkuch-linear", "variant", "fannkuch-redux over quantity-1 linear vectors (Linear.Vec)")
  ,     ("fasta-redux", "variant", "fasta using a precomputed 139,968-entry residue lookup table")
  ,     ("spectral-norm-linear", "variant", "spectral-norm in %default total code over pure typed Array")
  ,     ("chameneos-redux", "algorithms", "Color-complementing creature meeting simulation (6M meetings)")
  ,     ("meteor-contest", "algorithms", "Exact-cover hex board tiling search (2098 solutions)")
  ,     ("thread-ring", "algorithms", "Token passing around a 503-node ring (50M hops)")
  ,     ("qsort", "algorithms", "In-place linear quicksort across random arrays")
  ,     ("rbtree", "algorithms", "Persistent red-black tree insertion with FBIP reuse (4.2M ops)")
  ,     ("rbtree-ck", "algorithms", "Checkpointed red-black tree updates stressing RC sharing")
  ,     ("unionfind", "algorithms", "Disjoint-set union-find with path compression (3M elements)")
  ,     ("nqueens", "algorithms", "Backtracking N-Queens solver (N=13)")
  ,     ("cfold", "algorithms", "Algebraic constant-folding tree pass (depth 20)")
  ,     ("deriv", "algorithms", "Symbolic differentiation and simplification (10 rounds)")
  ,     ("json-bytes", "parsing", "Zero-copy linear byte-handle parser combinators (Linear.Parser)")
  ,     ("json-comb", "parsing", "Monadic parser combinator benchmark on 200k JSON/expr lines")
  ,     ("json-hand", "parsing", "Hand-written recursive-descent JSON and expression parser")
  ,     ("json-linear", "parsing", "Quantity-1 linear parser combinators over 200k lines")
  ,     ("json-lines", "parsing", "Synthetic JSON and arithmetic expression workload generator")
  ,     ("mandelbrot-count", "micro", "Scalar Mandelbrot set pixel membership count (2000x2000)")
  ,     ("collatz", "micro", "Longest Collatz chain search up to 3,000,000")
  ,     ("harmonic", "micro", "Harmonic and alternating series partial sums (200M terms)")
  ,     ("ack", "micro", "Ackermann function A(3, 10) stressing deep recursion")
  ,     ("fib", "micro", "Recursive Fibonacci fib(38)")
  ,     ("tak", "micro", "Takeuchi tri-recursive function (1000 rounds)") ]

export
select : Options -> Either String (List Spec)
select o = do
  suite <- case o.suite of
    "all" => Right inventory
    "official" => Right (filter (\(_,cat,_) => cat == "official") inventory)
    "unofficial" => Right (filter (\(_,cat,_) => cat /= "official") inventory)
    _ => Left "expected official, unofficial or all"
  if null o.selected then Right suite else for (nub (reverse o.selected)) $ \name =>
    maybe (Left ("unknown benchmark " ++ name)) Right (find (\(n,_,_) => n == name) inventory)

set : Options -> String -> String -> Either String Options
set o "--prebuilt-dir" s = Right ({prebuilt := Just s} o)
set o "--from-json" s = Right ({report := Just s} o)
set o "--record" s = Right ({recordDir := s} o)
set o "--build-dir" s = Right ({work := s} o)
set o "--suite" s = Right ({suite := s} o)
set o "--compilers" s =
  let cs = nub (map trim (forget (split (== ',') s))) in
  if all (\c => elem c ["idris-llvm","c","rust","chez"]) cs
     then Right ({compilers := cs} o) else Left "expected idris-llvm,c,rust,chez"
set o flag s = do
  Just n <- pure (parsePositive {a=Nat} s) | _ => Left ("invalid " ++ flag)
  when (n == 0 && not (elem flag ["--warmups","--chez-timeout"])) (Left (flag ++ " must be positive"))
  case flag of
    "--jobs" => Right ({jobs := n} o)
    "--warmups" => Right ({warmups := n} o)
    "--runs" => Right ({runs := n} o)
    "--timeout" => Right ({timeout := n} o)
    "--slow-threshold" => Right ({slow := n} o)
    "--chez-timeout" => Right ({chez := n} o)
    "--build-timeout" => Right ({compile := n} o)
    _ => Left ("unknown flag " ++ flag)

export
options : Options -> List String -> Either String Options
options o [] = Right o
options o (x :: xs) =
  if not (isPrefixOf "-" x) then options ({selected := x :: o.selected} o) xs
  else case xs of
    v :: vs => do next <- set o x v; options next vs
    [] => Left ("missing argument for " ++ x)
