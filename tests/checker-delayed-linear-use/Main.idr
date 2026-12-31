-- expect-stdout: [17, 8, 22, 21, 7, 8, 2]\n
-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

%default total

-- The token crosses a Unique parameter. A scalar payload keeps ownership
-- local to the token, even when two tests use the same numeric literal.
data Tok : Type where
  MkTok : Int -> Tok

pairTok : (1 _ : Tok) -> (1 _ : Tok) -> Nat
pairTok (MkTok a) (MkTok b) = cast a + cast b

namespace BoxA
  public export
  data Box : Type where
    MkBox : Nat -> Box

  public export
  wrap : Nat -> Box
  wrap = MkBox

namespace BoxB
  public export
  data Box : Type where
    MkBox : Nat -> Box

  public export
  wrap : Nat -> BoxB.Box
  wrap = BoxB.MkBox

useBoxWith : BoxA.Box -> (1 w : Tok) -> Nat
useBoxWith (BoxA.MkBox n) (MkTok value) = n + cast value

-- Control.App-shaped: delayed ambiguous `wrap 7` captures linear `w` in its
-- ambient scope without using it; the outer call spends `w` once.
unusedAmbient : (1 w : Tok) -> Nat
unusedAmbient w = useBoxWith (wrap 7) w

-- Control.App-shaped: erased type parameter `e` alongside linear `w` and
-- delayed ambiguous `wrap 3`.
erasedTypeParam : (0 e : Type) -> (1 w : Tok) -> (0 _ : e) -> Nat
erasedTypeParam _ w _ = useBoxWith (wrap 3) w

onTok : (1 f : a -> (1 w : Tok) -> Nat) -> List a -> a -> (1 w : Tok) -> Nat
onTok f _ z w = f z w

-- Captured linear `let` used once inside a delayed retry.
capturedLetUsed : (1 w : Tok) -> Nat
capturedLetUsed w =
  onTok (\z, w' =>
    let 1 v : Tok = (case () of _ => w') in
    the (Nat -> (1 _ : Tok) -> Nat) (\k, t => useBoxWith (BoxA.MkBox k) t) z v)
    (case () of _ => [the Nat 4]) 11 w

-- Captured linear `let` unused by the delayed expression, spent outside.
capturedLetUnused : (1 w : Tok) -> Nat
capturedLetUnused w =
  let 1 v : Tok = w in
  useBoxWith (wrap 9) v

-- Mutually exclusive case branches each consume `w` once under a delayed call.
branchDelayed : Bool -> (1 w : Tok) -> Nat
branchDelayed True w = useBoxWith (wrap 1) w
branchDelayed False w = useBoxWith (wrap 2) w

-- Data.String.asList-shaped lazy indexed view with `with` and `@`-patterns.
data AsLazy : List Char -> Type where
  LNil  : AsLazy []
  LCons : (c : Char) -> {cs : List Char} -> Lazy (AsLazy cs) -> AsLazy (c :: cs)

asLazy : (cs : List Char) -> AsLazy cs
asLazy [] = LNil
asLazy (c :: cs) = LCons c (asLazy cs)

dropLeadSpaces : List Char -> List Char
dropLeadSpaces cs with (asLazy cs)
  dropLeadSpaces [] | LNil = []
  dropLeadSpaces whole@_ | LCons c rest =
    if c == ' ' then dropLeadSpaces _ | rest else whole

-- Negative: duplicate use of ambient linear `w` across delayed and outer use.
failing "There are 2 uses of linear name w'"
  badDuplicateWorld : (1 w : Tok) -> Nat
  badDuplicateWorld w =
    let 1 k : (Nat -> (1 _ : Tok) -> Nat) = \z, w' =>
          let 1 v : Tok = (case () of _ => w') in pairTok v w' in
    onTok k (case () of _ => [the Nat 1]) 1 w

-- Negative: delayed lambda drops its explicit linear argument `x` while consuming ambient `w`.
failing "There are 0 uses of linear name x"
  droppedExplicitLinear : (1 w : Tok) -> Nat
  droppedExplicitLinear w =
    let 1 k : (Nat -> (1 x : Tok) -> Nat) = \z, x => useBoxWith (wrap z) w in
    onTok k (case () of _ => [the Nat 5]) 5 (MkTok 0)

-- Negative: captured `let` alias `v` used twice.
failing "There are 2 uses of linear name v"
  capturedLetTwice : (1 w : Tok) -> Nat
  capturedLetTwice w =
    let 1 v : Tok = w in
    pairTok v v

-- Positive: splitting a declared erased scrutinee keeps it usable only in types.
0 erasedScrutineeCase : (0 b : Bool) -> Type
erasedScrutineeCase b = case b of
  True => Int
  False => Nat

-- Negative: Force on a non-delayed value must not insert AddDelay LUnknown.
failing "Forcing a non-delayed type"
  badForceNonDelayed : Bool
  badForceNonDelayed = Force True

-- Both branches must pass on the suspended argument without forcing it.
start, eager : Bool -> Inf (Stream Nat) -> Stream Nat
start True = (::) 1
start False = (::) 0
eager True = start True
eager False = \xs => Force xs
ones : Stream Nat
ones = start True ones
failing "possibly not terminating"
  loop : Stream Nat
  loop = eager False loop

-- Negative: unguarded Inf self-recursion must not pass %default total.
failing "possibly not terminating"
  badInfLoop : Type
  badInfLoop = Inf badInfLoop

data KeepTy : Type -> Unit -> Type where
  MkKeep : a -> KeepTy a u

-- Negative: non-terminating call inside a let binding's type annotation.
failing "possibly not terminating"
  badLoopInLetTy : Unit -> Unit
  badLoopInLetTy () = let x : KeepTy Unit (badLoopInLetTy ()) = MkKeep () in ()

-- Negative: erased parameter used at runtime under a delayed call.
failing "e is not accessible in this context"
  erasedParamUsed : (0 e : Nat) -> (1 w : Tok) -> Nat
  erasedParamUsed e w = useBoxWith (wrap e) w

main : IO ()
main = printLn
  [ unusedAmbient (MkTok 10)
  , erasedTypeParam Unit (MkTok 5) ()
  , capturedLetUsed (MkTok 11)
  , capturedLetUnused (MkTok 12)
  , branchDelayed True (MkTok 6)
  , branchDelayed False (MkTok 6)
  , length (dropLeadSpaces [' ', ' ', 'a', 'b'])
  ]
