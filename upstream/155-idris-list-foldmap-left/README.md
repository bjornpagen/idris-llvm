<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [Idris] The Prelude's `foldMap` on a List is a left fold, so `concat` of n lists is quadratic

At Idris 2 main 708075dc52 (third_party/Idris2's gitlink, 2026-11-03),
`libs/prelude/Prelude/Types.idr`'s `Foldable List` overrides the
interface's `foldMap` (a right fold, `foldr ((<+>) . f) neutral`) with a
left fold:

    foldMap f = foldl (\acc, elem => acc <+> f elem) neutral

(*read*; added with `foldMap` itself, 24f7c9d5be, #1483, 2021; upstream
main after the pin not read). `concat` is `foldMap id` and `concatMap` is
`foldMap`, so over a List both build `((x1 <+> x2) <+> x3) <+> ...`. For
the monoids whose `<+>` copies its left operand (a List's `++`, a
String's `++` when Chez's `%transform` of `concat` to `fastConcat` does not
fire, as it does not through `concatMap` or a polymorphic caller), each
step copies the whole result so far: `concat` of n pieces copies n^2/2
elements where a right fold copies n.

The program of `tests/prelude-concat-copies-each-piece-once` (its
`Main.idr`), run by the toolchain's stock Idris on Chez
(`idris2 --exec main`), counts the copies with a semigroup whose `<+>`
adds its left operand's size to a count, over n one-element pieces, and
prints (*measured*, 2026-11-06)

    1000 pieces: 499500 copied
    2000 pieces: 1999000 copied

where a right fold copies 1000 and 2000 (its `cases/no-input/expected-stdout`).

This repository's own Idris holds about 300 calls of `concat`,
`concatMap` and `foldMap`, most over Lists (the frontend, the
specification's generator, the checker), each quadratic in what it joins;
the self compile's frontend, which the stock host builds, runs the
frontend's and the checker's.

## Cause

The override was written as a left fold, presumably for a tail-recursive
loop over long lists; for a monoid that copies its left operand it makes
every step copy the result so far. A right fold copies each element's
value once, combined in front of the rest, and the elements are combined
in the same order, so the result is the same for every lawful monoid.

## Patch

`idris.patch`, against 708075dc52 with this repository's earlier Idris
patches (none of which touches `libs/prelude/Prelude/Types.idr`): the
List's `foldMap` is the right fold `foldr (\elem, acc => f elem <+> acc)
neutral`, the interface's default spelled out with why. Under eager
evaluation every element's `f` is applied either way, so a crash or a
loop in one still happens; only the order of the applications may differ
where the backend evaluates a call's arguments right to left, which a
program can see only as which of two failing elements fails first. The
fold's depth is the list's length: Chez grows its stack, and idris-llvm
keeps a recursion's depth on its frame stacks.

The patch is to the stock Idris's Prelude, which the bootstrap builds
(step `idris`) and which every stage-0 build of ours reads; the step keeps
its patched source beside what it built (tools/toolchain.sh
`idris_export`), and the frontend's prefix, the prelude and base
idris-llvm compiles programs against, is made from that export
(compiler/CMakeLists.txt's `IDRIS_SOURCE`), so both hosts compile against
one Prelude and a patch to `libs/` reaches both. Rebuilding with it
rebuilds the stock Idris (the `idris` step: Idris bootstraps itself on
Chez, then its libraries), everything the stock host builds (the checker,
the specification, the libraries, the frontend and the test runner, whose
TTCs depend on the Prelude's) and the frontend's prefix. LLVM, Chez and
the runtime's libraries are untouched.

## Testing

`tests/upstream-idris-list-foldmap-left` runs the program with the stock
Idris, and `tests/prelude-concat-copies-each-piece-once` compiles it with
idris-llvm; both require its output to be the test's expected output: the
lists and strings joined as before, and twice the pieces copying twice as
many. Until the toolchain is rebuilt with the patch both report the left
fold.

## When it goes

When the Idris pin's List `foldMap` is a right fold (the check then passes
without the patch). Until then the bootstrap applies the patch.

## Upstreaming plan

Nothing is sent: Idris takes no contribution written with generative AI
or a coding agent (upstream/README.md, **Idris**). Whether Bjorn reports
it, in their own words, is their call: the report is this file's first
two sections with that program. The patch is kept until the pin moves
past an upstream change that makes it unneeded.
