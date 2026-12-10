<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [Idris] Building a size-change graph copies a let's value at every use of its variable

At Idris 2 main 708075dc5 (third_party/Idris2's gitlink), the stock Idris,
with the toolchain's series (96 to 155) and without it, builds each
definition's size-change graph from its right-hand side normalised with
every let's value put in at each use of its variable. A chain of lets,
each value using the one before twice, normalises to a term that doubles
with each let, and the check's time and memory double with it. It does
this for every definition, whatever its totality (`processDef`,
`src/TTImp/ProcessDef.idr:955-958`; the time `--timing` reports as
"Building size change graphs"). `Lets.idr`, a chain of twenty-five lets
building a shared tree, XXX; with the patch it checks in XXX
(*measured*; the inputs and the command are under **Testing**).

## Cause

*read* at 708075dc5 with the series, and *measured* with `--timing 3`.

- The size-change graph is read off the right-hand side normalised with
  `tcOnly` (`findCalls` and `findInCase`,
  `src/Core/Termination/CallGraph.idr:401` and `409`), which is
  `withArgHoles` with `tcInline` set (`src/Core/Value.idr:79-80`).
- `withArgHoles` keeps a let, its value and scope evaluated apart; but
  under `tcInline` the evaluator puts the value in instead
  (`src/Core/Normalise/Eval.idr:124-130` and `174-178`, the condition
  `(holesOnly || argHolesOnly) && not tcInline`). The value is a closure
  in the scope's local environment, and quoting the scope's normal form
  quotes it again at every use of its variable. A chain of n lets, each
  value applying a constructor to the one before twice, is quoted as a
  tree of 2^n nodes.
- `findSC` then walks that tree, every copy of every value, and `getSC`
  removes the repeated calls only at the end (`nub`, 416).
- Measured: "Building size change graphs Main.f" takes 0.116 s at a chain
  of 14 lets, 0.342 s at 16 and 1.313 s at 18, and the check's footprint
  reaches 264 MiB at 18; `%default partial` changes nothing, since the
  graph is built for every definition.

The condition's `not tcInline` came with upstream's "Keep inlining
%tcinlines under let" (0958f1fd8b, 2020): before it the let was kept there,
its scope evaluated with the variable opaque, so a `%tcinline` function
whose match needed the let's value did not reduce. Keeping the let opaque
again would bring that back, and change which programs are total; the
patch keeps the value visible to evaluation and shares it only in the
quote.

## Patch

`idris.patch`, against 708075dc5 with the series (115, 106 and 128 touch
`CallGraph.idr`; it applies after them):

- `Value.idr`: a closure `MkSharedClosure var val`, a let's variable in
  the totality checker's normal form. Evaluated, it is `val`, the let's
  value; quoted, it is `var`, the let's variable. It is the closure's
  counterpart of the evaluator's `Glued`, a term paired with its value.
- `Eval.idr`: under `tcInline` a let stays, as an `NBind` whose scope is
  evaluated with the variable bound to `MkSharedClosure arg val`, `arg`
  the variable the quote gives it. Every evaluation of the variable is the
  value's, as when the value was put in, so every reduction is as before,
  a `%tcinline` function matching on the value included. Where the
  evaluator takes a value apart, a let it kept is opened first, its scope
  evaluated with the value (`unshared`): the scrutinee of a case tree, a
  dotted one, the value forced in `TForce` and in a stuck force applied,
  and a primitive operation's arguments; an application pushes its
  arguments into the let's scope, as for every kept let.
- `Quote.idr`: an argument that is a shared closure is quoted as its
  variable, and a let's value as an argument is, so the value is quoted
  once, at its let, and a chain of values each using the one before is
  quoted as a chain. Put back in, every let gives the term the evaluator
  gave before.
- `CallGraph.idr`: the graph reads a variable a let of the normal form
  binds (one past the clause's own variables, whose lets, from `PLet`,
  the normal form leaves as variables as before) as its value, where the
  term with the value put in would show it. A use reads the calls its
  value makes, once for each guardedness the uses have: a set of the lets
  read, by their variable's level and the guardedness, and entering a
  binder forgets those at its level and above, bound by binders the walk
  has left. A value read nowhere makes no call, as before, when it was put
  in nowhere. An argument compared with the definition's patterns, and a
  case block's argument matched against its patterns, is unfolded, each
  such variable replaced by its value, as deep as a comparison with the
  patterns reads (two below the deepest pattern, a function and its
  application's head at one depth), and a let inside the argument by its
  scope with the value put in, each cut at that depth. `getSC`'s `nub`
  makes the calls a set, so a call found once where the term with the
  values put in had copies of it is the same graph.

So every definition's graph is the graph of the term the evaluator gave
before, and every definition is total, covering or partial as before.

Our type checker (compiler/checker) had the same expansion (`keepsLets`,
`src/Core/Normalise/Run.idr`, false for the totality check's evaluation,
whose lets are put in), and carries the change as its own code: the
evaluation's treatment of a let a type of three cases (puts it in, keeps
it, shares it), the shared closure beside the closure a run read, and the
call graph as above.

## Testing

On a scratch build of 708075dc5 with the series and this patch
(`make idris2-exec` by the toolchain's Idris, Chez 10.4.1, 2026-11-08, this
repository's arm64 macOS machine at load average 50 to 60 from other
agents), against the toolchain's Idris, the same source without the patch.
Each run is `idris2 --check` of a chain of n lets, `f : T` with
`x0 = L` and `xi = N x(i-1) x(i-1)`, its Chez process run directly so
that `/usr/bin/time -l` reports its peak physical footprint; a run past
6 GiB is stopped (*measured*):

XXX table

- The libraries (prelude, base, network, contrib, test, linear, papers)
  built by the patched Idris: XXX.
- upstream's own tests, by upstream's runner, in the groups that read
  totality and the `%tcinline` examples (total, termination, coverage,
  casetree, perf, with, typedd-book; basic, reg, interface, linear, data,
  evaluator): XXX.

`tests/upstream-idris-let-sharing-blowup` checks that the pinned Idris
checks `Lets.idr` and `Bound.idr` (the chain in a do block after a bind,
under the lambda `>>=` takes), each within thirty seconds; on the pin
without the patch each still reproduces. Our checker's
`tests/checker-let-sharing-blowup` compiles a program whose function
builds the chain of twenty-five lets.

## When it goes

When the Idris pin carries an upstream fix (the check then passes without
the patch), or when nothing of ours meets the shape. Until then the
bootstrap applies the patch.

## Upstreaming plan

Nothing is sent: Idris takes no contribution written with generative AI
or a coding agent (upstream/README.md, **Idris**). Whether Bjorn reports
the bug, in their own words, is their call. The patch goes when the pin
moves past upstream's fix, which
`tests/upstream-idris-let-sharing-blowup` shows by passing on an unpatched
pin.
