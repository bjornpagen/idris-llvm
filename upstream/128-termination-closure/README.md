<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [Idris] A termination check closes over every path of what it reaches, again for each function

At Idris 2 main 89ba32eb (third_party/Idris2's gitlink), with the
toolchain's series, `calcTerminating` (`src/Core/Termination/SizeChange.idr`)
checks a function in two steps. It walks every unchecked function the
function reaches through calls, then closes the size-change graphs of all
their calls under composition: for every pair of reached functions, every
distinct graph of every path between them. It reads only the graphs from a
function back to itself (`findLoops`), and only the function asked about
gets a verdict (`checkTerminating`). Two costs follow, and they multiply:

- the closure grows with the square of what is reached, and more. Yet a
  path from a function back to itself never leaves its strongly connected
  component, so a call between two components is on no loop;
- the next function that reaches the same code walks it and closes it
  again: each function of a mutual block, and each of its case blocks,
  pays for the whole block.

*measured*: the stock host builds this compiler's frontend (two hosts,
D116 to D118). On main f0a56a761 its `Translate/Terms.idr`, whose
28-function mutual block recurses on an accessibility proof, takes 598 s
of the package's build (TTC write times, 04:52:14 to 05:02:12; stock U127,
arm64 macOS, loaded machine). By the stock Idris's own timings (`--timing
3`, the module checked alone over its imports' TTCs): 462 s elaborating
it, 448.5 s of them in the totality check, which runs `Checking
Termination` for 489 functions. Five functions of the mutual block take
most of it: applyDefined 295.0 s, applyHead 43.0 s, applyOver 29.4 s,
applySaturated 26.4 s and applyVariable 20.6 s. Each closes the block's
graphs again.

This was first recorded as report 21 (termination-closure). It carried no
patch, because the stock Idris then built only stage 0 and the
benchmarks' baseline, which never met the bug, and the fix lived in our
type checker; K05 culled the report on that ground. D116 to D118 made the
stock Idris the bootstrap host of our own Idris: it builds the checker,
the frontend and the test runner, and the frontend's mutual blocks meet the
bug on every build. That revives it, as a patch.

## Cause

*read* at 89ba32eb: `calcTerminating` runs `transitiveClosure` over every
call `initWork` collected, and `checkTerminating` records a verdict for
`n` alone.

## Patch

`idris.patch`, against 89ba32eb with 106 applied, is the smaller fix that
our type checker carried from 96bea9f1:

- `insideComponents` finds the strongly connected components of the
  collected calls (Tarjan's algorithm) and keeps the calls inside one. The
  closure over them holds exactly the graphs from a function to one of its
  own component that the closure over every call holds, found in the same
  order. So every verdict, and every message's call path, is unchanged.
- `settle` records as terminating each function a successful search
  visited whose verdict no later check could change: every name it refers
  to (with its case blocks', as `totRefs` reads them) is terminating
  already, a primitive, or settled by the same search.

## Testing

*measured*, the stock Idris built by tools/bootstrap.sh's idris step from
89ba32eb with the toolchain's series and this patch (it built itself and its
libraries with it), arm64 macOS, load average 15 to 50:

- `Reach.idr` (a chain of 240 covering functions, 25 total callers):
  unpatched 101.9 s (100.3 s user), patched 0.80 s.
- `Translate/Terms.idr` of main f0a56a761, the frontend package built whole with `--timing 3`: its
  termination checking 448.5 s unpatched, 166.4 s patched (the sum of its `Checking Termination` lines).
  applyDefined took 295.0 s and now 100.0 s, the component's one closure. applyHead went 43.0 to 20.1 s,
  applyOver 29.4 to 12.5, applySaturated 26.4 to 9.5 and applyVariable 20.6 to 9.3.
- Upstream's own tests in the groups basic, casetree, coverage, error,
  evaluator, failing, interface, linear, perf, reg, termination, total and
  with, run as upstream's runner runs them: 390 of 392 pass, as on the
  unpatched build (the toolchain's, every patch but this one), the same
  two failing with the same output on both: `casetree/heuristics001`
  (105's) and `evaluator/spec001`, whose node output for `Main.main` is a
  lazily built closure where upstream's expected file has the
  straight-line function.
- `tests/upstream-termination-closure` checks `Reach.idr` within 20 s:
  the patched build in under 1 s, while the unpatched one is still
  checking when the limit stops it.

## When it goes

When the Idris pin carries upstream's own fix: the check then passes
without the patch. Our type checker (compiler/checker) does not need it,
since it searches each component once and settles what it visited.

## Upstreaming plan

Nothing is sent: Idris takes no contribution written with generative AI
or a coding agent (upstream/README.md, **Idris**). Whether Bjorn reports
the bug, in their own words, is their call. The patch goes when the pin
moves past upstream's fix, which `tests/upstream-termination-closure`
shows by passing on an unpatched pin.
