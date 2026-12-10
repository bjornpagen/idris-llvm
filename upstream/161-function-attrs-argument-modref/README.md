<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [FunctionAttrs] A call's argument memory effects are given to every pointer argument

On llvm main at the pin (71653467f) and on main as of 2026-11-08, whose
`FunctionAttrs.cpp` has the same `addArgLocs`, a function's inferred
`memory` attribute takes a call's argument-memory effects
(`CallME.getModRef(IRMemLocation::ArgMem)`, the effects through all its
pointer arguments together) as the effects through each of its pointer
arguments (`llvm/lib/Transforms/IPO/FunctionAttrs.cpp`, `addArgLocs`). A call
that reads through one argument and writes through another is taken to
write through both, whatever the callee's parameters say: its `readonly`
parameter's argument is counted as written. The caller's own pointer that
it only passes to be read is then `memory(argmem: readwrite)` though
FunctionAttrs itself infers it `readonly`. No pull request or issue
upstream changes it (searched 2026-11-08: #235568 keeps the blanket
ModRef for calls into the SCC; #227191 reads per-argument ModRef in
BasicAA, not here).

What needs it in this repository: the runtime's effects are held to their
declarations by what LLVM infers of the prepared runtime
(`tests/runtime-effects`). `idris_rt_str_to_int` reads its string through
`readNumeral`'s helpers, which take a pointer into the string (`readonly`)
and an out-parameter to the caller's local (`writeonly`), so it is
inferred `memory(argmem: readwrite)` while it writes nothing a caller
sees, and the test reports a write its declaration rightly does not state.

## Reproduce

`reads.ll`, through the toolchain's `opt -passes=function-attrs -S`:
`@reads` passes its argument to `@fill`'s `readonly` parameter and a local
to its `writeonly` one, and is inferred `memory(argmem: readwrite)`.

## The fix

`addArgLocs` intersects the call's argument ModRef with what each
argument's parameter allows, `AAR.getArgModRefInfo(Call, ArgIdx)` (BasicAA
reads the call site's and the callee's `readonly`, `writeonly` and
`readnone`), before it records the access. Sound: a parameter attribute
bounds every access through that argument. The patch's lit test,
`llvm/test/Transforms/FunctionAttrs/argmem-per-argument.ll`: `@reads` is
`memory(argmem: read)`, and `@writes`, which passes its own pointer to the
`writeonly` parameter, stays `memory(argmem: write)`.

## Upstreaming

To llvm/llvm-project as a pull request `[FunctionAttrs] Bound a call's
argument memory effects by each argument's parameter` with the lit test
above (`llvm/test/Transforms/FunctionAttrs`), reviewers from
FunctionAttrs' recent history (nikic, fhahn). Status: not sent (upstream/README.md:
sending is separate, by a human).

## Retire

When the pin's `addArgLocs` bounds each argument by its parameter.
