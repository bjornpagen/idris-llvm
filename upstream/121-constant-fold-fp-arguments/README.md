<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [llvm] `canConstantFoldCallTo` reads a callee's arguments as an array of `Value*` when FP call folding is disabled

On llvm main at 416f328b (the pin) and on main on 2026-10-25 (*read*:
`llvm/lib/Analysis/ConstantFolding.cpp` as fetched that day carries the
same lines), `canConstantFoldCallTo`'s `-disable-fp-call-folding` check
builds its operand array as
`ArrayRef<Value *>((Value *const *)(F->arg_begin()), F->arg_size())`.
A function's arguments are not an array of `Value*`: they are
`Argument` objects (a declaration has none), so the array reads the
objects' bytes as pointers. Any direct call the simplifier tries to
fold whose return type is not floating-point (the helper short-circuits
on a floating-point return) then dereferences garbage and segfaults.

idris-mlir's driver passes `--disable-fp-call-folding` on every
invocation ("LLVM's constant folder never calls the compiling
machine's libm", `foreign/idr/lib/Driver/Main.cpp`), so its first
`--prepare-runtime` (the default O3 pipeline over the linked runtime)
crashed in `EarlyCSE` simplifying a call in simdutf.

## Reproduce

`fp-fold.ll`: a direct call to a declared `i32 (double)` function with
a constant argument.

```
opt --disable-fp-call-folding -passes=early-cse fp-fold.ll -o /dev/null
```

At the pin this segfaults in `canConstantFoldCallTo`; without the flag,
and with the patch either way, it exits clean (*measured* on this
machine, 2026-10-25: crash with the flag at the pin, clean without).

## Patch

`llvm.patch`: the check asks only for types, so it reads them where
they live. `anyTypeContainsFP` takes parameter *types*; the call site
passes `F->getFunctionType()->params()`, and the intrinsic folder,
whose operands are the constants it holds, asks each constant's type
directly. No answer changes where the old code did not crash: for a
defined callee the argument types are the function type's parameter
types.

## Upstreaming plan

Status: carried (2026-10-25); not filed.

- Where: one pull request to llvm/llvm-project,
  `[ConstantFolding] Read parameter types, not arguments, in the
  -disable-fp-call-folding check`, against
  `llvm/lib/Analysis/ConstantFolding.cpp`.
- Upstream test: `fp-fold.ll` as a lit test under
  `llvm/test/Transforms/EarlyCSE/` (or `InstSimplify`), run with
  `-disable-fp-call-folding`, expecting no crash and the call unfolded.
- Checked by tests/upstream-constant-fold-fp-arguments.
