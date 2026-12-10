<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [AArch64] A call of a function that pops its own stack arguments reserves less than the callee pops

On llvm main at 71653467 (the pin), a function whose calling convention
makes it pop its incoming stack arguments (`tailcc`, `swifttailcc`,
`fastcc` under `-tailcallopt`) takes their area rounded up to 16 bytes and
may use all of it for its own tail calls: `LowerFormalArguments`
(`llvm/lib/Target/AArch64/AArch64ISelLowering.cpp`) force-aligns
`StackArgSize`, records it as `ArgumentStackToRestore` and
`BytesInStackArgArea`, and says "Our own callers will guarantee the space
is free by giving an aligned value to CALLSEQ_START". `LowerCall` does not:
for a call that is not a tail call it gives `CALLSEQ_START` the unaligned
size of the arguments, and only `CALLSEQ_END`'s callee-pop amount the
aligned one (`ADJCALLSTACKDOWN 24, 0` ... `ADJCALLSTACKUP 24, 32` for 24
bytes of stack arguments). GlobalISel's `AArch64CallLowering::lowerCall`
does the same. Frame lowering reserves 24 bytes of outgoing arguments and
lays the caller's own stack objects from there, so one of them can sit at
`[sp+24, sp+32)`, inside the callee's area. When the callee then tail-calls
a function with fewer stack arguments, that function's frame begins at the
top of the whole area, and its frame record lands on the caller's object.

## Reproduce

With the toolchain's llc, the test in `llvm.patch`
(`llvm/test/CodeGen/AArch64/tailcc-callee-pop-reserved-area.ll`): `@keeps`
keeps a local across a call of `@pops`, a `tailcc` function of eleven i64
arguments whose last three come on the stack. Under SelectionDAG and
GlobalISel the call is `ADJCALLSTACKDOWN 24, 0` and `ADJCALLSTACKUP 24, 32`;
for arm64 Darwin the local is stored at `[sp, #24]`, the call followed by
`sub sp, sp, #32`.

`callee-pop-reserved-area.mlir`, in the LLVM dialect alone: `@main` keeps a
volatile slot across a call of such a function, which tail-calls one with
no stack argument that calls the C library (so it saves its frame record).
Compiled by idris-mlir for arm64 macOS, `@main`'s slot is at `[sp, #24]`
and reads back the return address: the program exits 1 instead of 0.

In the compiler, every function of the program takes `tailcc` (idr-lower,
`foreign/idr/lib/Conversion/Lower/Functions.cpp`). idr-frames' wrapper of
a component on frames pushes a base frame holding the address of a slot of
its own and calls the component's run, not in tail position. In the test
every-show-export a run of `(.)` took twelve arguments, eleven once LLVM's
dead-argument elimination dropped one, so three on the stack: LLVM laid the
wrapper's slot (inlined into `show_Show_Char`) at `[sp, #24]`, the run
tail-called its continuation and its resume, which take no stack argument,
and the resume, writing the component's result through the base frame's
slot, wrote it over its own saved return address and returned into the
heap: SIGBUS before the program printed anything (the build linked with
the checked runtime; the one linked with the normal runtime laid its frames
otherwise and ran).

## Expected

A call of a function that pops its own stack arguments reserves the area
the callee pops, the arguments' size rounded up to 16 bytes, and no stack
object of the caller lies in it.

## The fix

`llvm.patch`: `LowerCall` rounds `NumBytes` up to the stack alignment for
a call that is not a tail call of a callee that restores the stack, so
`CALLSEQ_START`, `CALLSEQ_END` and the callee-pop amount agree;
`AArch64CallLowering::lowerCall` gives `ADJCALLSTACKDOWN` and
`ADJCALLSTACKUP` the same rounded size. It adds
`llvm/test/CodeGen/AArch64/tailcc-callee-pop-reserved-area.ll`: the call is
`ADJCALLSTACKDOWN 32, 0` and `ADJCALLSTACKUP 32, 32` under SelectionDAG and
GlobalISel, and on Darwin no access of `@keeps` is at `[sp, #24]`.

## Patch

`llvm.patch`, applied by tools/bootstrap.sh after
`30-aarch64-sibcall-callee-pop`; checked by
tests/upstream-aarch64-callee-pop-reserved-area (the program exits 0: the
slot holds what `@main` stored and the stack pointer is where it was).

## Upstreaming plan

An issue and a PR to llvm/llvm-project, `[AArch64]`, with the patch's
test, the commit message being the patch's header. The test's checks are
written by hand and fail on the unpatched llc (all three RUN lines);
upstream would regenerate the Darwin one with `update_llc_test_checks.py`.
Status: not filed; carried; check-llvm not run.
