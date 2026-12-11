<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [AArch64] Callee-pop SP restoration emitted after register-allocator reloads

On llvm main at `a0aba9f5` (the pin), `AArch64FrameLowering::eliminateCallFramePseudoInstr`
emits the post-call `sub sp, sp, #CalleePopAmount` restoration in place at
`ADJCALLSTACKUP` when `hasReservedCallFrame(MF)` is true.

Because `canSimplifyCallFramePseudos(MF)` is true, `PrologEpilogInserter`
eliminates `ADJCALLSTACKUP` during `calculateCallFrameInfo()` before
`replaceFrameIndicesBackward()`, and `AArch64RegisterInfo::eliminateFrameIndex()`
always assumes `SPAdj == 0`. Under register pressure, Greedy's `SplitKit`
(`enterIntvAfter(BL)`) splits a spilled virtual register immediately after
the `BL` instruction and inserts `LDRXui %stack.N, 0` **between `BL` and
`ADJCALLSTACKUP`**. When `ADJCALLSTACKUP` is lowered in place, the reload
stays *before* `sub sp, sp, #CalleePopAmount`, so it reads `[sp + offset]`
while `sp` is still shifted up by `CalleePopAmount`, loading garbage or
null instead of the spilled pointer.

`X86FrameLowering::eliminateCallFramePseudoInstr` already handles this exact
case by walking backward from `ADJCALLSTACKUP` to the preceding call before
emitting the stack adjustment.

## Reproduce

With unpatched `llc`:
- `llvm/test/CodeGen/AArch64/tailcc-callee-pop-reload.mir` (`-run-pass=prolog-epilog`)
  emits `LDRXui $sp, ...` before `$sp = SUBXri $sp, 32, 0` on both Linux and Darwin.
- `llvm/test/CodeGen/AArch64/tailcc-callee-pop-reload.ll` emits `ldr x9, [sp, #104]`
  before `sub sp, sp, #32` on arm64 Darwin.
- Compiling and running `tailcc-callee-pop-reload.ll` crashes with `SIGSEGV`
  (exit 139) because `%p0` is reloaded from the wrong stack slot and dereferenced.

In `idris-llvm`, this surfaced while running the natively compiled stage-1
self-hosting frontend (`idris-llvm-front-stage1`): inside
`__idris_apply_clos_6950__fr`, a non-tail `tailcc` call to
`TTImp.Elab.App.checkRestApp` popped 320 bytes from `sp`, and a SplitKit
reload of a spilled cell pointer ran one instruction before `sub sp, sp, #320`,
reading `0x0` and crashing on `ldr w8, [x10]`.

## The fix

`llvm.patch` updates `AArch64FrameLowering::eliminateCallFramePseudoInstr`
(in the `hasReservedCallFrame(MF)` / `CalleePopAmount != 0` branch) to walk
backward from `ADJCALLSTACKUP` to the preceding call (stopping at `isCall()`,
`isEHLabel()`, or `MBB.begin()`) and emit the `sub sp, sp, #CalleePopAmount`
adjustment there, immediately after the call and before any RA-inserted
reloads or spills.

## Patch

`llvm.patch`, applied automatically by `tools/bootstrap.sh`; checked by
`tests/upstream-aarch64-tailcc-callee-pop-reload`.
