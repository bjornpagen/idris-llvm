; SPDX-License-Identifier: 0BSD
; Copyright (c) 2026 Bjorn Pagen
;
; @pops takes `tailcc`, so it pops its incoming stack arguments when it
; returns: eleven i64 arguments are three more than the eight registers
; hold, 24 bytes, and the area it takes and pops is rounded up to 32. Its
; last action is a tail call of @next, which takes no stack argument, so
; @next's frame begins where @pops's whole area ended, 32 bytes above
; @main's stack pointer. @main calls @pops, not in tail position, and keeps
; a slot of its own across the call (volatile, so it stays in memory). If
; @main reserves only the 24 bytes its arguments fill, its frame lays the
; slot at those 24, and @next's frame record (@next calls the C library,
; so it saves its return address) lands on it. @main exits 0 when the slot
; holds what it stored and the stack pointer is where it was, 1 otherwise.
;
; Every argument feeds the result and the result feeds the exit status, so
; the optimizer drops no argument and no call. imaxabs of the sum, 18 when
; the program is run with no arguments, is never 1; the status 2 it would
; give is no run's.

declare i64 @imaxabs(i64)
declare ptr @llvm.stacksave.p0()

define tailcc i64 @next(i64 %s) noinline {
  %r = call i64 @imaxabs(i64 %s)
  %t = sub i64 %r, 1
  ret i64 %t
}

define tailcc i64 @pops(i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i64 %a7, i64 %a8, i64 %a9, i64 %a10) noinline {
  %s1 = add i64 %a0, %a1
  %s2 = add i64 %s1, %a2
  %s3 = add i64 %s2, %a3
  %s4 = add i64 %s3, %a4
  %s5 = add i64 %s4, %a5
  %s6 = add i64 %s5, %a6
  %s7 = add i64 %s6, %a7
  %s8 = add i64 %s7, %a8
  %s9 = add i64 %s8, %a9
  %s10 = add i64 %s9, %a10
  %r = musttail call tailcc i64 @next(i64 %s10)
  ret i64 %r
}

define i32 @main(i32 %argc, ptr %argv) {
  %a = sext i32 %argc to i64
  %b = add i64 %a, %a
  %c = mul i64 %a, %b
  %d = sub i64 %c, %a
  %e = xor i64 %d, %b
  %slot = alloca i64, align 8
  store volatile i64 1234567, ptr %slot, align 8
  %before = call ptr @llvm.stacksave.p0()
  %r = call tailcc i64 @pops(i64 %a, i64 %b, i64 %c, i64 %d, i64 %e, i64 %a, i64 %b, i64 %c, i64 %d, i64 %e, i64 %a)
  %after = call ptr @llvm.stacksave.p0()
  %held = load volatile i64, ptr %slot, align 8
  %sameStack = icmp eq ptr %before, %after
  %sameSlot = icmp eq i64 %held, 1234567
  %same = and i1 %sameStack, %sameSlot
  %isZero = icmp eq i64 %r, 0
  %ok = select i1 %isZero, i32 2, i32 0
  %status = select i1 %same, i32 %ok, i32 1
  ret i32 %status
}
