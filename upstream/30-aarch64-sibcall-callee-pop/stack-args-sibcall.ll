; SPDX-License-Identifier: 0BSD
; Copyright (c) 2026 Bjorn Pagen
;
; @pops takes `tailcc`, so it pops its incoming stack arguments when it
; returns: ten i64 arguments are two more than the eight registers hold.
; Its call of the C library's imaxabs, a function of the system and not of
; the runtime, is in tail position.
; As a sibling call it would return straight to @main having popped
; nothing, and @main would find its stack pointer 16 bytes below where it
; left it. @main compares the stack pointer before and after the call
; (llvm.stacksave) and exits 0 when it is where it was, 1 otherwise;
; with the stack this far off its own epilogue may as well fault.
;
; Every argument feeds the result and the result feeds the exit status, so
; the optimizer drops no argument and no call. imaxabs gives 1 only for 1
; or -1, which the sum, 18 when the program is run with no arguments, is
; not; the status 2 it would give is no run's.

declare i64 @imaxabs(i64)
declare ptr @llvm.stacksave.p0()

define tailcc i64 @pops(i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i64 %a7, i64 %a8, i64 %a9) noinline {
  %s1 = add i64 %a0, %a1
  %s2 = add i64 %s1, %a2
  %s3 = add i64 %s2, %a3
  %s4 = add i64 %s3, %a4
  %s5 = add i64 %s4, %a5
  %s6 = add i64 %s5, %a6
  %s7 = add i64 %s6, %a7
  %s8 = add i64 %s7, %a8
  %s9 = add i64 %s8, %a9
  %r = call i64 @imaxabs(i64 %s9)
  ret i64 %r
}

define i32 @main(i32 %argc, ptr %argv) {
  %a = sext i32 %argc to i64
  %b = add i64 %a, %a
  %c = mul i64 %a, %b
  %d = sub i64 %c, %a
  %e = xor i64 %d, %b
  %before = call ptr @llvm.stacksave.p0()
  %r = call tailcc i64 @pops(i64 %a, i64 %b, i64 %c, i64 %d, i64 %e, i64 %a, i64 %b, i64 %c, i64 %d, i64 %e)
  %after = call ptr @llvm.stacksave.p0()
  %same = icmp eq ptr %before, %after
  %isOne = icmp eq i64 %r, 1
  %kept = select i1 %isOne, i32 2, i32 0
  %status = select i1 %same, i32 %kept, i32 1
  ret i32 %status
}
