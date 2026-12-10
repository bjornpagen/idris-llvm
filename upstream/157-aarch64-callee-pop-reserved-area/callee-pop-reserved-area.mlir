// @pops takes `tailcc`, so it pops its incoming stack arguments when it
// returns: eleven i64 arguments are three more than the eight registers
// hold, 24 bytes, and the area it takes and pops is rounded up to 32. Its
// last action is a tail call of @next, which takes no stack argument, so
// @next's frame begins where @pops's whole area ended, 32 bytes above
// @main's stack pointer. @main calls @pops, not in tail position, and keeps
// a slot of its own across the call (volatile, so it stays in memory). If
// @main reserves only the 24 bytes its arguments fill, its frame lays the
// slot at those 24, and @next's frame record (@next calls the C library,
// so it saves its return address) lands on it. @main exits 0 when the slot
// holds what it stored and the stack pointer is where it was, 1 otherwise.
//
// Every argument feeds the result and the result feeds the exit status, so
// the optimizer drops no argument and no call. imaxabs of the sum, 18 when
// the program is run with no arguments, is never 1; the status 2 it would
// give is no run's.
module {
  llvm.func @imaxabs(i64) -> i64
  llvm.func tailcc @next(%s: i64) -> i64 attributes {no_inline} {
    %r = llvm.call @imaxabs(%s) : (i64) -> i64
    %one = llvm.mlir.constant(1 : i64) : i64
    %t = llvm.sub %r, %one : i64
    llvm.return %t : i64
  }
  llvm.func tailcc @pops(%a0: i64, %a1: i64, %a2: i64, %a3: i64, %a4: i64, %a5: i64, %a6: i64, %a7: i64, %a8: i64, %a9: i64, %a10: i64) -> i64 attributes {no_inline} {
    %s1 = llvm.add %a0, %a1 : i64
    %s2 = llvm.add %s1, %a2 : i64
    %s3 = llvm.add %s2, %a3 : i64
    %s4 = llvm.add %s3, %a4 : i64
    %s5 = llvm.add %s4, %a5 : i64
    %s6 = llvm.add %s5, %a6 : i64
    %s7 = llvm.add %s6, %a7 : i64
    %s8 = llvm.add %s7, %a8 : i64
    %s9 = llvm.add %s8, %a9 : i64
    %s10 = llvm.add %s9, %a10 : i64
    %r = llvm.call tailcc @next(%s10) {musttail} : (i64) -> i64
    llvm.return %r : i64
  }
  llvm.func @main(%argc: i32, %argv: !llvm.ptr) -> i32 {
    %a = llvm.sext %argc : i32 to i64
    %b = llvm.add %a, %a : i64
    %c = llvm.mul %a, %b : i64
    %d = llvm.sub %c, %a : i64
    %e = llvm.xor %d, %b : i64
    %n = llvm.mlir.constant(1 : i64) : i64
    %slot = llvm.alloca %n x i64 : (i64) -> !llvm.ptr
    %kept = llvm.mlir.constant(1234567 : i64) : i64
    llvm.store volatile %kept, %slot : i64, !llvm.ptr
    %before = llvm.intr.stacksave : !llvm.ptr
    %r = llvm.call tailcc @pops(%a, %b, %c, %d, %e, %a, %b, %c, %d, %e, %a) : (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
    %after = llvm.intr.stacksave : !llvm.ptr
    %held = llvm.load volatile %slot : !llvm.ptr -> i64
    %sameStack = llvm.icmp "eq" %before, %after : !llvm.ptr
    %sameSlot = llvm.icmp "eq" %held, %kept : i64
    %same = llvm.and %sameStack, %sameSlot : i1
    %zero = llvm.mlir.constant(0 : i32) : i32
    %one = llvm.mlir.constant(1 : i32) : i32
    %two = llvm.mlir.constant(2 : i32) : i32
    %zero64 = llvm.mlir.constant(0 : i64) : i64
    %isZero = llvm.icmp "eq" %r, %zero64 : i64
    %ok = llvm.select %isZero, %two, %zero : i1, i32
    %status = llvm.select %same, %ok, %one : i1, i32
    llvm.return %status : i32
  }
}
