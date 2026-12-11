; SPDX-License-Identifier: 0BSD
; Copyright (c) 2026 Bjorn Pagen

define tailcc i64 @pops(i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i64 %a7, i64 %a8, i64 %a9, ptr %p) noinline optnone {
  ret i64 42
}

define void @sink(i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i64 %a7, i64 %a8, i64 %a9, i64 %a10, i64 %a11, i64 %a12, i64 %a13, i64 %a14) noinline optnone {
  ret void
}

define void @cold_fn(i64 %x) noinline optnone {
  ret void
}

define i64 @caller(i64 %v0, i64 %v1, i64 %v2, i64 %v3, i64 %v4, i64 %v5, i64 %v6, i64 %v7, i64 %v8, i64 %v9, i64 %v10, i64 %v11, i64 %v12, i64 %v13, i64 %n, ptr %p0) noinline {
entry:
  br label %loop0
loop0:
  %j = phi i64 [ 0, %entry ], [ %j1, %loop0 ]
  %b0 = xor i64 %j, %v0
  %b1 = xor i64 %j, %v1
  %b2 = xor i64 %j, %v2
  %b3 = xor i64 %j, %v3
  %b4 = xor i64 %j, %v4
  %b5 = xor i64 %j, %v5
  %b6 = xor i64 %j, %v6
  %b7 = xor i64 %j, %v7
  %b8 = xor i64 %j, %v8
  %b9 = xor i64 %j, %v9
  %b10 = xor i64 %j, %v10
  %b11 = xor i64 %j, %v11
  %b12 = xor i64 %j, %v12
  %b13 = xor i64 %j, %v13
  call void @sink(i64 %b0, i64 %b1, i64 %b2, i64 %b3, i64 %b4, i64 %b5, i64 %b6, i64 %b7, i64 %b8, i64 %b9, i64 %b10, i64 %b11, i64 %b12, i64 %b13, i64 %j)
  %j1 = add i64 %j, 1
  %d0 = icmp eq i64 %j1, %n
  br i1 %d0, label %mid, label %loop0
mid:
  %r = call tailcc i64 @pops(i64 %b0, i64 %b1, i64 %b2, i64 %b3, i64 %b4, i64 %b5, i64 %b6, i64 %b7, i64 %b8, i64 %b9, ptr %p0)
  %x = load i64, ptr %p0, align 8
  %z = icmp eq i64 %x, 0
  br i1 %z, label %t, label %u
t:
  %x2 = add i64 %x, 1
  store i64 %x2, ptr %p0, align 8
  br label %loop
u:
  call void @cold_fn(i64 %x)
  br label %loop
loop:
  %i = phi i64 [ 0, %t ], [ 0, %u ], [ %i1, %loop ]
  %a0 = xor i64 %i, %v0
  %a1 = xor i64 %i, %v1
  %a2 = xor i64 %i, %v2
  %a3 = xor i64 %i, %v3
  %a4 = xor i64 %i, %v4
  %a5 = xor i64 %i, %v5
  %a6 = xor i64 %i, %v6
  %a7 = xor i64 %i, %v7
  %a8 = xor i64 %i, %v8
  %a9 = xor i64 %i, %v9
  %a10 = xor i64 %i, %v10
  %a11 = xor i64 %i, %v11
  %a12 = xor i64 %i, %v12
  %a13 = xor i64 %i, %v13
  call void @sink(i64 %a0, i64 %a1, i64 %a2, i64 %a3, i64 %a4, i64 %a5, i64 %a6, i64 %a7, i64 %a8, i64 %a9, i64 %a10, i64 %a11, i64 %a12, i64 %a13, i64 %r)
  %i1 = add i64 %i, 1
  %done = icmp eq i64 %i1, %n
  br i1 %done, label %exit, label %loop
exit:
  ret i64 %r
}

define i32 @main() {
  %slot = alloca i64, align 8
  store i64 0, ptr %slot, align 8
  %r = call i64 @caller(i64 1, i64 2, i64 3, i64 4, i64 5, i64 6, i64 7, i64 8, i64 9, i64 10, i64 11, i64 12, i64 13, i64 14, i64 1, ptr %slot)
  %v = load i64, ptr %slot, align 8
  %ok1 = icmp eq i64 %r, 42
  %ok2 = icmp eq i64 %v, 1
  %ok = and i1 %ok1, %ok2
  %rc = select i1 %ok, i32 0, i32 1
  ret i32 %rc
}
