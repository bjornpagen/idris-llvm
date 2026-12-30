; Seven guaranteed-tail-call shapes under tailcc, selected by argv[1] (0..6)
; with depth in argv[2], run on a 256 KiB stack at -O0 and -O2.
%big = type { i64, i64, i64, i64, i64 }

define internal tailcc i64 @count(i64 %n, i64 %acc, i64 %a, i64 %b, i64 %c, i64 %d, i64 %e, i64 %f, i64 %g, i64 %h, i64 %i, i64 %j) {
entry:
  %done = icmp eq i64 %n, 0
  br i1 %done, label %out, label %more
out:
  ret i64 %acc
more:
  %n1 = sub i64 %n, 1
  %acc1 = add i64 %acc, %a
  %r = musttail call tailcc i64 @count(i64 %n1, i64 %acc1, i64 %b, i64 %c, i64 %d, i64 %e, i64 %f, i64 %g, i64 %h, i64 %i, i64 %j, i64 %a)
  ret i64 %r
}

define internal tailcc { i64, i64 } @pair(i64 %n, i64 %x, i64 %y) {
entry:
  %done = icmp eq i64 %n, 0
  br i1 %done, label %out, label %more
out:
  %s0 = insertvalue { i64, i64 } undef, i64 %x, 0
  %s1 = insertvalue { i64, i64 } %s0, i64 %y, 1
  ret { i64, i64 } %s1
more:
  %n1 = sub i64 %n, 1
  %x1 = add i64 %x, 1
  %y1 = add i64 %y, 2
  %r = musttail call tailcc { i64, i64 } @pair(i64 %n1, i64 %x1, i64 %y1)
  ret { i64, i64 } %r
}

define internal tailcc void @fill(ptr sret(%big) %out, i64 %n, i64 %acc) {
entry:
  %done = icmp eq i64 %n, 0
  br i1 %done, label %store, label %more
store:
  %first = getelementptr %big, ptr %out, i32 0, i32 0
  store i64 %acc, ptr %first
  %last = getelementptr %big, ptr %out, i32 0, i32 4
  %twice = mul i64 %acc, 2
  store i64 %twice, ptr %last
  ret void
more:
  %n1 = sub i64 %n, 1
  %acc1 = add i64 %acc, 3
  musttail call tailcc void @fill(ptr sret(%big) %out, i64 %n1, i64 %acc1)
  ret void
}

define internal tailcc double @mix(i64 %n, double %x, i32 %k, float %f, i64 %acc) {
entry:
  %done = icmp eq i64 %n, 0
  br i1 %done, label %out, label %more
out:
  %accd = sitofp i64 %acc to double
  %fd = fpext float %f to double
  %s = fadd double %x, %accd
  %t = fadd double %s, %fd
  ret double %t
more:
  %n1 = sub i64 %n, 1
  %x1 = fadd double %x, 5.000000e-01
  %k64 = sext i32 %k to i64
  %acc1 = add i64 %acc, %k64
  %k1 = add i32 %k, 1
  %f1 = fadd float %f, 1.000000e+00
  %r = musttail call tailcc double @mix(i64 %n1, double %x1, i32 %k1, float %f1, i64 %acc1)
  ret double %r
}

define internal tailcc i64 @agg(i64 %n, i64 %acc, [10 x i64] %a) {
entry:
  %done = icmp eq i64 %n, 0
  br i1 %done, label %out, label %more
out:
  ret i64 %acc
more:
  %n1 = sub i64 %n, 1
  %e0 = extractvalue [10 x i64] %a, 0
  %e1 = extractvalue [10 x i64] %a, 1
  %e2 = extractvalue [10 x i64] %a, 2
  %e3 = extractvalue [10 x i64] %a, 3
  %e4 = extractvalue [10 x i64] %a, 4
  %e5 = extractvalue [10 x i64] %a, 5
  %e6 = extractvalue [10 x i64] %a, 6
  %e7 = extractvalue [10 x i64] %a, 7
  %e8 = extractvalue [10 x i64] %a, 8
  %e9 = extractvalue [10 x i64] %a, 9
  %acc1 = add i64 %acc, %e0
  %r0 = insertvalue [10 x i64] undef, i64 %e1, 0
  %r1 = insertvalue [10 x i64] %r0, i64 %e2, 1
  %r2 = insertvalue [10 x i64] %r1, i64 %e3, 2
  %r3 = insertvalue [10 x i64] %r2, i64 %e4, 3
  %r4 = insertvalue [10 x i64] %r3, i64 %e5, 4
  %r5 = insertvalue [10 x i64] %r4, i64 %e6, 5
  %r6 = insertvalue [10 x i64] %r5, i64 %e7, 6
  %r7 = insertvalue [10 x i64] %r6, i64 %e8, 7
  %r8 = insertvalue [10 x i64] %r7, i64 %e9, 8
  %r9 = insertvalue [10 x i64] %r8, i64 %e0, 9
  %r = musttail call tailcc i64 @agg(i64 %n1, i64 %acc1, [10 x i64] %r9)
  ret i64 %r
}

define internal tailcc i64 @ping(i64 %n, i64 %acc) {
entry:
  %done = icmp eq i64 %n, 0
  br i1 %done, label %out, label %more
out:
  ret i64 %acc
more:
  %n1 = sub i64 %n, 1
  %acc1 = add i64 %acc, 1
  %r = musttail call tailcc i64 @pong(i64 %n1, i64 %acc1)
  ret i64 %r
}

define internal tailcc i64 @pong(i64 %n, i64 %acc) {
entry:
  %done = icmp eq i64 %n, 0
  br i1 %done, label %out, label %more
out:
  ret i64 %acc
more:
  %n1 = sub i64 %n, 1
  %acc1 = add i64 %acc, 2
  %r = musttail call tailcc i64 @ping(i64 %n1, i64 %acc1)
  ret i64 %r
}

define internal tailcc i64 @wide(i64 %n, i64 %acc) {
entry:
  %buf = alloca [16384 x i8], align 16
  %index = and i64 %n, 16383
  %cell = getelementptr [16384 x i8], ptr %buf, i64 0, i64 %index
  store volatile i8 1, ptr %cell
  %v = load volatile i8, ptr %cell
  %v64 = zext i8 %v to i64
  %done = icmp eq i64 %n, 0
  br i1 %done, label %out, label %more
out:
  ret i64 %acc
more:
  %n1 = sub i64 %n, 1
  %acc1 = add i64 %acc, %v64
  %r = musttail call tailcc i64 @narrow(i64 %n1, i64 %acc1)
  ret i64 %r
}

define internal tailcc i64 @narrow(i64 %n, i64 %acc) {
entry:
  %done = icmp eq i64 %n, 0
  br i1 %done, label %out, label %more
out:
  ret i64 %acc
more:
  %n1 = sub i64 %n, 1
  %acc1 = add i64 %acc, 1
  %r = musttail call tailcc i64 @wide(i64 %n1, i64 %acc1)
  ret i64 %r
}

@fmt = private constant [6 x i8] c"%lld\0A\00"
declare i32 @printf(ptr, ...)
declare i64 @atol(ptr)

define i32 @main(i32 %argc, ptr %argv) {
entry:
  %slot = alloca %big, align 8
  %a1 = getelementptr ptr, ptr %argv, i64 1
  %t1 = load ptr, ptr %a1
  %which = call i64 @atol(ptr %t1)
  %a2 = getelementptr ptr, ptr %argv, i64 2
  %t2 = load ptr, ptr %a2
  %n = call i64 @atol(ptr %t2)
  switch i64 %which, label %bad [
    i64 0, label %c0
    i64 1, label %c1
    i64 2, label %c2
    i64 3, label %c3
    i64 4, label %c4
    i64 5, label %c5
    i64 6, label %c6
  ]
c0:
  %r0 = call tailcc i64 @count(i64 %n, i64 0, i64 1, i64 2, i64 3, i64 4, i64 5, i64 6, i64 7, i64 8, i64 9, i64 10)
  br label %done
c1:
  %p = call tailcc { i64, i64 } @pair(i64 %n, i64 0, i64 0)
  %px = extractvalue { i64, i64 } %p, 0
  %py = extractvalue { i64, i64 } %p, 1
  %r1 = add i64 %px, %py
  br label %done
c2:
  call tailcc void @fill(ptr sret(%big) %slot, i64 %n, i64 0)
  %first = getelementptr %big, ptr %slot, i32 0, i32 0
  %f0 = load i64, ptr %first
  %last = getelementptr %big, ptr %slot, i32 0, i32 4
  %f4 = load i64, ptr %last
  %r2 = add i64 %f0, %f4
  br label %done
c3:
  %d = call tailcc double @mix(i64 %n, double 0.000000e+00, i32 0, float 0.000000e+00, i64 0)
  %r3 = fptosi double %d to i64
  br label %done
c4:
  %r4 = call tailcc i64 @agg(i64 %n, i64 0, [10 x i64] [i64 1, i64 2, i64 3, i64 4, i64 5, i64 6, i64 7, i64 8, i64 9, i64 10])
  br label %done
c5:
  %r5 = call tailcc i64 @ping(i64 %n, i64 0)
  br label %done
c6:
  %r6 = call tailcc i64 @wide(i64 %n, i64 0)
  br label %done
done:
  %r = phi i64 [ %r0, %c0 ], [ %r1, %c1 ], [ %r2, %c2 ], [ %r3, %c3 ], [ %r4, %c4 ], [ %r5, %c5 ], [ %r6, %c6 ]
  %printed = call i32 (ptr, ...) @printf(ptr @fmt, i64 %r)
  ret i32 0
bad:
  ret i32 1
}
