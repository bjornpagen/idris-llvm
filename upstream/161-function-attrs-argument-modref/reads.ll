; SPDX-License-Identifier: 0BSD
; Copyright (c) 2026 Bjorn Pagen
; A call that reads through one pointer argument and writes through
; another: @reads passes its own argument, which @fill only reads, and a
; local, which @fill writes. @reads writes no memory a caller can see.
define internal void @fill(ptr readonly captures(none) %p, ptr writeonly captures(none) %out) {
  %v = load i64, ptr %p
  store i64 %v, ptr %out
  ret void
}

define i64 @reads(ptr %s) {
  %local = alloca i64
  call void @fill(ptr %s, ptr %local)
  %r = load i64, ptr %local
  ret i64 %r
}
