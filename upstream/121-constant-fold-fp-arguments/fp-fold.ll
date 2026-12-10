; A direct call to a declared function whose return type is not
; floating-point but an argument is: with FP call folding disabled,
; canConstantFoldCallTo reads the callee's arguments as an array of
; Value*, which a declaration does not have.
target triple = "arm64-apple-macosx14.0.0"

declare i32 @classify(double)

define i32 @fold_classify() {
  %r = call i32 @classify(double 5.000000e-01)
  ret i32 %r
}
