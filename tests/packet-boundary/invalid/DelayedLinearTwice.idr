-- SPDX-License-Identifier: 0BSD
module DelayedLinearTwice

%default total

useLater : (1 v : Lazy a) -> a
useLater v = Force v

badDelayed : (1 x : Nat) -> LPair Nat Nat
badDelayed x = (useLater (Delay x) # x)

main : IO ()
main = case badDelayed 1 of (a # _) => printLn a
