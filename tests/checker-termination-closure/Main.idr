-- expect-stdout: 6\n
module Main

import Prelude

-- Covering DAG of 80 non-looping functions permuting arguments (Fib(80) paths)
-- reached from 5 total roots. Naive path-based size-change closure blows up;
-- SCC-scoped checking settles immediately.

%default covering

f0 : Nat -> Nat -> Nat -> Nat
f1 : Nat -> Nat -> Nat -> Nat
f2 : Nat -> Nat -> Nat -> Nat
f3 : Nat -> Nat -> Nat -> Nat
f4 : Nat -> Nat -> Nat -> Nat
f5 : Nat -> Nat -> Nat -> Nat
f6 : Nat -> Nat -> Nat -> Nat
f7 : Nat -> Nat -> Nat -> Nat
f8 : Nat -> Nat -> Nat -> Nat
f9 : Nat -> Nat -> Nat -> Nat
f10 : Nat -> Nat -> Nat -> Nat
f11 : Nat -> Nat -> Nat -> Nat
f12 : Nat -> Nat -> Nat -> Nat
f13 : Nat -> Nat -> Nat -> Nat
f14 : Nat -> Nat -> Nat -> Nat
f15 : Nat -> Nat -> Nat -> Nat
f16 : Nat -> Nat -> Nat -> Nat
f17 : Nat -> Nat -> Nat -> Nat
f18 : Nat -> Nat -> Nat -> Nat
f19 : Nat -> Nat -> Nat -> Nat
f20 : Nat -> Nat -> Nat -> Nat
f21 : Nat -> Nat -> Nat -> Nat
f22 : Nat -> Nat -> Nat -> Nat
f23 : Nat -> Nat -> Nat -> Nat
f24 : Nat -> Nat -> Nat -> Nat
f25 : Nat -> Nat -> Nat -> Nat
f26 : Nat -> Nat -> Nat -> Nat
f27 : Nat -> Nat -> Nat -> Nat
f28 : Nat -> Nat -> Nat -> Nat
f29 : Nat -> Nat -> Nat -> Nat
f30 : Nat -> Nat -> Nat -> Nat
f31 : Nat -> Nat -> Nat -> Nat
f32 : Nat -> Nat -> Nat -> Nat
f33 : Nat -> Nat -> Nat -> Nat
f34 : Nat -> Nat -> Nat -> Nat
f35 : Nat -> Nat -> Nat -> Nat
f36 : Nat -> Nat -> Nat -> Nat
f37 : Nat -> Nat -> Nat -> Nat
f38 : Nat -> Nat -> Nat -> Nat
f39 : Nat -> Nat -> Nat -> Nat
f40 : Nat -> Nat -> Nat -> Nat
f41 : Nat -> Nat -> Nat -> Nat
f42 : Nat -> Nat -> Nat -> Nat
f43 : Nat -> Nat -> Nat -> Nat
f44 : Nat -> Nat -> Nat -> Nat
f45 : Nat -> Nat -> Nat -> Nat
f46 : Nat -> Nat -> Nat -> Nat
f47 : Nat -> Nat -> Nat -> Nat
f48 : Nat -> Nat -> Nat -> Nat
f49 : Nat -> Nat -> Nat -> Nat
f50 : Nat -> Nat -> Nat -> Nat
f51 : Nat -> Nat -> Nat -> Nat
f52 : Nat -> Nat -> Nat -> Nat
f53 : Nat -> Nat -> Nat -> Nat
f54 : Nat -> Nat -> Nat -> Nat
f55 : Nat -> Nat -> Nat -> Nat
f56 : Nat -> Nat -> Nat -> Nat
f57 : Nat -> Nat -> Nat -> Nat
f58 : Nat -> Nat -> Nat -> Nat
f59 : Nat -> Nat -> Nat -> Nat
f60 : Nat -> Nat -> Nat -> Nat
f61 : Nat -> Nat -> Nat -> Nat
f62 : Nat -> Nat -> Nat -> Nat
f63 : Nat -> Nat -> Nat -> Nat
f64 : Nat -> Nat -> Nat -> Nat
f65 : Nat -> Nat -> Nat -> Nat
f66 : Nat -> Nat -> Nat -> Nat
f67 : Nat -> Nat -> Nat -> Nat
f68 : Nat -> Nat -> Nat -> Nat
f69 : Nat -> Nat -> Nat -> Nat
f70 : Nat -> Nat -> Nat -> Nat
f71 : Nat -> Nat -> Nat -> Nat
f72 : Nat -> Nat -> Nat -> Nat
f73 : Nat -> Nat -> Nat -> Nat
f74 : Nat -> Nat -> Nat -> Nat
f75 : Nat -> Nat -> Nat -> Nat
f76 : Nat -> Nat -> Nat -> Nat
f77 : Nat -> Nat -> Nat -> Nat
f78 : Nat -> Nat -> Nat -> Nat
f79 : Nat -> Nat -> Nat -> Nat

f0 x y z = case x of { Z => f1 y z x; S _ => f2 z x y }
f1 x y z = case x of { Z => f2 y z x; S _ => f3 z x y }
f2 x y z = case x of { Z => f3 y z x; S _ => f4 z x y }
f3 x y z = case x of { Z => f4 y z x; S _ => f5 z x y }
f4 x y z = case x of { Z => f5 y z x; S _ => f6 z x y }
f5 x y z = case x of { Z => f6 y z x; S _ => f7 z x y }
f6 x y z = case x of { Z => f7 y z x; S _ => f8 z x y }
f7 x y z = case x of { Z => f8 y z x; S _ => f9 z x y }
f8 x y z = case x of { Z => f9 y z x; S _ => f10 z x y }
f9 x y z = case x of { Z => f10 y z x; S _ => f11 z x y }
f10 x y z = case x of { Z => f11 y z x; S _ => f12 z x y }
f11 x y z = case x of { Z => f12 y z x; S _ => f13 z x y }
f12 x y z = case x of { Z => f13 y z x; S _ => f14 z x y }
f13 x y z = case x of { Z => f14 y z x; S _ => f15 z x y }
f14 x y z = case x of { Z => f15 y z x; S _ => f16 z x y }
f15 x y z = case x of { Z => f16 y z x; S _ => f17 z x y }
f16 x y z = case x of { Z => f17 y z x; S _ => f18 z x y }
f17 x y z = case x of { Z => f18 y z x; S _ => f19 z x y }
f18 x y z = case x of { Z => f19 y z x; S _ => f20 z x y }
f19 x y z = case x of { Z => f20 y z x; S _ => f21 z x y }
f20 x y z = case x of { Z => f21 y z x; S _ => f22 z x y }
f21 x y z = case x of { Z => f22 y z x; S _ => f23 z x y }
f22 x y z = case x of { Z => f23 y z x; S _ => f24 z x y }
f23 x y z = case x of { Z => f24 y z x; S _ => f25 z x y }
f24 x y z = case x of { Z => f25 y z x; S _ => f26 z x y }
f25 x y z = case x of { Z => f26 y z x; S _ => f27 z x y }
f26 x y z = case x of { Z => f27 y z x; S _ => f28 z x y }
f27 x y z = case x of { Z => f28 y z x; S _ => f29 z x y }
f28 x y z = case x of { Z => f29 y z x; S _ => f30 z x y }
f29 x y z = case x of { Z => f30 y z x; S _ => f31 z x y }
f30 x y z = case x of { Z => f31 y z x; S _ => f32 z x y }
f31 x y z = case x of { Z => f32 y z x; S _ => f33 z x y }
f32 x y z = case x of { Z => f33 y z x; S _ => f34 z x y }
f33 x y z = case x of { Z => f34 y z x; S _ => f35 z x y }
f34 x y z = case x of { Z => f35 y z x; S _ => f36 z x y }
f35 x y z = case x of { Z => f36 y z x; S _ => f37 z x y }
f36 x y z = case x of { Z => f37 y z x; S _ => f38 z x y }
f37 x y z = case x of { Z => f38 y z x; S _ => f39 z x y }
f38 x y z = case x of { Z => f39 y z x; S _ => f40 z x y }
f39 x y z = case x of { Z => f40 y z x; S _ => f41 z x y }
f40 x y z = case x of { Z => f41 y z x; S _ => f42 z x y }
f41 x y z = case x of { Z => f42 y z x; S _ => f43 z x y }
f42 x y z = case x of { Z => f43 y z x; S _ => f44 z x y }
f43 x y z = case x of { Z => f44 y z x; S _ => f45 z x y }
f44 x y z = case x of { Z => f45 y z x; S _ => f46 z x y }
f45 x y z = case x of { Z => f46 y z x; S _ => f47 z x y }
f46 x y z = case x of { Z => f47 y z x; S _ => f48 z x y }
f47 x y z = case x of { Z => f48 y z x; S _ => f49 z x y }
f48 x y z = case x of { Z => f49 y z x; S _ => f50 z x y }
f49 x y z = case x of { Z => f50 y z x; S _ => f51 z x y }
f50 x y z = case x of { Z => f51 y z x; S _ => f52 z x y }
f51 x y z = case x of { Z => f52 y z x; S _ => f53 z x y }
f52 x y z = case x of { Z => f53 y z x; S _ => f54 z x y }
f53 x y z = case x of { Z => f54 y z x; S _ => f55 z x y }
f54 x y z = case x of { Z => f55 y z x; S _ => f56 z x y }
f55 x y z = case x of { Z => f56 y z x; S _ => f57 z x y }
f56 x y z = case x of { Z => f57 y z x; S _ => f58 z x y }
f57 x y z = case x of { Z => f58 y z x; S _ => f59 z x y }
f58 x y z = case x of { Z => f59 y z x; S _ => f60 z x y }
f59 x y z = case x of { Z => f60 y z x; S _ => f61 z x y }
f60 x y z = case x of { Z => f61 y z x; S _ => f62 z x y }
f61 x y z = case x of { Z => f62 y z x; S _ => f63 z x y }
f62 x y z = case x of { Z => f63 y z x; S _ => f64 z x y }
f63 x y z = case x of { Z => f64 y z x; S _ => f65 z x y }
f64 x y z = case x of { Z => f65 y z x; S _ => f66 z x y }
f65 x y z = case x of { Z => f66 y z x; S _ => f67 z x y }
f66 x y z = case x of { Z => f67 y z x; S _ => f68 z x y }
f67 x y z = case x of { Z => f68 y z x; S _ => f69 z x y }
f68 x y z = case x of { Z => f69 y z x; S _ => f70 z x y }
f69 x y z = case x of { Z => f70 y z x; S _ => f71 z x y }
f70 x y z = case x of { Z => f71 y z x; S _ => f72 z x y }
f71 x y z = case x of { Z => f72 y z x; S _ => f73 z x y }
f72 x y z = case x of { Z => f73 y z x; S _ => f74 z x y }
f73 x y z = case x of { Z => f74 y z x; S _ => f75 z x y }
f74 x y z = case x of { Z => f75 y z x; S _ => f76 z x y }
f75 x y z = case x of { Z => f76 y z x; S _ => f77 z x y }
f76 x y z = case x of { Z => f77 y z x; S _ => f78 z x y }
f77 x y z = case x of { Z => f78 y z x; S _ => f79 z x y }
f78 x y z = f79 y z x
f79 x y z = x + y + z

%default total

top0 : Nat -> Nat
top0 n = f0 n 0 n
top1 : Nat -> Nat
top1 n = f0 n 1 n
top2 : Nat -> Nat
top2 n = f0 n 2 n
top3 : Nat -> Nat
top3 n = f0 n 3 n
top4 : Nat -> Nat
top4 n = f0 n 4 n

main : IO ()
main = printLn (top0 3)
