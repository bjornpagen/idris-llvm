-- expect-stdout: 1\n3\n8\n13\n14\n17\n[]\n[]\n
module Main

-- Functions whose first argument alternates between a pattern and a
-- wildcard: thirty clauses on constructors, forty on literals, and twenty on
-- a literal and a delay. The case tree compiles each run of
-- constructors with the tree of the clauses after it as its fallthrough.
-- Copied whole into every alternative, each copy keeping the alternatives
-- the alternative it sits in rules out, that tree, and every walk over
-- it, grows exponentially in the runs: the pinned Idris does not check
-- this in two minutes. Each copy keeps, of its cases on the variable just
-- split, only the alternatives that can still be taken, and this checks
-- within the step limit. Partial, so the time is the tree's whatever the
-- coverage check decides.
-- The stock Idris is patched for it (upstream/105-case-tree-fallthrough-
-- copies); the type checker has the change as its own code, and this test
-- checks it.

import Prelude
import Data.List.Elem

data State = Root | Frame | Heap | Contents | Count | MemoState | Identity
           | Io | RuntimeState | Exit | Crash | Divergence

data Kind = Read | Write | Allocate | Free

admitted : State -> List Kind
admitted Root = []
admitted Frame = [Allocate]
admitted Heap = [Allocate, Free]
admitted Contents = [Read, Write]
admitted Count = [Read, Write, Free]
admitted MemoState = [Read, Write]
admitted Identity = [Allocate]
admitted Io = [Read, Write]
admitted RuntimeState = [Read]
admitted Exit = [Write]
admitted Crash = [Write]
admitted Divergence = [Write]

partial
f : (k : Kind) -> (s : State) -> Elem k (admitted s) -> Nat
f _ Root e = absurd e
f Allocate Frame Here = 1
f _ Frame (There e) = absurd e
f Allocate Heap Here = 2
f Free Heap (There Here) = 3
f _ Heap (There (There e)) = absurd e
f Read Contents Here = 4
f Write Contents (There Here) = 5
f _ Contents (There (There e)) = absurd e
f Read Count Here = 6
f Write Count (There Here) = 7
f Free Count (There (There Here)) = 8
f _ Count (There (There (There e))) = absurd e
f Read MemoState Here = 9
f Write MemoState (There Here) = 10
f _ MemoState (There (There e)) = absurd e
f Allocate Identity Here = 11
f _ Identity (There e) = absurd e
f Read Io Here = 12
f Write Io (There Here) = 13
f _ Io (There (There e)) = absurd e
f Read RuntimeState Here = 14
f _ RuntimeState (There e) = absurd e
f Write Exit Here = 15
f _ Exit (There e) = absurd e
f Write Crash Here = 16
f _ Crash (There e) = absurd e
f Write Divergence Here = 17
f _ Divergence (There e) = absurd e

-- Of a clause for an even x at its successor and one for any x there, the
-- first written is the one that runs.
literals : Int -> Int -> Int
literals 0 1 = 0
literals _ 1 = 1
literals 2 3 = 2
literals _ 3 = 3
literals 4 5 = 4
literals _ 5 = 5
literals 6 7 = 6
literals _ 7 = 7
literals 8 9 = 8
literals _ 9 = 9
literals 10 11 = 10
literals _ 11 = 11
literals 12 13 = 12
literals _ 13 = 13
literals 14 15 = 14
literals _ 15 = 15
literals 16 17 = 16
literals _ 17 = 17
literals 18 19 = 18
literals _ 19 = 19
literals 20 21 = 20
literals _ 21 = 21
literals 22 23 = 22
literals _ 23 = 23
literals 24 25 = 24
literals _ 25 = 25
literals 26 27 = 26
literals _ 27 = 27
literals 28 29 = 28
literals _ 29 = 29
literals 30 31 = 30
literals _ 31 = 31
literals 32 33 = 32
literals _ 33 = 33
literals 34 35 = 34
literals _ 35 = 35
literals 36 37 = 36
literals _ 37 = 37
literals 38 39 = 38
literals _ 39 = 39
literals _ _ = 999

delays : Int -> Lazy Int -> Int
delays 0 (Delay 1) = 0
delays _ (Delay 1) = 1
delays 2 (Delay 3) = 2
delays _ (Delay 3) = 3
delays 4 (Delay 5) = 4
delays _ (Delay 5) = 5
delays 6 (Delay 7) = 6
delays _ (Delay 7) = 7
delays 8 (Delay 9) = 8
delays _ (Delay 9) = 9
delays 10 (Delay 11) = 10
delays _ (Delay 11) = 11
delays 12 (Delay 13) = 12
delays _ (Delay 13) = 13
delays 14 (Delay 15) = 14
delays _ (Delay 15) = 15
delays 16 (Delay 17) = 16
delays _ (Delay 17) = 17
delays 18 (Delay 19) = 18
delays _ (Delay 19) = 19
delays _ (Delay _) = 999

-- What the first of `clauses` clauses to match gives.
first : (clauses, x, y : Int) -> Int
first clauses x y = if y >= clauses || mod y 2 == 0 then 999 else if x + 1 == y then x else y

-- The arguments at which a function is not that.
wrong : Int -> (Int -> Int -> Int) -> List (Int, Int)
wrong clauses g = [(x, y) | x <- [0 .. 41], y <- [0 .. 41], g x y /= first clauses x y]

partial
main : IO ()
main = do
  printLn (f Allocate Frame Here)
  printLn (f Free Heap (There Here))
  printLn (f Free Count (There (There Here)))
  printLn (f Write Io (There Here))
  printLn (f Read RuntimeState Here)
  printLn (f Write Divergence Here)
  printLn (wrong 40 literals)
  printLn (wrong 20 (\x, y => delays x y))
