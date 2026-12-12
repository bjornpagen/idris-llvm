-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Negative Attack 2.4: Attempt to escape a `Linear.ST` `Borrow` handle and an
||| `STArray` handle out of `withBorrowArray` / `runST` (both directly and
||| captured inside a closure) to read or mutate past region scope.
||| MUST BE REJECTED by Idris 2's rank-2 `0 s` skolem escape check!
module NegEscapeSTBorrow

import Array
import Linear.ST

%default total

-- Attack A: Escape an `STArray s 4 Int` directly out of `runST`.
escapeSTArrayDirect : STArray t 4 Int
escapeSTArrayDirect = runST (\s => newSTArray 4 0)

-- Attack B: Escape a `Borrow s (LArray [<4] Int)` out of `withBorrowArray`
-- inside a closure that attempts to read the borrowed array via a fresh `runST`
-- after `withBorrowArray` returns ownership of the `LArray`.
escapeBorrowClosure : (1 arr : LArray [<4] Int) -> Res (Nat -> Maybe Int) (const (LArray [<4] Int))
escapeBorrowClosure arr =
  withBorrowArray arr (\s, b =>
    pure (\i => runST (\t => readBorrowArrayNat b i)))

-- Attack C: Escape a `Borrow s` handle directly out of `withBorrowArray`.
escapeBorrowDirect : (1 arr : LArray [<4] Int) -> Res (Borrow t (LArray [<4] Int)) (const (LArray [<4] Int))
escapeBorrowDirect arr = withBorrowArray arr (\s, b => pure {f = ST s} b)
