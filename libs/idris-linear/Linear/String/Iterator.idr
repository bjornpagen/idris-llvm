-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A linear cursor over Unicode scalars. Only this module constructs or
||| inspects offsets. Stock Idris strings are indexed by character. The native
||| hooks implement the same four cursor operations in UTF-8 byte units.
module Linear.String.Iterator

import public Data.List.Lazy

%default total

||| Total bounds-checked scalar lookup: runs via Prelude on stock Chez and
||| compiles directly to bounds-checked `idris_rt_str_index` on `idris-llvm`.
export
strCharAt : String -> Int -> Char
strCharAt s i =
  if i >= 0 && i < prim__strLength s
    then maybe '\0' fst (strUncons (prim__strSubstr i 1 s))
    else '\0'

-- The distance to the next boundary is the extent of that character alone.
-- Neither a cursor offset nor its units escape through the public interface.
cursorEnd : String -> Int
cursorEnd str = prim__strLength str

cursorWidth : Char -> Int
cursorWidth c = cursorEnd (cast c)

cursorAt : String -> Int -> Char
cursorAt str offset = strCharAt str offset

cursorRest : String -> Int -> String
cursorRest str offset = prim__strSubstr offset (cursorEnd str - offset) str

||| An iterator over the string it is indexed by. The index exists at
||| compile time only.
export
data StringIterator : String -> Type where
  MkStringIterator : (offset : Int) -> StringIterator str

||| Runs `f` on an iterator at the start of `str`, used once, so that no
||| iterator outlives the call.
export
withString : (str : String) -> ((1 it : StringIterator str) -> a) -> a
withString str f = f (MkStringIterator 0)

||| Runs `f` on the rest of `str`, from the iterator on.
export
withIteratorString : (str : String) -> (1 it : StringIterator str) -> (f : (res : String) -> a) -> a
withIteratorString str (MkStringIterator offset) f = f (cursorRest str offset)

||| The end, or a character and the iterator after it. The character is
||| unrestricted.
public export
data UnconsResult : String -> Type where
  EOF : UnconsResult str
  Character : (c : Char) -> (1 it : StringIterator str) -> UnconsResult str

||| The end, or the character at the iterator and the iterator after it.
export
uncons : (str : String) -> (1 it : StringIterator str) -> UnconsResult str
uncons str (MkStringIterator offset) =
  if offset < cursorEnd str
     then let c = cursorAt str offset in
          Character c (MkStringIterator (offset + cursorWidth c))
     else EOF

||| The characters of a string folded from the left.
export
foldl : (accTy -> Char -> accTy) -> accTy -> String -> accTy
foldl op acc0 str = go (length str) 0 acc0
  where
    go : Nat -> Int -> accTy -> accTy
    go Z _ acc = acc
    go (S k) offset acc =
      let c = cursorAt str offset
      in go k (offset + cursorWidth c) (op acc c)

||| A delayed tail keeps the next position and the remaining scalar count.
export
unpack : String -> LazyList Char
unpack str = go (length str) 0
  where
    go : Nat -> Int -> LazyList Char
    go Z _ = []
    go (S k) offset =
      let c = cursorAt str offset
      in c :: go k (offset + cursorWidth c)
