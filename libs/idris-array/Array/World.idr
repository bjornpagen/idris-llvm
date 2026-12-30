-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A growable array written in place in the world's order: its slots are
||| read and written by IO actions, and a slot never written reads as none.
|||
||| It is an IO-world array, not a linear one (`Array.Core`'s `LArray`),
||| because its owner is a program's whole state for as long as the program
||| runs (an elaborator's tables, read and written by every part of it),
||| which no continuation scopes: nothing could hand it on at quantity 1.
||| Its body is base's mutable array behind a reference, which both hosts
||| run as it is; idris-llvm writes its slots in place.
|||
||| Growing moves the slots to the room `Array.Core.roomFor` gives, the one
||| growth every growable array of ours takes: at least twice as long, and
||| at least 4, so `n` slots grown into one at a time copy fewer than `2n`
||| in all.
module Array.World

import Array.Core
import Data.IOArray
import Data.IORef

%default total

||| A growable array of `a`, written in the world's order.
export
record WorldArray a where
  constructor MkWorldArray
  cells : IORef (IOArray a)

||| An array with room for `n` slots, none written.
export
new : HasIO io => (n : Int) -> io (WorldArray a)
new n = MkWorldArray <$> newIORef !(newArray (Prelude.max 0 n))

||| Slot `i`: none for a slot never written, and for one past the room.
export
read : HasIO io => WorldArray a -> Int -> io (Maybe a)
read w i = readArray !(readIORef w.cells) i

||| Slot `i`, or `def` where `i` was never written or lies outside the room.
export %inline
readDef : HasIO io => WorldArray a -> Int -> Lazy a -> io a
readDef w i def = do
  Just x <- readArray !(readIORef w.cells) i
    | Nothing => pure def
  pure x

||| A write succeeds or reports a negative index or a capacity beyond
||| the signed slot count. Allocation can still fail for a particular layout.
public export
data Written = Wrote | NoSlot

||| The array with `x` in slot `i`, grown first where `i` is past the room,
||| and whether the slot was there to write.
export
write : HasIO io => WorldArray a -> Int -> a -> io Written
write w i x = do
  arr <- readIORef w.cells
  False <- writeArray arr i x | True => pure Wrote
  if i < 0 || i == 9223372036854775807 then pure NoSlot else do
    let room = roomFor (cast (Data.IOArray.max arr)) (S (cast i))
    if room > 9223372036854775807 then pure NoSlot else do
      bigger <- newArrayCopy (cast room) arr
      writeIORef w.cells bigger
      pure (if !(writeArray bigger i x) then Wrote else NoSlot)
