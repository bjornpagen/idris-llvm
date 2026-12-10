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
||| run as it is; idris-mlir writes its slots in place.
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

-- The room an array of `room` slots grows to when `need` are needed, both
-- counts no less than zero where it grows.
grown : (room, need : Int) -> Int
grown room need = cast (roomFor (cast room) (cast need))

-- The array with room for at least `n` slots. The copy is bound inside the
-- growing branch: a `!` there would be lifted out of `when` and copy the
-- whole array at every call.
grow : HasIO io => WorldArray a -> (n : Int) -> io ()
grow w n = do
  arr <- readIORef w.cells
  when (n > Data.IOArray.max arr) $ do
    bigger <- newArrayCopy (grown (Data.IOArray.max arr) n) arr
    writeIORef w.cells bigger

||| What a write did: the value is in its slot, or no slot can hold the
||| index (a negative one, or the last `Int`, which no growth makes room
||| for). The index is the caller's, an `Int` whose sign no type here
||| holds, so the caller answers the second: no write vanishes unsaid.
public export
data Written = Wrote | NoSlot

||| The array with `x` in slot `i`, grown first where `i` is past the room,
||| and whether the slot was there to write.
export
write : HasIO io => WorldArray a -> Int -> a -> io Written
write w i x = do
  Array.World.grow w (i + 1)
  pure (if !(writeArray !(readIORef w.cells) i x) then Wrote else NoSlot)
