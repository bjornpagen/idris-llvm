-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Utils.Binary

import Data.Buffer
import Data.IORef

import System.File

-- Serialising data as binary. Provides an interface TTC which allows
-- reading and writing to chunks of memory, "Binary", which can be written
-- to and read from files.

%default total

public export
record Binary where
  constructor MkBin
  buf : Buffer
  loc : Int
  size : Int -- Capacity
  used : Int -- Amount used

||| A mutable read/write cursor over a `Buffer`, avoiding per-byte `MkBin`
||| record allocations while keeping `Binary` itself an immutable slice.
public export
record BinCursor where
  constructor MkBinCursor
  bufRef : IORef Buffer
  locRef : IORef Int
  sizeRef : IORef Int
  usedRef : IORef Int

export
newBinary : Buffer -> Int -> Binary
newBinary b s = MkBin b 0 s 0

export
newCursor : Buffer -> Int -> IO BinCursor
newCursor b s
    = do bufRef <- newIORef b
         locRef <- newIORef 0
         sizeRef <- newIORef s
         usedRef <- newIORef 0
         pure (MkBinCursor bufRef locRef sizeRef usedRef)

export
cursorOf : Binary -> IO BinCursor
cursorOf (MkBin b l s u)
    = do bufRef <- newIORef b
         locRef <- newIORef l
         sizeRef <- newIORef s
         usedRef <- newIORef u
         pure (MkBinCursor bufRef locRef sizeRef usedRef)

export
snapshotCursor : BinCursor -> IO Binary
snapshotCursor (MkBinCursor bufRef locRef sizeRef usedRef)
    = do b <- readIORef bufRef
         l <- readIORef locRef
         s <- readIORef sizeRef
         u <- readIORef usedRef
         pure (MkBin b l s u)

%inline export
blockSize : Int
blockSize = 655360

export
avail : Binary -> Int
avail c = (size c - loc c) - 1

export
toRead : Binary -> Int
toRead c = used c - loc c

export
appended : Int -> Binary -> Binary
appended i (MkBin b loc s used) = MkBin b (loc + i) s (used + i)

export
incLoc : Int -> Binary -> Binary
incLoc i c = { loc $= (+ i) } c

export
writeToFile : (fname : String) -> Binary -> IO (Either FileError ())
writeToFile fname c
    = do Right ok <- writeBufferToFile fname (buf c) (used c)
               | Left (err, size) => pure (Left err)
         pure (Right ok)

export
readFromFile : (fname : String) -> IO (Either FileError Binary)
readFromFile fname
    = do Right b <- createBufferFromFile fname
               | Left err => pure (Left err)
         bsize <- rawSize b
         pure (Right (MkBin b 0 bsize bsize))
