-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Binary.Prims

import Core.Context.Context
import Core.Core
import Core.Primitives.Host
import public Core.Binary.Tables

import Array.World
import Control.Relation
import Control.WellFounded
import Data.Buffer
import Data.DPair
import Data.List.Elem
import Data.List1
import Data.Nat
import Data.So
import Data.SortedMap
import Data.String
import Data.Vect

import Libraries.Data.NameMap
import Libraries.Data.NatSet
import public Libraries.Utils.Binary
import public Libraries.Utils.String
import Libraries.Data.WithDefault

import System.File

%default total

||| A TTC's tables as its writer meets them: each identifier, name and
||| locale numbered in the order it is first written, backed by flat growable
||| `WorldArray`s for O(1) dense identifier/entry lookups and in-place appends
||| without list reversal or per-entry record reallocation.
export
record Spelling where
  constructor MkSpelling
  numbered : WorldArray Nat
  texts : WorldArray String
  next : IORef Int
  named : IORef (NameMap Nat)
  names : WorldArray Name
  nextName : IORef Int
  entries : WorldArray Nat
  localed : IORef (SortedMap Locale Nat)
  locales : WorldArray Locale
  nextLocale : IORef Int

mkSpelling : (idCap, textCap, nameCap, entryCap, locCap : Int) -> Core Spelling
mkSpelling idCap textCap nameCap entryCap locCap
    = coreLift $ do
        numbered <- Array.World.new idCap
        texts <- Array.World.new textCap
        next <- newIORef (the Int 0)
        named <- newIORef NameMap.empty
        names <- Array.World.new nameCap
        nextName <- newIORef (the Int 0)
        entries <- Array.World.new entryCap
        localed <- newIORef SortedMap.empty
        locales <- Array.World.new locCap
        nextLocale <- newIORef (the Int 0)
        pure (MkSpelling numbered texts next named names nextName entries localed locales nextLocale)

||| A writer that has met no identifier, name or locale yet, sized for writing a TTC.
export
initSpelling : Core Spelling
initSpelling = mkSpelling 256 64 64 256 8

||| An empty writer table with zero initial allocation, for headers that write no
||| identifiers, names or locales.
export
emptySpelling : Core Spelling
emptySpelling = mkSpelling 0 0 0 0 0

||| The number of a full name in the file's table: the one it was given,
||| or the next, given now. A resolved name is no full name: the writer
||| makes it full first (`numberOfEntry`).
export
numberOfName : {auto sp : Spelling} -> Name -> Core Nat
numberOfName (Resolved i) = throw (InternalError ("Can't write resolved name " ++ show i))
numberOfName {sp} n
    = do m <- coreLift (readIORef sp.named)
         case lookup n m of
              Just k => pure k
              Nothing => do
                Just kn <- coreLift $ do
                  idx <- readIORef sp.nextName
                  let kn : Nat = cast idx
                  Wrote <- Array.World.write sp.names idx n
                    | NoSlot => pure Nothing
                  writeIORef sp.named (insert n kn m)
                  writeIORef sp.nextName (idx + 1)
                  pure (Just kn)
                  | Nothing => throw (InternalError "Name table overflow")
                pure kn

||| The number of the name at an entry of the context: the one its full
||| name was given when the writer first met the entry, or that of the full
||| name `full` makes of it, given now.
export
numberOfEntry : {auto sp : Spelling} -> Int -> (full : Core Name) -> Core Nat
numberOfEntry {sp} i full
    = do Nothing <- coreLift (Array.World.read sp.entries i)
           | Just k => pure k
         k <- numberOfName !full
         ignore $ coreLift (Array.World.write sp.entries i k)
         pure k

||| The number of a locale in the file's table: the one it was given, or
||| the next, given now.
export
numberOfLocale : {auto sp : Spelling} -> Locale -> Core Nat
numberOfLocale {sp} l
    = do m <- coreLift (readIORef sp.localed)
         case lookup l m of
              Just k => pure k
              Nothing => do
                Just kn <- coreLift $ do
                  idx <- readIORef sp.nextLocale
                  let kn : Nat = cast idx
                  Wrote <- Array.World.write sp.locales idx l
                    | NoSlot => pure Nothing
                  writeIORef sp.localed (insert l kn m)
                  writeIORef sp.nextLocale (idx + 1)
                  pure (Just kn)
                  | Nothing => throw (InternalError "Locale table overflow")
                pure kn

||| The number of names numbered so far.
export
spelledNameCount : Spelling -> Core Nat
spelledNameCount s = cast <$> coreLift (readIORef s.nextName)

||| The number of locales numbered so far.
export
spelledLocaleCount : Spelling -> Core Nat
spelledLocaleCount s = cast <$> coreLift (readIORef s.nextLocale)

forEachCell : WorldArray a -> Int -> Nat -> (a -> Core ()) -> Core ()
forEachCell _ _ Z _ = pure ()
forEachCell arr i (S k) f
    = do Just x <- coreLift (Array.World.read arr i)
           | Nothing => throw (InternalError "Missing table entry")
         f x
         forEachCell arr (i + 1) k f

||| Visit every numbered name in number order without building an intermediate list.
export
forEachSpelledName : Spelling -> (Name -> Core ()) -> Core ()
forEachSpelledName s f
    = do n <- coreLift (readIORef s.nextName)
         forEachCell s.names 0 (cast n) f

||| Visit every numbered locale in number order without building an intermediate list.
export
forEachSpelledLocale : Spelling -> (Locale -> Core ()) -> Core ()
forEachSpelledLocale s f
    = do n <- coreLift (readIORef s.nextLocale)
         forEachCell s.locales 0 (cast n) f

public export
interface TTC a where -- TTC = TT intermediate code/interface file
  -- Add binary data representing the value to the given cursor. An
  -- identifier, a name or a location's locale is written as its number in
  -- the file's tables (`Spelling`).
  toBuf : {auto b : BinCursor} -> {auto sp : Spelling} -> a -> Core ()
  -- Return the data representing a thing of type 'a' from the given cursor.
  -- Throws if the data can't be parsed as an 'a'. An identifier, a name or
  -- a locale is read back by its number in the file's tables, read once
  -- when the file was (`FileTables`): a TTC holds identifiers as text and
  -- names in full, written from content, never as a session's ids.
  fromBuf : {auto b : BinCursor} -> {auto ids : FileTables} -> Core a

-- Create a new cursor, initialised with one `blockSize` chunk
export
initBinary : Core BinCursor
initBinary
    = do Just buf <- coreLift $ newBuffer blockSize
             | Nothing => throw (InternalError "Buffer creation failed")
         coreLift $ newCursor buf blockSize

export
initBinaryS : Int -> Core BinCursor
initBinaryS s
    = do Just buf <- coreLift $ newBuffer s
             | Nothing => throw (InternalError "Buffer creation failed")
         coreLift $ newCursor buf s

||| Open an immutable `Binary` slice for reading without mutating it.
export
openBinary : Binary -> Core BinCursor
openBinary bin = coreLift (cursorOf bin)

||| Snapshot a cursor's current buffer and offsets into an immutable `Binary`.
export
freezeBinary : BinCursor -> Core Binary
freezeBinary c = coreLift (snapshotCursor c)

||| Current byte offset of a cursor.
export
getLoc : {auto b : BinCursor} -> Core Int
getLoc {b} = coreLift (readIORef b.locRef)

||| Seek a cursor to a byte offset.
export
setLoc : {auto b : BinCursor} -> Int -> Core ()
setLoc {b} p = coreLift (writeIORef b.locRef p)

ensureSpaceIO : BinCursor -> (need, loc : Int) -> IO (Maybe Buffer)
ensureSpaceIO b need loc = do
  size <- readIORef b.sizeRef
  if size - loc >= need
     then Just <$> readIORef b.bufRef
     else do
       buf <- readIORef b.bufRef
       let doubled = if size <= 0 then 64 else size * 2
       let s' = if doubled - loc < need then loc + need else doubled
       Just buf' <- resizeBuffer buf s'
         | Nothing => pure Nothing
       writeIORef b.bufRef buf'
       writeIORef b.sizeRef s'
       pure (Just buf')

advanceWriteIO : BinCursor -> (loc, n : Int) -> IO ()
advanceWriteIO b loc n = do
  writeIORef b.locRef (loc + n)
  used <- readIORef b.usedRef
  writeIORef b.usedRef (used + n)

growAndWriteIO : BinCursor -> (need, loc : Int) -> (Buffer -> Int -> IO ()) -> PrimIO (Either Error ())
growAndWriteIO b need loc write w =
  let MkIORes mBuf w1 = toPrim (ensureSpaceIO b need loc) w in
  case mBuf of
    Nothing => MkIORes (Left (InternalError "Buffer expansion failed")) w1
    Just buf =>
      let MkIORes () w2 = toPrim (write buf loc) w1
          MkIORes () w3 = toPrim (advanceWriteIO b loc need) w2 in
      MkIORes (Right ()) w3

export %inline
writeFixed : BinCursor -> (need : Int) -> (Buffer -> Int -> IO ()) -> Core ()
writeFixed b need write = coreResult $ \w =>
  let MkIORes loc w1 = toPrim (readIORef b.locRef) w
      MkIORes size w2 = toPrim (readIORef b.sizeRef) w1 in
  case size - loc >= need of
    True =>
      let MkIORes buf w3 = toPrim (readIORef b.bufRef) w2
          MkIORes () w4 = toPrim (write buf loc) w3
          MkIORes () w5 = toPrim (writeIORef b.locRef (loc + need)) w4
          MkIORes used w6 = toPrim (readIORef b.usedRef) w5
          MkIORes () w7 = toPrim (writeIORef b.usedRef (used + need)) w6 in
      MkIORes (Right ()) w7
    False => growAndWriteIO b need loc write w2

export %inline
readFixed : BinCursor -> (need : Int) -> (Buffer -> Int -> IO a) -> Core (Maybe a)
readFixed b need read
    = coreLift $ do
        loc <- readIORef b.locRef
        used <- readIORef b.usedRef
        if used - loc >= need
           then do buf <- readIORef b.bufRef
                   val <- read buf loc
                   writeIORef b.locRef (loc + need)
                   pure (Just val)
           else pure Nothing

export
corrupt : String -> Core a
corrupt ty = throw (TTCError (Corrupt ty))

-- A tag is one unsigned byte on disk. The public decoder returns an
-- Int for the constructor dispatches in TTC instances.
export
tag : {auto b : BinCursor} -> Int -> Core ()
tag {b} val = writeFixed b 1 (\buf, loc => setBits8 buf loc (cast val))

export
getTag : {auto b : BinCursor} -> Core Int
getTag {b} = coreResult $ \w =>
  let MkIORes loc w1 = toPrim (readIORef b.locRef) w
      MkIORes end w2 = toPrim (readIORef b.usedRef) w1 in
  case loc < end of
    False => MkIORes (Left (TTCError (EndOfBuffer "Bits8"))) w2
    True =>
      let MkIORes buf w3 = toPrim (readIORef b.bufRef) w2
          MkIORes val w4 = toPrim (getBits8 buf loc) w3
          MkIORes () w5 = toPrim (writeIORef b.locRef (loc + 1)) w4 in
      MkIORes (Right (cast val)) w5

remainingInt : BinCursor -> IO Int
remainingInt b = do
  loc <- readIORef b.locRef
  used <- readIORef b.usedRef
  let d = used - loc
  pure (if d < 0 then 0 else d)

||| The bytes a decoder has left to read. A decoder of a value that holds
||| others reads its tag before it decodes one of them, so the bytes left
||| are fewer at each part it decodes: they are the measure its recursion
||| descends.
export total
remaining : {auto b : BinCursor} -> Core Nat
remaining {b} = coreLift (cast <$> remainingInt b)

||| The bytes left now, with the proof that they are fewer than `n`, those
||| left when the asking decoder began. It asks once it has read its tag, so
||| they are fewer for every buffer a decoder wrote. The decision is one
||| comparison of the two counts and the proof is erased, never built, so a
||| part costs the same however many bytes follow it.
export total
fewer : {auto b : BinCursor} -> (n : Nat) -> Core (Subset Nat (\m => LT m n))
fewer {b} n
    = do d <- coreLift (remainingInt b)
         let m : Nat = cast d
         case choose (m < n) of
              Left lt => pure (Element m (ltOpReflectsLT m n lt))
              Right _ => corrupt "TTC: a part that reads nothing"

-- Primitives; these are the only things that have to deal with growing
-- the buffer

getRawInt : {auto b : BinCursor} -> Core Int
getRawInt {b}
    = do Just val <- readFixed b 8 getInt
           | Nothing => do bin <- freezeBinary b
                           throw (TTCError (EndOfBuffer ("Int " ++ show (loc bin, Binary.size bin))))
         pure val

-- Some useful types from the prelude

export
[Wasteful] TTC Int where
  toBuf {b} val = writeFixed b 8 (\buf, loc => setInt buf loc val)
  fromBuf = getRawInt

||| An Int in one byte from -127 to 128, else a marker byte and eight.
export
putCompactInt : {auto b : BinCursor} -> Int -> Core ()
putCompactInt {b} val
    = if val >= -127 && val < 128
         then tag (val + 127)
         else writeFixed b 9 (\buf, loc => do setBits8 buf loc 255; setInt buf (loc + 1) val)

export
getCompactInt : {auto b : BinCursor} -> Core Int
getCompactInt
    = case !getTag of
           255 => getRawInt
           t => pure (t - 127)

||| A string as its length in bytes and its UTF-8 bytes.
export
putText : {auto b : BinCursor} -> String -> Core ()
putText {b} val
    -- To support UTF-8 strings, this has to get the length of the string
    -- in bytes, not the length in characters.
    = do let req = stringByteLength val
         putCompactInt req
         when (req > 0) $ writeFixed b req (\buf, loc => setString buf loc val)

export
getText : {auto b : BinCursor} -> Core String
getText {b}
    = do len <- getCompactInt
         when (len < 0) $ corrupt "String"
         if len == 0
            then pure ""
            else do Just val <- readFixed b len (\buf, loc => getString buf loc len)
                      | Nothing => do loc <- getLoc
                                      throw (TTCError (EndOfBuffer ("String length " ++ show len ++
                                                                    " at " ++ show loc)))
                    pure val

export
TTC Int where
  toBuf = putCompactInt
  fromBuf = getCompactInt

export
TTC String where
  toBuf = putText
  fromBuf = getText

-- How many bytes a number takes as `putNatural` writes it.
naturalBytes : Int -> Int
naturalBytes n = if n < 128 then 1 else if n < 16384 then 2 else 10

-- Those bytes, put where there is room for them.
setNatural : Buffer -> (loc, n : Int) -> IO ()
setNatural buf loc n
    = if n < 128
         then setBits8 buf loc (cast n)
         else if n < 16384
                 then do setBits8 buf loc (cast (prim__or_Int (prim__and_Int n 127) 128))
                         setBits8 buf (loc + 1) (cast (prim__shr_Int n 7))
                 else do setBits8 buf loc 255
                         setBits8 buf (loc + 1) 255
                         setInt buf (loc + 2) n

||| A number of no sign: below 128 one byte; below 16384 two, the low seven
||| bits first with the high bit set; any other two bytes 255 and the
||| number whole, which no shorter form begins with. A number of a file's
||| tables is one, and so is a count.
export
putNatural : {auto b : BinCursor} -> Nat -> Core ()
putNatural {b} k
    = let n = cast {to = Int} k in
      writeFixed b (naturalBytes n) (\buf, loc => setNatural buf loc n)

-- Not by `writeFixed`: the loop would be a value it is given, built as an
-- action for each number and then run.
||| A column of numbers, each as `putNatural` writes one. Their bytes are
||| counted first, so the buffer has room for all of them or none is written.
export
putNaturals : {auto b : BinCursor} -> List Nat -> Core ()
putNaturals {b} ks = coreResult $ \w =>
  let need = foldl (\n, k => n + naturalBytes (cast k)) 0 ks
      MkIORes loc w1 = toPrim (readIORef b.locRef) w
      MkIORes room w2 = toPrim (ensureSpaceIO b need loc) w1 in
  case room of
    Nothing => MkIORes (Left (InternalError "Buffer expansion failed")) w2
    Just buf =>
      let MkIORes () w3 = toPrim (cells buf loc ks) w2
          MkIORes () w4 = toPrim (advanceWriteIO b loc need) w3 in
      MkIORes (Right ()) w4
  where
    cells : Buffer -> Int -> List Nat -> IO ()
    cells buf loc [] = pure ()
    cells buf loc (k :: ks)
        = do let n = cast {to = Int} k
             setNatural buf loc n
             cells buf (loc + naturalBytes n) ks

-- The scalar reader reports the exact byte reached by a failed read.
-- A column commits only successful reads and rejects the whole column
-- if any cell was missing.
public export
data NumberRead = NumberAt Int Int | BadNumber Int TTCErrorMsg

export
readNatural : Buffer -> (pos, end : Int) -> PrimIO NumberRead
readNatural buf pos end w =
  case pos < end of
    False => MkIORes (BadNumber pos (EndOfBuffer "Bits8")) w
    True =>
      let MkIORes lo w1 = toPrim (getBits8 buf pos) w in
      case lo < 128 of
        True => MkIORes (NumberAt (pos + 1) (cast lo)) w1
        False => case end - pos >= 2 of
          False => MkIORes (BadNumber (pos + 1) (EndOfBuffer "Bits8")) w1
          True =>
            let MkIORes hi w2 = toPrim (getBits8 buf (pos + 1)) w1 in
            case hi < 128 of
              True => MkIORes (NumberAt (pos + 2) (cast lo - 128 + 128 * cast hi)) w2
              False => case end - pos >= 10 of
                False => MkIORes (BadNumber (pos + 2) (EndOfBuffer "number")) w2
                True =>
                  let MkIORes v w3 = toPrim (getInt buf (pos + 2)) w2 in
                  MkIORes (if v < 0 then BadNumber (pos + 10) (Corrupt "number")
                                    else NumberAt (pos + 10) v) w3

export
getNatural : {auto b : BinCursor} -> Core Nat
getNatural {b} = coreResult $ \w =>
  let MkIORes pos w1 = toPrim (readIORef b.locRef) w
      MkIORes end w2 = toPrim (readIORef b.usedRef) w1
      MkIORes buf w3 = toPrim (readIORef b.bufRef) w2
      MkIORes read w4 = readNatural buf pos end w3 in
  case read of
    NumberAt next n =>
      let MkIORes () w5 = toPrim (writeIORef b.locRef next) w4 in
      MkIORes (Right (cast n)) w5
    BadNumber next e =>
      let MkIORes () w5 = toPrim (writeIORef b.locRef next) w4 in
      MkIORes (Left (TTCError e)) w5

-- A number of either sign as one of none: twice it, or twice its negation
-- less one, so that one near zero of either sign is short.

export
unsignedOf : Int -> Nat
unsignedOf n = cast (if n >= 0 then 2 * n else -2 * n - 1)

export
eitherSignOf : Int -> Int
eitherSignOf z = if z `mod` 2 == 0 then z `div` 2 else -(z `div` 2) - 1

||| A number of either sign, as `putNatural` writes one of none: a position
||| of a location, or how far one is from the one before it.
export
putEitherSign : {auto b : BinCursor} -> Int -> Core ()
putEitherSign n = putNatural (unsignedOf n)

export
getEitherSign : {auto b : BinCursor} -> Core Int
getEitherSign = (eitherSignOf . cast) <$> getNatural

||| An identifier is written as its number in the file's table, the writer
||| numbering it the first time it meets it, and read back as the
||| identifier the reader interned at that number.
export
TTC Ident where
  toBuf {sp} i
      = do let id = identId i
           Just n <- coreLift (Array.World.read sp.numbered id)
             | Nothing => do
                 Just kn <- coreLift $ do
                   idx <- readIORef sp.next
                   let kn : Nat = cast idx
                   Wrote <- Array.World.write sp.numbered id kn
                     | NoSlot => pure Nothing
                   Wrote <- Array.World.write sp.texts idx i.text
                     | NoSlot => pure Nothing
                   writeIORef sp.next (idx + 1)
                   pure (Just kn)
                   | Nothing => throw (InternalError ("Invalid Ident id " ++ show id))
                 putNatural kn
           putNatural n

  fromBuf {ids}
      = do n <- getNatural
           let Just i = identAt ids.identifiers n
             | Nothing => corrupt "Ident"
           pure i

||| A writer's table of identifiers, in number order: the count, then each
||| text.
export
putSpellings : {auto b : BinCursor} -> Spelling -> Core ()
putSpellings s
    = do n <- coreLift (readIORef s.next)
         putCompactInt n
         forEachCell s.texts 0 (cast n) putText

||| A file's table of identifiers, each text interned in the session's table
||| once, at its number in the file.
export
getSpellings : {auto b : BinCursor} -> {auto ids : Ref Interned Idents} -> Core Spellings
getSpellings
    = do n <- getCompactInt
         when (n < 0) $ corrupt "identifiers"
         table <- get Interned
         (xs, table') <- texts (integerToNat (cast n)) table []
         put Interned table'
         pure (spellingsOf xs)
  where
    texts : Nat -> Idents -> List Ident -> Core (List Ident, Idents)
    texts Z table acc = pure (reverse acc, table)
    texts (S k) table acc
        = do t <- getText
             let (i, table') = internIn t table
             texts k table' (i :: acc)

||| Append `len` bytes from `src` starting at `start` without length prefix.
export
appendSlice : {auto b : BinCursor} -> Buffer -> (start, len : Int) -> Core ()
appendSlice {b} src start len
    = when (len > 0) $ writeFixed b len (\buf, loc => copyData src start len buf loc)

||| A blob's bytes appended as they are, with no length before them: the
||| rest of what a reader reads goes on into them.
export
appendRaw : {auto b : BinCursor} -> Binary -> Core ()
appendRaw val = appendSlice (buf val) 0 (used val)

export
TTC Binary where
  toBuf val
    = do let len = used val
         toBuf len
         appendSlice (buf val) 0 len

  -- A blob read is its bytes where the buffer read holds them, which no
  -- reader writes: no copy is made of them.
  fromBuf {b}
    = do len <- fromBuf {a = Int}
         when (len < 0) $ throw (TTCError (EndOfBuffer "Binary"))
         Just slice <- coreLift $ do
           at <- readIORef b.locRef
           used <- readIORef b.usedRef
           if used - at >= len
              then do buf <- readIORef b.bufRef
                      let end = at + len
                      writeIORef b.locRef end
                      pure (Just (MkBin buf at end end))
              else pure Nothing
           | Nothing => throw (TTCError (EndOfBuffer "Binary"))
         pure slice

export
TTC Bool where
  toBuf False = tag 0
  toBuf True = tag 1
  fromBuf
      = case !getTag of
             0 => pure False
             1 => pure True
             _ => corrupt "Bool"

export
TTC Char where
  toBuf c = toBuf (cast {to=Int} c)
  fromBuf
      = do i <- fromBuf
           pure (cast {from=Int} i)

export
TTC Double where
  toBuf {b} val = writeFixed b 8 (\buf, loc => setDouble buf loc val)

  fromBuf {b}
    = do Just val <- readFixed b 8 getDouble
           | Nothing => throw (TTCError (EndOfBuffer "Double"))
         pure val

export
(TTC a, TTC b) => TTC (a, b) where
  toBuf (x, y)
     = do toBuf x
          toBuf y
  fromBuf
     = do x <- fromBuf
          y <- fromBuf
          pure (x, y)

export
TTC () where
  toBuf () = pure ()
  fromBuf = pure ()

export
(TTC a, {y : a} -> TTC (p y)) => TTC (DPair a p) where
  toBuf (vs ** tm)
      = do toBuf vs
           toBuf tm

  fromBuf
      = do x <- fromBuf
           p <- fromBuf
           pure (x ** p)

export
TTC a => TTC (Maybe a) where
  toBuf Nothing
     = tag 0
  toBuf (Just val)
     = do tag 1
          toBuf val

  fromBuf
     = case !getTag of
            0 => pure Nothing
            1 => do val <- fromBuf
                    pure (Just val)
            _ => corrupt "Maybe"

export
TTC a => TTC (WithDefault a def) where
  toBuf def = onWithDefault
                  (tag 0)
                  (\v => do tag 1
                            toBuf v)
                  def

  fromBuf
     = case !getTag of
            0 => pure defaulted
            1 => do val <- fromBuf
                    pure (specified val)
            _ => corrupt "WithDefault"

export
(TTC a, TTC b) => TTC (Either a b) where
  toBuf (Left val)
     = do tag 0
          toBuf val
  toBuf (Right val)
     = do tag 1
          toBuf val

  fromBuf
     = case !getTag of
            0 => do val <- fromBuf
                    pure (Left val)
            1 => do val <- fromBuf
                    pure (Right val)
            _ => corrupt "Either"

export
TTC a => TTC (List a) where
  toBuf xs
      = do toBuf (TailRec_length xs)
           traverse_ (toBuf) xs
    where
      ||| Tail-recursive length as buffer sizes can get large
      |||
      ||| Once we port to Idris2, can use Data.List.TailRec.length instead
      length_aux : List a -> Int -> Int
      length_aux [] len = len
      length_aux (_::xs) len = length_aux xs (1 + len)

      TailRec_length : List a -> Int
      TailRec_length xs = length_aux xs 0

  fromBuf
      = do len <- fromBuf {a = Int}
           readElems [] (integerToNat (cast len))
    where
      readElems : List a -> Nat -> Core (List a)
      readElems xs Z = pure (reverse xs)
      readElems xs (S k)
          = do val <- fromBuf
               readElems (val :: xs) k

export
TTC a => TTC (List1 a) where
  toBuf xxs
     = do toBuf (head xxs)
          toBuf (tail xxs)

  fromBuf = do
    x <- fromBuf
    xs <- fromBuf
    pure (x ::: xs)

export
{n : Nat} -> TTC a => TTC (Vect n a) where
  toBuf xs = writeAll xs
    where
      writeAll : forall n . Vect n a -> Core ()
      writeAll [] = pure ()
      writeAll (x :: xs) = do toBuf x; writeAll xs

  fromBuf {n} = rewrite sym (plusZeroRightNeutral n) in readElems [] n
    where
      readElems : Vect done a -> (todo : Nat) -> Core (Vect (todo + done) a)
      readElems {done} xs Z
          = pure (reverse xs)
      readElems {done} xs (S k)
          = do val <- fromBuf
               rewrite (plusSuccRightSucc k done)
               readElems (val :: xs) k

%hide Fin.fromInteger

-- An integer is written as its sign and its magnitude's limbs: 32 bits
-- each, least significant first, the last never zero, so zero has none.
-- There is a limb at every place whose weight, 2^(32 * place), is at most
-- the magnitude; the limb is the magnitude shifted right by that place's
-- bits and cut to 32 of them. The places end by Nat's arithmetic, whatever
-- the host's shifts give: each weight is the one before it times 2^32
-- (`Core.Primitives.Host.limbBase`, held by name so that no type here holds
-- it in unary), so the room the weights leave below the magnitude shrinks
-- at every place (`roomShrinks`), and the recursion is on that room's
-- accessibility, erased. The machine compares a weight with the magnitude
-- by `compareNat`, which both hosts run on integers.

-- Where a weight stands against the magnitude, by the machine's comparison:
-- past it, or within it, with the evidence.
data Placed : Nat -> Nat -> Type where
  Past : Placed w m
  Within : (0 _ : Nat.LTE w m) -> Placed w m

0 ltNotGT : EqOrd.LT = EqOrd.GT -> Void
ltNotGT Refl impossible

0 eqNotGT : EqOrd.EQ = EqOrd.GT -> Void
eqNotGT Refl impossible

-- A weight the comparison does not put past the magnitude is within it.
0 notPast : (w, m : Nat) -> Not (compareNat w m = EqOrd.GT) -> Nat.LTE w m
notPast Z m _ = LTEZero
notPast (S w) Z past = absurd (past Refl)
notPast (S w) (S m) past = LTESucc (notPast w m past)

placed : (w, m : Nat) -> Placed w m
placed w m with (compareNat w m) proof cmp
  _ | EqOrd.GT = Past
  _ | EqOrd.LT = Within (notPast w m (\past => ltNotGT (trans (sym cmp) past)))
  _ | EqOrd.EQ = Within (notPast w m (\past => eqNotGT (trans (sym cmp) past)))

-- Taking off at most a weight leaves at least as much.
0 minusSelf : (n, c : Nat) -> Nat.LTE (minus n c) n
minusSelf Z c = LTEZero
minusSelf (S n) Z = reflexive
minusSelf (S n) (S c) = lteSuccRight (minusSelf n c)

0 minusAntitone : (n : Nat) -> Nat.LTE a c -> Nat.LTE (minus n c) (minus n a)
minusAntitone n (LTEZero {right = c}) = rewrite minusZeroRight n in minusSelf n c
minusAntitone Z (LTESucc _) = LTEZero
minusAntitone (S n) (LTESucc le) = minusAntitone n le

-- What a magnitude leaves past a weight within it, one more.
0 minusSucc : Nat.LTE w m -> minus (S m) w = S (minus m w)
minusSucc (LTEZero {right = m}) = rewrite minusZeroRight m in Refl
minusSucc (LTESucc le) = minusSucc le

-- A natural is at most itself times a positive one.
0 selfBelowTimes : (w : Nat) -> Nat.LTE 1 b -> Nat.LTE w (w * b)
selfBelowTimes Z _ = LTEZero
selfBelowTimes (S w) one = plusLteMonotone one (selfBelowTimes w one)

-- A positive weight times at least two is past it.
0 pastItself : (w : Nat) -> Nat.LTE 1 w -> Nat.LTE 2 b -> Nat.LTE (S w) (w * b)
pastItself Z one _ = void (succNotLTEzero one)
pastItself (S w) _ two = plusLteMonotone two (selfBelowTimes w (lteSuccLeft two))

0 roomShrinks : {m, w, b : Nat} -> Nat.LTE 1 w -> Nat.LTE 2 b -> Nat.LTE w m -> Nat.LT (minus (S m) (w * b)) (minus (S m) w)
roomShrinks one two within =
  rewrite minusSucc within in LTESucc (minusAntitone (S m) (pastItself w one two))

0 weightPositive : {w, b : Nat} -> Nat.LTE 1 w -> Nat.LTE 2 b -> Nat.LTE 1 (w * b)
weightPositive one two = transitive (LTESucc LTEZero) (pastItself w one two)

total
limbsFrom : (m : Nat) -> (w : Nat) -> (shift : Integer) -> (0 _ : Nat.LTE 1 w) ->
            (0 _ : Accessible Nat.LT (minus (S m) w)) -> List Int
limbsFrom m w shift one (Access rec) = case placed w m of
  Past => []
  Within within =>
    fromInteger (prim__and_Integer (prim__shr_Integer (natToInteger m) shift) 0xffffffff) ::
    limbsFrom m (w * limbBase) (shift + 32) (weightPositive one limbBaseAbove)
              (rec _ (roomShrinks one limbBaseAbove within))

-- A magnitude's limbs, from the place whose weight is one.
toLimbs : Nat -> List Int
toLimbs m = limbsFrom m 1 0 (LTESucc LTEZero) (wellFounded _)

fromLimbs : List Int -> Integer
fromLimbs [] = 0
fromLimbs (x :: xs) = cast x + prim__shl_Integer (fromLimbs xs) 32

export
TTC Integer where
  toBuf val
    = if val < 0
         then do tag 0
                 toBuf (toLimbs (integerToNat (-val)))
         else do tag 1
                 toBuf (toLimbs (integerToNat val))
  fromBuf
    = do val <- getTag
         case val of
              0 => do val <- fromBuf
                      pure (-(fromLimbs val))
              1 => do val <- fromBuf
                      pure (fromLimbs val)
              _ => corrupt "Integer"

export
TTC Bits8 where
  toBuf x = toBuf $ cast {to = Int} x
  fromBuf = cast {from = Int} <$> fromBuf

export
TTC Bits16 where
  toBuf x = toBuf $ cast {to = Int} x
  fromBuf = cast {from = Int} <$> fromBuf

export
TTC Bits32 where
  toBuf x = toBuf $ cast {to = Integer} x
  fromBuf = cast {from = Integer} <$> fromBuf

export
TTC Bits64 where
  toBuf x = toBuf $ cast {to = Integer} x
  fromBuf = cast {from = Integer} <$> fromBuf

export
TTC Int8 where
  toBuf x = toBuf $ cast {to = Int} x
  fromBuf = cast {from = Int} <$> fromBuf

export
TTC Int16 where
  toBuf x = toBuf $ cast {to = Int} x
  fromBuf = cast {from = Int} <$> fromBuf

export
TTC Int32 where
  toBuf x = toBuf $ cast {to = Int} x
  fromBuf = cast {from = Int} <$> fromBuf

export
TTC Int64 where
  toBuf x = toBuf $ cast {to = Integer} x
  fromBuf = cast {from = Integer} <$> fromBuf

export
TTC Nat where
  toBuf val = toBuf (cast {to=Integer} val)
  fromBuf
     = do val <- fromBuf
          pure (fromInteger val)

-- A set is written as its words, each of which has no sign, so whatever
-- bytes are read give a set; written as an integer, a set could be read
-- back negative.
export
TTC NatSet where
  toBuf ns = toBuf (NatSet.toWords ns)
  fromBuf = NatSet.fromWords <$> fromBuf

export
TTC a => TTC (SnocList a) where
  toBuf xs
      = do toBuf (TailRec_length xs)
           traverse_ toBuf xs
    where
      ||| Tail-recursive length as buffer sizes can get large
      |||
      ||| Once we port to Idris2, can use Data.List.TailRec.length instead
      length_aux : SnocList a -> Int -> Int
      length_aux [<] len = len
      length_aux (xs :< _) len = length_aux xs (1 + len)

      TailRec_length : SnocList a -> Int
      TailRec_length xs = length_aux xs 0

  fromBuf
      = do len <- fromBuf {a = Int}
           readElems [<] (integerToNat (cast len))
    where
      readElems : SnocList a -> Nat -> Core (SnocList a)
      readElems xs Z = pure (reverse xs)
      readElems xs (S k)
          = do val <- fromBuf
               readElems (xs :< val) k
