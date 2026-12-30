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
import Data.List1
import Data.Nat
import Data.SortedMap

import Libraries.Data.NameMap
import Libraries.Data.NatSet
import public Libraries.Utils.Binary
import public Libraries.Utils.String
import Libraries.Data.WithDefault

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

internInto : String -> (k -> m -> Maybe Nat) -> (k -> Nat -> m -> m) ->
             IORef m -> WorldArray k -> IORef Int -> k -> Core Nat
internInto label find putMap mapRef arr nextRef k
    = do m <- coreLift (readIORef mapRef)
         case find k m of
              Just i => pure i
              Nothing => do
                Just kn <- coreLift $ do
                  idx <- readIORef nextRef
                  let kn : Nat = cast idx
                  Wrote <- Array.World.write arr idx k
                    | NoSlot => pure Nothing
                  writeIORef mapRef (putMap k kn m)
                  writeIORef nextRef (idx + 1)
                  pure (Just kn)
                  | Nothing => throw (InternalError (label ++ " table overflow"))
                pure kn

||| The number of a full name in the file's table: the one it was given,
||| or the next, given now. A resolved name is no full name: the writer
||| makes it full first (`numberOfEntry`).
export
numberOfName : {auto sp : Spelling} -> Name -> Core Nat
numberOfName (Resolved i) = throw (InternalError ("Can't write resolved name " ++ show i))
numberOfName {sp} n = internInto "Name" NameMap.lookup NameMap.insert sp.named sp.names sp.nextName n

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
numberOfLocale {sp} l = internInto "Locale" SortedMap.lookup SortedMap.insert sp.localed sp.locales sp.nextLocale l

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

||| What `get` reads of `bytes`, which must be all of them.
export
readWhole : String -> Binary -> (BinCursor -> Core a) -> Core a
readWhole ty bytes get
    = do b <- openBinary bytes
         x <- get b
         if !remaining == 0 then pure x else corrupt ty

||| Refuses a length or a count above the bytes left, before room is made
||| for what it counts: a file holds nothing in a list or a table that takes
||| no bytes. The number stays the caller's own, so what is known of it where
||| it was read is known in the loop it counts.
export
fits : {auto b : BinCursor} -> Cast n Int => String -> n -> Core ()
fits {b} ty n
    = do left <- coreLift (remainingInt b)
         let k = cast {to = Int} n
         if k >= 0 && k <= left then pure () else corrupt ty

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

-- The numbers `putCompactInt` writes in one byte.
inOneByte : Int -> Bool
inOneByte n = n >= -127 && n < 128

||| An Int in one byte from -127 to 127, else a marker byte and eight.
export
putCompactInt : {auto b : BinCursor} -> Int -> Core ()
putCompactInt {b} val
    = if inOneByte val
         then tag (val + 127)
         else writeFixed b 9 (\buf, loc => do setBits8 buf loc 255; setInt buf (loc + 1) val)

export
getCompactInt : {auto b : BinCursor} -> Core Int
getCompactInt
    = case !getTag of
           255 => do n <- getRawInt
                     if inOneByte n then corrupt "Int" else pure n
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

-- Total RFC 3629 UTF-8 validator over unpadded `[pos, end)` slices with an
-- 8-byte ASCII SWAR fast-path and binary-doubled fuel (zero `Nat` per byte,
-- covers > 2 GiB in `Int` offsets, fails closed on exhaustion).
validUtf8Slice : Buffer -> (pos, end : Int) -> IO Bool
validUtf8Slice buf start end = ramp 28 3 start
  where
    cont : Bits8 -> Bool
    cont b = prim__and_Bits8 b 0xC0 == 0x80

    step : Int -> IO Int
    step p = getBits8 buf p >>= \b0 =>
      if b0 < 0x80 then pure (p + 1)
      else if b0 >= 0xC2 && b0 <= 0xDF && p + 2 <= end then
        getBits8 buf (p + 1) >>= \b1 => pure (if cont b1 then p + 2 else -1)
      else if b0 >= 0xE0 && b0 <= 0xEF && p + 3 <= end then do
        b1 <- getBits8 buf (p + 1)
        b2 <- getBits8 buf (p + 2)
        let ok1 = (b0 == 0xE0 && b1 >= 0xA0 && b1 <= 0xBF) ||
                  (b0 == 0xED && b1 >= 0x80 && b1 <= 0x9F) ||
                  (b0 /= 0xE0 && b0 /= 0xED && cont b1)
        pure (if ok1 && cont b2 then p + 3 else -1)
      else if b0 >= 0xF0 && b0 <= 0xF4 && p + 4 <= end then do
        b1 <- getBits8 buf (p + 1)
        b2 <- getBits8 buf (p + 2)
        b3 <- getBits8 buf (p + 3)
        let ok1 = (b0 == 0xF0 && b1 >= 0x90 && b1 <= 0xBF) ||
                  (b0 == 0xF4 && b1 >= 0x80 && b1 <= 0x8F) ||
                  (b0 /= 0xF0 && b0 /= 0xF4 && cont b1)
        pure (if ok1 && cont b2 && cont b3 then p + 4 else -1)
      else pure (-1)

    go : Nat -> Int -> IO Int
    go Z p =
      if p >= end then pure p
      else if p + 8 <= end then
        getBits64 buf p >>= \w =>
          if prim__and_Bits64 w 0x8080808080808080 == 0 then pure (p + 8) else step p
      else step p
    go (S k) p = do
      p1 <- go k p
      if p1 < 0 || p1 >= end then pure p1 else go k p1

    ramp : Nat -> Nat -> Int -> IO Bool
    ramp Z _ p = pure (p >= end)
    ramp (S steps) exp p = do
      p1 <- go exp p
      if p1 < 0 then pure False else if p1 >= end then pure True else ramp steps (S exp) p1

export
getText : {auto b : BinCursor} -> Core String
getText {b}
    = do len <- getCompactInt
         fits "String" len
         if len == 0
            then pure ""
            else do Just (Just val) <- readFixed b len (\buf, loc => do
                                         ok <- validUtf8Slice buf loc (loc + len)
                                         if ok then Just <$> getString buf loc len else pure Nothing)
                      | _ => corrupt "String"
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

-- The scalar reader reports the exact byte reached by a failed read. It
-- refuses a number in a longer form than `setNatural` gives it.
-- A column commits only successful reads and rejects the whole column
-- if any cell was missing.
public export
data NumberRead = NumberAt Int Int | BadNumber Int TTCErrorMsg

-- A number read in a form that begins at `least`.
inForm : (least, next, n : Int) -> NumberRead
inForm least next n = if n < least then BadNumber next (Corrupt "number") else NumberAt next n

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
              True => MkIORes (inForm 128 (pos + 2) (cast lo - 128 + 128 * cast hi)) w2
              False => case lo == 255 && hi == 255 of
                False => MkIORes (BadNumber (pos + 2) (Corrupt "number")) w2
                True => case end - pos >= 10 of
                  False => MkIORes (BadNumber (pos + 2) (EndOfBuffer "number")) w2
                  True =>
                    let MkIORes v w3 = toPrim (getInt buf (pos + 2)) w2 in
                    MkIORes (inForm 16384 (pos + 10) v) w3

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

unsignedOf : Int -> Nat
unsignedOf n = cast (if n >= 0 then 2 * n else -2 * n - 1)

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

||| Read `n` length-prefixed identifier texts and intern them in order.
export
internTexts : {auto b : BinCursor} -> Nat -> Idents -> List Ident -> Core (List Ident, Idents)
internTexts Z table acc = pure (reverse acc, table)
internTexts (S k) table acc
    = do t <- getText
         let (i, table') = internIn t table
         internTexts k table' (i :: acc)

||| A file's table of identifiers, each text interned in the session's table
||| once, at its number in the file.
export
getSpellings : {auto b : BinCursor} -> {auto ids : Ref Interned Idents} -> Core Spellings
getSpellings
    = do n <- getCompactInt
         fits "identifiers" n
         table <- get Interned
         (xs, table') <- internTexts (integerToNat (cast n)) table []
         put Interned table'
         pure (spellingsOf xs)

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
    = do len <- getCompactInt
         fits "Binary" len
         coreLift $ do
           at <- readIORef b.locRef
           buf <- readIORef b.bufRef
           let end = at + len
           writeIORef b.locRef end
           pure (MkBin buf at end end)

export
TTC Bool where
  toBuf False = tag 0
  toBuf True = tag 1
  fromBuf
      = case !getTag of
             0 => pure False
             1 => pure True
             _ => corrupt "Bool"

-- A value written as what `to` makes of it, read back by `from`. What `to`
-- makes of no value is refused, where `from` would wrap, clamp or drop it.
getAs : {auto b : BinCursor} -> {auto ids : FileTables} -> TTC n => Eq n =>
        String -> (to : a -> n) -> (from : n -> a) -> Core a
getAs ty to from
    = do n <- fromBuf
         let x = from n
         if to x == n then pure x else corrupt ty

export
TTC Char where
  toBuf c = toBuf (cast {to=Int} c)
  fromBuf = getAs "Char" (cast {to=Int}) cast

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
  toBuf def = toBuf (onWithDefault Nothing Just def)
  fromBuf = maybe defaulted specified <$> fromBuf

export
TTC a => TTC (List a) where
  toBuf xs
      = do putCompactInt (foldl (\n, _ => n + 1) 0 xs)
           traverse_ toBuf xs

  fromBuf
      = do len <- getCompactInt
           fits "List" len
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

  fromBuf = do x <- fromBuf; (x :::) <$> fromBuf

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

-- The magnitude of the limbs `toLimbs` writes. From any place up they give
-- none of zero, or the last would be zero.
fromLimbs : List Int -> Core Integer
fromLimbs [] = pure 0
fromLimbs (x :: xs)
    = do high <- fromLimbs xs
         let m = cast x + prim__shl_Integer high 32
         if x < 0 || x > 0xffffffff || m == 0 then corrupt "Integer" else pure m

export
TTC Integer where
  toBuf val
    = do tag (if val < 0 then 0 else 1)
         toBuf (toLimbs (integerToNat (abs val)))
  fromBuf
    = case !getTag of
           0 => do m <- fromLimbs !fromBuf
                   if m == 0 then corrupt "Integer" else pure (-m)
           1 => fromLimbs !fromBuf
           _ => corrupt "Integer"

export
TTC Bits8 where
  toBuf x = toBuf $ cast {to = Int} x
  fromBuf = getAs "Bits8" (cast {to = Int}) cast

export
TTC Bits16 where
  toBuf x = toBuf $ cast {to = Int} x
  fromBuf = getAs "Bits16" (cast {to = Int}) cast

export
TTC Bits32 where
  toBuf x = toBuf $ cast {to = Integer} x
  fromBuf = getAs "Bits32" (cast {to = Integer}) cast

export
TTC Bits64 where
  toBuf x = toBuf $ cast {to = Integer} x
  fromBuf = getAs "Bits64" (cast {to = Integer}) cast

export
TTC Int8 where
  toBuf x = toBuf $ cast {to = Int} x
  fromBuf = getAs "Int8" (cast {to = Int}) cast

export
TTC Int16 where
  toBuf x = toBuf $ cast {to = Int} x
  fromBuf = getAs "Int16" (cast {to = Int}) cast

export
TTC Int32 where
  toBuf x = toBuf $ cast {to = Int} x
  fromBuf = getAs "Int32" (cast {to = Int}) cast

export
TTC Int64 where
  toBuf x = toBuf $ cast {to = Integer} x
  fromBuf = getAs "Int64" (cast {to = Integer}) cast

export
TTC Nat where
  toBuf val = toBuf (cast {to=Integer} val)
  fromBuf = getAs "Nat" (cast {to=Integer}) fromInteger

-- A set is written as its words, the last of them never zero.
export
TTC NatSet where
  toBuf ns = toBuf (NatSet.toWords ns)
  fromBuf = getAs "NatSet" NatSet.toWords NatSet.fromWords
