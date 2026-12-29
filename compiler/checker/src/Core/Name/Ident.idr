-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| An identifier, interned: a session holds one table of every text it has
||| met as an identifier, each once, at its own id, so two identifiers are
||| equal exactly when their ids are, and ordered as their ids are, and
||| nothing compares their text to decide either. The text is the
||| identifier's own, kept with its id for printing: it is the one string
||| the table holds, not a copy of it. What must not depend on the session,
||| a file's order or a message's, is in the order of the text
||| (`contentOrder`), at the one place it is written.
|||
||| Only the table makes an identifier, so none holds an id the table gives
||| another text. Its first ids are the known vocabulary's
||| (`Core.Name.Known`), each at its ordinal: an identifier the compiler's
||| code spells is a constant, `known k`, and never needs the table.
module Core.Name.Ident

import public Core.Name.Known

import Libraries.Data.StringMap
import Libraries.Text.PrettyPrint.Prettyprinter

import Array
import Data.Bits
import Data.Buffer
import Data.IOArray
import Data.IORef
import System

%default total

export
record Ident where
  constructor MkIdent
  index : Int
  spelled : String
  lexical : IdentClass

||| How the identifier is spelled, for a human.
export
(.text) : Ident -> String
(.text) i = i.spelled

||| The identifier's id in its session's table: what a writer of a file
||| numbers its identifiers by.
export
identId : Ident -> Int
identId i = i.index

||| The class the identifier's text gives it (an operator, a lowercase or
||| an uppercase word, or another), read once, where the text became an
||| identifier.
export
identClass : Ident -> IdentClass
identClass i = i.lexical

classOf : String -> IdentClass
classOf s = case strUncons (prim__strSubstr 0 1 s) of
  Just (c, _) => initialClass c
  Nothing => Other

export
Eq Ident where
  a == b = a.index == b.index

||| An order of identifiers, and of what is made of them, by their texts:
||| the same in every session, whichever identifier the session met first.
public export
interface ContentOrder a where
  contentOrder : a -> a -> Ordering

||| Which order of identifiers a structure of them is ordered over: the ids'
||| (`Ord`, the session's) or the texts' (`contentOrder`). First-order dispatch
||| avoids per-step closure allocation on both hosts.
public export
data IdentOrder = ById | ByText

||| Two identifiers in an order. By the text, one id is one text, so two
||| identifiers of one id are one, their texts unread.
export
compareIdentsBy : IdentOrder -> Ident -> Ident -> Ordering
compareIdentsBy ById a b = compare a.index b.index
compareIdentsBy ByText a b = if a.index == b.index then EQ else compare a.spelled b.spelled

||| Two lists of identifiers in an order of identifiers: the first pair that
||| differ decides, and a list comes before a longer one it begins.
export
compareIdentListsBy : IdentOrder -> List Ident -> List Ident -> Ordering
compareIdentListsBy _ [] [] = EQ
compareIdentListsBy _ [] (_ :: _) = LT
compareIdentListsBy _ (_ :: _) [] = GT
compareIdentListsBy o (x :: xs) (y :: ys) = case compareIdentsBy o x y of
  EQ => compareIdentListsBy o xs ys
  r => r

export
Ord Ident where
  compare a b = compareIdentsBy ById a b

export
ContentOrder Ident where
  contentOrder a b = compareIdentsBy ByText a b

export
ContentOrder (List Ident) where
  contentOrder xs ys = compareIdentListsBy ByText xs ys

export
Show Ident where
  show = spelled

export
Pretty Void Ident where
  pretty = pretty . spelled

||| The known identifier: its ordinal is its id in every session's table.
export
known : Known -> Ident
known k = let MkKnownIdent i s c = knownIdent k in MkIdent i s c

||| Which known identifier this is, if it is one.
export
knownOf : Ident -> Maybe Known
knownOf i = fromOrdinal i.index

fnvOffset : Bits64
fnvOffset = 14695981039346656037

fnvPrime : Bits64
fnvPrime = 1099511628211

avalanche64 : Bits64 -> Bits64
avalanche64 h0 =
  let h1 = (xor h0 (shiftR h0 33)) * 0xff51afd7ed558ccd
      h2 = (xor h1 (shiftR h1 33)) * 0xc4ceb9fe1a85ec53
  in xor h2 (shiftR h2 33)

initScratchSize : Int
initScratchSize = 256

initArenaSize : Int
initArenaSize = 16384

-- Hash `len` bytes starting at `off` in `buf` with FNV-1a-64 in 64-bit chunks
-- followed by trailing bytes + Murmur3 finalizer. Matches `hashStringIn`
-- bit-for-bit with zero copies and zero allocations.
hashBufferSlice : Buffer -> (off, len : Int) -> IO Bits64
hashBufferSlice buf off len =
  if len <= 0
     then pure (avalanche64 fnvOffset)
     else let words = len `div` 8
              done = words * 8 in
          pure (avalanche64 !(hashBytes (off + done) (cast {to = Nat} (len - done))
                                        !(hashWords off (cast {to = Nat} words) fnvOffset)))
  where
    hashWords : Int -> Nat -> Bits64 -> IO Bits64
    hashWords _ Z h = pure h
    hashWords i (S rem) h = hashWords (i + 8) rem ((xor h !(getBits64 buf i)) * fnvPrime)

    hashBytes : Int -> Nat -> Bits64 -> IO Bits64
    hashBytes _ Z h = pure h
    hashBytes i (S rem) h = hashBytes (i + 1) rem ((xor h (cast !(getBits8 buf i))) * fnvPrime)

-- Compare `len` bytes at `bufA[offA..]` and `bufB[offB..]` in 64-bit chunks.
bufSlicesEq : Buffer -> Int -> Buffer -> Int -> Int -> IO Bool
bufSlicesEq bufA offA bufB offB len = do
  let words = len `div` 8
  if !(eqWords offA offB (cast {to = Nat} words))
     then let done = words * 8 in
          eqBytes (offA + done) (offB + done) (cast {to = Nat} (len - done))
     else pure False
  where
    eqWords : Int -> Int -> Nat -> IO Bool
    eqWords _ _ Z = pure True
    eqWords i j (S rem) =
      if !(getBits64 bufA i) == !(getBits64 bufB j) then eqWords (i + 8) (j + 8) rem else pure False

    eqBytes : Int -> Int -> Nat -> IO Bool
    eqBytes _ _ Z = pure True
    eqBytes i j (S rem) =
      if !(getBits8 bufA i) == !(getBits8 bufB j) then eqBytes (i + 1) (j + 1) rem else pure False

-- Scratch outcome after hashing a String: avoids copying `SessionTable` when
-- the existing scratch fits while reporting a grown buffer so hits retain it.
data ScratchHash = SameScratch Bits64 Int | GrownScratch Bits64 Int Buffer

-- Hash the UTF-8 bytes of `s` with FNV-1a-64 in 64-bit chunks using a reusable
-- scratch buffer, leaving the UTF-8 bytes at offset 0 of the active scratch.
hashStringIn : Buffer -> String -> IO ScratchHash
hashStringIn buf s = do
  let len = stringByteLength s
  if len <= 0
     then pure (SameScratch (avalanche64 fnvOffset) 0)
     else do
       sz <- rawSize buf
       if len <= sz
          then do setString buf 0 s
                  pure (SameScratch !(hashBufferSlice buf 0 len) len)
          else do let newSz = Prelude.max len (Prelude.max initScratchSize (sz * 2))
                  Just buf' <- newBuffer newSz
                    | Nothing => die "Core.Name.Ident: out of memory growing scratch buffer"
                  setString buf' 0 s
                  pure (GrownScratch !(hashBufferSlice buf' 0 len) len buf')

-- Power-of-2 bucket index in [0, mask], masking in Bits64 before casting to Int
-- so the high bit never sign-extends.
bucketOf : Bits64 -> Int -> Int
bucketOf h mask = cast {from = Bits64, to = Int} (h .&. cast {from = Int, to = Bits64} mask)

%prefix_record_projections off

record HashIdent where
  constructor MkHashIdent
  hash : Bits64
  byteOff : Int
  byteLen : Int
  ident : Ident

record SessionTable where
  constructor MkSessionTable
  cap : Int
  mask : Int
  limit : Int
  used : Int
  slots : IOArray HashIdent
  scratch : Buffer
  arena : Buffer
  arenaCap : Int
  arenaUsed : Int

%prefix_record_projections on

||| Open-addressed power-of-2 hash table backing a live single-threaded session's
||| identifier interner. Pre-seeded with `Core.Name.Known`; load factor stays at
||| most 0.625 (<= 0.65) by doubling rehash on cached `Bits64` hashes.
export
record SessionIdents where
  constructor MkSessionIdents
  state : IORef SessionTable

-- Verified empty bucket bound by erased array identity and linear (quantity 1)
-- consumption. `OpenSlot` is unboxed as raw `Int`; no probe ever returns it,
-- and it is constructed only at the exact `Nothing` read that immediately hands
-- it to `placeEntry` / `publishFresh` with no intervening table mutation.
data OpenSlot : (0 slots : IOArray HashIdent) -> Type where
  MkOpenSlot : (slot : Int) -> OpenSlot slots

data MissSlot : (0 slots : IOArray HashIdent) -> Type where
  EmptySlot : (1 _ : OpenSlot slots) -> MissSlot slots
  TableFull : MissSlot slots

%inline
writeOpenSlot : (slots : IOArray HashIdent) -> (1 _ : OpenSlot slots) -> HashIdent -> IO ()
writeOpenSlot slots (MkOpenSlot slot) entry = ignore (writeArray slots slot entry)

placeFresh : IOArray HashIdent -> Int -> HashIdent -> Int -> Nat -> IO ()
placeFresh _ _ _ _ Z = pure ()
placeFresh dst mask e idx (S rem) = do
  Nothing <- readArray dst idx
    | Just _ => placeFresh dst mask e ((idx + 1) .&. mask) rem
  ignore (writeArray dst idx e)

-- Double the slot array and reinsert all entries plus `entry` via `placeFresh`;
-- accepts no `OpenSlot`, so a pre-growth index cannot be applied to `dst`.
rehashAndPlace : SessionTable -> HashIdent -> Int -> Buffer -> Int -> Int -> IO SessionTable
rehashAndPlace tbl entry nextUsed arena' arenaCap' arenaUsed' = do
  let newCap = tbl.cap * 2
      newMask = newCap - 1
      capNat = cast {to = Nat} newCap
  dst <- newArray newCap
  copyAll tbl.slots dst newMask capNat 0 (cast {to = Nat} tbl.cap)
  placeFresh dst newMask entry (bucketOf entry.hash newMask) capNat
  pure (MkSessionTable newCap newMask (tbl.limit * 2) nextUsed dst tbl.scratch arena' arenaCap' arenaUsed')
  where
    copyAll : IOArray HashIdent -> IOArray HashIdent -> Int -> Nat -> Int -> Nat -> IO ()
    copyAll _ _ _ _ _ Z = pure ()
    copyAll src dst mask capNat i (S rem) = do
      Just e <- readArray src i
        | Nothing => copyAll src dst mask capNat (i + 1) rem
      placeFresh dst mask e (bucketOf e.hash mask) capNat
      copyAll src dst mask capNat (i + 1) rem

-- Linearly consumes the verified `MissSlot` exactly once: writes directly to
-- `tbl.slots` below load limit, or retires the hole and rehashes into a fresh
-- array when at limit or full.
commitSlot : (tbl : SessionTable) -> (1 _ : MissSlot tbl.slots) ->
             HashIdent -> Buffer -> Int -> Int -> IO SessionTable
commitSlot tbl (EmptySlot openSlot) entry arena' arenaCap' arenaUsed' =
  let nextUsed = tbl.used + 1 in
  case tbl.used < tbl.limit of
    True => io_bind (writeOpenSlot tbl.slots openSlot entry) (\_ =>
              pure (MkSessionTable tbl.cap tbl.mask tbl.limit nextUsed tbl.slots tbl.scratch arena' arenaCap' arenaUsed'))
    False => case openSlot of
               MkOpenSlot _ => rehashAndPlace tbl entry nextUsed arena' arenaCap' arenaUsed'
commitSlot tbl TableFull entry arena' arenaCap' arenaUsed' =
  rehashAndPlace tbl entry (tbl.used + 1) arena' arenaCap' arenaUsed'

-- Single owner of arena append (preserving existing offsets on relocation),
-- direct-vs-growth placement, and `used` accounting for every table insertion.
placeEntry : (tbl : SessionTable) -> (1 _ : MissSlot tbl.slots) ->
             Bits64 -> Buffer -> (off, len : Int) -> Ident -> IO SessionTable
placeEntry tbl miss h srcBuf off len id = case len <= 0 of
  True => commitSlot tbl miss (MkHashIdent h tbl.arenaUsed len id) tbl.arena tbl.arenaCap tbl.arenaUsed
  False =>
    let aOff = tbl.arenaUsed
        need = aOff + len in
    case need <= tbl.arenaCap of
      True => io_bind (copyData srcBuf off len tbl.arena aOff) (\_ =>
                commitSlot tbl miss (MkHashIdent h aOff len id) tbl.arena tbl.arenaCap need)
      False =>
        let newCap = Prelude.max need (Prelude.max initArenaSize (tbl.arenaCap * 2)) in
        io_bind (newBuffer newCap) (\mBuf => case mBuf of
          Nothing => case miss of
            EmptySlot (MkOpenSlot _) => die "Core.Name.Ident: out of memory growing identifier arena"
            TableFull => die "Core.Name.Ident: out of memory growing identifier arena"
          Just newArena =>
            io_bind (if aOff > 0 then copyData tbl.arena 0 aOff newArena 0 else pure ()) (\_ =>
              io_bind (copyData srcBuf off len newArena aOff) (\_ =>
                commitSlot tbl miss (MkHashIdent h aOff len id) newArena newCap need)))

-- Index a preassigned identifier (`Known` or flushed pending) without issuing
-- a fresh ordinal or updating `Idents.byText`.
insertPreassigned : SessionTable -> Ident -> IO SessionTable
insertPreassigned tbl id =
  case !(hashStringIn tbl.scratch id.spelled) of
    SameScratch h len => scan tbl h len (bucketOf h tbl.mask) (cast {to = Nat} tbl.cap)
    GrownScratch h len buf' =>
      let tbl1 = { scratch := buf' } tbl in
      scan tbl1 h len (bucketOf h tbl1.mask) (cast {to = Nat} tbl1.cap)
  where
    scan : (tbl0 : SessionTable) -> Bits64 -> Int -> Int -> Nat -> IO SessionTable
    scan tbl0 h len _ Z = placeEntry tbl0 TableFull h tbl0.scratch 0 len id
    scan tbl0 h len idx (S rem) = do
      Nothing <- readArray tbl0.slots idx
        | Just e =>
            if e.hash == h && e.ident.spelled == id.spelled
               then pure tbl0
               else scan tbl0 h len ((idx + 1) .&. tbl0.mask) rem
      placeEntry tbl0 (EmptySlot (MkOpenSlot idx)) h tbl0.scratch 0 len id

flushPending : SessionTable -> List Ident -> IO SessionTable
flushPending tbl [] = pure tbl
flushPending tbl (i :: is) = flushPending !(insertPreassigned tbl i) is

-- 2048 slots hold every known identifier and primitive at a third's load
-- without rehashing; threshold 1280 enforces load factor <= 0.625 (<= 0.65).
initSessionCap : Int
initSessionCap = 2048

initSessionLimit : Int
initSessionLimit = 1280

allocBuf : Int -> IO Buffer
allocBuf sz = case !(newBuffer sz) of
  Just b => pure b
  Nothing => die "Core.Name.Ident: out of memory allocating session buffer"

seedSession : SessionTable -> Nat -> IO SessionTable
seedSession tbl Z = pure tbl
seedSession tbl (S n) = case fromOrdinal (cast n) of
  Just k => seedSession !(insertPreassigned tbl (known k)) n
  Nothing => seedSession tbl n

||| A fresh open-addressed session interner pre-seeded with `Core.Name.Known`.
export
newSessionIdents : IO SessionIdents
newSessionIdents = do
  slots <- newArray initSessionCap
  buf <- allocBuf initScratchSize
  arena <- allocBuf initArenaSize
  let tbl0 = MkSessionTable initSessionCap (initSessionCap - 1) initSessionLimit 0 slots buf arena initArenaSize 0
  tbl <- seedSession tbl0 (cast {to = Nat} knownCount)
  pure (MkSessionIdents !(newIORef tbl))

||| Every identifier the session has met, by its text, and the id the next
||| new text gets. Pure callers (`internIn`) maintain `byText` and record
||| newly minted identifiers in `pending`; live sessions also carry an
||| open-addressed `SessionIdents` table synchronized before every probe.
export
record Idents where
  constructor MkIdents
  byText : StringMap Ident
  next : Int
  pending : List Ident
  session : Maybe SessionIdents

||| The table of a new session: the known vocabulary, each identifier at its
||| ordinal, and every later text at an id after them.
export
seeded : Idents
seeded = MkIdents (seed (cast knownCount) empty) knownCount [] Nothing
  where
    seed : Nat -> StringMap Ident -> StringMap Ident
    seed Z m = m
    seed (S n) m = seed n $ case fromOrdinal (cast n) of
      Just k => insert (spelling k) (known k) m
      Nothing => m

||| A live session's identifier table, pre-seeded with `Core.Name.Known` in
||| both the pure map and the flat open-addressed `SessionIdents` table.
export
seededSession : IO Idents
seededSession = do
  sess <- newSessionIdents
  pure (MkIdents seeded.byText knownCount [] (Just sess))

||| The identifier spelled so: the table's, or a new one at the next id,
||| with the table that holds it.
export
internIn : String -> Idents -> (Ident, Idents)
internIn s t = case lookup s t.byText of
  Just i => (i, t)
  Nothing =>
    let i = MkIdent t.next s (classOf s)
        pend = case t.session of { Nothing => []; Just _ => i :: t.pending }
    in (i, MkIdents (insert s i t.byText) (t.next + 1) pend t.session)

%inline
syncSession : IORef SessionTable -> List Ident -> IO SessionTable
syncSession ref [] = readIORef ref
syncSession ref ps = do
  flushed <- flushPending !(readIORef ref) ps
  writeIORef ref flushed
  pure flushed

%inline
hitUpdate : Idents -> Maybe Idents
hitUpdate t = case t.pending of { [] => Nothing; _ :: _ => Just ({ pending := [] } t) }

pureIntern : String -> Idents -> (Ident, Maybe Idents)
pureIntern s t = let (i, t') = internIn s t in (i, if t'.next == t.next then Nothing else Just t')

-- Single live-session publisher for a verified miss: mints the fresh ordinal,
-- places the entry in `SessionTable`, publishes to `ref`, and advances `Idents`.
publishFresh : IORef SessionTable -> Idents -> (tbl : SessionTable) ->
               (1 _ : MissSlot tbl.slots) -> Bits64 -> String -> Buffer -> (off, len : Int) ->
               IO (Ident, Maybe Idents)
publishFresh ref t tbl miss h s srcBuf off len =
  let i = MkIdent t.next s (classOf s) in
  io_bind (placeEntry tbl miss h srcBuf off len i) (\tbl' =>
    io_bind (writeIORef ref tbl') (\_ =>
      pure (i, Just (MkIdents (insert s i t.byText) (t.next + 1) [] t.session))))

||| Intern a string against the flat open-addressed `SessionIdents` table when
||| present, returning `Nothing` for the updated `Idents` on a clean hit so the
||| caller skips writing back its reference.
export
internSession : String -> Idents -> IO (Ident, Maybe Idents)
internSession s t = case t.session of
  Nothing => pure (pureIntern s t)
  Just (MkSessionIdents ref) => do
    tbl0 <- syncSession ref t.pending
    case !(hashStringIn tbl0.scratch s) of
      SameScratch h len => scan ref tbl0 h len (bucketOf h tbl0.mask) (cast {to = Nat} tbl0.cap)
      GrownScratch h len buf' => do
        let tbl1 = { scratch := buf' } tbl0
        writeIORef ref tbl1
        scan ref tbl1 h len (bucketOf h tbl1.mask) (cast {to = Nat} tbl1.cap)
  where
    scan : IORef SessionTable -> (tbl : SessionTable) -> Bits64 -> Int -> Int -> Nat -> IO (Ident, Maybe Idents)
    scan ref tbl h len _ Z = publishFresh ref t tbl TableFull h s tbl.scratch 0 len
    scan ref tbl h len idx (S rem) = do
      Nothing <- readArray tbl.slots idx
        | Just e =>
            if e.hash == h && e.ident.spelled == s
               then pure (e.ident, hitUpdate t)
               else scan ref tbl h len ((idx + 1) .&. tbl.mask) rem
      publishFresh ref t tbl (EmptySlot (MkOpenSlot idx)) h s tbl.scratch 0 len

||| Intern a UTF-8 byte slice `srcBuf[off .. off + len)` directly against the
||| flat open-addressed `SessionIdents` table + UTF-8 byte arena: hits allocate
||| no `String`, temporary buffer, or probe wrapper; misses decode once and
||| publish once.
export
internBytes : Buffer -> (off, len : Int) -> Idents -> IO (Ident, Maybe Idents)
internBytes srcBuf off len t = case t.session of
  Nothing => pure (pureIntern !(getString srcBuf off len) t)
  Just (MkSessionIdents ref) => do
    tbl <- syncSession ref t.pending
    h <- hashBufferSlice srcBuf off len
    scan ref tbl h (bucketOf h tbl.mask) (cast {to = Nat} tbl.cap)
  where
    publishBytes : IORef SessionTable -> (tbl : SessionTable) -> (1 _ : MissSlot tbl.slots) ->
                   Bits64 -> IO (Ident, Maybe Idents)
    publishBytes ref tbl miss h =
      io_bind (getString srcBuf off len) (\s => publishFresh ref t tbl miss h s srcBuf off len)

    scan : IORef SessionTable -> (tbl : SessionTable) -> Bits64 -> Int -> Nat -> IO (Ident, Maybe Idents)
    scan ref tbl h _ Z = publishBytes ref tbl TableFull h
    scan ref tbl h idx (S rem) = do
      Nothing <- readArray tbl.slots idx
        | Just e =>
            if e.hash == h && e.byteLen == len
               then if !(bufSlicesEq tbl.arena e.byteOff srcBuf off len)
                       then pure (e.ident, hitUpdate t)
                       else scan ref tbl h ((idx + 1) .&. tbl.mask) rem
               else scan ref tbl h ((idx + 1) .&. tbl.mask) rem
      publishBytes ref tbl (EmptySlot (MkOpenSlot idx)) h

||| The label of a session's table of identifiers.
export
data Interned : Type where

||| A TTC's identifiers as a reader holds them: each text the file holds,
||| interned once when the file is read, at its number in the file.
export
record Spellings where
  constructor MkSpellings
  count : Nat
  idents : Vector count Ident

||| The identifiers of a file read in order, numbered from zero.
export
spellingsOf : List Ident -> Spellings
spellingsOf xs = MkSpellings (length xs) (fromList xs)

||| No identifiers: what a reader holds before a file's table.
export
noSpellings : Spellings
noSpellings = spellingsOf []

||| The identifier at a number of the file, when the file has one there.
export
identAt : Spellings -> Nat -> Maybe Ident
identAt sp i = index1 sp.idents <$> checkIndex sp.count i
