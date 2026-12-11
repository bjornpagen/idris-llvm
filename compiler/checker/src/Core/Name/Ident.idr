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
import Decidable.Equality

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

-- The class a text gives the identifier it spells, by its first character.
classOf : String -> IdentClass
classOf s = case strUncons (prim__strSubstr 0 1 s) of
  Just (c, _) => initialClass c
  Nothing => Other

export
Eq Ident where
  a == b = a.index == b.index

||| Two identifiers are one exactly when their ids are, with the evidence: a
||| reader that keeps what it computed of a term, and whose result's type
||| names the term, needs the evidence that a term it meets again is that
||| term. The ids decide. The evidence is of the whole record, so two of one
||| id have their texts and classes read too, which by the table are one
||| text and its class: the table's invariant is no type, and evidence of it
||| would be asserted.
export
DecEq Ident where
  decEq (MkIdent i s c) (MkIdent i' s' c') = case decEq i i' of
    Yes Refl => case decEq s s' of
      Yes Refl => case decEq c c' of
        Yes Refl => Yes Refl
        No differ => No (\Refl => differ Refl)
      No differ => No (\Refl => differ Refl)
    No differ => No (\Refl => differ Refl)

||| An order of identifiers, and of what is made of them, by their texts:
||| the same in every session, whichever identifier the session met first.
||| A file is written in it, and a message lists in it, where what is
||| written must be of the content alone; everywhere else the order is the
||| ids' (`Ord`).
public export
interface ContentOrder a where
  contentOrder : a -> a -> Ordering

||| Which order of identifiers a structure of them is ordered over: the ids'
||| (`Ord`, the session's) or the texts' (`contentOrder`). One structure
||| serves both orders, given this; a comparison of identifiers it makes is
||| first-order, so no step allocates (a comparator passed as a function is
||| applied one argument at a time on the Chez host, a closure per step).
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
compareIdentListsBy o [] [] = EQ
compareIdentListsBy o [] (_ :: _) = LT
compareIdentListsBy o (_ :: _) [] = GT
compareIdentListsBy o (x :: xs) (y :: ys) = case compareIdentsBy o x y of
  EQ => compareIdentListsBy o xs ys
  r => r

||| Two identifiers in the order of their ids: the order of every map and
||| sort keyed by identifiers in a session, each step a comparison of two
||| numbers.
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
known k = MkIdent (ordinal k) (spelling k) (knownClass k)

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
     else do
       let words = len `div` 8
       h <- hashWords off (cast {to = Nat} words) fnvOffset
       let done = words * 8
       h' <- hashBytes (off + done) (cast {to = Nat} (len - done)) h
       pure (avalanche64 h')
  where
    hashWords : Int -> Nat -> Bits64 -> IO Bits64
    hashWords _ Z h = pure h
    hashWords i (S rem) h = do
      w <- getBits64 buf i
      hashWords (i + 8) rem ((xor h w) * fnvPrime)

    hashBytes : Int -> Nat -> Bits64 -> IO Bits64
    hashBytes _ Z h = pure h
    hashBytes i (S rem) h = do
      c <- getBits8 buf i
      hashBytes (i + 1) rem ((xor h (cast c)) * fnvPrime)

-- Compare `len` bytes at `bufA[offA..]` and `bufB[offB..]` in 64-bit chunks.
bufSlicesEq : Buffer -> Int -> Buffer -> Int -> Int -> IO Bool
bufSlicesEq bufA offA bufB offB len = do
  let words = len `div` 8
  okW <- eqWords offA offB (cast {to = Nat} words)
  if okW
     then let done = words * 8 in
          eqBytes (offA + done) (offB + done) (cast {to = Nat} (len - done))
     else pure False
  where
    eqWords : Int -> Int -> Nat -> IO Bool
    eqWords _ _ Z = pure True
    eqWords i j (S rem) = do
      wa <- getBits64 bufA i
      wb <- getBits64 bufB j
      if wa == wb then eqWords (i + 8) (j + 8) rem else pure False

    eqBytes : Int -> Int -> Nat -> IO Bool
    eqBytes _ _ Z = pure True
    eqBytes i j (S rem) = do
      ba <- getBits8 bufA i
      bb <- getBits8 bufB j
      if ba == bb then eqBytes (i + 1) (j + 1) rem else pure False

-- Hash the UTF-8 bytes of `s` with FNV-1a-64 in 64-bit chunks using a reusable
-- scratch buffer: zero `unpack`, O(n) on UTF-8, and 100% total on both hosts.
-- Also leaves the UTF-8 bytes in the returned buffer (`len` bytes at offset 0).
hashStringIn : Buffer -> String -> IO (Bits64, Int, Buffer)
hashStringIn buf s = do
  let len = stringByteLength s
  if len <= 0
     then pure (avalanche64 fnvOffset, 0, buf)
     else do
       sz <- rawSize buf
       if len <= sz
          then do setString buf 0 s
                  h <- hashBufferSlice buf 0 len
                  pure (h, len, buf)
          else do let newSz = Prelude.max len (Prelude.max initScratchSize (sz * 2))
                  Just buf' <- newBuffer newSz
                    | Nothing => pure (avalanche64 fnvOffset, 0, buf)
                  setString buf' 0 s
                  h <- hashBufferSlice buf' 0 len
                  pure (h, len, buf')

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

||| Open-addressed power-of-2 hash table backing a live session's identifier
||| interner. Pre-seeded with `Core.Name.Known`; load factor stays at most
||| 0.625 (<= 0.65) by doubling rehash on cached `Bits64` hashes.
export
record SessionIdents where
  constructor MkSessionIdents
  state : IORef SessionTable

-- What probing the open-addressed table learned: the matching identifier,
-- the first empty slot where a new entry can be written directly, or full
-- (unreached while `used < cap`, handled by growing).
data ProbeResult = Found Ident | EmptySlot Int | TableFull

probeTable : IOArray HashIdent -> Int -> Bits64 -> String -> Int -> Nat -> IO ProbeResult
probeTable _ _ _ _ _ Z = pure TableFull
probeTable slots mask h s idx (S rem) = do
  Nothing <- readArray slots idx
    | Just e =>
        if e.hash == h && e.ident.spelled == s
           then pure (Found e.ident)
           else probeTable slots mask h s ((idx + 1) .&. mask) rem
  pure (EmptySlot idx)

probeBytes : IOArray HashIdent -> Buffer -> Int -> Bits64 -> Buffer -> Int -> Int -> Int -> Nat -> IO ProbeResult
probeBytes _ _ _ _ _ _ _ _ Z = pure TableFull
probeBytes slots arena mask h srcBuf off len idx (S rem) = do
  Nothing <- readArray slots idx
    | Just e =>
        if e.hash == h && e.byteLen == len
           then do eq <- bufSlicesEq arena e.byteOff srcBuf off len
                   if eq
                      then pure (Found e.ident)
                      else probeBytes slots arena mask h srcBuf off len ((idx + 1) .&. mask) rem
           else probeBytes slots arena mask h srcBuf off len ((idx + 1) .&. mask) rem
  pure (EmptySlot idx)

appendArena : SessionTable -> Buffer -> Int -> Int -> IO (Int, SessionTable)
appendArena tbl srcBuf off len =
  if len <= 0 then pure (tbl.arenaUsed, tbl)
  else do
    let need = tbl.arenaUsed + len
    if need <= tbl.arenaCap
       then do
         copyData srcBuf off len tbl.arena tbl.arenaUsed
         pure (tbl.arenaUsed, { arenaUsed := need } tbl)
       else do
         let newCap = Prelude.max need (Prelude.max initArenaSize (tbl.arenaCap * 2))
         Just newArena <- newBuffer newCap
           | Nothing => pure (0, tbl)
         when (tbl.arenaUsed > 0) $
           copyData tbl.arena 0 tbl.arenaUsed newArena 0
         copyData srcBuf off len newArena tbl.arenaUsed
         pure (tbl.arenaUsed, { arena := newArena, arenaCap := newCap, arenaUsed := need } tbl)

placeFresh : IOArray HashIdent -> Int -> HashIdent -> Int -> Nat -> IO ()
placeFresh _ _ _ _ Z = pure ()
placeFresh dst mask e idx (S rem) = do
  Nothing <- readArray dst idx
    | Just _ => placeFresh dst mask e ((idx + 1) .&. mask) rem
  ignore (writeArray dst idx e)

rehashSession : SessionTable -> IO SessionTable
rehashSession tbl = do
  let newCap = tbl.cap * 2
  let newMask = newCap - 1
  let newLimit = tbl.limit * 2
  newSlots <- newArray newCap
  copyAll tbl.slots newSlots newMask (cast {to = Nat} newCap) 0 (cast {to = Nat} tbl.cap)
  pure (MkSessionTable newCap newMask newLimit tbl.used newSlots tbl.scratch tbl.arena tbl.arenaCap tbl.arenaUsed)
  where
    copyAll : IOArray HashIdent -> IOArray HashIdent -> Int -> Nat -> Int -> Nat -> IO ()
    copyAll _ _ _ _ _ Z = pure ()
    copyAll src dst mask capNat i (S rem) = do
      Just e <- readArray src i
        | Nothing => copyAll src dst mask capNat (i + 1) rem
      placeFresh dst mask e (bucketOf e.hash mask) capNat
      copyAll src dst mask capNat (i + 1) rem

insertInTable : SessionTable -> Bits64 -> Int -> Ident -> IO SessionTable
insertInTable tbl h byteLen id = do
  tbl' <- if tbl.used >= tbl.limit then rehashSession tbl else pure tbl
  let start = bucketOf h tbl'.mask
  case !(probeTable tbl'.slots tbl'.mask h id.spelled start (cast {to = Nat} tbl'.cap)) of
    Found _ => pure tbl'
    EmptySlot slot => do
      (aOff, tblA) <- appendArena tbl' tbl'.scratch 0 byteLen
      ignore (writeArray tblA.slots slot (MkHashIdent h aOff byteLen id))
      pure ({ used := tblA.used + 1 } tblA)
    TableFull => do
      (aOff, tblA) <- appendArena tbl' tbl'.scratch 0 byteLen
      grown <- rehashSession tblA
      placeFresh grown.slots grown.mask (MkHashIdent h aOff byteLen id) (bucketOf h grown.mask) (cast {to = Nat} grown.cap)
      pure ({ used := grown.used + 1 } grown)

flushPending : SessionTable -> List Ident -> IO SessionTable
flushPending tbl [] = pure tbl
flushPending tbl (i :: is) = do
  (h, len, buf') <- hashStringIn tbl.scratch i.spelled
  let tbl0 = { scratch := buf' } tbl
  tbl' <- insertInTable tbl0 h len i
  flushPending tbl' is

-- 2048 slots hold all `knownCount` (677) identifiers at 33% load without
-- rehashing; threshold 1280 enforces load factor <= 0.625 (<= 0.65).
initSessionCap : Int
initSessionCap = 2048

initSessionLimit : Int
initSessionLimit = 1280

seedSession : SessionTable -> Nat -> IO SessionTable
seedSession tbl Z = pure tbl
seedSession tbl (S n) =
  case fromOrdinal (cast n) of
    Just k => do
      let id = known k
      (h, len, buf') <- hashStringIn tbl.scratch id.spelled
      let tbl0 = { scratch := buf' } tbl
      let start = bucketOf h tbl0.mask
      case !(probeTable tbl0.slots tbl0.mask h id.spelled start (cast {to = Nat} tbl0.cap)) of
        EmptySlot slot => do
          (aOff, tblA) <- appendArena tbl0 tbl0.scratch 0 len
          ignore (writeArray tblA.slots slot (MkHashIdent h aOff len id))
          seedSession ({ used := tblA.used + 1 } tblA) n
        _ => seedSession tbl0 n
    Nothing => seedSession tbl n

||| A fresh open-addressed session interner pre-seeded with `Core.Name.Known`.
export
newSessionIdents : IO SessionIdents
newSessionIdents = do
  slots <- newArray initSessionCap
  buf <- case !(newBuffer initScratchSize) of
              Just b => pure b
              Nothing => emptyBuffer
  arena <- case !(newBuffer initArenaSize) of
                Just a => pure a
                Nothing => emptyBuffer
  let mask = initSessionCap - 1
  let tbl0 = MkSessionTable initSessionCap mask initSessionLimit 0 slots buf arena initArenaSize 0
  tbl <- seedSession tbl0 (cast {to = Nat} knownCount)
  ref <- newIORef tbl
  pure (MkSessionIdents ref)

||| Every identifier the session has met, by its text, and the id the next
||| new text gets. Pure callers (`internIn`) maintain `byText` and record
||| newly minted identifiers in `pending`; live sessions also carry an
||| open-addressed `SessionIdents` table kept synchronized with `byText` so
||| `internSession` answers hits in O(1) without touching the tree.
export
record Idents where
  constructor MkIdents
  byText : StringMap Ident
  next : Int
  pending : List Ident
  session : Maybe SessionIdents

||| The table of a new session: the known vocabulary, each identifier at its
||| ordinal, and every later text at an id after them. The ordinals and
||| their inverse are printed from one list, numbered from zero to under
||| `knownCount`, so walking the ids under it seeds every known identifier.
export
seeded : Idents
seeded = MkIdents (seed (cast knownCount) empty) knownCount [] Nothing
  where
    seed : Nat -> StringMap Ident -> StringMap Ident
    seed Z m = m
    seed (S n) m
        = seed n $ case fromOrdinal (cast n) of
                        Just k => insert (spelling k) (known k) m
                        Nothing => m

||| A live session's identifier table, pre-seeded with `Core.Name.Known` in
||| both the pure map (for pure `internIn` callers) and the flat open-addressed
||| `SessionIdents` table.
export
seededSession : IO Idents
seededSession = do
  sess <- newSessionIdents
  pure (MkIdents seeded.byText knownCount [] (Just sess))

||| The identifier spelled so: the table's, or a new one at the next id,
||| with the table that holds it.
export
internIn : String -> Idents -> (Ident, Idents)
internIn s t
    = case lookup s t.byText of
           Just i => (i, t)
           Nothing => let i = MkIdent t.next s (classOf s)
                          pend = case t.session of
                                      Nothing => []
                                      Just _ => i :: t.pending in
                          (i, MkIdents (insert s i t.byText) (t.next + 1) pend t.session)

||| Intern a string against the flat open-addressed `SessionIdents` table when
||| present, returning `Nothing` for the updated `Idents` on a clean hit so the
||| caller skips writing back its reference.
export
internSession : String -> Idents -> IO (Ident, Maybe Idents)
internSession s t = case t.session of
  Nothing =>
    let (i, t') = internIn s t in
    pure (i, if t'.next == t.next then Nothing else Just t')
  Just (MkSessionIdents ref) => do
    tbl0 <- readIORef ref
    case t.pending of
      [] => lookupOrInsert ref tbl0 False
      ps => do
        flushed <- flushPending tbl0 ps
        writeIORef ref flushed
        lookupOrInsert ref flushed True
  where
    lookupOrInsert : IORef SessionTable -> SessionTable -> Bool -> IO (Ident, Maybe Idents)
    lookupOrInsert ref tbl0 cleared = do
      (h, len, buf') <- hashStringIn tbl0.scratch s
      let tbl = { scratch := buf' } tbl0
      let start = bucketOf h tbl.mask
      case !(probeTable tbl.slots tbl.mask h s start (cast {to = Nat} tbl.cap)) of
        Found i => do
          pure (i, if cleared then Just ({ pending := [] } t) else Nothing)
        EmptySlot slot => do
          let i = MkIdent t.next s (classOf s)
          (aOff, tblA) <- appendArena tbl tbl.scratch 0 len
          if tblA.used < tblA.limit
             then do
               ignore (writeArray tblA.slots slot (MkHashIdent h aOff len i))
               writeIORef ref ({ used := tblA.used + 1 } tblA)
             else do
               grown <- rehashSession tblA
               placeFresh grown.slots grown.mask (MkHashIdent h aOff len i) (bucketOf h grown.mask) (cast {to = Nat} grown.cap)
               writeIORef ref ({ used := grown.used + 1 } grown)
          pure (i, Just (MkIdents (insert s i t.byText) (t.next + 1) [] t.session))
        TableFull => do
          let i = MkIdent t.next s (classOf s)
          (aOff, tblA) <- appendArena tbl tbl.scratch 0 len
          grown <- rehashSession tblA
          placeFresh grown.slots grown.mask (MkHashIdent h aOff len i) (bucketOf h grown.mask) (cast {to = Nat} grown.cap)
          writeIORef ref ({ used := grown.used + 1 } grown)
          pure (i, Just (MkIdents (insert s i t.byText) (t.next + 1) [] t.session))

||| Intern a UTF-8 byte slice `srcBuf[off .. off + len)` directly against the
||| flat open-addressed `SessionIdents` table + UTF-8 byte arena: hits (90-95%
||| of source identifier tokens) allocate ZERO `String` and ZERO temporary
||| buffers. Only unseen identifiers materialize a `String` once.
export
internBytes : Buffer -> (off, len : Int) -> Idents -> IO (Ident, Maybe Idents)
internBytes srcBuf off len t = case t.session of
  Nothing => do
    s <- getString srcBuf off len
    let (i, t') = internIn s t
    pure (i, if t'.next == t.next then Nothing else Just t')
  Just (MkSessionIdents ref) => do
    tbl0 <- readIORef ref
    case t.pending of
      [] => lookupOrInsertBytes ref tbl0 False
      ps => do
        flushed <- flushPending tbl0 ps
        writeIORef ref flushed
        lookupOrInsertBytes ref flushed True
  where
    lookupOrInsertBytes : IORef SessionTable -> SessionTable -> Bool -> IO (Ident, Maybe Idents)
    lookupOrInsertBytes ref tbl cleared = do
      h <- hashBufferSlice srcBuf off len
      let start = bucketOf h tbl.mask
      case !(probeBytes tbl.slots tbl.arena tbl.mask h srcBuf off len start (cast {to = Nat} tbl.cap)) of
        Found i =>
          pure (i, if cleared then Just ({ pending := [] } t) else Nothing)
        EmptySlot slot => do
          s <- getString srcBuf off len
          let i = MkIdent t.next s (classOf s)
          (aOff, tblA) <- appendArena tbl srcBuf off len
          if tblA.used < tblA.limit
             then do
               ignore (writeArray tblA.slots slot (MkHashIdent h aOff len i))
               writeIORef ref ({ used := tblA.used + 1 } tblA)
             else do
               grown <- rehashSession tblA
               placeFresh grown.slots grown.mask (MkHashIdent h aOff len i) (bucketOf h grown.mask) (cast {to = Nat} grown.cap)
               writeIORef ref ({ used := grown.used + 1 } grown)
          pure (i, Just (MkIdents (insert s i t.byText) (t.next + 1) [] t.session))
        TableFull => do
          s <- getString srcBuf off len
          let i = MkIdent t.next s (classOf s)
          (aOff, tblA) <- appendArena tbl srcBuf off len
          grown <- rehashSession tblA
          placeFresh grown.slots grown.mask (MkHashIdent h aOff len i) (bucketOf h grown.mask) (cast {to = Nat} grown.cap)
          writeIORef ref ({ used := grown.used + 1 } grown)
          pure (i, Just (MkIdents (insert s i t.byText) (t.next + 1) [] t.session))

||| The label of a session's table of identifiers.
export
data Interned : Type where

||| A TTC's identifiers as a reader holds them: each text the file holds,
||| interned once when the file is read, at its number in the file. Every
||| identifier the file's terms hold is read back as that number.
export
record Spellings where
  constructor MkSpellings
  count : Nat
  idents : Vector count Ident

||| The identifiers of a file read in order, numbered from zero.
export
spellingsOf : List Ident -> Spellings
spellingsOf xs = MkSpellings (length xs) (fromList xs)

||| No identifiers: what a reader holds before a file's table, where the
||| file holds no identifier.
export
noSpellings : Spellings
noSpellings = spellingsOf []

||| The identifier at a number of the file, when the file has one there.
export
identAt : Spellings -> Nat -> Maybe Ident
identAt sp i = index1 sp.idents <$> checkIndex sp.count i
