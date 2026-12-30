-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Cache-friendly open-addressed flat hash map engine (SwissTable-inspired).
|||
||| Stores a 4-word unboxed `Int` header (`len`, `cap`, `mask`, `maxLoad`), a
||| 1-byte-per-slot fingerprint array (`0x00` = empty, `0x80 | h7` = occupied),
||| and parallel `Maybe k` / `Maybe v` slot arrays so no `Default` instance is
||| required and deleted/cleared entries release references immediately.
||| Uses Knuth backward-shift deletion (zero tombstones) and power-of-2 sizing
||| at <= 75% load factor. Wrapped linearly by `Linear.ST.STHashMap`.
module Linear.ST.HashMap

import Data.Bits
import Data.Buffer
import Data.IOArray.Prims
import Data.Nat

%default total

------------------------------------------------------------------------------
-- Pure 64-Bit Hash Mixers (Zero `unpack` List Allocation)
------------------------------------------------------------------------------

||| SplitMix64 avalanche finalizer for 64-bit integer keys.
export %inline
hashBits64 : Bits64 -> Bits64
hashBits64 x0 =
  let x1 = prim__xor_Bits64 x0 (prim__shr_Bits64 x0 30) * 0xbf58476d1ce4e5b9
      x2 = prim__xor_Bits64 x1 (prim__shr_Bits64 x1 27) * 0x94d049bb133111eb
  in prim__xor_Bits64 x2 (prim__shr_Bits64 x2 31)

||| Hash a machine `Int` via SplitMix64.
export %inline
hashInt : Int -> Bits64
hashInt n = hashBits64 (cast n)

fnvStep : Bits64 -> Bits64 -> Bits64
fnvStep acc b = prim__xor_Bits64 acc b * 0x100000001b3

hashBufWords : Buffer -> (i : Int) -> (left : Nat) -> Bits64 -> IO Bits64
hashBufWords _ _ Z acc = pure acc
hashBufWords buf i (S left) acc = do
  w <- getBits64 buf i
  hashBufWords buf (i + 8) left (fnvStep acc w)

hashBufBytes : Buffer -> (i : Int) -> (left : Nat) -> Bits64 -> IO Bits64
hashBufBytes _ _ Z acc = pure acc
hashBufBytes buf i (S left) acc = do
  b <- getBits8 buf i
  hashBufBytes buf (i + 1) left (fnvStep acc (cast b))

||| 64-bit FNV-1a hash over UTF-8 bytes without allocating via `unpack`.
export
hashString : String -> Bits64
hashString s =
  let n = stringByteLength s in
  if n <= 0 then hashBits64 0xcbf29ce484222325
  else unsafePerformIO $ do
    Just buf <- newBuffer n | Nothing => pure (hashBits64 0xcbf29ce484222325)
    setString buf 0 s
    let nNat = cast {to = Nat} n
        words = divNatNZ nNat 8 ItIsSucc
        tailOff : Int = cast (words * 8)
        tailLen = minus nNat (words * 8)
    h1 <- hashBufWords buf 0 words 0xcbf29ce484222325
    h2 <- hashBufBytes buf tailOff tailLen h1
    pure (hashBits64 h2)

------------------------------------------------------------------------------
-- Layout Constants and Sizing
------------------------------------------------------------------------------

-- ctrl[0] = live count, ctrl[1] = power-of-2 capacity (>= 8),
-- ctrl[2] = cap - 1 mask, ctrl[3] = resize threshold (75% of cap).
ctrlLen, ctrlCap, ctrlMask, ctrlMaxLoad : Int
ctrlLen = 0
ctrlCap = 1
ctrlMask = 2
ctrlMaxLoad = 3

%inline
fingerprint : Bits64 -> Bits8
fingerprint h = prim__or_Bits8 0x80 (cast (prim__shr_Bits64 h 57))

%inline
bucketOf : Bits64 -> Int -> Int
bucketOf h mask = prim__and_Int (cast h) mask

pow2From : (cur, target, fuel : Nat) -> Nat
pow2From cur _ Z = cur
pow2From cur target (S fuel) =
  if cur >= target then cur else pow2From (cur * 2) target fuel

||| Smallest power of 2 at least `max 8 (ceil(need * 4 / 3))`.
capFor : Nat -> Int
capFor initCap =
  let target = max 8 (divNatNZ (initCap * 4 + 2) 3 ItIsSucc)
  in cast (pow2From 8 target 60)

maxLoadFor : Int -> Int
maxLoadFor cap = (cap `div` 4) * 3

------------------------------------------------------------------------------
-- Sealed Flat Table Representation
------------------------------------------------------------------------------

||| Opaque backing storage for an open-addressed flat hash map. Constructor is
||| private so callers cannot alias or corrupt the parallel arrays.
export
data HashMap : Type -> Type -> Type where
  MkHashMap : (hashFn : k -> Bits64) ->
              (eqFn   : k -> k -> Bool) ->
              (ctrl   : ArrayData Int) ->
              (bufs   : ArrayData (ArrayData Bits8)) ->
              (kbufs  : ArrayData (ArrayData (Maybe k))) ->
              (vbufs  : ArrayData (ArrayData (Maybe v))) ->
              HashMap k v

allocBuffers : Int -> PrimIO (ArrayData Bits8, ArrayData (Maybe k), ArrayData (Maybe v))
allocBuffers cap w =
  let MkIORes st w1 = prim__newArray cap (the Bits8 0) w
      MkIORes ks w2 = prim__newArray cap Nothing w1
      MkIORes vs w3 = prim__newArray cap Nothing w2
  in MkIORes (st, ks, vs) w3

||| Allocate a fresh flat hash map with initial capacity hint `initCap`.
export
newHashMapPrim : (k -> Bits64) -> (k -> k -> Bool) -> Nat -> PrimIO (HashMap k v)
newHashMapPrim hashFn eqFn initCap w =
  let cap = capFor initCap
      MkIORes (st, ks, vs) w1 = allocBuffers cap w
      MkIORes ctrl w2 = prim__newArray 4 (the Int 0) w1
      MkIORes _ w3 = prim__arraySet ctrl ctrlCap cap w2
      MkIORes _ w4 = prim__arraySet ctrl ctrlMask (cap - 1) w3
      MkIORes _ w5 = prim__arraySet ctrl ctrlMaxLoad (maxLoadFor cap) w4
      MkIORes bufs w6 = prim__newArray 1 st w5
      MkIORes kbufs w7 = prim__newArray 1 ks w6
      MkIORes vbufs w8 = prim__newArray 1 vs w7
  in MkIORes (MkHashMap hashFn eqFn ctrl bufs kbufs vbufs) w8

||| Number of live entries in the map.
export
sizeHashMapPrim : HashMap k v -> PrimIO Nat
sizeHashMapPrim (MkHashMap _ _ ctrl _ _ _) w =
  let MkIORes n w1 = prim__arrayGet ctrl ctrlLen w
  in MkIORes (cast n) w1

||| Current bucket array capacity (always a power of 2 >= 8).
export
capHashMapPrim : HashMap k v -> PrimIO Nat
capHashMapPrim (MkHashMap _ _ ctrl _ _ _) w =
  let MkIORes c w1 = prim__arrayGet ctrl ctrlCap w
  in MkIORes (cast c) w1

------------------------------------------------------------------------------
-- Probe, Lookup, Insert, Backward-Shift Delete, Clear, Rehash, Fold
------------------------------------------------------------------------------

probeLookup : (k -> k -> Bool) -> ArrayData Bits8 -> ArrayData (Maybe k) -> ArrayData (Maybe v) ->
              (mask : Int) -> (fp : Bits8) -> (key : k) -> (slot : Int) -> (left : Nat) -> PrimIO (Maybe v)
probeLookup _ _ _ _ _ _ _ _ Z w = MkIORes Nothing w
probeLookup eqFn st ks vs mask fp key slot (S left) w =
  let MkIORes tag w1 = prim__arrayGet st slot w
  in if tag == 0
       then MkIORes Nothing w1
       else if tag == fp
         then let MkIORes mk w2 = prim__arrayGet ks slot w1
              in case mk of
                   Just k' => if eqFn key k'
                                then prim__arrayGet vs slot w2
                                else probeLookup eqFn st ks vs mask fp key (prim__and_Int (slot + 1) mask) left w2
                   Nothing => probeLookup eqFn st ks vs mask fp key (prim__and_Int (slot + 1) mask) left w2
         else probeLookup eqFn st ks vs mask fp key (prim__and_Int (slot + 1) mask) left w1

||| O(1)-expected lookup returning the stored value if present.
export
lookupHashMapPrim : HashMap k v -> k -> PrimIO (Maybe v)
lookupHashMapPrim (MkHashMap hashFn eqFn ctrl bufs kbufs vbufs) key w =
  let h = hashFn key
      fp = fingerprint h
      MkIORes mask w1 = prim__arrayGet ctrl ctrlMask w
      MkIORes st w2 = prim__arrayGet bufs 0 w1
      MkIORes ks w3 = prim__arrayGet kbufs 0 w2
      MkIORes vs w4 = prim__arrayGet vbufs 0 w3
  in probeLookup eqFn st ks vs mask fp key (bucketOf h mask) (cast (mask + 1)) w4

probeInsert : (k -> k -> Bool) -> ArrayData Int -> ArrayData Bits8 -> ArrayData (Maybe k) -> ArrayData (Maybe v) ->
              (mask : Int) -> (fp : Bits8) -> (key : k) -> (val : v) -> (slot : Int) -> (left : Nat) -> PrimIO Int
probeInsert _ _ _ _ _ _ _ _ _ _ Z w = MkIORes 0 w
probeInsert eqFn ctrl st ks vs mask fp key val slot (S left) w =
  let MkIORes tag w1 = prim__arrayGet st slot w
  in if tag == 0
       then let MkIORes _ w2 = prim__arraySet st slot fp w1
                MkIORes _ w3 = prim__arraySet ks slot (Just key) w2
                MkIORes _ w4 = prim__arraySet vs slot (Just val) w3
                MkIORes n w5 = prim__arrayGet ctrl ctrlLen w4
                MkIORes _ w6 = prim__arraySet ctrl ctrlLen (n + 1) w5
            in MkIORes 0 w6
       else if tag == fp
         then let MkIORes mk w2 = prim__arrayGet ks slot w1
              in case mk of
                   Just k' => if eqFn key k'
                                then let MkIORes _ w3 = prim__arraySet ks slot (Just key) w2
                                         MkIORes _ w4 = prim__arraySet vs slot (Just val) w3
                                     in MkIORes 0 w4
                                else probeInsert eqFn ctrl st ks vs mask fp key val (prim__and_Int (slot + 1) mask) left w2
                   Nothing => probeInsert eqFn ctrl st ks vs mask fp key val (prim__and_Int (slot + 1) mask) left w2
         else probeInsert eqFn ctrl st ks vs mask fp key val (prim__and_Int (slot + 1) mask) left w1

probeInsertNoCount : (k -> k -> Bool) -> ArrayData Bits8 -> ArrayData (Maybe k) -> ArrayData (Maybe v) ->
                     (mask : Int) -> (fp : Bits8) -> (key : k) -> (val : v) -> (slot : Int) -> (left : Nat) -> PrimIO ()
probeInsertNoCount _ _ _ _ _ _ _ _ _ Z w = MkIORes () w
probeInsertNoCount eqFn st ks vs mask fp key val slot (S left) w =
  let MkIORes tag w1 = prim__arrayGet st slot w
  in if tag == 0
       then let MkIORes _ w2 = prim__arraySet st slot fp w1
                MkIORes _ w3 = prim__arraySet ks slot (Just key) w2
                MkIORes _ w4 = prim__arraySet vs slot (Just val) w3
            in MkIORes () w4
       else probeInsertNoCount eqFn st ks vs mask fp key val (prim__and_Int (slot + 1) mask) left w1

rehashCopy : (k -> Bits64) -> (k -> k -> Bool) ->
             ArrayData Bits8 -> ArrayData (Maybe k) -> ArrayData (Maybe v) ->
             ArrayData Bits8 -> ArrayData (Maybe k) -> ArrayData (Maybe v) ->
             (newMask : Int) -> (newCap : Nat) -> (slot : Int) -> (left : Nat) -> PrimIO ()
rehashCopy _ _ _ _ _ _ _ _ _ _ _ Z w = MkIORes () w
rehashCopy hashFn eqFn oldSt oldKs oldVs newSt newKs newVs newMask newCap slot (S left) w =
  let MkIORes tag w1 = prim__arrayGet oldSt slot w
  in if tag == 0
       then rehashCopy hashFn eqFn oldSt oldKs oldVs newSt newKs newVs newMask newCap (slot + 1) left w1
       else let MkIORes mk w2 = prim__arrayGet oldKs slot w1
                MkIORes mv w3 = prim__arrayGet oldVs slot w2
            in case (mk, mv) of
                 (Just k, Just v) =>
                   let h = hashFn k
                       fp = fingerprint h
                       MkIORes _ w4 = probeInsertNoCount eqFn newSt newKs newVs newMask fp k v (bucketOf h newMask) newCap w3
                   in rehashCopy hashFn eqFn oldSt oldKs oldVs newSt newKs newVs newMask newCap (slot + 1) left w4
                 _ => rehashCopy hashFn eqFn oldSt oldKs oldVs newSt newKs newVs newMask newCap (slot + 1) left w3

growHashMap : HashMap k v -> Int -> PrimIO ()
growHashMap (MkHashMap hashFn eqFn ctrl bufs kbufs vbufs) oldCap w =
  let newCap = oldCap * 2
      newMask = newCap - 1
      MkIORes oldSt w1 = prim__arrayGet bufs 0 w
      MkIORes oldKs w2 = prim__arrayGet kbufs 0 w1
      MkIORes oldVs w3 = prim__arrayGet vbufs 0 w2
      MkIORes (newSt, newKs, newVs) w4 = allocBuffers newCap w3
      MkIORes _ w5 = rehashCopy hashFn eqFn oldSt oldKs oldVs newSt newKs newVs newMask (cast newCap) 0 (cast oldCap) w4
      MkIORes _ w6 = prim__arraySet ctrl ctrlCap newCap w5
      MkIORes _ w7 = prim__arraySet ctrl ctrlMask newMask w6
      MkIORes _ w8 = prim__arraySet ctrl ctrlMaxLoad (maxLoadFor newCap) w7
      MkIORes _ w9 = prim__arraySet bufs 0 newSt w8
      MkIORes _ w10 = prim__arraySet kbufs 0 newKs w9
      MkIORes _ w11 = prim__arraySet vbufs 0 newVs w10
  in MkIORes () w11

maybeGrow : HashMap k v -> PrimIO ()
maybeGrow m@(MkHashMap _ _ ctrl _ _ _) w =
  let MkIORes len w1 = prim__arrayGet ctrl ctrlLen w
      MkIORes lim w2 = prim__arrayGet ctrl ctrlMaxLoad w1
  in if len >= lim
       then let MkIORes cap w3 = prim__arrayGet ctrl ctrlCap w2
            in growHashMap m cap w3
       else MkIORes () w2

||| O(1)-amortized insert or overwrite.
export
insertHashMapPrim : HashMap k v -> k -> v -> PrimIO Int
insertHashMapPrim m@(MkHashMap hashFn eqFn ctrl bufs kbufs vbufs) key val w =
  let MkIORes _ w1 = maybeGrow m w
      h = hashFn key
      fp = fingerprint h
      MkIORes mask w2 = prim__arrayGet ctrl ctrlMask w1
      MkIORes st w3 = prim__arrayGet bufs 0 w2
      MkIORes ks w4 = prim__arrayGet kbufs 0 w3
      MkIORes vs w5 = prim__arrayGet vbufs 0 w4
  in probeInsert eqFn ctrl st ks vs mask fp key val (bucketOf h mask) (cast (mask + 1)) w5

-- Knuth Algorithm R backward-shift deletion: shifts back any subsequent entry
-- whose home bucket lies strictly outside `(hole, cur]` (mod cap), keeping
-- probe chains contiguous with ZERO tombstones.
betweenCyclic : (hole, cur, home : Int) -> Bool
betweenCyclic hole cur home =
  if hole < cur
    then hole < home && home <= cur
    else home > hole || home <= cur

shiftBack : (k -> Bits64) -> ArrayData Bits8 -> ArrayData (Maybe k) -> ArrayData (Maybe v) ->
            (mask : Int) -> (hole : Int) -> (cur : Int) -> (left : Nat) -> PrimIO Int
shiftBack _ st ks vs _ hole _ Z w =
  let MkIORes _ w1 = prim__arraySet st hole (the Bits8 0) w
      MkIORes _ w2 = prim__arraySet ks hole Nothing w1
      MkIORes _ w3 = prim__arraySet vs hole Nothing w2
  in MkIORes 0 w3
shiftBack hashFn st ks vs mask hole cur (S left) w =
  let MkIORes tag w1 = prim__arrayGet st cur w
  in if tag == 0
       then let MkIORes _ w2 = prim__arraySet st hole (the Bits8 0) w1
                MkIORes _ w3 = prim__arraySet ks hole Nothing w2
                MkIORes _ w4 = prim__arraySet vs hole Nothing w3
            in MkIORes 0 w4
       else let MkIORes mk w2 = prim__arrayGet ks cur w1
            in case mk of
                 Nothing => shiftBack hashFn st ks vs mask hole (prim__and_Int (cur + 1) mask) left w2
                 Just k' =>
                   let home = bucketOf (hashFn k') mask
                   in if betweenCyclic hole cur home
                        then shiftBack hashFn st ks vs mask hole (prim__and_Int (cur + 1) mask) left w2
                        else let MkIORes mv w3 = prim__arrayGet vs cur w2
                                 MkIORes _ w4 = prim__arraySet st hole tag w3
                                 MkIORes _ w5 = prim__arraySet ks hole mk w4
                                 MkIORes _ w6 = prim__arraySet vs hole mv w5
                             in shiftBack hashFn st ks vs mask cur (prim__and_Int (cur + 1) mask) left w6

probeDelete : (k -> Bits64) -> (k -> k -> Bool) ->
              ArrayData Int -> ArrayData Bits8 -> ArrayData (Maybe k) -> ArrayData (Maybe v) ->
              (mask : Int) -> (cap : Nat) -> (fp : Bits8) -> (key : k) -> (slot : Int) -> (left : Nat) -> PrimIO Int
probeDelete _ _ _ _ _ _ _ _ _ _ _ Z w = MkIORes 0 w
probeDelete hashFn eqFn ctrl st ks vs mask cap fp key slot (S left) w =
  let MkIORes tag w1 = prim__arrayGet st slot w
  in if tag == 0
       then MkIORes 0 w1
       else if tag == fp
         then let MkIORes mk w2 = prim__arrayGet ks slot w1
              in case mk of
                   Just k' => if eqFn key k'
                                then let MkIORes n w3 = prim__arrayGet ctrl ctrlLen w2
                                         MkIORes _ w4 = prim__arraySet ctrl ctrlLen (n - 1) w3
                                     in shiftBack hashFn st ks vs mask slot (prim__and_Int (slot + 1) mask) cap w4
                                else probeDelete hashFn eqFn ctrl st ks vs mask cap fp key (prim__and_Int (slot + 1) mask) left w2
                   Nothing => probeDelete hashFn eqFn ctrl st ks vs mask cap fp key (prim__and_Int (slot + 1) mask) left w2
         else probeDelete hashFn eqFn ctrl st ks vs mask cap fp key (prim__and_Int (slot + 1) mask) left w1

||| O(1)-expected backward-shift deletion with zero tombstones.
export
deleteHashMapPrim : HashMap k v -> k -> PrimIO Int
deleteHashMapPrim (MkHashMap hashFn eqFn ctrl bufs kbufs vbufs) key w =
  let h = hashFn key
      fp = fingerprint h
      MkIORes mask w1 = prim__arrayGet ctrl ctrlMask w
      MkIORes st w2 = prim__arrayGet bufs 0 w1
      MkIORes ks w3 = prim__arrayGet kbufs 0 w2
      MkIORes vs w4 = prim__arrayGet vbufs 0 w3
  in probeDelete hashFn eqFn ctrl st ks vs mask (cast (mask + 1)) fp key (bucketOf h mask) (cast (mask + 1)) w4

||| Update, insert, or delete the entry for `key` via `f`.
export
modifyHashMapPrim : HashMap k v -> k -> (Maybe v -> Maybe v) -> PrimIO Int
modifyHashMapPrim m key f w =
  let MkIORes cur w1 = lookupHashMapPrim m key w
  in case f cur of
       Nothing => case cur of
                    Nothing => MkIORes 0 w1
                    Just _  => deleteHashMapPrim m key w1
       Just v  => insertHashMapPrim m key v w1

clearRange : ArrayData Bits8 -> ArrayData (Maybe k) -> ArrayData (Maybe v) -> (slot : Int) -> (left : Nat) -> PrimIO ()
clearRange _ _ _ _ Z w = MkIORes () w
clearRange st ks vs slot (S left) w =
  let MkIORes _ w1 = prim__arraySet st slot (the Bits8 0) w
      MkIORes _ w2 = prim__arraySet ks slot Nothing w1
      MkIORes _ w3 = prim__arraySet vs slot Nothing w2
  in clearRange st ks vs (slot + 1) left w3

||| Remove all entries, releasing references while preserving bucket capacity.
export
clearHashMapPrim : HashMap k v -> PrimIO Int
clearHashMapPrim (MkHashMap _ _ ctrl bufs kbufs vbufs) w =
  let MkIORes cap w1 = prim__arrayGet ctrl ctrlCap w
      MkIORes st w2 = prim__arrayGet bufs 0 w1
      MkIORes ks w3 = prim__arrayGet kbufs 0 w2
      MkIORes vs w4 = prim__arrayGet vbufs 0 w3
      MkIORes _ w5 = clearRange st ks vs 0 (cast cap) w4
      MkIORes _ w6 = prim__arraySet ctrl ctrlLen 0 w5
  in MkIORes 0 w6

foldRange : (acc -> k -> v -> acc) -> ArrayData Bits8 -> ArrayData (Maybe k) -> ArrayData (Maybe v) ->
            (slot : Int) -> (left : Nat) -> acc -> PrimIO acc
foldRange _ _ _ _ _ Z acc w = MkIORes acc w
foldRange f st ks vs slot (S left) acc w =
  let MkIORes tag w1 = prim__arrayGet st slot w
  in if tag == 0
       then foldRange f st ks vs (slot + 1) left acc w1
       else let MkIORes mk w2 = prim__arrayGet ks slot w1
                MkIORes mv w3 = prim__arrayGet vs slot w2
            in case (mk, mv) of
                 (Just k, Just v) => foldRange f st ks vs (slot + 1) left (f acc k v) w3
                 _                => foldRange f st ks vs (slot + 1) left acc w3

||| Left fold over all live entries in bucket order.
export
foldHashMapPrim : (acc -> k -> v -> acc) -> acc -> HashMap k v -> PrimIO acc
foldHashMapPrim f z (MkHashMap _ _ ctrl bufs kbufs vbufs) w =
  let MkIORes cap w1 = prim__arrayGet ctrl ctrlCap w
      MkIORes st w2 = prim__arrayGet bufs 0 w1
      MkIORes ks w3 = prim__arrayGet kbufs 0 w2
      MkIORes vs w4 = prim__arrayGet vbufs 0 w3
  in foldRange f st ks vs 0 (cast cap) z w4

||| Materialize all live `(key, value)` pairs as a `List`.
export
toListHashMapPrim : HashMap k v -> PrimIO (List (k, v))
toListHashMapPrim m = foldHashMapPrim (\acc, k, v => (k, v) :: acc) [] m
