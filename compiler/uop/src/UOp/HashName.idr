-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tail-biased 64-bit hashed string keys and zero-allocation prefix checks for
||| compiler symbol tables (`StrMap`).
|||
||| Mangled Idris symbols share long module prefixes (`idr_Core_Normalise_...`)
||| and diverge at their trailing ordinal (`__f12345`). Mixing the length, tail
||| characters, midpoint, and first character eliminates prefix-scan `memcmp`
||| cascades in tree lookups while preserving exact string equality on collisions.
module UOp.HashName

import Data.Bits
import Data.Nat
import Linear.String.Iterator

%default total

stepHash : String -> Int -> Int -> Bits64 -> Bits64
stepHash s lim i h =
  if i < 0 || i >= lim then h
  else (h `xor` cast (ord (strCharAt s i))) * 1099511628211

||| Straight-line O(1) tail-biased 64-bit FNV-1a mixer using total `strCharAt`.
public export
hashName64 : String -> Bits64
hashName64 s =
  let n : Int = prim__strLength s
      h0 = (14695981039346656037 `xor` cast n) * 1099511628211
  in if n <= 0 then h0
     else
       let h1 = stepHash s n (n - 1) h0
           h2 = stepHash s n (n - 2) h1
           h3 = stepHash s n (n - 3) h2
           h4 = stepHash s n (n - 4) h3
           h5 = stepHash s n (n - 5) h4
           h6 = stepHash s n (n - 6) h5
           h7 = stepHash s n (n - 7) h6
           h8 = stepHash s n (n - 8) h7
           h9 = stepHash s n (div n 2) h8
       in stepHash s n 0 h9

||| Zero-allocation exact scalar prefix check without `unpack`.
public export
fastHasPrefix : String -> String -> Bool
fastHasPrefix pfx s =
  let pn : Int = prim__strLength pfx
      sn : Int = prim__strLength s
  in if pn > sn then False
     else if pn <= 0 then True
     else go (cast pn) 0
  where
    go : Nat -> Int -> Bool
    go Z _ = True
    go (S k) i =
      if strCharAt pfx i == strCharAt s i
        then go k (i + 1)
        else False

||| Zero-allocation exact scalar substring search without allocating slices.
public export
fastHasSubstr : String -> String -> Bool
fastHasSubstr needle hay =
  let nn : Int = prim__strLength needle
      hn : Int = prim__strLength hay
  in if nn <= 0 then True
     else if hn < nn then False
     else let c0 = strCharAt needle 0
              lastStart = hn - nn
          in scan (cast (lastStart + 1)) 0 c0 nn
  where
    matchAt : Nat -> Int -> Int -> Bool
    matchAt Z _ _ = True
    matchAt (S rem) ni hi =
      if strCharAt needle ni == strCharAt hay hi
        then matchAt rem (ni + 1) (hi + 1)
        else False

    scan : Nat -> Int -> Char -> Int -> Bool
    scan Z _ _ _ = False
    scan (S rem) pos c0 nn =
      if strCharAt hay pos == c0 && matchAt (cast (nn - 1)) 1 (pos + 1)
        then True
        else scan rem (pos + 1) c0 nn

||| Parse a non-empty ASCII decimal suffix starting at scalar offset `off`
||| without unpacking the string to a `List Char`.
public export
parseNatSuffix : String -> Int -> Maybe Nat
parseNatSuffix s off =
  let n : Int = prim__strLength s
  in if off < 0 || off >= n then Nothing
     else go (cast (n - off)) off 0
  where
    go : Nat -> Int -> Nat -> Maybe Nat
    go Z _ acc = Just acc
    go (S k) i acc =
      let c = strCharAt s i
      in if c >= '0' && c <= '9'
           then go k (i + 1) (acc * 10 + cast (ord c - ord '0'))
           else Nothing

-- Monomorphic total Red-Black string map (`StrMap`)
-- Zero interface dictionary overhead, O(log N) lookup/insert.

public export
data RBColor = RBRed | RBBlack

public export
data StrMap : Type -> Type where
  SME : StrMap v
  SMT : RBColor -> StrMap v -> Bits64 -> String -> v -> StrMap v -> StrMap v

public export
smEmpty : StrMap v
smEmpty = SME

smLookupHash : Bits64 -> String -> StrMap v -> Maybe v
smLookupHash _ _ SME = Nothing
smLookupHash hk k (SMT _ l nh nk nv r) =
  if hk < nh then smLookupHash hk k l
  else if hk > nh then smLookupHash hk k r
  else case compare k nk of
    LT => smLookupHash hk k l
    GT => smLookupHash hk k r
    EQ => Just nv

public export
smLookup : String -> StrMap v -> Maybe v
smLookup k t = smLookupHash (hashName64 k) k t

smBalance : RBColor -> StrMap v -> Bits64 -> String -> v -> StrMap v -> StrMap v
smBalance RBBlack (SMT RBRed (SMT RBRed a hx x vx b) hy y vy c) hz z vz d =
  SMT RBRed (SMT RBBlack a hx x vx b) hy y vy (SMT RBBlack c hz z vz d)
smBalance RBBlack (SMT RBRed a hx x vx (SMT RBRed b hy y vy c)) hz z vz d =
  SMT RBRed (SMT RBBlack a hx x vx b) hy y vy (SMT RBBlack c hz z vz d)
smBalance RBBlack a hx x vx (SMT RBRed (SMT RBRed b hy y vy c) hz z vz d) =
  SMT RBRed (SMT RBBlack a hx x vx b) hy y vy (SMT RBBlack c hz z vz d)
smBalance RBBlack a hx x vx (SMT RBRed b hy y vy (SMT RBRed c hz z vz d)) =
  SMT RBRed (SMT RBBlack a hx x vx b) hy y vy (SMT RBBlack c hz z vz d)
smBalance col l hk k v r = SMT col l hk k v r

smIns : Bits64 -> String -> v -> StrMap v -> StrMap v
smIns hk k v SME = SMT RBRed SME hk k v SME
smIns hk k v (SMT col l nh nk nv r) =
  if hk < nh then smBalance col (smIns hk k v l) nh nk nv r
  else if hk > nh then smBalance col l nh nk nv (smIns hk k v r)
  else case compare k nk of
    LT => smBalance col (smIns hk k v l) nh nk nv r
    GT => smBalance col l nh nk nv (smIns hk k v r)
    EQ => SMT col l hk k v r

public export
smInsert : String -> v -> StrMap v -> StrMap v
smInsert k v t =
  case smIns (hashName64 k) k v t of
    SMT _ l nh nk nv r => SMT RBBlack l nh nk nv r
    SME                => SME
