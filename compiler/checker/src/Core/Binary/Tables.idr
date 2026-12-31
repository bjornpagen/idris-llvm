-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| A TTC file's tables, as a reader holds them: its identifiers, its full
||| names and its locales. Every identifier, name and location the file's
||| body holds is its number into one of them, which every `TTC` reader is
||| given (`Core.Binary.Prims`), and a stored definition's locations are
||| numbers into the locales (`Core.TT.Stored`).
module Core.Binary.Tables

import Core.FC
import Core.Name

import Array

import Data.Buffer
import Data.Fin
import Data.IORef

%default total

||| Bytes of a buffer, from `loc` up to `used`.
public export
record Binary where
  constructor MkBin
  buf : Buffer
  loc : Int
  used : Int

||| A mutable read/write cursor over a `Buffer`, avoiding per-byte `MkBin`
||| record allocations while keeping `Binary` itself an immutable slice.
public export
record BinCursor where
  constructor MkBinCursor
  bufRef : IORef Buffer
  locRef : IORef Int
  sizeRef : IORef Int
  usedRef : IORef Int

------------------------------------------------------------------------------
-- Locales
------------------------------------------------------------------------------

||| Where a location is: an origin, and whether the location is in its
||| source or virtual there (made by the elaborator, at a place of that
||| origin). A TTC holds each locale once, in its table, and a location as
||| its locale's number and its positions.
public export
data Locale = InSourceOf OriginDesc | VirtualIn OriginDesc

export
Eq Locale where
  InSourceOf o == InSourceOf o' = o == o'
  VirtualIn o == VirtualIn o' = o == o'
  _ == _ = False

originOrder : OriginDesc -> OriginDesc -> Ordering
originOrder (PhysicalIdrSrc a) (PhysicalIdrSrc b) = compare a b
originOrder (PhysicalIdrSrc _) _ = LT
originOrder (PhysicalPkgSrc _) (PhysicalIdrSrc _) = GT
originOrder (PhysicalPkgSrc a) (PhysicalPkgSrc b) = compare a b
originOrder (PhysicalPkgSrc _) (Virtual _) = LT
originOrder (Virtual Interactive) (Virtual Interactive) = EQ
originOrder (Virtual _) _ = GT

export
Ord Locale where
  compare (InSourceOf o) (InSourceOf o') = originOrder o o'
  compare (InSourceOf _) (VirtualIn _) = LT
  compare (VirtualIn _) (InSourceOf _) = GT
  compare (VirtualIn o) (VirtualIn o') = originOrder o o'

||| The location in a locale, from its start to its end.
export
locatedAt : Locale -> FilePos -> FilePos -> FC
locatedAt (InSourceOf o) s e = MkFC o s e
locatedAt (VirtualIn o) s e = MkVirtualFC o s e

||| A location's locale and its positions, as a TTC holds them: none for
||| `EmptyFC`.
export
localeOf : FC -> Maybe (Locale, FilePos, FilePos)
localeOf (MkFC o s e) = Just (InSourceOf o, s, e)
localeOf (MkVirtualFC o s e) = Just (VirtualIn o, s, e)
localeOf EmptyFC = Nothing

------------------------------------------------------------------------------
-- A file's tables
------------------------------------------------------------------------------

%prefix_record_projections off

||| A TTC file's tables as a reader holds them, read once a session: its
||| identifiers, each text interned in the session's table; its names,
||| each a full name; and its locales. Every identifier, name and location
||| the file's body holds is read back as its number into one of them.
public export
record FileTables where
  constructor MkFileTables
  identifiers : Spellings
  nameCount : Nat
  names : Vector nameCount Name
  localeCount : Nat
  locales : Vector localeCount Locale

%prefix_record_projections on

||| The tables of no file: what a reader holds before a file's tables, where
||| the file holds no identifier, name or location.
export
noFileTables : FileTables
noFileTables = MkFileTables noSpellings 0 (Array.fromList []) 0 (Array.fromList [])

||| The full name at a number of a file's table of names.
export
tableName : (tables : FileTables) -> Fin tables.nameCount -> Name
tableName tables k = index1 tables.names k
