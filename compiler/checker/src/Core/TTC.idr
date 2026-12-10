-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.TTC

import Core.Binary.Prims
import Core.Binary.Tables
import Core.Case.CaseTree
import Core.CompileExpr
import Core.Context
import Core.Env
import Core.Options
import Core.TT.Stored
import Idris.Syntax.Pragmas
import Parser.Lexer.Pragma

import Control.WellFounded

import Data.Buffer

import Data.DPair
import Data.IOArray
import Data.IORef
import Data.List1
import Data.SortedMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.SparseMatrix
import Libraries.Data.WithDefault

import Libraries.Utils.Binary

import Array

%default total

export
TTC Namespace where
  toBuf = toBuf . unsafeUnfoldNamespace
  fromBuf = Core.map unsafeFoldNamespace $ fromBuf

export
TTC ModuleIdent where
  toBuf = toBuf . unsafeUnfoldModuleIdent
  fromBuf = Core.map unsafeFoldModuleIdent $ fromBuf

export
TTC VirtualIdent where
  toBuf Interactive = tag 0
  fromBuf =
    case !getTag of
      0 => pure Interactive
      _ => corrupt "VirtualIdent"

export
TTC OriginDesc where
  toBuf (PhysicalIdrSrc ident) = do tag 0; toBuf ident
  toBuf (PhysicalPkgSrc fname) = do tag 1; toBuf fname
  toBuf (Virtual ident) = do tag 2; toBuf ident

  fromBuf =
    case !getTag of
      0 => [| PhysicalIdrSrc (fromBuf) |]
      1 => [| PhysicalPkgSrc (fromBuf) |]
      2 => [| Virtual        (fromBuf) |]
      _ => corrupt "OriginDesc"

||| A locale of a file's table: its kind, then its origin.
TTC Locale where
  toBuf (InSourceOf o) = do tag 0; toBuf o
  toBuf (VirtualIn o) = do tag 1; toBuf o

  fromBuf
      = case !getTag of
             0 => InSourceOf <$> fromBuf
             1 => VirtualIn <$> fromBuf
             _ => corrupt "Locale"

||| A locale's number in the file's table.
localeAt : {auto ids : FileTables} -> Nat -> Core Locale
localeAt k
    = case checkIndex ids.localeCount k of
           Just l => pure (ids.locales !! [<l])
           Nothing => corrupt "Locale"

||| A location: none, or one past its locale's number in the file's table,
||| then its positions.
export
TTC FC where
  toBuf fc
      = case localeOf fc of
             Nothing => putNatural 0
             Just (l, (sl, sc), (el, ec))
               => do putNatural (1 + !(numberOfLocale l))
                     putEitherSign sl; putEitherSign sc; putEitherSign el; putEitherSign ec

  fromBuf
      = do k <- getNatural
           case k of
                Z => pure EmptyFC
                S j => do l <- localeAt j
                          sl <- getEitherSign
                          sc <- getEitherSign
                          el <- getEitherSign
                          ec <- getEitherSign
                          pure (locatedAt l (sl, sc) (el, ec))

-- Decoding a value that holds values of its own type is a recursion over
-- the bytes left to read, which every part it decodes finds fewer
-- (`fewer`): each decoder below is given those left when it began and their
-- accessibility, and passes on to its parts those left after its tag.

||| A name of a file's table, whole: a namespace's, a pattern variable's, a
||| display name's or a nested name holds a name.
total
decodeName : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> (n : Nat) -> (0 _ : Accessible LT n) -> Core Name
decodeName n (Access rec)
    = do t <- getTag
         Element m lt <- fewer n
         case t of
             0 => do xs <- fromBuf
                     x <- decodeName m (rec m lt)
                     pure (NS xs x)
             1 => do x <- fromBuf
                     pure (UN $ Basic x)
             2 => do x <- fromBuf
                     y <- fromBuf
                     pure (MN x y)
             3 => do x <- decodeName m (rec m lt)
                     y <- fromBuf
                     pure (PV x y)
             4 => do x <- fromBuf
                     y <- decodeName m (rec m lt)
                     pure (DN x y)
             5 => do x <- fromBuf
                     pure (UN $ Field x)
             6 => do x <- fromBuf
                     y <- decodeName m (rec m lt)
                     pure (Nested x y)
             7 => do x <- decodeName m (rec m lt)
                     y <- fromBuf
                     pure (CaseBlock x y)
             8 => do x <- decodeName m (rec m lt)
                     y <- fromBuf
                     pure (WithBlock x y)
             9 => pure (UN Underscore)
             _ => corrupt "Name"

||| A name of a file's table written whole, as `decodeName` reads it, each
||| identifier its number. A resolved name is no full name, and a file holds
||| none.
total
encodeName : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Name -> Core ()
encodeName (NS xs x) = do tag 0; toBuf xs; encodeName x
encodeName (UN (Basic x)) = do tag 1; toBuf x
encodeName (MN x y) = do tag 2; toBuf x; toBuf y
encodeName (PV x y) = do tag 3; encodeName x; toBuf y
encodeName (DN x y) = do tag 4; toBuf x; encodeName y
encodeName (UN (Field x)) = do tag 5; toBuf x
encodeName (Nested x y) = do tag 6; toBuf x; encodeName y
encodeName (CaseBlock x y) = do tag 7; encodeName x; toBuf y
encodeName (WithBlock x y) = do tag 8; encodeName x; toBuf y
encodeName (Resolved x) = throw (InternalError ("Can't write resolved name " ++ show x))
encodeName (UN Underscore) = tag 9

||| A name's number in the file's table of names.
nameNumber : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> Core (Fin ids.nameCount)
nameNumber
    = do k <- getNatural
         case checkIndex ids.nameCount k of
              Just i => pure i
              Nothing => corrupt "Name"

||| A full name, written as its number in the file's table of names
||| (`Spelling`): a file holds each full name once, whole, however often
||| its body names it.
export
TTC Name where
  toBuf n = putNatural !(numberOfName n)

  fromBuf {ids} = tableName ids <$> nameNumber

-- The position in a column an index of it names.
cellOf : Index [<n] -> Fin n
cellOf (_ :< i) = i

-- The number `putNatural` wrote at the position `at` holds, before `end`,
-- with `at` moved past it; or a mark in `ok` that the bytes hold none, and
-- nothing moved.
naturalIn : Buffer -> (end : Int) -> (at : IORef Int) -> (ok : IORef Bool) -> IO Int
naturalIn buffer end at ok
    = do i <- readIORef at
         if i >= end then refused else do
           t <- cast {to = Int} <$> getBits8 buffer i
           if t < 128 then moved (i + 1) t else
             if i + 1 >= end then refused else do
               t' <- cast {to = Int} <$> getBits8 buffer (i + 1)
               if t' < 128 then moved (i + 2) (t - 128 + 128 * t') else
                 if i + 10 > end then refused else do
                   v <- getInt buffer (i + 2)
                   if v < 0 then refused else moved (i + 10) v
  where
    refused : IO Int
    refused = do writeIORef ok False; pure 0

    moved : Int -> Int -> IO Int
    moved i' v = do writeIORef at i'; pure v

-- A column of `n` numbers the buffer holds next, each as `putNatural`
-- writes it, read into an array as the bytes are read, the position held
-- in one cell, so that a number's bytes allocate nothing: the cell at a
-- position is `cell` of `next` given the position, the cell's value before
-- it (0 before the first) and the number. Refused once it is read when the
-- bytes do not hold it, which only a file this compiler did not write
-- gives.
columnOf : {auto b : Ref Bin Binary} -> (n : Nat) -> (next : Fin n -> (before, number : Int) -> Int) ->
           (cell : Int -> a) -> Core (Vector n a)
columnOf n next cell
    = do MkBin buffer start size used <- get Bin
         at <- coreLift (newIORef (cast {to = Int} start))
         ok <- coreLift (newIORef True)
         before <- coreLift (newIORef 0)
         col <- coreLift (tabulateIO [<n] (\i => cellAt (cellOf i) buffer (cast used) at ok before))
         True <- coreLift (readIORef ok)
           | False => corrupt "column"
         end <- coreLift (readIORef at)
         put Bin (MkBin buffer (cast end) size used)
         pure col
  where
    cellAt : Fin n -> Buffer -> Int -> IORef Int -> IORef Bool -> IORef Int -> IO a
    cellAt i buffer end at ok before
        = do k <- naturalIn buffer end at ok
             v <- (\p => next i p k) <$> readIORef before
             writeIORef before v
             pure (cell v)

||| A column of `n` numbers of no sign, as `putNatural` writes each.
getNaturals : {auto b : Ref Bin Binary} -> (n : Nat) -> Core (Vector n Nat)
getNaturals n = columnOf n (\_, _, k => k) cast

||| A column of `n` numbers of either sign, as `putEitherSign` writes each.
getEitherSigns : {auto b : Ref Bin Binary} -> (n : Nat) -> Core (Vector n Int)
getEitherSigns n = columnOf n (\_, _, k => eitherSignOf k) id

||| A column of `n` numbers, each written by `putEitherSign` as how far it is
||| from the one before it, the first from 0.
getRunning : {auto b : Ref Bin Binary} -> (n : Nat) -> Core (Vector n Int)
getRunning n = columnOf n (\_, before, k => before + eitherSignOf k) id

||| A column of numbers, each written by `putEitherSign` as how far it is from
||| the cell at its position of another column.
getFrom : {auto b : Ref Bin Binary} -> {n : Nat} -> Vector n Int -> Core (Vector n Int)
getFrom from = columnOf n (\i, _, k => from !! [<i] + eitherSignOf k) id

||| A column of `n` cells read in order by `get`, given each cell's
||| position, into an array made as they are read. A cell `get` cannot read
||| (a file this compiler did not write) stands as `none` until the column
||| is refused, once it is read.
readCells : (n : Nat) -> (none : a) -> (Fin n -> Core a) -> Core (Vector n a)
readCells n none get
    = do failed <- coreLift (newIORef Nothing)
         cells <- coreLift (tabulateIO [<n] (\i => coreRun (get (cellOf i)) (refused failed) pure))
         Nothing <- coreLift (readIORef failed)
           | Just err => throw err
         pure cells
  where
    refused : IORef (Maybe Error) -> Error -> IO a
    refused failed err = do writeIORef failed (Just err); pure none

||| A file's tables of names and locales as its writer numbered them, in
||| number order: each name whole, then each locale. Writing them numbers
||| the identifiers they hold, so they are written before the table of
||| identifiers is.
export
putTables : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Spelling -> Core ()
putTables s
    = do let ns = spelledNames s
         putNatural (length ns)
         traverse_ encodeName ns
         let ls = spelledLocales s
         putNatural (length ls)
         traverse_ toBuf ls

||| A file's tables, read once with its identifiers: its names, each whole,
||| and its locales.
export
getTables : {auto b : Ref Bin Binary} -> Spellings -> Core FileTables
getTables spellings
    = do let ids : FileTables = { identifiers := spellings } noFileTables
         k <- getNatural
         names <- readCells k (UN Underscore) (\_ => do n <- remaining; decodeName n (wellFounded n))
         l <- getNatural
         locales <- readCells l (VirtualIn (Virtual Interactive)) (\_ => fromBuf)
         pure (MkFileTables spellings k names l locales)

export
TTC RigCount where
  toBuf = elimSemi
              (tag 0)
              (tag 1)
              (const $ tag 2)

  fromBuf
      = case !getTag of
             0 => pure erased
             1 => pure linear
             2 => pure top
             _ => corrupt "RigCount"

export
TTC t => TTC (PiInfo t) where
  toBuf Implicit = tag 0
  toBuf Explicit = tag 1
  toBuf AutoImplicit = tag 2
  toBuf (DefImplicit r) = do tag 3; toBuf r

  fromBuf
      = case !getTag of
             0 => pure Implicit
             1 => pure Explicit
             2 => pure AutoImplicit
             3 => do t <- fromBuf; pure (DefImplicit t)
             _ => corrupt "PiInfo"

export
TTC t => TTC (PiBindData t) where
  toBuf (MkPiBindData info ty)
    = do toBuf info
         toBuf ty
  fromBuf
    = do info <- fromBuf
         ty <- fromBuf
         pure (MkPiBindData info ty)

-- A payload with metadata is written as its fields, each after a 1, in
-- order, then a 0, then the payload. Each combination of metadata writes
-- its own fields, at the types its record gives them.

export
metaField : TTC a => Ref Bin Binary => Ref Spelt Spelling => a -> Core ()
metaField x = do tag 1; toBuf x

export
lastMetaField : TTC a => Ref Bin Binary => Ref Spelt Spelling => a -> Core ()
lastMetaField x = do metaField x; tag 0

export
readMetaField : TTC a => Ref Bin Binary => {auto ids : FileTables} -> Core a
readMetaField
    = case !getTag of
           1 => fromBuf
           _ => corrupt "Record"

export
readLastMetaField : TTC a => Ref Bin Binary => {auto ids : FileTables} -> Core a
readLastMetaField
    = do x <- readMetaField
         case !getTag of
              0 => pure x
              _ => corrupt "Record"

export
TTC a => TTC (WithFC a) where
  toBuf (MkFCVal fc x) = do lastMetaField fc; toBuf x
  fromBuf
    = do fc <- readLastMetaField
         x <- fromBuf
         pure (MkFCVal fc x)

export
TTC a => TTC (WithDocFC a) where
  toBuf (MkWithDocFC doc fc x) = do toBuf doc; toBuf fc; toBuf x
  fromBuf
    = do doc <- fromBuf
         fc <- fromBuf
         x <- fromBuf
         pure (MkWithDocFC doc fc x)

export
TTC a => TTC (WithName a) where
  toBuf (MkWithName n x) = do lastMetaField n; toBuf x
  fromBuf
    = do n <- readLastMetaField
         x <- fromBuf
         pure (MkWithName n x)

export
TTC a => TTC (WithFCTyName a) where
  toBuf (MkWithFCTyName fc n x) = do metaField fc; lastMetaField n; toBuf x
  fromBuf
    = do fc <- readMetaField
         n <- readLastMetaField
         x <- fromBuf
         pure (MkWithFCTyName fc n x)

export
TTC a => TTC (WithRigName a) where
  toBuf (MkWithRigName rig n x) = do metaField rig; lastMetaField n; toBuf x
  fromBuf
    = do rig <- readMetaField
         n <- readLastMetaField
         x <- fromBuf
         pure (MkWithRigName rig n x)

export
TTC a => TTC (WithFCRigName a) where
  toBuf (MkWithFCRigName fc rig n x)
    = do metaField fc; metaField rig; lastMetaField n; toBuf x
  fromBuf
    = do fc <- readMetaField
         rig <- readMetaField
         n <- readLastMetaField
         x <- fromBuf
         pure (MkWithFCRigName fc rig n x)

export
TTC PrimType where
  toBuf IntType     = tag 0
  toBuf Int8Type    = tag 1
  toBuf Int16Type   = tag 2
  toBuf Int32Type   = tag 3
  toBuf Int64Type   = tag 4
  toBuf IntegerType = tag 5
  toBuf Bits8Type   = tag 6
  toBuf Bits16Type  = tag 7
  toBuf Bits32Type  = tag 8
  toBuf Bits64Type  = tag 9
  toBuf StringType  = tag 10
  toBuf CharType    = tag 11
  toBuf DoubleType  = tag 12
  toBuf WorldType   = tag 13

  fromBuf = case !getTag of
    0  => pure IntType
    1  => pure Int8Type
    2  => pure Int16Type
    3  => pure Int32Type
    4  => pure Int64Type
    5  => pure IntegerType
    6  => pure Bits8Type
    7  => pure Bits16Type
    8  => pure Bits32Type
    9  => pure Bits64Type
    10 => pure StringType
    11 => pure CharType
    12 => pure DoubleType
    13 => pure WorldType
    _  => corrupt "PrimType"

export
TTC Constant where
  toBuf (I x)    = do tag 0;  toBuf x
  toBuf (I8 x)   = do tag 1;  toBuf x
  toBuf (I16 x)  = do tag 2;  toBuf x
  toBuf (I32 x)  = do tag 3;  toBuf x
  toBuf (I64 x)  = do tag 4;  toBuf x
  toBuf (BI x)   = do tag 5;  toBuf x
  toBuf (B8 x)   = do tag 6;  toBuf x
  toBuf (B16 x)  = do tag 7;  toBuf x
  toBuf (B32 x)  = do tag 8;  toBuf x
  toBuf (B64 x)  = do tag 9;  toBuf x
  toBuf (Str x)  = do tag 10; toBuf x
  toBuf (Ch x)   = do tag 11; toBuf x
  toBuf (Db x)   = do tag 12; toBuf x
  toBuf (PrT x)  = do tag 13; toBuf x
  toBuf WorldVal = tag 14

  fromBuf
      = case !getTag of
             0  => do x <- fromBuf; pure (I x)
             1  => do x <- fromBuf; pure (I8 x)
             2  => do x <- fromBuf; pure (I16 x)
             3  => do x <- fromBuf; pure (I32 x)
             4  => do x <- fromBuf; pure (I64 x)
             5  => do x <- fromBuf; pure (BI x)
             6  => do x <- fromBuf; pure (B8 x)
             7  => do x <- fromBuf; pure (B16 x)
             8  => do x <- fromBuf; pure (B32 x)
             9  => do x <- fromBuf; pure (B64 x)
             10 => do x <- fromBuf; pure (Str x)
             11 => do x <- fromBuf; pure (Ch x)
             12 => do x <- fromBuf; pure (Db x)
             13 => do x <- fromBuf; pure (PrT x)
             14 => pure WorldVal
             _ => corrupt "Constant"

export
TTC LazyReason where
  toBuf LInf = tag 0
  toBuf LLazy = tag 1
  toBuf LUnknown = tag 2

  fromBuf
      = case !getTag of
             0 => pure LInf
             1 => pure LLazy
             2 => pure LUnknown
             _ => corrupt "LazyReason"

export
TTC DelayOrigin where
  toBuf InSource = tag 0
  toBuf ByElaborator = tag 1

  fromBuf
      = case !getTag of
             0 => pure InSource
             1 => pure ByElaborator
             _ => corrupt "DelayOrigin"

export
TTC Delaying where
  toBuf d = do toBuf d.reason; toBuf d.origin

  fromBuf = [| MkDelaying fromBuf fromBuf |]

export
TTC Import where
  toBuf imp = do toBuf imp.loc; toBuf imp.reexport; toBuf imp.path; toBuf imp.nameAs

  fromBuf = [| MkImport fromBuf fromBuf fromBuf fromBuf |]

export
TTC Fixity where
  toBuf InfixL = tag 0
  toBuf InfixR = tag 1
  toBuf Infix = tag 2
  toBuf Prefix = tag 3

  fromBuf
      = case !getTag of
             0 => pure InfixL
             1 => pure InfixR
             2 => pure Infix
             3 => pure Prefix
             _ => corrupt "Fixity"

export
TTC LangExt where
  toBuf ElabReflection = tag 0

  fromBuf
      = case !getTag of
             0 => pure ElabReflection
             _ => corrupt "LangExt"

export
TTC KwPragma where
  toBuf k = tag (pragmaTag k)

  fromBuf
      = case pragmaAt !getTag of
             Just k => pure k
             Nothing => corrupt "KwPragma"

export
TTC PragmaUse where
  toBuf use = do toBuf use.kind; toBuf use.loc

  fromBuf = [| MkPragmaUse fromBuf fromBuf |]

export
TTC SourceSpelling where
  toBuf s = do toBuf s.identifiers; toBuf s.holes

  fromBuf = [| MkSourceSpelling fromBuf fromBuf |]

export
TTC NameType where
  toBuf Bound = tag 0
  toBuf Func = tag 1
  toBuf (DataCon t arity) = do tag 2; toBuf t; toBuf arity
  toBuf (TyCon arity) = do tag 3; toBuf arity

  fromBuf
      = case !getTag of
             0 => pure Bound
             1 => pure Func
             2 => do x <- fromBuf; y <- fromBuf; pure (DataCon x y)
             3 => do y <- fromBuf; pure (TyCon y)
             _ => corrupt "NameType"

-- A TTC stores a local variable as its de Bruijn index; reading it back
-- decides the proof the variable carries from the scope it is read in.
-- The proof is erased, so what is built at run time is only the name.
isVarAt : (idx : Nat) -> (vars : List a) -> Maybe (Subset a (\ n => IsVar n idx vars))
isVarAt Z (n :: _) = Just (Element n First)
isVarAt (S k) (_ :: vs)
    = do Element n p <- isVarAt k vs
         Just (Element n (Later p))
isVarAt _ [] = Nothing

export
TTC UseSide where
  toBuf UseLeft = tag 0
  toBuf UseRight = tag 1

  fromBuf
      = case !getTag of
             0 => pure UseLeft
             1 => pure UseRight
             _ => corrupt "UseSide"

export
TTC Visibility where
  toBuf Private = tag 0
  toBuf Export = tag 1
  toBuf Public = tag 2

  fromBuf
      = case !getTag of
             0 => pure Private
             1 => pure Export
             2 => pure Public
             _ => corrupt "Visibility"


export
{n : _} -> TTC (PrimFn n) where
  toBuf (Add ty) = do tag 0; toBuf ty
  toBuf (Sub ty) = do tag 1; toBuf ty
  toBuf (Mul ty) = do tag 2; toBuf ty
  toBuf (Div ty) = do tag 3; toBuf ty
  toBuf (Mod ty) = do tag 4; toBuf ty
  toBuf (Neg ty) = do tag 5; toBuf ty
  toBuf (ShiftL ty) = do tag 35; toBuf ty
  toBuf (ShiftR ty) = do tag 36; toBuf ty
  toBuf (BAnd ty) = do tag 37; toBuf ty
  toBuf (BOr ty) = do tag 38; toBuf ty
  toBuf (BXOr ty) = do tag 39; toBuf ty
  toBuf (LT ty) = do tag 6; toBuf ty
  toBuf (LTE ty) = do tag 7; toBuf ty
  toBuf (EQ ty) = do tag 8; toBuf ty
  toBuf (GTE ty) = do tag 9; toBuf ty
  toBuf (GT ty) = do tag 10; toBuf ty
  toBuf StrLength = tag 11
  toBuf StrHead = tag 12
  toBuf StrTail = tag 13
  toBuf StrIndex = tag 14
  toBuf StrCons = tag 15
  toBuf StrAppend = tag 16
  toBuf StrReverse = tag 17
  toBuf StrSubstr = tag 18

  toBuf DoubleExp = tag 19
  toBuf DoubleLog = tag 20
  toBuf DoublePow = tag 21
  toBuf DoubleSin = tag 22
  toBuf DoubleCos = tag 23
  toBuf DoubleTan = tag 24
  toBuf DoubleASin = tag 25
  toBuf DoubleACos = tag 26
  toBuf DoubleATan = tag 27
  toBuf DoubleSqrt = tag 32
  toBuf DoubleFloor = tag 33
  toBuf DoubleCeiling = tag 34

  toBuf (Cast x y) = do tag 99; toBuf x; toBuf y
  toBuf BelieveMe = tag 100
  toBuf Crash = tag 101

  fromBuf {n}
      = case n of
             S Z => fromBuf1
             S (S Z) => fromBuf2
             S (S (S Z)) => fromBuf3
             _ => corrupt "PrimFn"
    where
      fromBuf1 : Core (PrimFn 1)
      fromBuf1
          = case !getTag of
                 5 => do ty <- fromBuf; pure (Neg ty)
                 11 => pure StrLength
                 12 => pure StrHead
                 13 => pure StrTail
                 17 => pure StrReverse
                 19 => pure DoubleExp
                 20 => pure DoubleLog
                 22 => pure DoubleSin
                 23 => pure DoubleCos
                 24 => pure DoubleTan
                 25 => pure DoubleASin
                 26 => pure DoubleACos
                 27 => pure DoubleATan
                 32 => pure DoubleSqrt
                 33 => pure DoubleFloor
                 34 => pure DoubleCeiling

                 99 => do x <- fromBuf; y <- fromBuf; pure (Cast x y)
                 _ => corrupt "PrimFn 1"

      fromBuf2 : Core (PrimFn 2)
      fromBuf2
          = case !getTag of
                 0 => do ty <- fromBuf; pure (Add ty)
                 1 => do ty <- fromBuf; pure (Sub ty)
                 2 => do ty <- fromBuf; pure (Mul ty)
                 3 => do ty <- fromBuf; pure (Div ty)
                 4 => do ty <- fromBuf; pure (Mod ty)
                 6 => do ty <- fromBuf; pure (LT ty)
                 7 => do ty <- fromBuf; pure (LTE ty)
                 8 => do ty <- fromBuf; pure (EQ ty)
                 9 => do ty <- fromBuf; pure (GTE ty)
                 10 => do ty <- fromBuf; pure (GT ty)
                 14 => pure StrIndex
                 15 => pure StrCons
                 16 => pure StrAppend
                 21 => pure DoublePow
                 35 => do ty <- fromBuf; pure (ShiftL ty)
                 36 => do ty <- fromBuf; pure (ShiftR ty)
                 37 => do ty <- fromBuf; pure (BAnd ty)
                 38 => do ty <- fromBuf; pure (BOr ty)
                 39 => do ty <- fromBuf; pure (BXOr ty)
                 101 => pure Crash
                 _ => corrupt "PrimFn 2"

      fromBuf3 : Core (PrimFn 3)
      fromBuf3
          = case !getTag of
                 18 => pure StrSubstr
                 100 => pure BelieveMe
                 _ => corrupt "PrimFn 3"

export
TTC ConInfo where
  toBuf ZERO = tag 0
  toBuf SUCC = tag 1

  fromBuf
      = case !getTag of
             0 => pure ZERO
             1 => pure SUCC
             _ => corrupt "ConInfo"

export
TTC PairNames where
  toBuf l
      = do toBuf (pairType l)
           toBuf (fstName l)
           toBuf (sndName l)
  fromBuf
      = do ty <- fromBuf
           d <- fromBuf
           f <- fromBuf
           pure (MkPairNs ty d f)

export
TTC RewriteNames where
  toBuf l
      = do toBuf (equalType l)
           toBuf (rewriteName l)
  fromBuf
      = do ty <- fromBuf
           l <- fromBuf
           pure (MkRewriteNs ty l)

export
TTC PrimNames where
  toBuf l
      = do toBuf (fromIntegerName l)
           toBuf (fromStringName l)
           toBuf (fromCharName l)
           toBuf (fromDoubleName l)
           toBuf (fromTTImpName l)
           toBuf (fromNameName l)
           toBuf (fromDeclsName l)
  fromBuf
      = do i <- fromBuf
           str <- fromBuf
           c <- fromBuf
           d <- fromBuf
           t <- fromBuf
           n <- fromBuf
           dl <- fromBuf
           pure (MkPrimNs i str c d t n dl)

export
TTC HoleInfo where
  toBuf NotHole = tag 0
  toBuf (SolvedHole n) = do tag 1; toBuf n

  fromBuf
      = case !getTag of
             0 => pure NotHole
             1 => do n <- fromBuf; pure (SolvedHole n)
             _ => corrupt "HoleInfo"

export
TTC PMDefInfo where
  toBuf l
      = do toBuf (holeInfo l)
           toBuf (alwaysReduce l)
  fromBuf
      = do h <- fromBuf
           r <- fromBuf
           pure (MkPMDefInfo h r)

export
TTC TypeFlags where
  toBuf l
      = do toBuf (uniqueAuto l)
           toBuf (external l)
  fromBuf
      = do u <- fromBuf
           e <- fromBuf
           pure (MkTypeFlags u e)


export
TTC TotalReq where
  toBuf Total = tag 0
  toBuf CoveringOnly = tag 1
  toBuf PartialOK = tag 2

  fromBuf
      = case !getTag of
             0 => pure Total
             1 => pure CoveringOnly
             2 => pure PartialOK
             _ => corrupt "TotalReq"

export
TTC a => TTC (WithNameRigTot a) where
  toBuf (MkWithNameRigTot n rig treq x)
    = do metaField n; metaField rig; lastMetaField treq; toBuf x
  fromBuf
    = do n <- readMetaField
         rig <- readMetaField
         treq <- readLastMetaField
         x <- fromBuf
         pure (MkWithNameRigTot n rig treq x)

TTC NaturalOperation where
  toBuf OfInteger = tag 0
  toBuf ToInteger = tag 1
  toBuf Plus = tag 2
  toBuf Mult = tag 3
  toBuf Minus = tag 4
  toBuf Power = tag 5
  toBuf Equal = tag 6
  toBuf Compare = tag 7
  toBuf AtMost = tag 8
  toBuf AtLeast = tag 9
  toBuf Below = tag 10
  toBuf Above = tag 11
  toBuf Quotient = tag 12
  toBuf Remainder = tag 13

  fromBuf
      = case !getTag of
             0 => pure OfInteger
             1 => pure ToInteger
             2 => pure Plus
             3 => pure Mult
             4 => pure Minus
             5 => pure Power
             6 => pure Equal
             7 => pure Compare
             8 => pure AtMost
             9 => pure AtLeast
             10 => pure Below
             11 => pure Above
             12 => pure Quotient
             13 => pure Remainder
             _ => corrupt "NaturalOperation"


export
TTC SizeChange where
  toBuf Smaller = tag 0
  toBuf Same = tag 1
  toBuf Unknown = tag 2

  fromBuf
      = case !getTag of
             0 => pure Smaller
             1 => pure Same
             2 => pure Unknown
             _ => corrupt "SizeChange"


------------------------------------------------------------------------------
-- A definition, as its module's file holds it
------------------------------------------------------------------------------

-- A definition is written once, where its module's file is: its terms (its
-- type, a pattern-matching definition's case tree, clause patterns and
-- clauses with their environments, a guess's term, the terms a verdict of
-- missing cases holds) are frozen into one arena (`Core.TT.Stored`), whose
-- columns the file holds, each term its place there; and every name it
-- holds is its full name's number in the file's table. A reader stores the
-- arena as the columns hold it, a reference resolved to the context's entry
-- for it as it is read (`resolvedName`), and decodes a term only where it
-- reads it.

||| How a writer writes a name a definition holds that a reader resolves: a
||| resolved name made full once a file (`numberOfEntry`); any other is
||| full already.
writeFull : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> Name -> Core ()
writeFull gam (Resolved i) = putNatural !(numberOfEntry i (full gam (Resolved i)))
writeFull gam n = toBuf n

||| What a reader reads a definition with: the context, and its names of
||| the file the definition is read from (`namesOfFile`).
record ReadIn where
  constructor MkReadIn
  inContext : Context
  resolving : IOArray Name

||| A name a writer wrote by `writeFull`, as the context resolves it.
refName : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Core Name
refName r = resolvedName r.inContext r.resolving ids !nameNumber

||| A metavariable's name as a writer writes it: the full name of the
||| definition at its entry, or the name it holds where the context has none
||| there; its entry is not written, since the reader's context numbers it.
metaName : Context -> Name -> Int -> Core Name
metaName gam x i
    = case !(lookupCtxtExact (Resolved i) gam) of
           Nothing => pure x
           Just gdef => pure (fullname gdef)

||| A metavariable's name and entry as a reader reads them: the name the
||| file holds, and the entry the context resolves it to, or none (0) where
||| the context does not hold it.
readMeta : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Core (Name, Int)
readMeta r
    = do k <- nameNumber
         let x = tableName ids k
         case !(resolvedName r.inContext r.resolving ids k) of
              Resolved i => pure (x, i)
              _ => pure (x, 0)

------------------------------------------------------------------------------
-- The arena's columns
------------------------------------------------------------------------------

writeIsLet : {auto b : Ref Bin Binary} -> Maybe Bool -> Core ()
writeIsLet Nothing = tag 0
writeIsLet (Just False) = tag 1
writeIsLet (Just True) = tag 2

readIsLet : {auto b : Ref Bin Binary} -> Core (Maybe Bool)
readIsLet
    = case !getTag of
           0 => pure Nothing
           1 => pure (Just False)
           2 => pure (Just True)
           _ => corrupt "Local"

||| A node's child, written as how many ids before the node's own it is.
writeChild : {auto b : Ref Bin Binary} -> (own : Nat) -> Nat -> Core ()
writeChild own c = putNatural (minus own c)

||| A node's child, read as `writeChild` writes it: a node of the arena.
readChild : {auto b : Ref Bin Binary} -> (n : Nat) -> (own : Fin n) -> Core (Fin n)
readChild n own
    = do d <- getNatural
         case (d <= finToNat own, checkIndex n (minus (finToNat own) d)) of
              (True, Just i) => pure i
              _ => corrupt "Node"

writePi : {auto b : Ref Bin Binary} -> (own : Nat) -> PiInfo Nat -> Core ()
writePi own Implicit = tag 0
writePi own Explicit = tag 1
writePi own AutoImplicit = tag 2
writePi own (DefImplicit c) = do tag 3; writeChild own c

readPi : {auto b : Ref Bin Binary} -> (n : Nat) -> Fin n -> Core (PiInfo (Fin n))
readPi n own
    = case !getTag of
           0 => pure Implicit
           1 => pure Explicit
           2 => pure AutoImplicit
           3 => DefImplicit <$> readChild n own
           _ => corrupt "PiInfo"

writeSBinder : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> (own : Nat) -> SBinderOf Nat -> Core ()
writeSBinder own (BLam c p ty) = do tag 0; toBuf c; writePi own p; writeChild own ty
writeSBinder own (BLet c v ty) = do tag 1; toBuf c; writeChild own v; writeChild own ty
writeSBinder own (BPi c p ty) = do tag 2; toBuf c; writePi own p; writeChild own ty
writeSBinder own (BPVar c p ty) = do tag 3; toBuf c; writePi own p; writeChild own ty
writeSBinder own (BPLet c v ty) = do tag 4; toBuf c; writeChild own v; writeChild own ty
writeSBinder own (BPVTy c ty) = do tag 5; toBuf c; writeChild own ty

readSBinder : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> (n : Nat) -> Fin n -> Core (SBinder n)
readSBinder n own
    = case !getTag of
           0 => [| BLam fromBuf (readPi n own) (readChild n own) |]
           1 => [| BLet fromBuf (readChild n own) (readChild n own) |]
           2 => [| BPi fromBuf (readPi n own) (readChild n own) |]
           3 => [| BPVar fromBuf (readPi n own) (readChild n own) |]
           4 => [| BPLet fromBuf (readChild n own) (readChild n own) |]
           5 => [| BPVTy fromBuf (readChild n own) |]
           _ => corrupt "Binder"

||| A node of the arena at id `own`, its children before it: a reference
||| and a universe's name as the reader resolves them, a metavariable's as
||| `metaName` writes it, a binder's as it is.
writeNode : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> (own : Nat) ->
            NodeOf Nat -> Core ()
writeNode gam own (SLocal l idx) = do tag 0; writeIsLet l; putNatural idx
writeNode gam own (SRef nt n) = do tag 1; toBuf nt; writeFull gam n
writeNode gam own (SMeta n i cs)
    = do tag 2; toBuf !(metaName gam n i)
         putNatural (length cs); traverse_ (writeChild own) cs
writeNode gam own (SBind x bnd sc) = do tag 3; toBuf x; writeSBinder own bnd; writeChild own sc
writeNode gam own (SApp f a) = do tag 4; writeChild own f; writeChild own a
writeNode gam own (SAs u a p) = do tag 5; toBuf u; writeChild own a; writeChild own p
writeNode gam own (SDelayed r t) = do tag 6; toBuf r; writeChild own t
writeNode gam own (SDelay d ty t) = do tag 7; toBuf d; writeChild own ty; writeChild own t
writeNode gam own (SForce r t) = do tag 8; toBuf r; writeChild own t
writeNode gam own (SPrim k) = do tag 9; toBuf k
writeNode gam own (SErased Placeholder) = tag 10
writeNode gam own (SErased Impossible) = tag 11
writeNode gam own (SErased (Dotted t)) = do tag 12; writeChild own t
writeNode gam own (SType u) = do tag 13; writeFull gam u

readNode : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> (n : Nat) -> Fin n -> Core (Node n)
readNode r n own
    = case !getTag of
           0 => do l <- readIsLet; idx <- getNatural; pure (SLocal l idx)
           1 => [| SRef fromBuf (refName r) |]
           2 => do (x, i) <- readMeta r
                   k <- getNatural
                   cs <- children k []
                   pure (SMeta x i cs)
           3 => [| SBind fromBuf (readSBinder n own) (readChild n own) |]
           4 => [| SApp (readChild n own) (readChild n own) |]
           5 => [| SAs fromBuf (readChild n own) (readChild n own) |]
           6 => [| SDelayed fromBuf (readChild n own) |]
           7 => [| SDelay fromBuf (readChild n own) (readChild n own) |]
           8 => [| SForce fromBuf (readChild n own) |]
           9 => SPrim <$> fromBuf
           10 => pure (SErased Placeholder)
           11 => pure (SErased Impossible)
           12 => (\t => SErased (Dotted t)) <$> readChild n own
           13 => SType <$> refName r
           _ => corrupt "Node"
  where
    children : Nat -> List (Fin n) -> Core (List (Fin n))
    children Z acc = pure (reverse acc)
    children (S k) acc = children k (!(readChild n own) :: acc)

||| Each item of a list with its position.
withIds : Nat -> List a -> List (Nat, a)
withIds i [] = []
withIds i (x :: xs) = (i, x) :: withIds (S i) xs

-- A location's numbers as a row of the columns holds them: its locale's
-- number in the file's table and its positions.
Row : Type
Row = (Nat, Int, Int, Int, Int)

||| A location as a row of the columns holds it: none (a row of zeros), or
||| one past its locale's number in the file's table, and its positions.
rowOf : {auto sp : Ref Spelt Spelling} -> FC -> Core Row
rowOf fc
    = case localeOf fc of
           Nothing => pure (0, 0, 0, 0, 0)
           Just (l, (sl, sc), (el, ec)) => pure (1 + !(numberOfLocale l), sl, sc, el, ec)

||| The rows of a definition's locations, one for each slot, in order:
||| those before `fcs` in `done`.
rowsOf : {auto sp : Ref Spelt Spelling} -> List FC -> (done : SnocList Row) -> Core (List Row)
rowsOf [] done = pure (done <>> [])
rowsOf (fc :: fcs) done = rowsOf fcs (done :< !(rowOf fc))

||| A definition's locations as its arena holds them: each distinct row
||| once, in the order it is first met, and each slot's row by its number
||| among them, in order. Two slots at one location name one row, so the
||| reader makes that location once.
distinctRows : List Row -> (List Row, List Nat)
distinctRows = go SortedMap.empty 0 [<] [<]
  where
    go : SortedMap Row Nat -> (next : Nat) -> (found : SnocList Row) -> (named : SnocList Nat) ->
         List Row -> (List Row, List Nat)
    go seen next found named [] = (found <>> [], named <>> [])
    go seen next found named (r :: rs)
        = case SortedMap.lookup r seen of
               Just i => go seen next found (named :< i) rs
               Nothing => go (SortedMap.insert r next seen) (S next) (found :< r) (named :< next) rs

||| Each row's start line as how far it is from the row's before it, the
||| first's from 0.
startLines : {auto b : Ref Bin Binary} -> Int -> List Row -> Core ()
startLines previous [] = pure ()
startLines previous ((_, sl, _, _, _) :: rows) = do putEitherSign (sl - previous); startLines sl rows

||| A definition's arena, column by column: the nodes, by id, each after
||| the nodes it holds; each node's location slots, then its bound; then a
||| row for each distinct location (`distinctRows`), the locales, the start
||| lines (each from the row's before it), the start columns, the end lines
||| (each from its row's start line) and the end columns; then, for each
||| slot, the number of its location's row. A column of numbers is read as
||| one pass over its bytes (`getNaturals`).
writeArena : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> FrozenTerms -> Core ()
writeArena gam a
    = do putNatural a.nodeCount
         traverse_ (\(i, nd) => writeNode gam i nd) (withIds 0 a.nodes)
         traverse_ putNatural a.sizes
         traverse_ putNatural a.bounds
         (rows, named) <- distinctRows <$> rowsOf a.locations [<]
         putNatural (length rows)
         traverse_ (\(k, _, _, _, _) => putNatural k) rows
         startLines 0 rows
         traverse_ (\(_, _, sc, _, _) => putEitherSign sc) rows
         traverse_ (\(_, sl, _, el, _) => putEitherSign (el - sl)) rows
         traverse_ (\(_, _, _, _, ec) => putEitherSign ec) rows
         putNatural a.locCount
         traverse_ putNatural named

||| A definition's arena, as `writeArena` writes it: its references
||| resolved in the reader's context as its nodes are read, each distinct
||| location made once, and what a read relies on decided once
||| (`arenaOf`).
readArena : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Core Arena
readArena r
    = do n <- getNatural
         nodes <- readCells n (SErased Placeholder) (readNode r n)
         slots <- getNaturals n
         bounds <- getNaturals n
         d <- getNatural
         atLocale <- getNaturals d
         sls <- getRunning d
         scs <- getEitherSigns d
         els <- getFrom sls
         ecs <- getEitherSigns d
         l <- getNatural
         rows <- getNaturals l
         let Just a = arenaOf nodes slots bounds ids.locales atLocale sls scs els ecs rows
           | Nothing => corrupt "Arena"
         pure a

------------------------------------------------------------------------------
-- Terms' places
------------------------------------------------------------------------------

writePos : {auto b : Ref Bin Binary} -> Pos vars -> Core ()
writePos p = do putNatural p.node; putNatural p.slot

||| The root of a term in the arena, at the place a writer wrote, in a
||| scope of `s` variables.
readRoot : {auto b : Ref Bin Binary} -> Arena -> SizeOf vars -> Core (Root vars)
readRoot a s
    = do node <- getNatural
         slot <- getNatural
         let Just r = rootIn a s (MkPos node slot)
           | Nothing => corrupt "Root"
         pure r

writePiPos : {auto b : Ref Bin Binary} -> PiInfo (Pos vars) -> Core ()
writePiPos Implicit = tag 0
writePiPos Explicit = tag 1
writePiPos AutoImplicit = tag 2
writePiPos (DefImplicit t) = do tag 3; writePos t

readPiRoot : {auto b : Ref Bin Binary} -> Arena -> SizeOf vars -> Core (PiInfo (Root vars))
readPiRoot a s
    = case !getTag of
           0 => pure Implicit
           1 => pure Explicit
           2 => pure AutoImplicit
           3 => DefImplicit <$> readRoot a s
           _ => corrupt "PiInfo"

||| A binder of a clause's environment: its kind, its location, its
||| quantity, and the places of its terms.
writeBinderPos : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Binder (Pos vars) -> Core ()
writeBinderPos (Lam fc c p ty) = do tag 0; toBuf fc; toBuf c; writePiPos p; writePos ty
writeBinderPos (Let fc c v ty) = do tag 1; toBuf fc; toBuf c; writePos v; writePos ty
writeBinderPos (Pi fc c p ty) = do tag 2; toBuf fc; toBuf c; writePiPos p; writePos ty
writeBinderPos (PVar fc c p ty) = do tag 3; toBuf fc; toBuf c; writePiPos p; writePos ty
writeBinderPos (PLet fc c v ty) = do tag 4; toBuf fc; toBuf c; writePos v; writePos ty
writeBinderPos (PVTy fc c ty) = do tag 5; toBuf fc; toBuf c; writePos ty

readBinderRoot : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> Arena -> SizeOf vars -> Core (Binder (Root vars))
readBinderRoot a s
    = case !getTag of
           0 => [| Lam fromBuf fromBuf (readPiRoot a s) (readRoot a s) |]
           1 => [| Let fromBuf fromBuf (readRoot a s) (readRoot a s) |]
           2 => [| Pi fromBuf fromBuf (readPiRoot a s) (readRoot a s) |]
           3 => [| PVar fromBuf fromBuf (readPiRoot a s) (readRoot a s) |]
           4 => [| PLet fromBuf fromBuf (readRoot a s) (readRoot a s) |]
           5 => [| PVTy fromBuf fromBuf (readRoot a s) |]
           _ => corrupt "Binder"

||| A clause's environment, each binder's terms in the scope of the binders
||| after it.
writeEnvPos : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Env Pos vars -> Core ()
writeEnvPos [] = pure ()
writeEnvPos (bnd :: env) = do writeBinderPos bnd; writeEnvPos env

readEnvRoot : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> Arena -> (vars : Scope) -> Core (Env Root vars)
readEnvRoot a [] = pure Env.empty
readEnvRoot a (x :: xs)
    = do bnd <- readBinderRoot a (mkSizeOf xs)
         env <- readEnvRoot a xs
         pure (bnd :: env)

------------------------------------------------------------------------------
-- A case tree's and a clause's shape
------------------------------------------------------------------------------

-- A case tree's shape, each term its place: the variable a case splits is
-- its index in the scope, which names it.
mutual
  writeTreePos : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> CaseTree' Pos vars -> Core ()
  writeTreePos gam (Case idx _ scTy alts)
      = do tag 0; putNatural idx; writePos scTy
           putNatural (length alts); writeAltsPos gam alts
  writeTreePos gam (STerm i x) = do tag 1; toBuf i; writePos x
  writeTreePos gam Unmatched = tag 2
  writeTreePos gam Impossible = tag 3

  writeAltsPos : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> List (CaseAlt' Pos vars) -> Core ()
  writeAltsPos gam [] = pure ()
  writeAltsPos gam (alt :: alts) = do writeAltPos gam alt; writeAltsPos gam alts

  writeAltPos : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> CaseAlt' Pos vars -> Core ()
  writeAltPos gam (ConCase x t args sc) = do tag 0; writeFull gam x; toBuf t; toBuf args; writeTreePos gam sc
  writeAltPos gam (DelayCase ty arg sc) = do tag 1; toBuf ty; toBuf arg; writeTreePos gam sc
  writeAltPos gam (ConstCase c sc) = do tag 2; toBuf c; writeTreePos gam sc
  writeAltPos gam (DefaultCase sc) = do tag 3; writeTreePos gam sc

mutual
  total
  readTreeRoot : {vars : _} -> {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Arena ->
                 SizeOf vars -> (n : Nat) -> (0 _ : Accessible LT n) -> Core (CaseTree' Root vars)
  readTreeRoot r a s n (Access rec)
      = do t <- getTag
           Element m lt <- fewer n
           case t of
                0 => do idx <- getNatural
                        scTy <- readRoot a s
                        k <- getNatural
                        alts <- readAltsRoot r a s k [] m (rec m lt)
                        let Just (Element name p) = isVarAt idx vars
                            | Nothing => corrupt "CaseTree"
                        pure (Case {name} idx p scTy alts)
                1 => [| STerm fromBuf (readRoot a s) |]
                2 => pure Unmatched
                3 => pure Impossible
                _ => corrupt "CaseTree"

  total
  readAltsRoot : {vars : _} -> {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Arena ->
                 SizeOf vars -> (count : Nat) -> List (CaseAlt' Root vars) ->
                 (n : Nat) -> (0 _ : Accessible LT n) -> Core (List (CaseAlt' Root vars))
  readAltsRoot r a s Z acc n _ = pure (reverse acc)
  readAltsRoot r a s (S k) acc n acc'
      = do alt <- readAltRoot r a s n acc'
           readAltsRoot r a s k (alt :: acc) n acc'

  total
  readAltRoot : {vars : _} -> {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Arena ->
                SizeOf vars -> (n : Nat) -> (0 _ : Accessible LT n) -> Core (CaseAlt' Root vars)
  readAltRoot r a s n (Access rec)
      = do t <- getTag
           Element m lt <- fewer n
           case t of
                0 => do x <- refName r; tg <- fromBuf; args <- fromBuf
                        sc <- readTreeRoot r a (mkSizeOf args + s) m (rec m lt)
                        pure (ConCase x tg args sc)
                1 => do ty <- fromBuf; arg <- fromBuf
                        sc <- readTreeRoot r a (suc (suc s)) m (rec m lt)
                        pure (DelayCase ty arg sc)
                2 => do c <- fromBuf
                        sc <- readTreeRoot r a s m (rec m lt)
                        pure (ConstCase c sc)
                3 => DefaultCase <$> readTreeRoot r a s m (rec m lt)
                _ => corrupt "CaseAlt"

-- A clause's argument as the case builder read it, its names as a reader
-- resolves them but a variable's (`PLoc`) and an arrow's binder's, and a
-- term it cannot match its place.
mutual
  writePatPos : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> Pat' (Pos []) -> Core ()
  writePatPos gam (PAs fc x p) = do tag 0; toBuf fc; writeFull gam x; writePatPos gam p
  writePatPos gam (PCon fc x t arity ps)
      = do tag 1; toBuf fc; writeFull gam x; toBuf t; toBuf arity; writePatsPos gam ps
  writePatPos gam (PTyCon fc x arity ps)
      = do tag 2; toBuf fc; writeFull gam x; toBuf arity; writePatsPos gam ps
  writePatPos gam (PConst fc c) = do tag 3; toBuf fc; toBuf c
  writePatPos gam (PArrow fc x s t) = do tag 4; toBuf fc; toBuf x; writePatPos gam s; writePatPos gam t
  writePatPos gam (PDelay fc d t p) = do tag 5; toBuf fc; toBuf d; writePatPos gam t; writePatPos gam p
  writePatPos gam (PLoc fc x) = do tag 6; toBuf fc; toBuf x
  writePatPos gam (PUnmatchable fc tm) = do tag 7; toBuf fc; writePos tm
  writePatPos gam (PCount fc m i)
      = do tag 8; toBuf fc; writeFull gam m.maker; writeFull gam m.zero; writeFull gam m.succ; toBuf i

  writePatsPos : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> List (Pat' (Pos [])) -> Core ()
  writePatsPos gam ps = do putNatural (length ps); writeEachPatPos gam ps

  writeEachPatPos : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> List (Pat' (Pos [])) -> Core ()
  writeEachPatPos gam [] = pure ()
  writeEachPatPos gam (p :: ps) = do writePatPos gam p; writeEachPatPos gam ps

mutual
  total
  readPatRoot : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Arena ->
                (n : Nat) -> (0 _ : Accessible LT n) -> Core (Pat' (Root []))
  readPatRoot r a n (Access rec)
      = do t <- getTag
           Element m lt <- fewer n
           case t of
                0 => do fc <- fromBuf; x <- refName r
                        PAs fc x <$> readPatRoot r a m (rec m lt)
                1 => do fc <- fromBuf; x <- refName r; tg <- fromBuf; arity <- fromBuf
                        k <- getNatural
                        PCon fc x tg arity <$> readPatsRoot r a k [] m (rec m lt)
                2 => do fc <- fromBuf; x <- refName r; arity <- fromBuf
                        k <- getNatural
                        PTyCon fc x arity <$> readPatsRoot r a k [] m (rec m lt)
                3 => [| PConst fromBuf fromBuf |]
                4 => do fc <- fromBuf; x <- fromBuf
                        s <- readPatRoot r a m (rec m lt)
                        PArrow fc x s <$> readPatRoot r a m (rec m lt)
                5 => do fc <- fromBuf; d <- fromBuf
                        t <- readPatRoot r a m (rec m lt)
                        PDelay fc d t <$> readPatRoot r a m (rec m lt)
                6 => [| PLoc fromBuf fromBuf |]
                7 => [| PUnmatchable fromBuf (readRoot a zero) |]
                8 => do fc <- fromBuf; mk <- refName r; z <- refName r; s <- refName r
                        PCount fc (MkNaturalMaker mk z s) <$> fromBuf
                _ => corrupt "Pat"

  total
  readPatsRoot : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Arena ->
                 (count : Nat) -> List (Pat' (Root [])) ->
                 (n : Nat) -> (0 _ : Accessible LT n) -> Core (List (Pat' (Root [])))
  readPatsRoot r a Z acc n _ = pure (reverse acc)
  readPatsRoot r a (S k) acc n acc'
      = do p <- readPatRoot r a n acc'
           readPatsRoot r a k (p :: acc) n acc'

||| Each clause's arguments as the case builder read them.
readClausePats : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Arena -> Core (List (List (Pat' (Root []))))
readClausePats r a
    = do k <- getNatural
         clauses k []
  where
    clauses : Nat -> List (List (Pat' (Root []))) -> Core (List (List (Pat' (Root []))))
    clauses Z acc = pure (reverse acc)
    clauses (S j) acc
        = do k <- getNatural
             n <- remaining
             ps <- readPatsRoot r a k [] n (wellFounded n)
             clauses j (ps :: acc)

||| A clause as checked: the names of its environment's variables, the
||| environment, and the places of its two sides.
writeClausePos : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} ->
                 (vs : Scope ** (Env Pos vs, Pos vs, Pos vs)) -> Core ()
writeClausePos (vs ** (env, lhs, rhs)) = do toBuf vs; writeEnvPos env; writePos lhs; writePos rhs

readClauseRoot : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> Arena ->
                 Core (vs : Scope ** (Env Root vs, Root vs, Root vs))
readClauseRoot a
    = do vs <- fromBuf
         env <- readEnvRoot a vs
         let s = mkSizeOf vs
         lhs <- readRoot a s
         rhs <- readRoot a s
         pure (vs ** (env, lhs, rhs))

------------------------------------------------------------------------------
-- A definition's other parts
------------------------------------------------------------------------------

-- Why a definition is not total, and whether it covers, each name as a
-- reader resolves it, each term a missing case is its place.

writePartial : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> PartialReason -> Core ()
writePartial gam NotStrictlyPositive = tag 0
writePartial gam (BadCall xs)
    = do tag 1; putNatural (length xs); traverse_ (writeFull gam) xs
writePartial gam (BadPath xs n)
    = do tag 2; putNatural (length xs); traverse_ (\(fc, x) => do toBuf fc; writeFull gam x) xs
         writeFull gam n
writePartial gam (RecPath xs)
    = do tag 3; putNatural (length xs); traverse_ (\(fc, x) => do toBuf fc; writeFull gam x) xs

||| `k` of what `get` reads, in order.
readList : Nat -> Core a -> Core (List a)
readList k get = go k []
  where
    go : Nat -> List a -> Core (List a)
    go Z acc = pure (reverse acc)
    go (S j) acc = go j (!get :: acc)

||| A list as a writer writes one: its length, then each.
readCounted : {auto b : Ref Bin Binary} -> Core a -> Core (List a)
readCounted get = do k <- getNatural; readList k get

readPartial : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Core PartialReason
readPartial r
    = case !getTag of
           0 => pure NotStrictlyPositive
           1 => BadCall <$> readCounted (refName r)
           2 => do path <- readCounted step
                   BadPath path <$> refName r
           3 => RecPath <$> readCounted step
           _ => corrupt "PartialReason"
  where
    -- A step of a path: where it is, and the definition it calls.
    step : Core (FC, Name)
    step = do fc <- fromBuf
              x <- refName r
              pure (fc, x)

writeTerminating : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> Terminating -> Core ()
writeTerminating gam Unchecked = tag 0
writeTerminating gam IsTerminating = tag 1
writeTerminating gam (NotTerminating p) = do tag 2; writePartial gam p

readTerminating : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Core Terminating
readTerminating r
    = case !getTag of
           0 => pure Unchecked
           1 => pure IsTerminating
           2 => NotTerminating <$> readPartial r
           _ => corrupt "Terminating"

-- A verdict of coverage with each missing case's term frozen.
data CoveringAt = IsCoveringAt | MissingCasesAt (List (Pos [])) | NonCoveringCallAt (List Name)

frozenCovering : Covering -> Freeze CoveringAt
frozenCovering IsCovering = pure IsCoveringAt
frozenCovering (MissingCases ts) = MissingCasesAt <$> traverse freeze ts
frozenCovering (NonCoveringCall ns) = pure (NonCoveringCallAt ns)

writeCovering : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> CoveringAt -> Core ()
writeCovering gam IsCoveringAt = tag 0
writeCovering gam (MissingCasesAt ts) = do tag 1; putNatural (length ts); traverse_ writePos ts
writeCovering gam (NonCoveringCallAt ns) = do tag 2; putNatural (length ns); traverse_ (writeFull gam) ns

readCovering : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Arena -> Core Covering
readCovering r a
    = case !getTag of
           0 => pure IsCovering
           1 => MissingCases <$> readCounted (Stored.decode zero <$> readRoot a zero)
           2 => NonCoveringCall <$> readCounted (refName r)
           _ => corrupt "Covering"

-- A natural operation's constructors, by the names a reader resolves them
-- to, as the terms that build them name them.

writeFlag : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> DefFlag -> Core ()
writeFlag gam Inline = tag 2
writeFlag gam NoInline = tag 13
writeFlag gam Deprecate = tag 15
writeFlag gam Invertible = tag 3
writeFlag gam Overloadable = tag 4
writeFlag gam TCInline = tag 5
writeFlag gam (SetTotal x) = do tag 6; toBuf x
writeFlag gam BlockedHint = tag 7
writeFlag gam AllGuarded = tag 10
writeFlag gam (ConType ci) = do tag 11; toBuf ci
writeFlag gam (NaturalPrimitive (x ** c))
    = do tag 12; toBuf x
         ignore (traverseConstructors Core.pure Core.(<*>) (\n => Core.map (const n) (writeFull gam n)) c)

readFlag : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Core DefFlag
readFlag r
    = case !getTag of
           2 => pure Inline
           3 => pure Invertible
           4 => pure Overloadable
           5 => pure TCInline
           6 => SetTotal <$> fromBuf
           7 => pure BlockedHint
           10 => pure AllGuarded
           11 => ConType <$> fromBuf
           -- The constructors are read in the order they were written, into
           -- the shape the operation's value has.
           12 => do x <- fromBuf
                    c <- traverseConstructors Core.pure Core.(<*>) (const (refName r))
                                              (writtenConstructors (operationValued x))
                    pure (NaturalPrimitive (x ** c))
           13 => pure NoInline
           15 => pure Deprecate
           _ => corrupt "DefFlag"

-- A call the termination check found, the function called as a reader
-- resolves it.

writeCall : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> SCCall -> Core ()
writeCall gam c = do writeFull gam (fnCall c); toBuf (fnArgs c); toBuf (fnLoc c)

readCall : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Core SCCall
readCall r = [| MkSCCall (refName r) fromBuf fromBuf |]

------------------------------------------------------------------------------
-- A definition
------------------------------------------------------------------------------

frozenEnv : Env Term vs -> Freeze (Env Pos vs)
frozenEnv [] = pure Env.empty
frozenEnv (bnd :: env)
    = do bnd' <- traverse freeze bnd
         env' <- frozenEnv env
         pure (bnd' :: env')

frozenClause : (vs : Scope ** (Env Term vs, Term vs, Term vs)) -> Freeze (vs : Scope ** (Env Pos vs, Pos vs, Pos vs))
frozenClause (vs ** (env, lhs, rhs)) = do env' <- frozenEnv env; lhs' <- freeze lhs; rhs' <- freeze rhs
                                          pure (vs ** (env', lhs', rhs'))

||| A definition, written: its terms frozen into the definition's arena (a
||| pattern-matching definition's case tree, clause patterns and clauses,
||| read from what it holds, live or stored; a guess's term), and what
||| writes it once the arena is written, each term its place there.
frozenDefinition : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} ->
                   Context -> Def -> Core (Freeze (Core ()))
frozenDefinition gam (PMDef pi args body)
    = do ct <- treeOf body
         ps <- clausePatsOf body
         cs <- clausesOf body
         pure $ do ct' <- traverseTree (\_, t => freeze t) (mkSizeOf args) ct
                   ps' <- traverse (traversePats freeze) ps
                   cs' <- traverse frozenClause cs
                   pure $ do tag 1; toBuf pi; toBuf args
                             writeTreePos gam ct'
                             putNatural (length ps'); traverse_ (writePatsPos gam) ps'
                             putNatural (length cs'); traverse_ writeClausePos cs'
frozenDefinition gam (Guess tm envb cs)
    = pure ((\t => do tag 8; writePos t; toBuf envb; toBuf cs) <$> freeze tm)
frozenDefinition gam None = pure (pure (tag 0))
frozenDefinition gam (ExternDef a) = pure (pure (do tag 2; toBuf a))
frozenDefinition gam (ForeignDef a cs) = pure (pure (do tag 3; toBuf a; toBuf cs))
frozenDefinition gam (Builtin {arity} a) = pure (pure (do tag 12; toBuf arity; toBuf a))
frozenDefinition gam (DCon t arity nt) = pure (pure (do tag 4; toBuf t; toBuf arity; toBuf nt))
-- A type's constructors are kept by their full names, which is how a
-- reader holds them: only the types it is mutual with are resolved.
frozenDefinition gam (TCon arity parampos detpos u ms datacons dets)
    = do datacons' <- traverseOpt (Core.traverse (full gam)) datacons
         pure $ pure $ do tag 5; toBuf arity; toBuf parampos; toBuf detpos; toBuf u
                          putNatural (length ms); traverse_ (writeFull gam) ms
                          toBuf datacons'
                          toBuf dets
frozenDefinition gam (Hole locs p) = pure (pure (do tag 6; toBuf locs; toBuf (implbind p)))
frozenDefinition gam (BySearch c n) = pure (pure (do tag 7; toBuf c; writeFull gam n))
frozenDefinition gam ImpBind = pure (pure (tag 9))
frozenDefinition gam Context.Delayed = pure (pure (tag 10))
frozenDefinition gam (UniverseLevel i) = pure (pure (do tag 11; toBuf i))

readDefinition : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Arena -> Core Def
readDefinition r a
    = case !getTag of
           0 => pure None
           1 => do pi <- fromBuf
                   args <- fromBuf
                   n <- remaining
                   ct <- readTreeRoot r a (mkSizeOf args) n (wellFounded n)
                   ps <- readClausePats r a
                   cs <- readCounted (readClauseRoot a)
                   slots <- coreLift (newIORef Nothing)
                   pure (PMDef pi args (StoredBody (MkStoredTree ct slots) ps cs))
           2 => ExternDef <$> fromBuf
           3 => [| ForeignDef fromBuf fromBuf |]
           4 => [| DCon fromBuf fromBuf fromBuf |]
           5 => [| TCon fromBuf fromBuf fromBuf fromBuf (readCounted (refName r)) fromBuf fromBuf |]
           6 => do l <- fromBuf
                   p <- fromBuf
                   pure (Hole l (holeInit p))
           7 => [| BySearch fromBuf (refName r) |]
           8 => do tm <- Stored.decode zero <$> readRoot a zero
                   [| Guess (pure tm) fromBuf fromBuf |]
           9 => pure ImpBind
           10 => pure Context.Delayed
           11 => UniverseLevel <$> fromBuf
           12 => do arity <- fromBuf
                    op <- fromBuf {a = PrimFn arity}
                    pure (Builtin op)
           _ => corrupt "Def"

-- A definition's type, its definition's terms, and its totality's, frozen
-- into one arena: the type a reader reads for a name only a machine made
-- (`isUserName`), which keeps no type, stands for nothing, where the
-- definition is.
frozenGlobal : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} ->
               Context -> GlobalDef -> Core (FrozenTerms, (Pos [], Core (), CoveringAt))
frozenGlobal gam gdef
    = do let user = isUserName (fullname gdef)
         let ty = if user then gdef.type else Erased (location gdef) Placeholder
         defAt <- frozenDefinition gam (definition gdef)
         let cov = if user then (totality gdef).isCovering else IsCovering
         pure (frozenArena (do tyAt <- freeze ty
                               d <- defAt
                               c <- frozenCovering cov
                               pure (tyAt, d, c)))

||| What a definition belongs to (`Belonging`), as its file holds it: the
||| definition a block belongs to is a reference, written by its full name
||| (`writeFull`) and read as the reader's context resolves it (`refName`).
writeBelonging : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> Belonging -> Core ()
writeBelonging gam OwnDefinition = tag 0
writeBelonging gam (BlockOf owner) = do tag 1; writeFull gam owner

readBelonging : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Core Belonging
readBelonging r
    = case !getTag of
           0 => pure OwnDefinition
           1 => BlockOf <$> refName r
           _ => corrupt "Belonging"

||| A definition as its module's file holds it: its location, quantity and
||| full name; its arena, then the place of its type there; the names it
||| refers to; its definition; and, for a name a user wrote, the rest of
||| what a reader reads of it. Each term is frozen here, where the
||| definition is written, and only here.
export
writeGlobal : {auto b : Ref Bin Binary} -> {auto sp : Ref Spelt Spelling} -> Context -> GlobalDef -> Core ()
writeGlobal gam gdef
    = do (arena, (tyAt, writeDef, covAt)) <- frozenGlobal gam gdef
         toBuf (location gdef)
         toBuf (multiplicity gdef)
         toBuf (fullname gdef)
         writeArena gam arena
         writePos tyAt
         case refersToM gdef of
              Nothing => tag 0
              Just refs => do tag 1
                              let rs = NameMap.toList refs
                              putNatural (length rs)
                              traverse_ (\(n, v) => do writeFull gam n; toBuf v) rs
         writeDef
         when (isUserName (fullname gdef)) $
            do toBuf (eraseArgs gdef)
               toBuf (safeErase gdef)
               toBuf (specArgs gdef)
               toBuf (inferrable gdef)
               toBuf (localVars gdef)
               toBuf (visibility gdef)
               writeTerminating gam (totality gdef).isTerminating
               writeCovering gam covAt
               toBuf (isEscapeHatch gdef)
               putNatural (length (flags gdef)); traverse_ (writeFlag gam) (flags gdef)
               toBuf (invertible gdef)
               toBuf (noCycles gdef)
               putNatural (length (sizeChange gdef)); traverse_ (writeCall gam) (sizeChange gdef)
               writeBelonging gam (belongsTo gdef)

||| A definition as `writeGlobal` writes it, stored as the file holds it:
||| its arena read once, its references resolved in the reader's context as
||| they are read, its type decoded here, once, since nearly every lookup
||| reads it, and every other term a root of the arena, decoded where it is
||| read.
readGlobal : {auto b : Ref Bin Binary} -> {auto ids : FileTables} -> ReadIn -> Core GlobalDef
readGlobal r
    = do loc <- fromBuf
         mul <- fromBuf
         name <- fromBuf
         a <- readArena r
         ty <- Stored.decode zero <$> readRoot a zero
         update Tally @{r.inContext.workDone} { typeDecodes $= S }
         refs <- case !getTag of
                      0 => pure Nothing
                      1 => Just <$> refsOf !getNatural empty
                      _ => corrupt "refersTo"
         def <- readDefinition r a
         if isUserName name
            then do eargs <- fromBuf
                    seargs <- fromBuf
                    specargs <- fromBuf
                    iargs <- fromBuf
                    vars <- fromBuf
                    vis <- fromBuf
                    term <- readTerminating r
                    cov <- readCovering r a
                    hatch <- fromBuf
                    fl <- readCounted (readFlag r)
                    inv <- fromBuf
                    c <- fromBuf
                    sc <- readCounted (readCall r)
                    owner <- readBelonging r
                    pure (MkGlobalDef loc name ty eargs seargs specargs iargs
                                      mul vars vis (MkTotality term cov) hatch fl refs inv c True def sc owner)
            else pure (MkGlobalDef loc name ty NatSet.empty NatSet.empty NatSet.empty NatSet.empty
                                   mul Scope.empty (specified Public) unchecked False [] refs
                                   False False True def [] OwnDefinition)
  where
    -- Each name and whether it is referred to, inserted in the order the
    -- writer wrote them: a later one replaces an earlier one that resolves
    -- to the same entry.
    refsOf : Nat -> NameMap Bool -> Core (NameMap Bool)
    refsOf Z m = pure m
    refsOf (S k) m
        = do n <- refName r
             v <- fromBuf
             refsOf k (insert n v m)

-- A definition is read from its bytes in its file, with the file's tables,
-- and stored as `readGlobal` reads it. Reading resolves names and looks up
-- no definition, so nothing else is decoded, or written into the table,
-- meanwhile.
Core.Context.decode gam kept (Coded m _ tables bin)
    = do b <- newRef Bin bin
         names <- namesOfFile gam m tables
         def <- readGlobal {ids = tables} (MkReadIn gam names)
         case kept of
              KeepsDecodedAt idx => setEntry gam idx (Decoded def)
              KeepsCoded => pure ()
         pure def
Core.Context.decode gam kept (Decoded def) = pure def
