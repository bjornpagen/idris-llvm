-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.TTC

import Core.Binary.Prims
import Core.Case.CaseTree
import Core.CompileExpr
import Core.Context
import Core.Env
import Core.Options
import Core.TT.Stored
import Idris.Syntax.Pragmas
import Parser.Lexer.Pragma

import Data.Buffer

import Data.DPair
import Data.Fin
import Data.IOArray
import Data.List1
import Data.Nat
import Data.SortedMap
import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.SparseMatrix
import Libraries.Data.WithDefault


import Array

%default total

||| Decode a single-byte tag from an ordered constructor table.
export
getEnum : {auto b : BinCursor} -> String -> List a -> Core a
getEnum ty xs = maybe (corrupt ty) pure (elemAt (cast !getTag) xs)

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
  fromBuf = getEnum "VirtualIdent" [Interactive]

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
           Just l => pure (index1 ids.locales l)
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

-- Decoding a value that holds values of its own type descends structurally
-- on an upper bound on the bytes left to read (read once at the root from
-- `remaining`). Every call begins with `getTag`, consuming at least one byte
-- (or failing with `EndOfBuffer`), so `n` is always `S m` on valid input and
-- strictly decreases without re-reading the cursor or allocating a `Subset`.

||| A name of a file's table, whole: a namespace's, a pattern variable's, a
||| display name's or a nested name holds a name.
total
decodeName : {auto b : BinCursor} -> {auto ids : FileTables} -> (n : Nat) -> Core Name
decodeName n
    = do t <- getTag
         case n of
              Z => corrupt "TTC: a part that reads nothing"
              S m => case t of
                   0 => do xs <- fromBuf
                           x <- decodeName m
                           pure (NS xs x)
                   1 => do x <- fromBuf
                           pure (UN $ Basic x)
                   2 => do x <- fromBuf
                           y <- fromBuf
                           pure (MN x y)
                   3 => do x <- decodeName m
                           y <- fromBuf
                           pure (PV x y)
                   4 => do x <- fromBuf
                           y <- decodeName m
                           pure (DN x y)
                   5 => do x <- fromBuf
                           pure (UN $ Field x)
                   6 => do x <- fromBuf
                           y <- decodeName m
                           pure (Nested x y)
                   7 => do x <- decodeName m
                           y <- fromBuf
                           pure (CaseBlock x y)
                   8 => do x <- decodeName m
                           y <- fromBuf
                           pure (WithBlock x y)
                   9 => pure (UN Underscore)
                   _ => corrupt "Name"

||| A name of a file's table written whole, as `decodeName` reads it, each
||| identifier its number. A resolved name is no full name, and a file holds
||| none.
total
encodeName : {auto b : BinCursor} -> {auto sp : Spelling} -> Name -> Core ()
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
nameNumber : {auto b : BinCursor} -> {auto ids : FileTables} -> Core (Fin ids.nameCount)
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

||| Resolve each occurrence to its shared location while reading the column.
||| A missing or out-of-range number refuses the entire column before use.
readLocations : {auto b : BinCursor} -> (n, d : Nat) -> Vector (S d) FC -> Core (Vector n FC)
readLocations {b} n d rows
    = do buffer <- coreLift (readIORef b.bufRef)
         end <- coreLift (readIORef b.usedRef)
         ok <- coreLift (newIORef True)
         col <- coreLift (tabulateIO [<n] (\_ => cell buffer end ok))
         True <- coreLift (readIORef ok)
           | False => corrupt "column"
         pure col
  where
    cell : Buffer -> Int -> IORef Bool -> IO FC
    cell buffer end ok = fromPrim $ \w =>
      let MkIORes pos w1 = toPrim (readIORef b.locRef) w
          MkIORes read w2 = readNatural buffer pos end w1 in
      case read of
        NumberAt next k => case checkIndex (S d) (cast k) of
          Just i => let MkIORes () w3 = toPrim (writeIORef b.locRef next) w2 in MkIORes (index1 rows i) w3
          Nothing => let MkIORes () w3 = toPrim (writeIORef ok False) w2 in MkIORes EmptyFC w3
        BadNumber _ _ => let MkIORes () w3 = toPrim (writeIORef ok False) w2 in MkIORes EmptyFC w3

||| A column of `n` cells read in order by `get`, into an array made as they
||| are read. A cell `get` cannot read (a file this compiler did not write)
||| stands as `none` until the column is refused, once it is read.
readCells : (n : Nat) -> (none : a) -> Core a -> Core (Vector n a)
readCells n none get
    = do failed <- coreLift (newIORef Nothing)
         cells <- coreLift (tabulateIO [<n] (\_ => coreRun get (refused failed) pure))
         Nothing <- coreLift (readIORef failed)
           | Just err => throw err
         pure cells
  where
    refused : IORef (Maybe Error) -> Error -> IO a
    refused failed err = do modifyIORef failed (<|> Just err); pure none

||| A file's tables of names and locales as its writer numbered them, in
||| number order: each name whole, then each locale. Writing them numbers
||| the identifiers they hold, so they are written before the table of
||| identifiers is.
export
putTables : {auto b : BinCursor} -> (sp : Spelling) -> Core ()
putTables sp
    = do putNatural !(spelledNameCount sp)
         forEachSpelledName sp encodeName
         putNatural !(spelledLocaleCount sp)
         forEachSpelledLocale sp toBuf

||| A file's tables, read once with its identifiers: its names, each whole,
||| and its locales.
export
getTables : {auto b : BinCursor} -> Spellings -> Core FileTables
getTables spellings
    = do let ids : FileTables = { identifiers := spellings } noFileTables
         k <- getNatural
         fits "names" k
         names <- readCells k (UN Underscore) (do n <- remaining; decodeName n)
         l <- getNatural
         fits "locales" l
         locales <- readCells l (VirtualIn (Virtual Interactive)) fromBuf
         pure (MkFileTables spellings k names l locales)

export
TTC RigCount where
  toBuf Rig0 = tag 0
  toBuf Rig1 = tag 1
  toBuf RigW = tag 2
  fromBuf = getEnum "RigCount" [erased, linear, top]

||| An argument's kind, its default as `put` writes it.
putPi : {auto b : BinCursor} -> (put : t -> Core ()) -> PiInfo t -> Core ()
putPi put Implicit = tag 0
putPi put Explicit = tag 1
putPi put AutoImplicit = tag 2
putPi put (DefImplicit r) = do tag 3; put r

||| An argument's kind, its default as `get` reads it.
getPi : {auto b : BinCursor} -> (get : Core t) -> Core (PiInfo t)
getPi get
    = case !getTag of
           0 => pure Implicit
           1 => pure Explicit
           2 => pure AutoImplicit
           3 => DefImplicit <$> get
           _ => corrupt "PiInfo"

export
TTC t => TTC (PiInfo t) where
  toBuf = putPi toBuf
  fromBuf = getPi fromBuf

export
TTC t => TTC (PiBindData t) where
  toBuf (MkPiBindData info ty)
    = do toBuf info
         toBuf ty
  fromBuf = [| MkPiBindData fromBuf fromBuf |]

-- A payload with metadata is written as its fields, each after a 1, in
-- order, then a 0, then the payload. Each combination of metadata writes
-- its own fields, at the types its record gives them.

export
metaField : TTC a => BinCursor => Spelling => a -> Core ()
metaField x = do tag 1; toBuf x

export
lastMetaField : TTC a => BinCursor => Spelling => a -> Core ()
lastMetaField x = do metaField x; tag 0

export
readMetaField : TTC a => BinCursor => {auto ids : FileTables} -> Core a
readMetaField
    = case !getTag of
           1 => fromBuf
           _ => corrupt "Record"

export
readLastMetaField : TTC a => BinCursor => {auto ids : FileTables} -> Core a
readLastMetaField
    = do x <- readMetaField
         case !getTag of
              0 => pure x
              _ => corrupt "Record"

export
TTC a => TTC (WithFC a) where
  toBuf (MkFCVal fc x) = do lastMetaField fc; toBuf x
  fromBuf = [| MkFCVal readLastMetaField fromBuf |]

export
TTC a => TTC (WithDocFC a) where
  toBuf (MkWithDocFC doc fc x) = do toBuf doc; toBuf fc; toBuf x
  fromBuf = [| MkWithDocFC fromBuf fromBuf fromBuf |]

export
TTC a => TTC (WithName a) where
  toBuf (MkWithName n x) = do lastMetaField n; toBuf x
  fromBuf = [| MkWithName readLastMetaField fromBuf |]

export
TTC a => TTC (WithFCTyName a) where
  toBuf (MkWithFCTyName fc n x) = do metaField fc; lastMetaField n; toBuf x
  fromBuf = [| MkWithFCTyName readMetaField readLastMetaField fromBuf |]

export
TTC a => TTC (WithRigName a) where
  toBuf (MkWithRigName rig n x) = do metaField rig; lastMetaField n; toBuf x
  fromBuf = [| MkWithRigName readMetaField readLastMetaField fromBuf |]

export
TTC a => TTC (WithFCRigName a) where
  toBuf (MkWithFCRigName fc rig n x)
    = do metaField fc; metaField rig; lastMetaField n; toBuf x
  fromBuf = [| MkWithFCRigName readMetaField readMetaField readLastMetaField fromBuf |]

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
  fromBuf = getEnum "PrimType"
    [ IntType, Int8Type, Int16Type, Int32Type, Int64Type, IntegerType
    , Bits8Type, Bits16Type, Bits32Type, Bits64Type, StringType, CharType, DoubleType, WorldType
    ]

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
             0  => I <$> fromBuf
             1  => I8 <$> fromBuf
             2  => I16 <$> fromBuf
             3  => I32 <$> fromBuf
             4  => I64 <$> fromBuf
             5  => BI <$> fromBuf
             6  => B8 <$> fromBuf
             7  => B16 <$> fromBuf
             8  => B32 <$> fromBuf
             9  => B64 <$> fromBuf
             10 => Str <$> fromBuf
             11 => Ch <$> fromBuf
             12 => Db <$> fromBuf
             13 => PrT <$> fromBuf
             14 => pure WorldVal
             _ => corrupt "Constant"

export
TTC LazyReason where
  toBuf LInf = tag 0
  toBuf LLazy = tag 1
  toBuf LUnknown = tag 2
  fromBuf = getEnum "LazyReason" [LInf, LLazy, LUnknown]

export
TTC DelayOrigin where
  toBuf InSource = tag 0
  toBuf ByElaborator = tag 1
  fromBuf = getEnum "DelayOrigin" [InSource, ByElaborator]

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
  fromBuf = getEnum "Fixity" [InfixL, InfixR, Infix, Prefix]

export
TTC LangExt where
  toBuf ElabReflection = tag 0
  fromBuf = getEnum "LangExt" [ElabReflection]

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
             2 => [| DataCon fromBuf fromBuf |]
             3 => TyCon <$> fromBuf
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
  fromBuf = getEnum "UseSide" [UseLeft, UseRight]

TTC RefUse where
  toBuf LeafUse = tag 0
  toBuf AssertedUse = tag 1
  toBuf PatternOnly = tag 2
  toBuf BothUses = tag 3
  fromBuf = getEnum "RefUse" [LeafUse, AssertedUse, PatternOnly, BothUses]

export
TTC Visibility where
  toBuf Private = tag 0
  toBuf Export = tag 1
  toBuf Public = tag 2
  fromBuf = getEnum "Visibility" [Private, Export, Public]

export
TTC ConInfo where
  toBuf ZERO = tag 0
  toBuf SUCC = tag 1
  fromBuf = getEnum "ConInfo" [ZERO, SUCC]

export
TTC PairNames where
  toBuf l
      = do toBuf (pairType l)
           toBuf (fstName l)
           toBuf (sndName l)
  fromBuf = [| MkPairNs fromBuf fromBuf fromBuf |]

export
TTC RewriteNames where
  toBuf l
      = do toBuf (equalType l)
           toBuf (rewriteName l)
  fromBuf = [| MkRewriteNs fromBuf fromBuf |]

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
  fromBuf = [| MkPrimNs fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf |]

export
TTC HoleInfo where
  toBuf NotHole = tag 0
  toBuf (SolvedHole n) = do tag 1; toBuf n
  toBuf SolvedSearch = tag 2

  fromBuf
      = case !getTag of
             0 => pure NotHole
             1 => SolvedHole <$> fromBuf
             2 => pure SolvedSearch
             _ => corrupt "HoleInfo"

export
TTC PMDefInfo where
  toBuf l
      = do toBuf (holeInfo l)
           toBuf (alwaysReduce l)
  fromBuf = [| MkPMDefInfo fromBuf fromBuf |]

export
TTC TypeFlags where
  toBuf l
      = do toBuf (uniqueAuto l)
           toBuf (external l)
  fromBuf = [| MkTypeFlags fromBuf fromBuf |]


export
TTC TotalReq where
  toBuf Total = tag 0
  toBuf CoveringOnly = tag 1
  toBuf PartialOK = tag 2
  fromBuf = getEnum "TotalReq" [Total, CoveringOnly, PartialOK]

export
TTC a => TTC (WithNameRigTot a) where
  toBuf (MkWithNameRigTot n rig treq x)
    = do metaField n; metaField rig; lastMetaField treq; toBuf x
  fromBuf = [| MkWithNameRigTot readMetaField readMetaField readLastMetaField fromBuf |]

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
  fromBuf = getEnum "NaturalOperation"
    [ OfInteger, ToInteger, Plus, Mult, Minus, Power, Equal
    , Compare, AtMost, AtLeast, Below, Above, Quotient, Remainder
    ]

export
TTC SizeChange where
  toBuf Smaller = tag 0
  toBuf Same = tag 1
  toBuf Unknown = tag 2
  fromBuf = getEnum "SizeChange" [Smaller, Same, Unknown]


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
writeFull : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> Name -> Core ()
writeFull gam (Resolved i) = putNatural !(numberOfEntry i (full gam (Resolved i)))
writeFull gam n = toBuf n

||| What a reader reads a definition with: the context, and its names of
||| the file the definition is read from (`namesOfFile`).
record ReadIn where
  constructor MkReadIn
  inContext : Context
  resolving : IOArray Name

||| Whether a definition is decoded into a mutable session context (with
||| session-local `Resolved` slots and lazy `StoredTree` `IORef`s) or into a
||| pure, immutable `CheckedWorld` (full names only, `FrozenBody`).
data ReadMode
  = ReadInContext ReadIn
  | ReadFrozen TimeTracer

||| A name a writer wrote by `writeFull`, as the reader resolves it.
refName : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Core Name
refName (ReadInContext r) = resolvedName r.inContext r.resolving ids !nameNumber
refName (ReadFrozen _) = tableName ids <$> nameNumber

||| A held metavariable must still denote the same declaration. A name
||| alone cannot repair a lost or reused position in a substitution.
metaName : Context -> Name -> Maybe Int -> Core Name
metaName _ x Nothing = pure x
metaName gam x (Just i) = do
  Just binding <- lookupBinding (Resolved i) gam | Nothing => throw (InternalError "missing metavariable entry")
  let name = (either id (snd . fileEntry) binding).fullname
  unless (x == name) (throw (InternalError "metavariable identity changed"))
  pure name

||| A metavariable's name and entry as a reader reads them: the name the
||| file holds, and the entry the context resolves it to, or none, where a
||| decode refers to it by that name (`Core.TT.Stored`).
readMeta : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Core (Name, Maybe Int)
readMeta (ReadFrozen _) = do
  k <- nameNumber
  pure (tableName ids k, Nothing)
readMeta (ReadInContext r)
    = do k <- nameNumber
         let x = tableName ids k
         case !(resolvedName r.inContext r.resolving ids k) of
              Resolved i => pure (x, Just i)
              _ => pure (x, Nothing)

------------------------------------------------------------------------------
-- The arena's columns
------------------------------------------------------------------------------

writeIsLet : {auto b : BinCursor} -> Maybe Bool -> Core ()
writeIsLet Nothing = tag 0
writeIsLet (Just False) = tag 1
writeIsLet (Just True) = tag 2

readIsLet : {auto b : BinCursor} -> Core (Maybe Bool)
readIsLet = getEnum "Local" [Nothing, Just False, Just True]

||| A node's child, written as how many ids before the node's own it is.
writeChild : {auto b : BinCursor} -> (own : Nat) -> Nat -> Core ()
writeChild own c = putNatural (minus own c)

||| A node's child, read as `writeChild` writes it: one of the nodes linked
||| before it, so a number that names no node, or none before it, is refused.
readChild : {auto b : BinCursor} -> IOArray Linked -> (own : Int) -> Core Linked
readChild made own
    = do Just c <- coreLift (readArray made (own - cast !getNatural))
           | Nothing => corrupt "Node"
         pure c

writeSBinder : {auto b : BinCursor} -> {auto sp : Spelling} -> (own : Nat) -> SBinderOf Nat -> Core ()
writeSBinder own (BLam c p ty) = do tag 0; toBuf c; putPi (writeChild own) p; writeChild own ty
writeSBinder own (BLet c v ty) = do tag 1; toBuf c; writeChild own v; writeChild own ty
writeSBinder own (BPi c p ty) = do tag 2; toBuf c; putPi (writeChild own) p; writeChild own ty
writeSBinder own (BPVar c p ty) = do tag 3; toBuf c; putPi (writeChild own) p; writeChild own ty
writeSBinder own (BPLet c v ty) = do tag 4; toBuf c; writeChild own v; writeChild own ty
writeSBinder own (BPVTy c ty) = do tag 5; toBuf c; writeChild own ty

readSBinder : {auto b : BinCursor} -> {auto ids : FileTables} -> Core Linked -> Core (SBinderOf Linked)
readSBinder child
    = case !getTag of
           0 => [| BLam fromBuf (getPi child) child |]
           1 => [| BLet fromBuf child child |]
           2 => [| BPi fromBuf (getPi child) child |]
           3 => [| BPVar fromBuf (getPi child) child |]
           4 => [| BPLet fromBuf child child |]
           5 => [| BPVTy fromBuf child |]
           _ => corrupt "Binder"

||| A list as a writer writes one: its length, then each.
readCounted : {auto b : BinCursor} -> Core a -> Core (List a)
readCounted get
    = do n <- getNatural
         fits "List" n
         go n []
  where
    go : Nat -> List a -> Core (List a)
    go Z acc = pure (reverse acc)
    go (S j) acc = go j (!get :: acc)

||| A node of the arena at id `own`, its children before it: a reference
||| and a universe's name as the reader resolves them, a metavariable's as
||| `metaName` writes it, a binder's as it is.
writeNode : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> (own : Nat) ->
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

readNode : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Core Linked -> Core (NodeOf Linked)
readNode r child
    = case !getTag of
           0 => do l <- readIsLet; idx <- getNatural; pure (SLocal l idx)
           1 => [| SRef fromBuf (refName r) |]
           2 => do (x, i) <- readMeta r
                   SMeta x i <$> readCounted child
           3 => [| SBind fromBuf (readSBinder child) child |]
           4 => [| SApp child child |]
           5 => [| SAs fromBuf child child |]
           6 => [| SDelayed fromBuf child |]
           7 => [| SDelay fromBuf child child |]
           8 => [| SForce fromBuf child |]
           9 => SPrim <$> fromBuf
           10 => pure (SErased Placeholder)
           11 => pure (SErased Impossible)
           12 => (\t => SErased (Dotted t)) <$> child
           13 => SType <$> refName r
           _ => corrupt "Node"

writeNodes : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> Nat -> List (NodeOf Nat) -> Core ()
writeNodes _ _ [] = pure ()
writeNodes gam i (nd :: nds) = do writeNode gam i nd; writeNodes gam (S i) nds

||| A location's locale, by its number in the file's table, and its
||| positions: two locations of a file are one where these are.
Row : Type
Row = Maybe (Nat, FilePos, FilePos)

rowOf : {auto sp : Spelling} -> FC -> Core Row
rowOf fc = traverseOpt (\(l, s, e) => pure (!(numberOfLocale l), s, e)) (localeOf fc)

||| A definition's locations as its arena holds them: each distinct one
||| once, in the order it is first met, and each slot's by its number
||| among them, in order, so the reader makes a location once. A slot at the
||| location of the one before is of its row, which is not looked up again.
distinctLocations : {auto sp : Spelling} -> List FC -> Core (List FC, List Nat)
distinctLocations [] = pure ([], [])
distinctLocations (fc :: fcs) = go (SortedMap.singleton !(rowOf fc) 0) 1 [<fc] [<0] fc 0 fcs
  where
    go : SortedMap Row Nat -> Nat -> SnocList FC -> SnocList Nat -> FC -> Nat -> List FC -> Core (List FC, List Nat)
    go _ _ found named _ _ [] = pure (found <>> [], named <>> [])
    go seen next found named before row (fc :: fcs)
        = if fc == before then go seen next found (named :< row) before row fcs else do
             r <- rowOf fc
             case SortedMap.lookup r seen of
                  Just i => go seen next found (named :< i) fc i fcs
                  Nothing => go (SortedMap.insert r next seen) (S next) (found :< fc) (named :< next) fc next fcs

||| A definition's arena: how many nodes it has and how many location slots;
||| the nodes, by id, each after the nodes it holds; each distinct location
||| once (`distinctLocations`); then, for each slot, the number of its
||| location, a column read as one pass over its bytes (`readLocations`).
export
writeArena : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> FrozenTerms -> Core ()
writeArena gam a
    = do putNatural a.nodeCount
         putNatural a.locCount
         writeNodes gam 0 a.nodes
         (rows, named) <- distinctLocations a.locations
         putNatural (length rows)
         traverse_ toBuf rows
         putNaturals named

||| A definition's nodes, by id, each linked to its children, and its
||| locations, while its roots are read.
record Arena where
  constructor MkArena
  linked : IOArray Linked
  places : Places

-- The nodes from id `own` up, each linked to its children as it is read.
readNodes : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> IOArray Linked ->
            (locCount, left : Nat) -> (own : Int) -> Core ()
readNodes r made locCount Z own = pure ()
readNodes r made locCount (S left) own
    = do let Just node = link locCount !(readNode r (readChild made own))
           | Nothing => corrupt "Arena"
         _ <- coreLift (writeArray made own node)
         readNodes r made locCount left (own + 1)

||| A definition's arena, as `writeArena` writes it: its references
||| resolved in the reader's context and each node linked to its children as
||| its nodes are read, and each distinct location made once.
readArena : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Core Arena
readArena r
    = do n <- getNatural
         fits "Arena" n
         l <- getNatural
         fits "Arena" l
         made <- coreLift (newArray (cast n))
         readNodes r made l n 0
         S d <- getNatural
           | Z => corrupt "Arena"
         fits "Arena" (S d)
         locations <- readCells (S d) EmptyFC fromBuf
         MkArena made . MkPlaces l <$> readLocations l d locations

------------------------------------------------------------------------------
-- Terms' places
------------------------------------------------------------------------------

export
writePos : {auto b : BinCursor} -> Pos vars -> Core ()
writePos p = do putNatural p.node; putNatural p.slot

||| The root of a term in the arena, at the place a writer wrote, in a
||| scope of `s` variables.
readRoot : {auto b : BinCursor} -> Arena -> SizeOf vars -> Core (Root vars)
readRoot a s
    = do node <- getNatural
         slot <- getNatural
         Just c <- coreLift (readArray a.linked (cast node))
           | Nothing => corrupt "Root"
         let Just r = rootIn a.places c s slot
           | Nothing => corrupt "Root"
         pure r

||| A binder of a clause's environment: its kind, its location, its
||| quantity, and the places of its terms.
writeBinderPos : {auto b : BinCursor} -> {auto sp : Spelling} -> Binder (Pos vars) -> Core ()
writeBinderPos (Lam fc c p ty) = do tag 0; toBuf fc; toBuf c; putPi writePos p; writePos ty
writeBinderPos (Let fc c v ty) = do tag 1; toBuf fc; toBuf c; writePos v; writePos ty
writeBinderPos (Pi fc c p ty) = do tag 2; toBuf fc; toBuf c; putPi writePos p; writePos ty
writeBinderPos (PVar fc c p ty) = do tag 3; toBuf fc; toBuf c; putPi writePos p; writePos ty
writeBinderPos (PLet fc c v ty) = do tag 4; toBuf fc; toBuf c; writePos v; writePos ty
writeBinderPos (PVTy fc c ty) = do tag 5; toBuf fc; toBuf c; writePos ty

readBinderRoot : {auto b : BinCursor} -> {auto ids : FileTables} -> Arena -> SizeOf vars -> Core (Binder (Root vars))
readBinderRoot a s
    = case !getTag of
           0 => [| Lam fromBuf fromBuf (getPi (readRoot a s)) (readRoot a s) |]
           1 => [| Let fromBuf fromBuf (readRoot a s) (readRoot a s) |]
           2 => [| Pi fromBuf fromBuf (getPi (readRoot a s)) (readRoot a s) |]
           3 => [| PVar fromBuf fromBuf (getPi (readRoot a s)) (readRoot a s) |]
           4 => [| PLet fromBuf fromBuf (readRoot a s) (readRoot a s) |]
           5 => [| PVTy fromBuf fromBuf (readRoot a s) |]
           _ => corrupt "Binder"

||| A clause's environment, each binder's terms in the scope of the binders
||| after it.
writeEnvPos : {auto b : BinCursor} -> {auto sp : Spelling} -> Env Pos vars -> Core ()
writeEnvPos [] = pure ()
writeEnvPos (bnd :: env) = do writeBinderPos bnd; writeEnvPos env

readEnvRoot : {auto b : BinCursor} -> {auto ids : FileTables} -> Arena -> (vars : Scope) -> Core (Env Root vars)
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
  writeTreePos : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> CaseTree' Pos vars -> Core ()
  writeTreePos gam (Case idx _ scTy alts)
      = do tag 0; putNatural idx; writePos scTy
           putNatural (length alts); writeAltsPos gam alts
  writeTreePos gam (STerm i x) = do tag 1; toBuf i; writePos x
  writeTreePos gam Unmatched = tag 2
  writeTreePos gam Impossible = tag 3

  writeAltsPos : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> List (CaseAlt' Pos vars) -> Core ()
  writeAltsPos gam [] = pure ()
  writeAltsPos gam (alt :: alts) = do writeAltPos gam alt; writeAltsPos gam alts

  writeAltPos : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> CaseAlt' Pos vars -> Core ()
  writeAltPos gam (ConCase x t args sc) = do tag 0; writeFull gam x; toBuf t; toBuf args; writeTreePos gam sc
  writeAltPos gam (DelayCase ty arg sc) = do tag 1; toBuf ty; toBuf arg; writeTreePos gam sc
  writeAltPos gam (ConstCase c sc) = do tag 2; toBuf c; writeTreePos gam sc
  writeAltPos gam (DefaultCase sc) = do tag 3; writeTreePos gam sc

mutual
  total
  readTreeRoot : {vars : _} -> {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Arena ->
                 SizeOf vars -> (n : Nat) -> Core (CaseTree' Root vars)
  readTreeRoot r a s n
      = do t <- getTag
           case n of
                Z => corrupt "TTC: a part that reads nothing"
                S m => case t of
                     0 => do idx <- getNatural
                             scTy <- readRoot a s
                             k <- getNatural
                             alts <- readAltsRoot r a s k [] m
                             let Just (Element name p) = isVarAt idx vars
                                 | Nothing => corrupt "CaseTree"
                             pure (Case {name} idx p scTy alts)
                     1 => [| STerm fromBuf (readRoot a s) |]
                     2 => pure Unmatched
                     3 => pure Impossible
                     _ => corrupt "CaseTree"

  total
  readAltsRoot : {vars : _} -> {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Arena ->
                 SizeOf vars -> (count : Nat) -> List (CaseAlt' Root vars) ->
                 (n : Nat) -> Core (List (CaseAlt' Root vars))
  readAltsRoot r a s Z acc _ = pure (reverse acc)
  readAltsRoot r a s (S k) acc n
      = do alt <- readAltRoot r a s n
           readAltsRoot r a s k (alt :: acc) n

  total
  readAltRoot : {vars : _} -> {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Arena ->
                SizeOf vars -> (n : Nat) -> Core (CaseAlt' Root vars)
  readAltRoot r a s n
      = do t <- getTag
           case n of
                Z => corrupt "TTC: a part that reads nothing"
                S m => case t of
                     0 => do x <- refName r; tg <- fromBuf; args <- fromBuf
                             sc <- readTreeRoot r a (mkSizeOf args + s) m
                             pure (ConCase x tg args sc)
                     1 => do ty <- fromBuf; arg <- fromBuf
                             sc <- readTreeRoot r a (suc (suc s)) m
                             pure (DelayCase ty arg sc)
                     2 => do c <- fromBuf
                             sc <- readTreeRoot r a s m
                             pure (ConstCase c sc)
                     3 => DefaultCase <$> readTreeRoot r a s m
                     _ => corrupt "CaseAlt"

||| A clause as checked: the names of its environment's variables, the
||| environment, and the places of its two sides.
writeClausePos : {auto b : BinCursor} -> {auto sp : Spelling} ->
                 (vs : Scope ** (Env Pos vs, Pos vs, Pos vs)) -> Core ()
writeClausePos (vs ** (env, lhs, rhs)) = do toBuf vs; writeEnvPos env; writePos lhs; writePos rhs

readClauseRoot : {auto b : BinCursor} -> {auto ids : FileTables} -> Arena ->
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

writePartial : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> PartialReason -> Core ()
writePartial gam NotStrictlyPositive = tag 0
writePartial gam (BadCall xs)
    = do tag 1; putNatural (length xs); traverse_ (writeFull gam) xs
writePartial gam (BadPath xs n)
    = do tag 2; putNatural (length xs); traverse_ (\(fc, x) => do toBuf fc; writeFull gam x) xs
         writeFull gam n
writePartial gam (RecPath xs)
    = do tag 3; putNatural (length xs); traverse_ (\(fc, x) => do toBuf fc; writeFull gam x) xs

readPartial : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Core PartialReason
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

writeTerminating : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> Terminating -> Core ()
writeTerminating gam Unchecked = tag 0
writeTerminating gam IsTerminating = tag 1
writeTerminating gam (NotTerminating p) = do tag 2; writePartial gam p

readTerminating : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Core Terminating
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

writeCovering : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> CoveringAt -> Core ()
writeCovering gam IsCoveringAt = tag 0
writeCovering gam (MissingCasesAt ts) = do tag 1; putNatural (length ts); traverse_ writePos ts
writeCovering gam (NonCoveringCallAt ns) = do tag 2; putNatural (length ns); traverse_ (writeFull gam) ns

readCovering : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Arena -> Core Covering
readCovering r a
    = case !getTag of
           0 => pure IsCovering
           1 => MissingCases <$> readCounted (Stored.decode zero <$> readRoot a zero)
           2 => NonCoveringCall <$> readCounted (refName r)
           _ => corrupt "Covering"

-- A natural operation's constructors, by the names a reader resolves them
-- to, as the terms that build them name them.

writeFlag : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> DefFlag -> Core ()
writeFlag gam Inline = tag 2
writeFlag gam NoInline = tag 13
writeFlag gam Deprecate = tag 15
writeFlag gam Invertible = tag 3
writeFlag gam Overloadable = tag 4
writeFlag gam TCInline = tag 5
writeFlag gam (SetTotal x) = do tag 6; toBuf x
writeFlag gam BlockedHint = tag 7
writeFlag gam Macro = tag 8
writeFlag gam (ConType ci) = do tag 11; toBuf ci
writeFlag gam (NaturalPrimitive (x ** c))
    = do tag 12; toBuf x
         ignore (traverseConstructors Core.pure Core.(<*>) (\n => Core.map (const n) (writeFull gam n)) c)

readFlag : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Core DefFlag
readFlag r
    = case !getTag of
           2 => pure Inline
           3 => pure Invertible
           4 => pure Overloadable
           5 => pure TCInline
           6 => SetTotal <$> fromBuf
           7 => pure BlockedHint
           8 => pure Macro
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

writeCall : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> SCCall -> Core ()
writeCall gam c = do writeFull gam (fnCall c); toBuf (fnArgs c); toBuf (fnLoc c)

readCall : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Core SCCall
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

||| The clauses a file holds of a definition of this name: only a case
||| block's are read from a file (`Body`).
frozenClauses : Name -> Body args -> Freeze (Maybe (List (vs : Scope ** (Env Pos vs, Pos vs, Pos vs))))
frozenClauses n body
    = case (caseFn n, clausesOf body) of
           (True, Just cs) => Just <$> traverse frozenClause cs
           _ => pure Nothing

||| A definition, written: its terms frozen into the definition's arena (a
||| pattern-matching definition's case tree and clauses, read from what it
||| holds, live or stored; a guess's term), and what
||| writes it once the arena is written, each term its place there.
frozenDefinition : {auto b : BinCursor} -> {auto sp : Spelling} ->
                   Context -> RigCount -> Name -> Def -> Core (Freeze (Core ()))
frozenDefinition gam mult n (PMDef pi args body)
    = do case body of
              PendingCase _ _ =>
                unless (isErased mult) $
                  throw (InternalError ("Cannot serialize unchecked PendingCase for " ++ show n))
              _ => pure ()
         ct <- treeOf body
         pure $ do ct' <- traverseTerms pure freeze ct
                   cs <- frozenClauses n body
                   pure $ do tag 1; toBuf pi; toBuf args
                             writeTreePos gam ct'
                             case cs of
                                  Nothing => tag 0
                                  Just cs' => do tag 1; putNatural (length cs'); traverse_ writeClausePos cs'
frozenDefinition gam _ _ (Guess tm envb cs)
    = pure ((\t => do tag 8; writePos t; toBuf envb; toBuf cs) <$> freeze tm)
frozenDefinition gam _ _ None = pure (pure (tag 0))
frozenDefinition gam _ _ (ExternDef a) = pure (pure (do tag 2; toBuf a))
frozenDefinition gam _ _ (ForeignDef a cs) = pure (pure (do tag 3; toBuf a; toBuf cs))
-- The checker defines every primitive itself (`addPrimitives`), so no file holds one.
frozenDefinition gam _ n (Builtin _) = throw (InternalError ("Can't write primitive " ++ show n))
frozenDefinition gam _ _ (DCon t arity nt) = pure (pure (do tag 4; toBuf t; toBuf arity; toBuf nt))
-- A type's constructors are kept by their full names, which is how a
-- reader holds them: only the types it is mutual with are resolved.
frozenDefinition gam _ _ (TCon arity parampos detpos u ms datacons dets)
    = do datacons' <- traverseOpt (Core.traverse (full gam)) datacons
         pure $ pure $ do tag 5; toBuf arity; toBuf parampos; toBuf detpos; toBuf u
                          putNatural (length ms); traverse_ (writeFull gam) ms
                          toBuf datacons'
                          toBuf dets
frozenDefinition gam _ _ (Hole locs Inference) = pure (pure (do tag 6; toBuf locs))
frozenDefinition gam _ _ (Hole locs ImplicitBinder) = pure (pure (do tag 12; toBuf locs))
frozenDefinition gam _ _ (Hole locs WrittenGoal) = pure (pure (do tag 13; toBuf locs))
frozenDefinition gam _ _ (BySearch c n) = pure (pure (do tag 7; toBuf c; writeFull gam n))
frozenDefinition gam _ _ ImpBind = pure (pure (tag 9))
frozenDefinition gam _ _ Context.Delayed = pure (pure (tag 10))
frozenDefinition gam _ _ (UniverseLevel i) = pure (pure (do tag 11; toBuf i))

readDefinition : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Arena -> Core Def
readDefinition r a
    = case !getTag of
           0 => pure None
           1 => do pi <- fromBuf
                   args <- fromBuf
                   n <- remaining
                   ct <- readTreeRoot r a (mkSizeOf args) n
                   cs <- case !getTag of
                              0 => pure Nothing
                              1 => Just <$> readCounted (readClauseRoot a)
                              _ => corrupt "Clauses"
                   case r of
                     ReadInContext _ => do
                       slots <- coreLift (newIORef Nothing)
                       pure (PMDef pi args (StoredBody (MkStoredTree ct slots) cs))
                     ReadFrozen _ =>
                       pure (PMDef pi args (FrozenBody ct cs))
           2 => ExternDef <$> fromBuf
           3 => [| ForeignDef fromBuf fromBuf |]
           4 => [| DCon fromBuf fromBuf fromBuf |]
           5 => [| TCon fromBuf fromBuf fromBuf fromBuf (readCounted (refName r)) fromBuf fromBuf |]
           6 => pure (Hole !fromBuf Inference)
           12 => pure (Hole !fromBuf ImplicitBinder)
           13 => pure (Hole !fromBuf WrittenGoal)
           7 => [| BySearch fromBuf (refName r) |]
           8 => do tm <- Stored.decode zero <$> readRoot a zero
                   [| Guess (pure tm) fromBuf fromBuf |]
           9 => pure ImpBind
           10 => pure Context.Delayed
           11 => UniverseLevel <$> fromBuf
           _ => corrupt "Def"

-- A solved hole can occur in a proof's signature. Its dependencies and
-- coverage remain observable after reload even when its name is generated.
frozenGlobal : {auto b : BinCursor} -> {auto sp : Spelling} ->
               Context -> GlobalDef -> Core (FrozenTerms, (Pos [], Core (), CoveringAt))
frozenGlobal gam gdef
    = do let keep = case gdef.definition of
                      PMDef info _ _ => isSolution info.holeInfo || isUserName gdef.fullname
                      _ => isUserName gdef.fullname
         let ty = if keep then gdef.type else Erased (location gdef) Placeholder
         defAt <- frozenDefinition gam (multiplicity gdef) (fullname gdef) (definition gdef)
         let cov = if keep then (totality gdef).isCovering else IsCovering
         pure (frozenArena (do tyAt <- freeze ty
                               d <- defAt
                               c <- frozenCovering cov
                               pure (tyAt, d, c)))

||| What a definition belongs to (`Belonging`), as its file holds it: the
||| definition a block belongs to is a reference, written by its full name
||| (`writeFull`) and read as the reader's context resolves it (`refName`).
writeBelonging : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> Belonging -> Core ()
writeBelonging gam OwnDefinition = tag 0
writeBelonging gam (BlockOf owner) = do tag 1; writeFull gam owner

readBelonging : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Core Belonging
readBelonging r
    = case !getTag of
           0 => pure OwnDefinition
           1 => BlockOf <$> refName r
           _ => corrupt "Belonging"

||| A definition as its module's file holds it: its location, quantity and
||| full name; its arena, then the place of its type there; the names it
||| refers to; its definition; and its full metadata (including for non-user
||| MN/PV helpers and solved metavariables so totality, escape hatches, flags,
||| erased args, visibility and ownership never reset on TTC reload).
export
writeGlobal : {auto b : BinCursor} -> {auto sp : Spelling} -> Context -> GlobalDef -> Core ()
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
                              let rs = sortBy (\x, y => contentOrder (fst x) (fst y)) refs
                              putNatural (length rs)
                              traverse_ (\(n, v) => do writeFull gam n; toBuf v) rs
         writeDef
         toBuf (eraseArgs gdef)
         toBuf (specArgs gdef)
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
readGlobal : {auto b : BinCursor} -> {auto ids : FileTables} -> ReadMode -> Core GlobalDef
readGlobal r
    = do loc <- fromBuf
         mul <- fromBuf
         name <- fromBuf
         a <- readArena r
         ty <- Stored.decode zero <$> readRoot a zero
         case r of
           ReadInContext ctx => chargeWork ctx.inContext.sessionTrace { typeDecodes $= S }
           ReadFrozen tr => chargeWork tr { typeDecodes $= S, worldFreezeDecodes $= S }
         refs <- case !getTag of
                      0 => pure Nothing
                      1 => Just <$> readCounted [| MkPair (refName r) (fromBuf {a = RefUse}) |]
                      _ => corrupt "refersTo"
         def <- readDefinition r a
         eargs <- fromBuf
         specargs <- fromBuf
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
         pure (MkGlobalDef loc name ty eargs specargs
                           mul vars vis (MkTotality term cov) hatch fl refs inv c def sc owner)

-- A definition is read from its bytes in its file, with the file's tables,
-- and stored as `readGlobal` reads it. Reading resolves names and looks up
-- no definition, so nothing else is decoded, or written into the table,
-- meanwhile. Never overwrite the shared content array with a staged entry
-- while inside a speculative branch.
Core.Context.readBinding gam kept (Coded (MkFileOrigin m key tables _) name bin)
    = do names <- namesOfFile gam m tables
         def <- readWhole "definition" bin (\b => readGlobal {ids = tables} (ReadInContext (MkReadIn gam names)))
         unless (name == def.fullname) (corrupt "TTC definition identity")
         let binding = the (Either GlobalDef LoadedDef) (Right ((m.moduleName, key), def))
         case kept of
              KeepsDecodedAt idx =>
                unless (gam.branchDepth > 0 && isJust (IntMap.lookup idx gam.staging)) $
                  setEntry gam idx (Decoded binding)
              KeepsPrivate => coreLift (modifyIORef gam.unimported { definitions $= NameMap.insert name (Decoded binding) })
              KeepsCoded => pure ()
         pure binding
Core.Context.readBinding _ _ (Decoded binding) = pure binding

||| Decode a TTC entry purely into a `GlobalDef` for an immutable `CheckedWorld`:
||| all cross-declaration references keep their full names (zero `Resolved i`
||| slots), and `PMDef`s use `FrozenBody` (zero `StoredTree` `IORef`s).
export
decodeFrozenEntry : TimeTracer -> ContextEntry -> Core GlobalDef
decodeFrozenEntry tracer (Coded (MkFileOrigin _ _ tables _) name bin)
    = do def <- readWhole "definition" bin (\b => readGlobal {ids = tables} (ReadFrozen tracer))
         unless (name == def.fullname) (corrupt "TTC definition identity")
         pure def
decodeFrozenEntry _ (Decoded binding) = pure (either id snd binding)
