-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
||| Reading and writing 'Defs' from/to a binary file. In order to be saved, a
||| name must have been flagged using 'toSave'. (Otherwise we'd save out
||| everything, not just the things in the current file).
module Core.Binary

import public Core.Binary.Prims
import Core.Case.CaseTree
import Core.Context.Log
import Core.Options
import Core.TTC
import Core.UnifyState
import Idris.Syntax.Pragmas

import Data.String

import System.File

import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet

import public Libraries.Utils.Binary

%default covering

||| TTC files can only be compatible if the version number is the same
||| Update with the current date in YYYY_MM_DD_00 format, or bump the auxiliary
||| version number if you're changing the version more than once in the same day.
|||
||| The checker writes a different TTC from upstream's (no compiled code, no
||| source hash, no incremental code generator data), so it must refuse
||| every TTC a stock Idris writes, whatever the date of either. Stock
||| versions have ten digits; ours carry an eleventh, leading 1, so no
||| stock version can equal one of ours, and a stock prelude is rejected
||| when read rather than misread. Ours also hold their extra data as a
||| blob (`writeTTCFile`), which upstream's do not.
export
ttcVersion : Int
ttcVersion = 1_2026_11_07_00

export
checkTTCVersion : String -> Int -> Int -> Core ()
checkTTCVersion file ver exp
  = when (ver /= exp) (throw $ TTCError $ Format file ver exp)

record TTCFile extra where
  constructor MkTTCFile
  version : Int
  totalReq : TotalReq
  context : List (Name, Binary)
  autoHints : List (Name, Bool)
  typeHints : List (Name, Name, Bool)
  imported : List Import
  pragmaUses : List PragmaUse
  sourceSpelling : SourceSpelling
  nextVar : Int
  currentNS : Namespace
  nestedNS : List Namespace
  pairnames : Maybe PairNames
  rewritenames : Maybe RewriteNames
  primnames : PrimNames
  extraData : extra

HasNames a => HasNames (List a) where
  full c ns = full_aux c [] ns
    where full_aux : Context -> List a -> List a -> Core (List a)
          full_aux c res [] = pure (reverse res)
          full_aux c res (n :: ns) = full_aux c (!(full c n):: res) ns


  resolved c ns = resolved_aux c [] ns
    where resolved_aux : Context -> List a -> List a -> Core (List a)
          resolved_aux c res [] = pure (reverse res)
          resolved_aux c res (n :: ns) = resolved_aux c (!(resolved c n) :: res) ns
HasNames (Int, FC, Name) where
  full c (i, fc, n) = pure (i, fc, !(full c n))
  resolved c (i, fc, n) = pure (i, fc, !(resolved c n))

HasNames (Name, Bool) where
  full c (n, b) = pure (!(full c n), b)
  resolved c (n, b) = pure (!(resolved c n), b)

HasNames (Name, List a) where
  full c (n, b) = pure (!(full c n), b)
  resolved c (n, b) = pure (!(resolved c n), b)

HasNames (Name, Name, Bool) where
  full c (n1, n2, b) = pure (!(full c n1), !(full c n2), b)
  resolved c (n1, n2, b) = pure (!(resolved c n1), !(resolved c n2), b)

HasNames e => HasNames (TTCFile e) where
  full gam (MkTTCFile version totalReq
                      context
                      autoHints typeHints
                      imported pragmaUses sourceSpelling nextVar currentNS nestedNS
                      pairnames rewritenames primnames
                      extra)
      = pure $ MkTTCFile version totalReq
                         context
                         !(traverse (full gam) autoHints)
                         !(traverse (full gam) typeHints)
                         imported pragmaUses sourceSpelling nextVar currentNS nestedNS
                         !(fullPair gam pairnames)
                         !(fullRW gam rewritenames)
                         !(fullPrim gam primnames)
                         !(full gam extra)
    where
      fullPair : Context -> Maybe PairNames -> Core (Maybe PairNames)
      fullPair gam Nothing = pure Nothing
      fullPair gam (Just (MkPairNs t f s))
          = pure $ Just $ MkPairNs !(full gam t) !(full gam f) !(full gam s)

      fullRW : Context -> Maybe RewriteNames -> Core (Maybe RewriteNames)
      fullRW gam Nothing = pure Nothing
      fullRW gam (Just (MkRewriteNs e r))
          = pure $ Just $ MkRewriteNs !(full gam e) !(full gam r)

      fullPrim : Context -> PrimNames -> Core PrimNames
      fullPrim gam (MkPrimNs mi ms mc md mt mn mdl)
          = [| MkPrimNs (full gam mi)
                        (full gam ms)
                        (full gam mc)
                        (full gam md)
                        (full gam mt)
                        (full gam mn)
                        (full gam mdl) |]


  -- I don't think we ever actually want to call this, because after we read
  -- from the file we're going to add them to learn what the resolved names
  -- are supposed to be! But for completeness, let's do it right.
  resolved gam (MkTTCFile version totalReq
                      context
                      autoHints typeHints
                      imported pragmaUses sourceSpelling nextVar currentNS nestedNS
                      pairnames rewritenames primnames
                      extra)
      = pure $ MkTTCFile version totalReq
                         context
                         !(traverse (resolved gam) autoHints)
                         !(traverse (resolved gam) typeHints)
                         imported pragmaUses sourceSpelling nextVar currentNS nestedNS
                         !(resolvedPair gam pairnames)
                         !(resolvedRW gam rewritenames)
                         !(resolvedPrim gam primnames)
                         !(resolved gam extra)
    where
      resolvedPair : Context -> Maybe PairNames -> Core (Maybe PairNames)
      resolvedPair gam Nothing = pure Nothing
      resolvedPair gam (Just (MkPairNs t f s))
          = pure $ Just $ MkPairNs !(resolved gam t) !(resolved gam f) !(resolved gam s)

      resolvedRW : Context -> Maybe RewriteNames -> Core (Maybe RewriteNames)
      resolvedRW gam Nothing = pure Nothing
      resolvedRW gam (Just (MkRewriteNs e r))
          = pure $ Just $ MkRewriteNs !(resolved gam e) !(resolved gam r)

      resolvedPrim : Context -> PrimNames -> Core PrimNames
      resolvedPrim gam (MkPrimNs mi ms mc md mt mn mdl)
          = pure $ MkPrimNs !(resolved gam mi)
                            !(resolved gam ms)
                            !(resolved gam mc)
                            !(resolved gam md)
                            !(resolved gam mt)
                            !(resolved gam mn)
                            !(resolved gam mdl)

||| A value written into a blob of its own, its identifiers numbered in the
||| file's table.
encodeBlob : TTC a => {auto sp : Ref Spelt Spelling} -> a -> Core Binary
encodeBlob x
    = do b <- initBinaryS 1024
         toBuf x
         get Bin

||| Reads with the session's table of identifiers, in which a file's table
||| of identifiers is interned as it is read.
withIdents : {auto c : Ref Ctxt Defs} ->
             ({auto ids : Ref Interned Idents} -> Core a) -> Core a
withIdents k
    = do defs <- get Ctxt
         k {ids = defs.gamma.idents}

||| The value a blob of a file holds, its identifiers, names and locations
||| read by their numbers in the file's tables.
decodeBlob : TTC a => FileTables -> Binary -> Core a
decodeBlob tables blob
    = do b <- newRef Bin blob
         fromBuf {ids = tables}

||| What a TTC file opens with, which a reader reads before the file's
||| tables: the format, its version and the totality the module asked for,
||| none of which holds an identifier, a name or a location.
writeTTCHead : {auto b : Ref Bin Binary} -> TotalReq -> Core ()
writeTTCHead req
    = do sp <- newRef Spelt noSpelling
         putText "TT2"
         toBuf @{Wasteful} ttcVersion
         toBuf req

||| A TTC file's head, as `writeTTCHead` writes it, its version checked:
||| the totality the module asked for.
readTTCHead : {auto b : Ref Bin Binary} -> (file : String) -> Core TotalReq
readTTCHead file
    = do hdr <- getText
         when (hdr /= "TT2") $
           corrupt ("TTC header in " ++ file ++ " " ++ show hdr)
         ver <- fromBuf @{Wasteful} {ids = noFileTables}
         checkTTCVersion file ver ttcVersion
         fromBuf {ids = noFileTables}

-- NOTE: TTC files are only compatible if the version number is the same,
-- *and* the 'annot/extra' type are the same, or there are no holes/constraints
-- What follows the file's tables, each identifier, name and location's
-- locale its number in its table.
writeTTCFile : (HasNames extra, TTC extra) =>
               {auto c : Ref Ctxt Defs} -> {auto sp : Ref Spelt Spelling} ->
               Ref Bin Binary -> TTCFile extra -> Core ()
writeTTCFile b file_in
      = do file <- toFullNames file_in
           toBuf (imported file)
           toBuf (pragmaUses file)
           toBuf (sourceSpelling file)
           -- The extra data is a blob of its own, so that a reader that
           -- does not know its type passes over it (`readDefinitions`).
           toBuf !(encodeBlob (extraData file))
           toBuf (context file)
           toBuf (autoHints file)
           toBuf (typeHints file)
           toBuf (nextVar file)
           toBuf (currentNS file)
           toBuf (nestedNS file)
           toBuf (pairnames file)
           toBuf (rewritenames file)
           toBuf (primnames file)

||| A module's file's tables, read where the file's head ends: its
||| identifiers, interned in the session's table, its names and its
||| locales, read the first time the session reads the file, and passed
||| over at every later read, which starts at the body as the session found
||| it.
tablesOfWith : Ref Files ModuleFiles -> Ref Interned Idents ->
               {auto b : Ref Bin Binary} ->
               ModuleNumber -> Core FileTables
tablesOfWith files idents m
    = do Nothing <- lookup m.number . (.identified) <$> get Files @{files}
           | Just known => do update Bin { loc := known.bodyAt }
                              pure known.tables
         spellings <- getSpellings {ids = idents}
         tables <- getTables spellings
         at <- (.loc) <$> get Bin
         update Files @{files} { identified $= insert m.number (MkIdentifiedFile tables at) }
         pure tables

tablesOf : {auto c : Ref Ctxt Defs} -> {auto b : Ref Bin Binary} ->
           ModuleNumber -> Core FileTables
tablesOf m
    = do defs <- get Ctxt
         tablesOfWith defs.files defs.gamma.idents m

readTTCFileWithIds : Ref Files ModuleFiles -> Ref Interned Idents ->
                     (readExtra : FileTables -> Binary -> Core extra) ->
                     Bool -> ModuleNumber -> String -> Maybe (Namespace) ->
                     Ref Bin Binary -> Core (FileTables, TTCFile extra)
readTTCFileWithIds files idents readExtra readall m file as b
      = do totalReq <- readTTCHead file
           tables <- tablesOfWith files idents m
           (tables,) <$> readBody tables totalReq
  where
    readBody : (ids : FileTables) -> TotalReq -> Core (TTCFile extra)
    readBody ids totalReq = do
           imp <- fromBuf
           uses <- fromBuf
           spelling <- fromBuf
           ex <- readExtra ids !fromBuf
           if not readall
              then pure (MkTTCFile ttcVersion totalReq
                                   [] [] [] [] [] spelling
                                   0 emptyNS [] Nothing
                                   Nothing
                                   (MkPrimNs Nothing Nothing Nothing Nothing Nothing Nothing Nothing)
                                   ex)
              else do
                 defs <- fromBuf
                 autohs <- fromBuf
                 typehs <- fromBuf
                 nextv <- fromBuf
                 cns <- fromBuf
                 nns <- fromBuf
                 pns <- fromBuf
                 rws <- fromBuf
                 prims <- fromBuf
                 pure (MkTTCFile ttcVersion totalReq
                                 defs
                                 autohs typehs imp uses spelling nextv cns nns
                                 pns rws prims ex)

||| The fields of a TTC file, in order, the extra data read by
||| `readExtra` from its blob, with the file's tables, which its
||| definitions' blobs are read with. Without `readall`, only up to the
||| extra data.
readTTCFileWith : {auto c : Ref Ctxt Defs} ->
                  (readExtra : FileTables -> Binary -> Core extra) ->
                  Bool -> ModuleNumber -> String -> Maybe (Namespace) ->
                  Ref Bin Binary -> Core (FileTables, TTCFile extra)
readTTCFileWith readExtra readall m file as b
      = do defs <- get Ctxt
           readTTCFileWithIds defs.files defs.gamma.idents readExtra readall m file as b


readTTCFile : TTC extra =>
              {auto c : Ref Ctxt Defs} ->
              Bool -> ModuleNumber -> String -> Maybe (Namespace) ->
              Ref Bin Binary -> Core (FileTables, TTCFile extra)
readTTCFile = readTTCFileWith decodeBlob

%prefix_record_projections off

||| What the TTC file of a module holds for a reader that does not import
||| it, whose extra data it passes over: its tables, the module's imports
||| and the pragmas it writes, each where it is written, and its
||| definitions by full name.
public export
record ModuleFile where
  constructor MkModuleFile
  tables : FileTables
  imports : List Import
  pragmas : List PragmaUse
  definitions : List (Name, Binary)

%prefix_record_projections on

||| A module's TTC file, as a reader that does not import the module sees it,
||| using only the session's file and identifier tables.
export
readDefinitionsWith : Ref Files ModuleFiles -> Ref Interned Idents ->
                      CheckedFile -> Core ModuleFile
readDefinitionsWith files idents checked
    = do let fname = checked.path
         Right buffer <- coreLift $ readFromFile fname
               | Left err => throw (InternalError (fname ++ ": " ++ show err))
         bin <- newRef Bin buffer
         (tables, ttc) <- readTTCFileWithIds files idents (\_, _ => pure ()) True checked.numbered fname Nothing bin
         pure (MkModuleFile tables (imported ttc) (pragmaUses ttc) (context ttc))

||| A module's TTC file, as a reader that does not import the module sees it.
export
readDefinitions : {auto c : Ref Ctxt Defs} ->
                  CheckedFile -> Core ModuleFile
readDefinitions checked
    = do defs <- get Ctxt
         readDefinitionsWith defs.files defs.gamma.idents checked

||| What a module's TTC file keeps of its source: the pragmas it writes,
||| each where it is written, and what its tokens spell. Read as
||| `readTTCFileWith` reads them, past its imports, and nothing after them,
||| so none of the definitions that follow is decoded.
export
readKeptSource : {auto c : Ref Ctxt Defs} -> ModuleIdent -> (fname : String) ->
                 Core (List PragmaUse, SourceSpelling)
readKeptSource m fname
    = do Right buffer <- coreLift $ readFromFile fname
               | Left err => throw (InternalError (fname ++ ": " ++ show err))
         bin <- newRef Bin buffer
         ignore $ readTTCHead fname
         ids <- tablesOf !(moduleNumber (!(get Ctxt)).files m)
         ignore $ the (Core (List Import)) fromBuf
         uses <- fromBuf
         spelling <- fromBuf
         pure (uses, spelling)

-- Pull out the list of GlobalDefs that we want to save, each written by
-- its full name (`writeGlobal`).
getSaveDefs : {auto sp : Ref Spelt Spelling} ->
              List Name -> List (Name, Binary) -> Defs ->
              Core (List (Name, Binary))
getSaveDefs [] acc _ = pure acc
getSaveDefs (n :: ns) acc defs
    = do Just gdef <- lookupCtxtExact n (gamma defs)
              | Nothing => getSaveDefs ns acc defs -- 'n' really should exist though!
         -- No need to save builtins
         case definition gdef of
              Builtin _ => getSaveDefs ns acc defs
              _ => do bin <- initBinaryS 16384
                      writeGlobal (gamma defs) gdef
                      b <- get Bin
                      getSaveDefs ns ((fullname gdef, b) :: acc) defs

-- Mark for saving every metavariable a definition marked for saving refers
-- to, in its type or its case trees, and those their solutions refer to.
-- Idris saves the metavariables of a public definition's tree only, since
-- another module reduces only a public body; this compiler translates every
-- definition from its checked tree, whatever its visibility, so a
-- metavariable left in any saved definition must be saved with it, or it
-- dangles once the TTC is read back.
saveMetas : {auto c : Ref Ctxt Defs} -> Core ()
saveMetas = go . keys . toSave =<< get Ctxt
  where
    metasOf : GlobalDef -> Core (List Name)
    metasOf d
        = do let ty = d.type
             inTree <- case definition d of
                            PMDef _ args body => keys . Core.Case.CaseTree.getMetas <$> treeOf body
                            _ => pure []
             pure (keys (getMetas ty) ++ inTree)

    go : List Name -> Core ()
    go [] = pure ()
    go (n :: ns)
        = do defs <- get Ctxt
             Just d <- lookupCtxtExact n (gamma defs)
               | Nothing => go ns
             ms <- traverse (full (gamma defs)) !(metasOf d)
             let new = nub (filter (\m => isNothing (lookup m (toSave defs))) ms)
             traverse_ addToSave new
             go (new ++ ns)

-- Write out the things in the context which have been defined in the
-- current source file
export
writeToTTC : (HasNames extra, TTC extra) =>
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             extra -> (sourceFileName : String) ->
             ModuleNumber -> (ttcFileName : String) -> Core ()
writeToTTC extradata sourceFileName m ttcFileName
    = do saveMetas
         defs <- get Ctxt
         ust <- get UST
         -- Every identifier, name and locale the module's definitions and
         -- the file's fields hold is numbered in the file's tables as it is
         -- written; the tables are written ahead of them, after the file's
         -- head.
         sp <- newRef Spelt noSpelling
         gdefs <- getSaveDefs (savedNames defs) [] defs
         totalReq <- getDefaultTotalityOption
         log "ttc.write" 5 $ "Writing " ++ ttcFileName
         body <- initBinary
         writeTTCFile body
                   (MkTTCFile ttcVersion totalReq
                              gdefs
                              (saveAutoHints defs)
                              (saveTypeHints defs)
                              (imported defs)
                              (pragmaUses defs)
                              (sourceSpelling defs)
                              (nextName ust)
                              (currentNS defs)
                              (nestedNS defs)
                              (pairnames (options defs))
                              (rewritenames (options defs))
                              (primnames (options defs))
                              extradata)

         written <- get Bin {ref = body}
         -- The tables of names and locales number the identifiers they
         -- hold, so they are written before the table of identifiers is.
         tables <- initBinary
         putTables {b = tables} !(get Spelt)
         spelt <- get Spelt
         ttc <- assembled totalReq spelt !(get Bin {ref = tables}) written
         Right ok <- coreLift $ writeToFile ttcFileName ttc
               | Left err => throw (InternalError (ttcFileName ++ ": " ++ show err))
         -- The module's file is new: what the session found of the one it replaces goes.
         update Files @{defs.files} { found $= delete m.number, identified $= delete m.number,
                                      reached $= delete m.number }
  where
    assembled : TotalReq -> Spelling -> (tables, written : Binary) -> Core Binary
    assembled req spelt tables written
        = do b <- initBinaryS (cast (used tables + used written) + 65536)
             writeTTCHead req
             putSpellings spelt
             appendRaw tables
             appendRaw written
             get Bin

addGlobalDef : {auto c : Ref Ctxt Defs} ->
               (modns : ModuleIdent) -> ModuleNumber -> FileTables ->
               (importAs : Maybe Namespace) ->
               (Name, Binary) -> Core ()
addGlobalDef modns m tables asm (n, def)
    = do defs <- get Ctxt
         codedentry <- lookupContextEntry n (gamma defs)
         entry <- maybe (pure Nothing)
                        (\ p => do x <- decode (gamma defs) KeepsCoded (snd p)
                                   pure (Just x))
                        codedentry
         unless (completeDef entry) $
           ignore $ addContextEntry m tables n def

         whenJust asm $ \ as => addContextAlias (asName modns as n) n

  where
    -- If the definition already exists, don't overwrite it with an empty
    -- definition or hole. This might happen if a function is declared in one
    -- module and defined in another.
    completeDef : Maybe GlobalDef -> Bool
    completeDef Nothing = False
    completeDef (Just def)
        = case definition def of
               None => False
               Hole {} => False
               _ => True

addTypeHint : {auto c : Ref Ctxt Defs} ->
              FC -> (Name, Name, Bool) -> Core ()
addTypeHint fc (tyn, hintn, d)
   = do logC "ttc.read" 10 $
          do pure $ show !(getFullName hintn) ++ " for " ++ show !(getFullName tyn)
        addHintFor fc tyn hintn d True

addAutoHint : {auto c : Ref Ctxt Defs} -> (Name, Bool) -> Core ()
addAutoHint (hintn_in, d)
    = do hintn <- toResolvedNames hintn_in
         update Ctxt { autoHints $= insert hintn d }

updatePair : {auto c : Ref Ctxt Defs} -> Maybe PairNames -> Core ()
updatePair p = update Ctxt { options->pairnames $= (p <+>) }

updateRewrite : {auto c : Ref Ctxt Defs} -> Maybe RewriteNames -> Core ()
updateRewrite r = update Ctxt { options->rewritenames $= (r <+>) }

updatePrimNames : PrimNames -> PrimNames -> PrimNames
updatePrimNames p
    = { fromIntegerName $= (p.fromIntegerName <+>),
        fromStringName  $= (p.fromStringName  <+>),
        fromCharName    $= (p.fromCharName    <+>),
        fromDoubleName  $= (p.fromDoubleName  <+>),
        fromTTImpName   $= (p.fromTTImpName   <+>),
        fromNameName    $= (p.fromNameName    <+>),
        fromDeclsName   $= (p.fromDeclsName   <+>)
      }

updatePrims : {auto c : Ref Ctxt Defs} -> PrimNames -> Core ()
updatePrims p = update Ctxt { options->primnames $= updatePrimNames p }

-- Add definitions from a binary file to the current context
-- Returns the "extra" section of the file (user defined data) and the list
-- of additional TTCs that need importing
-- (we need to return these, rather than do it here, because after loading
-- the data that's when we process the extra data...)
-- The module is given as the session records it once read (`Loaded`): its
-- file and where the search found it, the module, whether it is imported
-- as public and the namespace it is imported as. The caller made that
-- record from what it resolved, and holds the one recorded. The session
-- has not read the module as it is read here: `readFromTTC` decides that,
-- and a reader of a context it has just cleared knows it.
export
readTTCAs : TTC extra =>
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            Bool -> -- set nested namespaces (for records, to use at the REPL)
            FC ->
            Loaded ->
            Core (extra, List Import)
readTTCAs nestedns loc loading@(MkLoaded fname _ modNS modNo reexp importAs)
    = do defs <- get Ctxt
         put Ctxt ({ allImported $= (loading ::) } defs)
         -- If a module the context imports reached it, it is imported now.
         coreLift (modifyIORef defs.gamma.unimported (importedHere (miAsNamespace modNS)))

         Right buffer <- coreLift $ readFromFile fname
               | Left err => throw (InternalError (fname ++ ": " ++ show err))
         bin <- newRef Bin buffer -- for reading the file into
         let as = if importAs == miAsNamespace modNS
                     then Nothing
                     else Just importAs

         -- If it's already imported, but without reexporting, then all we're
         -- interested in is returning which other modules to load.
         -- Otherwise, add the data
         if alreadyDone modNS importAs (allImported defs)
            then do (_, ttc) <- readTTCFile False modNo fname as bin
                    let ex = extraData ttc
                    pure (ex, imported ttc)
            else do
               (tables, ttc) <- readTTCFile True modNo fname as bin
               let ex = extraData ttc
               traverse_ (addGlobalDef modNS modNo tables as) (context ttc)
               setNS (currentNS ttc)
               when nestedns $ setNestedNS (nestedNS ttc)
               -- Only do the next batch if the module hasn't been loaded
               -- in any form
               unless (modNS `elem` map (.ident) (allImported defs)) $
               -- Set up typeHints and autoHints based on the loaded data
                 do traverse_ (addTypeHint loc) (typeHints ttc)
                    traverse_ addAutoHint (autoHints ttc)
                    -- Set up pair/rewrite etc names
                    updatePair (pairnames ttc)
                    updateRewrite (rewritenames ttc)
                    updatePrims (primnames ttc)

               when (not reexp) clearSavedHints
               resetFirstEntry

               -- Finally, update the unification state with the holes from the
               -- ttc
               update UST { nextName := nextVar ttc }
               pure (ex, imported ttc)
  where
    alreadyDone : ModuleIdent -> Namespace -> List Loaded -> Bool
    alreadyDone modns importAs [] = False
      -- If we've already imported 'modns' as 'importAs', or we're importing
      -- 'modns' as itself and it's already imported as anything, then no
      -- need to load again.
    alreadyDone modns importAs (l :: rest)
        = (modns == l.ident && importAs == l.readAs)
          || (modns == l.ident && miAsNamespace modns == importAs)
          || alreadyDone modns importAs rest

-- A module's TTC read as `readTTCAs` reads it, unless the session has
-- already read it as it is read here.
export
readFromTTC : TTC extra =>
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              Bool -> -- set nested namespaces (for records, to use at the REPL)
              FC ->
              Loaded ->
              Core (Maybe (extra, List Import))
readFromTTC nestedns loc loading@(MkLoaded fname _ modNS _ reexp importAs)
    = do defs <- get Ctxt
         -- If it's already in the context, with the same visibility flag,
         -- don't load it again (we do need to load it again if it's visible
         -- this time, because we need to reexport the dependencies.)
         let False = any (sameRead modNS reexp importAs) (allImported defs)
              | True => pure Nothing
         Just <$> readTTCAs nestedns loc loading
  where
    sameRead : ModuleIdent -> Bool -> Namespace -> Loaded -> Bool
    sameRead m r a l = l.ident == m && l.reexported == r && l.readAs == a

export
readTotalReq : {auto c : Ref Ctxt Defs} ->
               (fileName : String) -> -- file containing the module
               Core (Maybe TotalReq)
readTotalReq fileName
    = do Right buffer <- coreLift $ readFromFile fileName
            | Left err => pure Nothing
         b <- newRef Bin buffer
         catch (Just <$> readTTCHead fileName)
               (\err => pure Nothing)
