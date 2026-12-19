-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
||| Reading and writing 'Defs' from/to a binary file. In order to be saved, a
||| name must have been flagged using 'toSave'. (Otherwise we'd save out
||| everything, not just the things in the current file).
module Core.Binary

import public Core.Binary.Prims
import Core.BuildKey
import Core.Case.CaseTree
import Core.Context.Log
import Core.Options
import Core.TTC
import Core.UnifyState
import Hash.KT128
import Hash.KT128.Raw
import Idris.Syntax.Pragmas

import Data.Buffer
import Data.Maybe
import System
import System.Escape
import System.File
import System.File.Buffer
import System.File.Process

import Libraries.Data.IntMap
import Libraries.Data.NameMap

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
ttcVersion = 1_2026_12_19_00

export
checkTTCVersion : String -> Int -> Int -> Core ()
checkTTCVersion file ver exp
  = when (ver /= exp) (throw $ TTCError $ Format file ver exp)

record TTCFile ctx extra where
  constructor MkTTCFile
  version : Int
  totalReq : TotalReq
  context : ctx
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

||| Half-open byte range `[start, end)` inside a scratch cursor before it is
||| frozen. Length is derived as `end - start`, never stored alongside it.
record ByteRange where
  constructor MkRange
  start : Int
  end   : Int

rangeLen : ByteRange -> Int
rangeLen r = r.end - r.start

||| Run `act` against `cursor` and return the half-open byte range it wrote.
captureRange : (cursor : BinCursor) -> Core () -> Core ByteRange
captureRange cursor act
    = do start <- getLoc {b = cursor}
         act
         end <- getLoc {b = cursor}
         pure (MkRange start end)

||| A definition's serialized payload inside the shared contiguous scratch buffer.
record SavedDef where
  constructor MkSavedDef
  defName : Name
  payload : ByteRange

||| Dedicated wrapper for the shared scratch cursor so it cannot be confused
||| with the target TTC output cursor during auto-implicit resolution.
record ScratchBuf where
  constructor MkScratch
  cursor : BinCursor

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

HasNames e => HasNames (TTCFile ctx e) where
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
    = do b <- openBinary blob
         fromBuf {ids = tables}

||| Verified TTC header metadata checked before reusing any artifact on disk.
public export
record TTCHeadInfo where
  constructor MkTTCHeadInfo
  ttcTotalReq : TotalReq
  buildKey    : Maybe BuildKey
  hadWarnings : Bool
  sizeValid   : Bool

record TTCHead where
  constructor MkTTCHead
  headTotalReq      : TotalReq
  headBuildKey      : BuildKey
  headHadWarnings   : Bool
  headPayloadBytes  : Int
  headPayloadDigest : Digest

putDigest : {auto b : BinCursor} -> Digest -> Core ()
putDigest {b} d = writeFixed b 32 (\buf, loc => ignore (writeDigest buf loc d))

getDigest : {auto b : BinCursor} -> Core Digest
getDigest {b} = do
  Just (Just d) <- readFixed b 32 (\buf, loc => readDigest buf loc)
    | _ => corrupt "KT128 Digest"
  pure d

||| What a TTC file opens with, which a reader reads before the file's
||| tables: the format, its version, the totality the module asked for,
||| its 32-byte KT128 input BuildKey, warning flag, exact payload byte length,
||| and raw KT128 payload integrity digest.
writeTTCHead : {auto b : BinCursor} -> TTCHead -> Core ()
writeTTCHead hd
    = do sp <- emptySpelling
         putText "TT2"
         toBuf @{Wasteful} ttcVersion
         toBuf hd.headTotalReq
         putDigest (buildKeyDigest hd.headBuildKey)
         toBuf hd.headHadWarnings
         toBuf @{Wasteful} hd.headPayloadBytes
         putDigest hd.headPayloadDigest

||| A TTC file's head, as `writeTTCHead` writes it, its version checked.
readTTCHead : {auto b : BinCursor} -> (file : String) -> Core TTCHead
readTTCHead file
    = do hdr <- getText
         when (hdr /= "TT2") $
           corrupt ("TTC header in " ++ file ++ " " ++ show hdr)
         ver <- fromBuf @{Wasteful} {ids = noFileTables}
         checkTTCVersion file ver ttcVersion
         req <- fromBuf {ids = noFileTables}
         bk  <- buildKeyFromDigest <$> getDigest
         hw  <- fromBuf {ids = noFileTables}
         pb  <- fromBuf @{Wasteful} {ids = noFileTables}
         pd  <- getDigest
         pure (MkTTCHead req bk hw pb pd)

||| Emit a length-prefixed slice from a frozen scratch buffer using `ByteRange`
||| as the single offset/length authority.
appendScratchRange : {auto b : BinCursor} -> Binary -> ByteRange -> Core ()
appendScratchRange src range
    = do let len = rangeLen range
         putCompactInt len
         appendSlice src.buf range.start len

writeSavedDefs : {auto b : BinCursor} -> {auto sp : Spelling} ->
                 Binary -> List SavedDef -> Core ()
writeSavedDefs src defs
    = do toBuf (tailRecLength defs 0)
         writeEach defs
  where
    tailRecLength : List SavedDef -> Int -> Int
    tailRecLength [] n = n
    tailRecLength (_ :: xs) n = tailRecLength xs (n + 1)

    writeEach : List SavedDef -> Core ()
    writeEach [] = pure ()
    writeEach (MkSavedDef nm payload :: xs)
        = do toBuf nm
             appendScratchRange src payload
             writeEach xs

-- NOTE: TTC files are only compatible if the version number is the same,
-- *and* the 'annot/extra' type are the same, or there are no holes/constraints
-- What follows the file's tables, each identifier, name and location's
-- locale its number in its table.
writeTTCFile : (HasNames extra, TTC extra) =>
               {auto c : Ref Ctxt Defs} -> {auto sp : Spelling} ->
               BinCursor -> ScratchBuf -> TTCFile (List SavedDef) extra -> Core ()
writeTTCFile b (MkScratch scratch) file_in
      = do file <- toFullNames file_in
           toBuf {b} (imported file)
           toBuf {b} (pragmaUses file)
           toBuf {b} (sourceSpelling file)
           -- The extra data is a blob of its own, so that a reader that
           -- does not know its type passes over it (`readDefinitionsWith`).
           -- Appended into the shared scratch buffer so no extra blob buffer
           -- is allocated.
           exRange <- captureRange scratch (toBuf {b = scratch} (extraData file))
           scratchBin <- freezeBinary scratch
           appendScratchRange {b} scratchBin exRange
           writeSavedDefs {b} scratchBin (context file)
           toBuf {b} (autoHints file)
           toBuf {b} (typeHints file)
           toBuf {b} (nextVar file)
           toBuf {b} (currentNS file)
           toBuf {b} (nestedNS file)
           toBuf {b} (pairnames file)
           toBuf {b} (rewritenames file)
           toBuf {b} (primnames file)

||| A module's file's tables, read where the file's head ends: its
||| identifiers, interned in the session's table, its names and its
||| locales, read the first time the session reads the file, and passed
||| over at every later read, which starts at the body as the session found
||| it.
tablesOfWith : Ref Files ModuleFiles -> Ref Interned Idents ->
               {auto b : BinCursor} ->
               ModuleNumber -> Core FileTables
tablesOfWith files idents m
    = do Nothing <- lookup m.number . (.identified) <$> get Files @{files}
           | Just known => do setLoc (cast known.bodyAt)
                              pure known.tables
         spellings <- getSpellings {ids = idents}
         tables <- getTables spellings
         at <- getLoc
         update Files @{files} { identified $= insert m.number (MkIdentifiedFile tables (cast at)) }
         pure tables

||| A change of visibility needs syntax and source facts, but the context
||| already holds the definitions. The cursor points just past this prefix.
record TTCPrefix where
  constructor MkTTCPrefix
  requirement : TotalReq
  ids : FileTables
  dependencies : List Import
  uses : List PragmaUse
  spelling : SourceSpelling
  blob : Binary

readPrefix : Ref Files ModuleFiles -> Ref Interned Idents ->
             CheckedFile -> BinCursor -> Core TTCPrefix
readPrefix files idents checked b
    = do hd <- readTTCHead (sourcePath checked.file)
         ids <- tablesOfWith files idents checked.numbered
         deps <- fromBuf
         uses <- fromBuf
         spelling <- fromBuf
         blob <- fromBuf
         pure (MkTTCPrefix hd.headTotalReq ids deps uses spelling blob)

readBody : BinCursor -> TTCPrefix -> extra -> Core (TTCFile (List (Name, Binary)) extra)
readBody b (MkTTCPrefix req ids imp uses spelling _) ex
    = do defs <- fromBuf
         autohs <- fromBuf
         typehs <- fromBuf
         nextv <- fromBuf
         cns <- fromBuf
         nns <- fromBuf
         pns <- fromBuf
         rws <- fromBuf
         prims <- fromBuf
         pure (MkTTCFile ttcVersion req defs autohs typehs imp uses spelling
                         nextv cns nns pns rws prims ex)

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

||| Open a fresh cursor for each read, including lazy transitive imports.
openInterface : TTCSource -> Core BinCursor
openInterface (InSession _ image) = openBinary image
openInterface (OnDisk fname)
    = do Right buffer <- coreLift $ readFromFile fname
               | Left err => throw (InternalError (fname ++ ": " ++ show err))
         openBinary buffer

||| A module's TTC file, as a reader that does not import the module sees it,
||| using only the session's file and identifier tables.
export
readDefinitionsWith : Ref Files ModuleFiles -> Ref Interned Idents ->
                      CheckedFile -> Core ModuleFile
readDefinitionsWith files idents checked
    = do bin <- openInterface checked.file
         hdr <- readPrefix files idents checked bin
         ttc <- readBody bin hdr ()
         pure (MkModuleFile hdr.ids hdr.dependencies hdr.uses (context ttc))

-- Pull out the list of GlobalDefs that we want to save, each written by
-- its full name (`writeGlobal`) sequentially into one shared growable
-- buffer, recording its half-open byte range `[start, end)`.
getSaveDefs : {auto sp : Spelling} ->
              (scratch : BinCursor) ->
              List Name -> List SavedDef -> Defs ->
              Core (List SavedDef)
getSaveDefs _ [] acc _ = pure acc
getSaveDefs scratch (n :: ns) acc defs
    = do Just gdef <- lookupCtxtExact n (gamma defs)
              | Nothing => getSaveDefs scratch ns acc defs -- 'n' really should exist though!
         -- No need to save builtins
         case definition gdef of
              Builtin _ => getSaveDefs scratch ns acc defs
              _ => do range <- captureRange scratch (writeGlobal {b = scratch} (gamma defs) gdef)
                      getSaveDefs scratch ns (MkSavedDef (fullname gdef) range :: acc) defs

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

-- Stream finalized binary segments to a private sibling temp file and publish
-- atomically via POSIX rename so aborted writes never leave a partial TTC on disk.
writeSegmentsAtomic : (fname : String) -> List Binary -> IO (Either FileError ())
writeSegmentsAtomic fname segs = do
  pid <- getPID
  let tmp = fname ++ ".tmp." ++ show pid
  Right f <- openFile tmp WriteTruncate
    | Left err => pure (Left err)
  res <- writeAll f segs
  closeFile f
  case res of
    Left err => do
      ignore (removeFile tmp)
      pure (Left err)
    Right () => do
      let mvCmd = "/bin/mv -f -- " ++ escapeArg tmp ++ " " ++ escapeArg fname
      Right proc <- popen mvCmd Read
        | Left err => do ignore (removeFile tmp); pure (Left err)
      rc <- pclose proc
      if rc == 0
        then pure (Right ())
        else do ignore (removeFile tmp); pure (Left (GenericFileError rc))
  where
    writeAll : File -> List Binary -> IO (Either FileError ())
    writeAll _ [] = pure (Right ())
    writeAll f (seg :: rest)
        = if seg.used <= 0
             then writeAll f rest
             else do Right () <- writeBufferData f seg.buf 0 seg.used
                           | Left (err, _) => pure (Left err)
                     writeAll f rest

encodeTTCWithKey : (HasNames extra, TTC extra) =>
                   {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   extra -> BuildKey -> Bool -> Core (List Binary)
encodeTTCWithKey extradata bkey hadWarnings
    = do saveMetas
         defs <- get Ctxt
         ust <- get UST
         sp <- initSpelling
         scratch <- initBinaryS 65536
         gdefs <- getSaveDefs scratch (savedNames defs) [] defs
         let totalReq = defs.options.session.totalReq
         let scratchExtent = case gdefs of
                               []     => 0
                               d :: _ => d.payload.end
         body <- initBinaryS (scratchExtent + 32768)
         writeTTCFile body (MkScratch scratch)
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

         written <- freezeBinary body
         tables <- initBinaryS 16384
         putTables {b = tables} sp
         tablesBin <- freezeBinary tables
         spellings <- initBinaryS 16384
         putSpellings {b = spellings} sp
         spellingsBin <- freezeBinary spellings
         let payloadBytes = spellingsBin.used + tablesBin.used + written.used
         slices <- coreLift $ do
           s1 <- slice spellingsBin.buf 0 spellingsBin.used
           s2 <- slice tablesBin.buf 0 tablesBin.used
           s3 <- slice written.buf 0 written.used
           pure (catMaybes [s1, s2, s3])
         payloadDigest <- coreLift (hashRawSlices slices)
         head <- initBinaryS 128
         writeTTCHead {b = head} (MkTTCHead totalReq bkey hadWarnings payloadBytes payloadDigest)
         headBin <- freezeBinary head
         pure [headBin, spellingsBin, tablesBin, written]

||| Tables, byte offsets and lazy definitions belong to one image. Replacing
||| that image invalidates them even when the module number stays the same.
replaceImage : ModuleNumber -> Maybe CheckedFile -> ModuleFiles -> ModuleFiles
replaceImage m image =
    { found $= maybe (delete m.number) (insert m.number) image
    , identified $= delete m.number
    , reached $= delete m.number }

||| Encode a checked module into an immutable in-memory TTC `Binary` image.
export
buildSessionTTC : (HasNames extra, TTC extra) =>
                  {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                  extra -> BuildKey -> Bool -> Core Binary
buildSessionTTC extra bkey hadWarnings
    = do parts <- encodeTTCWithKey extra bkey hadWarnings
         buffer <- initBinaryS (sum (map (.used) parts))
         traverse_ (appendRaw {b = buffer}) parts
         image <- freezeBinary buffer
         pure ({ loc := 0 } image)

||| Install an immutable in-memory TTC `Binary` image into the current session.
export
installSessionTTC : {auto c : Ref Ctxt Defs} ->
                    ModuleIdent -> String -> Binary -> Core ()
installSessionTTC name path image
    = do defs <- get Ctxt
         m <- moduleNumber defs.files name
         let checked = MkCheckedFile (InSession path ({ loc := 0 } image)) InBuild m
         update Files @{defs.files} (replaceImage m (Just checked))

||| Register a verified on-disk TTC file in the current session, invalidating
||| any stale cached tables or lazy definitions for `name`.
export
registerDiskTTC : {auto c : Ref Ctxt Defs} ->
                  ModuleIdent -> String -> Core ()
registerDiskTTC name path
    = do defs <- get Ctxt
         m <- moduleNumber defs.files name
         let checked = MkCheckedFile (OnDisk path) InBuild m
         update Files @{defs.files} (replaceImage m (Just checked))

||| Atomically publish a checked module's TTC file to disk with its KT128
||| input `BuildKey` and full payload integrity digest.
export
writeToTTCWithKey : (HasNames extra, TTC extra) =>
                    {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    extra -> (sourceFileName : String) ->
                    ModuleNumber -> (ttcFileName : String) ->
                    BuildKey -> Bool -> Core ()
writeToTTCWithKey extradata sourceFileName m ttcFileName bkey hadWarnings
    = do log "ttc.write" 5 $ "Writing " ++ ttcFileName
         parts <- encodeTTCWithKey extradata bkey hadWarnings
         defs <- get Ctxt
         Right () <- coreLift $ writeSegmentsAtomic ttcFileName parts
               | Left err => throw (InternalError (ttcFileName ++ ": " ++ show err))
         update Files @{defs.files} (replaceImage m Nothing)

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

||| A new alias needs the definitions again, but only the first import
||| installs the module's hints. Every alias also installs the real names.
data ImportStep = FirstImport | NewAlias | VisibilityOnly

importStep : ModuleIdent -> Maybe Namespace -> List Loaded -> ImportStep
importStep name alias = scan FirstImport
  where
    scan : ImportStep -> List Loaded -> ImportStep
    scan step [] = step
    scan step (l :: ls) =
      if l.ident /= name then scan step ls
      else case alias of
        Nothing => VisibilityOnly
        Just ns => if l.readAs == ns then VisibilityOnly else scan NewAlias ls

||| The loader has already excluded exact repeats. Retain the local source
||| facts from the same image as the definitions, in import order.
export
readTTCAs : TTC extra =>
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            Bool -> -- set nested namespaces (for records, to use at the REPL)
            FC ->
            ModuleIdent -> Bool -> Namespace -> CheckedFile ->
            Core (Loaded, extra, List Import)
readTTCAs nestedns loc modNS reexp importAs checked
    = do defs <- get Ctxt
         bin <- openInterface checked.file
         hdr <- readPrefix defs.files defs.gamma.idents checked bin
         ex <- decodeBlob hdr.ids hdr.blob
         let localSource = case checked.foundIn of
                             InBuild => Just (hdr.uses, hdr.spelling)
                             _ => Nothing
             loading = MkLoaded modNS reexp importAs localSource
         put Ctxt ({ allImported $= (loading ::) } defs)
         -- If a module the context imports reached it, it is imported now.
         coreLift (modifyIORef defs.gamma.unimported (importedHere (miAsNamespace modNS)))

         let as = if importAs == miAsNamespace modNS
                     then Nothing
                     else Just importAs
         case importStep modNS as (allImported defs) of
            VisibilityOnly => pure (loading, ex, [])
            step => do
               ttc <- readBody bin hdr ex
               traverse_ (addGlobalDef modNS checked.numbered hdr.ids as) (context ttc)
               setNS (currentNS ttc)
               when nestedns $ setNestedNS (nestedNS ttc)
               case step of
                 FirstImport => do
                    case (localSource, hdr.spelling.holes) of
                      (Just _, _) => pure ()
                      (_, []) => pure ()
                      (_, sites) => update Ctxt { externalHoleSites $= (sites ++) }
                    traverse_ (addTypeHint loc) (typeHints ttc)
                    traverse_ addAutoHint (autoHints ttc)
                    -- Set up pair/rewrite etc names
                    updatePair (pairnames ttc)
                    updateRewrite (rewritenames ttc)
                    updatePrims (primnames ttc)
                 _ => pure ()

               when (not reexp) clearSavedHints
               resetFirstEntry

               update UST { nextName := nextVar ttc }
               pure (loading, ex, hdr.dependencies)

||| Validate a TTC file's magic, format version, exact byte length, and raw
||| KT128 payload integrity digest before trusting its stored `BuildKey`.
export
readTTCHeadInfo : {auto c : Ref Ctxt Defs} ->
                  (fileName : String) ->
                  Core (Maybe TTCHeadInfo)
readTTCHeadInfo fileName
    = do Right buffer <- coreLift $ readFromFile fileName
            | Left _ => pure Nothing
         b <- openBinary buffer
         catch (do
           hd <- readTTCHead {b} fileName
           at <- getLoc {b}
           let remBytes = buffer.used - at
           if hd.headPayloadBytes < 0 || remBytes /= hd.headPayloadBytes
             then pure Nothing
             else do
               Just sl <- coreLift (slice buffer.buf at hd.headPayloadBytes)
                 | Nothing => pure Nothing
               gotDig <- coreLift (hashRawSlices [sl])
               if gotDig == hd.headPayloadDigest
                 then pure (Just (MkTTCHeadInfo hd.headTotalReq (Just hd.headBuildKey) hd.headHadWarnings True))
                 else pure Nothing)
           (\_ => pure Nothing)
