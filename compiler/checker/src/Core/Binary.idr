-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
||| Reading and writing 'Defs' from/to a binary file. In order to be saved, a
||| name must have been flagged using 'toSave'. (Otherwise we'd save out
||| everything, not just the things in the current file).
module Core.Binary

import public Core.Binary.Checked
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
import Data.List
import Data.Maybe
import Data.SortedMap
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
ttcVersion = 1_2026_12_25_01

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

-- Names become portable on write. On read they resolve only when their
-- definitions enter the receiving context, never in the serialized file.
portable : HasNames e => Context -> TTCFile ctx e -> Core (TTCFile ctx e)
portable gam file = do
    autos <- traverse (\(n, b) => pure (!(full gam n), b)) file.autoHints
    hints <- traverse (\(n, m, b) => pure (!(full gam n), !(full gam m), b)) file.typeHints
    pure $ { autoHints := autos, typeHints := hints,
             pairnames := !(fullPair gam file.pairnames),
             rewritenames := !(fullRW gam file.rewritenames),
             primnames := !(fullPrim gam file.primnames),
             extraData := !(full gam file.extraData) } file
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


||| The value a blob of a file holds, its identifiers, names and locations
||| read by their numbers in the file's tables.
decodeBlob : TTC a => FileTables -> Binary -> Core a
decodeBlob tables blob
    = do b <- openBinary blob
         fromBuf {ids = tables}

putDigest : {auto b : BinCursor} -> Digest -> Core ()
putDigest {b} d = writeFixed b 32 (\buf, loc => ignore (writeDigest buf loc d))

||| The checksum covers the build key, warning state and dependencies
||| together with the definitions. Only framing precedes it.
writeTTCHead : {auto b : BinCursor} -> Int -> Digest -> Core ()
writeTTCHead len digest
    = do sp <- emptySpelling
         putText "TT2"
         toBuf @{Wasteful} ttcVersion
         toBuf @{Wasteful} len
         putDigest digest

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

-- Checking edges does not install the dependency's tables or definitions.
writeDepDigests : {auto b : BinCursor} -> List (ModuleIdent, Digest) -> Core ()
writeDepDigests ds
    = do putCompactInt (cast (length ds))
         traverse_ writeOne ds
  where
    writeOne : (ModuleIdent, Digest) -> Core ()
    writeOne (m, d) = do
      let parts = unsafeUnfoldModuleIdent m
      putCompactInt (cast (length parts))
      traverse_ (putText . (.text)) parts
      putDigest d

readDepDigests : {auto b : BinCursor} -> {auto ids : Ref Interned Idents} ->
                 Core (List (ModuleIdent, Digest))
readDepDigests
    = do n <- getCompactInt
         when (n < 0) $ corrupt "depDigests length"
         table <- get Interned
         (ds, table') <- go (integerToNat (cast n)) table []
         put Interned table'
         pure ds
  where
    readParts : Nat -> Idents -> List Ident -> Core (List Ident, Idents)
    readParts Z tbl acc = pure (reverse acc, tbl)
    readParts (S k) tbl acc = do
      t <- getText
      let (i, tbl') = internIn t tbl
      readParts k tbl' (i :: acc)

    go : Nat -> Idents -> List (ModuleIdent, Digest) -> Core (List (ModuleIdent, Digest), Idents)
    go Z tbl acc = pure (reverse acc, tbl)
    go (S k) tbl acc = do
      pn <- getCompactInt
      when (pn <= 0) $ corrupt "depDigests module"
      (parts, tbl') <- readParts (integerToNat (cast pn)) tbl []
      d <- getDigest
      go k tbl' ((unsafeFoldModuleIdent parts, d) :: acc)

writeTTCFile : (HasNames extra, TTC extra) =>
               {auto c : Ref Ctxt Defs} -> {auto sp : Spelling} ->
               BinCursor -> ScratchBuf -> TTCFile (List SavedDef) extra -> Core ()
writeTTCFile b (MkScratch scratch) file_in
      = do file <- portable (!(get Ctxt)).gamma file_in
           toBuf {b} (imported file)
           toBuf {b} (pragmaUses file)
           toBuf {b} (sourceSpelling file)
           -- The extra data is a blob of its own, so that a reader that
           -- does not know its type passes over it (`moduleFile`).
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

||| A file read whole and checked. Its body is read where it is first needed
||| (`moduleFile`), so a file only its key is asked of costs its head.
export
openTTC : Ref Interned Idents -> TTCSource -> Core (CheckedTTC TTCHead ModuleFile)
openTTC idents src
    = do raw <- bytesOf src
         checkTTC ttcVersion (sourcePath src) raw $ \b =>
           do ignore (fromBuf {a = TotalReq} {ids = noFileTables})
              key <- getDigest
              warned <- fromBuf {ids = noFileTables}
              MkTTCHead key warned <$> readDepDigests {ids = idents}
  where
    bytesOf : TTCSource -> Core Binary
    bytesOf (InSession _ image) = pure image
    bytesOf (OnDisk fname)
        = do Right bytes <- coreLift $ readFromFile fname
               | Left err => throw (InternalError (fname ++ ": " ++ show err))
             pure bytes

readBody : Ref Interned Idents -> ModuleNumber -> TTCHead -> BinCursor -> Core ModuleFile
readBody idents m head b
    = do tables <- getTables !(getSpellings {ids = idents})
         deps <- the (Core (List Import)) fromBuf
         unless (reverse (map (.path) deps) == map fst head.headDepDigests) (corrupt "TTC import edges")
         uses <- fromBuf
         spelling <- fromBuf
         blob <- fromBuf
         defs <- the (Core (List (Name, Binary))) fromBuf
         autohs <- fromBuf
         typehs <- fromBuf
         nextv <- fromBuf
         cns <- fromBuf
         nns <- fromBuf
         pns <- fromBuf
         rws <- fromBuf
         prims <- fromBuf
         pure (MkModuleFile tables deps uses spelling blob
                 (map (\(n, bin) => (n, Coded m n tables bin)) defs)
                 autohs typehs nextv cns nns pns rws prims)

||| A module's TTC file, read once a session. A module it imports may have
||| been made since, so each reader's file must still have the settled keys.
export
moduleFile : Ref Files ModuleFiles -> Ref Interned Idents -> CheckedFile -> Core ModuleFile
moduleFile files idents found
    = do known <- get Files @{files}
         let m = found.numbered
         file <- maybe (openTTC idents found.file) pure (lookup m.number known.images)
         let head = ttcHead file
         unless (join (lookup m.number known.settled) == Just head.headKey
                 && all (\(d, key) => settledKey known d == Just key) head.headDepDigests) $
           throw (GenericMsg EmptyFC (sourcePath found.file ++ " changed after it was verified; build again"))
         (body, file) <- ttcBody file (readBody idents m head)
         update Files @{files} { images $= insert m.number file }
         pure body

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
                   extra -> BuildKey -> List (ModuleIdent, Digest) -> Bool -> Core (List Binary)
encodeTTCWithKey extradata bkey depDigs hadWarnings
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
         depDigsBuf <- initBinaryS 256
         unless (reverse (map (.path) (imported defs)) == map fst depDigs) (corrupt "unchecked import edges")
         toBuf {b = depDigsBuf} totalReq
         putDigest {b = depDigsBuf} (buildKeyDigest bkey)
         toBuf {b = depDigsBuf} hadWarnings
         writeDepDigests {b = depDigsBuf} depDigs
         depDigsBin <- freezeBinary depDigsBuf
         let payloadBytes = depDigsBin.used + spellingsBin.used + tablesBin.used + written.used
         let parts = [depDigsBin, spellingsBin, tablesBin, written]
         Just slices <- coreLift (sequence <$> traverse (\p => slice p.buf 0 p.used) parts)
           | Nothing => corrupt "TTC payload slice"
         payloadDigest <- coreLift (hashRawSlices slices)
         head <- initBinaryS 128
         writeTTCHead {b = head} payloadBytes payloadDigest
         headBin <- freezeBinary head
         pure (headBin :: parts)

||| Tables, byte offsets and lazy definitions belong to one image. Replacing
||| that image invalidates them even when the module number stays the same.
||| A snapshot makes a module once, before all that import it, so its key
||| settles here and no settled module is above it.
replaceImage : CheckedFile -> BuildKey -> ModuleFiles -> ModuleFiles
replaceImage image key files =
    let m = image.numbered in
    let files = { found $= insert m.number image
                , images $= delete m.number
                , settled $= insert m.number (Just (buildKeyDigest key)) } files in
    case lookup m.number files.importsOf of
         Nothing => files
         Just _ => { importsOf := empty, holders := empty, clashes := [] } files

||| Encode a checked module into an immutable in-memory TTC `Binary` image.
export
buildSessionTTC : (HasNames extra, TTC extra) =>
                  {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                  extra -> BuildKey -> List (ModuleIdent, Digest) -> Bool -> Core Binary
buildSessionTTC extra bkey depDigs hadWarnings
    = do parts <- encodeTTCWithKey extra bkey depDigs hadWarnings
         buffer <- initBinaryS (sum (map (.used) parts))
         traverse_ (appendRaw {b = buffer}) parts
         image <- freezeBinary buffer
         pure ({ loc := 0 } image)

||| Install an immutable in-memory TTC `Binary` image into the current session.
export
installSessionTTC : {auto c : Ref Ctxt Defs} ->
                    ModuleIdent -> String -> BuildKey -> Binary -> Core ()
installSessionTTC name path key image
    = do defs <- get Ctxt
         m <- moduleNumber defs.files name
         let checked = MkCheckedFile (InSession path ({ loc := 0 } image)) InBuild m
         update Files @{defs.files} (replaceImage checked key)

||| Register an on-disk TTC file in the current session as it was read and
||| checked, in place of what the session held of `name`.
export
registerDiskTTC : {auto c : Ref Ctxt Defs} ->
                  ModuleIdent -> String -> CheckedTTC TTCHead ModuleFile -> Core ()
registerDiskTTC name path file
    = do defs <- get Ctxt
         m <- moduleNumber defs.files name
         let checked = MkCheckedFile (OnDisk path) InBuild m
         update Files @{defs.files} (replaceImage checked (buildKeyFromDigest (ttcHead file).headKey))
         update Files @{defs.files} { images $= insert m.number file }

||| Atomically publish a checked module's TTC file to disk with its KT128
||| input `BuildKey` and full payload integrity digest.
export
writeToTTCWithKey : (HasNames extra, TTC extra) =>
                    {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    extra -> (sourceFileName : String) ->
                    ModuleNumber -> (ttcFileName : String) ->
                    BuildKey -> List (ModuleIdent, Digest) -> Bool -> Core ()
writeToTTCWithKey extradata sourceFileName m ttcFileName bkey depDigs hadWarnings
    = do log "ttc.write" 5 $ "Writing " ++ ttcFileName
         parts <- encodeTTCWithKey extradata bkey depDigs hadWarnings
         defs <- get Ctxt
         Right () <- coreLift $ writeSegmentsAtomic ttcFileName parts
               | Left err => throw (InternalError (ttcFileName ++ ": " ++ show err))
         update Files @{defs.files} (replaceImage (MkCheckedFile (OnDisk ttcFileName) InBuild m) bkey)

addGlobalDef : {auto c : Ref Ctxt Defs} ->
               (modns : ModuleIdent) -> (importAs : Maybe Namespace) ->
               (Name, ContextEntry) -> Core ()
addGlobalDef modns asm (n, def)
    = do defs <- get Ctxt
         codedentry <- lookupContextEntry n (gamma defs)
         entry <- maybe (pure Nothing)
                        (\ p => do x <- decode (gamma defs) KeepsCoded (snd p)
                                   pure (Just x))
                        codedentry
         unless (maybe False (isDefined . definition) entry) $
           ignore $ writeEntry n def

         whenJust asm $ \ as => addContextAlias (asName modns as n) n

foundFile : {auto c : Ref Ctxt Defs} -> ModuleIdent -> Core CheckedFile
foundFile m
    = do defs <- get Ctxt
         number <- moduleNumber defs.files m
         Just checked <- lookup number.number . (.found) <$> get Files @{defs.files}
           | Nothing => throw (ModuleNotFound emptyFC m)
         pure checked

-- Whether a module imports another, itself or through what it imports.
reads : ModuleFiles -> ModuleIdent -> ModuleIdent -> Bool
reads files from to = go empty [from]
  where
    go : SortedMap ModuleIdent () -> List ModuleIdent -> Bool
    go seen [] = False
    go seen (m :: ms)
        = if isJust (lookup m seen) then go seen ms else
          let next = fromMaybe [] (lookup m files.numbers >>= \k => lookup k.number files.importsOf) in
              elem to next || go (insert m () seen) (next ++ ms)

-- Adds the names a module's file holds to the session's `holders`, once a
-- session and after those of the modules it imports. Another module that
-- holds one is read by this one, which defines what that one declares; or
-- both hold a copy of one hole (`saveMetas`), of a module both read; or the
-- name has two definitions.
holdNames : {auto c : Ref Ctxt Defs} -> ModuleIdent -> Core ()
holdNames m
    = do checked <- foundFile m
         defs <- get Ctxt
         files <- get Files @{defs.files}
         let Nothing = lookup checked.numbered.number files.importsOf
           | Just _ => pure ()
         file <- moduleFile defs.files defs.gamma.idents checked
         let imports = map path file.imports
         traverse_ holdNames imports
         update Files @{defs.files} { importsOf $= insert checked.numbered.number imports }
         traverse_ (hold defs) (filter (isJust . userNameRoot) (map fst file.definitions))
  where
    isHoleOf : Defs -> Name -> ModuleIdent -> Core Bool
    isHoleOf defs n o
        = do checked <- foundFile o
             file <- moduleFile defs.files defs.gamma.idents checked
             def <- traverseOpt (decode defs.gamma KeepsCoded) (lookup n file.definitions)
             pure $ case definition <$> def of
                         Just (Hole {}) => True
                         _ => False

    hold : Defs -> Name -> Core ()
    hold defs n
        = do files <- get Files @{defs.files}
             let others = fromMaybe [] (lookup n files.holders)
             traverse_ (\o => unless (reads files m o) $
                 do let both = filter (\h => reads files m h && reads files o h) others
                    False <- anyM (isHoleOf defs n) both
                      | True => pure ()
                    update Files @{defs.files} { clashes $= ((n, m, o) ::) }) others
             update Files @{defs.files} { holders $= insert n (m :: others) }

||| Takes `imports` and all they import in turn as the checked module's
||| program, and refuses it where two of them define one name.
export
holdProgram : {auto c : Ref Ctxt Defs} -> FC -> List ModuleIdent -> Core ()
holdProgram loc imports
    = do traverse_ holdNames imports
         defs <- get Ctxt
         files <- get Files @{defs.files}
         let program = closure files empty imports
         put Ctxt ({ gamma $= { program := program, holders := files.holders } } defs)
         let within = \m => isJust (lookup m program)
         let clashes = filter (\(_, m, o) => within m && within o) files.clashes
         whenJust (head' (sortBy (\x, y => contentOrder (fst x) (fst y)) clashes)) $ \(n, m, o) =>
           throw (GenericMsg loc (show n ++ " is defined in both " ++ min (show m) (show o)
                                  ++ " and " ++ max (show m) (show o)))
  where
    closure : ModuleFiles -> SortedMap ModuleIdent () -> List ModuleIdent -> SortedMap ModuleIdent ()
    closure files seen [] = seen
    closure files seen (m :: ms)
        = if isJust (lookup m seen) then closure files seen ms else
          let next = fromMaybe [] (lookup m files.numbers >>= \k => lookup k.number files.importsOf) in
              closure files (insert m () seen) (next ++ ms)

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
         file <- moduleFile defs.files defs.gamma.idents checked
         ex <- decodeBlob file.tables file.syntax
         let localSource = case checked.foundIn of
                             InBuild => Just (file.uses, file.spelling)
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
               traverse_ (addGlobalDef modNS as) file.definitions
               resetFirstEntry
               setNS file.inside
               when nestedns $ setNestedNS file.nested
               case step of
                 FirstImport => do
                    case (localSource, file.spelling.holes) of
                      (Just _, _) => pure ()
                      (_, []) => pure ()
                      (_, sites) => update Ctxt { externalHoleSites $= (sites ++) }
                    traverse_ (addTypeHint loc) file.hints
                    traverse_ addAutoHint file.autos
                    -- Set up pair/rewrite etc names
                    updatePair file.pairs
                    updateRewrite file.rewrites
                    updatePrims file.prims
                 _ => pure ()

               when (not reexp) clearSavedHints

               update UST { nextName := file.nextVar }
               pure (loading, ex, file.imports)

||| A file read and checked, for local reuse or an installed dependency, or
||| nothing where it cannot be.
export
verifyTTCSource : Ref Interned Idents -> TTCSource -> Core (Maybe (CheckedTTC TTCHead ModuleFile))
verifyTTCSource idents src = catch (Just <$> openTTC idents src) (\_ => pure Nothing)
