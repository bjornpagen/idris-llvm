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
import Core.Coverage
import Core.Env
import Core.Normalise
import public Core.Identity
import Core.Options
import Core.TTC
import Core.Termination.References
import Core.UnifyState
import Hash.KT128.Raw
import Idris.Syntax.Pragmas

import Data.Buffer
import Data.SortedMap
import System
import System.Escape
import System.File
import System.File.Buffer
import System.File.Process

import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.WithDefault

import public Libraries.Utils.Binary

%default covering

record TTCFile ctx extra where
  constructor MkTTCFile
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
decodeBlob tables blob = readWhole "blob" blob (\b => fromBuf {ids = tables})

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
    = do toBuf (foldl (\n, _ => n + 1) (the Int 0) defs)
         traverse_ (\(MkSavedDef nm payload) => do toBuf nm; appendScratchRange src payload) defs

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
         fits "depDigests length" n
         table <- get Interned
         (ds, table') <- go (integerToNat (cast n)) table []
         put Interned table'
         pure ds
  where
    go : Nat -> Idents -> List (ModuleIdent, Digest) -> Core (List (ModuleIdent, Digest), Idents)
    go Z tbl acc = pure (reverse acc, tbl)
    go (S k) tbl acc = do
      pn <- getCompactInt
      when (pn <= 0) $ corrupt "depDigests module"
      fits "depDigests module" pn
      (parts, tbl') <- internTexts (integerToNat (cast pn)) tbl []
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

||| Read the dependency names in the same context that will open the body.
export
decodeImage : Ref Interned Idents -> VerifiedBytes Core.Identity.ttcVersion -> Core (CheckedTTC TTCHead ModuleFile)
decodeImage idents image = decodeTTC image $ \b =>
           do ignore (fromBuf {a = TotalReq} {ids = noFileTables})
              key <- getDigest
              warned <- fromBuf {ids = noFileTables}
              MkTTCHead key warned <$> readDepDigests {ids = idents}

||| A file read whole and checked. Its body is read where it is first needed
||| (`moduleFile`), so a file only its key is asked of costs its head.
export
openTTC : Ref Interned Idents -> TTCSource -> Core (CheckedTTC TTCHead ModuleFile)
openTTC idents src
    = do raw <- bytesOf src
         decodeImage idents !(checkTTC ttcVersion (sourcePath src) raw)
  where
    bytesOf : TTCSource -> Core Binary
    bytesOf (InSession _ image) = pure image
    bytesOf (OnDisk fname)
        = do Right bytes <- coreLift $ readFromFile fname
               | Left err => throw (FileErr fname err)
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
         refs <- coreLift (newIORef IntMap.empty)
         let origin = MkFileOrigin m head.headKey tables refs
         pure (MkModuleFile tables deps uses spelling blob
                 (map (\(n, bin) => (n, Coded origin n bin)) defs)
                 autohs typehs nextv cns nns pns rws prims)

||| A module's TTC file, read once a session. A module it imports may have
||| been made since, so each reader's file must still have the settled keys.
export
moduleFile : Ref Files ModuleFiles -> Ref Interned Idents -> CheckedFile -> Core ModuleFile
moduleFile files idents found
    = do known <- get Files @{files}
         let m = checkedNumber found
             src = checkedSource found
             origin = checkedOrigin found
         Just reg <- pure (lookup m.number known.found)
           | Nothing => throw (ModuleNotFound EmptyFC m.moduleName)
         unless (sameFound origin (checkedOrigin reg)
                 && sourcePath src == sourcePath (checkedSource reg)) $
           corrupt "TTC checked file origin mismatch"
         file <- maybe (openTTC idents src) pure (lookup m.number known.images)
         let head = ttcHead file
         unless (map (.number) (SortedMap.lookup m.moduleName known.numbers) == Just m.number
                 && join (lookup m.number known.settled) == Just head.headKey
                 && all (\(d, key) => settledKey known d == Just key) head.headDepDigests) $
           throw (GenericMsg EmptyFC (sourcePath src ++ " changed after it was verified; build again"))
         (body, file) <- ttcBody file (readBody idents m head)
         -- A local executable may declare Main under its source name.
         unless (body.inside == miAsNamespace m.moduleName ||
                 (case origin of InBuild => body.inside == mainNS; _ => False)) (corrupt "TTC module identity")
         update Files @{files} { images $= insert m.number file }
         pure body

-- An unknown is this session's own, numbered by it, so a file holds none. A
-- term no larger than its use stands in its place: its solution, where that
-- is one name, variable or constant under the binders of its environment, and
-- otherwise the name of a definition the file gives once, whose body the
-- solution is. A solution used twice by the next, and so on, would double
-- with each if it were copied. An open unknown is a goal (`Hole`) of its name
-- and type.

||| What stands for an unknown in the file, once it is known.
data Settled = BeingFilled | StoodForBy ClosedTerm

record Filling where
  constructor MkFilling
  settled : MetaMap Settled
  -- What the file declares for unknowns, by name.
  declared : NameMap GlobalDef
  -- Those of them whose types may still name unknowns.
  unwritten : List GlobalDef

data Unknowns : Type where

||| Whether a solution can stand in every place its unknown does: it is one
||| node, under the binders of the unknown's environment, so putting it there
||| keeps at most one of the arguments and copies none.
isAtom : (ambient : Nat) -> Term vs -> Bool
isAtom (S k) (Bind _ _ (Lam {}) sc) = isAtom k sc
isAtom _ (Local {}) = True
isAtom _ (Ref {}) = True
isAtom _ (PrimVal {}) = True
isAtom _ (TType {}) = True
isAtom _ (Erased _ (Dotted _)) = False
isAtom _ (Erased {}) = True
isAtom _ _ = False

||| A term with what stands for each settled unknown in its place.
withSolutions : MetaMap Settled -> Term vs -> Term vs
withSolutions known tm = fromMaybe tm (mapTermOpt solution tm)
  where
    solution : {0 outer : Scope} -> SizeOf outer -> Term (outer ++ vs) -> Maybe (Term (outer ++ vs))
    solution _ (Meta fc _ i args) = case lookup i known of
      Just (StoodForBy soln) => Just (expandMeta fc soln (map (withSolutions known) args))
      _ => Nothing
    -- A name its clause has bound names nothing outside the clause.
    solution _ (As _ _ (Meta _ (PV _ _) _ _) p) = Just (withSolutions known p)
    solution _ _ = Nothing

||| The verdicts of a solution's definition, which no check has met: those of
||| what it uses outside an assertion. It calls itself through none of them,
||| as no solution names its own unknown.
solutionTotality : {auto c : Ref Ctxt Defs} -> NameMap GlobalDef -> GlobalDef -> Core Totality
solutionTotality declared d = do
  used <- mapMaybeM (\n => maybe (lookupReached n) (pure . Just) (lookup n declared)) (unasserted d)
  let verdicts = map (\u => (u.fullname, asPromised u)) used
  inBlocks <- traverse (getNonCoveringRefs d.location . fullname) (filter (caseFn . fullname) used)
  pure (MkTotality (ending verdicts) (covered (mapMaybe uncovered verdicts ++ concat inBlocks)))
  where
    uncovered : (Name, Totality) -> Maybe Name
    uncovered (_, MkTotality _ IsCovering) = Nothing
    uncovered (n, _) = Just n

    covered : List Name -> Covering
    covered [] = IsCovering
    covered ns = NonCoveringCall ns

    endless : (Name, Totality) -> Maybe Name
    endless (n, MkTotality (NotTerminating _) _) = Just n
    endless _ = Nothing

    unjudged : (Name, Totality) -> Bool
    unjudged (_, MkTotality Unchecked _) = True
    unjudged _ = False

    ending : List (Name, Totality) -> Terminating
    ending verdicts = case mapMaybe endless verdicts of
      [] => if any unjudged verdicts then Unchecked else IsTerminating
      ns => NotTerminating (BadCall ns)

parameters {auto c : Ref Ctxt Defs} {auto u : Ref UST UState} {auto k : Ref Unknowns Filling} (aTotal : Name)
  mutual
    filled : Term vs -> Core (Term vs)
    filled tm = case foldMetas (\_, i, is => i :: is) (the (List MetaId) []) tm of
      [] => pure tm
      is => do
        traverse_ settle is
        pure (withSolutions (settled !(get Unknowns)) tm)

    settle : MetaId -> Core ()
    settle i = do
      Nothing <- lookup i . settled <$> get Unknowns
        | Just BeingFilled => throw (InternalError "an unknown's solution names the unknown")
        | Just _ => pure ()
      Just entry <- lookupMeta i
        | Nothing => throw (InternalError "a saved term names an unknown never made")
      let Just soln = metaSolutionTerm entry
        | Nothing => case entry.kind of
            MetaGuess {} => throw (InternalError ("Cannot serialize unresolved Guess for " ++ show entry.name))
            _ => declare entry entry.name Hole
      note BeingFilled
      soln <- filled soln
      if isAtom entry.ambient soln then note (StoodForBy soln) else do
        -- A pattern's variable names its unknown in each clause that has it.
        name <- case entry.name of
          NS _ (MN {}) => pure entry.name
          n => genMVName n
        declare entry name (PMDef (MkPMDefInfo entry.transparent True) Scope.empty (LiveBody (STerm 0 soln) []))
      where
        note : Settled -> Core ()
        note s = update Unknowns { settled $= insert i s }

        declare : MetaEntry -> Name -> Def -> Core ()
        declare e name def = do
          known <- declared <$> get Unknowns
          let d = newDef e.loc name e.rig Scope.empty e.type (specified Public) def
          d <- case def of
            PMDef _ _ (LiveBody tree _) => do
              let d = { refersToM := Just (NameMap.toList (CaseTree.addRefs aTotal empty tree)) } d
              pure ({ totality := !(solutionTotality known d) } d)
            _ => pure d
          update Unknowns { declared $= insert name d, unwritten $= (d ::) }
          note (StoodForBy (Ref e.loc Func name))

||| A definition as its file holds it. What it refers to is taken again from
||| its filled tree, since an unknown may be solved after its tree is made; of
||| the clauses, only a case block's are written (`frozenClauses`), and an
||| unknown only another's hold is not the file's.
filledDef : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> {auto k : Ref Unknowns Filling} ->
            (aTotal : Name) -> GlobalDef -> Core GlobalDef
filledDef atotal d = do
  type <- filled atotal d.type
  covers <- case d.totality.isCovering of
    MissingCases ts => MissingCases <$> traverse (filled atotal) ts
    covers => pure covers
  let d = { type := type, totality.isCovering := covers } d
  let PMDef info args body = d.definition | _ => pure d
  tree <- traverseTerms @{Applicative.CORE} pure (filled atotal) !(treeOf body)
  let refs = NameMap.toList (CaseTree.addRefs atotal empty tree)
  body <- case body of
    PendingCase _ cs => PendingCase tree <$> traverse filledClause cs
    LiveBody _ cs => LiveBody tree <$> traverse filledClause (if caseFn d.fullname then cs else [])
    stored => pure stored
  pure ({ definition := PMDef info args body, refersToM $= map (const refs) } d)
  where
    filledEnv : {0 vs : Scope} -> Env Term vs -> Core (Env Term vs)
    filledEnv [] = pure Env.empty
    filledEnv (b :: env) = pure (!(Prelude.traverse @{%search} @{Applicative.CORE} (filled atotal) b) :: !(filledEnv env))

    filledClause : Clause -> Core Clause
    filledClause (MkClause env lhs rhs unified)
      = [| MkClause (filledEnv env) (filled atotal lhs) (filled atotal rhs) (pure unified) |]

-- Only the module's own definitions are saved: a name an import made stays
-- the import's, though a save asks for it.
getSaveDefs : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> {auto sp : Spelling} ->
              BinCursor -> Name -> Core (List SavedDef)
getSaveDefs scratch atotal = do
  defs <- get Ctxt
  let gam = defs.gamma
  k <- newRef Unknowns (MkFilling empty empty [])
  own <- catMaybes <$> traverse (ownDef gam) (keys defs.toSave)
  -- A reader refuses the source's goals by these, so each is saved, whether
  -- or not a saved term still names it.
  written <- values <$> coreLift (readIORef defs.metas.goals)
  traverse_ (settle atotal) (filter (isLocalMeta defs.metas) written)
  -- A goal's declaration is the module's own where the context has it.
  let mine = foldl (\ns, d => insert d.fullname () ns) (the (NameMap ()) empty) own
  added <- filter (\d => isNothing (lookup d.fullname mine)) <$> declarations
  save gam (sortBy (\a, b => contentOrder a.fullname b.fullname) (own ++ added)) []
  where
    ownDef : {auto k : Ref Unknowns Filling} -> Context -> Name -> Core (Maybe GlobalDef)
    ownDef gam n = do
      Just (Left d) <- lookupBinding n gam | _ => pure Nothing
      case d.definition of
        Builtin _ => pure Nothing
        _ => Just <$> filledDef atotal d

    -- What the file declares for unknowns: the type of one can name others.
    declarations : {auto k : Ref Unknowns Filling} -> Core (List GlobalDef)
    declarations = do
      d :: rest <- unwritten <$> get Unknowns
        | [] => values . declared <$> get Unknowns
      update Unknowns { unwritten := rest }
      type <- filled atotal d.type
      update Unknowns { declared $= insert d.fullname ({ type := type } d) }
      declarations

    save : Context -> List GlobalDef -> List SavedDef -> Core (List SavedDef)
    save _ [] acc = pure acc
    save gam (d :: ds) acc = do
      range <- captureRange scratch (writeGlobal {b = scratch} gam d)
      save gam ds (MkSavedDef d.fullname range :: acc)

-- Stream finalized binary segments to a private sibling temp file and publish
-- atomically via POSIX rename so aborted writes never leave a partial TTC on disk.
-- Includes a per-write nonce so concurrent workers sharing one PID never collide.
writeSegmentsAtomic : (fname : String) -> (nonce : String) -> List Binary -> IO (Either FileError ())
writeSegmentsAtomic fname nonce segs = do
  pid <- getPID
  let tmp = fname ++ ".tmp." ++ show pid ++ "." ++ nonce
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
    = traceCore "checker.ttc.encode" "checker" [] $ do
         defs <- get Ctxt
         sp <- initSpelling
         scratch <- initBinaryS 65536
         atotal <- resolved defs.gamma (NS builtinNS (knownUN Kassert_total))
         gdefs <- traceCore "checker.ttc.definitions" "checker" [] (getSaveDefs scratch atotal)
         let totalReq = defs.options.session.totalReq
         let scratchExtent = case gdefs of
                               []     => 0
                               d :: _ => d.payload.end
         body <- initBinaryS (scratchExtent + 32768)
         writeTTCFile body (MkScratch scratch)
                   (MkTTCFile gdefs
                              (saveAutoHints defs)
                              (saveTypeHints defs)
                              (imported defs)
                              (pragmaUses defs)
                              (sourceSpelling defs)
                              (nextName !(get UST))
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

||| Atomically publish a checked module's TTC file to disk with its KT128
||| input `BuildKey` and full payload integrity digest.
export
writeToTTCWithKey : (HasNames extra, TTC extra) =>
                    {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    extra -> (ttcFileName : String) -> BuildKey -> List (ModuleIdent, Digest) -> Bool -> Core TTCSource
writeToTTCWithKey extradata ttcFileName bkey depDigs hadWarnings
    = do parts <- encodeTTCWithKey extradata bkey depDigs hadWarnings
         traceCore "checker.ttc.write" "checker" [] $ do
           Right () <- coreLift $ writeSegmentsAtomic ttcFileName (toHex (buildKeyDigest bkey)) parts
                 | Left err => throw (InternalError (ttcFileName ++ ": " ++ show err))
           pure (OnDisk ttcFileName)

||| The file of a module this snapshot settled, as every module read is.
export
settledFile : Ref Files ModuleFiles -> FC -> ModuleIdent -> Core CheckedFile
settledFile files loc m
    = maybe (throw (ModuleNotFound loc m)) pure (foundFile !(get Files @{files}) m)

-- Precomputed bottom-up transitive import reachability (replaces separate
-- repeated BFS traversals in `reads` and `closure`).
reachOf : ModuleFiles -> ModuleIdent -> SortedMap ModuleIdent ()
reachOf files m = fromMaybe empty (lookup m files.numbers >>= \k => lookup k.number files.reachable)

unionMap : SortedMap ModuleIdent () -> SortedMap ModuleIdent () -> SortedMap ModuleIdent ()
unionMap base add = foldl (\acc, (k, _) => insert k () acc) base (SortedMap.toList add)

-- Adds the names a module's file holds to the session's `holders`, once a
-- session and after those of the modules it imports. Another module that
-- holds one is read by this one, which defines what that one declares; or the
-- name has two definitions.
holdNames : {auto c : Ref Ctxt Defs} -> ModuleIdent -> Core ()
holdNames m
    = do defs <- get Ctxt
         checked <- settledFile defs.files emptyFC m
         files <- get Files @{defs.files}
         let Nothing = lookup (checkedNumber checked).number files.reachable
           | Just _ => pure ()
         file <- moduleFile defs.files defs.gamma.idents checked
         let imports = map path file.imports
         traverse_ holdNames imports
         after <- get Files @{defs.files}
         let reach = foldl (\acc, imp => insert imp () (unionMap acc (reachOf after imp))) empty imports
         update Files @{defs.files} { reachable $= insert (checkedNumber checked).number reach }
         traverse_ (\(n, _) => when (isJust (userNameRoot n)) (hold defs n)) file.definitions
  where
    hold : Defs -> Name -> Core ()
    hold defs n
        = do files <- get Files @{defs.files}
             let others = fromMaybe [] (lookup n files.holders)
                 mReach = reachOf files m
             traverse_ (\o => unless (isJust (lookup o mReach)) $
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
         let program = foldl (\acc, imp => insert imp () (unionMap acc (reachOf files imp))) empty imports
         put Ctxt ({ gamma $= { program := program, holders := files.holders } } defs)
         let within = \m => isJust (lookup m program)
         let clashes = filter (\(_, m, o) => within m && within o) files.clashes
         let cmpClash : (Name, ModuleIdent, ModuleIdent) -> (Name, ModuleIdent, ModuleIdent) -> Ordering
             cmpClash (n1, m1, o1) (n2, m2, o2) =
               case contentOrder n1 n2 of
                 EQ => compare (min (show m1) (show o1), max (show m1) (show o1))
                               (min (show m2) (show o2), max (show m2) (show o2))
                 ord => ord
         whenJust (head' (sortBy cmpClash clashes)) $ \(n, m, o) =>
           throw (GenericMsg loc (show n ++ " is defined in both " ++ min (show m) (show o)
                                  ++ " and " ++ max (show m) (show o)))

addTypeHint : {auto c : Ref Ctxt Defs} ->
              FC -> (Name, Name, Bool) -> Core ()
addTypeHint fc (tyn, hintn, d)
   = do addHintFor fc tyn hintn d True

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

||| The first import installs the real names and hints. Each new alias
||| adds its spellings, respecting declarations completed by other modules.
data ImportStep = FirstImport | NewAlias | VisibilityOnly

-- The context and the import share one settled image per numbered module.
-- Only the very same coded row can be retained without asking isDefined:
-- a definition would stay, and even a declaration would be replaced by itself.
-- The range distinguishes duplicate names within that image.
sameRow : ImportStep -> ContextEntry -> ContextEntry -> Bool
sameRow NewAlias (Coded (MkFileOrigin m k _ _) n b) (Coded (MkFileOrigin m' k' _ _) n' b') =
  m.number == m'.number && m.moduleName == m'.moduleName && k == k'
    && n == n' && b.loc == b'.loc && b.used == b'.used
sameRow _ _ _ = False

addGlobalDef : {auto c : Ref Ctxt Defs} ->
               ImportStep -> ModuleIdent -> Maybe Namespace -> (Name, ContextEntry) -> Core ()
addGlobalDef step modns asm (n, def) = do
  defs <- get Ctxt
  keep <- case !(lookupContextEntry n defs.gamma) of
    Nothing => pure False
    Just (_, old) => if sameRow step old def
                       then pure True
                       else isDefined . definition <$> decode defs.gamma KeepsCoded old
  unless keep $ ignore (writeEntry n def)
  whenJust asm $ \as => addContextAlias (asName modns as n) n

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
            Core (Loaded, Maybe extra, List Import)
readTTCAs nestedns loc modNS reexp importAs checked
    = do defs <- get Ctxt
         unless (modNS == (checkedNumber checked).moduleName) (corrupt "TTC import identity")
         file <- moduleFile defs.files defs.gamma.idents checked
         let localSource = case checkedOrigin checked of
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
            VisibilityOnly => pure (loading, Nothing, [])
            step => do
               ex <- decodeBlob file.tables file.syntax
               traverse_ (addGlobalDef step modNS as) file.definitions
               next <- getNextEntry
               nextM <- getNextMetaCtxt
               update Ctxt { gamma->firstEntry := next, metas $= withFirstMeta nextM }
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

               update UST { nextName $= max file.nextVar }
               pure (loading, Just ex, file.imports)
