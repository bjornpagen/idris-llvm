-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.ModTree

import Core.Binary
import Core.Directory
import Core.InitPrimitives
import Core.UnifyState

import Idris.Parser
import Idris.ProcessIdr
import Idris.REPL.Common
import Idris.Syntax
import Idris.Syntax.TTC
import Idris.Pretty

import Data.Either
import Data.List1
import Data.String
import Linear.Bytes
import Libraries.Data.IntMap

import System.Directory

import Data.SortedSet

%default covering

-- Header and body are checked against the same bytes. An installed
-- dependency contributes its name to the import list and no build step.
public export
record BuildMod where
  constructor MkBuildMod
  buildFile : String
  buildNS : ModuleIdent
  source : SourceBytes
  imports : List ModuleIdent

export
Show BuildMod where
  show t = buildFile t ++ " [" ++ showSep ", " (map show (imports t)) ++ "]"

data DoneMod : Type where
data BuildOrder : Type where

-- Postorder gives the build order directly. The active path explains a
-- cycle, while a finished module has already contributed its one step.
visit : {auto c : Ref Ctxt Defs} ->
        {auto o : Ref ROpts REPLOpts} ->
        {auto d : Ref DoneMod (SortedSet ModuleIdent)} ->
        {auto b : Ref BuildOrder (List BuildMod)} ->
        List ModuleIdent -> Maybe FileName -> ModuleIdent -> Core ()
visit active supplied name = do
  when (name `elem` active) $ throw (CyclicImports (active ++ [name]))
  done <- get DoneMod
  unless (contains name done) $ do
    Just file <- maybe (projectSource name) (pure . Just) supplied
      | Nothing => pure ()
    (bytes, header) <- readHeader file name
    let deps = map path (imports header)
    when (name `elem` deps) $ coreFail (CyclicImports [name, name])
    traverse_ (visit (name :: active) Nothing) deps
    update BuildOrder (MkBuildMod file name bytes deps ::)
    update DoneMod (insert name)

buildOrder : {auto c : Ref Ctxt Defs} ->
             {auto o : Ref ROpts REPLOpts} ->
             List (ModuleIdent, String) -> Core (List BuildMod)
buildOrder mains
    = do placed <- newRef DoneMod (the (SortedSet ModuleIdent) empty)
         order <- newRef BuildOrder []
         for_ mains $ \(name, file) => visit [] (Just file) name
         pure (reverse !(get BuildOrder))

checkTotalReq : {auto c : Ref Ctxt Defs} ->
                String -> String -> TotalReq -> Core Bool
checkTotalReq sourceFile ttcFile expected
  = catch (do log "totality.requirement" 20 $
                "Reading totalReq from " ++ ttcFile
              Just got <- readTotalReq ttcFile
                | Nothing => pure False
              log "totality.requirement" 20 $ unwords
                [ "Got", show got, "and expected", show expected ++ ":"
                , "we", ifThenElse (got < expected) "should" "shouldn't"
                , "rebuild" ]
              -- if what we got (i.e. what we used when we checked the file the
              -- first time around) was strictly less stringent than what we
              -- expect now then we need to rebuild.
              pure (got < expected))
          (\error => pure False)

needsBuildingTime : {auto c : Ref Ctxt Defs} ->
                    (sourceFile : String) -> (ttcFile : String) ->
                    (depFiles : List String) -> Core Bool
needsBuildingTime sourceFile ttcFile depFiles
  = isTTCOutdated ttcFile (sourceFile :: depFiles)

-- Whether a module's TTC must be made again: when it is missing or older
-- than its sources, or, for the main module of a program built (`main`, a
-- package's build has none), when it was checked under a weaker totality
-- requirement than the session's.
needsBuilding :
  {auto c : Ref Ctxt Defs} ->
  (main : Maybe ModuleIdent) -> ModuleIdent ->
  (sourceFile, ttcFile : String) -> List String -> Core Bool
needsBuilding main ident sourceFile ttcFile depFiles
  = do -- if the ttc file does not exist there is no point in asking
       -- whether we need to rebuild it
       True <- coreLift $ exists ttcFile
         | False => pure True
       False <- needsBuildingTime sourceFile ttcFile depFiles
         | True => pure True

       log "import" 20 $ "Mod Times still valid for " ++ sourceFile

       -- in case we're loading the main module, make sure the TTC is
       -- using the appropriate default totality requirement
       let True = main == Just ident
         | False => pure False
       log "totality.requirement" 10 $ "Checking totality requirement of the main module, " ++ sourceFile
       True <- checkTotalReq sourceFile ttcFile !(totalReq <$> getSession)
         | False => pure False
       -- if it needs rebuilding then remove the buggy .ttc file to avoid going
       -- into an infinite loop!
       Right () <- coreLift $ removeFile ttcFile
         | Left err => throw (FileErr ttcFile err)
       pure True


buildMod : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           (main : Maybe ModuleIdent) -> FC -> Nat -> Nat -> BuildMod ->
           Core (List Error)
buildMod main loc num len mod
   = do clearCtxt; addPrimitives
        lazyActive True; setUnboundImplicits True

        let sourceFile = buildFile mod
        let modNamespace = buildNS mod
        ttcFile <- moduleFileName modNamespace "ttc"
        -- We'd expect any errors in nsToPath to have been caught by now
        -- since the imports have been built! But we still have to check.
        depFilesE <- traverse (nsToPath loc) (imports mod)
        let (ferrs, depChecked) = partitionEithers depFilesE
        let depFiles = map (sourcePath . (.file)) depChecked

        log "import" 20 $ unwords $
          [ "Checking whether to rebuild "
          , sourceFile
          , "(" ++ ttcFile ++ ")"
          , "with dependencies:"
          ] ++ depFiles
        rebuild <- needsBuilding main modNamespace sourceFile ttcFile depFiles

        u <- newRef UST initUState
        dl <- newRef DLY (the DelayedElabs [])
        put Syn initSyntax

        errs <- ifThenElse (not rebuild) (pure []) $
           do let pad = minus (length $ show len) (length $ show num)
              let msgPrefix : Doc IdrisAnn
                  = pretty0 (replicate pad ' ') <+> byShow num
                    <+> slash <+> byShow len <+> colon
              let buildMsg : Doc IdrisAnn
                  = pretty0 mod.buildNS
                    <++> parens (pretty0 sourceFile)
              log "import.file" 10 $ "Processing " ++ sourceFile
              process {u} {dl} msgPrefix buildMsg sourceFile mod.source modNamespace ttcFile

        ws <- emitWarningsAndErrors (if null errs then ferrs else errs)
        pure (ws ++ if null errs then ferrs else ferrs ++ errs)

buildMods : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            (main : Maybe ModuleIdent) -> FC -> Nat -> Nat -> List BuildMod ->
            Core (List Error)
buildMods main fc num len [] = pure []
buildMods main fc num len (m :: ms)
    = case !(buildMod main fc num len m) of
           [] => buildMods main fc (1 + num) len ms
           errs => pure errs

public export
record CheckedSource where
  constructor MkCheckedSource
  dependencies : List String
  declarations : List (Name, FC)
  reload : Core ()

-- Keep identifier locations from parsing. A definition's location also
-- includes its modifiers and documentation, which are not rename targets.
declarationNames : PDecl -> List (Name, FC)
declarationNames (MkFCVal _ (PClaim claim)) =
  map (\(_, MkFCVal fc name) => (name, fc)) (forget claim.type.val.names)
declarationNames (MkFCVal _ (PMutual ds)) = concatMap declarationNames ds
declarationNames _ = []

||| Report each open user goal while its module's elaboration environment
||| is still available. Resolved names are local to this session.
public export
GoalReporter : Type
GoalReporter = FC -> Name -> Nat -> ClosedTerm -> Core ()

reportGoals : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              GoalReporter -> Core ()
reportGoals report = do
  defs <- get Ctxt
  for_ (IntMap.toList !getHoles) $ \(i, (fc, name)) =>
    when (isUserName name) $ do
      Just gd <- lookupCtxtExact (Resolved i) defs.gamma | Nothing => pure ()
      case gd.definition of
        Hole n flags => unless flags.implbind $ report fc name n gd.type
        _ => pure ()

||| Check an editor buffer without publishing a TTC or reloading the root.
||| Local imports have private interface images in dependency order. The
||| root keeps its elaborated declarations and source locations for clients.
export
checkSource : {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              Maybe GoalReporter -> ModuleIdent -> String -> SourceBytes -> Core CheckedSource
checkSource reporter name file bytes
    = do ust <- newRef UST initUState
         delayed <- newRef DLY (the DelayedElabs [])
         resetContext
         header <- headerFrom file name bytes
         sources <- traverse (\i => do src <- projectSource i.path
                                       pure (map (i.path,) src)) header.imports
         deps <- buildOrder (catMaybes sources)
         when (any (\d => d.buildNS == name) deps) $ throw (CyclicImports [name, name])
         for_ deps $ \dep => do
           (store, _) <- checkOne dep.buildNS dep.buildFile dep.source
           store
         (store, decls) <- checkOne name file bytes
         let reload = do
               store
               Right root <- nsToPath EmptyFC name | Left err => throw err
               ignore $ readAsMain name root.file
         pure (MkCheckedSource (map (.buildFile) deps) (concatMap declarationNames decls) reload)
  where
    checkOne : ModuleIdent -> String -> SourceBytes -> Core (Core (), List PDecl)
    checkOne ident path sb
        = do clearCtxt
             addPrimitives
             lazyActive True
             setUnboundImplicits True
             u <- newRef UST initUState
             dl <- newRef DLY (the DelayedElabs [])
             put Syn initSyntax
             ([], decls) <- processMod path (pretty0 ident) sb ident
               | (err :: _, _) => throw err
             whenJust reporter reportGoals
             syn <- get Syn
             pure (keepTTC syn path ident, decls)

||| A main file built: the errors Idris reported, at least one, or the main
||| module as the session reloaded it once every module was built, its
||| checked file read under the module its path names, which the locations
||| of its terms name.
public export
data Built = NotBuilt (List1 Error) | Reloaded Loaded

buildDeps : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto u : Ref UST UState} ->
            {auto o : Ref ROpts REPLOpts} ->
            (mainModule : ModuleIdent) -> (mainFile : String) ->
            Core Built
buildDeps mainModule fname
    = do mods <- buildOrder [(mainModule, fname)]
         log "import" 20 $ "Needs to rebuild: " ++ show mods
         ok <- buildMods (Just mainModule) EmptyFC 1 (length mods) mods
         case ok of
              [] => do -- On success, reload the main ttc in a clean context
                       mainttc <- moduleFileName mainModule "ttc"
                       log "import" 10 $ "Reloading " ++ show mainttc ++ " from " ++ fname
                       Reloaded <$> readAsMain mainModule (OnDisk mainttc)
              (e :: es) => pure (NotBuilt (e ::: es)) -- Error happened, give up

||| The main file and every module it imports, built in a session of their
||| own: a unification state and delayed elaborators made here, and the
||| context reset, before `buildDeps`. A driver that only builds a program
||| never holds the session's state. The main module is the one the main
||| file's path names, which the driver names once, before the build, and
||| gives here with the path: the one reloaded.
export
buildMain : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            (mainModule : ModuleIdent) -> (mainFile : String) ->
            Core Built
buildMain mainModule mainFile
    = do u <- newRef UST initUState
         dl <- newRef DLY (the DelayedElabs [])
         resetContext
         buildDeps mainModule mainFile

-- Every module is given with its file, as the caller holds them: a package
-- names each module and finds its file from the name, so the module is not
-- named again from the file.
export
buildAll : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           (allMods : List (ModuleIdent, String)) ->
           Core (List Error)
buildAll allMods
    = do mods <- buildOrder allMods
         buildMods Nothing EmptyFC 1 (length mods) mods
