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
import Idris.Pretty

import Data.Either
import Data.List1
import Data.String

import System.Directory

import Data.SortedMap
import Data.SortedSet

%default covering

record ModTree where
  constructor MkModTree
  nspace : ModuleIdent
  sourceFile : Maybe String
  deps : List ModTree

covering
Show ModTree where
  show t = show (sourceFile t) ++ " " ++ show (nspace t) ++ "<-" ++ show (deps t)

-- A module file to build, and its list of dependencies
-- From this we can work out if the source file needs rebuilding, assuming
-- things are build in dependency order. A source file needs rebuilding
-- if:
--  + Its corresponding ttc is older than the source file
--  + Any of the import ttcs are *newer* than the corresponding ttc
--    (If so: also any imported ttc's fingerprint is different from the one
--    stored in the source file's ttc)
public export
record BuildMod where
  constructor MkBuildMod
  buildFile : String
  buildNS : ModuleIdent
  imports : List ModuleIdent

export
Show BuildMod where
  show t = buildFile t ++ " [" ++ showSep ", " (map show (imports t)) ++ "]"

data AllMods : Type where

-- A module and the modules it imports, read from their headers. A module
-- the project holds no source of is a package's, built already, and none
-- of the project's to read (`projectSource`); every error in reading a
-- source the project holds, a pragma refused in its header among them, is
-- the program's, and stops the build.
mkModTree : {auto c : Ref Ctxt Defs} ->
            {auto o : Ref ROpts REPLOpts} ->
            {auto a : Ref AllMods (SortedMap ModuleIdent ModTree)} ->
            (done : List ModuleIdent) -> -- if 'mod' is here we have a cycle
            (modFP : Maybe FileName) -> -- Sometimes we know already know what the file name is
            (mod : ModuleIdent) ->      -- Otherwise we'll compute it from the module name
            Core ModTree
mkModTree done modFP mod
  = if mod `elem` done
       then throw (CyclicImports (done ++ [mod]))
       else
          do all <- get AllMods
             -- If we've seen it before, reuse what we found
             case lookup mod all of
                  Nothing =>
                    do Just file <- maybe (projectSource mod) (pure . Just) modFP
                         | Nothing => pure (MkModTree mod Nothing [])
                       modInfo <- readHeader file mod
                       let imps = map path (imports modInfo)
                       if mod `elem` imps
                         then coreFail $ CyclicImports [mod, mod]
                         else do
                           ms <- traverse (mkModTree (mod :: done) Nothing) imps
                           let mt = MkModTree mod (Just file) ms
                           update AllMods (insert mod mt)
                           pure mt
                  Just m => pure m

data DoneMod : Type where
data BuildOrder : Type where

-- Given a module tree, returns the modules in the reverse order they need to
-- be built, including their dependencies
mkBuildMods : {auto d : Ref DoneMod (SortedSet ModuleIdent)} ->
              {auto o : Ref BuildOrder (List BuildMod)} ->
              ModTree -> Core ()
mkBuildMods mod
    = whenJust (sourceFile mod) $ \ sf =>
            do done <- get DoneMod
               if contains mod.nspace done
                  then pure ()
                  else
                       do -- build dependencies
                          traverse_ mkBuildMods (deps mod)
                          -- build it now
                          update BuildOrder
                                   (MkBuildMod sf mod.nspace
                                               (map nspace mod.deps) ::)
                          update DoneMod $ insert mod.nspace

-- The modules the given ones need, each module with its file as the caller
-- named it once where it entered: in an order they can be built in, each
-- once, after every module it imports. One map of the module trees read
-- and one set of the modules placed serve them all, so a module two of
-- them import is read once and placed once.
buildOrder : {auto c : Ref Ctxt Defs} ->
             {auto o : Ref ROpts REPLOpts} ->
             List (ModuleIdent, String) -> Core (List BuildMod)
buildOrder mains
    = do trees <- newRef AllMods (the (SortedMap ModuleIdent ModTree) empty)
         placed <- newRef DoneMod (the (SortedSet ModuleIdent) empty)
         order <- newRef BuildOrder []
         for_ mains $ \(mainModule, fname) =>
           do t <- mkModTree {a = trees} [] (Just fname) mainModule
              mkBuildMods {d = placed} {o = order} t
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
        let depFiles = map (.path) depChecked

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
              process {u} {dl} msgPrefix buildMsg sourceFile modNamespace ttcFile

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
                       Reloaded <$> readAsMain mainModule mainttc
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
