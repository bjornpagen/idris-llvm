-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.ProcessIdr

-- Core.Unify declares `search` and Core.AutoSearch defines it, so a program
-- that elaborates must load Core.AutoSearch, which nothing else imports:
-- upstream's driver reached it through the REPL.
import Core.AutoSearch
import Core.Binary
import Core.Directory
import Core.Env
import Core.InitPrimitives
import Core.Unify

import Parser.Unlit

import TTImp.Elab.Check
import TTImp.ProcessDecls
import TTImp.ProcessDecls.Totality
import TTImp.TTImp

import Idris.Desugar
import Idris.Desugar.Mutual
import Idris.Parser
import Idris.REPL.Common
import Idris.Syntax
import Idris.Syntax.Tree
import Idris.Syntax.TTC
import Idris.Pretty

import Data.List
import Data.SortedMap
import Libraries.Data.IntMap
import Data.String

import System
import System.File

%default covering

processDecls : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               List PDecl -> Core (List Error)

processDecl : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              PDecl -> Core (List Error)

-- Special cases to avoid treating these big blocks as units
-- This should give us better error recovery (the whole block won't fail
-- as soon as one of the definitions fails)
processDecl (MkFCVal _ $ PNamespace ns ps)
    = withExtendedNS ns $ processDecls ps
processDecl (MkFCVal _ $ PMutual ps)
    = let (tys, defs) = splitMutual ps in
      processDecls (tys ++ defs)

processDecl decl
    = catch (do impdecls <- desugarDecl [] decl
                traverse_ (Check.processDecl [] (MkNested []) Env.empty) impdecls
                pure [])
            (\err => do giveUpConstraints -- or we'll keep trying...
                        pure [err])

processDecls decls
    = do errs <- concat <$> traverse processDecl decls
         Nothing <- checkDelayedHoles
             | Just err => pure (if null errs then [err] else errs)
         pure errs

-- A module that a module this load reads imports, and that the load does not
-- read: the import is private and the load not a full one, so its names stay
-- out of the source's reach. A public export definition of its importer may
-- still reduce through its definitions, or call into them, so the module is
-- reached (`Unimported`), unless the context imports it: the first lookup
-- that misses a name in its namespace walks it, as the termination check
-- does every module reached where it misses a callee. A walk reads the
-- module's definitions alone, once a session (`ReadUnimported`), into the
-- context's table, and reaches the modules it imports in turn. It runs
-- inside a lookup, so its failure (the TTC of a module of the program's
-- import graph that cannot be read) is no failure of the elaboration that
-- looked, which could catch it and try another way: it ends the run.
-- Builds the lazy walk for an unimported module without closing over
-- `IORef Unimported` or `Ref Ctxt Defs`, keeping mutable references acyclic.
walkUnimported : Ref Files ModuleFiles -> Ref Interned Idents ->
                 List (String, Found) -> List ModuleIdent ->
                 FC -> ModuleIdent -> IO WalkedModule
walkUnimported files idents dirs imported loc imp =
  coreRunLazy (\() => walk)
              (\err => dieWalk ("fatal: the definitions of " ++ show imp ++
                                ", which the program reaches, cannot be read: " ++
                                failure err))
  where
    -- Sequence stderr write and exit without `io_bind` over `IO ()`, so this
    -- `IO WalkedModule` closure never merges with unrelated `IO ()` closures.
    dieWalk : String -> IO WalkedModule
    dieWalk msg = fromPrim (\w =>
      case toPrim (fPutStrLn stderr msg) w of
        MkIORes _ w' => toPrim (exitWith {a = WalkedModule} (ExitFailure 1)) w')
    readOf : ModuleNumber -> Core ReadUnimported
    readOf m
        = do Nothing <- lookup m.number . (.reached) <$> get Files @{files}
               | Just read => pure read
             Right checked <- nsToPathWith files dirs loc imp
               | Left err => throw err
             file <- readDefinitionsWith files idents checked
             let read = MkReadUnimported (map path file.imports)
                          (map (\(n, bin) => (n, Coded m n file.tables bin)) file.definitions)
             update Files @{files} { reached $= insert m.number read }
             pure read

    walk : Core WalkedModule
    walk = do read <- readOf !(moduleNumber files imp)
              let next = mapMaybe (\m => if m `elem` imported
                                            then Nothing
                                            else Just (miAsNamespace m,
                                                       walkUnimported files idents dirs imported loc m))
                                  read.imports
              pure (MkWalkedModule read.definitions next)

    failure : Error -> String
    failure (ModuleNotFound _ m) = "no TTC of " ++ show m ++ " is found"
    failure (InternalError msg) = msg
    failure (TTCError msg) = show msg
    failure _ = "its TTC cannot be read"

reachImport : {auto c : Ref Ctxt Defs} ->
              FC -> IORef Unimported -> ModuleIdent -> Core ()
reachImport loc here imp
    = do defs <- get Ctxt
         let imported = map (.ident) (allImported defs)
         unless (imp `elem` imported) $ do
           dirs <- ttcSearchDirectories
           coreLift (modifyIORef here
                       (reachUnimported (miAsNamespace imp)
                          (walkUnimported defs.files defs.gamma.idents dirs imported loc imp)))

-- Reads a module and what it imports, and gives the module as the session
-- read it, now or before, in the same way: an import of it is resolved
-- here, once, and its reader is handed the module rather than its name.
-- Each import of the module read in turn is recorded with the module it
-- was read as (`addImportRead`).
readModule : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             (full : Bool) -> -- load everything transitively (needed for REPL and compiling)
             FC ->
             (visible : Bool) -> -- Is import visible to top level module?
             (imp : ModuleIdent) -> -- Module name to import
             (as : Namespace) -> -- Namespace to import into
             Core Loaded
readModule full loc vis imp as
    = do defs <- get Ctxt
         let Nothing = find (\l => l.ident == imp && l.reexported == vis && l.readAs == as)
                            (allImported defs)
             | Just before => do when vis (setVisible (miAsNamespace imp))
                                 pure before
         Right checked <- nsToPath loc imp
               | Left err => throw err
         let loading = MkLoaded checked.path checked.foundIn imp checked.numbered vis as
         Just (syn, more) <- readFromTTC False {extra = SyntaxInfo} loc loading
              | Nothing => do when vis (setVisible (miAsNamespace imp)) -- already loaded, just set visibility
                              pure loading
         extendSyn syn

         defs <- get Ctxt
         modNS <- getNS
         when vis $ setVisible (miAsNamespace imp)
         traverse_ (\ mimp =>
                       if reexport mimp || full
                          then do importee <- readModule full loc (reexport mimp) (path mimp) (nameAs mimp)
                                  addImportRead (MkImportRead loading mimp importee)
                          else reachImport loc defs.gamma.unimported (path mimp)) more
         setNS modNS
         pure loading

readImport : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             Bool -> Import -> Core ()
readImport full imp
    = do ignore $ readModule full (loc imp) True (path imp) (nameAs imp)
         addImported imp

prelude : Import
prelude = MkImport (MkFC (Virtual Interactive) (0, 0) (0, 0)) False
                     (nsAsModuleIdent preludeNS) preludeNS

-- Import a TTC for use as the main file (e.g. at the REPL), and give the
-- module as the session read it. It is read into a clean context, which
-- holds the primitives alone, so it is the first module the context
-- reads. It is read under the module its path
-- names (`mainIdent`), which the locations of its terms name, as every
-- module the session reads is under the module its locations name; read
-- as its own namespace, its definitions are added under no alias, as when
-- it was read under no name.
export
readAsMain : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             (mainIdent : ModuleIdent) -> (fname : String) -> Core Loaded
readAsMain mainIdent fname
    = do clearCtxt; addPrimitives
         number <- moduleNumber (!(get Ctxt)).files mainIdent
         let loading = MkLoaded fname InBuild mainIdent number True (miAsNamespace mainIdent)
         (syn, more) <- readTTCAs {extra = SyntaxInfo} True EmptyFC loading

         replNS <- getNS
         replNestedNS <- getNestedNS
         extendSyn syn

         -- Read the main file's top level imported modules, so we have access
         -- to their names (and any of their public imports)
         ustm <- get UST
         traverse_ (\ mimp =>
                       do importee <- readModule True emptyFC True (path mimp) (nameAs mimp)
                          addImportRead (MkImportRead loading mimp importee)
                          addImported ({ reexport := True } mimp)) more

         -- also load the prelude, if required, so that we have access to it
         -- at the REPL. Read for the session, it records no import: an
         -- import of the prelude the main module's TTC holds is among those
         -- above.
         when (not (noprelude !getSession)) $
              ignore $ readModule True emptyFC True (nsAsModuleIdent preludeNS) preludeNS

         -- We're in the namespace from the first TTC, so use the next name
         -- from that for the fresh metavariable name generation
         update UST { nextName := nextName ustm }

         setNS replNS
         setNestedNS replNestedNS
         pure loading

addPrelude : List Import -> List Import
addPrelude imps
  = if not (nsAsModuleIdent preludeNS `elem` map path imps)
       then prelude :: imps
       else imps

export
readHeader : {auto c : Ref Ctxt Defs} ->
             {auto o : Ref ROpts REPLOpts} ->
             (path : String) -> (origin : ModuleIdent) -> Core Module
readHeader path origin
    = do Right res <- coreLift (readFile path)
            | Left err => throw (FileErr path err)
         -- Stop at the first :, that's definitely not part of the header, to
         -- save lexing the whole file unnecessarily
         setCurrentElabSource res -- for error printing purposes
         Right (ws, _, _, mod) <-
             runParserTo (PhysicalIdrSrc origin)
                         (isLitFile path) (is ':') res
                         (progHdr (PhysicalIdrSrc origin))
            | Left err => throw err
         traverse_ recordWarning ws
         pure mod

||| Determine if the TTC is outdated based on any of the given
||| source or dependency source file names.
export
isTTCOutdated : {auto c : Ref Ctxt Defs} ->
                (ttcFile : String) ->
                (sourceFiles : List String) ->
                Core Bool
isTTCOutdated ttcFile sourceFiles
  = do ttcTime  <- modTime ttcFile
       srcTimes <- traverse modTime sourceFiles
       log "module.hash" 20 $
         unlines $
           "Checking whether source code mod times are newer than \{show ttcTime}; src times:"
           :: zipWith (\ src, tm => "\{src} : \{show tm}") sourceFiles srcTimes
       pure $ any (>= ttcTime) srcTimes

||| Process everything in the module, which the build decided to rebuild
||| (`needsBuilding`), and give the errors found.
processMod : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto o : Ref ROpts REPLOpts} ->
             (sourceFileName : String) ->
             (ttcFileName : String) ->
             (msg : Doc IdrisAnn) ->
             (sourcecode : String) ->
             (origin : ModuleIdent) ->
             Core (List Error)
processMod sourceFileName ttcFileName msg sourcecode origin
    = catch (do
        setCurrentElabSource sourcecode
        session <- getSession

        -- The header gives the imports.
        moduleHeader <- readHeader sourceFileName origin
        let ns = moduleNS moduleHeader

        -- Add an implicit prelude import
        let allImports =
          if (session.noprelude || moduleNS moduleHeader == nsAsModuleIdent preludeNS)
             then imports moduleHeader
             else addPrelude $ imports moduleHeader

        iputStrLn msg
        Right (ws, uses, spelling, mod) <-
            logTime 2 ("Parsing " ++ sourceFileName) $
              runParser (PhysicalIdrSrc origin)
                        (isLitFile sourceFileName)
                        sourcecode
                        (do p <- prog (PhysicalIdrSrc origin); eoi; pure p)
          | Left err => pure [err]
        traverse_ recordWarning ws

        setPragmaUses uses
        setSourceSpelling spelling

        resetNextVar
        when (ns /= nsAsModuleIdent mainNS) $
              when (ns /= origin) $
                  throw (GenericMsg mod.headerLoc
                           ("Module name " ++ show ns ++
                            " does not match file name " ++ show sourceFileName))

        -- read import ttcs in full here
        -- Note: We should only import .ttc - assumption is that there's
        -- a phase before this which builds the dependency graph
        logTime 2 "Reading imports" $
           traverse_ (readImport False) allImports

        setNS (miAsNamespace ns)
        errs <- logTime 2 "Processing decls" $
                    processDecls (decls mod)
        totErrs <- logTime 3 ("Totality check overall")
                    getTotalityErrors
        pure (errs ++ totErrs))
          (\err => pure [err])

-- Process a file. Returns any errors, rather than throwing them, because there
-- might be lots of errors collected across a whole file. The file's module
-- and its TTC come from the caller, which named the module once: the path
-- is only the source read.
export
process : {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          {auto dl : Ref DLY DelayedElabs} ->
          {auto s : Ref Syn SyntaxInfo} ->
          {auto o : Ref ROpts REPLOpts} ->
          (msgPrefix : Doc IdrisAnn) ->
          (buildMsg : Doc IdrisAnn) ->
          FileName ->
          (moduleIdent : ModuleIdent) ->
          (ttcFileName : String) ->
          Core (List Error)
process msgPrefix buildMsg sourceFileName ident ttcFileName
    = do Right res <- coreLift (readFile sourceFileName)
               | Left err => pure [FileErr sourceFileName err]
         catch (do errs <- logTime 1 ("Elaborating " ++ sourceFileName) $
                              processMod sourceFileName ttcFileName
                                         (msgPrefix <++> "Building" <++> buildMsg)
                                         res ident
                   if isNil errs
                      then
                        do makeBuildDirectory ident
                           writeToTTC !(get Syn) sourceFileName !(moduleNumber (!(get Ctxt)).files ident) ttcFileName
                           pure []
                      else do pure errs)
               (\err => pure [err])
