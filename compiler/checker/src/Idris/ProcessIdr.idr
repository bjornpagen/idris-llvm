-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.ProcessIdr

-- Core.Unify declares `search` and Core.AutoSearch defines it, so a program
-- that elaborates must load Core.AutoSearch, which nothing else imports.
import Core.AutoSearch
import Core.BuildKey
import Core.Context.Log
import Core.Directory
import Core.Env
import Core.Name.Naturals
import Core.Unify

import TTImp.Elab.Check
import TTImp.ProcessDecls
import TTImp.ProcessDecls.Totality

import Idris.Desugar
import Idris.Desugar.Mutual
import Idris.Parser
import Idris.REPL.Common
import Idris.Syntax.TTC
import Idris.Pretty

import Data.SortedMap

import Libraries.Data.IntMap
import Libraries.Data.NameMap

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
                -- no result of the declaration's unifications outlives it
                when (guessCount (guesses !(get UST)) == 0) clearGuesses
                pure [])
            (\err => do giveUpConstraints -- or we'll keep trying...
                        pure [err])

processDecls decls
    = do errs <- concat <$> traceEach "checker.declaration" site processDecl decls
         Nothing <- checkDelayedHoles
             | Just err => pure (if null errs then [err] else errs)
         pure errs
  where
    site : PDecl -> String
    site (MkFCVal fc decl) = case decl of
      PClaim {} => "claim " ++ show fc
      PDef {} => "definition " ++ show fc
      PData {} => "data " ++ show fc
      PMutual {} => "mutual " ++ show fc
      PImplementation {} => "implementation " ++ show fc
      PInterface {} => "interface " ++ show fc
      PRecord {} => "record " ++ show fc
      _ => show fc

-- The type of each hole left, as its goal and the module's file show it: with
-- no solved unknown, which the file does not keep. A later declaration may
-- still solve an unknown of the type, or define a name in it, so it is read
-- once all are processed, in the namespace of its hole.
finishHoles : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Core ()
finishHoles
    = do ns <- getNS
         for_ (keys !getHoles) $ \i =>
           whenJust !(lookupCtxtExact (Resolved i) (gamma !(get Ctxt))) $ \def => do
             setNS (fst (splitNS (fullname def)))
             defs <- get Ctxt
             ty <- normaliseHoles defs Env.empty def.type
             ignore $ addDef (Resolved i) ({ type := ty } def)
         setNS ns

-- Unrecognised failures are reported normally but cannot license cache reuse.
rejectInterface : Ref Files ModuleFiles -> ModuleIdent -> Error -> Core a
rejectInterface files ident err = do
  let reason = case err of
        ModuleNotFound fc m => Just (MissingInterface fc m)
        GenericMsg fc msg => Just (InterfaceConflict fc msg)
        FileErr path e => Just (InterfaceFile path e)
        TTCError e => Just (InterfaceTTC e)
        InternalError msg => Just (InterfaceInternal msg)
        _ => Nothing
  sawInput files (RejectedPackage ident reason)
  throw err

-- Pending local modules, active ancestors, and modules shadowed or tombstoned
-- by a source snapshot cannot be satisfied by a same-named installed module.
-- Only a fully checked closure gets a digest.
export
installedKey : {auto c : Ref Ctxt Defs} ->
               (shadowCheck : ModuleIdent -> Core (Maybe String)) ->
               FC -> ModuleIdent -> Core Digest
installedKey shadowCheck loc ident = do
  defs <- get Ctxt
  m <- moduleNumber defs.files ident
  let settle = \key => update Files @{defs.files} { settled $= insert m.number key }
  known <- get Files @{defs.files}
  case lookup m.number known.settled of
    Just (Just d) =>
      case map checkedOrigin (lookup m.number known.found) of
        Just InBuild => rejectInterface defs.files ident
          (GenericMsg loc ("stale interface " ++ show ident ++ ": shadowed by local module"))
        _ => pure d
    _ => do
      Nothing <- shadowCheck ident
        | Just why => rejectInterface defs.files ident (GenericMsg loc ("stale interface " ++ show ident ++ ": " ++ why))
      case lookup m.number known.settled of
        Just Nothing => rejectInterface defs.files ident (GenericMsg loc ("unresolved or cyclic interface " ++ show ident))
        _ => do
          (checked, file) <- catch (do
              (src, origin) <- installedFile loc ident
              file <- openTTC defs.gamma.idents src
              checked <- recordCheckedFile defs.files m src origin file
              pure (checked, file))
            (rejectInterface defs.files ident)
          settle Nothing
          catch (for_ (ttcHead file).headDepDigests $ \(child, expected) => do
                   actual <- installedKey shadowCheck loc child
                   unless (actual == expected) $
                     throw (GenericMsg loc ("stale interface " ++ show ident ++ ": dependency " ++
                                            show child ++ " changed; rebuild dependent package")))
                (\err => do
                   update Files @{defs.files} { settled $= IntMap.delete m.number
                                              , found $= IntMap.delete m.number
                                              , images $= IntMap.delete m.number }
                   rejectInterface defs.files ident err)
          let digest = (ttcHead file).headKey
          settle (Just digest)
          sawInput defs.files (SawPackage ident (checkedOrigin checked) digest)
          pure digest

-- A module that a module this load reads imports, and that the load does not
-- read: the import is private and the load not a full one, so its names stay
-- out of the source's reach. A public export definition of its importer may
-- still reduce through its definitions, or call into them, so the module is
-- reached (`Unimported`), unless the context imports it: the first lookup
-- that misses a name in its namespace walks it, as the termination check
-- does every module reached where it misses a callee. A walk takes the
-- module's definitions alone (`moduleFile`) into the context's table, and
-- reaches the modules it imports in turn. It runs
-- inside a lookup, so its failure (the TTC of a module of the program's
-- import graph that cannot be read) is no failure of the elaboration that
-- looked, which could catch it and try another way: it ends the run.
-- Builds the lazy walk for an unimported module without closing over
-- `IORef Unimported` or `Ref Ctxt Defs`, keeping mutable references acyclic.
walkUnimported : Ref Files ModuleFiles -> Ref Interned Idents ->
                 FC -> ModuleIdent -> IO WalkedModule
walkUnimported files idents loc imp =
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
    walk : Core WalkedModule
    walk = do checked <- settledFile files loc imp
              file <- moduleFile files idents checked
              let next = map (\m => (miAsNamespace m, walkUnimported files idents loc m))
                             (map path file.imports)
              pure (MkWalkedModule file.definitions next)

    failure : Error -> String
    failure (ModuleNotFound _ m) = "no TTC of " ++ show m ++ " is found"
    failure (InternalError msg) = msg
    failure (TTCError msg) = show msg
    failure (GenericMsg _ msg) = msg
    failure _ = "its TTC cannot be read"

reachImport : {auto c : Ref Ctxt Defs} ->
              FC -> IORef Unimported -> ModuleIdent -> Core ()
reachImport loc here imp
    = do defs <- get Ctxt
         coreLift (modifyIORef here
                     (reachUnimported (miAsNamespace imp)
                        (walkUnimported defs.files defs.gamma.idents loc imp)))

-- Load once per module, visibility and alias. A repeated public import
-- still makes the module visible in the current namespace.
readModule : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             (full : Bool) -> -- load everything transitively (needed for REPL and compiling)
             FC ->
             (visible : Bool) -> -- Is import visible to top level module?
             (imp : ModuleIdent) -> -- Module name to import
             (as : Namespace) -> -- Namespace to import into
             Core ()
readModule full loc vis imp as
    = do defs <- get Ctxt
         let False = any (\l => l.ident == imp && l.reexported == vis && l.readAs == as)
                         (allImported defs)
             | True => when vis (update Ctxt { gamma->visibleNS $= SortedMap.insert (miAsNamespace imp) () })
         checked <- settledFile defs.files loc imp
         (_, syn, more) <- readTTCAs False {extra = SyntaxInfo} loc imp vis as checked
         whenJust syn extendSyn

         defs <- get Ctxt
         modNS <- getNS
         when vis $ update Ctxt { gamma->visibleNS $= SortedMap.insert (miAsNamespace imp) () }
         traverse_ (\ mimp =>
                       if reexport mimp || full
                          then readModule full loc (reexport mimp) (path mimp) (nameAs mimp)
                          else reachImport loc defs.gamma.unimported (path mimp)) more
         setNS modNS

readImport : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             Bool -> Import -> Core ()
readImport full imp
    = do readModule full (loc imp) True (path imp) (nameAs imp)
         update Ctxt { imported $= (imp ::) }

prelude : Import
prelude = MkImport (MkFC (Virtual Interactive) (0, 0) (0, 0)) False
                     (nsAsModuleIdent preludeNS) preludeNS

-- Load the root under its own module name, without an alias. A TTC cannot
-- define a primitive or replace one, so the installed table is already
-- final when the first module enters the fresh context.
export
readAsMain : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             CheckedFile ->
             Core (Loaded, NameMap (arity : Nat ** PrimFn arity))
readAsMain checked
    = do prims <- traceCore "checker.primitives" "checker" [] $
                    resetContext {a = NameMap (arity : Nat ** PrimFn arity)}
                      (\acc, n, ar, op => NameMap.insert n (ar ** op) acc) NameMap.empty
         let mainIdent = (checkedNumber checked).moduleName
         (loading, syn, more) <- readTTCAs {extra = SyntaxInfo} True EmptyFC
                                  mainIdent True (miAsNamespace mainIdent)
                                  checked

         replNS <- getNS
         replNestedNS <- nestedNS <$> get Ctxt
         whenJust syn extendSyn

         -- Read the main file's top level imported modules, so we have access
         -- to their names (and any of their public imports)
         traverse_ (\ mimp =>
                       do readModule True emptyFC True (path mimp) (nameAs mimp)
                          update Ctxt { imported $= (({ reexport := True } mimp) ::) }) more

         -- also load the prelude, if required, so that we have access to it
         -- at the REPL. Read for the session, it records no import: an
         -- import of the prelude the main module's TTC holds is among those
         -- above.
         let preludeMod = nsAsModuleIdent preludeNS
             needPrelude = not (noprelude !getSession)
                           && mainIdent /= preludeMod
                           && not (any (\i => i.path == preludeMod) more)
         when needPrelude $
              readModule True emptyFC True preludeMod preludeNS

         -- Verify cross-module clash freedom across the loaded program.
         defsNow <- get Ctxt
         mainSettled <- isJust . foundFile !(get Files @{defsNow.files}) <$> pure mainIdent
         let allMods = (if mainSettled then [mainIdent] else [])
                       ++ map path more
                       ++ (if needPrelude then [preludeMod] else [])
         when (not (null allMods)) $
              holdProgram EmptyFC allMods

         -- `readTTCAs` advances `UST.nextName` monotonically with `max`, so no
         -- fresh metavariable name can collide with main or any loaded import.
         setNS replNS
         update Ctxt { ownNS := miAsNamespace mainIdent }
         setNestedNS replNestedNS
         pure (loading, prims)

-- Build ordering and TTC freshness depend on the imports elaboration reads.
effectiveImports : Session -> Module -> List Import
effectiveImports opts mod
  = let imps = imports mod
        p = path prelude in
    if opts.noprelude || moduleNS mod == p || any (\i => i.path == p) imps
       then imps
       else prelude :: imps

export
headerFrom : {auto c : Ref Ctxt Defs} ->
             {auto o : Ref ROpts REPLOpts} ->
             String -> ModuleIdent -> SourceBuf -> Core Module
headerFrom path origin sb
    = do
         -- Stop at the first :, that's definitely not part of the header, to
         -- save lexing the whole file unnecessarily.
         setCurrentElabSource sb
         Right (ws, _, _, mod) <-
             runParserBytes (PhysicalIdrSrc origin)
                            (isLitFile path) True sb progHdr
            | Left err => throw err
         traverse_ recordWarning ws
         opts <- getSession
         pure ({ imports := effectiveImports opts mod } mod)

||| Process everything in the module, which the unified snapshot checker decided
||| to elaborate (`Idris.Snapshot`), and return the errors and parsed declarations.
export
processMod : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto o : Ref ROpts REPLOpts} ->
             (sourceFileName : String) ->
             (msg : Doc) ->
             (sourcebytes : SourceBuf) ->
             (origin : ModuleIdent) ->
             Core (List Error, List PDecl)
processMod sourceFileName msg sourcebytes origin
    = catch (do
        session <- getSession

        iputStrLn msg
        Right (ws, uses, spelling, mod) <-
            logPhase "checker.parse" 2 ("Parsing " ++ sourceFileName) $
              runParserBytes (PhysicalIdrSrc origin)
                             (isLitFile sourceFileName)
                             False
                             sourcebytes
                             prog
          | Left err => pure ([err], [])
        traverse_ recordWarning ws

        let ns = moduleNS mod
        let allImports = effectiveImports session mod

        update Ctxt { pragmaUses := uses, sourceSpelling := spelling }

        resetNextVar
        when (ns /= nsAsModuleIdent mainNS) $
              when (ns /= origin) $
                  throw (GenericMsg mod.headerLoc
                           ("Module name " ++ show ns ++
                            " does not match file name " ++ show sourceFileName))

        -- read import ttcs in full here
        -- Note: We should only import .ttc - assumption is that there's
        -- a phase before this which builds the dependency graph
        logPhase "checker.imports" 2 "Reading imports" $ do
           traverse_ (readImport False) allImports
           holdProgram mod.headerLoc (map path allImports)

        let owner = miAsNamespace origin
        update Ctxt { currentNS := miAsNamespace ns, ownNS := owner }
        provider <- coreLift (naturalProvider owner sourcebytes)
        update ROpts { naturalSource := provider }
        errs <- logPhase "checker.declarations" 2 "Processing decls" $
                    processDecls (decls mod)
        when (null errs) finishHoles
        totErrs <- logPhase "checker.totality" 3 "Totality check overall"
                    getTotalityErrors
        pure (errs ++ totErrs, decls mod))
          (\err => pure ([err], []))
