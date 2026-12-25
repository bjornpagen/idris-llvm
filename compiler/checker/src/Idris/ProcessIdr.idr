-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.ProcessIdr

-- Core.Unify declares `search` and Core.AutoSearch defines it, so a program
-- that elaborates must load Core.AutoSearch, which nothing else imports:
-- upstream's driver reached it through the REPL.
import Core.AutoSearch
import Core.Binary
import Core.BuildKey
import Core.Directory
import Core.Env
import Core.InitPrimitives
import Core.Options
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
import Idris.Syntax.TTC
import Idris.Pretty

import Data.List
import Libraries.Data.IntMap
import Data.String
import Typecomb.Core.Cursor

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

-- Pending local modules and active ancestors cannot be satisfied by a
-- same-named installed module. Only a fully checked closure gets a digest.
export
installedKey : {auto c : Ref Ctxt Defs} -> FC -> ModuleIdent -> Core Digest
installedKey loc ident = do
  defs <- get Ctxt
  m <- moduleNumber defs.files ident
  let settle = \key => update Files @{defs.files} { settled $= insert m.number key }
  known <- get Files @{defs.files}
  case lookup m.number known.settled of
    Just (Just d) => pure d
    Just Nothing => throw (GenericMsg loc ("unresolved or cyclic interface " ++ show ident))
    Nothing => do
      Right checked <- nsToPathWith defs.files !extraSearchDirectories loc ident | Left err => throw err
      file <- openTTC defs.gamma.idents checked.file
      update Files @{defs.files} { images $= insert m.number file }
      settle Nothing
      for_ (ttcHead file).headDepDigests $ \(child, expected) => do
        actual <- installedKey loc child
        unless (actual == expected) $
          throw (GenericMsg loc ("stale interface " ++ show ident ++ ": dependency " ++
                                 show child ++ " changed; rebuild dependent package"))
      let digest = (ttcHead file).headKey
      settle (Just digest)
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
                 List (String, Found) -> FC -> ModuleIdent -> IO WalkedModule
walkUnimported files idents dirs loc imp =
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
    walk = do Right checked <- nsToPathWith files dirs loc imp
                | Left err => throw err
              file <- moduleFile files idents checked
              let next = map (\m => (miAsNamespace m, walkUnimported files idents dirs loc m))
                             (map path file.imports)
              pure (MkWalkedModule file.definitions next)

    failure : Error -> String
    failure (ModuleNotFound _ m) = "no TTC of " ++ show m ++ " is found"
    failure (InternalError msg) = msg
    failure (TTCError msg) = show msg
    failure (GenericMsg _ msg) = msg
    failure _ = "its TTC cannot be read"

reachImport : {auto c : Ref Ctxt Defs} ->
              List (String, Found) -> FC -> IORef Unimported -> ModuleIdent -> Core ()
reachImport dirs loc here imp
    = do defs <- get Ctxt
         coreLift (modifyIORef here
                     (reachUnimported (miAsNamespace imp)
                        (walkUnimported defs.files defs.gamma.idents dirs loc imp)))

-- Load once per module, visibility and alias. A repeated public import
-- still makes the module visible in the current namespace. No import changes
-- the directories (`dirs`), so a load searches those it started with.
readModule : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             (dirs : List (String, Found)) -> -- the session's `ttcSearchDirectories`
             (full : Bool) -> -- load everything transitively (needed for REPL and compiling)
             FC ->
             (visible : Bool) -> -- Is import visible to top level module?
             (imp : ModuleIdent) -> -- Module name to import
             (as : Namespace) -> -- Namespace to import into
             Core ()
readModule dirs full loc vis imp as
    = do defs <- get Ctxt
         let False = any (\l => l.ident == imp && l.reexported == vis && l.readAs == as)
                         (allImported defs)
             | True => when vis (setVisible (miAsNamespace imp))
         Right checked <- nsToPathWith defs.files dirs loc imp
               | Left err => throw err
         (_, syn, more) <- readTTCAs False {extra = SyntaxInfo} loc imp vis as checked
         extendSyn syn

         defs <- get Ctxt
         modNS <- getNS
         when vis $ setVisible (miAsNamespace imp)
         traverse_ (\ mimp =>
                       if reexport mimp || full
                          then readModule dirs full loc (reexport mimp) (path mimp) (nameAs mimp)
                          else reachImport dirs loc defs.gamma.unimported (path mimp)) more
         setNS modNS

readImport : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             List (String, Found) -> Bool -> Import -> Core ()
readImport dirs full imp
    = do readModule dirs full (loc imp) True (path imp) (nameAs imp)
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
             (mainIdent : ModuleIdent) -> TTCSource -> Core Loaded
readAsMain mainIdent source
    = do clearCtxt; addPrimitives
         defs0 <- get Ctxt
         number <- moduleNumber defs0.files mainIdent
         (loading, syn, more) <- readTTCAs {extra = SyntaxInfo} True EmptyFC
                                  mainIdent True (miAsNamespace mainIdent)
                                  (MkCheckedFile source InBuild number)

         replNS <- getNS
         replNestedNS <- getNestedNS
         extendSyn syn

         -- Read the main file's top level imported modules, so we have access
         -- to their names (and any of their public imports)
         ustm <- get UST
         dirs <- ttcSearchDirectories
         traverse_ (\ mimp =>
                       do readModule dirs True emptyFC True (path mimp) (nameAs mimp)
                          addImported ({ reexport := True } mimp)) more

         -- also load the prelude, if required, so that we have access to it
         -- at the REPL. Read for the session, it records no import: an
         -- import of the prelude the main module's TTC holds is among those
         -- above.
         when (not (noprelude !getSession)) $
              readModule dirs True emptyFC True (nsAsModuleIdent preludeNS) preludeNS

         -- We're in the namespace from the first TTC, so use the next name
         -- from that for the fresh metavariable name generation
         update UST { nextName := nextName ustm }

         setNS replNS
         update Ctxt { ownNS := miAsNamespace mainIdent }
         setNestedNS replNestedNS
         pure loading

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
         Right (ws, _, _, mod) <-
             runParserBytes (PhysicalIdrSrc origin)
                            (isLitFile path) True sb progHdr
            | Left err => do str <- coreLift (sliceUtf8IO sb 0 (sourceLen sb))
                             setCurrentElabSource str
                             throw err
         traverse_ recordWarning ws
         opts <- getSession
         pure ({ imports := effectiveImports opts mod } mod)

export
readHeader : {auto c : Ref Ctxt Defs} ->
             {auto o : Ref ROpts REPLOpts} ->
             String -> ModuleIdent -> Core (SourceBuf, Module)
readHeader path origin
    = do Right sb <- coreLift (sourceFromFile path)
            | Left err => throw (FileErr path err)
         pure (sb, !(headerFrom path origin sb))

||| Process everything in the module, which the unified snapshot checker decided
||| to elaborate (`Idris.Snapshot`), and return the errors and parsed declarations.
export
processMod : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto o : Ref ROpts REPLOpts} ->
             (sourceFileName : String) ->
             (msg : Doc IdrisAnn) ->
             (sourcebytes : SourceBuf) ->
             (origin : ModuleIdent) ->
             Core (List Error, List PDecl)
processMod sourceFileName msg sourcebytes origin
    = catch (do
        srcStr <- coreLift (sliceUtf8IO sourcebytes 0 (sourceLen sourcebytes))
        setCurrentElabSource srcStr
        session <- getSession

        iputStrLn msg
        Right (ws, uses, spelling, mod) <-
            logTime 2 ("Parsing " ++ sourceFileName) $
              runParserBytes (PhysicalIdrSrc origin)
                             (isLitFile sourceFileName)
                             False
                             sourcebytes
                             prog
          | Left err => pure ([err], [])
        traverse_ recordWarning ws

        let ns = moduleNS mod
        let allImports = effectiveImports session mod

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
        logTime 2 "Reading imports" $ do
           dirs <- ttcSearchDirectories
           traverse_ (readImport dirs False) allImports
           holdProgram mod.headerLoc (map path allImports)

        update Ctxt { currentNS := miAsNamespace ns, ownNS := miAsNamespace origin }
        errs <- logTime 2 "Processing decls" $
                    processDecls (decls mod)
        totErrs <- logTime 3 ("Totality check overall")
                    getTotalityErrors
        pure (errs ++ totErrs, decls mod))
          (\err => pure ([err], []))
