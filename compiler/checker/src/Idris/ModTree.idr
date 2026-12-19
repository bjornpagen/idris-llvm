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
import Typecomb.Core.Cursor
import Libraries.Data.IntMap
import Libraries.Data.NameMap

import System.Directory

import Data.SortedMap

%default covering

-- Header and body are checked against the same bytes. An installed
-- dependency contributes its name to the import list and no build step.
public export
record BuildMod where
  constructor MkBuildMod
  buildFile : String
  buildNS : ModuleIdent
  source : SourceBuf
  imports : List ModuleIdent

export
Show BuildMod where
  show t = buildFile t ++ " [" ++ showSep ", " (map show (imports t)) ++ "]"

-- A package has already resolved each declared file. A lookup outside
-- that set settles once, including the absence of a local source.
data Discovery = Declared FileName | Visiting | Settled
data Work = Discover ModuleIdent | Finish BuildMod

-- Finish frames are exactly the active import path. Materialise the
-- diagnostic only for a back edge, preserving the parser's import order.
walk : {auto c : Ref Ctxt Defs} ->
       {auto o : Ref ROpts REPLOpts} ->
       List Work -> SortedMap ModuleIdent Discovery -> List BuildMod -> Core (List BuildMod)
walk [] seen done = pure (reverse done)
walk (Finish mod :: rest) seen done =
  walk rest (insert mod.buildNS Settled seen) (mod :: done)
walk (Discover name :: rest) seen done =
  case lookup name seen of
    Just Settled => walk rest seen done
    Just Visiting =>
      let chain = takeWhile (/= name) (mapMaybe active rest)
      in throw (CyclicImports (name :: reverse chain ++ [name]))
    Just (Declared file) => expand file
    Nothing => do
      Just file <- projectSource name
        | Nothing => walk rest (insert name Settled seen) done
      expand file
  where
    active : Work -> Maybe ModuleIdent
    active (Finish mod) = Just mod.buildNS
    active (Discover _) = Nothing

    expand : FileName -> Core (List BuildMod)
    expand file = do
      (bytes, header) <- readHeader file name
      let deps = map (.path) header.imports
      let close = Finish (MkBuildMod file name bytes deps)
      walk (foldr ((::) . Discover) (close :: rest) deps) (insert name Visiting seen) done

buildOrder : {auto c : Ref Ctxt Defs} ->
             {auto o : Ref ROpts REPLOpts} ->
             List (ModuleIdent, String) -> Core (List BuildMod)
buildOrder mains =
  let declared = foldr (\(name, file) => SortedMap.insert name (Declared file)) SortedMap.empty mains
  in walk (map (Discover . fst) mains) declared []

-- The default totality requirement applies to every locally checked
-- source. Changing only the package options leaves all timestamps intact.
needsBuilding : {auto c : Ref Ctxt Defs} ->
                (sourceFile, ttcFile : String) -> List String -> Core Bool
needsBuilding sourceFile ttcFile depFiles = do
  True <- coreLift (exists ttcFile) | False => pure True
  False <- isTTCOutdated ttcFile (sourceFile :: depFiles) | True => pure True
  expected <- totalReq <$> getSession
  Just got <- readTotalReq ttcFile | Nothing => pure True
  pure (got < expected)

buildMod : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           List (String, Found) -> Nat -> Nat -> BuildMod ->
           Core (List Error)
buildMod dirs num len mod
   = do
        let sourceFile = buildFile mod
        let modNamespace = buildNS mod
        ttcFile <- moduleFileName modNamespace "ttc"
        -- We'd expect any errors in nsToPath to have been caught by now
        -- since the imports have been built! But we still have to check.
        files <- (.files) <$> get Ctxt
        depFilesE <- traverse (nsToPathWith files dirs EmptyFC) (imports mod)
        let (ferrs, depChecked) = partitionEithers depFilesE
        let depFiles = map (sourcePath . (.file)) depChecked

        log "import" 20 $ unwords $
          [ "Checking whether to rebuild "
          , sourceFile
          , "(" ++ ttcFile ++ ")"
          , "with dependencies:"
          ] ++ depFiles
        rebuild <- needsBuilding sourceFile ttcFile depFiles

        put Syn initSyntax
        -- A reusable interface needs no primitives or metavariable store.
        -- Missing imports still need a clean context for diagnostics.
        if not rebuild && null ferrs then pure [] else do
          clearCtxt
          addPrimitives
          lazyActive True
          setUnboundImplicits True
          errs <- ifThenElse (not rebuild) (pure []) $
           do u <- newRef UST initUState
              dl <- newRef DLY (the DelayedElabs [])
              let pad = minus (length $ show len) (length $ show num)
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
            List (String, Found) -> Nat -> Nat -> List BuildMod ->
            Core (List Error)
buildMods dirs num len [] = pure []
buildMods dirs num len (m :: ms)
    = case !(buildMod dirs num len m) of
           [] => buildMods dirs (1 + num) len ms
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
              Maybe GoalReporter -> ModuleIdent -> String -> SourceBuf -> Core CheckedSource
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
    checkOne : ModuleIdent -> String -> SourceBuf -> Core (Core (), List PDecl)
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

||| All local roots share one discovery walk and one set of search paths.
export
buildAll : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           List (ModuleIdent, String) -> Core ()
buildAll roots = do
  mods <- buildOrder roots
  [] <- buildMods !ttcSearchDirectories 1 (length mods) mods
    | e :: _ => throw e
  pure ()

||| Check every declared module. Reload only the entry point for lowering,
||| even when the last module checked was unrelated to the program.
export
buildMain : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            ModuleIdent -> String -> List (ModuleIdent, String) -> Core ()
buildMain entry file others = do
  u <- newRef UST initUState
  dl <- newRef DLY (the DelayedElabs [])
  resetContext
  buildAll ((entry, file) :: others)
  ignore (readAsMain entry (OnDisk !(moduleFileName entry "ttc")))
