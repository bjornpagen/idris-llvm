-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Package

import Core.Directory
import Core.Unify

import Data.List
import Data.List1
import Data.String

import Parser.Lexer.Property
import Parser.Lexer.Tables
import Parser.Source
import System
import System.Escape
import System.File

import Libraries.Data.StringMap
import Libraries.Data.WithDefault
import Libraries.Text.Bounded
import Libraries.Text.PrettyPrint.Prettyprinter
import System.Path

import Idris.CommandLine
import Idris.Error
import Idris.Snapshot
import Idris.ProcessIdr
import Idris.REPL.Common
import Idris.SetOptions
import Idris.Syntax

import public Idris.Package.Types

%default covering

installDir : PkgDesc -> String
installDir p = name p
            ++ "-"
            ++ show (fromMaybe (MkPkgVersion (0 ::: [])) (version p))

data DescField  : Type where
  PVersion      : FC -> PkgVersion -> DescField
  PLangVersions : FC -> PkgVersionBounds -> DescField
  PVersionDep   : FC -> String -> DescField
  -- A field that describes the package to a person (its authors, its
  -- licence, ...): read, since prelude's and base's packages write them,
  -- and its text dropped, since nothing here shows a package.
  PDescribes    : DescField
  PDepends      : List Depends -> DescField
  -- A module the package names, as written: `addField` interns it.
  PModules      : List (FC, List1 String) -> DescField
  PMainMod      : FC -> List1 String -> DescField
  PExecutable   : String -> DescField
  POpts         : FC -> String -> DescField
  PSourceDir    : FC -> String -> DescField
  PDataDir      : FC -> String -> DescField
  PBuildDir     : FC -> String -> DescField
  POutputDir    : FC -> String -> DescField
  -- Dependency metadata may mention scripts. Only a script on the
  -- package being built is a request to execute it.
  PUnsupported  : FC -> CheckerRefusal -> DescField

-- Compact `.ipkg` Lexer & Recursive-Descent Parser over `SourceBuf`

data PkgTokKind
  = PKEq | PKIdent String | PKDotIdent (List1 String) | PKProp Property String
  | PKSep | PKDot | PKLte | PKGte | PKLt | PKGt | PKEqOp | PKAndOp
  | PKString String | PKInt Integer

record PkgTok where
  constructor MkPkgTok
  kind  : PkgTokKind
  start : (Int, Int)
  end   : (Int, Int)

splitDotParts : String -> List1 String
splitDotParts = Data.String.split (== '.')

-- Strictly decreasing on `fuel : Nat` (initialized to byte length); every token
-- and skipped run advances `p` by at least 1 byte.
total
lexPkgTokens : SourceBuf -> (lenI : Int) -> (fuel : Nat) -> (p, line, col : Int) ->
               SnocList PkgTok -> IO (Either StopReason (List PkgTok))
lexPkgTokens _ _ Z _ _ _ acc = pure (Right (acc <>> []))
lexPkgTokens src lenI (S fuel) p line col acc =
  if p >= lenI then pure (Right (acc <>> [])) else do
    let step : Int -> Int -> Int -> SnocList PkgTok -> IO (Either StopReason (List PkgTok))
        step nxt l' c' acc' =
          if nxt <= p then pure (Left (NoRuleApply line col))
           else lexPkgTokens src lenI fuel nxt l' c' acc'
        emit : PkgTokKind -> Int -> Int -> Int -> IO (Either StopReason (List PkgTok))
        emit k nxt l' c' = step nxt l' c' (acc :< MkPkgTok k (line, col) (l', c'))
    b <- byteAtIO src p
    isNbsp <- if b == 0xC2 then isUtf8NbspIO src p b else pure False
    if isAsciiSpace b || isNbsp then do
      MkScanPos nxt l' c' <- swarSkipSpacesIO src p line col 0 True
      step nxt l' c' acc
     else if b == 45 && p + 1 < lenI then do
      b1 <- byteAtIO src (p + 1)
      if b1 == 45 then do
        extra <- swarCountByteIO src (p + 2) 45
        let dashEnd = p + 2 + extra
        isClose <- if dashEnd < lenI then (== 125) <$> byteAtIO src dashEnd else pure False
        if isClose then pure (Left (NoRuleApply line col))
         else do
          (eolP, eolC) <- swarScanToEolIO src dashEnd (col + (dashEnd - p))
          step eolP line eolC acc
       else if isAsciiDigit b1 then do
        endP <- swarScanDigitsIO src (p + 1)
        n <- parseRadixIntIO src (p + 1) endP 10
        emit (PKInt (negate n)) endP line (col + (endP - p))
       else pure (Left (NoRuleApply line col))
     else if b == 123 && p + 1 < lenI then do
      isOpen <- (== 45) <$> byteAtIO src (p + 1)
      if isOpen then case !(scanBlockCommentIO src p line col) of
        Just (MkScanPos endP endL endC) => step endP endL endC acc
        Nothing => pure (Left (NoRuleApply line col))
       else pure (Left (NoRuleApply line col))
     else if !(isIdentStartBufIO src p) then do
      (endD, colD) <- scanIdentDashFromIO src p col
      hasDot <- if endD < lenI then (== 46) <$> byteAtIO src endD else pure False
      if not hasDot then do
        txt <- sliceUtf8IO src p endD
        mp <- propertyOfBuf src p (endD - p)
        emit (maybe (PKIdent txt) (\pr => PKProp pr txt) mp) endD line colD
       else if !(isCapStartBufIO src p) then do
        (endN, colN, hasD) <- scanNamespacedIdentIO src p col
        txt <- sliceUtf8IO src p endN
        emit (if hasD then PKDotIdent (splitDotParts txt) else PKIdent txt) endN line colN
       else pure (Left (NoRuleApply line col))
     else if b == 44 then emit PKSep (p + 1) line (col + 1)
     else if b == 46 then emit PKDot (p + 1) line (col + 1)
     else if b == 60 || b == 61 || b == 62 then do
      isEq <- if p + 1 < lenI then (== 61) <$> byteAtIO src (p + 1) else pure False
      let n : Int = if isEq then 2 else 1
          k = if b == 60 then (if isEq then PKLte else PKLt)
               else if b == 61 then (if isEq then PKEqOp else PKEq)
               else (if isEq then PKGte else PKGt)
      emit k (p + n) line (col + n)
     else if b == 38 && p + 1 < lenI then do
      isAnd <- (== 38) <$> byteAtIO src (p + 1)
      if isAnd then emit PKAndOp (p + 2) line (col + 2)
       else pure (Left (NoRuleApply line col))
     else if b == 34 then case !(swarScanPlainStringIO src p line col 0) of
      Just (MkScanPos endP endL endC) =>
        if endP >= p + 2 then do
          txt <- sliceUtf8IO src (p + 1) (endP - 1)
          emit (PKString txt) endP endL endC
         else pure (Left (NoRuleApply line col))
      Nothing => pure (Left (NoRuleApply line col))
     else if isAsciiDigit b then do
      endP <- swarScanDigitsIO src p
      n <- parseRadixIntIO src p endP 10
      emit (PKInt n) endP line (col + (endP - p))
     else pure (Left (NoRuleApply line col))

pkgErr : String -> List PkgTok -> Either ParsingError a
pkgErr msg (t :: _) = Left (Parser.Source.Error msg (Just (MkBounds (fst t.start) (snd t.start) (fst t.end) (snd t.end))))
pkgErr msg [] = Left (Parser.Source.Error msg Nothing)

fcSpan : String -> (Int, Int) -> (Int, Int) -> FC
fcSpan fname s e = MkFC (PhysicalPkgSrc fname) s e

parseIntList : List PkgTok -> Either ParsingError (List1 Nat, (Int, Int), List PkgTok)
parseIntList (MkPkgTok (PKInt n) _ e :: rest) = go (fromInteger n) [<] e rest
  where
    go : Nat -> SnocList Nat -> (Int, Int) -> List PkgTok -> Either ParsingError (List1 Nat, (Int, Int), List PkgTok)
    go h acc lastE (MkPkgTok PKDot _ _ :: MkPkgTok (PKInt k) _ e' :: ts) = go h (acc :< fromInteger k) e' ts
    go h acc lastE (MkPkgTok PKDot _ _ :: ts) = pkgErr "Expected integer" ts
    go h acc lastE ts = Right (h ::: (acc <>> []), lastE, ts)
parseIntList ts = pkgErr "Expected integer" ts

parsePkgName : List PkgTok -> Either ParsingError (String, List PkgTok)
parsePkgName (MkPkgTok (PKIdent s) _ _ :: ts) = Right (s, ts)
parsePkgName (MkPkgTok (PKProp _ s) _ _ :: ts) = Right (s, ts)
parsePkgName ts = pkgErr "Expected package name" ts

parseModIdent : List PkgTok -> Either ParsingError ((Int, Int), (Int, Int), List1 String, List PkgTok)
parseModIdent (MkPkgTok (PKIdent s) s0 e0 :: ts) = Right (s0, e0, s ::: [], ts)
parseModIdent (MkPkgTok (PKProp _ s) s0 e0 :: ts) = Right (s0, e0, s ::: [], ts)
parseModIdent (MkPkgTok (PKDotIdent ps) s0 e0 :: ts) = Right (s0, e0, ps, ts)
parseModIdent ts = pkgErr "Expected module identifier" ts

data PkgBound = BLT PkgVersion Bool | BGT PkgVersion Bool

applyBounds : List PkgBound -> PkgVersionBounds -> List PkgTok -> Either ParsingError PkgVersionBounds
applyBounds [] b _ = Right b
applyBounds (BLT v i :: bs) b ts =
  maybe (applyBounds bs ({ upperBound := Just v, upperInclusive := i } b) ts)
        (\_ => pkgErr "Dependency already has an upper bound" ts) b.upperBound
applyBounds (BGT v i :: bs) b ts =
  maybe (applyBounds bs ({ lowerBound := Just v, lowerInclusive := i } b) ts)
        (\_ => pkgErr "Dependency already has a lower bound" ts) b.lowerBound

parseBoundOne : List PkgTok -> Either ParsingError (List PkgBound, (Int, Int), List PkgTok)
parseBoundOne (MkPkgTok PKLte _ _ :: ts) = do (vs, e, r) <- parseIntList ts; Right ([BLT (MkPkgVersion vs) True], e, r)
parseBoundOne (MkPkgTok PKGte _ _ :: ts) = do (vs, e, r) <- parseIntList ts; Right ([BGT (MkPkgVersion vs) True], e, r)
parseBoundOne (MkPkgTok PKLt  _ _ :: ts) = do (vs, e, r) <- parseIntList ts; Right ([BLT (MkPkgVersion vs) False], e, r)
parseBoundOne (MkPkgTok PKGt  _ _ :: ts) = do (vs, e, r) <- parseIntList ts; Right ([BGT (MkPkgVersion vs) False], e, r)
parseBoundOne (MkPkgTok PKEqOp _ _ :: ts) = do (vs, e, r) <- parseIntList ts; Right ([BLT (MkPkgVersion vs) True, BGT (MkPkgVersion vs) True], e, r)
parseBoundOne ts = pkgErr "Expected version bound" ts

parseBounds : (Int, Int) -> List PkgTok -> Either ParsingError (PkgVersionBounds, (Int, Int), List PkgTok)
parseBounds defEnd ts = case ts of
  (MkPkgTok PKLte _ _ :: _) => parseAll
  (MkPkgTok PKGte _ _ :: _) => parseAll
  (MkPkgTok PKLt _ _ :: _) => parseAll
  (MkPkgTok PKGt _ _ :: _) => parseAll
  (MkPkgTok PKEqOp _ _ :: _) => parseAll
  _ => Right (anyBounds, defEnd, ts)
  where
    more : List PkgBound -> (Int, Int) -> List PkgTok -> Either ParsingError (List PkgBound, (Int, Int), List PkgTok)
    more acc lastE (MkPkgTok PKAndOp _ _ :: r) = do
      (bn, en, r') <- parseBoundOne r
      more (acc ++ bn) en r'
    more acc lastE r = Right (acc, lastE, r)

    parseAll : Either ParsingError (PkgVersionBounds, (Int, Int), List PkgTok)
    parseAll = do
      (b0, e0, r0) <- parseBoundOne ts
      (bs, e1, r1) <- more b0 e0 r0
      bnds <- applyBounds bs anyBounds r1
      Right (bnds, e1, r1)

parseSep : (List PkgTok -> Either ParsingError (a, List PkgTok)) -> List PkgTok -> Either ParsingError (List a, List PkgTok)
parseSep item ts = do
  (x, r) <- item ts
  go [x] r
  where
    go : List a -> List PkgTok -> Either ParsingError (List a, List PkgTok)
    go acc (MkPkgTok PKSep _ _ :: r) = do (y, r') <- item r; go (y :: acc) r'
    go acc r = Right (reverse acc, r)

parseField : String -> List PkgTok -> Either ParsingError (DescField, List PkgTok)
parseField fname (MkPkgTok (PKProp p _) start end :: ts) =
  let strField : (FC -> String -> DescField) -> List PkgTok -> Either ParsingError (DescField, List PkgTok)
      strField ctor (MkPkgTok PKEq _ _ :: MkPkgTok (PKString s) _ e :: r) = Right (ctor (fcSpan fname start e) s, r)
      strField _ (MkPkgTok PKEq _ _ :: r) = pkgErr "Expected string" r
      strField _ r = pkgErr "Expected equals" r
      eqThen : (List PkgTok -> Either ParsingError (DescField, List PkgTok)) -> List PkgTok -> Either ParsingError (DescField, List PkgTok)
      eqThen k (MkPkgTok PKEq _ _ :: r) = k r
      eqThen _ r = pkgErr "Expected equals" r
      describes : FC -> String -> DescField
      describes _ _ = PDescribes
      script : (pr : Property) -> (0 _ : IsScript pr) -> FC -> String -> DescField
      script pr isS fc _ = PUnsupported fc (Script pr isS)
  in case p of
    PropPackage     => pkgErr "Expected property" (MkPkgTok (PKProp p "") start end :: ts)
    PropLangVersion => do (bnds, e, r) <- parseBounds end ts; Right (PLangVersions (fcSpan fname start e) bnds, r)
    PropAuthors     => strField describes ts; PropMaintainers => strField describes ts
    PropLicense     => strField describes ts; PropBrief       => strField describes ts
    PropReadme      => strField describes ts; PropHomepage    => strField describes ts
    PropSourceLoc   => strField describes ts; PropBugTracker  => strField describes ts
    PropOptions     => strField POpts ts;     PropOpts        => strField POpts ts
    PropSourceDir   => strField PSourceDir ts;  PropDataDir     => strField PDataDir ts
    PropBuildDir    => strField PBuildDir ts;   PropOutputDir   => strField POutputDir ts
    PropPrebuild    => strField (script PropPrebuild BeforeBuild) ts
    PropPostbuild   => strField (script PropPostbuild AfterBuild) ts
    PropPreinstall  => strField (script PropPreinstall BeforeInstall) ts
    PropPostinstall => strField (script PropPostinstall AfterInstall) ts
    PropPreclean    => strField (script PropPreclean BeforeClean) ts
    PropPostclean   => strField (script PropPostclean AfterClean) ts
    PropVersion     => eqThen (\r => case r of
      MkPkgTok (PKString v) _ e :: r' => Right (PVersionDep (fcSpan fname start e) v, r')
      _ => do (vs, e, r') <- parseIntList r; Right (PVersion (fcSpan fname start e) (MkPkgVersion vs), r')) ts
    PropDepends     => eqThen (\r => do
      (ds, r') <- parseSep (\t0 => do (nm, t1) <- parsePkgName t0; (bnds, _, t2) <- parseBounds end t1; Right (MkDepends nm bnds, t2)) r
      Right (PDepends ds, r')) ts
    PropModules     => eqThen (\r => do
      (ms, r') <- parseSep (\t0 => do (s0, e0, ps, t1) <- parseModIdent t0; Right ((fcSpan fname s0 e0, ps), t1)) r
      Right (PModules ms, r')) ts
    PropMain        => eqThen (\r => do
      (s0, e0, ps, r') <- parseModIdent r
      Right (PMainMod (fcSpan fname s0 e0) ps, r')) ts
    PropExecutable  => eqThen (\r => case r of
      MkPkgTok (PKString e) _ _ :: r' => Right (PExecutable e, r')
      _ => do (e, r') <- parsePkgName r; Right (PExecutable e, r')) ts
parseField _ (MkPkgTok (PKIdent nm) s e :: ts) =
  pkgErr "Unrecognised property \{show nm}" (MkPkgTok (PKIdent nm) s e :: ts)
parseField _ (MkPkgTok (PKDotIdent ps) s e :: ts) =
  pkgErr "Unrecognised property \{show (List1.last ps)}" (MkPkgTok (PKDotIdent ps) s e :: ts)
parseField _ ts = pkgErr "Expected end of file" ts

parseFields : String -> SnocList DescField -> List PkgTok -> Either ParsingError (List DescField)
parseFields _ acc [] = Right (acc <>> [])
parseFields fname acc ts = do
  (f, rest) <- parseField fname ts
  parseFields fname (acc :< f) rest

parsePkgTokens : String -> List PkgTok -> Either ParsingError (String, List DescField)
parsePkgTokens fname (MkPkgTok (PKProp PropPackage _) _ _ :: rest) = do
  (pkgName, afterName) <- parsePkgName rest
  fields <- parseFields fname [<] afterName
  Right (pkgName, fields)
parsePkgTokens _ ts = pkgErr "Expected property package" ts

parsePkgFileIO : String -> IO (Either Error (String, List DescField))
parsePkgFileIO fname = do
  Right src <- sourceFromFile fname
    | Left err => pure (Left (FileErr fname err))
  Right () <- checkUtf8IO src
    | Left err => pure (Left (fromLexError (PhysicalPkgSrc fname) err))
  let lenI = sourceLen src
  if lenI < 0
    then pure (Left (fromLexError (PhysicalPkgSrc fname) (NoRuleApply 0 0)))
    else case !(lexPkgTokens src lenI (cast lenI) 0 0 0 [<]) of
      Left err => pure (Left (fromLexError (PhysicalPkgSrc fname) err))
      Right toks =>
        case parsePkgTokens fname toks of
          Left pe => pure (Left (fromParsingErrors (PhysicalPkgSrc fname) (pe ::: [])))
          Right val => pure (Right val)

data ParsedMods : Type where

data MainMod : Type where

-- A module's identifier becomes a name here, where the package description
-- is read: the grammar that met it cannot intern it.
internModule : {auto c : Ref Ctxt Defs} ->
               (FC, List1 String) -> Core (FC, ModuleIdent)
internModule (fc, parts)
    = do ids <- traverse intern (forget parts)
         pure (fc, nsAsModuleIdent (nsOf ids))

addField : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           {auto p : Ref ParsedMods (List (FC, ModuleIdent))} ->
           {auto m : Ref MainMod (Maybe (FC, ModuleIdent))} ->
           DescField -> PkgDesc -> Core PkgDesc
addField (PVersion fc n)       pkg = pure $ { version := Just n } pkg
addField (PLangVersions fc bs) pkg = pure $ { langversion := Just bs } pkg
addField (PVersionDep fc n)   pkg
    = do emitWarning (Deprecated fc "version numbers must now be of the form x.y.z" Nothing)
         pure pkg
addField PDescribes          pkg = pure pkg
addField (PDepends ds)       pkg = pure $ { depends := ds } pkg
-- we can't resolve source files for modules without knowing the source directory,
-- so we save them for the second pass
addField (PModules ms)       pkg = do put ParsedMods !(traverse internModule ms)
                                      pure pkg
addField (PMainMod loc n)    pkg = do put MainMod (Just !(internModule (loc, n)))
                                      pure pkg
addField (PExecutable e)     pkg = pure $ { executable := Just e } pkg
addField (POpts fc e)        pkg = pure $ { options := Just (fc, e) } pkg
addField (PSourceDir fc a)   pkg = pure $ { sourcedir := Just a } pkg
addField (PDataDir fc _)     pkg = pkg <$ recordWarning (GenericWarn fc "datadir is ignored: programs find no data files through a package")
addField (PBuildDir fc a)    pkg = pure $ { builddir := Just a } pkg
addField (POutputDir fc a)   pkg = pure $ { outputdir := Just a } pkg
addField (PUnsupported fc r) pkg = pure $ { unsupported $= (:< (fc, r)) } pkg

addFields : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            (setSrc : Bool) ->
            List DescField -> PkgDesc -> Core PkgDesc
addFields setSrc xs desc = do
  p <- newRef ParsedMods []
  m <- newRef MainMod Nothing
  added <- foldlC (flip (addField {p} {m})) desc xs
  when setSrc $ setSourceDir (sourcedir added)
  ms <- get ParsedMods
  mmod <- get MainMod
  if setSrc
    then pure $
      { modules := !(traverse toSource ms)
      , mainmod := !(traverseOpt toSource mmod)
      } added
    else pure added
  where
    toSource : (FC, ModuleIdent) -> Core (ModuleIdent, String)
    toSource (loc, ns) = pure (ns, !(nsToSource loc ns))

-- A dependency contributes only metadata. Reject any hook requested by
-- the root package before compiling or installing its modules.
refuseUnsupported : PkgDesc -> Core ()
refuseUnsupported pkg = case pkg.unsupported <>> [] of
  [] => pure ()
  (fc, r) :: _ => throw (Unsupported fc r)

parsePkgFile : {auto c : Ref Ctxt Defs} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               (setSrc : Bool) -> -- parse package file as a dependency
               String -> Core PkgDesc
parsePkgFile setSrc file = do
    Right (pname, fs) <-
      coreResult (\w => case toPrim (parsePkgFileIO file) w of MkIORes r w' => MkIORes (Right r) w')
        | Left err => do
              Right res <- coreLift (sourceFromFile file)
                | _ => throw err
              setCurrentElabSource res
              doc <- perror err
              throw (UserError (show doc))
    addFields setSrc fs (initPkgDesc pname)

-- Dependency Resolution

-- Choices of packages that no solution has together, and a requirement that
-- fails under them, with the version found for it.
record Conflict where
  constructor MkConflict
  choices : List PackageDir
  wants   : Depends
  found   : Maybe PkgVersion

data Conflicts : Type where

||| Add all dependencies (transitively) from the given package file into the
||| context so modules from each is accessible during compilation.
addDeps :
    {auto c : Ref Ctxt Defs} ->
    {auto s : Ref Syn SyntaxInfo} ->
    {auto o : Ref ROpts REPLOpts} ->
    PkgDesc ->
    Core ()
addDeps pkg = do
  known <- newRef Conflicts []
  let roots = map ([],) pkg.depends
  Right allPkgs <- resolve roots empty
    | Left c => do
        chain <- route c.wants empty roots
        dirs <- (.package_search_paths) <$> getDirs
        throw (GenericMsg EmptyFC (unlines (
          [ "Failed to resolve the dependencies for \{pkg.name}:"
          , "  Required \{c.wants.pkgname} \{show c.wants.pkgbounds} but " ++
            maybe "no matching version is installed." (\v => "only found version \{show v} which is out of bounds.") c.found
          , "  Required by: " ++ joinBy " -> " (pkg.name :: map named (reverse chain))
          , "Searched for packages in:" ] ++ map (indent 2) (!pkgLocalDirectory :: map show dirs))))
  log "package.depends" 10 $ "all depends: \{show allPkgs}"
  traverse_ addPackageDir allPkgs
  where
    named : PackageDir -> String
    named p = "\{p.name}-\{show (fromMaybe defaultVersion p.version)}"

    requires : PackageDir -> Core (List Depends)
    requires p = do
      let file = p.dir </> p.name <.> "ipkg"
      Right h <- coreLift (openFile file Read)
        | Left FileNotFound => pure []
        | Left err => throw (FileErr file err)
      coreLift (closeFile h)
      (.depends) <$> parsePkgFile False file

    -- The shortest way from the package to one that asks for `want`, each
    -- package on it above the one that asks for it.
    route : (want : Depends) -> (seen : StringMap ()) -> List (List PackageDir, Depends) -> Core (List PackageDir)
    route want seen [] = pure []
    route want seen ((via, dep) :: queue) =
      if dep.pkgname == want.pkgname && show dep.pkgbounds == show want.pkgbounds then pure via else do
        new <- filter (\p => isNothing (lookup p.dir seen)) <$> findPkgDirs dep.pkgname dep.pkgbounds
        next <- traverse (\p => map (p :: via,) <$> requires p) new
        route want (foldl (\m, p => insert p.dir () m) seen new) (queue ++ concat next)

    -- We use a backtracking algorithm here: If several versions of
    -- a package are installed, we must try all, which are are
    -- potentially in bounds, because their set of dependencies
    -- might be different across versions and not all of them
    -- might lead to a resolvable situation. Each dependency is with the
    -- package that asks for it, none for the one being built. A conflict
    -- is found once and remembered.
    resolve : {auto k : Ref Conflicts (List Conflict)} ->
              List (List PackageDir, Depends) -> (done : StringMap PackageDir) ->
              Core (Either Conflict (List PackageDir))
    resolve [] done = pure . Right $ snd <$> StringMap.toList done
    resolve ((by, dep) :: deps) done =
      case lookup dep.pkgname done of
        Just pkg =>
          if inBounds pkg.version dep.pkgbounds
            then resolve deps done
            else pure (Left (MkConflict (pkg :: by) dep (pkg.version <|> Just defaultVersion)))
        Nothing => do
          log "package.depends" 50 "adding new dependency: \{dep.pkgname} (\{show dep.pkgbounds})"
          case !(findPkgDirs dep.pkgname dep.pkgbounds) of
            -- this corresponds to what `addPkgDir` does
            [] => if (!getSession).ignoreMissingPkg then resolve deps done
                  else pure (Left (MkConflict by dep Nothing))
            p :: ps => tryAll by p ps
      where
        choose : PackageDir -> Core (Either Conflict (List PackageDir))
        choose p = do
          let done = insert p.name p done
              chosen = \q => map (.dir) (lookup q.name done) == Just q.dir
          Nothing <- find (all chosen . choices) <$> get Conflicts | Just c => pure (Left c)
          Left c <- resolve (map ([p],) !(requires p) ++ deps) done | found => pure found
          update Conflicts (c ::)
          pure (Left c)

        -- Another version is tried only where the failure rests on this one.
        tryAll : (rest : List PackageDir) -> PackageDir -> List PackageDir -> Core (Either Conflict (List PackageDir))
        tryAll rest p ps = do
          Left c <- choose p | found => pure found
          let (mine, others) = partition ((== p.name) . (.name)) c.choices
              here = { choices := nubBy ((==) `on` (.dir)) (rest ++ others) } c
          case (mine, ps) of
            ([], _) => pure (Left c)
            (_, q :: qs) => tryAll here.choices q qs
            (_, []) => pure (Left here)

-- Processing Options

processPackageOptions : {auto c : Ref Ctxt Defs} ->
                        PkgDesc -> Core (List Depends)
processPackageOptions pkg = case pkg.options of
  Nothing => pure []
  Just (fc, opts) => do
    let Right clopts = getOpts (words opts) | Left err => throw (GenericMsg fc err)
    go fc clopts [] []
  where
    go : FC -> List CLOpt -> List Depends -> List CLOpt -> Core (List Depends)
    go _ [] deps rest = preOptions (reverse rest) *> pure (reverse deps)
    go fc (PkgPath p :: xs) deps rest = go fc xs (MkDepends p anyBounds :: deps) rest
    go fc (x@(SourceDir d) :: xs) deps rest = do
      when (cleanPath d /= cleanPath (fromMaybe "" pkg.sourcedir)) $
        throw (GenericMsg fc ("package opts sets --source-dir " ++ d ++
                              " after sourcedir was resolved; use the sourcedir field"))
      go fc xs deps (x :: rest)
    go fc (x :: xs) deps rest = go fc xs deps (x :: rest)

||| Emit captured warnings from inner scope and clear them
||| afterwards (to avoid emitting them in some unrelated
||| codepath later).
withWarnings : Ref Ctxt Defs =>
               Ref Syn SyntaxInfo =>
               Ref ROpts REPLOpts =>
               Core a -> Core a
withWarnings op = do o <- catch op $ \err =>
                           do emit
                              throw err
                     emit
                     pure o
  where
    emit : Core ()
    emit = do
      ignore emitWarnings
      update Ctxt { warnings := [] }

assertIdrisCompatibility : PkgDesc -> Core ()
assertIdrisCompatibility pkg
    = do let Just requiredBounds = pkg.langversion
           | Nothing => pure ()
         unless (inBounds (Just idrisVersion) requiredBounds) $
           throw (GenericMsg emptyFC "\{pkg.name} requires Idris2 \{show requiredBounds} but the installed version of Idris2 is \{show idrisVersion}.")

||| A checked main in the current context, with its output path resolved
||| after all package options have taken effect.
public export
record PackageProgram where
  constructor MkPackageProgram
  world : CheckedWorld
  sourceFile : String
  destination : String

packageModules : PkgDesc -> List (ModuleIdent, String)
packageModules pkg = maybe pkg.modules (:: pkg.modules) pkg.mainmod

export
buildPackage : {auto c : Ref Ctxt Defs} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               String -> Core () -> Core (PkgDesc, Maybe PackageProgram)
buildPackage file bindings = do
  let Just (dir, filename) = splitParent file
    | Nothing => throw (UserError "Expected an .ipkg file")
  unless (isSuffixOf ".ipkg" filename) $ throw (UserError "Expected an .ipkg file")
  unless (dir == "") (setWorkingDir dir)
  pkg <- parsePkgFile True filename
  refuseUnsupported pkg
  assertIdrisCompatibility pkg
  whenJust pkg.builddir setBuildDir
  setOutputDir pkg.outputdir
  extraDeps <- processPackageOptions pkg
  let pkg' = { depends $= (++ extraDeps) } pkg
  withWarnings $ addDeps pkg'
  bindings
  case pkg'.executable of
    Nothing => do
      buildAll (packageModules pkg')
      pure (pkg', Nothing)
    Just exe => do
      let Just (entry, source) = pkg'.mainmod
        | Nothing => throw (UserError "A package executable requires a main module")
      dirs <- getDirs
      let out = fromMaybe (dirs.build_dir </> "exec") dirs.output_dir
      world <- buildMain entry source pkg'.modules
      Right _ <- coreLift (mkdirAll out) | Left err => throw (FileErr out err)
      cwd <- getWorkingDir
      pure (pkg', Just (MkPackageProgram world (cwd </> source) (cwd </> out </> exe)))

-- Each install writes a folder of its own, "$T.1", "$T.2" and so on, and one
-- rename replaces the file "$T", which says which is current: a package is always
-- there. A folder is renamed before it is removed: no reader finds a part of one.
install : PkgDesc -> (src, ttcDir : String) -> Core ()
install pkg src ttcDir = do
  coreLift $ putStrLn "Installing \{pkg.name} to \{ttcDir}"
  new <- sh """
    [ ! -L "${T%/*}" ] && [ ! -L "$T" ] && [ ! -d "$T" ] && /bin/mkdir -p "${T%/*}" && n=$(cat "$T" 2>/dev/null || echo 0) &&
    [ -z "$(find "$T.$n" ! -type d ! -name '*.ttc' 2>/dev/null)" ] || exit 1
    until n=$((n + 1)); /bin/mkdir "$T.$n" 2>/dev/null; do [ -d "$T.$n" ] || exit 1; done; printf %s "$T.$n"
    """
  Left err <- breakpointCore $ do
      traverse_ (copyInterface new . fst) (packageModules pkg)
      writeFile (new ++ ".ipkg") (installedDesc pkg)
      sh """
        N=\{escapeArg new}; O=$T.$(cat "$T" 2>/dev/null); P="${T%/*}/"\{escapeArg pkg.name}.ipkg
        if diff -r "$O" "$N" >/dev/null 2>&1 && diff "$P" "$N.ipkg" >/dev/null 2>&1; then /bin/rm -rf "$N" "$N.ipkg"; exit; fi
        /bin/mv -f "$N.ipkg" "$P" || exit 1
        printf %s "${N##*.}" > "$N.now" && /bin/mv -f "$N.now" "$T" || exit 1
        /bin/mv "$O" "$O.old" 2>/dev/null && /bin/rm -rf "$O.old"; :
        """
    | Right _ => pure ()
  sh "N=\{escapeArg new}; [ \"$(cat \"$T\" 2>/dev/null)\" = \"${N##*.}\" ] || /bin/rm -rf \"$N\"; /bin/rm -rf \"$N.ipkg\" \"$N.now\"; /bin/rmdir \"${T%/*}\" 2>/dev/null; :" *> throw err
  where
    sh : String -> Core String
    sh cmd = do
      (said, 0) <- coreLift (run "T=\{escapeArg ttcDir}\n\{cmd}")
        | _ => throw (UserError "cannot install to \{ttcDir}: if it is a folder or a link, remove it; otherwise it is not writable or holds other files")
      pure said

    copyInterface : String -> ModuleIdent -> Core ()
    copyInterface new ns = do
      let file = ModuleIdent.toPath ns <.> "ttc"
          dest = new </> file
      Right _ <- coreLift (mkdirAll (maybe "" fst (splitParent dest))) | Left err => throw (FileErr dest err)
      Right _ <- coreLift (copyFile (src </> file) dest) | Left (err, _) => throw (FileErr (src </> file) err)
      pure ()

-- Resolve paths in the package directory. The driver publishes the
-- interfaces only after a successful link, outside the checker session.
export
prepareInstall : {auto c : Ref Ctxt Defs} -> PkgDesc -> Core (Core ())
prepareInstall pkg = do
  src <- [| getWorkingDir </> ttcBuildDirectory |]
  ttc <- [| (fromMaybe "" <$> coreLift (getEnv "DESTDIR")) ++ ttcInstallDirectory (installDir pkg) |]
  pure (install pkg src ttc)
