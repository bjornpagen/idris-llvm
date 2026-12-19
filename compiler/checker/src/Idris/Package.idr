-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Package

import Control.WellFounded
import Core.Directory
import Core.Unify

import Data.DPair
import Data.List1
import Data.Maybe
import Data.Nat
import Data.Nat.Order.Properties
import Data.SortedMap
import Data.String

import Parser.Lex
import Parser.Lexer.Property
import Parser.Lexer.Tables
import Parser.Source
import Typecomb.Core.Cursor
import Typecomb.Direct
import Typecomb.Lex.Swar
import System
import System.Directory
import System.File

import Libraries.Data.StringMap
import Libraries.Data.WithDefault
import Libraries.Text.Bounded
import Libraries.Utils.Path
import Libraries.Text.PrettyPrint.Prettyprinter.Render.String

import Idris.CommandLine
import Idris.Error
import Idris.ModTree
import Idris.Pretty
import Idris.ProcessIdr
import Idris.REPL.Common
import Idris.SetOptions
import Idris.Syntax
import Idris.Version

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

--------------------------------------------------------------------------------
-- Typecomb SWAR Lexer & Direct-Style Parser for `.ipkg` Package Descriptions
--------------------------------------------------------------------------------

PK_EQUALS    : TokTag; PK_EQUALS    = 1
PK_IDENT     : TokTag; PK_IDENT     = 2
PK_DOT_IDENT : TokTag; PK_DOT_IDENT = 3
PK_PROPERTY  : TokTag; PK_PROPERTY  = 4
PK_SEP       : TokTag; PK_SEP       = 5
PK_DOT       : TokTag; PK_DOT       = 6
PK_LTE       : TokTag; PK_LTE       = 7
PK_GTE       : TokTag; PK_GTE       = 8
PK_LT        : TokTag; PK_LT        = 9
PK_GT        : TokTag; PK_GT        = 10
PK_EQOP      : TokTag; PK_EQOP      = 11
PK_ANDOP     : TokTag; PK_ANDOP     = 12
PK_STRING    : TokTag; PK_STRING    = 13
PK_INT       : TokTag; PK_INT       = 14

data PkgFuel : Type where
  PFZ : PkgFuel
  PFS : PkgFuel -> PkgFuel

total
mkPkgFuel : Nat -> PkgFuel
mkPkgFuel Z = PFZ
mkPkgFuel (S k) = PFS (mkPkgFuel k)

total
pkgFuel256 : PkgFuel
pkgFuel256 = mkPkgFuel 256

total
mkPkgRamp : Nat -> PkgFuel -> List PkgFuel
mkPkgRamp Z _ = []
mkPkgRamp (S k) f = f :: mkPkgRamp k (PFS f)

total
pkgRamp22 : List PkgFuel
pkgRamp22 = mkPkgRamp 22 PFZ

record PkgLexSt where
  constructor MkPkgLexSt
  plPos  : Int
  plLine : Int
  plCol  : Int
  plW    : TapeWriter

total
lexPkgBufIO : SourceBuf -> IO (Either StopReason TokenTape)
lexPkgBufIO src = do
  let len = sourceLen src
      initCap = max 16 (prim__shr_Int len 2)
  Just w0 <- newTapeWriter initCap
    | Nothing => pure (Left (NoRuleApply 0 0))
  go pkgRamp22 len (MkPkgLexSt 0 0 0 w0)
  where
    total
    leaf : PkgFuel -> Int -> PkgLexSt -> IO (Either (Either StopReason TokenTape) PkgLexSt)
    leaf PFZ _ st = pure (Right st)
    leaf (PFS k) len (MkPkgLexSt p line col w) =
      if p >= len then do
        tape <- freezeTapeWriter w src (packLC line col)
        pure (Left (Right tape))
      else do
        b <- byteAtIO src p
        isNbsp <- if b == 0xC2 then isUtf8NbspIO src p b else pure False
        if isAsciiSpace b || isNbsp
          then do
            MkScanPos nxt l' c' <- swarSkipSpacesIO src p line col 0 True
            leaf k len (MkPkgLexSt nxt l' c' w)
          else if b == 45
            then if p + 1 < len
              then do
                b1 <- byteAtIO src (p + 1)
                if b1 == 45
                  then do
                    extra <- swarCountByteIO src (p + 2) 45
                    let dashEnd = p + 2 + extra
                    isClose <- if dashEnd < len then (== 125) <$> byteAtIO src dashEnd else pure False
                    if isClose
                      then pure (Left (Left (NoRuleApply line col)))
                      else do
                        (eolP, eolC) <- swarScanToEolIO src dashEnd (col + (dashEnd - p))
                        leaf k len (MkPkgLexSt eolP line eolC w)
                  else if isAsciiDigit b1
                    then do
                      endP <- swarScanDigitsIO src (p + 1)
                      let endC = col + (endP - p)
                      w' <- pushTapeTokIO w PK_INT 0 p (endP - p) (packLC line col) (packLC line endC)
                      leaf k len (MkPkgLexSt endP line endC w')
                    else pure (Left (Left (NoRuleApply line col)))
              else pure (Left (Left (NoRuleApply line col)))
          else if b == 123
            then do
              isOpen <- if p + 1 < len then (== 45) <$> byteAtIO src (p + 1) else pure False
              if isOpen
                then case !(scanBlockCommentIO src p line col) of
                  Just (MkScanPos endP endL endC) => leaf k len (MkPkgLexSt endP endL endC w)
                  Nothing => pure (Left (Left (NoRuleApply line col)))
                else pure (Left (Left (NoRuleApply line col)))
          else if !(isIdentStartBufIO src p)
            then do
              (endD, colD) <- scanIdentDashFromIO src p col
              hasTrailDot <- if endD < len then (== 46) <$> byteAtIO src endD else pure False
              if not hasTrailDot
                then do
                  mp <- propertyOfBuf src p (endD - p)
                  let tag = case mp of { Just _ => PK_PROPERTY; Nothing => PK_IDENT }
                  w' <- pushTapeTokIO w tag 0 p (endD - p) (packLC line col) (packLC line colD)
                  leaf k len (MkPkgLexSt endD line colD w')
                else if !(isCapStartBufIO src p)
                  then do
                    (endN, colN, hasDot) <- scanNamespacedIdentIO src p col
                    let tag = if hasDot then PK_DOT_IDENT else PK_IDENT
                    w' <- pushTapeTokIO w tag 0 p (endN - p) (packLC line col) (packLC line colN)
                    leaf k len (MkPkgLexSt endN line colN w')
                  else pure (Left (Left (NoRuleApply line col)))
          else if b == 44
            then do
              w' <- pushTapeTokIO w PK_SEP 0 p 1 (packLC line col) (packLC line (col + 1))
              leaf k len (MkPkgLexSt (p + 1) line (col + 1) w')
          else if b == 46
            then do
              w' <- pushTapeTokIO w PK_DOT 0 p 1 (packLC line col) (packLC line (col + 1))
              leaf k len (MkPkgLexSt (p + 1) line (col + 1) w')
          else if b == 60
            then do
              isEq <- if p + 1 < len then (== 61) <$> byteAtIO src (p + 1) else pure False
              if isEq
                then do
                  w' <- pushTapeTokIO w PK_LTE 0 p 2 (packLC line col) (packLC line (col + 2))
                  leaf k len (MkPkgLexSt (p + 2) line (col + 2) w')
                else do
                  w' <- pushTapeTokIO w PK_LT 0 p 1 (packLC line col) (packLC line (col + 1))
                  leaf k len (MkPkgLexSt (p + 1) line (col + 1) w')
          else if b == 62
            then do
              isEq <- if p + 1 < len then (== 61) <$> byteAtIO src (p + 1) else pure False
              if isEq
                then do
                  w' <- pushTapeTokIO w PK_GTE 0 p 2 (packLC line col) (packLC line (col + 2))
                  leaf k len (MkPkgLexSt (p + 2) line (col + 2) w')
                else do
                  w' <- pushTapeTokIO w PK_GT 0 p 1 (packLC line col) (packLC line (col + 1))
                  leaf k len (MkPkgLexSt (p + 1) line (col + 1) w')
          else if b == 61
            then do
              isEq <- if p + 1 < len then (== 61) <$> byteAtIO src (p + 1) else pure False
              if isEq
                then do
                  w' <- pushTapeTokIO w PK_EQOP 0 p 2 (packLC line col) (packLC line (col + 2))
                  leaf k len (MkPkgLexSt (p + 2) line (col + 2) w')
                else do
                  w' <- pushTapeTokIO w PK_EQUALS 0 p 1 (packLC line col) (packLC line (col + 1))
                  leaf k len (MkPkgLexSt (p + 1) line (col + 1) w')
          else if b == 38
            then do
              isAnd <- if p + 1 < len then (== 38) <$> byteAtIO src (p + 1) else pure False
              if isAnd
                then do
                  w' <- pushTapeTokIO w PK_ANDOP 0 p 2 (packLC line col) (packLC line (col + 2))
                  leaf k len (MkPkgLexSt (p + 2) line (col + 2) w')
                else pure (Left (Left (NoRuleApply line col)))
          else if b == 34
            then case !(swarScanPlainStringIO src p line col 0) of
              Just (MkScanPos endP endL endC) => do
                w' <- pushTapeTokIO w PK_STRING 0 (p + 1) ((endP - p) - 2) (packLC line col) (packLC endL endC)
                leaf k len (MkPkgLexSt endP endL endC w')
              Nothing => pure (Left (Left (NoRuleApply line col)))
          else if isAsciiDigit b
            then do
              endP <- swarScanDigitsIO src p
              let endC = col + (endP - p)
              w' <- pushTapeTokIO w PK_INT 0 p (endP - p) (packLC line col) (packLC line endC)
              leaf k len (MkPkgLexSt endP line endC w')
          else pure (Left (Left (NoRuleApply line col)))

    total
    bin : PkgFuel -> Int -> PkgLexSt -> IO (Either (Either StopReason TokenTape) PkgLexSt)
    bin PFZ len st = leaf pkgFuel256 len st
    bin (PFS k) len st =
      case !(bin k len st) of
        Left done => pure (Left done)
        Right st1 => bin k len st1

    total
    go : List PkgFuel -> Int -> PkgLexSt -> IO (Either StopReason TokenTape)
    go [] _ st = pure (Left (NoRuleApply st.plLine st.plCol))
    go (f :: fs) len st =
      case !(bin f len st) of
        Left done => pure done
        Right st1 => go fs len st1

total
splitDotSliceIO : SourceBuf -> Int -> Int -> IO (List String, String)
splitDotSliceIO src off len = go pkgRamp22 [<] off off (off + len)
  where
    total
    leaf : PkgFuel -> SnocList String -> Int -> Int -> Int -> IO (Either (List String, String) (SnocList String, Int, Int))
    leaf PFZ acc segStart cur _ = pure (Right (acc, segStart, cur))
    leaf (PFS k) acc segStart cur end =
      if cur >= end then do
        lastSeg <- sliceUtf8IO src segStart end
        pure (Left (acc <>> [], lastSeg))
      else do
        b <- byteAtIO src cur
        if b == 46
          then do
            seg <- sliceUtf8IO src segStart cur
            leaf k (acc :< seg) (cur + 1) (cur + 1) end
          else leaf k acc segStart (cur + 1) end

    total
    bin : PkgFuel -> SnocList String -> Int -> Int -> Int -> IO (Either (List String, String) (SnocList String, Int, Int))
    bin PFZ acc s c e = leaf pkgFuel256 acc s c e
    bin (PFS k) acc s c e =
      case !(bin k acc s c e) of
        Left done => pure (Left done)
        Right (a1, s1, c1) => bin k a1 s1 c1 e

    total
    go : List PkgFuel -> SnocList String -> Int -> Int -> Int -> IO (List String, String)
    go [] acc segStart _ end = do
      lastSeg <- sliceUtf8IO src segStart end
      pure (acc <>> [], lastSeg)
    go (f :: fs) acc segStart cur end =
      case !(bin f acc segStart cur end) of
        Left done => pure done
        Right (a1, s1, c1) => go fs a1 s1 c1 end

PkgState : (0 rem : Nat) -> Type
PkgState rem = DirectState () rem

PkgRes : (0 c : Bool) -> (0 rem : Nat) -> Type -> Type
PkgRes c rem a = DirectRes c rem () ParsingError a

total %inline
pkgLoc : TokenTape -> PkgState rem -> IO (Int, Int)
pkgLoc tape st = unpackPos <$> tapeStartLCIO tape (dsPos st)

total %inline
pkgErrAt : TokenTape -> String -> Int -> IO ParsingError
pkgErrAt tape msg pos = Parser.Source.Error msg <$> tapeBoundsIO tape pos

total %inline
pkgFail : {0 r, rem : Nat} -> TokenTape -> String -> PkgState r -> IO (PkgRes c rem a)
pkgFail tape msg st = do
  e <- pkgErrAt tape msg (dsPos st)
  pure (DErr st Recoverable (e ::: []))

total %inline
pkgTag : TokenTape -> TokTag -> String -> {0 rem : Nat} -> PkgState rem -> IO (PkgRes True rem ())
pkgTag tape want msg st =
  case !(expectTagIO tape want (pkgErrAt tape msg) st) of
    DOk sp st' _ => pure (DOk sp st' ())
    DErr st' sev es => pure (DErr st' sev es)

total
pkgIntIO : TokenTape -> {0 rem : Nat} -> PkgState rem -> IO (PkgRes True rem Integer)
pkgIntIO tape st =
  case !(expectTagIO tape PK_INT (pkgErrAt tape "Expected integer") st) of
    DOk sp st' tokPos => do
      off <- tapeOffIO tape tokPos
      len <- tapeLenIO tape tokPos
      b0  <- byteAtIO tape.src off
      val <- if b0 == 45
               then negate <$> parseRadixIntIO tape.src (off + 1) (off + len) 10
               else parseRadixIntIO tape.src off (off + len) 10
      pure (DOk sp st' val)
    DErr st' sev es => pure (DErr st' sev es)

total
pkgStringIO : TokenTape -> {0 rem : Nat} -> PkgState rem -> IO (PkgRes True rem String)
pkgStringIO tape st =
  case !(expectTagIO tape PK_STRING (pkgErrAt tape "Expected string") st) of
    DOk sp st' tokPos => do
      s <- tapeSliceIO tape tokPos
      pure (DOk sp st' s)
    DErr st' sev es => pure (DErr st' sev es)

total
pkgPackageNameIO : TokenTape -> {0 rem : Nat} -> PkgState rem -> IO (PkgRes True rem String)
pkgPackageNameIO tape st = do
  t <- tapeTagIO tape (dsPos st)
  if t == PK_IDENT || t == PK_PROPERTY then
    case stepTok (Parser.Source.Error "Expected package name" Nothing) st of
      DOk sp st' tokPos => do
        s <- tapeSliceIO tape tokPos
        pure (DOk sp st' s)
      DErr st' sev es => pure (DErr st' sev es)
    else pkgFail tape "Expected package name" st

total
pkgModuleIdentIO : TokenTape -> {0 rem : Nat} -> PkgState rem -> IO (PkgRes True rem (List1 String))
pkgModuleIdentIO tape st = do
  t <- tapeTagIO tape (dsPos st)
  if t == PK_IDENT || t == PK_PROPERTY
    then
      case stepTok (Parser.Source.Error "Expected module identifier" Nothing) st of
        DOk sp st' tokPos => do
          s <- tapeSliceIO tape tokPos
          pure (DOk sp st' (s ::: []))
        DErr st' sev es => pure (DErr st' sev es)
    else if t == PK_DOT_IDENT
      then
        case stepTok (Parser.Source.Error "Expected module identifier" Nothing) st of
          DOk sp st' tokPos => do
            off <- tapeOffIO tape tokPos
            len <- tapeLenIO tape tokPos
            (ns, m) <- splitDotSliceIO tape.src off len
            pure (DOk sp st' (lappend ns (m ::: [])))
          DErr st' sev es => pure (DErr st' sev es)
    else pkgFail tape "Expected module identifier" st

total
pkgHeadingIO : TokenTape -> {0 rem : Nat} -> PkgState rem -> IO (PkgRes True rem ())
pkgHeadingIO tape st = do
  t <- tapeTagIO tape (dsPos st)
  if t == PK_PROPERTY
    then do
      s <- tapeSliceIO tape (dsPos st)
      case propertyOf s of
        Just PropPackage =>
          case stepTok (Parser.Source.Error "Expected property package" Nothing) st of
            DOk sp st' _ => pure (DOk sp st' ())
            DErr st' sev es => pure (DErr st' sev es)
        _ => pkgFail tape "Expected property package" st
    else pkgFail tape "Expected property package" st

-- A property written with a value, with the evidence that it is one.
total
assignedProperty : TokenTape -> {0 rem : Nat} -> PkgState rem -> IO (PkgRes True rem (Subset Property (\p => propertyForm p = Assigned)))
assignedProperty tape st = do
  t <- tapeTagIO tape (dsPos st)
  if t == PK_PROPERTY
    then do
      s <- tapeSliceIO tape (dsPos st)
      case propertyOf s of
        Just p =>
          case assigned p of
            Just ev =>
              case stepTok (Parser.Source.Error "Expected property" Nothing) st of
                DOk sp st' _ => pure (DOk sp st' ev)
                DErr st' sev es => pure (DErr st' sev es)
            Nothing => pkgFail tape "Expected property" st
        Nothing => pkgFail tape "Expected property" st
    else pkgFail tape "Expected property" st
  where
    total
    assigned : (p : Property) -> Maybe (Subset Property (\q => propertyForm q = Assigned))
    assigned p with (propertyForm p) proof written
      _ | Assigned = Just (Element p written)
      _ | Heading = Nothing
      _ | Bounded = Nothing

-- The property written with bounds.
total
langVersionProperty : TokenTape -> {0 rem : Nat} -> PkgState rem -> IO (PkgRes True rem ())
langVersionProperty tape st = do
  t <- tapeTagIO tape (dsPos st)
  if t == PK_PROPERTY
    then do
      s <- tapeSliceIO tape (dsPos st)
      case propertyOf s of
        Just PropLangVersion =>
          case stepTok (Parser.Source.Error "Expected property langversion" Nothing) st of
            DOk sp st' _ => pure (DOk sp st' ())
            DErr st' sev es => pure (DErr st' sev es)
        _ => pkgFail tape "Expected property langversion" st
    else pkgFail tape "Expected property langversion" st

total
pkgSep : {0 bound, rem : Nat} -> TokenTape -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
         PkgState rem ->
         ({0 r : Nat} -> (0 leStep : LTE r rem) -> PkgState r -> IO (PkgRes True r a)) ->
         IO (PkgRes True rem (List a))
pkgSep tape acc le st item =
  case !(sepBy1IO acc le st (pkgTag tape PK_SEP "Expected separator") item) of
    DOk sp st' xs => pure (DOk sp st' (forget xs))
    DErr st' sev es => pure (DErr st' sev es)

-- A field: its property read once, as the lexer's kind, then what that
-- property is written with.
total
field : {0 bnd, rem : Nat} -> String -> TokenTape -> (0 acc : Accessible LT bnd) -> (0 le : LTE rem bnd) ->
        PkgState rem -> IO (PkgRes True rem DescField)
field fname tape acc le st0 =
  altIO st0
    (\st => do
      start <- pkgLoc tape st
      case !(langVersionProperty tape st) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 () => do
          res <- mustWorkRes <$> langversions (transitive (stepLte sp1) le) st1
          case res of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 lvs => do
              end <- pkgLoc tape st2
              pure (DOk (stepAdd sp1 sp2) st2 (PLangVersions (fcFrom start end) lvs)))
    (\st => do
      start <- pkgLoc tape st
      case !(assignedProperty tape st) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 (Element p written) => do
          res <- mustWorkRes <$> valueOf p written start (transitive (stepLte sp1) le) st1
          case res of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 v => pure (DOk (stepAdd sp1 sp2) st2 v))
  where
    data Bound = LT PkgVersion Bool | GT PkgVersion Bool

    total
    fcFrom : (Int, Int) -> (Int, Int) -> FC
    fcFrom start end = MkFC (PhysicalPkgSrc fname) start end

    total
    boundOp : {0 r : Nat} -> (0 leR : LTE r bnd) ->
              ({0 r' : Nat} -> PkgState r' -> IO (PkgRes True r' ())) ->
              (PkgVersion -> List Bound) ->
              PkgState r -> IO (PkgRes True r (List Bound))
    boundOp leR op mk st =
      case !(op st) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 () =>
          case !(sepBy1IO acc (transitive (stepLte sp1) leR) st1
                   (pkgTag tape PK_DOT "Expected dot")
                   (\_, s => pkgIntIO tape s)) of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 vs => pure (DOk (stepAdd sp1 sp2) st2 (mk (MkPkgVersion (fromInteger <$> vs))))

    total
    bound : {0 r : Nat} -> (0 leR : LTE r bnd) -> PkgState r -> IO (PkgRes True r (List Bound))
    bound leR st =
      altIO st (boundOp leR (pkgTag tape PK_LTE "Expected <=") (\v => [LT v True])) $ \s1 =>
      altIO s1 (boundOp leR (pkgTag tape PK_GTE "Expected >=") (\v => [GT v True])) $ \s2 =>
      altIO s2 (boundOp leR (pkgTag tape PK_LT  "Expected <")  (\v => [LT v False])) $ \s3 =>
      altIO s3 (boundOp leR (pkgTag tape PK_GT  "Expected >")  (\v => [GT v False])) $ \s4 =>
               (boundOp leR (pkgTag tape PK_EQOP "Expected ==") (\v => [LT v True, GT v True]) s4)

    total
    mkBound : {0 r : Nat} -> List Bound -> PkgVersionBounds -> PkgState r -> IO (PkgRes False r PkgVersionBounds)
    mkBound (LT b i :: bs) pkgbs st =
      maybe (mkBound bs ({ upperBound := Just b, upperInclusive := i } pkgbs) st)
            (\_ => pkgFail tape "Dependency already has an upper bound" st)
            pkgbs.upperBound
    mkBound (GT b i :: bs) pkgbs st =
      maybe (mkBound bs ({ lowerBound := Just b, lowerInclusive := i } pkgbs) st)
            (\_ => pkgFail tape "Dependency already has a lower bound" st)
            pkgbs.lowerBound
    mkBound [] pkgbs st = pure (DOk StepSame st pkgbs)

    total
    langversions : {0 r : Nat} -> (0 leR : LTE r bnd) -> PkgState r -> IO (PkgRes False r PkgVersionBounds)
    langversions leR st =
      case !(sepByIO acc leR st (pkgTag tape PK_ANDOP "Expected &&") (\leS, s => bound (transitive leS leR) s)) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 bs =>
          case !(mkBound (concat bs) anyBounds st1) of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 v => pure (DOk (stepAdd sp1 sp2) st2 v)

    total
    depends : {0 r : Nat} -> (0 leR : LTE r bnd) -> PkgState r -> IO (PkgRes True r Depends)
    depends leR st =
      case !(pkgPackageNameIO tape st) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 name =>
          let 0 le1 = transitive (stepLte sp1) leR in
          case !(sepByIO acc le1 st1 (pkgTag tape PK_ANDOP "Expected &&") (\leS, s => bound (transitive leS le1) s)) of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 bs =>
              case !(mkBound (concat bs) anyBounds st2) of
                DErr sE f e => pure (DErr sE f e)
                DOk sp3 st3 bnds => pure (DOk (stepAdd (stepAdd sp1 sp2) sp3) st3 (MkDepends name bnds))

    total
    str : {0 r : Nat} -> (FC -> String -> DescField) -> (start : (Int, Int)) -> PkgState r -> IO (PkgRes True r DescField)
    str fieldConstructor start st =
      case !(pkgTag tape PK_EQUALS "Expected equals" st) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 () =>
          case !(pkgStringIO tape st1) of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 s => do
              end <- pkgLoc tape st2
              pure (DOk (stepAdd sp1 sp2) st2 (fieldConstructor (fcFrom start end) s))

    total
    describes : FC -> String -> DescField
    describes _ _ = PDescribes

    total
    script : (p : Property) -> (0 _ : IsScript p) -> FC -> String -> DescField
    script p isScript fc _ = PUnsupported fc (Script p isScript)

    total
    valueOf : {0 r : Nat} -> (p : Property) -> (0 _ : propertyForm p = Assigned) ->
              (start : (Int, Int)) -> (0 leR : LTE r bnd) -> PkgState r -> IO (PkgRes True r DescField)
    valueOf PropPackage Refl _ _ _ impossible
    valueOf PropLangVersion Refl _ _ _ impossible
    valueOf PropAuthors _ start _ st = str describes start st
    valueOf PropMaintainers _ start _ st = str describes start st
    valueOf PropLicense _ start _ st = str describes start st
    valueOf PropBrief _ start _ st = str describes start st
    valueOf PropReadme _ start _ st = str describes start st
    valueOf PropHomepage _ start _ st = str describes start st
    valueOf PropSourceLoc _ start _ st = str describes start st
    valueOf PropBugTracker _ start _ st = str describes start st
    valueOf PropOptions _ start _ st = str POpts start st
    valueOf PropOpts _ start _ st = str POpts start st
    valueOf PropSourceDir _ start _ st = str PSourceDir start st
    valueOf PropDataDir _ start _ st = str PDataDir start st
    valueOf PropBuildDir _ start _ st = str PBuildDir start st
    valueOf PropOutputDir _ start _ st = str POutputDir start st
    valueOf PropPrebuild _ start _ st = str (script PropPrebuild BeforeBuild) start st
    valueOf PropPostbuild _ start _ st = str (script PropPostbuild AfterBuild) start st
    valueOf PropPreinstall _ start _ st = str (script PropPreinstall BeforeInstall) start st
    valueOf PropPostinstall _ start _ st = str (script PropPostinstall AfterInstall) start st
    valueOf PropPreclean _ start _ st = str (script PropPreclean BeforeClean) start st
    valueOf PropPostclean _ start _ st = str (script PropPostclean AfterClean) start st
    valueOf PropVersion _ start leR st =
      case !(pkgTag tape PK_EQUALS "Expected equals" st) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 () =>
          case !(altEitherIO st1
                   (pkgStringIO tape)
                   (\s => sepBy1IO acc (transitive (stepLte sp1) leR) s
                            (pkgTag tape PK_DOT "Expected dot")
                            (\_, s' => pkgIntIO tape s'))) of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 vs => do
              end <- pkgLoc tape st2
              let fc = fcFrom start end
              case vs of
                Left v   => pure (DOk (stepAdd sp1 sp2) st2 (PVersionDep fc v))
                Right ns => pure (DOk (stepAdd sp1 sp2) st2 (PVersion fc (MkPkgVersion (fromInteger <$> ns))))
    valueOf PropDepends _ _ leR st =
      case !(pkgTag tape PK_EQUALS "Expected equals" st) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 () =>
          let 0 le1 = transitive (stepLte sp1) leR in
          case !(pkgSep tape acc le1 st1 (\leS, s => depends (transitive leS le1) s)) of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 ds => pure (DOk (stepAdd sp1 sp2) st2 (PDepends ds))
    valueOf PropModules _ _ leR st =
      case !(pkgTag tape PK_EQUALS "Expected equals" st) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 () =>
          case !(pkgSep tape acc (transitive (stepLte sp1) leR) st1 (\_, ys => do
                   s <- pkgLoc tape ys
                   case !(pkgModuleIdentIO tape ys) of
                     DErr sE f e => pure (DErr sE f e)
                     DOk spM st2 m => do
                       e <- pkgLoc tape st2
                       pure (DOk spM st2 (fcFrom s e, m)))) of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 ms => pure (DOk (stepAdd sp1 sp2) st2 (PModules ms))
    valueOf PropMain _ _ _ st =
      case !(pkgTag tape PK_EQUALS "Expected equals" st) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 () => do
          s <- pkgLoc tape st1
          case !(pkgModuleIdentIO tape st1) of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 m => do
              e <- pkgLoc tape st2
              pure (DOk (stepAdd sp1 sp2) st2 (PMainMod (fcFrom s e) m))
    valueOf PropExecutable _ _ _ st =
      case !(pkgTag tape PK_EQUALS "Expected equals" st) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp1 st1 () =>
          case !(altIO st1 (pkgStringIO tape) (pkgPackageNameIO tape)) of
            DErr sE f e => pure (DErr sE f e)
            DOk sp2 st2 e => pure (DOk (stepAdd sp1 sp2) st2 (PExecutable e))

total
parsePkgDesc : {0 rem : Nat} -> String -> TokenTape -> (0 acc : Accessible LT rem) ->
               PkgState rem -> IO (PkgRes True rem (String, List DescField))
parsePkgDesc fname tape acc st0 =
  case !(pkgHeadingIO tape st0) of
    DErr sE f e => pure (DErr sE f e)
    DOk sp1 st1 () =>
      case !(pkgPackageNameIO tape st1) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp2 st2 name =>
          let 0 le2 = stepLte (stepAdd sp1 sp2) in
          case !(manyIO acc le2 st2 (\leS, s => field fname tape acc (transitive leS le2) s)) of
            DErr sE f e => pure (DErr sE f e)
            DOk sp3 st3 fields => do
              let pos = dsPos st3
              t <- tapeTagIO tape pos
              if t == TOK_END_INPUT
                then pure (DOk (stepAdd (stepAdd sp1 sp2) sp3) st3 (name, fields))
                else if t == PK_IDENT || t == PK_PROPERTY
                  then do
                    nm <- tapeSliceIO tape pos
                    pkgFail tape "Unrecognised property \{show nm}" st3
                else if t == PK_DOT_IDENT
                  then do
                    off <- tapeOffIO tape pos
                    len <- tapeLenIO tape pos
                    (_, nm) <- splitDotSliceIO tape.src off len
                    pkgFail tape "Unrecognised property \{show nm}" st3
                else pkgFail tape "Expected end of file" st3

parsePkgFileIO : String -> IO (Either Error (String, List DescField))
parsePkgFileIO fname = do
  Right src <- sourceFromFile fname
    | Left err => pure (Left (FileErr fname err))
  case !(lexPkgBufIO src) of
    Left err => pure (Left (fromLexError (PhysicalPkgSrc fname) err))
    Right tape =>
      case !(runDirectIO tape () (\acc, st => parsePkgDesc fname tape acc st)) of
        Left errs => pure (Left (fromParsingErrors (PhysicalPkgSrc fname) errs))
        Right (_, val) => pure (Right val)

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
addField (PDataDir fc a)     pkg = pure $ { datadir := Just a } pkg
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
  added <- go {p} {m} xs desc
  when setSrc $ setSourceDir (sourcedir added)
  ms <- get ParsedMods
  mmod <- get MainMod
  pure $
    { modules := !(traverse toSource ms)
    , mainmod := !(traverseOpt toSource mmod)
    } added
  where
    toSource : (FC, ModuleIdent) -> Core (ModuleIdent, String)
    toSource (loc, ns) = pure (ns, !(nsToSource loc ns))
    go : {auto p : Ref ParsedMods (List (FC, ModuleIdent))} ->
         {auto m : Ref MainMod (Maybe (FC, ModuleIdent))} ->
         List DescField -> PkgDesc -> Core PkgDesc
    go [] dsc = pure dsc
    go (x :: xs) dsc = go xs !(addField x dsc)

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
              Right res <- coreLift (readFile file)
                | _ => throw err
              setCurrentElabSource res
              doc <- perror err
              throw (UserError (render doc))
    addFields setSrc fs (initPkgDesc pname)

--------------------------------------------------------------------------------
--          Dependency Resolution
--------------------------------------------------------------------------------

record Candidate where
  constructor MkCandidate
  name      : String
  version   : Maybe PkgVersion
  directory : String

toCandidate : (name : String) -> (String,Maybe PkgVersion) -> Candidate
toCandidate name (dir,v) = MkCandidate name v dir

record ResolutionError where
  constructor MkRE
  decisions : List Candidate
  depends   : Depends
  version   : Maybe PkgVersion

prepend : Candidate -> ResolutionError -> ResolutionError
prepend p = { decisions $= (p ::)}

reason : Maybe PkgVersion -> String
reason Nothing  = "no matching version is installed."
reason (Just x) = "only found version \{show x} which is out of bounds."

printResolutionError : ResolutionError -> String
printResolutionError (MkRE ds d v) = go [<] ds
  where go : SnocList String -> List Candidate -> String
        go ss []        =
          let pre        := "Required \{d.pkgname} \{show d.pkgbounds} but"
              failure    := "\{pre} \{reason v}"
              candidates := case ss of
                               [<] => ""
                               ss  => " Resolved transitive dependencies: " ++ (fastConcat $ intersperse "; " $ cast ss) ++ "."
           in failure ++ candidates
        go ss (c :: cs) =
          let v := fromMaybe defaultVersion c.version
           in go (ss :< "\{c.name}-\{show v}") cs

data ResolutionRes : Type where
  Resolved : List PackageDir -> ResolutionRes
  Failed   : List ResolutionError -> ResolutionRes

printErrs : (pkgDirs : List String) -> PkgDesc -> List ResolutionError -> String
printErrs pkgDirs x es =
  let errors := unlines $ "Failed to resolve the dependencies for \{x.name}:"
                          :: map (indent 2 . printResolutionError) es
      dirs   := unlines $ "Searched for packages in:"
                          :: map (indent 2) pkgDirs
  in """
     \{errors}
     \{dirs}
     For more details on what packages Idris2 can locate, run `idris2 --list-packages`
     """

-- try all possible resolution paths, keeping the first
-- that works
tryAll :  List Candidate
       -> (Candidate -> Core ResolutionRes)
       -> Core ResolutionRes
tryAll ps f = go [<] ps
  where go :  SnocList ResolutionError
           -> List Candidate
           -> Core ResolutionRes
        go se []        = pure (Failed $ se <>> [])
        go se (x :: xs) = do
          Failed errs <- f x | Resolved res => pure (Resolved res)
          go (se <>< map (prepend x) errs) xs

pkgDirs :
    {auto c : Ref Ctxt Defs} ->
    Core (List String)
pkgDirs = do
  localdir <- pkgLocalDirectory
  d <- getDirs
  pure (localdir ::  (show <$> d.package_search_paths))

||| Add all dependencies (transitively) from the given package file into the
||| context so modules from each is accessible during compilation.
addDeps :
    {auto c : Ref Ctxt Defs} ->
    {auto s : Ref Syn SyntaxInfo} ->
    {auto o : Ref ROpts REPLOpts} ->
    PkgDesc ->
    Core ()
addDeps pkg = do
  Resolved allPkgs <- getTransitiveDeps pkg.depends empty
    | Failed errs => throw $ GenericMsg EmptyFC (printErrs !pkgDirs pkg errs)
  log "package.depends" 10 $ "all depends: \{show allPkgs}"
  traverse_ addPackageDir allPkgs
  traverse_ addDataDir ((\pkg => pkg.dir </> "data") <$> allPkgs)
  where
    -- Note: findPkgDir throws an error if a package is not found
    -- *unless* --ignore-missing-ipkg is enabled
    -- therefore, if findPkgDir returns Nothing, skip the package
    --
    -- We use a backtracking algorithm here: If several versions of
    -- a package are installed, we must try all, which are are
    -- potentially in bounds, because their set of dependencies
    -- might be different across versions and not all of them
    -- might lead to a resolvable situation.
    getTransitiveDeps :
        List Depends ->
        (done : StringMap (Maybe PkgVersion)) ->
        Core ResolutionRes
    getTransitiveDeps [] done = do
      ms <- for (StringMap.toList done) $
        \(pkg, mv) => findPkgDir pkg (exactBounds mv)
      pure . Resolved $ catMaybes ms

    getTransitiveDeps (dep :: deps) done =
      case lookup dep.pkgname done of
        Just mv =>
          if inBounds mv dep.pkgbounds
            -- already resolved dependency is in bounds
            -- so we keep it and resolve remaining deps
            then getTransitiveDeps deps done
            -- the resolved dependency does not satisfy the
            -- current bounds. we return an error and backtrack
            else pure (Failed [MkRE [] dep $ mv <|> Just defaultVersion])
        Nothing => do
          log "package.depends" 50 "adding new dependency: \{dep.pkgname} (\{show dep.pkgbounds})"
          pkgDirs <- findPkgDirs dep.pkgname dep.pkgbounds
          let candidates := toCandidate dep.pkgname <$> pkgDirs

          case candidates of
            [] => do
              defs <- get Ctxt
              if defs.options.session.ignoreMissingPkg
                -- this corresponds to what `findPkgDir` does in
                -- case of `ignoreMissingPkg` being set to `True`
                then getTransitiveDeps deps done
                else pure (Failed [MkRE [] dep Nothing])

            _  => tryAll candidates $ \(MkCandidate name mv pkgDir) => do
              let pkgFile = pkgDir </> name <.> "ipkg"
              True <- coreLift $ exists pkgFile
                | False => getTransitiveDeps deps (insert name mv done)
              pkg <- parsePkgFile False pkgFile
              getTransitiveDeps
                (pkg.depends ++ deps)
                (insert pkg.name pkg.version done)

--------------------------------------------------------------------------------
--          Processing Options
--------------------------------------------------------------------------------

processOptions : {auto c : Ref Ctxt Defs} ->
                 Maybe (FC, String) -> Core ()
processOptions Nothing = pure ()
processOptions (Just (fc, opts))
    = do let Right clopts = getOpts (words opts)
                | Left err => throw (GenericMsg fc err)
         preOptions clopts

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
         unless (inBounds version requiredBounds) $
           throw (GenericMsg emptyFC "\{pkg.name} requires Idris2 \{show requiredBounds} but the installed version of Idris2 is \{show Version.version}.")

||| A checked main in the current context, with its output path resolved
||| after all package options have taken effect.
public export
record PackageProgram where
  constructor MkPackageProgram
  entry : ModuleIdent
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
  whenJust pkg.datadir addDataDir
  setOutputDir pkg.outputdir
  processOptions pkg.options
  withWarnings $ addDeps pkg
  bindings
  case pkg.executable of
    Nothing => do
      buildAll (packageModules pkg)
      pure (pkg, Nothing)
    Just exe => do
      let Just (entry, source) = pkg.mainmod
        | Nothing => throw (UserError "A package executable requires a main module")
      dirs <- getDirs
      let out = fromMaybe (dirs.build_dir </> "exec") dirs.output_dir
      buildMain entry source pkg.modules
      Right _ <- coreLift (mkdirAll out) | Left err => throw (FileErr out err)
      cwd <- getWorkingDir
      pure (pkg, Just (MkPackageProgram entry (cwd </> source) (cwd </> out </> exe)))

-- An executable may also list its main among the exported modules. Only
-- the first occurrence of a module contributes an installed interface.
install : PkgDesc -> String -> String -> String -> Core ()
install pkg src libDir ttcDir = do
  Right _ <- coreLift (mkdirAll libDir) | Left err => throw (FileErr libDir err)
  let names = foldl (\m, (n, _) => SortedMap.insert n () m) SortedMap.empty (packageModules pkg)
  traverse_ (copyInterface . fst) (SortedMap.toList names)
  let pkgFile = libDir </> pkg.name <.> "ipkg"
  coreLift $ putStrLn $ "Installing package file for \{pkg.name} to \{libDir}"
  let metadata = the (PkgDesc -> PkgDesc)
                    { depends := pkg.depends, version := pkg.version } (initPkgDesc pkg.name)
  let pkgStr = String.renderString $ layoutUnbounded $ pretty metadata
  Right () <- coreLift (writeFile pkgFile pkgStr) | Left err => throw (FileErr pkgFile err)
  pure ()
  where
    copyInterface : ModuleIdent -> Core ()
    copyInterface ns = do
      let file = ModuleIdent.toPath ns <.> "ttc"
      let source = src </> file
      let dest = ttcDir </> file
      let Just (dir, _) = splitParent dest | Nothing => throw (UserError ("Invalid path " ++ dest))
      Right _ <- coreLift (mkdirAll dir) | Left err => throw (FileErr dir err)
      coreLift (putStrLn ("Installing " ++ source ++ " to " ++ dir))
      Right _ <- coreLift (copyFile source dest) | Left (err, _) => throw (FileErr dest err)
      pure ()

-- Resolve paths in the package directory. The driver publishes the
-- interfaces only after a successful link, outside the checker session.
export
prepareInstall : {auto c : Ref Ctxt Defs} -> PkgDesc -> Core (Core ())
prepareInstall pkg = do
  build <- ttcBuildDirectory
  let lib = installDir pkg
  stage <- fromMaybe "" <$> coreLift (getEnv "DESTDIR")
  cwd <- getWorkingDir
  dest <- libInstallDirectory lib
  ttc <- ttcInstallDirectory lib
  pure (install pkg (cwd </> build) (stage ++ dest) (stage ++ ttc))
