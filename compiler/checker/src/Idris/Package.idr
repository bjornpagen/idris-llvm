-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Package

import Control.WellFounded
import Core.Directory
import Core.Unify

import Data.List1
import Data.Maybe
import Data.Nat
import Data.Nat.Order.Properties
import Data.So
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
import System.Escape
import System.File

import Libraries.Data.StringMap
import Libraries.Data.WithDefault
import Libraries.Text.Bounded
import Libraries.Utils.Path

import Idris.CommandLine
import Idris.Error
import Idris.ModTree
import Idris.Pretty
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

public export
record ScanAdvance (p, len : Nat) where
  constructor MkScanAdvance
  nextPos : Nat
  0 moved : LT p nextPos
  0 inBounds : LTE nextPos len

export total
0 shrinkSuffix : (len, p, nxt : Nat) -> LT p nxt -> LTE nxt len -> LT (minus len nxt) (minus len p)
shrinkSuffix Z _ _ (LTESucc _) fits = absurd fits
shrinkSuffix (S k) Z (S q) (LTESucc _) (LTESucc _) = LTESucc (minusLTE q k)
shrinkSuffix (S k) (S p) (S q) (LTESucc lt) (LTESucc fits) = shrinkSuffix k p q lt fits

export total
verifyScanStep : (p, len, nxt : Nat) -> Maybe (ScanAdvance p len)
verifyScanStep p len nxt =
  case choose (p < nxt) of
    Right _ => Nothing
    Left pLt =>
      case choose (nxt < S len) of
        Right _ => Nothing
        Left nxtLt =>
          Just (MkScanAdvance nxt (ltOpReflectsLT p nxt pLt)
                                  (fromLteSucc (ltOpReflectsLT nxt (S len) nxtLt)))

export total
verifyScanStepInt : (p, len : Nat) -> (nxtI : Int) -> Maybe (ScanAdvance p len)
verifyScanStepInt p len nxtI =
  if nxtI < 0 then Nothing else verifyScanStep p len (cast nxtI)

public export
data PkgScanStep : (p, len : Nat) -> Type where
  PkgAdvance : (adv : ScanAdvance p len) -> (line', col' : Int) -> TapeWriter -> PkgScanStep p len
  PkgStop    : StopReason -> PkgScanStep p len

export total
runPkgScanner : SourceBuf ->
                ((len, p : Nat) -> (0 lt : LT p len) -> Int -> Int -> TapeWriter -> IO (PkgScanStep p len)) ->
                IO (Either StopReason TokenTape)
runPkgScanner src step = do
  let lenI = sourceLen src
  if lenI < 0
    then pure (Left (NoRuleApply 0 0))
    else do
      let len : Nat = cast lenI
          initCap = max 16 (prim__shr_Int lenI 2)
      Just w0 <- newTapeWriter initCap
        | Nothing => pure (Left (NoRuleApply 0 0))
      go len 0 LTEZero (wellFounded (minus len 0)) 0 0 w0
  where
    go : (len, p : Nat) -> (0 le : LTE p len) -> (0 acc : Accessible LT (minus len p)) ->
         Int -> Int -> TapeWriter -> IO (Either StopReason TokenTape)
    go len p le (Access rec) line col w =
      case choose (p < len) of
        Right _ => do
          -- Single factored end-of-input exit: le : LTE p len and not (p < len) implies p = len.
          tape <- freezeTapeWriter w src (packLC line col)
          pure (Right tape)
        Left pLt =>
          case !(step len p (ltOpReflectsLT p len pLt) line col w) of
            PkgStop reason => pure (Left reason)
            PkgAdvance (MkScanAdvance nxt moved inB) l' c' w' =>
              go len nxt inB (rec (minus len nxt) (shrinkSuffix len p nxt moved inB)) l' c' w'

total
scanPkgOne : SourceBuf -> (len, p : Nat) -> (0 lt : LT p len) ->
             Int -> Int -> TapeWriter -> IO (PkgScanStep p len)
scanPkgOne src len p _ line col w = do
  let lenI : Int = cast len
      pI   : Int = cast p
      stepTo : Int -> Int -> Int -> TapeWriter -> PkgScanStep p len
      stepTo nxtI l' c' w' =
        case verifyScanStepInt p len nxtI of
          Just adv => PkgAdvance adv l' c' w'
          Nothing  => PkgStop (NoRuleApply line col)
  b <- byteAtIO src pI
  isNbsp <- if b == 0xC2 then isUtf8NbspIO src pI b else pure False
  if isAsciiSpace b || isNbsp
    then do
      MkScanPos nxt l' c' <- swarSkipSpacesIO src pI line col 0 True
      pure (stepTo nxt l' c' w)
    else if b == 45
      then if pI + 1 < lenI
        then do
          b1 <- byteAtIO src (pI + 1)
          if b1 == 45
            then do
              extra <- swarCountByteIO src (pI + 2) 45
              let dashEnd = pI + 2 + extra
              isClose <- if dashEnd < lenI then (== 125) <$> byteAtIO src dashEnd else pure False
              if isClose
                then pure (PkgStop (NoRuleApply line col))
                else do
                  (eolP, eolC) <- swarScanToEolIO src dashEnd (col + (dashEnd - pI))
                  pure (stepTo eolP line eolC w)
            else if isAsciiDigit b1
              then do
                endP <- swarScanDigitsIO src (pI + 1)
                let endC = col + (endP - pI)
                w' <- pushTapeTokIO w PK_INT 0 pI (endP - pI) (packLC line col) (packLC line endC)
                pure (stepTo endP line endC w')
              else pure (PkgStop (NoRuleApply line col))
        else pure (PkgStop (NoRuleApply line col))
    else if b == 123
      then do
        isOpen <- if pI + 1 < lenI then (== 45) <$> byteAtIO src (pI + 1) else pure False
        if isOpen
          then case !(scanBlockCommentIO src pI line col) of
            Just (MkScanPos endP endL endC) => pure (stepTo endP endL endC w)
            Nothing => pure (PkgStop (NoRuleApply line col))
          else pure (PkgStop (NoRuleApply line col))
    else if !(isIdentStartBufIO src pI)
      then do
        (endD, colD) <- scanIdentDashFromIO src pI col
        hasTrailDot <- if endD < lenI then (== 46) <$> byteAtIO src endD else pure False
        if not hasTrailDot
          then do
            mp <- propertyOfBuf src pI (endD - pI)
            let tag = case mp of { Just _ => PK_PROPERTY; Nothing => PK_IDENT }
            w' <- pushTapeTokIO w tag 0 pI (endD - pI) (packLC line col) (packLC line colD)
            pure (stepTo endD line colD w')
          else if !(isCapStartBufIO src pI)
            then do
              (endN, colN, hasDot) <- scanNamespacedIdentIO src pI col
              let tag = if hasDot then PK_DOT_IDENT else PK_IDENT
              w' <- pushTapeTokIO w tag 0 pI (endN - pI) (packLC line col) (packLC line colN)
              pure (stepTo endN line colN w')
            else pure (PkgStop (NoRuleApply line col))
    else if b == 44 || b == 46
      then do
        w' <- pushTapeTokIO w (if b == 44 then PK_SEP else PK_DOT) 0 pI 1 (packLC line col) (packLC line (col + 1))
        pure (stepTo (pI + 1) line (col + 1) w')
    else if b == 60 || b == 61 || b == 62
      then do
        isEq <- if pI + 1 < lenI then (== 61) <$> byteAtIO src (pI + 1) else pure False
        let n : Int = if isEq then 2 else 1
            tag = if b == 60 then (if isEq then PK_LTE else PK_LT)
                  else if b == 61 then (if isEq then PK_EQOP else PK_EQUALS)
                  else (if isEq then PK_GTE else PK_GT)
        w' <- pushTapeTokIO w tag 0 pI n (packLC line col) (packLC line (col + n))
        pure (stepTo (pI + n) line (col + n) w')
    else if b == 38
      then do
        isAnd <- if pI + 1 < lenI then (== 38) <$> byteAtIO src (pI + 1) else pure False
        if isAnd
          then do
            w' <- pushTapeTokIO w PK_ANDOP 0 pI 2 (packLC line col) (packLC line (col + 2))
            pure (stepTo (pI + 2) line (col + 2) w')
          else pure (PkgStop (NoRuleApply line col))
    else if b == 34
      then case !(swarScanPlainStringIO src pI line col 0) of
        Just (MkScanPos endP endL endC) =>
          if endP >= pI + 2
            then do
              w' <- pushTapeTokIO w PK_STRING 0 (pI + 1) ((endP - pI) - 2) (packLC line col) (packLC endL endC)
              pure (stepTo endP endL endC w')
            else pure (PkgStop (NoRuleApply line col))
        Nothing => pure (PkgStop (NoRuleApply line col))
    else if isAsciiDigit b
      then do
        endP <- swarScanDigitsIO src pI
        let endC = col + (endP - pI)
        w' <- pushTapeTokIO w PK_INT 0 pI (endP - pI) (packLC line col) (packLC line endC)
        pure (stepTo endP line endC w')
    else pure (PkgStop (NoRuleApply line col))

total
lexPkgBufIO : SourceBuf -> IO (Either StopReason TokenTape)
lexPkgBufIO src = runPkgScanner src (scanPkgOne src)

total
splitDotSliceIO : SourceBuf -> Int -> Int -> IO (List String, String)
splitDotSliceIO src off len =
  if len <= 0
    then do
      lastSeg <- sliceUtf8IO src off off
      pure ([], lastSeg)
    else
      let end : Nat = cast (off + len)
          start : Nat = cast off
      in case choose (start < S end) of
           Right _ => do
             lastSeg <- sliceUtf8IO src off off
             pure ([], lastSeg)
           Left stLt =>
             let 0 stLe : LTE start end = fromLteSucc (ltOpReflectsLT start (S end) stLt)
             in go end [<] start start stLe (wellFounded (minus end start))
  where
    total
    go : (end : Nat) -> SnocList String -> (segStart, cur : Nat) ->
         (0 le : LTE cur end) -> (0 acc : Accessible LT (minus end cur)) ->
         IO (List String, String)
    go end acc segStart cur le (Access rec) =
      case choose (cur < end) of
        Right _ => do
          lastSeg <- sliceUtf8IO src (cast segStart) (cast end)
          pure (acc <>> [], lastSeg)
        Left curLt => do
          b <- byteAtIO src (cast cur)
          let 0 moved : LT cur (S cur) = reflexive
              0 inB   : LTE (S cur) end = ltOpReflectsLT cur end curLt
              0 dec   : LT (minus end (S cur)) (minus end cur) = shrinkSuffix end cur (S cur) moved inB
          if b == 46
            then do
              seg <- sliceUtf8IO src (cast segStart) (cast cur)
              go end (acc :< seg) (S cur) (S cur) inB (rec _ dec)
            else go end acc segStart (S cur) inB (rec _ dec)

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
pkgPropertyIO : TokenTape -> String -> {0 rem : Nat} -> PkgState rem -> IO (PkgRes True rem Property)
pkgPropertyIO tape msg st =
  case !(expectTagIO tape PK_PROPERTY (pkgErrAt tape msg) st) of
    DErr st' sev es => pure (DErr st' sev es)
    DOk sp st' pos => do
      Just p <- propertyOfBuf tape.src !(tapeOffIO tape pos) !(tapeLenIO tape pos)
        | Nothing => pkgFail tape msg st
      pure (DOk sp st' p)

total
pkgHeadingIO : TokenTape -> {0 rem : Nat} -> PkgState rem -> IO (PkgRes True rem ())
pkgHeadingIO tape st =
  case !(pkgPropertyIO tape "Expected property package" st) of
    DOk sp st' PropPackage => pure (DOk sp st' ())
    DOk _ _ _ => pkgFail tape "Expected property package" st
    DErr st' sev es => pure (DErr st' sev es)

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
  case !(pkgPropertyIO tape "Expected property" st0) of
    DErr sE f e => pure (DErr sE f e)
    DOk sp1 st1 p =>
      case !(valueOf p !(pkgLoc tape st0) (transitive (stepLte sp1) le) st1) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp2 st2 v => pure (DOk (stepAdd sp1 sp2) st2 v)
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
    -- `=` and a value: no other way of writing the field is left to try.
    assigned : {0 r : Nat} -> (0 leR : LTE r bnd) -> PkgState r ->
               ({0 r' : Nat} -> (0 _ : LTE r' bnd) -> PkgState r' -> IO (PkgRes True r' DescField)) ->
               IO (PkgRes False r DescField)
    assigned leR st value =
      case !(pkgTag tape PK_EQUALS "Expected equals" st) of
        DErr sE _ e => pure (DErr sE Fatal e)
        DOk sp1 st1 () =>
          case !(value (transitive (stepLte sp1) leR) st1) of
            DErr sE _ e => pure (DErr sE Fatal e)
            DOk sp2 st2 v => pure (weakenRes (DOk (stepAdd sp1 sp2) st2 v))

    total
    str : (FC -> String -> DescField) -> (start : (Int, Int)) ->
          {0 r : Nat} -> (0 leR : LTE r bnd) -> PkgState r -> IO (PkgRes False r DescField)
    str fieldConstructor start leR st = assigned leR st $ \_, st1 =>
      case !(pkgStringIO tape st1) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp st2 s => do
          end <- pkgLoc tape st2
          pure (DOk sp st2 (fieldConstructor (fcFrom start end) s))

    total
    describes : FC -> String -> DescField
    describes _ _ = PDescribes

    total
    script : (p : Property) -> (0 _ : IsScript p) -> FC -> String -> DescField
    script p isScript fc _ = PUnsupported fc (Script p isScript)

    total
    valueOf : Property -> (start : (Int, Int)) ->
              {0 r : Nat} -> (0 leR : LTE r bnd) -> PkgState r -> IO (PkgRes False r DescField)
    -- A second heading is no field: the fields end before it.
    valueOf PropPackage _ _ _ = pkgFail tape "Expected property" st0
    valueOf PropLangVersion start leR st =
      case !(langversions leR st) of
        DErr sE _ e => pure (DErr sE Fatal e)
        DOk sp st1 lvs => do
          end <- pkgLoc tape st1
          pure (DOk sp st1 (PLangVersions (fcFrom start end) lvs))
    valueOf PropAuthors start leR st = str describes start leR st
    valueOf PropMaintainers start leR st = str describes start leR st
    valueOf PropLicense start leR st = str describes start leR st
    valueOf PropBrief start leR st = str describes start leR st
    valueOf PropReadme start leR st = str describes start leR st
    valueOf PropHomepage start leR st = str describes start leR st
    valueOf PropSourceLoc start leR st = str describes start leR st
    valueOf PropBugTracker start leR st = str describes start leR st
    valueOf PropOptions start leR st = str POpts start leR st
    valueOf PropOpts start leR st = str POpts start leR st
    valueOf PropSourceDir start leR st = str PSourceDir start leR st
    valueOf PropDataDir start leR st = str PDataDir start leR st
    valueOf PropBuildDir start leR st = str PBuildDir start leR st
    valueOf PropOutputDir start leR st = str POutputDir start leR st
    valueOf PropPrebuild start leR st = str (script PropPrebuild BeforeBuild) start leR st
    valueOf PropPostbuild start leR st = str (script PropPostbuild AfterBuild) start leR st
    valueOf PropPreinstall start leR st = str (script PropPreinstall BeforeInstall) start leR st
    valueOf PropPostinstall start leR st = str (script PropPostinstall AfterInstall) start leR st
    valueOf PropPreclean start leR st = str (script PropPreclean BeforeClean) start leR st
    valueOf PropPostclean start leR st = str (script PropPostclean AfterClean) start leR st
    valueOf PropVersion start leR st = assigned leR st $ \le1, st1 =>
      case !(altEitherIO st1
               (pkgStringIO tape)
               (\s => sepBy1IO acc le1 s
                        (pkgTag tape PK_DOT "Expected dot")
                        (\_, s' => pkgIntIO tape s'))) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp st2 vs => do
          end <- pkgLoc tape st2
          let fc = fcFrom start end
          case vs of
            Left v   => pure (DOk sp st2 (PVersionDep fc v))
            Right ns => pure (DOk sp st2 (PVersion fc (MkPkgVersion (fromInteger <$> ns))))
    valueOf PropDepends _ leR st = assigned leR st $ \le1, st1 =>
      case !(pkgSep tape acc le1 st1 (\leS, s => depends (transitive leS le1) s)) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp st2 ds => pure (DOk sp st2 (PDepends ds))
    valueOf PropModules _ leR st = assigned leR st $ \le1, st1 =>
      case !(pkgSep tape acc le1 st1 (\_, ys => do
               s <- pkgLoc tape ys
               case !(pkgModuleIdentIO tape ys) of
                 DErr sE f e => pure (DErr sE f e)
                 DOk spM st2 m => do
                   e <- pkgLoc tape st2
                   pure (DOk spM st2 (fcFrom s e, m)))) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp st2 ms => pure (DOk sp st2 (PModules ms))
    valueOf PropMain _ leR st = assigned leR st $ \_, st1 => do
      s <- pkgLoc tape st1
      case !(pkgModuleIdentIO tape st1) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp st2 m => do
          e <- pkgLoc tape st2
          pure (DOk sp st2 (PMainMod (fcFrom s e) m))
    valueOf PropExecutable _ leR st = assigned leR st $ \_, st1 =>
      case !(altIO st1 (pkgStringIO tape) (pkgPackageNameIO tape)) of
        DErr sE f e => pure (DErr sE f e)
        DOk sp st2 e => pure (DOk sp st2 (PExecutable e))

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
  Right () <- checkUtf8IO src
    | Left err => pure (Left (fromLexError (PhysicalPkgSrc fname) err))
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
  pure $
    { modules := !(traverse toSource ms)
    , mainmod := !(traverseOpt toSource mmod)
    } added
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

--------------------------------------------------------------------------------
--          Dependency Resolution
--------------------------------------------------------------------------------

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
      True <- coreLift (exists file) | False => pure []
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
      world <- buildMain entry source pkg.modules
      Right _ <- coreLift (mkdirAll out) | Left err => throw (FileErr out err)
      cwd <- getWorkingDir
      pure (pkg, Just (MkPackageProgram world (cwd </> source) (cwd </> out </> exe)))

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
        N=\{escapeArg new}; O=$T.$(cat "$T" 2>/dev/null); /bin/mv -f "$N.ipkg" "${T%/*}/"\{escapeArg pkg.name}.ipkg || exit 1
        if diff -r "$O" "$N" >/dev/null 2>&1; then /bin/rm -r "$N"; exit; fi
        printf %s "${N##*.}" > "$N.now" && /bin/mv -f "$N.now" "$T" || exit 1
        /bin/mv "$O" "$O.old" 2>/dev/null && /bin/rm -rf "$O.old"; :
        """
    | Right _ => pure ()
  sh "N=\{escapeArg new}; /bin/rm -rf \"$N\" \"$N.ipkg\" \"$N.now\"; /bin/rmdir \"${T%/*}\" 2>/dev/null; :" *> throw err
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
