-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Direct-style, total cursor parser primitives for `.ipkg` package descriptions
||| Direct-style linear cursor rules for `.ipkg` package files.
module Parser.Rule.Package

import public Parser.Lexer.Package
import public Parser.Cursor

import Control.WellFounded
import Data.List1
import Data.Nat
import Data.Nat.Order.Properties

%default total

public export
data PkgRes : (0 c : Bool) -> List (Located Token) -> Type -> Type where
  PkgOk  : {rest : List (Located Token)} -> (0 sp : Step c (length rest) (length xs)) -> a -> PkgRes c xs a
  PkgErr : (fatal : Bool) -> List1 ParsingError -> PkgRes c xs a

public export
PkgRule : (0 c : Bool) -> Type -> Type
PkgRule c a = (xs : List (Located Token)) -> PkgRes c xs a

public export
Rule : Type -> Type
Rule = PkgRule True

public export
EmptyRule : Type -> Type
EmptyRule = PkgRule False

export %inline
pkgLoc : List (Located Token) -> (Int, Int)
pkgLoc (MkLocated _ b :: _) = startBounds b
pkgLoc []                   = (0, 0)

pkgBounds : List (Located Token) -> Maybe Bounds
pkgBounds (MkLocated _ b :: _) = Just b
pkgBounds []                   = Nothing

export %inline
pkgFail : {0 ys : List (Located Token)} -> String -> List (Located Token) -> PkgRes c ys a
pkgFail msg xs = PkgErr False (Error msg (pkgBounds xs) ::: [])

export %inline
pkgFatal : {0 ys : List (Located Token)} -> String -> List (Located Token) -> PkgRes c ys a
pkgFatal msg xs = PkgErr True (Error msg (pkgBounds xs) ::: [])

export %inline
pkgMustWork : PkgRes c xs a -> PkgRes c xs a
pkgMustWork (PkgOk sp v)    = PkgOk sp v
pkgMustWork (PkgErr _ errs) = PkgErr True errs

export %inline
pkgAlt0 : {0 c1, c2 : Bool} -> PkgRule c1 a -> PkgRule c2 a -> PkgRule (c1 && c2) a
pkgAlt0 f g xs =
  case f xs of
    PkgOk sp v => PkgOk (stepAltL {c1} {c2} sp) v
    PkgErr True errs => PkgErr True errs
    PkgErr False errs1 =>
      case g xs of
        PkgOk sp v => PkgOk (stepAltR {c1} {c2} sp) v
        PkgErr True errs2 => PkgErr True errs2
        PkgErr False errs2 => PkgErr False (errs1 ++ errs2)

export %inline
pkgAlt : Rule a -> Rule a -> Rule a
pkgAlt = pkgAlt0 {c1 = True} {c2 = True}

export %inline
pkgAltEither : Rule a -> Rule b -> Rule (Either a b)
pkgAltEither f g =
  pkgAlt
    (\xs => case f xs of { PkgOk sp v => PkgOk sp (Left v);  PkgErr f' e => PkgErr f' e })
    (\xs => case g xs of { PkgOk sp v => PkgOk sp (Right v); PkgErr f' e => PkgErr f' e })

export
pkgTerminal : String -> (Token -> Maybe a) -> Rule a
pkgTerminal msg f (MkLocated tok b :: rest) =
  case f tok of
    Just v  => PkgOk (StepLt reflexive) v
    Nothing => PkgErr False (Error msg (Just b) ::: [])
pkgTerminal _ _ [] = PkgErr False (Error "End of input" Nothing ::: [])

export
pkgMany : Rule a -> EmptyRule (List a)
pkgMany item xs = go xs [<] StepSame (wellFounded (length xs))
  where
    go : (cur : List (Located Token)) -> SnocList a ->
         (0 sp : Step False (length cur) (length xs)) ->
         (0 _ : Accessible LT (length cur)) ->
         PkgRes False xs (List a)
    go cur sn sp (Access rec) =
      case item cur of
        PkgOk {rest} sp1 v => go rest (sn :< v) (stepAddF sp sp1) (rec _ (stepLt sp1))
        PkgErr True errs => PkgErr True errs
        PkgErr False _ => PkgOk sp (sn <>> [])

export
pkgSepBy1 : Rule s -> Rule a -> Rule (List1 a)
pkgSepBy1 sep item xs =
  case item xs of
    PkgErr f e => PkgErr f e
    PkgOk {rest = rest1} sp1 v =>
      case pkgMany (\ys => case sep ys of
                             PkgErr f e => PkgErr f e
                             PkgOk {rest = rest2} spS _ =>
                               case item rest2 of
                                 PkgOk spI w => PkgOk (stepAdd spS spI) w
                                 PkgErr f e => PkgErr f e) rest1 of
        PkgOk sp2 vs => PkgOk (stepAdd sp1 sp2) (v ::: vs)
        PkgErr f e => PkgErr f e

export
pkgSepBy : Rule s -> Rule a -> EmptyRule (List a)
pkgSepBy sep item =
  pkgAlt0 {c1 = True} {c2 = False}
    (\xs => case pkgSepBy1 sep item xs of
              PkgOk sp vs => PkgOk sp (forget vs)
              PkgErr f e => PkgErr f e)
    (\_ => PkgOk StepSame [])

export
equals : Rule ()
equals = pkgTerminal "Expected equals" $
           \case { Equals => Just (); _ => Nothing }

export
lte : Rule ()
lte = pkgTerminal "Expected <=" $
        \case { LTE => Just (); _ => Nothing }

export
gte : Rule ()
gte = pkgTerminal "Expected >=" $
        \case { GTE => Just (); _ => Nothing }

export
lt : Rule ()
lt = pkgTerminal "Expected <=" $
       \case { LT => Just (); _ => Nothing }

export
gt : Rule ()
gt = pkgTerminal "Expected >=" $
       \case { GT => Just (); _ => Nothing }

export
eqop : Rule ()
eqop = pkgTerminal "Expected ==" $
         \case { EqOp => Just (); _ => Nothing }

export
andop : Rule ()
andop = pkgTerminal "Expected &&" $
          \case { AndOp => Just (); _ => Nothing }

||| The word a package description opens with.
export
packageHeading : Rule ()
packageHeading = pkgTerminal "Expected property package" $
                   \case { PropertyWord PropPackage => Just (); _ => Nothing }

export
stringLit : Rule String
stringLit = pkgTerminal "Expected string" $
              \case { StringLit str => Just str; _ => Nothing }

export
integerLit : Rule Integer
integerLit = pkgTerminal "Expected integer" $
               \case { IntegerLit i => Just i; _ => Nothing }

||| A module's identifier as written, its parts outermost first.
export
moduleIdent : Rule (List1 String)
moduleIdent = pkgTerminal "Expected module identifier" $
                \case
                  DotSepIdent ns m => Just (lappend ns (m ::: []))
                  PropertyWord p => Just (propertySpelling p ::: [])
                  _ => Nothing

isPackageName : Token -> Maybe String
isPackageName (DotSepIdent [] str) = if isPkgIdentAllowDashes str then Just str else Nothing
isPackageName (PropertyWord p)     = Just (propertySpelling p)
isPackageName _                    = Nothing

export
packageName : Rule String
packageName = pkgTerminal "Expected package name" isPackageName

export
dot' : Rule ()
dot' = pkgTerminal "Expected dot" $
         \case { Dot => Just (); _ => Nothing }

sep' : Rule ()
sep' = pkgTerminal "Expected separator" $
         \case { Separator => Just (); _ => Nothing }

export
sep : Rule t -> Rule (List t)
sep rule xs =
  case pkgSepBy1 sep' rule xs of
    PkgOk sp vs => PkgOk sp (forget vs)
    PkgErr f e => PkgErr f e
