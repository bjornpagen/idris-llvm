-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.FC

import Core.Name.Namespace

import Libraries.Text.Bounded
import Libraries.Text.PrettyPrint.Prettyprinter

%default total

------------------------------------------------------------------------
-- Types

public export
FilePos : Type
FilePos = (Int, Int)

export
showPos : FilePos -> String
showPos (l, c) = show (l + 1) ++ ":" ++ show (c + 1)

public export
FileName : Type
FileName = String

public export
data VirtualIdent : Type where
  Interactive : VirtualIdent

public export
Eq VirtualIdent where
  Interactive == Interactive = True

export
Show VirtualIdent where
  show Interactive = "(Interactive)"

public export
data OriginDesc : Type where
  ||| Anything that originates in physical Idris source files is assigned a
  ||| `PhysicalIdrSrc modIdent`,
  |||   where `modIdent` is the top-level module identifier of that file.
  PhysicalIdrSrc : (ident : ModuleIdent) -> OriginDesc
  ||| Anything parsed from a package file is decorated with `PhysicalPkgSrc fname`,
  |||   where `fname` is path to the package file.
  PhysicalPkgSrc : (fname : FileName) -> OriginDesc
  Virtual : (ident : VirtualIdent) -> OriginDesc

public export
Eq OriginDesc where
  PhysicalIdrSrc ident == PhysicalIdrSrc ident' = ident == ident'
  PhysicalPkgSrc fname == PhysicalPkgSrc fname' = fname == fname'
  Virtual ident        == Virtual ident'        = ident == ident'
  _                    == _                     = False

export
Show OriginDesc where
  show (PhysicalIdrSrc ident) = show ident
  show (PhysicalPkgSrc fname) = show fname
  show (Virtual ident) = show ident

||| A file context is a filename together with starting and ending positions.
||| It's often carried by AST nodes that might have been created from a source
||| file or by the compiler. That makes it useful to have the notion of
||| `EmptyFC` as part of the type.
public export
data FC = MkFC        OriginDesc FilePos FilePos
        | ||| Virtual FCs are FC attached to desugared/generated code. They can help with marking
          ||| errors, but we shouldn't attach semantic highlighting metadata to them.
          MkVirtualFC OriginDesc FilePos FilePos
        | EmptyFC

%name FC fc

||| A version of a file context that cannot be empty
public export
NonEmptyFC : Type
NonEmptyFC = (OriginDesc, FilePos, FilePos)

------------------------------------------------------------------------
-- Conversion between NonEmptyFC and FC

||| A view checking whether an arbitrary FC happens to be non-empty
export
isNonEmptyFC : FC -> Maybe NonEmptyFC
isNonEmptyFC (MkFC fn start end) = Just (fn, start, end)
isNonEmptyFC (MkVirtualFC fn start end) = Just (fn, start, end)
isNonEmptyFC EmptyFC = Nothing

||| Turn an FC into a virtual one
export
virtualiseFC : FC -> FC
virtualiseFC (MkFC fn start end) = MkVirtualFC fn start end
virtualiseFC fc = fc

------------------------------------------------------------------------
-- Smart constructors

-- A value parsed from no input is nowhere.
export
boundToFC : OriginDesc -> WithBounds t -> FC
boundToFC mbModIdent b
    = case b.bounds of
           Just bs => MkFC mbModIdent (startBounds bs) (endBounds bs)
           Nothing => EmptyFC

export
boundToFC' : OriginDesc -> Bounds -> FC
boundToFC' mbModIdent b = MkFC mbModIdent (startBounds b) (endBounds b)

------------------------------------------------------------------------
-- Constant values

export
emptyFC : FC
emptyFC = EmptyFC

------------------------------------------------------------------------
-- Basic operations
export
mergeFC : FC -> FC -> Maybe FC
mergeFC (MkFC fname1 start1 end1) (MkFC fname2 start2 end2) =
  if fname1 == fname2
  then Just $ MkFC fname1 (min start1 start2) (max end1 end2)
  else Nothing
mergeFC _ _ = Nothing

------------------------------------------------------------------------
-- Instances

export
Eq FC where
  (==) (MkFC n s e) (MkFC n' s' e') = n == n' && s == s' && e == e'
  (==) (MkVirtualFC n s e) (MkVirtualFC n' s' e') = n == n' && s == s' && e == e'
  (==) EmptyFC EmptyFC = True
  (==) _ _ = False

export
Show FC where
  show EmptyFC = "EmptyFC"
  show (MkFC ident startPos endPos) = show ident ++ ":" ++
             showPos startPos ++ "--" ++
             showPos endPos
  show (MkVirtualFC ident startPos endPos) = show ident ++ ":" ++
             showPos startPos ++ "--" ++
             showPos endPos

prettyPos : FilePos -> Doc Void
prettyPos = pretty . showPos

export
Pretty Void FC where
  pretty EmptyFC = pretty "EmptyFC"
  pretty (MkFC ident startPos endPos) = byShow ident <+> colon
                 <+> prettyPos startPos <+> pretty "--"
                 <+> prettyPos endPos
  pretty (MkVirtualFC ident startPos endPos) = byShow ident <+> colon
                 <+> prettyPos startPos <+> pretty "--"
                 <+> prettyPos endPos
