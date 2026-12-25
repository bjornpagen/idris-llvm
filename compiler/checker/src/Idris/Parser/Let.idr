-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module Idris.Parser.Let

import Idris.Syntax
import Libraries.Text.Bounded

import Data.List1

%default total

%hide Core.Core.(>>=)
%hide Core.Core.(>>)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

------------------------------------------------------------------------
-- Types
------------------------------------------------------------------------

public export
record LetBinder where
  constructor MkLetBinder
  letUsage     : RigCount
  letPattern   : PTerm
  letBoundType : PTerm
  letBoundTerm : PTerm
  letUnhappy   : List PClause

public export
LetDecl : Type
LetDecl = List PDecl

------------------------------------------------------------------------
-- Let-binding builders
------------------------------------------------------------------------

public export
LetItem : Type
LetItem = WithBounds (Either LetBinder LetDecl)

-- A block's items in order, neighbouring declarations as one item at the
-- bounds they cover, so that they may refer to each other. The items are
-- taken from the last, so a run of declarations is copied once.
letGroups : List1 LetItem -> List LetItem
letGroups blocks = foldl add [] (reverse (forget blocks))
  where
    add : List LetItem -> LetItem -> List LetItem
    add [] item = [item]
    add (next :: rest) item = case (item.val, next.val) of
      (Right ds, Right later) => (Right (ds ++ later) <$ mergeBounds item next) :: rest
      _ => item :: next :: rest

export
mkLets : OriginDesc -> List1 LetItem -> PTerm -> PTerm
mkLets origin blocks scope = foldl bind scope (reverse (letGroups blocks))
  where
    bind : PTerm -> LetItem -> PTerm
    bind inner item =
      let fc = virtualiseFC (boundToFC origin item) in
      case item.val of
        Left (MkLetBinder rig pat ty val alts) => PLet fc rig pat ty val inner alts
        Right ds => PLocal fc ds inner

letBound : FC -> RigCount -> PTerm -> PTerm -> PTerm -> List PClause -> PDo
letBound fc rig (PRef fc' (UN un)) ty val []
    = if isPatternVariable un
         then DoLet fc fc' (UN un) rig ty val
         else DoLetPat fc (PRef fc' (UN un)) ty val []
letBound fc rig (PImplicit fc') ty val [] = DoLet fc fc' (UN Underscore) rig ty val
letBound fc rig pat ty val alts = DoLetPat fc pat ty val alts

export
mkDoLets : OriginDesc -> List1 LetItem -> List PDo
mkDoLets origin blocks = map act (letGroups blocks)
  where
    act : LetItem -> PDo
    act item =
      let fc = boundToFC origin item in
      case item.val of
        Left (MkLetBinder rig pat ty val alts) => letBound fc rig pat ty val alts
        Right ds => DoLetLocal fc ds
