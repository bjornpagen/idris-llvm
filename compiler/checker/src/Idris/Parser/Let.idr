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
-- Direct typed let-binding builders (tail-recursive, O(1) stack)
------------------------------------------------------------------------

flattenChunks : List (List a) -> List a
flattenChunks chunks = go [<] chunks
  where
    go : SnocList a -> List (List a) -> List a
    go acc [] = acc <>> []
    go acc (xs :: xss) = go (acc <>< xs) xss

export
mkLets : OriginDesc -> List1 (WithBounds (Either LetBinder LetDecl)) -> PTerm -> PTerm
mkLets origin blocks scope = go scope (reverse (forget blocks))
  where
    buildBind : WithBounds LetBinder -> PTerm -> PTerm
    buildBind b inner =
      let MkLetBinder rig pat ty val alts = b.val in
      PLet (virtualiseFC $ boundToFC origin b) rig pat ty val inner alts

    mutual
      flushDecls : WithBounds LetDecl -> WithBounds LetDecl -> List (List PDecl) ->
                   PTerm -> List (WithBounds (Either LetBinder LetDecl)) -> PTerm
      flushDecls firstB lastB chunks inner [] =
        PLocal (virtualiseFC $ boundToFC origin (mergeBounds firstB lastB))
               (flattenChunks chunks) inner
      flushDecls firstB lastB chunks inner (b :: rest) =
        case b.val of
          Right ds => flushDecls (ds <$ b) lastB (ds :: chunks) inner rest
          Left lb =>
            let localTerm = PLocal (virtualiseFC $ boundToFC origin (mergeBounds firstB lastB))
                                   (flattenChunks chunks) inner
            in go (buildBind (lb <$ b) localTerm) rest

      go : PTerm -> List (WithBounds (Either LetBinder LetDecl)) -> PTerm
      go acc [] = acc
      go acc (b :: rest) =
        case b.val of
          Left lb  => go (buildBind (lb <$ b) acc) rest
          Right ds => flushDecls (ds <$ b) (ds <$ b) [ds] acc rest

letBound : FC -> RigCount -> PTerm -> PTerm -> PTerm -> List PClause -> PDo
letBound fc rig (PRef fc' (UN un)) ty val []
    = if isPatternVariable un
         then DoLet fc fc' (UN un) rig ty val
         else DoLetPat fc (PRef fc' (UN un)) ty val []
letBound fc rig (PImplicit fc') ty val [] = DoLet fc fc' (UN Underscore) rig ty val
letBound fc rig pat ty val alts = DoLetPat fc pat ty val alts

export
mkDoLets : OriginDesc -> List1 (WithBounds (Either LetBinder LetDecl)) -> List PDo
mkDoLets origin blocks = go [<] (forget blocks)
  where
    buildBind : WithBounds LetBinder -> PDo
    buildBind b =
      let MkLetBinder rig pat ty val alts = b.val in
      letBound (boundToFC origin b) rig pat ty val alts

    mutual
      flushDecls : WithBounds LetDecl -> WithBounds LetDecl -> SnocList PDecl ->
                   SnocList PDo -> List (WithBounds (Either LetBinder LetDecl)) -> List PDo
      flushDecls firstB lastB ds acc [] =
        (acc :< DoLetLocal (boundToFC origin (mergeBounds firstB lastB)) (ds <>> [])) <>> []
      flushDecls firstB lastB ds acc (b :: rest) =
        case b.val of
          Right d => flushDecls firstB (d <$ b) (ds <>< d) acc rest
          Left lb =>
            let localDo = DoLetLocal (boundToFC origin (mergeBounds firstB lastB)) (ds <>> []) in
            go (acc :< localDo :< buildBind (lb <$ b)) rest

      go : SnocList PDo -> List (WithBounds (Either LetBinder LetDecl)) -> List PDo
      go acc [] = acc <>> []
      go acc (b :: rest) =
        case b.val of
          Left lb => go (acc :< buildBind (lb <$ b)) rest
          Right d => flushDecls (d <$ b) (d <$ b) ([<] <>< d) acc rest
