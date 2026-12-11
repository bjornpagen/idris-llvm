-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module Idris.Parser.Let

import Idris.Syntax
import Idris.Syntax.Tree
import Libraries.Text.Bounded
import Linear.Notation
import Parser.Cursor

import Data.Either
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
  letPattern   : Id FTerm
  letBoundType : Id FTerm
  letBoundTerm : Id FTerm
  letUnhappy   : List (Id FClause)

public export
LetDecl : Type
LetDecl = List (Id FDecl)

------------------------------------------------------------------------
-- Direct-style linear let-binding builders (zero Build monad closures)
------------------------------------------------------------------------

LetBlock : Type
LetBlock = Either (List1 (WithBounds LetBinder)) (List1 (WithBounds LetDecl))

groupLets : List1 (WithBounds (Either LetBinder LetDecl)) -> List LetBlock
groupLets blocks = compress (forget $ map (\b => bimap (<$ b) (<$ b) b.val) blocks)

buildLetBinds : OriginDesc -> List (WithBounds LetBinder) -> Id FTerm ->
                (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
buildLetBinds _ [] sc st = sc # st
buildLetBinds origin (b :: rest) sc st =
  case buildLetBinds origin rest sc st of
    inner # st1 =>
      let MkLetBinder rig pat ty val alts = b.val in
      pushAst (TmLet (virtualiseFC $ boundToFC origin b) rig pat ty val inner alts) st1

buildLetsGroups : OriginDesc -> List LetBlock -> Id FTerm ->
                  (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
buildLetsGroups _ [] scope st = scope # st
buildLetsGroups origin (g :: gs) scope st =
  case buildLetsGroups origin gs scope st of
    inner # st1 =>
      case g of
        Left letBinds => buildLetBinds origin (forget letBinds) inner st1
        Right letDecls =>
          let bounds = mergeBounds (head letDecls) (last letDecls)
              decls  = map val (forget letDecls) <$ bounds
          in pushAst (TmLocal (virtualiseFC $ boundToFC origin decls) decls.val inner) st1

export
mkLets : OriginDesc -> List1 (WithBounds (Either LetBinder LetDecl)) ->
         Id FTerm -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
mkLets origin blocks scope st = buildLetsGroups origin (groupLets blocks) scope st

buildDoBinds : OriginDesc -> List (WithBounds LetBinder) -> List (Id FDo) ->
               (1 _ : PState n rem) -> Res (List (Id FDo)) (const (PState n rem))
buildDoBinds _ [] rest st = rest # st
buildDoBinds origin (b :: bs) rest st =
  let MkLetBinder rig pat ty val alts = b.val in
  case pushAst (StLet (boundToFC origin b) rig pat ty val alts) st of
    d # st1 =>
      case buildDoBinds origin bs rest st1 of
        ds # st2 => (d :: ds) # st2

buildDoLetsGroups : OriginDesc -> List LetBlock ->
                    (1 _ : PState n rem) -> Res (List (Id FDo)) (const (PState n rem))
buildDoLetsGroups _ [] st = [] # st
buildDoLetsGroups origin (g :: gs) st =
  case buildDoLetsGroups origin gs st of
    rest # st1 =>
      case g of
        Left letBinds => buildDoBinds origin (forget letBinds) rest st1
        Right letDecls =>
          let bounds = mergeBounds (head letDecls) (last letDecls)
              decls  = map val (forget letDecls) <$ bounds
          in case pushAst (StLetLocal (boundToFC origin decls) decls.val) st1 of
               d # st2 => (d :: rest) # st2

export
mkDoLets : OriginDesc -> List1 (WithBounds (Either LetBinder LetDecl)) ->
           (1 _ : PState n rem) -> Res (List (Id FDo)) (const (PState n rem))
mkDoLets origin blocks st = buildDoLetsGroups origin (groupLets blocks) st
