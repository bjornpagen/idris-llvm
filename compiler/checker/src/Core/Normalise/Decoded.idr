-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| A definition as the frontend's reading decoded it from the live context
||| (`Decoded`), which the evaluator reads in place of that context through
||| a fixed table (`Core.Normalise.Run.Table`) and every reader of the
||| frozen context reads too.
module Core.Normalise.Decoded

import Core.Case.CaseTree
import Core.Context

import Data.DPair

%default total
%prefix_record_projections off

||| What a pattern-matching definition's body is to a reader, decoded once,
||| where the frontend's reading read the definition: its case tree, each
||| clause's patterns as the case builder read them, and the right-hand side
||| of its clause, in that clause's scope, when it has exactly one.
public export
record Matched where
  constructor MkMatched
  args : Scope
  tree : CaseTree args
  pats : List (List Pat)
  onlyClause : Maybe (vs : Scope ** Term vs)

||| Does a definition match on its arguments (a `PMDef`)?
public export
matching : Def -> Bool
matching (PMDef {}) = True
matching _ = False

||| What the reading decoded of a definition's body (`Matched`), tied to the
||| definition it decoded it from: of a pattern-matching definition, the
||| case tree its body decodes to, at quantity 0 (`TreeOf`); of any other,
||| nothing, which no pattern-matching definition has.
public export
data BodyRead : Def -> Maybe Matched -> Type where
  TreeRead : (0 _ : TreeOf body tree) -> BodyRead (PMDef info args body) (Just (MkMatched args tree pats only))
  NoTree : (0 _ : matching defn = False) -> BodyRead defn Nothing

||| A body decoded as a tree is a pattern-matching definition's, and the
||| tree is the one its body decodes to.
export
0 treeRead : BodyRead defn (Just m) -> (info : PMDefInfo ** body : Body m.args ** (defn = PMDef info m.args body, TreeOf body m.tree))
treeRead (TreeRead treeOf) = (_ ** _ ** (Refl, treeOf))

||| A pattern-matching definition's body is always decoded.
export
0 alwaysDecoded : BodyRead (PMDef info args body) Nothing -> Void
alwaysDecoded (NoTree same) = absurd same

||| A definition as the frontend's reading decoded it, once, from the live
||| context: the definition (its type decoded with it), its body with what
||| it was decoded from (`BodyRead`), and
||| the three facts the evaluator's unfolding asks of a definition a type's
||| normalisation meets (`Eval.computesTypeOf`, `Eval.implementationOf`,
||| and whether Idris proved it ends, its termination check run where the
||| checked module left it unchecked), decided where it was read. A frozen
||| context holds these (`Frozen`), so every reader of a definition's type,
||| tree or verdict, the evaluator among them (`Table`), reads what was
||| decoded, with its evidence, and none decodes or decides it again.
public export
record Decoded where
  constructor MkDecoded
  global : GlobalDef
  body : Maybe Matched
  0 bodyRead : BodyRead (definition global) body
  typeComputes : TypeComputing
  anImplementation : Implementing
  ends : Ending

||| What a body decoded as a tree says of the definition: the tree is the
||| one its body decodes to, the body the definition's.
export
0 matchedTree : BodyRead (PMDef info args body) (Just m) ->
                (b : Body m.args ** (PMDef info args body = PMDef info m.args b, TreeOf b m.tree))
matchedTree (TreeRead treeOf) = (_ ** (Refl, treeOf))
