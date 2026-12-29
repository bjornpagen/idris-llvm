-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.TT.Subst

import Core.Name.Scoped
import Core.TT.Var

import Libraries.Data.List.SizeOf

%default total

public export
data Subst : Scoped -> Scope -> Scoped where
  Nil : Subst tm Scope.empty vars
  (::) : tm vars -> Subst tm ds vars -> Subst tm (d :: ds) vars

public export
empty : Subst tm Scope.empty vars
empty = []

public export
mapSubst : {0 tm : Scoped} -> {0 ds, vars1, vars2 : Scope} ->
           (tm vars1 -> tm vars2) -> Subst tm ds vars1 -> Subst tm ds vars2
mapSubst _ [] = []
mapSubst f (t :: σ@_) = f t :: mapSubst f σ

namespace Var

  public export
  index : Subst tm ds vars -> Var ds -> tm vars
  index [] (MkVar p) impossible
  index (t :: _) (MkVar First) = t
  index (_ :: σ@_) (MkVar (Later p)) = index σ (MkVar p)

export
0 mapSubstIndex : {0 tm : Scoped} -> {0 ds, vars1, vars2 : Scope} ->
                  (f : tm vars1 -> tm vars2) ->
                  (s : Subst tm ds vars1) -> (v : Var ds) ->
                  Var.index (mapSubst f s) v = f (Var.index s v)
mapSubstIndex _ [] (MkVar _) impossible
mapSubstIndex f (t :: _) (MkVar First) = Refl
mapSubstIndex f (_ :: σ@_) (MkVar (Later p)) = mapSubstIndex f σ (MkVar p)

-- What a variable becomes once values are put in for the variables of
-- `dropped`, each step a function of the side `locateVar` finds it on, and
-- each public, so that a proof over a term with values put in reads off
-- what a variable becomes.

||| A variable of `dropped`: its value; one past them: itself.
public export
droppedAt : (Var vars -> tm vars) -> Subst tm dropped vars ->
            Either (Var dropped) (Var vars) -> tm vars
droppedAt _ σ@_ (Left var) = index σ var
droppedAt k _ (Right var) = k var

public export
findDrop :
  (Var vars -> tm vars) ->
  SizeOf dropped ->
  Var (dropped ++ vars) ->
  Subst tm dropped vars ->
  tm vars
findDrop k s var σ@_ = droppedAt k σ (locateVar s var)

||| A variable bound under `outer`: itself; one past them: what it becomes
||| past `dropped`, weakened under `outer`.
public export
foundAt : Weaken tm =>
          (forall vars. Var vars -> tm vars) ->
          SizeOf outer -> SizeOf dropped -> Subst tm dropped vars ->
          Either (Var outer) (Var (dropped ++ vars)) ->
          tm (outer ++ vars)
foundAt k _ _ _ (Left var) = k (embed var)
foundAt k outer dropped σ@_ (Right var) = weakenNs outer (findDrop k dropped var σ)

public export
find : Weaken tm =>
       (forall vars. Var vars -> tm vars) ->
       SizeOf outer -> SizeOf dropped ->
       Var (outer ++ (dropped ++ vars)) ->
       Subst tm dropped vars ->
       tm (outer ++ vars)
find k outer dropped var σ@_ = foundAt k outer dropped σ (locateVar outer var)
