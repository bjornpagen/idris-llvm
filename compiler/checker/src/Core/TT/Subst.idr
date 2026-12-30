-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020, 2026 Edwin Brady, Bjorn Pagen
module Core.TT.Subst

import Core.Name.Scoped
import Core.TT.Var
import Libraries.Data.List.SizeOf

%default total

public export
data Subst : Scoped -> Scope -> Scoped where
  Nil  : Subst tm Scope.empty vars
  (::) : tm vars -> Subst tm ds vars -> Subst tm (d :: ds) vars

public export
empty : Subst tm Scope.empty vars
empty = []

public export
mapSubst : {0 tm : Scoped} -> {0 ds, vars1, vars2 : Scope} ->
           (tm vars1 -> tm vars2) -> Subst tm ds vars1 -> Subst tm ds vars2
mapSubst _ [] = []
mapSubst f (t :: s) = f t :: mapSubst f s

||| Unboxed `Int` indexed lookup in a substitution spine (`O(ix)`, total).
public export
lookupIx : Ix -> Subst tm ds vars -> Maybe (tm vars)
lookupIx _ [] = Nothing
lookupIx (MkIx i) (t :: s) =
  if i < 0 then Nothing
  else if i == 0 then Just t
  else lookupIx (MkIx (i - 1)) s

namespace Var
  public export %inline
  lookup : Subst tm ds vars -> Var ds -> Maybe (tm vars)
  lookup s v = lookupIx v.varIx s

public export
findDropOpt : (Var vars -> tm vars) -> SizeOf dropped ->
              Var (dropped ++ vars) -> Subst tm dropped vars -> Maybe (tm vars)
findDropOpt k dropped var s = case locateVar dropped var of
  Left dv  => Var.lookup s dv
  Right rv => Just (k rv)

public export
findOpt : Weaken tm =>
          (forall vs. Var vs -> tm vs) ->
          SizeOf outer -> SizeOf dropped ->
          Var (outer ++ (dropped ++ vars)) ->
          Subst tm dropped vars -> Maybe (tm (outer ++ vars))
findOpt k outer dropped var s = case locateVar outer var of
  Left ov  => Just (k (embed ov))
  Right rv => weakenNs outer <$> findDropOpt k dropped rv s
