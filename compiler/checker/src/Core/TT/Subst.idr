-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020, 2026 Edwin Brady, Bjorn Pagen
module Core.TT.Subst

import Core.Name.Scoped
import Core.TT.Var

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

||| What an index into `ds ++ vars` stands for: a value of the substitution,
||| or, past its end, what `past` makes of the variable of `vars` there.
public export
valueAt : (past : Var vars -> tm vars) -> Ix -> Subst tm ds vars -> tm vars
valueAt past ix [] = past (MkVar ix)
valueAt past (MkIx i) (t :: s) = if i == 0 then t else valueAt past (MkIx (i - 1)) s
