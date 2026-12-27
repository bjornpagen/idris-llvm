-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.TT.Term.Subst

import Core.Name.Scoped
import Core.TT.Subst
import Core.TT.Term
import Libraries.Data.List.SizeOf

%default total

public export
SubstEnv : Scope -> Scoped
SubstEnv = Subst Term

||| The environment accounts for every free variable in the source.
public export
instantiateAll : SubstEnv ds vars -> Term ds -> Term vars
instantiateAll env = scopeTerm (FillScope WeakenTerm zero env)

||| Replace the middle of a scope, keeping the binders above it.
public export
substTerm : SizeOf outer -> SizeOf dropped -> SubstEnv dropped vars ->
            Term (outer ++ (dropped ++ vars)) -> Term (outer ++ vars)
substTerm outer dropped env = scopeTerm (ReplaceVars WeakenTerm outer dropped env)

public export
substs : SizeOf dropped -> SubstEnv dropped vars -> Term (dropped ++ vars) -> Term vars
substs dropped env tm = substTerm zero dropped env tm

public export
subst : Term vars -> Term (Scope.bind vars x) -> Term vars
subst val tm = substs (suc zero) [val] tm

public export
composeSubst : SubstEnv mid vars -> SubstEnv src mid -> SubstEnv src vars
composeSubst s2 = mapSubst (instantiateAll s2)
