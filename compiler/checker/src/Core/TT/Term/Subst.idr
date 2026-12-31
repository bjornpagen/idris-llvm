-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020, 2026 Edwin Brady, Bjorn Pagen
module Core.TT.Term.Subst

import Core.FC
import Core.Name.Scoped
import Core.TT.Subst
import Core.TT.Term
import Core.TT.Var
import Libraries.Data.List.SizeOf

%default total

public export
SubstEnv : Scope -> Scoped
SubstEnv = Subst Term

public export %inline
index : SubstEnv ds vars -> Var ds -> Term vars
index s v = valueAt (const (Local EmptyFC Nothing nowhere)) v.varIx s

public export
instantiateAll : SubstEnv ds vars -> Term ds -> Term vars
instantiateAll s = scopeTerm (FillScope WeakenTerm zero s)

public export
substTerm : SizeOf outer -> SizeOf dropped -> SubstEnv dropped vars ->
            Term (outer ++ (dropped ++ vars)) -> Term (outer ++ vars)
substTerm outer dropped s = scopeTerm (ReplaceVars WeakenTerm outer dropped s)

public export
substs : SizeOf dropped -> SubstEnv dropped vars -> Term (dropped ++ vars) -> Term vars
substs dropped s tm = substTerm zero dropped s tm

public export
subst : Term vars -> Term (Scope.bind vars x) -> Term vars
subst val tm = substs (suc zero) [val] tm
