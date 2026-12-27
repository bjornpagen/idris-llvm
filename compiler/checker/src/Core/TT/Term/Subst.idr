-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.TT.Term.Subst

import Core.FC
import Core.Name.Scoped

import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Subst
import Core.TT.Term
import Core.TT.Var

import Data.List.HasLength
import Libraries.Data.List.SizeOf

import Data.Nat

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

||| Weakening a local past `ns` adds their count to its index.
export
0 weakenLocalAt : (s : SizeOf ns) -> (0 p : IsVar nm idx vars) ->
                  LocalAt fc r (size s + idx) (weakenNs s (Local fc r idx p))
weakenLocalAt (MkSizeOf Z HasLength.Z) _ = IsLocalAt
weakenLocalAt (MkSizeOf (S k) (HasLength.S hl)) _ = IsLocalAt

export
0 notBelowPlus : {a : Nat} -> LT (a + b) a -> Void
notBelowPlus {a = Z} lt = absurd lt
notBelowPlus {a = S _} (LTESucc lt) = notBelowPlus lt

0 belowFound : (o : SizeOf outer) -> (s : SizeOf dropped) -> (env : SubstEnv dropped vars) ->
               (0 p : IsVar nm i (outer ++ (dropped ++ vars))) -> LT i (size o) ->
               (e : Either (Var outer) (Var (dropped ++ vars))) -> VarLocated {outer = dropped ++ vars} o (MkVar p) e ->
               LocalAt fc r i (foundAt (localOf fc r) o s env e)
belowFound o s env p lt (Left w) (LocatedIn same _)
    = replace {p = \k => LocalAt fc r k (localOf fc r (embed {outer = vars} w))}
              (trans (embedVarIdx {outer = vars} w) same)
              (localOfIdx (embed {outer = vars} w))
belowFound o s env p lt (Right _) (LocatedPast same)
    = void (notBelowPlus (replace {p = \k => LT k (size o)} same lt))

export
0 substBelow : (o : SizeOf outer) -> (s : SizeOf dropped) -> (env : SubstEnv dropped vars) ->
               (0 p : IsVar nm i (outer ++ (dropped ++ vars))) -> LT i (size o) ->
               LocalAt fc r i (substTerm o s env (Local fc r i p))
substBelow o s env p lt = belowFound o s env p lt (locateVar {outer = dropped ++ vars} o (MkVar p)) (locateVarLocated {outer = dropped ++ vars} o (MkVar p))

0 middleDropped : (s : SizeOf dropped) -> (env : SubstEnv dropped vars) ->
                  (w1 : Var (dropped ++ vars)) -> (w : Var dropped) -> varIdx w1 = varIdx w ->
                  (e : Either (Var dropped) (Var vars)) -> VarLocated {outer = vars} s w1 e ->
                  droppedAt (localOf fc r) env e = index env w
middleDropped s env w1 w same (Left w2) (LocatedIn same2 _) = cong (index env) (sameVar w2 w (trans same2 same))
middleDropped s env w1 w same (Right _) (LocatedPast same3)
    = void (notBelowPlus (replace {p = \k => LT k (size s)} (trans (sym same) same3) (varBelowSize s w)))

0 middleFound : (o : SizeOf outer) -> (s : SizeOf dropped) -> (env : SubstEnv dropped vars) ->
                (0 p : IsVar nm i (outer ++ (dropped ++ vars))) -> (w : Var dropped) -> i = size o + varIdx w ->
                (e : Either (Var outer) (Var (dropped ++ vars))) -> VarLocated {outer = dropped ++ vars} o (MkVar p) e ->
                foundAt (localOf fc r) o s env e = weakenNs o (index env w)
middleFound o s env p w eq (Left _) (LocatedIn _ lt)
    = void (notBelowPlus (replace {p = \k => LT k (size o)} eq lt))
middleFound o s env p w eq (Right w1) (LocatedPast same)
    = cong (weakenNs o)
           (middleDropped s env w1 w (plusLeftCancel (size o) (varIdx w1) (varIdx w) (trans (sym same) eq))
                          (locateVar {outer = vars} s w1) (locateVarLocated {outer = vars} s w1))

export
0 substMiddle : (o : SizeOf outer) -> (s : SizeOf dropped) -> (env : SubstEnv dropped vars) ->
                (0 p : IsVar nm i (outer ++ (dropped ++ vars))) -> (w : Var dropped) -> i = size o + varIdx w ->
                substTerm o s env (Local fc r i p) = weakenNs o (index env w)
substMiddle o s env p w eq = middleFound o s env p w eq (locateVar {outer = dropped ++ vars} o (MkVar p)) (locateVarLocated {outer = dropped ++ vars} o (MkVar p))

0 pastDropped : (o : SizeOf outer) -> (s : SizeOf dropped) -> (env : SubstEnv dropped vars) ->
                (w1 : Var (dropped ++ vars)) -> (k : Nat) -> varIdx w1 = size s + k ->
                (e : Either (Var dropped) (Var vars)) -> VarLocated {outer = vars} s w1 e ->
                LocalAt fc r (size o + k) (weakenNs o (droppedAt (localOf fc r) env e))
pastDropped o s env w1 k eq (Left _) (LocatedIn _ lt)
    = void (notBelowPlus (replace {p = \x => LT x (size s)} eq lt))
pastDropped o s env w1 k eq (Right (MkVar {varIdx = j} q)) (LocatedPast same)
    = replace {p = \x => LocalAt fc r (size o + x) (weakenNs o (Local fc r j q))}
              (plusLeftCancel (size s) j k (trans (sym same) eq))
              (weakenLocalAt o q)

0 pastFound : (o : SizeOf outer) -> (s : SizeOf dropped) -> (env : SubstEnv dropped vars) ->
              (0 p : IsVar nm i (outer ++ (dropped ++ vars))) -> (k : Nat) -> i = size o + (size s + k) ->
              (e : Either (Var outer) (Var (dropped ++ vars))) -> VarLocated {outer = dropped ++ vars} o (MkVar p) e ->
              LocalAt fc r (size o + k) (foundAt (localOf fc r) o s env e)
pastFound o s env p k eq (Left _) (LocatedIn _ lt)
    = void (notBelowPlus (replace {p = \x => LT x (size o)} eq lt))
pastFound o s env p k eq (Right w1) (LocatedPast same)
    = pastDropped o s env w1 k (plusLeftCancel (size o) (varIdx w1) (size s + k) (trans (sym same) eq))
                  (locateVar {outer = vars} s w1) (locateVarLocated {outer = vars} s w1)

export
0 substPast : (o : SizeOf outer) -> (s : SizeOf dropped) -> (env : SubstEnv dropped vars) ->
              (0 p : IsVar nm i (outer ++ (dropped ++ vars))) -> (k : Nat) -> i = size o + (size s + k) ->
              LocalAt fc r (size o + k) (substTerm o s env (Local fc r i p))
substPast o s env p k eq = pastFound o s env p k eq (locateVar {outer = dropped ++ vars} o (MkVar p)) (locateVarLocated {outer = dropped ++ vars} o (MkVar p))

-- R3 exact substitution & composition identities
export
0 instantiateAllLocal : (env : SubstEnv ds vars) -> (0 p : IsVar nm i ds) ->
                        instantiateAll env (Local fc r i p) = index env (MkVar p)
instantiateAllLocal _ _ = Refl

export
0 instantiateAllApp : (env : SubstEnv ds vars) -> (f, a : Term ds) ->
                      instantiateAll env (App fc f a) = App fc (instantiateAll env f) (instantiateAll env a)
instantiateAllApp _ _ _ = Refl

export
0 instantiateAllRef : (env : SubstEnv ds vars) ->
                      instantiateAll env (Ref fc nt n) = Ref fc nt n
instantiateAllRef _ = Refl

export
0 instantiateAllPrimVal : (env : SubstEnv ds vars) ->
                          instantiateAll env (PrimVal fc c) = PrimVal fc c
instantiateAllPrimVal _ = Refl

export
0 substHead : (val : Term vars) -> subst val (Local fc r Z First) = val
substHead val = substMiddle zero (suc zero) [val] First (MkVar First) Refl

export
0 substTail : (val : Term vars) -> (0 p : IsVar nm i vars) ->
              subst val (Local fc r (S i) (Later p)) = Local fc r i p
substTail val p = localAtSame (substPast zero (suc zero) [val] (Later p) i Refl) IsLocalAt

export
0 substsLocal : (s : SizeOf dropped) -> (env : SubstEnv dropped vars) ->
                (0 p : IsVar nm i (dropped ++ vars)) -> (w : Var dropped) -> i = varIdx w ->
                substs s env (Local fc r i p) = index env w
substsLocal s env p w eq = substMiddle zero s env p w eq

public export
composeSubst : SubstEnv mid vars -> SubstEnv src mid -> SubstEnv src vars
composeSubst s2 = mapSubst (instantiateAll s2)

export
0 composeSubstIndex : (s2 : SubstEnv mid vars) -> (s1 : SubstEnv src mid) -> (v : Var src) ->
                      index (composeSubst s2 s1) v = instantiateAll s2 (index s1 v)
composeSubstIndex s2 = mapSubstIndex (instantiateAll s2)
