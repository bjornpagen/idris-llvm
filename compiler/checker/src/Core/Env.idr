-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Env

import Core.TT
import Data.List
import Data.List.HasLength as L
import Data.Nat
import Data.SnocList

import public Libraries.Data.List.SizeOf

import Libraries.Data.SnocList.SizeOf

%default total

-- Environment containing types and values of local variables
public export
data Env : (tm : Scoped) -> Scope -> Type where
     Nil : Env tm Scope.empty
     (::) : Binder (tm vars) -> Env tm vars -> Env tm (x :: vars)

%name Env rho

public export
empty : Env tm Scope.empty
empty = []

export
extend : (x : Name) -> Binder (tm vars) -> Env tm vars -> Env tm (x :: vars)
extend x = (::) {x}

export
(++) : {ns : _} -> Env Term ns -> Env Term vars -> Env Term (ns ++ vars)
(++) (b :: bs) e = extend _ (map embed b) (bs ++ e)
(++) [] e = e

export
length : Env tm xs -> Nat
length [] = 0
length (_ :: xs) = S (length xs)

export
eraseLinear : Env tm vs -> Env tm vs
eraseLinear [] = Env.empty
eraseLinear (b :: bs)
    = if isLinear (multiplicity b)
         then setMultiplicity b erased :: eraseLinear bs
         else b :: eraseLinear bs

export
getErased : {0 vs : _} -> Env tm vs -> List (Var vs)
getErased env = go env [<] where

  go : Env tm vars -> SizeOf seen -> List (Var (seen <>> vars))
  go [] p = []
  go (b :: bs) p
    = if isErased (multiplicity b)
         then mkVarChiply p :: go bs (p :< _)
         else go bs (p :< _)

||| The binder in its defining scope. Its shift includes the binder itself,
||| so the same count locates the variable and weakens its type on demand.
public export
data BinderTail : (tm : Scoped) -> Scope -> Type where
  MkBinderTail : {0 pref, tail : Scope} -> {0 n : Name} ->
                 (0 same : pref ++ tail = vars) ->
                 (shift : List.SizeOf.SizeOf pref) ->
                 (binder : Binder (tm tail)) ->
                 (0 p : IsVar n (size shift `minus` 1) vars) ->
                 BinderTail tm vars

||| The innermost matching name, together with the binder found there.
export
defined : {vars : _} -> Name -> Env Term vars -> Maybe (BinderTail Term vars)
defined n env = go [<] env
  where
    go : {0 seen : SnocList Name} -> {vs : Scope} ->
         SizeOf seen -> Env Term vs -> Maybe (BinderTail Term (seen <>> vs))
    go _ [] = Nothing
    go {vs = x :: xs} sz@(MkSizeOf i p) (b :: bs)
        = if n == x
             then Just $ MkBinderTail {pref = (seen :< x) <>> []} {tail = xs}
                    (sym (chipsAsListAppend (seen :< x) xs))
                    (MkSizeOf (S i) (rewrite sym (plusZeroRightNeutral (S i)) in
                                     hlChips {sx = seen :< x} {ys = []} (S p) L.Z))
                    b (rewrite minusZeroRight i in mkIsVarChiply {nm = x} {outer = xs} p)
             else go (sz :< x) bs

binderAt : {idx : Nat} -> (0 p : IsVar x idx vars) -> Env tm vars ->
           Binder (tm (drop (S idx) vars))
binderAt {idx = Z} First (b :: _) = b
binderAt {idx = S k} (Later p) (_ :: bs) = binderAt p bs

0 splitAtVar : {0 vs : Scope} -> IsVar x i vs ->
               ((take (S i) vs ++ drop (S i) vs = vs), LHasLength (S i) (take (S i) vs))
splitAtVar First = (Refl, L.S L.Z)
splitAtVar {vs = v :: vs} (Later p)
    = let (eq, len) = splitAtVar p in (cong (v ::) eq, L.S len)

export
getBinderTail : {0 x : Name} -> {0 vars : _} -> {idx : Nat} ->
                (0 p : IsVar x idx vars) -> Env tm vars -> BinderTail tm vars
getBinderTail {idx} p env
    = MkBinderTail {pref = take (S idx) vars} {tail = drop (S idx) vars}
                   (fst (splitAtVar p)) (MkSizeOf (S idx) (snd (splitAtVar p)))
                   (binderAt p env) (rewrite minusZeroRight idx in p)

||| The value of the `let` that binds the local at `p`, weakened to the
||| reader's scope when it is read; nothing where another binder binds it.
export
letValueAt : Weaken tm =>
             {0 vars : Scope} -> {idx : Nat} ->
             (0 p : IsVar x idx vars) -> Env tm vars -> Maybe (Lazy (tm vars))
letValueAt el env
    = case getBinderTail el env of
           MkBinderTail same shift (Let _ _ val _) _ =>
             Just (delay (rewrite sym same in weakenNs shift val))
           _ => Nothing

export
getBinderLoc : {0 vars : Scope} -> {idx : Nat} -> (0 p : IsVar x idx vars) -> Env tm vars -> FC
getBinderLoc p env = binderLoc (binderAt p env)

||| What a local stands for, read off its binder, which is not weakened to
||| the reader's scope since only its kind is read.
export
rigidityAt : {idx : Nat} -> (0 p : IsVar x idx vars) -> Env tm vars -> Rigidity
rigidityAt p env = rigidity (binderAt p env)

||| The quantity a local's binder takes, read off the binder, which is not
||| weakened to the reader's scope since only its quantity is read.
export
multiplicityAt : {idx : Nat} -> (0 p : IsVar x idx vars) -> Env tm vars -> RigCount
multiplicityAt p env = multiplicity (binderAt p env)

-- The binder a variable is generalised by: its own where that is a Pi.
asPi : FC -> Binder (Term vars) -> Binder (Term vars)
asPi _ b@(Pi {}) = b
asPi fc b = Pi fc (multiplicity b) Explicit (binderType b)

-- Make a type which abstracts over an environment
-- Don't include 'let' bindings, since they have a concrete value and
-- shouldn't be generalised
export
abstractEnvType : {vars : _} ->
                  FC -> Env Term vars -> (tm : Term vars) -> ClosedTerm
abstractEnvType fc [] tm = tm
abstractEnvType fc (b@(Let {}) :: env) tm = abstractEnvType fc env (Bind fc _ b tm)
abstractEnvType fc (b :: env) tm = abstractEnvType fc env (Bind fc _ (asPi (binderLoc b) b) tm)

-- As above, but drop `let` bindings that `tm` does not mention.
export
abstractEnvTypePruned : {vars : _} ->
                        FC -> Env Term vars -> (tm : Term vars) -> ClosedTerm
abstractEnvTypePruned fc [] tm = tm
abstractEnvTypePruned fc (b@(Let {}) :: env) tm =
  case shrink tm (Drop Refl) of
    Just tm' => abstractEnvTypePruned fc env tm'
    Nothing  => abstractEnvTypePruned fc env (Bind fc _ b tm)
abstractEnvTypePruned fc (b :: env) tm =
  abstractEnvTypePruned fc env (Bind fc _ (asPi (binderLoc b) b) tm)

-- As above, but abstract over all binders including lets
export
abstractFullEnvType : {vars : _} ->
                      FC -> Env Term vars -> (tm : Term vars) -> ClosedTerm
abstractFullEnvType fc [] tm = tm
abstractFullEnvType fc (b :: env) tm = abstractFullEnvType fc env (Bind fc _ (asPi fc b) tm)

||| How many arguments a type is written with.
export
writtenArity : Term vars -> Nat
writtenArity (Bind _ _ (Pi {}) sc) = S (writtenArity sc)
writtenArity _ = Z

||| A type under its first arguments: what they add to the scope, and the rest
||| of the type in it. `abstractFullEnvType` closes it again.
export
openType : {vars : _} -> Nat -> Env Term vars -> Term vars ->
           (own : Scope ** (SizeOf own, Env Term (own ++ vars), Term (own ++ vars)))
openType n env ty = go zero n env ty
  where
    go : {own : Scope} -> SizeOf own -> Nat -> Env Term (own ++ vars) -> Term (own ++ vars) ->
         (all : Scope ** (SizeOf all, Env Term (all ++ vars), Term (all ++ vars)))
    go size (S k) env (Bind _ x b@(Pi {}) sc) = go {own = x :: own} (suc size) k (b :: env) sc
    go size _ env tm = (own ** (size, env, tm))

||| A type `abstractFullEnvType` closed over an environment, read in it.
export
inEnv : Env Term vars -> ClosedTerm -> Maybe (Term vars)
inEnv [] ty = Just ty
inEnv (_ :: env) ty
    = case inEnv env ty of
           Just (Bind _ _ _ sc) => Just (compat sc)
           _ => Nothing

||| A type `abstractEnvTypePruned` closed over an environment, read in it.
export
inEnvDropLets : {vars : _} -> Env Term vars -> ClosedTerm -> Maybe (Term vars)
inEnvDropLets [] ty = Just ty
inEnvDropLets (Let _ c val tyB :: env) ty =
  case inEnvDropLets env ty of
    Just t@(Bind _ _ (Let _ c' val' tyB') sc) =>
      if c == c' && val == val' && tyB == tyB'
         then Just (compat sc)
         else Just (weaken t)
    Just t => Just (weaken t)
    Nothing => Nothing
inEnvDropLets (_ :: env) ty =
  case inEnvDropLets env ty of
    Just (Bind _ _ _ sc) => Just (compat sc)
    _ => Nothing

export
mkExplicit : Env Term vs -> Env Term vs
mkExplicit [] = Env.empty
mkExplicit (Pi fc c _ ty :: env) = Pi fc c Explicit ty :: mkExplicit env
mkExplicit (b :: env) = b :: mkExplicit env

export
letToLam : Env Term vars -> Env Term vars
letToLam [] = []
letToLam (Let fc c val ty :: env) = Lam fc c Explicit ty :: letToLam env
letToLam (b :: env) = b :: letToLam env

------------------------------------------------------------------------------
-- What a term needs of its scope
------------------------------------------------------------------------------

||| A term over the part of its scope it mentions: that part, as the
||| thinning that keeps it, and the term over it. A term covered so is read
||| in any scope that keeps that part by thinning it there, which cannot
||| fail, where strengthening a term into a smaller scope can.
public export
Covered : Scoped -> Scoped
Covered t vars = (kept : Scope ** (Thin kept vars, t kept))

-- The thinning that keeps only the variable at `idx`, and its name.
onlyAt : (vars : Scope) -> (idx : Nat) -> (0 _ : IsVar n idx vars) ->
         (x : Name ** Thin [x] vars)
onlyAt (x :: xs) Z _ = (x ** Keep none)
onlyAt (_ :: xs) (S k) p = let (x ** th) = onlyAt xs k (dropLater p) in (x ** Drop th)
onlyAt [] _ First impossible
onlyAt [] _ (Later _) impossible

-- A scope's cover, from below its binder: what it keeps beyond the bound
-- variable, and the scope over that and the bound variable.
popped : {vars : Scope} -> Covered Term (x :: vars) ->
         (kept : Scope ** (Thin kept vars, Term (x :: kept)))
popped (_ ** (Refl, sc)) = (vars ** (Refl, sc))
popped (kept ** (Drop th, sc)) = (kept ** (th, thin sc (Drop Refl)))
popped ((_ :: kept) ** (Keep th, sc)) = (kept ** (th, sc))

-- Two parts of one node over what either mentions.
pairUp : {vars : Scope} -> Covered Term vars -> Covered Term vars ->
         (kept : Scope ** (Thin kept vars, Term kept, Term kept))
pairUp (_ ** (tha, a)) (_ ** (thb, b))
    = let (u ** (thu, l, r)) = keepBoth tha thb in (u ** (thu, thin a l, thin b r))

||| What a term is covered as: a type, where a `let` nothing uses is no part
||| of it, or a value, whose `let`s all run.
public export
data CoveredAs = AType | AValue

-- A binder and its scope as one term.
bindUp : {vars : Scope} -> CoveredAs -> FC -> (x : Name) ->
         (kept : Scope ** (Thin kept vars, Binder (Term kept))) ->
         Covered Term (x :: vars) -> Covered Term vars
bindUp AType _ _ (_ ** (_, Let {})) (kept ** (Drop th, sc)) = (kept ** (th, sc))
bindUp _ fc x (_ ** (thb, b)) covered
    = let (_ ** (ths, sc)) = popped covered
          (u ** (thu, l, r)) = keepBoth thb ths in
          (u ** (thu, Bind fc x (map (\t => thin t l) b) (thin sc (keep r))))

-- A new argument can enlarge the scope of every argument to its right.
-- Keep that inclusion once on the tail and rename each term just once.
data ArgsIn : Scope -> Type where
  NoArgs : ArgsIn []
  More : Term x -> Thin x u -> Thin xs u -> ArgsIn xs -> ArgsIn u

argsIn : ArgsIn u -> Thin u vs -> List (Term vs)
argsIn NoArgs _ = []
argsIn (More t l Refl ts) th = thin t (chain l th) :: argsIn ts th
argsIn (More t l r ts) th = thin t (chain l th) :: argsIn ts (chain r th)

mutual
  coverPi : {vars : Scope} -> CoveredAs -> PiInfo (Term vars) -> Term vars ->
            (kept : Scope ** (Thin kept vars, PiInfo (Term kept), Term kept))
  coverPi how (DefImplicit t) ty
      = let (k ** (th, t', ty')) = pairUp (cover how t) (cover AType ty) in (k ** (th, DefImplicit t', ty'))
  coverPi _ p ty = let (k ** (th, ty')) = cover AType ty in (k ** (th, forgetDef p, ty'))

  ||| A binder over the part of its scope its terms mention.
  coverBinder : {vars : Scope} -> CoveredAs -> Binder (Term vars) ->
                (kept : Scope ** (Thin kept vars, Binder (Term kept)))
  coverBinder how (Lam fc c p ty)
      = let (k ** (th, p', ty')) = coverPi how p ty in (k ** (th, Lam fc c p' ty'))
  coverBinder how (Let fc c val ty)
      = let (k ** (th, val', ty')) = pairUp (cover how val) (cover AType ty) in (k ** (th, Let fc c val' ty'))
  coverBinder how (Pi fc c p ty)
      = let (k ** (th, p', ty')) = coverPi how p ty in (k ** (th, Pi fc c p' ty'))
  coverBinder how (PVar fc c p ty)
      = let (k ** (th, p', ty')) = coverPi how p ty in (k ** (th, PVar fc c p' ty'))
  coverBinder how (PLet fc c val ty)
      = let (k ** (th, val', ty')) = pairUp (cover how val) (cover AType ty) in (k ** (th, PLet fc c val' ty'))
  coverBinder _ (PVTy fc c ty)
      = let (k ** (th, ty')) = cover AType ty in (k ** (th, PVTy fc c ty'))

  coverAll : {vars : Scope} -> CoveredAs -> List (Term vars) ->
             Covered ArgsIn vars
  coverAll _ [] = ([] ** (none, NoArgs))
  coverAll how (t :: ts)
      = let (_ ** (tht, t')) = cover how t
            (_ ** (thts, ts')) = coverAll how ts
            (u ** (thu, l, r)) = keepBoth tht thts in
            (u ** (thu, More t' l r ts'))

  ||| A term over the part of its scope it mentions.
  export
  cover : {vars : Scope} -> CoveredAs -> Term vars -> Covered Term vars
  cover _ (Local fc r idx p)
      = let (x ** th) = onlyAt vars idx p in ([x] ** (th, Local fc r Z First))
  cover _ (Ref fc nt n) = ([] ** (none, Ref fc nt n))
  cover how (Meta fc n i args)
      = let (k ** (th, spine)) = coverAll how args in (k ** (th, Meta fc n i (argsIn spine Refl)))
  cover how (Bind fc x b sc)
      = bindUp how fc x (coverBinder how b) (cover how sc)
  cover how (App fc f a)
      = let (k ** (th, f', a')) = pairUp (cover how f) (cover how a) in (k ** (th, App fc f' a'))
  cover how (As fc s a p)
      = let (k ** (th, a', p')) = pairUp (cover how a) (cover how p) in (k ** (th, As fc s a' p'))
  cover how (TDelayed fc r t)
      = let (k ** (th, t')) = cover how t in (k ** (th, TDelayed fc r t'))
  cover how (TDelay fc r ty t)
      = let (k ** (th, ty', t')) = pairUp (cover AType ty) (cover how t) in (k ** (th, TDelay fc r ty' t'))
  cover how (TForce fc r t)
      = let (k ** (th, t')) = cover how t in (k ** (th, TForce fc r t'))
  cover _ (PrimVal fc c) = ([] ** (none, PrimVal fc c))
  cover _ (Erased fc Placeholder) = ([] ** (none, Erased fc Placeholder))
  cover _ (Erased fc Impossible) = ([] ** (none, Erased fc Impossible))
  cover how (Erased fc (Dotted t))
      = let (k ** (th, t')) = cover how t in (k ** (th, Erased fc (Dotted t')))
  cover _ (TType fc u) = ([] ** (none, TType fc u))

||| A type in a part of its scope, where it mentions no more than that.
export
shrinkType : {vars : Scope} -> Term vars -> Thin new vars -> Maybe (Term new)
shrinkType ty th
    = case shrink ty th of
           Just ty' => Just ty'
           Nothing => let (_ ** (part, ty')) = cover AType ty in shrink (thin ty' part) th

||| A part of an environment's variables, closed under their binders: each
||| variable kept, with its binder over the variables kept before it, which
||| keep what that binder mentions. The environment of the part is built as
||| the part is, never strengthened into it.
export
closed : {vars : Scope} -> Env Term vars -> Thin kept vars ->
         (us : Scope ** (Thin us vars, Thin kept us, Env Term us))
closed env Refl = (vars ** (Refl, Refl, env))
closed (b :: env) (Drop th)
    = let (us ** (u, e, env')) = closed env th in (us ** (Drop u, e, env'))
closed {vars = x :: _} (b :: env) (Keep th)
    = let (_ ** (thb, b')) = coverBinder AValue b
          (_ ** (thm, l, r)) = keepBoth th thb
          (us ** (u, e, env')) = closed env thm in
          (x :: us ** (Keep u, Keep (chain l e), map (\t => thin t (chain r e)) b' :: env'))

dummyBinder : {0 vars : Scope} -> Binder (Term vars)
dummyBinder = PVar EmptyFC top Explicit (Erased EmptyFC Placeholder)

-- Make a dummy environment, if we genuinely don't care about the values
-- and types of the contents.
-- We use this when building and comparing case trees.
export
mkEnv : FC -> (vs : Scope) -> Env Term vs
mkEnv _ [] = []
mkEnv fc (_ :: ns) = dummyBinder :: mkEnv fc ns

export
close : FC -> Ident -> Env Term vars -> Term vars -> ClosedTerm
close fc nm env tm
  = let (s, env) = mkSubstEnv 0 env in
    substs s env (rewrite appendNilRightNeutral vars in tm)

  where
    mkSubstEnv : Int -> Env Term vs -> (SizeOf vs, SubstEnv vs Scope.empty)
    mkSubstEnv i [] = (zero, Subst.empty)
    mkSubstEnv i (v :: vs)
       = let (s, env) = mkSubstEnv (i + 1) vs in
         (suc s, Ref fc Bound (MN nm i) :: env)
