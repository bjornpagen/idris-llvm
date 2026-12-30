-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020, 2026 Edwin Brady, Bjorn Pagen
||| Local typing environments with unboxed `Int` binder indexing and O(1)-body
||| `decEq` fast paths on `inEnv` / `inEnvDropLets` (eliminating quadratic
||| `O(d * |tm|)` `compat` AST copies).
module Core.Env

import Core.TT
import Data.List
import Data.List.HasLength as L
import Data.Nat
import Data.SnocList
import Decidable.Equality
import public Libraries.Data.List.SizeOf
import Libraries.Data.SnocList.SizeOf

%default total

public export
data Env : (tm : Scoped) -> Scope -> Type where
  Nil  : Env tm Scope.empty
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
lengthInt : Env tm xs -> Int
lengthInt = go 0
  where
    go : Int -> Env tm ys -> Int
    go acc [] = acc
    go acc (_ :: xs) = go (acc + 1) xs

export
eraseLinear : Env tm vs -> Env tm vs
eraseLinear [] = Env.empty
eraseLinear (b :: bs) =
  if isLinear (multiplicity b)
    then setMultiplicity b erased :: eraseLinear bs
    else b :: eraseLinear bs

export
getErased : {0 vs : _} -> Env tm vs -> List (Var vs)
getErased env = go env [<]
  where
    go : Env tm vars -> SnocList.SizeOf.SizeOf seen -> List (Var (seen <>> vars))
    go [] _ = []
    go (b :: bs) p =
      if isErased (multiplicity b)
        then mkVarChiply p :: go bs (p :< _)
        else go bs (p :< _)

public export
data BinderTail : (tm : Scoped) -> Scope -> Type where
  MkBinderTail : {0 pref, tail : Scope} ->
                 (0 same : pref ++ tail = vars) ->
                 (shift : List.SizeOf.SizeOf pref) ->
                 (binder : Binder (tm tail)) ->
                 (var : Var vars) ->
                 BinderTail tm vars

export
defined : {vars : _} -> Name -> Env Term vars -> Maybe (BinderTail Term vars)
defined n env = go [<] env
  where
    go : {0 seen : SnocList Name} -> {vs : Scope} ->
         SnocList.SizeOf.SizeOf seen -> Env Term vs -> Maybe (BinderTail Term (seen <>> vs))
    go _ [] = Nothing
    go {vs = x :: xs} sz@(MkSizeOf i {sizeNat} p) (b :: bs) =
      if n == x
        then Just $ MkBinderTail {pref = (seen :< x) <>> []} {tail = xs}
               (sym (chipsAsListAppend (seen :< x) xs))
               (MkSizeOf (i + 1) {sizeNat = S sizeNat}
                 (rewrite sym (plusZeroRightNeutral (S sizeNat)) in
                  hlChips {sx = seen :< x} {ys = []} (S p) L.Z))
               b (mkVarChiply sz)
        else go (sz :< x) bs

||| Structural lookup of a binder in its defining tail scope by unboxed `Ix`.
export
getBinderTailAt : {0 vars : Scope} -> Ix -> Env tm vars -> Maybe (BinderTail tm vars)
getBinderTailAt _ [] = Nothing
getBinderTailAt (MkIx i) ((::) {x} b bs) =
  if i <= 0
    then Just (MkBinderTail {pref = [x]} Refl (suc zero) b Var.first)
    else map (\(MkBinderTail {pref} eq sh b' v) =>
                MkBinderTail {pref = x :: pref} (cong (x ::) eq) (suc sh) b' (Var.later v))
             (getBinderTailAt (MkIx (i - 1)) bs)

export %inline
getBinderTail : {0 vars : Scope} -> Var vars -> Env tm vars -> Maybe (BinderTail tm vars)
getBinderTail v = getBinderTailAt v.varIx

export
letValueAt : Weaken tm => {0 vars : Scope} -> Var vars -> Env tm vars -> Maybe (Lazy (tm vars))
letValueAt v env = case getBinderTail v env of
  Just (MkBinderTail same shift (Let _ _ val _) _) =>
    Just (delay (rewrite sym same in weakenNs shift val))
  _ => Nothing

export
getBinderLoc : {0 vars : Scope} -> Var vars -> Env tm vars -> FC
getBinderLoc _ [] = EmptyFC
getBinderLoc (MkVar (MkIx i)) (b :: bs) =
  if i <= 0 then binderLoc b else getBinderLoc (MkVar (MkIx (i - 1))) bs

export
rigidityAt : {0 vars : Scope} -> Var vars -> Env tm vars -> Rigidity
rigidityAt _ [] = Rigid
rigidityAt (MkVar (MkIx i)) (b :: bs) =
  if i <= 0 then rigidity b else rigidityAt (MkVar (MkIx (i - 1))) bs

export
multiplicityAt : {0 vars : Scope} -> Var vars -> Env tm vars -> RigCount
multiplicityAt _ [] = top
multiplicityAt (MkVar (MkIx i)) (b :: bs) =
  if i <= 0 then multiplicity b else multiplicityAt (MkVar (MkIx (i - 1))) bs

asPi : FC -> Binder (Term vars) -> Binder (Term vars)
asPi _ b@(Pi {}) = b
asPi fc b = Pi fc (multiplicity b) Explicit (binderType b)

export
abstractEnvType : {vars : _} -> FC -> Env Term vars -> Term vars -> ClosedTerm
abstractEnvType _ [] tm = tm
abstractEnvType fc (b@(Let {}) :: env) tm = abstractEnvType fc env (Bind fc _ b tm)
abstractEnvType fc (b :: env) tm = abstractEnvType fc env (Bind fc _ (asPi (binderLoc b) b) tm)

export
abstractEnvTypePruned : {vars : _} -> FC -> Env Term vars -> Term vars -> ClosedTerm
abstractEnvTypePruned _ [] tm = tm
abstractEnvTypePruned fc (b@(Let {}) :: env) tm =
  case shrink tm (Drop Refl) of
    Just tm' => abstractEnvTypePruned fc env tm'
    Nothing  => abstractEnvTypePruned fc env (Bind fc _ b tm)
abstractEnvTypePruned fc (b :: env) tm =
  abstractEnvTypePruned fc env (Bind fc _ (asPi (binderLoc b) b) tm)

export
abstractFullEnvType : {vars : _} -> FC -> Env Term vars -> Term vars -> ClosedTerm
abstractFullEnvType _ [] tm = tm
abstractFullEnvType fc (b :: env) tm = abstractFullEnvType fc env (Bind fc _ (asPi fc b) tm)

export
writtenArity : Term vars -> Nat
writtenArity (Bind _ _ (Pi {}) sc) = S (writtenArity sc)
writtenArity _ = Z

export
openType : {vars : _} -> Nat -> Env Term vars -> Term vars ->
           (own : Scope ** (List.SizeOf.SizeOf own, Env Term (own ++ vars), Term (own ++ vars)))
openType n env ty = go zero n env ty
  where
    go : {own : Scope} -> List.SizeOf.SizeOf own -> Nat -> Env Term (own ++ vars) -> Term (own ++ vars) ->
         (all : Scope ** (List.SizeOf.SizeOf all, Env Term (all ++ vars), Term (all ++ vars)))
    go sz (S k) env (Bind _ x b@(Pi {}) sc) = go {own = x :: own} (suc sz) k (b :: env) sc
    go sz _ env tm = (own ** (sz, env, tm))

||| Zero-copy `O(d)` header peel when binder names match (`decEq x y = Yes Refl`),
||| and single-pass `CompatibleVars` fallback (eliminates quadratic `compat` copies).
export
inEnv : {vars : _} -> Env Term vars -> ClosedTerm -> Maybe (Term vars)
inEnv env0 ty0 = do
  (inner ** (cv, body)) <- peel env0 ty0
  pure (compatTerm cv body)
  where
    extCompat : {x, y : Name} -> {xs, ys : Scope} ->
                CompatibleVars xs ys -> CompatibleVars (y :: xs) (x :: ys)
    extCompat Pre = case decEq y x of
      Yes Refl => Pre
      No _     => Ext Pre
    extCompat cv = Ext cv

    peel : {vs : Scope} -> Env Term vs -> ClosedTerm ->
           Maybe (inner : Scope ** (CompatibleVars inner vs, Term inner))
    peel [] ty = Just ([] ** (Pre, ty))
    peel {vs = x :: _} (_ :: env) ty = do
      (inner ** (cv, Bind _ y _ sc)) <- peel env ty | _ => Nothing
      pure ((y :: inner) ** (extCompat {x} {y} cv, sc))

export
inEnvDropLets : {vars : _} -> Env Term vars -> ClosedTerm -> Maybe (Term vars)
inEnvDropLets [] ty = Just ty
inEnvDropLets {vars = x :: _} (Let _ c val tyB :: env) ty =
  case inEnvDropLets env ty of
    Just t@(Bind _ y (Let _ c' val' tyB') sc) =>
      if c == c' && val == val' && tyB == tyB'
        then Just (compatSame {m = y} {n = x} sc)
        else Just (weaken t)
    Just t  => Just (weaken t)
    Nothing => Nothing
inEnvDropLets {vars = x :: _} (_ :: env) ty =
  case inEnvDropLets env ty of
    Just (Bind _ y _ sc) => Just (compatSame {m = y} {n = x} sc)
    _ => Nothing

export
mkExplicit : Env Term vs -> Env Term vs
mkExplicit [] = Env.empty
mkExplicit (Pi fc c _ ty :: env) = Pi fc c Explicit ty :: mkExplicit env
mkExplicit (b :: env) = b :: mkExplicit env

export
letToLam : Env Term vars -> Env Term vars
letToLam [] = []
letToLam (Let fc c _ ty :: env) = Lam fc c Explicit ty :: letToLam env
letToLam (b :: env) = b :: letToLam env

------------------------------------------------------------------------------
-- Minimal scope cover (`Covered`)

public export
Covered : Scoped -> Scoped
Covered t vars = (kept : Scope ** (Thin kept vars, t kept))

onlyAt : (vars : Scope) -> Ix -> (x : Name ** Thin [x] vars)
onlyAt [] _ = (UN Underscore ** none)
onlyAt [x] _ = (x ** Keep none)
onlyAt (x :: y :: ys) (MkIx i) =
  if i <= 0
    then (x ** Keep none)
    else let (z ** th) = onlyAt (y :: ys) (MkIx (i - 1)) in (z ** Drop th)

popped : {vars : Scope} -> Covered Term (x :: vars) ->
         (kept : Scope ** (Thin kept vars, Term (x :: kept)))
popped (_ ** (Refl, sc)) = (vars ** (Refl, sc))
popped (kept ** (Drop th, sc)) = (kept ** (th, thin sc (Drop Refl)))
popped ((_ :: kept) ** (Keep th, sc)) = (kept ** (th, sc))

pairUp : {vars : Scope} -> Covered Term vars -> Covered Term vars ->
         (kept : Scope ** (Thin kept vars, Term kept, Term kept))
pairUp (_ ** (tha, a)) (_ ** (thb, b)) =
  let (u ** (thu, l, r)) = keepBoth tha thb in (u ** (thu, thin a l, thin b r))

public export
data CoveredAs = AType | AValue

bindUp : {vars : Scope} -> CoveredAs -> FC -> (x : Name) ->
         (kept : Scope ** (Thin kept vars, Binder (Term kept))) ->
         Covered Term (x :: vars) -> Covered Term vars
bindUp AType _ _ (_ ** (_, Let {})) (kept ** (Drop th, sc)) = (kept ** (th, sc))
bindUp _ fc x (_ ** (thb, b)) covered =
  let (_ ** (ths, sc)) = popped covered
      (u ** (thu, l, r)) = keepBoth thb ths
  in (u ** (thu, Bind fc x (map (\t => thin t l) b) (thin sc (keep r))))

data ArgsIn : Scope -> Type where
  NoArgs : ArgsIn []
  More   : Term x -> Thin x u -> Thin xs u -> ArgsIn xs -> ArgsIn u

argsIn : ArgsIn u -> Thin u vs -> List (Term vs)
argsIn NoArgs _ = []
argsIn (More t l Refl ts) th = thin t (chain l th) :: argsIn ts th
argsIn (More t l r ts) th = thin t (chain l th) :: argsIn ts (chain r th)

mutual
  coverPi : {vars : Scope} -> CoveredAs -> PiInfo (Term vars) -> Term vars ->
            (kept : Scope ** (Thin kept vars, PiInfo (Term kept), Term kept))
  coverPi how (DefImplicit t) ty =
    let (k ** (th, t', ty')) = pairUp (cover how t) (cover AType ty) in (k ** (th, DefImplicit t', ty'))
  coverPi _ p ty = let (k ** (th, ty')) = cover AType ty in (k ** (th, forgetDef p, ty'))

  coverBinder : {vars : Scope} -> CoveredAs -> Binder (Term vars) ->
                (kept : Scope ** (Thin kept vars, Binder (Term kept)))
  coverBinder how (Lam fc c p ty) = let (k ** (th, p', ty')) = coverPi how p ty in (k ** (th, Lam fc c p' ty'))
  coverBinder how (Let fc c val ty) = let (k ** (th, val', ty')) = pairUp (cover how val) (cover AType ty) in (k ** (th, Let fc c val' ty'))
  coverBinder how (Pi fc c p ty) = let (k ** (th, p', ty')) = coverPi how p ty in (k ** (th, Pi fc c p' ty'))
  coverBinder how (PVar fc c p ty) = let (k ** (th, p', ty')) = coverPi how p ty in (k ** (th, PVar fc c p' ty'))
  coverBinder how (PLet fc c val ty) = let (k ** (th, val', ty')) = pairUp (cover how val) (cover AType ty) in (k ** (th, PLet fc c val' ty'))
  coverBinder _ (PVTy fc c ty) = let (k ** (th, ty')) = cover AType ty in (k ** (th, PVTy fc c ty'))

  coverAll : {vars : Scope} -> CoveredAs -> List (Term vars) -> Covered ArgsIn vars
  coverAll _ [] = ([] ** (none, NoArgs))
  coverAll how (t :: ts) =
    let (_ ** (tht, t')) = cover how t
        (_ ** (thts, ts')) = coverAll how ts
        (u ** (thu, l, r)) = keepBoth tht thts
    in (u ** (thu, More t' l r ts'))

  export
  cover : {vars : Scope} -> CoveredAs -> Term vars -> Covered Term vars
  cover _ (Local fc r ix) =
    let (x ** th) = onlyAt vars ix in ([x] ** (th, Local fc r (MkIx 0)))
  cover _ (Ref fc nt n) = ([] ** (none, Ref fc nt n))
  cover how (Meta fc n i args) =
    let (k ** (th, spine)) = coverAll how args in (k ** (th, Meta fc n i (argsIn spine Refl)))
  cover how (Bind fc x b sc) = bindUp how fc x (coverBinder how b) (cover how sc)
  cover how (App fc f a) = let (k ** (th, f', a')) = pairUp (cover how f) (cover how a) in (k ** (th, App fc f' a'))
  cover how (As fc s a p) = let (k ** (th, a', p')) = pairUp (cover how a) (cover how p) in (k ** (th, As fc s a' p'))
  cover how (TDelayed fc r t) = let (k ** (th, t')) = cover how t in (k ** (th, TDelayed fc r t'))
  cover how (TDelay fc r ty t) = let (k ** (th, ty', t')) = pairUp (cover AType ty) (cover how t) in (k ** (th, TDelay fc r ty' t'))
  cover how (TForce fc r t) = let (k ** (th, t')) = cover how t in (k ** (th, TForce fc r t'))
  cover _ (PrimVal fc c) = ([] ** (none, PrimVal fc c))
  cover _ (Erased fc Placeholder) = ([] ** (none, Erased fc Placeholder))
  cover _ (Erased fc Impossible) = ([] ** (none, Erased fc Impossible))
  cover how (Erased fc (Dotted t)) = let (k ** (th, t')) = cover how t in (k ** (th, Erased fc (Dotted t')))
  cover _ (TType fc u) = ([] ** (none, TType fc u))

export
shrinkType : {vars : Scope} -> Term vars -> Thin new vars -> Maybe (Term new)
shrinkType ty th = case shrink ty th of
  Just ty' => Just ty'
  Nothing  => let (_ ** (part, ty')) = cover AType ty in shrink (thin ty' part) th

export
closed : {vars : Scope} -> Env Term vars -> Thin kept vars ->
         (us : Scope ** (Thin us vars, Thin kept us, Env Term us))
closed env Refl = (vars ** (Refl, Refl, env))
closed (_ :: env) (Drop th) =
  let (us ** (u, e, env')) = closed env th in (us ** (Drop u, e, env'))
closed {vars = x :: _} (b :: env) (Keep th) =
  let (_ ** (thb, b')) = coverBinder AValue b
      (_ ** (thm, l, r)) = keepBoth th thb
      (us ** (u, e, env')) = closed env thm
  in (x :: us ** (Keep u, Keep (chain l e), map (\t => thin t (chain r e)) b' :: env'))

dummyBinder : {0 vars : Scope} -> Binder (Term vars)
dummyBinder = PVar EmptyFC top Explicit (Erased EmptyFC Placeholder)

export
mkEnv : FC -> (vs : Scope) -> Env Term vs
mkEnv _ [] = []
mkEnv fc (_ :: ns) = dummyBinder :: mkEnv fc ns

export
close : FC -> Ident -> Env Term vars -> Term vars -> ClosedTerm
close fc nm env tm = instantiateAll (mkSubstEnv 0 env) tm
  where
    mkSubstEnv : Int -> Env Term vs -> SubstEnv vs Scope.empty
    mkSubstEnv _ [] = Subst.empty
    mkSubstEnv i (_ :: vs) = Ref fc Bound (MN nm i) :: mkSubstEnv (i + 1) vs
