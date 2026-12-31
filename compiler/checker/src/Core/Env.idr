-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020, 2026 Edwin Brady, Bjorn Pagen
||| Local typing environments with unboxed `Int` binder indexing.
module Core.Env

import Core.TT
import Data.DPair
import Data.List.HasLength as L
import Data.Maybe
import Data.Nat
import Data.SnocList
import public Libraries.Data.List.SizeOf
import Libraries.Data.NatSet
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
  if i == 0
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
  if i == 0 then binderLoc b else getBinderLoc (MkVar (MkIx (i - 1))) bs

export
rigidityAt : {0 vars : Scope} -> Var vars -> Env tm vars -> Rigidity
rigidityAt _ [] = Rigid
rigidityAt (MkVar (MkIx i)) (b :: bs) =
  if i == 0 then rigidity b else rigidityAt (MkVar (MkIx (i - 1))) bs

export
multiplicityAt : {0 vars : Scope} -> Var vars -> Env tm vars -> RigCount
multiplicityAt _ [] = erased
multiplicityAt (MkVar (MkIx i)) (b :: bs) =
  if i == 0 then multiplicity b else multiplicityAt (MkVar (MkIx (i - 1))) bs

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

||| A type `abstractFullEnvType` closed over an environment, read in it: every
||| binder is peeled first, so the body is renamed once.
export
inEnv : Env Term vars -> ClosedTerm -> Maybe (Term vars)
inEnv env0 ty0 = do
  Evidence _ (cv, body) <- peel env0 ty0
  pure (compatTerm cv body)
  where
    peel : Env Term vs -> ClosedTerm -> Maybe (Exists (\inner => (CompatibleVars inner vs, Term inner)))
    peel [] ty = Just (Evidence [] (Pre, ty))
    peel (_ :: env) ty = do
      Evidence _ (cv, Bind _ _ _ sc) <- peel env ty | _ => Nothing
      pure (Evidence _ (Ext cv, sc))

export
inEnvDropLets : {vars : _} -> Env Term vars -> ClosedTerm -> Maybe (Term vars)
inEnvDropLets [] ty = Just ty
inEnvDropLets {vars = x :: _} (Let _ c val tyB :: env) ty =
  case inEnvDropLets env ty of
    Just t@(Bind _ y (Let _ c' val' tyB') sc) =>
      if c == c' && val == val' && tyB == tyB'
        then Just (compat {m = y} {n = x} sc)
        else Just (weaken t)
    Just t  => Just (weaken t)
    Nothing => Nothing
inEnvDropLets {vars = x :: _} (_ :: env) ty =
  case inEnvDropLets env ty of
    Just (Bind _ y _ sc) => Just (compat {m = y} {n = x} sc)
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

public export
data CoveredAs = AType | AValue

-- The part of a scope at a set of slots.
keptBy : NatSet -> (vars : Scope) -> (kept : Scope ** Thin kept vars)
keptBy slots = go 0
  where
    go : Int -> (vs : Scope) -> (kept : Scope ** Thin kept vs)
    go _ [] = ([] ** Refl)
    go i (x :: xs) =
      let (kept ** th) = go (i + 1) xs in
      if elemInt i slots then (x :: kept ** Keep th) else (kept ** Drop th)

slotsIn : Foldable t => t (Term vars) -> NatSet
slotsIn = foldl (foldDependencies (\_, _ => id) insertInt 0) NatSet.empty

-- The lets whose bodies never read them, dropped from every type: a type
-- mentions what it is of, and a value's let is run.
mutual
  dropPi : CoveredAs -> PiInfo (Term vars) -> PiInfo (Term vars)
  dropPi how (DefImplicit t) = DefImplicit (dropLets how t)
  dropPi _ p = p

  dropBinder : CoveredAs -> Binder (Term vars) -> Binder (Term vars)
  dropBinder how (Lam fc c p ty) = Lam fc c (dropPi how p) (dropLets AType ty)
  dropBinder how (Let fc c val ty) = Let fc c (dropLets how val) (dropLets AType ty)
  dropBinder how (Pi fc c p ty) = Pi fc c (dropPi how p) (dropLets AType ty)
  dropBinder how (PVar fc c p ty) = PVar fc c (dropPi how p) (dropLets AType ty)
  dropBinder how (PLet fc c val ty) = PLet fc c (dropLets how val) (dropLets AType ty)
  dropBinder _ (PVTy fc c ty) = PVTy fc c (dropLets AType ty)

  dropAll : CoveredAs -> List (Term vars) -> List (Term vars)
  dropAll _ [] = []
  dropAll how (t :: ts) = dropLets how t :: dropAll how ts

  dropLets : CoveredAs -> Term vars -> Term vars
  dropLets how (Meta fc n i args) = Meta fc n i (dropAll how args)
  dropLets how (Bind fc x b sc) =
    let sc' = dropLets how sc
        bound = Bind fc x (dropBinder how b) sc'
    in case (how, b) of
         (AType, Let {}) => fromMaybe bound (shrink sc' (Drop Refl))
         _ => bound
  dropLets how (App fc f a) = App fc (dropLets how f) (dropLets how a)
  dropLets how (As fc s a p) = As fc s (dropLets how a) (dropLets how p)
  dropLets how (TDelayed fc r t) = TDelayed fc r (dropLets how t)
  dropLets how (TDelay fc r ty t) = TDelay fc r (dropLets AType ty) (dropLets how t)
  dropLets how (TForce fc r t) = TForce fc r (dropLets how t)
  dropLets how (Erased fc (Dotted t)) = Erased fc (Dotted (dropLets how t))
  dropLets _ tm = tm

export
cover : {vars : Scope} -> CoveredAs -> Term vars -> Covered Term vars
cover how t =
  let t' = dropLets how t
      (kept ** th) = keptBy (slotsIn [t']) vars
  in (kept ** (th, scopeTerm (RenShrink th) t'))

export
shrinkType : Term vars -> Thin new vars -> Maybe (Term new)
shrinkType ty th = case shrink ty th of
  Just ty' => Just ty'
  Nothing  => shrink (dropLets AType ty) th

export
closed : {vars : Scope} -> Env Term vars -> Thin kept vars ->
         (us : Scope ** (Thin us vars, Thin kept us, Env Term us))
closed env Refl = (vars ** (Refl, Refl, env))
closed (_ :: env) (Drop th) =
  let (us ** (u, e, env')) = closed env th in (us ** (Drop u, e, env'))
closed {vars = x :: xs} (b :: env) (Keep th) =
  let b' = dropBinder AValue b
      (_ ** thb) = keptBy (slotsIn b') xs
      (_ ** (thm, l, r)) = keepBoth th thb
      (us ** (u, e, env')) = closed env thm
  in (x :: us ** (Keep u, Keep (chain l e), scopeBinder (RenThin (chain r e)) (scopeBinder (RenShrink thb) b') :: env'))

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
