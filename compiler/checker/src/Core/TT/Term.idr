-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Copyright (c) 2020, 2021, 2026 Edwin Brady, András Kovács, Bjorn Pagen
||| Core terms with unboxed `Int` de Bruijn indices (`Ix`) and O(1) zero-copy
||| `embedTerm` / `compatTerm` short-circuits.
module Core.TT.Term

import Algebra
import Core.FC
import public Core.Meta.Id
import Core.Name.Scoped
import Core.TT.Binder
import Core.TT.Primitive
import public Core.TT.Subst
import Core.TT.Var
import Data.List
import Data.List.HasLength
import Data.Maybe
import Libraries.Data.List.SizeOf

%default total

------------------------------------------------------------------------
-- Name types & laziness metadata

public export
data NameType : Type where
  Bound   : NameType
  Func    : NameType
  DataCon : (tag : Int) -> (arity : Nat) -> NameType
  TyCon   : (arity : Nat) -> NameType

%name NameType nt

export
Show NameType where
  showPrec _ Bound = "Bound"
  showPrec _ Func = "Func"
  showPrec d (DataCon tag ar) = showCon d "DataCon" $ showArg tag ++ showArg ar
  showPrec d (TyCon ar) = showCon d "TyCon" $ showArg ar

export
isCon : NameType -> Maybe Nat
isCon (DataCon _ a) = Just a
isCon (TyCon a) = Just a
isCon _ = Nothing

public export
data LazyReason = LInf | LLazy | LUnknown

%name LazyReason lz

public export
data DelayOrigin = InSource | ByElaborator

public export
record Delaying where
  constructor MkDelaying
  reason : LazyReason
  origin : DelayOrigin

public export
data UseSide = UseLeft | UseRight

%name UseSide side

public export
data WhyErased a
  = Placeholder
  | Impossible
  | Dotted a

export
Show a => Show (WhyErased a) where
  show Placeholder = "placeholder"
  show Impossible = "impossible"
  show (Dotted x) = "dotted \{show x}"

%name WhyErased why

export
Functor WhyErased where
  map _ Placeholder = Placeholder
  map _ Impossible = Impossible
  map f (Dotted x) = Dotted (f x)

------------------------------------------------------------------------
-- Core Terms (unboxed `Ix` on `Local`, 0 runtime `Nat`/`IsVar`)

public export
data Term : Scoped where
  Local    : FC -> (isLet : Maybe Bool) -> (ix : Ix) -> Term vars
  Ref      : FC -> NameType -> (name : Name) -> Term vars
  Meta     : FC -> Name -> MetaId -> List (Term vars) -> Term vars
  Bind     : FC -> (x : Name) -> (b : Binder (Term vars)) ->
             (scope : Term (Scope.bind vars x)) -> Term vars
  App      : FC -> (fn : Term vars) -> (arg : Term vars) -> Term vars
  As       : FC -> UseSide -> (as : Term vars) -> (pat : Term vars) -> Term vars
  TDelayed : FC -> LazyReason -> Term vars -> Term vars
  TDelay   : FC -> Delaying -> (ty : Term vars) -> (arg : Term vars) -> Term vars
  TForce   : FC -> LazyReason -> Term vars -> Term vars
  PrimVal  : FC -> (c : Constant) -> Term vars
  Erased   : FC -> WhyErased (Term vars) -> Term vars
  TType    : FC -> Name -> Term vars

%name Term t, u

public export
ClosedTerm : Type
ClosedTerm = Term []

public export %inline
localAt : FC -> Maybe Bool -> NVar nm vars -> Term vars
localAt fc r v = Local fc r (nvarToIx v)

public export %inline
localOf : FC -> Maybe Bool -> Var vars -> Term vars
localOf fc r v = Local fc r v.varIx

------------------------------------------------------------------------
-- Scope transformations (`O(1)` unboxed `Int` index arithmetic)

public export
data ScopeMap : Scope -> Scope -> Type where
  RenInsert   : SizeOf local -> SizeOf ns -> ScopeMap (local ++ outer) (local ++ (ns ++ outer))
  RenEmbed    : ScopeMap vars (vars ++ outer)
  RenCompat   : (0 _ : CompatibleVars xs ys) -> ScopeMap xs ys
  RenThin     : Thin xs ys -> ScopeMap xs ys
  RenShrink   : Thin ys xs -> ScopeMap xs ys
  ReplaceVars : Weaken Term -> SizeOf outer -> SizeOf ds -> Subst Term ds vars ->
                ScopeMap (outer ++ (ds ++ vars)) (outer ++ vars)
  FillScope   : Weaken Term -> SizeOf outer -> Subst Term ds vars ->
                ScopeMap (outer ++ ds) (outer ++ vars)
  BindNames   : SizeOf local -> SizeOf ns -> (Name -> Maybe (Var ns)) ->
                ScopeMap (local ++ outer) (local ++ (ns ++ outer))

public export
liftMap : ScopeMap xs ys -> ScopeMap (x :: xs) (x :: ys)
liftMap (RenInsert out ns) = RenInsert (suc out) ns
liftMap (BindNames out ns resolve) = BindNames (suc out) ns resolve
liftMap RenEmbed = RenEmbed
liftMap (RenCompat prf) = RenCompat (Ext prf)
liftMap (RenThin th) = RenThin (Keep th)
liftMap (RenShrink th) = RenShrink (Keep th)
liftMap (ReplaceVars w o d env) = ReplaceVars w (suc o) d env
liftMap (FillScope w o env) = FillScope w (suc o) env

-- No default value stands in for an index past its scope: it stays a local,
-- which the linearity check refuses, where an erased term would convert with
-- anything.
public export
mapLocal : ScopeMap xs ys -> FC -> Maybe Bool -> Ix -> Term ys
mapLocal (RenInsert out ns) fc r ix = Local fc r (shiftIx out.sizeInt ns.sizeInt ix)
mapLocal (BindNames out ns _) fc r ix = Local fc r (shiftIx out.sizeInt ns.sizeInt ix)
mapLocal RenEmbed fc r ix = Local fc r ix
mapLocal (RenCompat _) fc r ix = Local fc r ix
mapLocal (RenThin th) fc r ix = localOf fc r (thinVar (MkVar ix) th)
mapLocal (RenShrink th) fc r ix = maybe (Local fc r nowhere) (localOf fc r) (shrinkVarIx (MkVar ix) th)
mapLocal (ReplaceVars {ds} {vars} w o d env) fc r ix =
  case locateVar {outer = ds ++ vars} o (MkVar ix) of
    Left v  => localOf fc r (embed {outer = vars} v)
    Right v => weakenNs @{w} o $ case locateVar {outer = vars} d v of
      Left bound => valueAt (localOf fc r) bound.varIx env
      Right rest => localOf fc r rest
mapLocal (FillScope {ds} {vars} w o env) fc r ix =
  case locateVar {outer = ds} o (MkVar ix) of
    Left v  => localOf fc r (embed {outer = vars} v)
    Right v => weakenNs @{w} o (valueAt (const (Local fc r nowhere)) v.varIx env)

mutual
  public export
  scopePi : ScopeMap xs ys -> PiInfo (Term xs) -> PiInfo (Term ys)
  scopePi _ Implicit = Implicit
  scopePi _ Explicit = Explicit
  scopePi _ AutoImplicit = AutoImplicit
  scopePi m (DefImplicit t) = DefImplicit (scopeTerm m t)

  public export
  scopeBinder : ScopeMap xs ys -> Binder (Term xs) -> Binder (Term ys)
  scopeBinder m (Lam fc c p ty) = Lam fc c (scopePi m p) (scopeTerm m ty)
  scopeBinder m (Let fc c val ty) = Let fc c (scopeTerm m val) (scopeTerm m ty)
  scopeBinder m (Pi fc c p ty) = Pi fc c (scopePi m p) (scopeTerm m ty)
  scopeBinder m (PVar fc c p ty) = PVar fc c (scopePi m p) (scopeTerm m ty)
  scopeBinder m (PLet fc c val ty) = PLet fc c (scopeTerm m val) (scopeTerm m ty)
  scopeBinder m (PVTy fc c ty) = PVTy fc c (scopeTerm m ty)

  public export
  scopeTerms : ScopeMap xs ys -> List (Term xs) -> List (Term ys)
  scopeTerms _ [] = []
  scopeTerms m (t :: ts) = scopeTerm m t :: scopeTerms m ts

  public export
  scopeTerm : ScopeMap xs ys -> Term xs -> Term ys
  scopeTerm m (Local fc r ix) = mapLocal m fc r ix
  scopeTerm (BindNames out _ resolve) (Ref fc Bound name) = case resolve name of
    Just (MkVar (MkIx i)) => Local fc Nothing (MkIx (out.sizeInt + i))
    Nothing => Ref fc Bound name
  scopeTerm _ (Ref fc nt name) = Ref fc nt name
  scopeTerm m@(BindNames out _ resolve) (Meta fc name idx args) = case resolve name of
    Just (MkVar (MkIx i)) => Local fc Nothing (MkIx (out.sizeInt + i))
    Nothing => Meta fc name idx (scopeTerms m args)
  scopeTerm m (Meta fc name idx args) = Meta fc name idx (scopeTerms m args)
  scopeTerm m (Bind fc x b body) = Bind fc x (scopeBinder m b) (scopeTerm (liftMap m) body)
  scopeTerm m (App fc fn arg) = App fc (scopeTerm m fn) (scopeTerm m arg)
  scopeTerm m (As fc s as tm) = As fc s (scopeTerm m as) (scopeTerm m tm)
  scopeTerm m (TDelayed fc r ty) = TDelayed fc r (scopeTerm m ty)
  scopeTerm m (TDelay fc r ty tm) = TDelay fc r (scopeTerm m ty) (scopeTerm m tm)
  scopeTerm m (TForce fc r tm) = TForce fc r (scopeTerm m tm)
  scopeTerm _ (PrimVal fc c) = PrimVal fc c
  scopeTerm _ (Erased fc Impossible) = Erased fc Impossible
  scopeTerm _ (Erased fc Placeholder) = Erased fc Placeholder
  scopeTerm m (Erased fc (Dotted t)) = Erased fc (Dotted (scopeTerm m t))
  scopeTerm _ (TType fc u) = TType fc u

0 hasLengthZ : Data.List.HasLength.HasLength Z xs -> xs = []
hasLengthZ Z = Refl

-- O(1) zero-copy when inserting 0 names (`HasLength Z` proves `ns = []`).
public export
insertNames : GenWeakenable Term
insertNames _ (MkSizeOf _ {sizeNat = Z} hq) tm = rewrite hasLengthZ hq in tm
insertNames out s@(MkSizeOf _ {sizeNat = S _} _) tm = scopeTerm (RenInsert out s) tm

public export
embedTerm : Term vars -> Term (vars ++ outer)
embedTerm (Ref fc nt n) = Ref fc nt n
embedTerm (PrimVal fc c) = PrimVal fc c
embedTerm (Erased fc Placeholder) = Erased fc Placeholder
embedTerm (Erased fc Impossible) = Erased fc Impossible
embedTerm (TType fc u) = TType fc u
embedTerm (Local fc r ix) = Local fc r ix
embedTerm tm = scopeTerm RenEmbed tm

-- O(1) zero-copy on `Pre` (`xs = ys` definitionally) and leaf atoms.
export
compatTerm : CompatibleVars xs ys -> Term xs -> Term ys
compatTerm Pre tm = tm
compatTerm _ (Ref fc nt n) = Ref fc nt n
compatTerm _ (PrimVal fc c) = PrimVal fc c
compatTerm _ (Erased fc Placeholder) = Erased fc Placeholder
compatTerm _ (Erased fc Impossible) = Erased fc Impossible
compatTerm _ (TType fc u) = TType fc u
compatTerm _ (Local fc r ix) = Local fc r ix
compatTerm prf tm = scopeTerm (RenCompat prf) tm

thinTerm : Thinnable Term
thinTerm tm Refl = tm
thinTerm tm th = scopeTerm (RenThin th) tm

------------------------------------------------------------------------
-- Shrinking

-- The unresolved heads and the slots a term actually reads. A binder's
-- annotation is outside its own scope, its body one level deeper.
export
foldDependencies : (Name -> MetaId -> acc -> acc) -> (Int -> acc -> acc) ->
                   Int -> acc -> Term vars -> acc
foldDependencies meta slot = go
  where
    go : {0 vs : Scope} -> Int -> acc -> Term vs -> acc
    args : {0 vs : Scope} -> Int -> acc -> List (Term vs) -> acc
    args _ ns [] = ns
    args d ns (x :: xs) = args d (go d ns x) xs

    info : {0 vs : Scope} -> Int -> acc -> PiInfo (Term vs) -> acc
    info d ns (DefImplicit t) = go d ns t
    info _ ns _ = ns

    binder : {0 vs : Scope} -> Int -> acc -> Binder (Term vs) -> acc
    binder d ns (Lam _ _ p t) = go d (info d ns p) t
    binder d ns (Let _ _ v t) = go d (go d ns v) t
    binder d ns (Pi _ _ p t) = go d (info d ns p) t
    binder d ns (PVar _ _ p t) = go d (info d ns p) t
    binder d ns (PLet _ _ v t) = go d (go d ns v) t
    binder d ns (PVTy _ _ t) = go d ns t

    go d ns (Local _ _ (MkIx i)) = if i < d then ns else slot (i - d) ns
    go d ns (Meta _ n i xs) = args d (meta n i ns) xs
    go d ns (Bind _ _ b sc) = go (d + 1) (binder d ns b) sc
    go d ns (App _ f a) = go d (go d ns f) a
    go d ns (As _ _ a t) = go d (go d ns a) t
    go d ns (TDelayed _ _ t) = go d ns t
    go d ns (TDelay _ _ t v) = go d (go d ns t) v
    go d ns (TForce _ _ t) = go d ns t
    go d ns (Erased _ (Dotted t)) = go d ns t
    go _ ns _ = ns

-- A term shrinks when the scope keeps each variable it reads.
shrinkTerm : Shrinkable Term
shrinkTerm tm Refl = Just tm
shrinkTerm tm th =
  if foldDependencies (\_, _ => id) (\i, ok => ok && isJust (shrinkVarIx (MkVar (MkIx i)) th)) 0 True tm
    then Just (scopeTerm (RenShrink th) tm)
    else Nothing

export
shrinkPi : Shrinkable (PiInfo . Term)
shrinkPi (DefImplicit t) th = DefImplicit <$> shrinkTerm t th
shrinkPi p _ = Just (forgetDef p)

public export
GenWeaken Term where
  genWeakenNs = insertNames

public export %hint
WeakenTerm : Weaken Term
WeakenTerm = GenWeakenWeakens

public export
FreelyEmbeddable Term where
  embed = embedTerm

export
IsScoped Term where
  shrink = shrinkTerm
  thin = thinTerm
  compatNs = compatTerm

------------------------------------------------------------------------
-- Substitution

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

------------------------------------------------------------------------
-- Smart constructors, structural equality, sharing map, and Show

public export
apply : FC -> Term vars -> List (Term vars) -> Term vars
apply _ fn [] = fn
apply loc fn (a :: args) = apply loc (App loc fn a) args

public export
applyStackWithFC : Term vars -> List (FC, Term vars) -> Term vars
applyStackWithFC fn [] = fn
applyStackWithFC fn ((fc, arg) :: args) = applyStackWithFC (App fc fn arg) args

export
fnType : FC -> Term vars -> Term vars -> Term vars
fnType fc arg scope = Bind emptyFC (MN (known K_) 0) (Pi fc top Explicit arg) (weaken scope)

export
getFnArgs : Term vars -> (Term vars, List (Term vars))
getFnArgs = getFA []
  where
    getFA : List (Term vars) -> Term vars -> (Term vars, List (Term vars))
    getFA args (App _ f a) = getFA (a :: args) f
    getFA args tm = (tm, args)

export
getFn : Term vars -> Term vars
getFn (App _ f _) = getFn f
getFn tm = tm

export
getArgs : Term vars -> List (Term vars)
getArgs = snd . getFnArgs

export
isErased : Term vars -> Bool
isErased (Erased {}) = True
isErased _ = False

export
getLoc : Term vars -> FC
getLoc (Local fc _ _) = fc
getLoc (Ref fc _ _) = fc
getLoc (Meta fc _ _ _) = fc
getLoc (Bind fc _ _ _) = fc
getLoc (App fc _ _) = fc
getLoc (As fc _ _ _) = fc
getLoc (TDelayed fc _ _) = fc
getLoc (TDelay fc _ _ _) = fc
getLoc (TForce fc _ _) = fc
getLoc (PrimVal fc _) = fc
getLoc (Erased fc _) = fc
getLoc (TType fc _) = fc

export
Eq LazyReason where
  LInf == LInf = True
  LLazy == LLazy = True
  LUnknown == LUnknown = True
  _ == _ = False

export
Show LazyReason where
  show LInf = "Inf"
  show LLazy = "Lazy"
  show LUnknown = "Unkown"

export
Eq DelayOrigin where
  InSource == InSource = True
  ByElaborator == ByElaborator = True
  _ == _ = False

export
Show DelayOrigin where
  show InSource = "in source"
  show ByElaborator = "by elaborator"

export
compatible : LazyReason -> LazyReason -> Bool
compatible LUnknown _ = True
compatible _ LUnknown = True
compatible x y = x == y

export total
Eq a => Eq (WhyErased a) where
  Placeholder == Placeholder = True
  Impossible == Impossible = True
  Dotted t == Dotted u = t == u
  _ == _ = False

mutual
  eqPi : PiInfo (Term vs) -> PiInfo (Term vs') -> Bool
  eqPi Implicit Implicit = True
  eqPi Explicit Explicit = True
  eqPi AutoImplicit AutoImplicit = True
  eqPi (DefImplicit t) (DefImplicit t') = eqTerm t t'
  eqPi _ _ = False

  eqBinder : Binder (Term vs) -> Binder (Term vs') -> Bool
  eqBinder (Lam _ c p ty) (Lam _ c' p' ty') = c == c' && eqPi p p' && eqTerm ty ty'
  eqBinder (Let _ c v ty) (Let _ c' v' ty') = c == c' && eqTerm v v' && eqTerm ty ty'
  eqBinder (Pi _ c p ty) (Pi _ c' p' ty') = c == c' && eqPi p p' && eqTerm ty ty'
  eqBinder (PVar _ c p ty) (PVar _ c' p' ty') = c == c' && eqPi p p' && eqTerm ty ty'
  eqBinder (PLet _ c v ty) (PLet _ c' v' ty') = c == c' && eqTerm v v' && eqTerm ty ty'
  eqBinder (PVTy _ c ty) (PVTy _ c' ty') = c == c' && eqTerm ty ty'
  eqBinder _ _ = False

  eqTerms : List (Term vs) -> List (Term vs') -> Bool
  eqTerms (t :: ts) (u :: us) = eqTerm t u && eqTerms ts us
  eqTerms [] [] = True
  eqTerms _ _ = False

  export
  eqTerm : Term vs -> Term vs' -> Bool
  eqTerm (Local _ _ ix) (Local _ _ ix') = ix == ix'
  eqTerm (Ref _ _ n) (Ref _ _ n') = n == n'
  eqTerm (Meta _ _ i args) (Meta _ _ i' args') = i == i' && eqTerms args args'
  eqTerm (Bind _ _ b sc) (Bind _ _ b' sc') = eqBinder b b' && eqTerm sc sc'
  eqTerm (App _ f a) (App _ f' a') = eqTerm f f' && eqTerm a a'
  eqTerm (As _ _ a p) (As _ _ a' p') = eqTerm a a' && eqTerm p p'
  eqTerm (TDelayed _ r t) (TDelayed _ r' t') = r == r' && eqTerm t t'
  eqTerm (TDelay _ d t x) (TDelay _ d' t' x') = d.reason == d'.reason && eqTerm t t' && eqTerm x x'
  eqTerm (TForce _ r t) (TForce _ r' t') = r == r' && eqTerm t t'
  eqTerm (PrimVal _ c) (PrimVal _ c') = c == c'
  eqTerm (Erased _ Impossible) (Erased _ Impossible) = True
  eqTerm (Erased _ Placeholder) (Erased _ Placeholder) = True
  eqTerm (Erased _ (Dotted t)) (Erased _ (Dotted t')) = eqTerm t t'
  eqTerm (TType {}) (TType {}) = True
  eqTerm _ _ = False

export total
Eq (Term vars) where
  (==) = eqTerm

opt2 : (a -> b -> c) -> a -> b -> Maybe a -> Maybe b -> Maybe c
opt2 _ _ _ Nothing Nothing = Nothing
opt2 k x _ Nothing (Just y') = Just (k x y')
opt2 k _ y (Just x') Nothing = Just (k x' y)
opt2 k _ _ (Just x') (Just y') = Just (k x' y')

export
mapTermOpt : {0 vars : Scope} ->
             ({0 outer : Scope} -> SizeOf outer -> Term (outer ++ vars) -> Maybe (Term (outer ++ vars))) ->
             Term vars -> Maybe (Term vars)
mapTermOpt f = go zero
  where
    mutual
      goPi : {0 outer : Scope} -> SizeOf outer -> PiInfo (Term (outer ++ vars)) -> Maybe (PiInfo (Term (outer ++ vars)))
      goPi s (DefImplicit t) = DefImplicit <$> go s t
      goPi _ _ = Nothing

      goBinder : {0 outer : Scope} -> SizeOf outer -> Binder (Term (outer ++ vars)) -> Maybe (Binder (Term (outer ++ vars)))
      goBinder s (Lam fc c p ty) = opt2 (Lam fc c) p ty (goPi s p) (go s ty)
      goBinder s (Let fc c val ty) = opt2 (Let fc c) val ty (go s val) (go s ty)
      goBinder s (Pi fc c p ty) = opt2 (Pi fc c) p ty (goPi s p) (go s ty)
      goBinder s (PVar fc c p ty) = opt2 (PVar fc c) p ty (goPi s p) (go s ty)
      goBinder s (PLet fc c val ty) = opt2 (PLet fc c) val ty (go s val) (go s ty)
      goBinder s (PVTy fc c ty) = PVTy fc c <$> go s ty

      goTerms : {0 outer : Scope} -> SizeOf outer -> List (Term (outer ++ vars)) -> Maybe (List (Term (outer ++ vars)))
      goTerms _ [] = Nothing
      goTerms s (t :: ts) = opt2 (::) t ts (go s t) (goTerms s ts)

      go : {0 outer : Scope} -> SizeOf outer -> Term (outer ++ vars) -> Maybe (Term (outer ++ vars))
      go s tm = case f s tm of
        Just tm' => Just tm'
        Nothing => case tm of
          Meta fc n i xs => Meta fc n i <$> goTerms s xs
          Bind fc x b sc => opt2 (Bind fc x) b sc (goBinder s b) (go (suc s) sc)
          App fc fn arg => opt2 (App fc) fn arg (go s fn) (go s arg)
          As fc u as pat => opt2 (As fc u) as pat (go s as) (go s pat)
          TDelayed fc x y => TDelayed fc x <$> go s y
          TDelay fc x t y => opt2 (TDelay fc x) t y (go s t) (go s y)
          TForce fc r x => TForce fc r <$> go s x
          Erased fc (Dotted t) => Erased fc . Dotted <$> go s t
          _ => Nothing

export
resolveNames : (vars : Scope) -> Term vars -> Term vars
resolveNames [] tm = tm
resolveNames vars tm = fromMaybe tm (mapTermOpt step tm)
  where
    step : {0 outer : Scope} -> SizeOf outer -> Term (outer ++ vars) -> Maybe (Term (outer ++ vars))
    step s (Ref fc Bound name) =
      (\(MkVar (MkIx i)) => Local fc (Just False) (MkIx (s.sizeInt + i))) <$> isVar name vars
    step _ _ = Nothing

export
withPiInfo : Show t => PiInfo t -> String -> String
withPiInfo Explicit tm = "(" ++ tm ++ ")"
withPiInfo Implicit tm = "{" ++ tm ++ "}"
withPiInfo AutoImplicit tm = "{auto " ++ tm ++ "}"
withPiInfo (DefImplicit t) tm = "{default " ++ show t ++ " " ++ tm ++ "}"

mutual
  showPiInfo : {vars : _} -> PiInfo (Term vars) -> String -> String
  showPiInfo (DefImplicit t) tm = "{default " ++ showTerm t ++ " " ++ tm ++ "}"
  showPiInfo p tm = withPiInfo {t = String} (forgetDef p) tm

  showTerms : {vars : _} -> List (Term vars) -> List String
  showTerms [] = []
  showTerms (t :: ts) = showTerm t :: showTerms ts

  showSpine : {vars : _} -> Term vars -> String
  showSpine (App _ f a) = showSpine f ++ " " ++ showTerm a
  showSpine t = showTerm t

  export
  showTerm : {vars : _} -> Term vars -> String
  showTerm (App _ f a) = "(" ++ showSpine f ++ " " ++ showTerm a ++ ")"
  showTerm (Local _ _ ix) = show (scopeNameAt {vars} (MkVar ix)) ++ "[" ++ show ix.unIx ++ "]"
  showTerm (Ref _ _ n) = show n
  showTerm (Meta _ n _ args) = "?" ++ show n ++ "_[" ++ concat (intersperse ", " (showTerms args)) ++ "]"
  showTerm (Bind _ x (Lam _ c info ty) sc) =
    "\\" ++ showPiInfo info (showCount c ++ show x ++ " : " ++ showTerm ty) ++ " => " ++ showTerm sc
  showTerm (Bind _ x (Let _ c val ty) sc) =
    "let " ++ showCount c ++ show x ++ " : " ++ showTerm ty ++ " = " ++ showTerm val ++ " in " ++ showTerm sc
  showTerm (Bind _ x (Pi _ c info ty) sc) =
    showPiInfo info (showCount c ++ show x ++ " : " ++ showTerm ty) ++ " -> " ++ showTerm sc
  showTerm (Bind _ x (PVar _ c info ty) sc) =
    showPiInfo info ("pat " ++ showCount c ++ show x ++ " : " ++ showTerm ty) ++ " => " ++ showTerm sc
  showTerm (Bind _ x (PLet _ c val ty) sc) =
    "plet " ++ showCount c ++ show x ++ " : " ++ showTerm ty ++ " = " ++ showTerm val ++ " in " ++ showTerm sc
  showTerm (Bind _ x (PVTy _ c ty) sc) =
    "pty " ++ showCount c ++ show x ++ " : " ++ showTerm ty ++ " => " ++ showTerm sc
  showTerm (As _ _ n tm) = showTerm n ++ "@" ++ showTerm tm
  showTerm (TDelayed _ _ tm) = "%Delayed " ++ showTerm tm
  showTerm (TDelay _ _ _ tm) = "%Delay " ++ showTerm tm
  showTerm (TForce _ _ tm) = "%Force " ++ showTerm tm
  showTerm (PrimVal _ c) = show c
  showTerm (Erased _ (Dotted t)) = ".(" ++ showTerm t ++ ")"
  showTerm (Erased {}) = "[__]"
  showTerm (TType _ _) = "Type"

export
{vars : _} -> Show (Term vars) where
  show = showTerm
