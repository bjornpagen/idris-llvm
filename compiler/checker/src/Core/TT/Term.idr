-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.TT.Term

import Algebra
import Array.Core

import Core.FC

import Core.Name.Scoped
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Var

import Data.DPair
import Data.List
import Data.List.HasLength
import Data.Maybe
import Data.Nat
import Data.SnocList

import Libraries.Data.List.SizeOf
import Libraries.Data.SnocList.SizeOf as Snoc
import Linear.Notation

%default total

------------------------------------------------------------------------
-- Name types
-- This information is cached in Refs (global variables) so as to avoid
-- too many lookups

public export
data NameType : Type where
     Bound   : NameType
     Func    : NameType
     DataCon : (tag : Int) -> (arity : Nat) -> NameType
     TyCon   : (arity : Nat) -> NameType

%name NameType nt

export
Show NameType where
  showPrec d Bound = "Bound"
  showPrec d Func = "Func"
  showPrec d (DataCon tag ar) = showCon d "DataCon" $ showArg tag ++ showArg ar
  showPrec d (TyCon ar) = showCon d "TyCon" $ showArg ar

export
isCon : NameType -> Maybe Nat
isCon (DataCon t a) = Just a
isCon (TyCon a) = Just a
isCon _ = Nothing

-- Typechecked terms
-- These are guaranteed to be well-scoped wrt local variables, because they are
-- indexed by the names of local variables in scope
public export
data LazyReason = LInf | LLazy | LUnknown

%name LazyReason lz

||| Where a `Delay` came from. One in the source is the source's `Delay e`,
||| and delays only its argument. One by the elaborator is inserted
||| around a term it checked against a `Lazy` or `Inf` type: it stands
||| for the whole expression the expected type delays, so the `let`s the
||| elaborator placed around it (a `do` block's `let`, checked against the
||| delayed type, holds the `Delay` inside it) are part of what the
||| language leaves unevaluated. Nothing but this fact tells the two apart
||| in the checked term, and a reader with eager evaluation needs it.
public export
data DelayOrigin = InSource | ByElaborator

||| What a `Delay` node knows of itself: the laziness it makes, which
||| conversion and unification compare, and where it came from, which they
||| never compare.
public export
record Delaying where
  constructor MkDelaying
  reason : LazyReason
  origin : DelayOrigin

-- For as patterns matching linear arguments, select which side is
-- consumed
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
  map f Placeholder = Placeholder
  map f Impossible = Impossible
  map f (Dotted x) = Dotted (f x)

export
Foldable WhyErased where
  foldr c n (Dotted x) = c x n
  foldr c n _ = n

export
Traversable WhyErased where
  traverse f Placeholder = pure Placeholder
  traverse f Impossible = pure Impossible
  traverse f (Dotted x) = Dotted <$> f x


------------------------------------------------------------------------
-- Core Terms

public export
data Term : Scoped where
     Local : FC -> (isLet : Maybe Bool) ->
             (idx : Nat) -> (0 p : IsVar name idx vars) -> Term vars
     Ref : FC -> NameType -> (name : Name) -> Term vars
     -- Metavariables and the scope they are applied to
     Meta : FC -> Name -> Int -> List (Term vars) -> Term vars
     Bind : FC -> (x : Name) ->
            (b : Binder (Term vars)) ->
            (scope : Term (Scope.bind vars x)) -> Term vars
     App : FC -> (fn : Term vars) -> (arg : Term vars) -> Term vars
     -- as patterns; since we check LHS patterns as terms before turning
     -- them into patterns, this helps us get it right. When normalising,
     -- we just reduce the inner term and ignore the 'as' part
     -- The 'as' part should really be a Name rather than a Term, but it's
     -- easier this way since it gives us the ability to work with unresolved
     -- names (Ref) and resolved names (Local) without having to define a
     -- special purpose thing. (But it'd be nice to tidy that up, nevertheless)
     As : FC -> UseSide -> (as : Term vars) -> (pat : Term vars) -> Term vars
     -- Typed laziness annotations
     TDelayed : FC -> LazyReason -> Term vars -> Term vars
     TDelay : FC -> Delaying -> (ty : Term vars) -> (arg : Term vars) -> Term vars
     TForce : FC -> LazyReason -> Term vars -> Term vars
     PrimVal : FC -> (c : Constant) -> Term vars
     Erased : FC -> WhyErased (Term vars) -> Term vars
     TType : FC -> Name -> -- universe variable
             Term vars

%name Term t, u

public export
ClosedTerm : Type
ClosedTerm = Term []

------------------------------------------------------------------------
-- Locals

||| The local at a named variable's index, as weakening and putting
||| variables in for names rebuild one.
public export
localAt : FC -> Maybe Bool -> NVar nm vars -> Term vars
localAt fc r (MkNVar p) = Local fc r _ p

||| The local at a variable's index, as substitution rebuilds one.
public export
localOf : FC -> Maybe Bool -> Var vars -> Term vars
localOf fc r (MkVar p) = Local fc r _ p

------------------------------------------------------------------------
-- Scope renamings and traversals

-- Every total scope-preserving traversal of a term (general weakening,
-- embedding into an outer scope, compatible-scope renaming, and thinning)
-- differs only in how it maps a local variable and how it lifts across a
-- binder. Reifying those four renamings as data lets all four share one
-- structural traversal with zero `believe_me` and erased renaming proofs.
public export
data ScopeRen : Scope -> Scope -> Type where
  RenInsert : SizeOf local -> SizeOf ns -> ScopeRen (local ++ outer) (local ++ (ns ++ outer))
  RenEmbed  : ScopeRen vars (vars ++ outer)
  RenCompat : (0 _ : CompatibleVars xs ys) -> ScopeRen xs ys
  RenThin   : Thin xs ys -> ScopeRen xs ys

public export
liftRen : ScopeRen xs ys -> ScopeRen (x :: xs) (x :: ys)
liftRen (RenInsert out ns) = RenInsert (suc out) ns
liftRen RenEmbed = RenEmbed
liftRen (RenCompat prf) = RenCompat (Ext prf)
liftRen (RenThin th) = RenThin (Keep th)

public export
renameLocal : ScopeRen xs ys -> FC -> Maybe Bool ->
              (idx : Nat) -> (0 _ : IsVar nm idx xs) -> Term ys
renameLocal (RenInsert out ns) fc r idx prf
    = localAt fc r (insertNVarNames out ns (MkNVar prf))
renameLocal RenEmbed fc r idx prf
    = Local fc r idx (embedIsVar prf)
renameLocal (RenCompat prf) fc r idx p
    = Local fc r idx (renamedIsVar prf p).snd
renameLocal (RenThin th) fc r idx p
    = localOf fc r (thinIsVar p th)

-- Each kind of node a term holds terms in is traversed by a function of
-- its own, so that every recursive call is on a part of its argument; each
-- public, so that a proof over a weakened or embedded term reads off what
-- the traversal makes of every node.
mutual
  public export
  renamePi : ScopeRen xs ys -> PiInfo (Term xs) -> PiInfo (Term ys)
  renamePi ren Implicit = Implicit
  renamePi ren Explicit = Explicit
  renamePi ren AutoImplicit = AutoImplicit
  renamePi ren (DefImplicit t) = DefImplicit (renameTerm ren t)

  public export
  renameBinder : ScopeRen xs ys -> Binder (Term xs) -> Binder (Term ys)
  renameBinder ren (Lam fc c p ty) = Lam fc c (renamePi ren p) (renameTerm ren ty)
  renameBinder ren (Let fc c val ty) = Let fc c (renameTerm ren val) (renameTerm ren ty)
  renameBinder ren (Pi fc c p ty) = Pi fc c (renamePi ren p) (renameTerm ren ty)
  renameBinder ren (PVar fc c p ty) = PVar fc c (renamePi ren p) (renameTerm ren ty)
  renameBinder ren (PLet fc c val ty) = PLet fc c (renameTerm ren val) (renameTerm ren ty)
  renameBinder ren (PVTy fc c ty) = PVTy fc c (renameTerm ren ty)

  public export
  renameTerms : ScopeRen xs ys -> List (Term xs) -> List (Term ys)
  renameTerms ren [] = []
  renameTerms ren (t :: ts) = renameTerm ren t :: renameTerms ren ts

  public export
  renameTerm : ScopeRen xs ys -> Term xs -> Term ys
  renameTerm ren (Local fc r idx prf) = renameLocal ren fc r idx prf
  renameTerm ren (Ref fc nt name) = Ref fc nt name
  renameTerm ren (Meta fc name idx args) = Meta fc name idx (renameTerms ren args)
  renameTerm ren (Bind fc x b scope)
      = Bind fc x (renameBinder ren b) (renameTerm (liftRen ren) scope)
  renameTerm ren (App fc fn arg) = App fc (renameTerm ren fn) (renameTerm ren arg)
  renameTerm ren (As fc s as tm) = As fc s (renameTerm ren as) (renameTerm ren tm)
  renameTerm ren (TDelayed fc r ty) = TDelayed fc r (renameTerm ren ty)
  renameTerm ren (TDelay fc r ty tm) = TDelay fc r (renameTerm ren ty) (renameTerm ren tm)
  renameTerm ren (TForce fc r tm) = TForce fc r (renameTerm ren tm)
  renameTerm ren (PrimVal fc c) = PrimVal fc c
  renameTerm ren (Erased fc Impossible) = Erased fc Impossible
  renameTerm ren (Erased fc Placeholder) = Erased fc Placeholder
  renameTerm ren (Erased fc (Dotted t)) = Erased fc (Dotted (renameTerm ren t))
  renameTerm ren (TType fc u) = TType fc u

-- Inserting zero names leaves the scope unchanged, so short-circuit in O(1)
-- without traversing or rebuilding the term.
public export
insertNames : GenWeakenable Term
insertNames out (MkSizeOf Z HasLength.Z) tm = tm
insertNames {ns = _ :: _} out (MkSizeOf (S k) (HasLength.S hl)) tm
    = renameTerm (RenInsert out (MkSizeOf (S k) (HasLength.S hl))) tm

-- Embedding a term in a larger scope adds the new variables at the far
-- end, where no de Bruijn index reaches; structural rebuilding checks the
-- scope change with zero `believe_me`.
public export
embedTerm : Term vars -> Term (vars ++ outer)
embedTerm = renameTerm RenEmbed

-- Renaming the variables of a scope keeps every de Bruijn index; the
-- compatibility proof only retypes the variables and is erased.
export
compatTerm : (0 _ : CompatibleVars xs ys) -> Term xs -> Term ys
compatTerm prf = renameTerm (RenCompat prf)

-- An identity thinning (`Refl`) leaves the scope unchanged, so short-circuit
-- in O(1) without traversing or rebuilding the term.
thinTerm : Thinnable Term
thinTerm tm Refl = tm
thinTerm tm th = renameTerm (RenThin th) tm

-- The order of these distinct arguments is the order of the lambdas in
-- the solution, innermost first. Build the inverse once per solution.
public export
data PatternVars : Scope -> Scope -> Type where
  NoVars : PatternVars [] xs
  BindArgument : Var xs -> PatternVars ys xs -> PatternVars (y :: ys) xs

inverse : {xs : Scope} -> PatternVars ys xs -> Vector (length xs) (Maybe (Var ys))
inverse {xs} args =
  unrestricted $ LArray.withArray [<length xs] Nothing $ \slots =>
    LArray.freeze (write [<] args slots)
  where
    write : {0 inner : SnocList Name} -> Snoc.SizeOf inner -> PatternVars rest xs ->
            (1 slots : LArray [<length xs] (Maybe (Var (inner <>> rest)))) ->
            LArray [<length xs] (Maybe (Var (inner <>> rest)))
    write _ NoVars slots = slots
    write n (BindArgument {y} (MkVar p) laterArgs) slots =
      write (n :< y) laterArgs (LArray.write1 slots (finIdx p) (Just (mkVarChiply n)))

%hide Snoc.SizeOf
%hide Snoc.SizeOf.size

-- Shrinking selects variables in scope order. Solving a pattern may also
-- permute them. Under a binder only the shared prefix grows; a local in
-- that prefix is never looked up in the outer substitution.
data Projection : Scope -> Scope -> Type where
  Select : Thin ys xs -> Projection xs ys
  Rebind : SizeOf inner -> Vector (length xs) (Maybe (Var ys)) -> Bool ->
           Projection (inner ++ xs) (inner ++ ys)

liftProjection : Projection xs ys -> Projection (x :: xs) (x :: ys)
liftProjection (Select th) = Select (Keep th)
liftProjection (Rebind n image dots) = Rebind (suc n) image dots

projectVar : Projection xs ys -> Var xs -> Maybe (Var ys)
projectVar (Select th) (MkVar p) = shrinkIsVar p th
projectVar (Rebind (MkSizeOf Z Z) image _) (MkVar p) = index1 image (finIdx p)
projectVar (Rebind {xs} {ys} n image _) v =
  case locateVar {outer=xs} n v of
    Left localVar => Just (embed {outer=ys} localVar)
    Right (MkVar p) => weakenNs n <$> index1 image (finIdx p)

0 Project : Scoped -> Type
Project tm = {0 xs, ys : Scope} -> tm xs -> Projection xs ys -> Maybe (tm ys)

mutual
  shrinkPiGo : Project (PiInfo . Term)
  shrinkPiGo Implicit th = Just Implicit
  shrinkPiGo Explicit th = Just Explicit
  shrinkPiGo AutoImplicit th = Just AutoImplicit
  shrinkPiGo (DefImplicit t) th = DefImplicit <$> shrinkTermGo t th

  shrinkBinderGo : Project (Binder . Term)
  shrinkBinderGo (Lam fc c p ty) th
      = Just (Lam fc c !(shrinkPiGo p th) !(shrinkTermGo ty th))
  shrinkBinderGo (Let fc c val ty) th
      = Just (Let fc c !(shrinkTermGo val th) !(shrinkTermGo ty th))
  shrinkBinderGo (Pi fc c p ty) th
      = Just (Pi fc c !(shrinkPiGo p th) !(shrinkTermGo ty th))
  shrinkBinderGo (PVar fc c p ty) th
      = Just (PVar fc c !(shrinkPiGo p th) !(shrinkTermGo ty th))
  shrinkBinderGo (PLet fc c val ty) th
      = Just (PLet fc c !(shrinkTermGo val th) !(shrinkTermGo ty th))
  shrinkBinderGo (PVTy fc c ty) th = PVTy fc c <$> shrinkTermGo ty th

  shrinkTermsGo : Project (List . Term)
  shrinkTermsGo [] th = Just []
  shrinkTermsGo (t :: ts) th = Just (!(shrinkTermGo t th) :: !(shrinkTermsGo ts th))

  shrinkTermGo : Project Term
  shrinkTermGo (Local fc r idx loc) prf
    = localOf fc r <$> projectVar prf (MkVar loc)
  shrinkTermGo (Ref fc x name) prf = Just (Ref fc x name)
  shrinkTermGo (Meta fc x y xs) prf
     = Just (Meta fc x y !(shrinkTermsGo xs prf))
  shrinkTermGo (Bind fc x b scope) prf
     = Just (Bind fc x !(shrinkBinderGo b prf) !(shrinkTermGo scope (liftProjection prf)))
  shrinkTermGo (App fc fn arg) prf
     = Just (App fc !(shrinkTermGo fn prf) !(shrinkTermGo arg prf))
  shrinkTermGo (As fc s as tm) prf
     = Just (As fc s !(shrinkTermGo as prf) !(shrinkTermGo tm prf))
  shrinkTermGo (TDelayed fc x y) prf
     = Just (TDelayed fc x !(shrinkTermGo y prf))
  shrinkTermGo (TDelay fc x t y) prf
     = Just (TDelay fc x !(shrinkTermGo t prf) !(shrinkTermGo y prf))
  shrinkTermGo (TForce fc r x) prf
     = Just (TForce fc r !(shrinkTermGo x prf))
  shrinkTermGo (PrimVal fc c) prf = Just (PrimVal fc c)
  shrinkTermGo (Erased fc Placeholder) prf = Just (Erased fc Placeholder)
  shrinkTermGo (Erased fc Impossible) prf = Just (Erased fc Impossible)
  shrinkTermGo (Erased fc (Dotted t)) prf = do
    body <- shrinkTermGo t prf
    pure $ case prf of
      Rebind _ _ False => body
      _ => Erased fc (Dotted body)
  shrinkTermGo (TType fc u) prf = Just (TType fc u)

export
shrinkPi : Shrinkable (PiInfo . Term)
shrinkPi p Refl = Just p
shrinkPi p th = shrinkPiGo p (Select th)

shrinkTerm : Shrinkable Term
shrinkTerm tm Refl = Just tm
shrinkTerm tm th = shrinkTermGo tm (Select th)

export
abstractLocals : {xs : Scope} -> PatternVars ys xs -> Bool -> Term xs -> Maybe (Term ys)
abstractLocals args dots tm =
  shrinkTermGo tm (Rebind {inner=[]} zero (inverse args) dots)

-- Public, as the traversal is, so that a proof reads off a weakening of a
-- term what `insertNames` makes of it.
public export
GenWeaken Term where
  genWeakenNs = insertNames

public export
%hint
WeakenTerm : Weaken Term
WeakenTerm = GenWeakenWeakens

public export
FreelyEmbeddable Term where
  embed = embedTerm

export
IsScoped Term where
  shrink = shrinkTerm
  thin = thinTerm
  compatNs prf = compatTerm prf

------------------------------------------------------------------------
-- A local by its index

-- A local is its location, its `let` hint and its index: the name and the
-- proof are erased, and two proofs that a name is at an index are one. So
-- a proof over terms reads off an operation which local it makes, by
-- index, and two locals it reads so are one term.

||| A term that is the local at index `i`, whatever its proof.
public export
data LocalAt : FC -> Maybe Bool -> Nat -> Term vars -> Type where
  IsLocalAt : {0 p : IsVar nm i vars} -> LocalAt fc r i (Local fc r i p)

0 localSameName : (0 p : IsVar n i vars) -> (0 q : IsVar m i vars) -> n = m ->
                  Local fc r i p = Local fc r i q
localSameName p q Refl = cong (\x => Local fc r i x) (isVarUnique p q)

||| Two terms that are the local at one index, at one location with one
||| hint, are one term.
export
0 localAtSame : LocalAt fc r i t -> LocalAt fc r i u -> t = u
localAtSame (IsLocalAt {p}) (IsLocalAt {p = q}) = localSameName p q (isVarName p q)

||| The local at a named variable's index is the local at that index.
export
0 localAtIdx : (w : NVar nm vars) -> LocalAt fc r (nvarIdx w) (localAt fc r w)
localAtIdx (MkNVar p) = IsLocalAt

||| The local at a variable's index is the local at that index.
export
0 localOfIdx : (w : Var vars) -> LocalAt fc r (varIdx w) (localOf fc r w)
localOfIdx (MkVar p) = IsLocalAt

||| Weakening a local past `ns` adds their count to its index.
export
0 weakenLocalAt : (s : SizeOf ns) -> (0 p : IsVar nm idx vars) ->
                  LocalAt fc r (size s + idx) (weakenNs s (Local fc r idx p))
weakenLocalAt (MkSizeOf Z HasLength.Z) p = IsLocalAt
weakenLocalAt {ns = x :: xs} (MkSizeOf (S k) (HasLength.S hl)) p
    = case insertNVarNamesIdx {outer = vars} zero (MkSizeOf (S k) (HasLength.S {x} {xs} hl)) (MkNVar p) of
        Left (lt, _) => absurd lt
        Right (_, same) =>
          replace {p = \j => LocalAt fc r j (weakenNs (MkSizeOf (S k) (HasLength.S {x} {xs} hl)) (Local fc r idx p))} same
                  (localAtIdx (insertNVarNames {outer = vars} zero (MkSizeOf (S k) (HasLength.S {x} {xs} hl)) (MkNVar p)))

------------------------------------------------------------------------
-- Smart constructors

-- Public, so that a proof reads off the applications it builds.
public export
apply : FC -> Term vars -> List (Term vars) -> Term vars
apply loc fn [] = fn
apply loc fn (a :: args) = apply loc (App loc fn a) args

-- Creates a chain of `App` nodes, each with its own file context
public export
applyStackWithFC : Term vars -> List (FC, Term vars) -> Term vars
applyStackWithFC fn [] = fn
applyStackWithFC fn ((fc, arg) :: args) = applyStackWithFC (App fc fn arg) args

-- Build a simple function type
export
fnType : FC -> Term vars -> Term vars -> Term vars
fnType fc arg scope = Bind emptyFC (MN (known K_) 0) (Pi fc top Explicit arg) (weaken scope)

export
getFnArgs : Term vars -> (Term vars, List (Term vars))
getFnArgs tm = getFA [] tm
  where
    getFA : List (Term vars) -> Term vars ->
            (Term vars, List (Term vars))
    getFA args (App _ f a) = getFA (a :: args) f
    getFA args tm = (tm, args)

export
getFn : Term vars -> Term vars
getFn (App _ f a) = getFn f
getFn tm = tm

export
getArgs : Term vars -> (List (Term vars))
getArgs = snd . getFnArgs


export
isErased : Term vars -> Bool
isErased (Erased {}) = True
isErased _ = False

export
getLoc : Term vars -> FC
getLoc (Local fc _ _ _) = fc
getLoc (Ref fc _ _) = fc
getLoc (Meta fc _ _ _) = fc
getLoc (Bind fc _ _ _) = fc
getLoc (App fc _ _) = fc
getLoc (As fc _ _ _) = fc
getLoc (TDelayed fc _ _) = fc
getLoc (TDelay fc _ _ _) = fc
getLoc (TForce fc _ _) = fc
getLoc (PrimVal fc _) = fc
getLoc (Erased fc i) = fc
getLoc (TType fc _) = fc

export
Eq LazyReason where
  (==) LInf LInf = True
  (==) LLazy LLazy = True
  (==) LUnknown LUnknown = True
  (==) _ _ = False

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

export
total
Eq a => Eq (WhyErased a) where
  Placeholder == Placeholder = True
  Impossible == Impossible = True
  Dotted t == Dotted u = t == u
  _ == _ = False

-- Two terms are equal when they have one shape and their parts are equal, as
-- conversion compares them: the unifier takes two equal terms as
-- convertible without converting them. Each kind of node that holds terms
-- is compared by a function of its own, so that every recursive call is on
-- a part of its arguments.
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
  eqTerm (Local _ _ idx _) (Local _ _ idx' _) = idx == idx'
  eqTerm (Ref _ _ n) (Ref _ _ n') = n == n'
  eqTerm (Meta _ _ i args) (Meta _ _ i' args') = i == i' && eqTerms args args'
  eqTerm (Bind _ _ b sc) (Bind _ _ b' sc') = eqBinder b b' && eqTerm sc sc'
  eqTerm (App _ f a) (App _ f' a') = eqTerm f f' && eqTerm a a'
  eqTerm (As _ _ a p) (As _ _ a' p') = eqTerm a a' && eqTerm p p'
  eqTerm (TDelayed _ r t) (TDelayed _ r' t') = r == r' && eqTerm t t'
  eqTerm (TDelay _ d t x) (TDelay _ d' t' x') = d.reason == d'.reason && eqTerm t t' && eqTerm x x'
  eqTerm (TForce _ _ t) (TForce _ _ t') = eqTerm t t'
  eqTerm (PrimVal _ c) (PrimVal _ c') = c == c'
  eqTerm (Erased _ Impossible) (Erased _ Impossible) = True
  eqTerm (Erased _ Placeholder) (Erased _ Placeholder) = True
  eqTerm (Erased _ (Dotted t)) (Erased _ (Dotted t')) = eqTerm t t'
  eqTerm (TType {}) (TType {}) = True
  eqTerm _ _ = False

export
total
Eq (Term vars) where
  (==) = eqTerm

------------------------------------------------------------------------
-- Scope checking

-- A bound reference to a name of `vars` becomes the local of that name,
-- past the binders of the term it is under (`inner`), preserving full
-- structural sharing on every unchanged subtree (`Nothing` = unchanged,
-- zero allocations). A term names its own binders by locals, so a bound
-- reference is always to the scope around it: a binder of the term that
-- has the same name does not take it. Each kind of node that holds terms
-- is traversed by a function of its own, so that every recursive call is
-- on a part of its argument.
mutual
  resolvePiOpt : {0 inner : Scope} -> SizeOf inner -> (vars : Scope) ->
                 PiInfo (Term (inner ++ vars)) -> Maybe (PiInfo (Term (inner ++ vars)))
  resolvePiOpt s vars (DefImplicit t) =
    case resolveUnderOpt s vars t of
      Nothing => Nothing
      Just t' => Just (DefImplicit t')
  resolvePiOpt _ _ _ = Nothing

  resolveBinderOpt : {0 inner : Scope} -> SizeOf inner -> (vars : Scope) ->
                     Binder (Term (inner ++ vars)) -> Maybe (Binder (Term (inner ++ vars)))
  resolveBinderOpt s vars (Lam fc c p ty) =
    case resolvePiOpt s vars p of
      Nothing => case resolveUnderOpt s vars ty of
        Nothing => Nothing
        Just ty' => Just (Lam fc c p ty')
      Just p' => Just (Lam fc c p' (fromMaybe ty (resolveUnderOpt s vars ty)))
  resolveBinderOpt s vars (Let fc c val ty) =
    case resolveUnderOpt s vars val of
      Nothing => case resolveUnderOpt s vars ty of
        Nothing => Nothing
        Just ty' => Just (Let fc c val ty')
      Just val' => Just (Let fc c val' (fromMaybe ty (resolveUnderOpt s vars ty)))
  resolveBinderOpt s vars (Pi fc c p ty) =
    case resolvePiOpt s vars p of
      Nothing => case resolveUnderOpt s vars ty of
        Nothing => Nothing
        Just ty' => Just (Pi fc c p ty')
      Just p' => Just (Pi fc c p' (fromMaybe ty (resolveUnderOpt s vars ty)))
  resolveBinderOpt s vars (PVar fc c p ty) =
    case resolvePiOpt s vars p of
      Nothing => case resolveUnderOpt s vars ty of
        Nothing => Nothing
        Just ty' => Just (PVar fc c p ty')
      Just p' => Just (PVar fc c p' (fromMaybe ty (resolveUnderOpt s vars ty)))
  resolveBinderOpt s vars (PLet fc c val ty) =
    case resolveUnderOpt s vars val of
      Nothing => case resolveUnderOpt s vars ty of
        Nothing => Nothing
        Just ty' => Just (PLet fc c val ty')
      Just val' => Just (PLet fc c val' (fromMaybe ty (resolveUnderOpt s vars ty)))
  resolveBinderOpt s vars (PVTy fc c ty) =
    case resolveUnderOpt s vars ty of
      Nothing => Nothing
      Just ty' => Just (PVTy fc c ty')

  resolveTermsOpt : {0 inner : Scope} -> SizeOf inner -> (vars : Scope) ->
                    List (Term (inner ++ vars)) -> Maybe (List (Term (inner ++ vars)))
  resolveTermsOpt _ _ [] = Nothing
  resolveTermsOpt s vars (t :: ts) =
    case resolveUnderOpt s vars t of
      Nothing => case resolveTermsOpt s vars ts of
        Nothing => Nothing
        Just ts' => Just (t :: ts')
      Just t' => Just (t' :: fromMaybe ts (resolveTermsOpt s vars ts))

  resolveUnderOpt : {0 inner : Scope} -> SizeOf inner -> (vars : Scope) ->
                    Term (inner ++ vars) -> Maybe (Term (inner ++ vars))
  resolveUnderOpt s vars (Ref fc Bound name)
      = case isVar name vars of
             Just (MkVar {varIdx} prf) => Just (Local fc (Just False) (size s + varIdx) (weakenIsVar s prf))
             Nothing => Nothing
  resolveUnderOpt s vars (Meta fc n i xs) =
    case resolveTermsOpt s vars xs of
      Nothing => Nothing
      Just xs' => Just (Meta fc n i xs')
  resolveUnderOpt s vars (Bind fc x b scope) =
    case resolveBinderOpt s vars b of
      Nothing => case resolveUnderOpt (suc s) vars scope of
        Nothing => Nothing
        Just scope' => Just (Bind fc x b scope')
      Just b' => Just (Bind fc x b' (fromMaybe scope (resolveUnderOpt (suc s) vars scope)))
  resolveUnderOpt s vars (App fc fn arg) =
    case resolveUnderOpt s vars fn of
      Nothing => case resolveUnderOpt s vars arg of
        Nothing => Nothing
        Just arg' => Just (App fc fn arg')
      Just fn' => Just (App fc fn' (fromMaybe arg (resolveUnderOpt s vars arg)))
  resolveUnderOpt s vars (As fc u as pat) =
    case resolveUnderOpt s vars as of
      Nothing => case resolveUnderOpt s vars pat of
        Nothing => Nothing
        Just pat' => Just (As fc u as pat')
      Just as' => Just (As fc u as' (fromMaybe pat (resolveUnderOpt s vars pat)))
  resolveUnderOpt s vars (TDelayed fc x y) =
    case resolveUnderOpt s vars y of
      Nothing => Nothing
      Just y' => Just (TDelayed fc x y')
  resolveUnderOpt s vars (TDelay fc x t y) =
    case resolveUnderOpt s vars t of
      Nothing => case resolveUnderOpt s vars y of
        Nothing => Nothing
        Just y' => Just (TDelay fc x t y')
      Just t' => Just (TDelay fc x t' (fromMaybe y (resolveUnderOpt s vars y)))
  resolveUnderOpt s vars (TForce fc r x) =
    case resolveUnderOpt s vars x of
      Nothing => Nothing
      Just x' => Just (TForce fc r x')
  resolveUnderOpt _ _ _ = Nothing

||| A term with each bound reference to a name of its scope replaced by
||| that name's local. Closed terms have no scope names to resolve, so
||| short-circuit in O(1).
export
resolveNames : (vars : Scope) -> Term vars -> Term vars
resolveNames [] tm = tm
resolveNames vars tm = fromMaybe tm (resolveUnderOpt zero vars tm)

------------------------------------------------------------------------
-- Showing

export
withPiInfo : Show t => PiInfo t -> String -> String
withPiInfo Explicit tm = "(" ++ tm ++ ")"
withPiInfo Implicit tm = "{" ++ tm ++ "}"
withPiInfo AutoImplicit tm = "{auto " ++ tm ++ "}"
withPiInfo (DefImplicit t) tm = "{default " ++ show t ++ " " ++ tm ++ "}"

-- A term is shown as an application of its head to its arguments; each
-- kind of node that holds terms is shown by a function of its own, so that
-- every recursive call is on a part of its argument.
mutual
  showPiInfo : {vars : _} -> PiInfo (Term vars) -> String -> String
  showPiInfo Explicit tm = "(" ++ tm ++ ")"
  showPiInfo Implicit tm = "{" ++ tm ++ "}"
  showPiInfo AutoImplicit tm = "{auto " ++ tm ++ "}"
  showPiInfo (DefImplicit t) tm = "{default " ++ showTerm t ++ " " ++ tm ++ "}"

  showTerms : {vars : _} -> List (Term vars) -> List String
  showTerms [] = []
  showTerms (t :: ts) = showTerm t :: showTerms ts

  -- An application but its last argument: its head and the arguments
  -- before, separated by spaces.
  showSpine : {vars : _} -> Term vars -> String
  showSpine (App _ f a) = showSpine f ++ " " ++ showTerm a
  showSpine t = showTerm t

  export
  showTerm : {vars : _} -> Term vars -> String
  showTerm (App _ f a) = "(" ++ showSpine f ++ " " ++ showTerm a ++ ")"
  showTerm (Local _ c idx p) = show (nameAt p) ++ "[" ++ show idx ++ "]"
  showTerm (Ref _ _ n) = show n
  showTerm (Meta _ n _ args)
      = "?" ++ show n ++ "_" ++ "[" ++ concat (intersperse ", " (showTerms args)) ++ "]"
  showTerm (Bind _ x (Lam _ c info ty) sc)
      = "\\" ++ showPiInfo info (showCount c ++ show x ++ " : " ++ showTerm ty) ++
        " => " ++ showTerm sc
  showTerm (Bind _ x (Let _ c val ty) sc)
      = "let " ++ showCount c ++ show x ++ " : " ++ showTerm ty ++
        " = " ++ showTerm val ++ " in " ++ showTerm sc
  showTerm (Bind _ x (Pi _ c info ty) sc)
      = showPiInfo info (showCount c ++ show x ++ " : " ++ showTerm ty) ++
        " -> " ++ showTerm sc
  showTerm (Bind _ x (PVar _ c info ty) sc)
      = showPiInfo info ("pat " ++ showCount c ++ show x ++ " : " ++ showTerm ty) ++
        " => " ++ showTerm sc
  showTerm (Bind _ x (PLet _ c val ty) sc)
      = "plet " ++ showCount c ++ show x ++ " : " ++ showTerm ty ++
        " = " ++ showTerm val ++ " in " ++ showTerm sc
  showTerm (Bind _ x (PVTy _ c ty) sc)
      = "pty " ++ showCount c ++ show x ++ " : " ++ showTerm ty ++
        " => " ++ showTerm sc
  showTerm (As _ _ n tm) = showTerm n ++ "@" ++ showTerm tm
  showTerm (TDelayed _ _ tm) = "%Delayed " ++ showTerm tm
  showTerm (TDelay _ _ _ tm) = "%Delay " ++ showTerm tm
  showTerm (TForce _ _ tm) = "%Force " ++ showTerm tm
  showTerm (PrimVal _ c) = show c
  showTerm (Erased _ (Dotted t)) = ".(" ++ showTerm t ++ ")"
  showTerm (Erased {}) = "[__]"
  showTerm (TType _ u) = "Type"

export
{vars : _} -> Show (Term vars) where
  show = showTerm
