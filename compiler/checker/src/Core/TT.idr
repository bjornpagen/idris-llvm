-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.TT

import public Core.FC
import public Core.Name
import public Core.Name.Scoped

import Data.Maybe
import Data.Nat

import Libraries.Data.NameMap
import Libraries.Text.PrettyPrint.Prettyprinter
import Libraries.Text.PrettyPrint.Prettyprinter.Util

import Libraries.Data.List.SizeOf
import Libraries.Data.SnocList.SizeOf

import public Algebra

import public Core.TT.Binder
import public Core.TT.Primitive
import public Core.TT.Subst
import public Core.TT.Term
import public Core.TT.Term.Subst
import public Core.TT.Var

%default total

public export
record KindedName where
  constructor MkKindedName
  nameKind : Maybe NameType
  fullName : Name -- fully qualified name
  rawName  : Name

%name KindedName kn

export
Show KindedName where show = show . rawName

export
[Raw] Show KindedName where
  showPrec d (MkKindedName nm fn rn) =
    showCon d "MkKindedName" $ showArg nm ++ showArg @{Raw} fn ++ showArg @{Raw} rn

public export
data Visibility = Private | Export | Public
%name Visibility vis

export
Show Visibility where
  show Private = "private"
  show Export = "export"
  show Public = "public export"

export
Pretty Void Visibility where
  pretty = pretty . show

export
Eq Visibility where
  Private == Private = True
  Export == Export = True
  Public == Public = True
  _ == _ = False

export
Ord Visibility where
  compare Private Export = LT
  compare Private Public = LT
  compare Export Public = LT

  compare Private Private = EQ
  compare Export Export = EQ
  compare Public Public = EQ

  compare Export Private = GT
  compare Public Private = GT
  compare Public Export = GT

public export
data DataOpt : Type where
     SearchBy : List1 Name -> DataOpt -- determining arguments
     NoHints : DataOpt -- Don't generate search hints for constructors
     UniqueSearch : DataOpt -- auto implicit search must check result is unique
     External : DataOpt -- implemented externally
     NoNewtype : DataOpt -- don't apply newtype optimisation
%name DataOpt dopt

export
Eq DataOpt where
  (==) (SearchBy xs) (SearchBy ys) = xs == ys
  (==) NoHints NoHints = True
  (==) UniqueSearch UniqueSearch = True
  (==) External External = True
  (==) NoNewtype NoNewtype = True
  (==) _ _ = False

public export
data Fixity = InfixL | InfixR | Infix | Prefix

export
Show Fixity where
  show InfixL = "infixl"
  show InfixR = "infixr"
  show Infix  = "infix"
  show Prefix = "prefix"

export
Interpolation Fixity where
  interpolate = show

export
Eq Fixity where
  InfixL == InfixL = True
  InfixR == InfixR = True
  Infix == Infix = True
  Prefix == Prefix = True
  _ == _ = False


public export
data BindingModifier = NotBinding | Autobind | Typebind

export
Eq BindingModifier where
  NotBinding == NotBinding = True
  Autobind == Autobind = True
  Typebind == Typebind = True
  _ == _ = False

export
Show BindingModifier where
  show NotBinding = "regular"
  show Typebind = "typebind"
  show Autobind = "autobind"

export
Interpolation BindingModifier where
  interpolate = show

-- A record to hold all the information about a fixity
public export
record FixityInfo where
  constructor MkFixityInfo
  fc : FC
  vis : Visibility
  bindingInfo : BindingModifier
  fix : Fixity
  precedence : Nat

export
Show FixityInfo where
  show fx = "fc: \{show fx.fc}, visibility: \{show fx.vis}, binding: \{show fx.bindingInfo}, fixity: \{show fx.fix}, precedence: \{show fx.precedence}"


export
Eq FixityInfo where
  x == y = x.fc == y.fc
        && x.vis == y.vis
        && x.bindingInfo == y.bindingInfo
        && x.fix == y.fix
        && x.precedence == y.precedence

||| Whenever we read an operator from the parser, we don't know if it's a backticked expression with no fixity
||| declaration, or if it has a fixity declaration. If it does not have a declaration, we represent this state
||| with `UndeclaredFixity`.
||| Note that a backticked expression can have a fixity declaration, in which case it is represented with
||| `DeclaredFixity`.
public export
data FixityDeclarationInfo = UndeclaredFixity | DeclaredFixity FixityInfo

-- Left-hand-side information for operators, carries autobind information
-- an operator can either be
-- - not autobind, a regular operator
-- - binding types, such that `(nm : ty) =@ fn nm` desugars into `(=@) ty (\(nm : ty) => fn nm)`
-- - binding expressing with an inferred type such that
--   `(nm := exp) =@ fn nm` desugars into `(=@) exp (\(nm : ?) => fn nm)`
-- - binding both types and expression such that
--   `(nm : ty := exp) =@ fn nm` desugars into `(=@) exp (\(nm : ty) => fn nm)`
public export
data OperatorLHSInfo : Type -> Type where
  -- Traditional operator wihtout binding, carries the lhs
  NoBinder : (lhs : tm) -> OperatorLHSInfo tm
  -- (nm : ty) =@ fn x
  BindType : (name : tm) -> (ty : tm) -> OperatorLHSInfo tm
  -- (nm := exp) =@ fn nm
  BindExpr : (name : tm) -> (expr : tm) -> OperatorLHSInfo tm
  -- (nm : ty := exp) =@ fn nm
  BindExplicitType : (name : tm) ->  (type, expr : tm) -> OperatorLHSInfo tm

export
Show (OperatorLHSInfo tm) where
  show (NoBinder lhs)                    = "regular"
  show (BindType name ty)                = "type-binding (typebind)"
  show (BindExpr name expr)              = "automatically-binding (autobind)"
  show (BindExplicitType name type expr) = "automatically-binding (autobind)"

%name OperatorLHSInfo opInfo

export
Functor OperatorLHSInfo where
  map f (NoBinder lhs) = NoBinder $ f lhs
  map f (BindType nm lhs) = BindType (f nm) (f lhs)
  map f (BindExpr nm lhs) = BindExpr (f nm) (f lhs)
  map f (BindExplicitType nm ty lhs) = BindExplicitType (f nm) (f ty) (f lhs)

export
(.getLhs) : OperatorLHSInfo tm -> tm
(.getLhs) (NoBinder lhs) = lhs
(.getLhs) (BindExpr _ lhs) = lhs
(.getLhs) (BindType _ lhs) = lhs
(.getLhs) (BindExplicitType _ _ lhs) = lhs

export
(.getBoundPat) : OperatorLHSInfo tm -> Maybe tm
(.getBoundPat) (NoBinder lhs) = Nothing
(.getBoundPat) (BindType name ty) = Just name
(.getBoundPat) (BindExpr name expr) = Just name
(.getBoundPat) (BindExplicitType name type expr) = Just name

export
(.getBinder) : OperatorLHSInfo tm -> BindingModifier
(.getBinder) (NoBinder lhs) = NotBinding
(.getBinder) (BindType name ty) = Typebind
(.getBinder) (BindExpr name expr) = Autobind
(.getBinder) (BindExplicitType name type expr) = Autobind

public export
data TotalReq = Total | CoveringOnly | PartialOK
%name TotalReq treq

export
Eq TotalReq where
    (==) Total Total = True
    (==) CoveringOnly CoveringOnly = True
    (==) PartialOK PartialOK = True
    (==) _ _ = False

||| Bigger means more requirements
||| So if a definition was checked at b, it can be accepted at a <= b.
export
Ord TotalReq where
  PartialOK <= _ = True
  _ <= Total = True
  a <= b = a == b

  a < b = a <= b && a /= b

export
Show TotalReq where
    show Total = "total"
    show CoveringOnly = "covering"
    show PartialOK = "partial"


public export
data PartialReason
       = NotStrictlyPositive
       | BadCall (List Name)
       -- sequence of mutually-recursive function calls leading to a non-terminating function
       | BadPath (List (FC, Name)) Name
       | RecPath (List (FC, Name))

export
Show PartialReason where
  show NotStrictlyPositive = "not strictly positive"
  show (BadCall [n])
      = "possibly not terminating due to call to " ++ show n
  show (BadCall ns)
      = "possibly not terminating due to calls to " ++ showSep ", " (map show ns)
  show (BadPath [_] n)
      = "possibly not terminating due to call to " ++ show n
  show (BadPath init n)
      = "possibly not terminating due to function " ++ show n ++ " being reachable via " ++ showSep " -> " (map show init)
  show (RecPath loop)
      = "possibly not terminating due to recursive path " ++ showSep " -> " (map (show . snd) loop)

export
Pretty Void PartialReason where
  pretty NotStrictlyPositive = reflow "not strictly positive"
  pretty (BadCall [n])
    = reflow "possibly not terminating due to call to" <++> pretty n
  pretty (BadCall ns)
    = reflow "possibly not terminating due to calls to" <++> concatWith (surround (comma <+> space)) (pretty <$> ns)
  pretty (BadPath [_] n)
    = reflow "possibly not terminating due to call to" <++> pretty n
  pretty (BadPath init n)
    = reflow "possibly not terminating due to function" <++> pretty n
      <++> reflow "being reachable via"
      <++> concatWith (surround (pretty " -> ")) (pretty <$> map snd init)
  pretty (RecPath loop)
    = reflow "possibly not terminating due to recursive path" <++> concatWith (surround (pretty " -> ")) (pretty <$> map snd loop)

public export
data Terminating
       = Unchecked
       | IsTerminating
       | NotTerminating PartialReason

export
Show Terminating where
  show Unchecked = "not yet checked"
  show IsTerminating = "terminating"
  show (NotTerminating p) = show p

export
Pretty Void Terminating where
  pretty (NotTerminating p) = pretty p
  pretty t = reflow (show t)

public export
data Covering
       = IsCovering
       | MissingCases (List ClosedTerm)
       | NonCoveringCall (List Name)

export
Show Covering where
  show IsCovering = "covering"
  show (MissingCases c) = "not covering all cases"
  show (NonCoveringCall [f])
     = "not covering due to call to function " ++ show f
  show (NonCoveringCall cs)
     = "not covering due to calls to functions " ++ showSep ", " (map show cs)

export
Pretty Void Covering where
  pretty IsCovering = pretty "covering"
  pretty (MissingCases c) = reflow "not covering all cases"
  pretty (NonCoveringCall [f])
     = reflow "not covering due to call to function" <++> pretty f
  pretty (NonCoveringCall cs)
     = reflow "not covering due to calls to functions" <++> concatWith (surround (comma <+> space)) (pretty <$> cs)

-- Totality status of a definition. We separate termination checking from
-- coverage checking.
public export
record Totality where
     constructor MkTotality
     isTerminating : Terminating
     isCovering : Covering

export
Show Totality where
  show (MkTotality IsTerminating IsCovering) = "total"
  show (MkTotality IsTerminating c) = show c
  show (MkTotality t IsCovering) = show t
  show (MkTotality t c) = show c ++ "; " ++ show t

export
Pretty Void Totality where
  pretty (MkTotality IsTerminating IsCovering) = pretty "total"
  pretty (MkTotality IsTerminating c) = pretty c
  pretty (MkTotality t IsCovering) = pretty t
  pretty (MkTotality t c) = pretty c <+> semi <++> pretty t

export
unchecked : Totality
unchecked = MkTotality Unchecked IsCovering

export
notCovering : Totality
notCovering = MkTotality Unchecked (MissingCases [])

namespace Bounds
  public export
  data Bounds : Scoped where
       None : Bounds Scope.empty
       Add : (x : Name) -> Name -> Bounds xs -> Bounds (x :: xs)

  export
  sizeOf : Bounds xs -> SizeOf xs
  sizeOf None        = zero
  sizeOf (Add _ _ b) = suc (sizeOf b)

addVars : SizeOf outer -> Bounds bound ->
          NVar name (outer ++ vars) ->
          NVar name (outer ++ (bound ++ vars))
addVars p = insertNVarNames p . sizeOf

-- The variable a name stands for: the first bound that replaces it, past
-- `outer` and the bounds `done` before it.
resolveRef : SizeOf outer ->
             SizeOf done ->
             Bounds bound -> FC -> Name ->
             Maybe (Var (outer ++ (done <>> (bound ++ vars))))
resolveRef _ _ None _ _ = Nothing
resolveRef {vars} p q (Add new old bs) fc n
    = if n == old
         then Just (weakenNs p (mkVarChiply q))
         else resolveRef {vars} p (q :< new) bs fc n

||| A name that resolves to a variable is the local at it; one that
||| resolves to none stays as it was.
resolvedOr : Lazy (Term vars) -> FC -> Maybe (Var vars) -> Term vars
resolvedOr t fc Nothing = t
resolvedOr t fc (Just (MkVar p)) = Local fc Nothing _ p

-- Each kind of node that holds terms is traversed by a function of its
-- own, so that every recursive call is on a part of its argument.
mutual
  mkLocalsPi : SizeOf outer -> Bounds bound ->
               PiInfo (Term (outer ++ vars)) -> PiInfo (Term (outer ++ (bound ++ vars)))
  mkLocalsPi outer bs Implicit = Implicit
  mkLocalsPi outer bs Explicit = Explicit
  mkLocalsPi outer bs AutoImplicit = AutoImplicit
  mkLocalsPi outer bs (DefImplicit t) = DefImplicit (mkLocals outer bs t)

  mkLocalsBinder : SizeOf outer -> Bounds bound ->
                   Binder (Term (outer ++ vars)) -> Binder (Term (outer ++ (bound ++ vars)))
  mkLocalsBinder outer bs (Lam fc c p ty)
      = Lam fc c (mkLocalsPi outer bs p) (mkLocals outer bs ty)
  mkLocalsBinder outer bs (Let fc c val ty)
      = Let fc c (mkLocals outer bs val) (mkLocals outer bs ty)
  mkLocalsBinder outer bs (Pi fc c p ty)
      = Pi fc c (mkLocalsPi outer bs p) (mkLocals outer bs ty)
  mkLocalsBinder outer bs (PVar fc c p ty)
      = PVar fc c (mkLocalsPi outer bs p) (mkLocals outer bs ty)
  mkLocalsBinder outer bs (PLet fc c val ty)
      = PLet fc c (mkLocals outer bs val) (mkLocals outer bs ty)
  mkLocalsBinder outer bs (PVTy fc c ty) = PVTy fc c (mkLocals outer bs ty)

  mkLocalsTerms : SizeOf outer -> Bounds bound ->
                  List (Term (outer ++ vars)) -> List (Term (outer ++ (bound ++ vars)))
  mkLocalsTerms outer bs [] = []
  mkLocalsTerms outer bs (t :: ts) = mkLocals outer bs t :: mkLocalsTerms outer bs ts

  mkLocals : SizeOf outer -> Bounds bound ->
             Term (outer ++ vars) -> Term (outer ++ (bound ++ vars))
  mkLocals outer bs (Local fc r idx p)
      = localAt fc r (addVars outer bs (MkNVar p))
  mkLocals outer bs (Ref fc Bound name)
      = resolvedOr (Ref fc Bound name) fc (resolveRef outer [<] bs fc name)
  mkLocals outer bs (Ref fc nt name)
      = Ref fc nt name
  mkLocals outer bs (Meta fc name y xs)
      = resolvedOr (Meta fc name y (mkLocalsTerms outer bs xs)) fc (resolveRef outer [<] bs fc name)
  mkLocals outer bs (Bind fc x b scope)
      = Bind fc x (mkLocalsBinder outer bs b)
             (mkLocals (suc outer) bs scope)
  mkLocals outer bs (App fc fn arg)
      = App fc (mkLocals outer bs fn) (mkLocals outer bs arg)
  mkLocals outer bs (As fc s as tm)
      = As fc s (mkLocals outer bs as) (mkLocals outer bs tm)
  mkLocals outer bs (TDelayed fc x y)
      = TDelayed fc x (mkLocals outer bs y)
  mkLocals outer bs (TDelay fc x t y)
      = TDelay fc x (mkLocals outer bs t) (mkLocals outer bs y)
  mkLocals outer bs (TForce fc r x)
      = TForce fc r (mkLocals outer bs x)
  mkLocals outer bs (PrimVal fc c) = PrimVal fc c
  mkLocals outer bs (Erased fc Impossible) = Erased fc Impossible
  mkLocals outer bs (Erased fc Placeholder) = Erased fc Placeholder
  mkLocals outer bs (Erased fc (Dotted t)) = Erased fc (Dotted (mkLocals outer bs t))
  mkLocals outer bs (TType fc u) = TType fc u

export
refsToLocals : Bounds bound -> Term vars -> Term (bound ++ vars)
refsToLocals None y = y
refsToLocals bs y = mkLocals zero bs y

-- Replace any reference to 'x' with a locally bound name 'new'
export
refToLocal : (x : Name) -> (new : Name) -> Term vars -> Term (new :: vars)
refToLocal x new tm = refsToLocals (Add new x None) tm

-- Replace an explicit name with a term via `mapTermOpt`, weakening `new`
-- only at actual `Ref` hits and sharing unchanged subtrees.
-- ASSUMPTION: When we substitute under binders, the name has always been
-- resolved to a Local, so no need to check that x isn't shadowing.
export
substName : Name -> Term vars -> Term vars -> Term vars
substName x new tm = fromMaybe tm (mapTermOpt step tm)
  where
    step : {0 outer : Scope} -> SizeOf outer -> Term (outer ++ vars) -> Maybe (Term (outer ++ vars))
    step outer (Ref _ _ name) = if x == name then Just (weakenNs outer new) else Nothing
    step _ _ = Nothing

-- Simultaneously replace any explicit names in `repls` with their mapped terms
-- in a single traversal via `mapTermOpt`.
export
substNames : NameMap (Term vars) -> Term vars -> Term vars
substNames repls tm = if null repls then tm else fromMaybe tm (mapTermOpt step tm)
  where
    step : {0 outer : Scope} -> SizeOf outer -> Term (outer ++ vars) -> Maybe (Term (outer ++ vars))
    step outer (Ref _ _ name) = weakenNs outer <$> lookup name repls
    step _ _ = Nothing

-- The unknowns a term holds, each met with its name and its entry, folded
-- into an accumulator.
mutual
  foldMetasArgs : (Name -> Int -> acc -> acc) -> acc -> List (Term vars) -> acc
  foldMetasArgs f ns [] = ns
  foldMetasArgs f ns (t :: ts) = foldMetasArgs f (foldMetas f ns t) ts

  foldMetasPi : (Name -> Int -> acc -> acc) -> acc -> PiInfo (Term vars) -> acc
  foldMetasPi f ns (DefImplicit t) = foldMetas f ns t
  foldMetasPi f ns _ = ns

  foldMetasBinder : (Name -> Int -> acc -> acc) -> acc -> Binder (Term vars) -> acc
  foldMetasBinder f ns (Lam _ _ p ty) = foldMetas f (foldMetasPi f ns p) ty
  foldMetasBinder f ns (Let _ _ val ty) = foldMetas f (foldMetas f ns val) ty
  foldMetasBinder f ns (Pi _ _ p ty) = foldMetas f (foldMetasPi f ns p) ty
  foldMetasBinder f ns (PVar _ _ p ty) = foldMetas f (foldMetasPi f ns p) ty
  foldMetasBinder f ns (PLet _ _ val ty) = foldMetas f (foldMetas f ns val) ty
  foldMetasBinder f ns (PVTy _ _ ty) = foldMetas f ns ty

  export
  foldMetas : (Name -> Int -> acc -> acc) -> acc -> Term vars -> acc
  foldMetas f ns (Local fc x idx y) = ns
  foldMetas f ns (Ref fc x name) = ns
  foldMetas f ns (Meta fc n i xs) = foldMetasArgs f (f n i ns) xs
  foldMetas f ns (Bind fc x b scope) = foldMetas f (foldMetasBinder f ns b) scope
  foldMetas f ns (App fc fn arg)
      = foldMetas f (foldMetas f ns fn) arg
  foldMetas f ns (As fc s as tm) = foldMetas f (foldMetas f ns as) tm
  foldMetas f ns (TDelayed fc x y) = foldMetas f ns y
  foldMetas f ns (TDelay fc x t y)
      = foldMetas f (foldMetas f ns t) y
  foldMetas f ns (TForce fc r x) = foldMetas f ns x
  foldMetas f ns (PrimVal fc c) = ns
  foldMetas f ns (Erased fc (Dotted t)) = foldMetas f ns t
  foldMetas f ns (Erased fc _) = ns
  foldMetas f ns (TType fc u) = ns

||| The unknowns a term holds, added to a map by their names.
export
addMetas : NameMap Bool -> Term vars -> NameMap Bool
addMetas = foldMetas (\n, _, ns => insert n False ns)

-- Get the metavariable names in a term
export
getMetas : Term vars -> NameMap Bool
getMetas tm = addMetas empty tm

||| Case metadata participates in admission and proof closure, but matching
||| a constructor does not call it. A leaf can name the same definition both
||| inside and outside assert_total. Neither occurrence cancels the other.
public export
data RefUse = PatternOnly | LeafUse | AssertedUse | BothUses

export
Eq RefUse where
  PatternOnly == PatternOnly = True
  LeafUse == LeafUse = True
  AssertedUse == AssertedUse = True
  BothUses == BothUses = True
  _ == _ = False

export
mergeUse : RefUse -> RefUse -> RefUse
mergeUse PatternOnly x = x
mergeUse x PatternOnly = x
mergeUse x y = if x == y then x else BothUses

export
usesAssertion : RefUse -> Bool
usesAssertion AssertedUse = True
usesAssertion BothUses = True
usesAssertion _ = False

mutual
  addRefsArgs : RefUse -> (aTotal : Name) ->
                NameMap RefUse -> List (Term vars) -> NameMap RefUse
  addRefsArgs ua at ns [] = ns
  addRefsArgs ua at ns (t :: ts) = addRefsArgs ua at (addRefs ua at ns t) ts

  addRefsPi : RefUse -> (aTotal : Name) ->
              NameMap RefUse -> PiInfo (Term vars) -> NameMap RefUse
  addRefsPi ua at ns (DefImplicit d) = addRefs ua at ns d
  addRefsPi _ _ ns _ = ns

  addRefsBinder : RefUse -> (aTotal : Name) ->
                  NameMap RefUse -> Binder (Term vars) -> NameMap RefUse
  addRefsBinder ua at ns (Let _ _ val ty) = addRefs ua at (addRefs ua at ns val) ty
  addRefsBinder ua at ns (Lam _ _ p ty) = addRefs ua at (addRefsPi ua at ns p) ty
  addRefsBinder ua at ns (Pi _ _ p ty) = addRefs ua at (addRefsPi ua at ns p) ty
  addRefsBinder ua at ns (PVar _ _ p ty) = addRefs ua at (addRefsPi ua at ns p) ty
  addRefsBinder ua at ns (PLet _ _ val ty) = addRefs ua at (addRefs ua at ns val) ty
  addRefsBinder ua at ns (PVTy _ _ ty) = addRefs ua at ns ty

  export
  addRefs : RefUse -> (aTotal : Name) ->
            NameMap RefUse -> Term vars -> NameMap RefUse
  addRefs ua at ns (Local fc x idx y) = ns
  addRefs ua at ns (Ref fc x name) = insertWith mergeUse name ua ns
  addRefs ua at ns (Meta fc n i xs) = addRefsArgs ua at (insertWith mergeUse n ua ns) xs
  addRefs ua at ns (Bind fc x b scope) = addRefs ua at (addRefsBinder ua at ns b) scope
  addRefs ua at ns (App _ (App _ fn@(Ref _ _ name) x) y)
      = if name == at
           then addRefs AssertedUse at (addRefs ua at (insertWith mergeUse name AssertedUse ns) x) y
           else addRefs ua at (addRefs ua at (addRefs ua at ns fn) x) y
  addRefs ua at ns (App fc fn arg)
      = addRefs ua at (addRefs ua at ns fn) arg
  addRefs ua at ns (As fc s as tm) = addRefs ua at (addRefs ua at ns as) tm
  addRefs ua at ns (TDelayed fc x y) = addRefs ua at ns y
  addRefs ua at ns (TDelay fc x t y)
      = addRefs ua at (addRefs ua at ns t) y
  addRefs ua at ns (TForce fc r x) = addRefs ua at ns x
  addRefs ua at ns (PrimVal fc c) = ns
  addRefs ua at ns (Erased fc (Dotted t)) = addRefs ua at ns t
  addRefs ua at ns (Erased fc _) = ns
  addRefs ua at ns (TType fc u) = ns

export
getRefs : (aTotal : Name) -> Term vars -> NameMap RefUse
getRefs at tm = addRefs LeafUse at empty tm
