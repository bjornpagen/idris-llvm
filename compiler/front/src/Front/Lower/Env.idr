-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scope-indexed lexical environment, capture remapping, and runtime abstraction.
module Front.Lower.Env

import Algebra
import Core.Context
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import public Front.Lower.Unify
import Libraries.Data.List.SizeOf
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Types

%default total

||| Lexical binding separating runtime UOp SSA values from compile-time terms.
public export
data LocalVal : Type where
  VRuntime   : UOpId -> Ty -> LocalVal
  VStatic    : ClosedTerm -> LocalVal
  VStaticCap : ClosedTerm -> List (UOpId, Ty) -> LocalVal
  VRefined   : UOpId -> Ty -> ClosedTerm -> LocalVal
  VErased    : LocalVal

public export
rtValOf : LocalVal -> Maybe (UOpId, Ty)
rtValOf (VRuntime u t) = Just (u, t)
rtValOf (VRefined u t _) = Just (u, t)
rtValOf _                = Nothing

-- Inspect the residual head before closing its scope. A function
-- supplies no constructor index. A constructor needs one simultaneous
-- substitution, regardless of the number of captured arguments.
public export
residualData : ClosedTerm -> List a -> ClosedTerm
residualData = view zero []
  where
    view : {0 vs : Scope} -> SizeOf vs -> SubstEnv vs [] -> Term vs -> List a -> ClosedTerm
    view sz env (Bind _ _ (Lam {}) sc) (_ :: xs) =
      view (suc sz) (Erased EmptyFC Placeholder :: env) sc xs
    view sz env tm [] = case getFn tm of
      Ref _ (DataCon {}) _ => substs sz env (Core.Name.Scoped.embed tm)
      _ => Erased EmptyFC Placeholder
    view _ _ _ _ = Erased EmptyFC Placeholder

-- A formed value retains its source through a pattern match, even if
-- closed. Empty storage permits type substitution without converting
-- any field that may still have to run when applied.
public export
staticValTerm : LocalVal -> ClosedTerm
staticValTerm (VStatic tm)      = tm
staticValTerm (VStaticCap tm []) = tm
staticValTerm (VStaticCap tm caps) = residualData tm caps
staticValTerm (VRefined _ _ tm) = tm
staticValTerm _                 = Erased EmptyFC Placeholder

total
0 closedField : (source : ClosedTerm) -> staticValTerm (VStaticCap source []) = source
closedField _ = Refl

||| Length- and scope-indexed lexical environment matching `Term vars`.
public export
data LocalEnv : Scope -> Type where
  LNil  : LocalEnv []
  LCons : LocalVal -> LocalEnv vars -> LocalEnv (x :: vars)
  LIndex : Var vars -> LocalEnv vars -> LocalEnv (x :: vars)
  LTerm : ClosedTerm -> LocalVal -> LocalEnv vars -> LocalEnv (x :: vars)
  LWitness : List (ClosedTerm, ClosedTerm) -> LocalEnv vars -> LocalEnv vars

public export
lookupLocal : (idx : Nat) -> LocalEnv vars -> (0 p : IsVar nm idx vars) -> LocalVal
lookupLocal k     (LWitness _ vs) p       = lookupLocal k vs p
lookupLocal Z     (LCons v _)     First     = v
lookupLocal (S k) (LCons _ vs)    (Later p) = lookupLocal k vs p
lookupLocal Z     (LIndex x vs)   First     = lookupLocal x.varIdx vs x.varPrf
lookupLocal (S k) (LIndex _ vs)   (Later p) = lookupLocal k vs p
lookupLocal Z     (LTerm _ v _)   First     = v
lookupLocal (S k) (LTerm _ _ vs)  (Later p) = lookupLocal k vs p

isTermSlot : (idx : Nat) -> LocalEnv vars -> (0 p : IsVar nm idx vars) -> Bool
isTermSlot k     (LWitness _ vs) p         = isTermSlot k vs p
isTermSlot Z     (LTerm _ _ _)   First     = True
isTermSlot Z     (LIndex x vs)   First     = isTermSlot x.varIdx vs x.varPrf
isTermSlot Z     (LCons _ _)     First     = False
isTermSlot (S k) (LCons _ vs)    (Later p) = isTermSlot k vs p
isTermSlot (S k) (LIndex _ vs)   (Later p) = isTermSlot k vs p
isTermSlot (S k) (LTerm _ _ vs)  (Later p) = isTermSlot k vs p

-- An erased pattern index can be identical to an outer index. Keep the
-- link until another constructor supplies its actual stored field.
indexSlot : Var vs -> LocalEnv vs -> LocalEnv (x :: vs)
indexSlot ref rest =
  case lookupLocal ref.varIdx rest ref.varPrf of
    VErased => LIndex ref rest
    val => if isTermSlot ref.varIdx rest ref.varPrf
             then LTerm (Ref EmptyFC Bound (MN (known Kx) (cast ref.varIdx))) val rest
             else LCons val rest

atSlot : Nat -> LocalEnv vs -> Maybe (Var vs)
atSlot _ LNil = Nothing
atSlot Z (LCons _ _) = Just Var.first
atSlot Z (LIndex ref _) = Just (Var.later ref)
atSlot Z (LTerm _ _ _) = Just Var.first
atSlot (S i) (LCons _ rest) = Var.later <$> atSlot i rest
atSlot (S i) (LIndex _ rest) = Var.later <$> atSlot i rest
atSlot (S i) (LTerm _ _ rest) = Var.later <$> atSlot i rest
atSlot i (LWitness _ rest) = atSlot i rest

shiftBoundRefs : Nat -> ClosedTerm -> ClosedTerm
shiftBoundRefs d t@(Ref fc Bound (MN nm k)) =
  if k >= 0 then Ref fc Bound (MN nm (k + cast d)) else t
shiftBoundRefs d (App fc f a) = App fc (shiftBoundRefs d f) (shiftBoundRefs d a)
shiftBoundRefs d (As fc u a p) = As fc u (shiftBoundRefs d a) (shiftBoundRefs d p)
shiftBoundRefs d (Erased fc (Dotted p)) = Erased fc (Dotted (shiftBoundRefs d p))
shiftBoundRefs d (TDelayed fc r t) = TDelayed fc r (shiftBoundRefs d t)
shiftBoundRefs _ t = t

export
linkIndex : Nat -> Nat -> LocalEnv vs -> LocalEnv vs
linkIndex Z offset env@(LCons VErased rest) = maybe env (\ref => indexSlot ref rest) (atSlot offset rest)
linkIndex Z offset env@(LCons val@(VStatic _) rest) =
  case atSlot offset rest of
    Just ref => if isTermSlot ref.varIdx rest ref.varPrf
                  then LTerm (Ref EmptyFC Bound (MN (known Kx) (cast ref.varIdx))) val rest
                  else env
    Nothing => env
linkIndex (S i) offset (LCons v rest) = LCons v (linkIndex i offset rest)
linkIndex (S i) offset (LIndex v rest) = LIndex v (linkIndex i offset rest)
linkIndex (S i) offset (LTerm t v rest) = LTerm t v (linkIndex i offset rest)
linkIndex i offset (LWitness eqs rest) = LWitness eqs (linkIndex i offset rest)
linkIndex _ _ env = env

export
linkTerm : Nat -> Nat -> ClosedTerm -> LocalEnv vs -> LocalEnv vs
linkTerm Z shift tm (LCons val rest) = LTerm (shiftBoundRefs shift tm) val rest
linkTerm (S i) shift tm (LCons v rest) = LCons v (linkTerm i shift tm rest)
linkTerm (S i) shift tm (LIndex v rest) = LIndex v (linkTerm i shift tm rest)
linkTerm (S i) shift tm (LTerm t v rest) = LTerm t v (linkTerm i shift tm rest)
linkTerm i shift tm (LWitness eqs rest) = LWitness eqs (linkTerm i shift tm rest)
linkTerm _ _ _ env = env

export
addEqWitnesses : List (ClosedTerm, ClosedTerm) -> LocalEnv vs -> LocalEnv vs
addEqWitnesses [] env = env
addEqWitnesses eqs env = LWitness eqs env

public export
hasEqWitnesses : LocalEnv vars -> Bool
hasEqWitnesses LNil = False
hasEqWitnesses (LCons _ vs) = hasEqWitnesses vs
hasEqWitnesses (LIndex _ vs) = hasEqWitnesses vs
hasEqWitnesses (LTerm _ _ vs) = hasEqWitnesses vs
hasEqWitnesses (LWitness _ _) = True

||| Follow any `LIndex` chain from slot `i` to the underlying slot index.
public export
derefIndex : Nat -> LocalEnv vars -> Nat
derefIndex i env = go 0 i env
  where
    go : Nat -> Nat -> LocalEnv vs -> Nat
    go base Z     (LIndex ref vs) = go (S base) ref.varIdx vs
    go base (S k) (LCons _ vs)    = go (S base) k vs
    go base (S k) (LIndex _ vs)   = go (S base) k vs
    go base (S k) (LTerm _ _ vs)  = go (S base) k vs
    go base k     (LWitness _ vs) = go base k vs
    go base k     _               = base + k

||| True when slot `i` can still be refined from erased/static to a runtime value.
public export
canRefineLocal : Nat -> LocalEnv vars -> Bool
canRefineLocal _ LNil = False
canRefineLocal Z (LCons VErased _) = True
canRefineLocal Z (LCons (VStatic _) _) = True
canRefineLocal Z (LCons (VStaticCap _ []) _) = True
canRefineLocal Z (LCons _ _) = False
canRefineLocal Z (LTerm _ VErased _) = True
canRefineLocal Z (LTerm _ (VStatic _) _) = True
canRefineLocal Z (LTerm _ (VStaticCap _ []) _) = True
canRefineLocal Z (LTerm _ _ _) = False
canRefineLocal Z (LIndex ref vs) = canRefineLocal ref.varIdx vs
canRefineLocal (S k) (LCons _ vs) = canRefineLocal k vs
canRefineLocal (S k) (LIndex _ vs) = canRefineLocal k vs
canRefineLocal (S k) (LTerm _ _ vs) = canRefineLocal k vs
canRefineLocal k (LWitness _ vs) = canRefineLocal k vs

public export
envSize : LocalEnv vars -> SizeOf vars
envSize LNil         = zero
envSize (LCons _ vs) = suc (envSize vs)
envSize (LIndex _ vs) = suc (envSize vs)
envSize (LTerm _ _ vs) = suc (envSize vs)
envSize (LWitness _ vs) = envSize vs

||| Single closing operation under a scope embedding: map each lexical slot
||| `(envIdx, val)` to a term in `target` and substitute into `tm`.
public export
closeUnderEnv : {0 vars, target : Scope} ->
                (Nat -> LocalVal -> Term target) ->
                LocalEnv vars -> Term vars -> Term target
closeUnderEnv f lenv tm = substs (envSize lenv) (mkSubst 0 lenv) (Core.Name.Scoped.embed tm)
  where
    mkSubst : Nat -> LocalEnv vs -> SubstEnv vs target
    mkSubst _ LNil         = []
    mkSubst i (LCons v vs) = f i v :: mkSubst (S i) vs
    mkSubst i (LIndex x vs) = f (S i + x.varIdx) VErased :: mkSubst (S i) vs
    mkSubst i (LTerm _ v vs) = f i v :: mkSubst (S i) vs
    mkSubst i (LWitness _ vs) = mkSubst i vs

||| Close a scoped term by replacing every local `i` with `Ref Bound (MN Kx i)`
||| so `normaliseTypeTerm` can reduce open type expressions.
public export
closeWithIndexRefs : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> ClosedTerm
closeWithIndexRefs fc = closeUnderEnv (\i, _ => Ref fc Bound (MN (known Kx) (cast i)))

concreteRefined : ClosedTerm -> Bool
concreteRefined (Ref _ (DataCon _ _) _) = True
concreteRefined (App _ f a) = concreteRefined f && concreteRefined a
concreteRefined (PrimVal _ _) = True
concreteRefined _ = False

lookupClosedSubst : (idx : Nat) -> SubstEnv vs [] -> (0 p : IsVar nm idx vs) -> ClosedTerm
lookupClosedSubst Z     (t :: _)  First     = t
lookupClosedSubst (S k) (_ :: ts) (Later p) = lookupClosedSubst k ts p

substClosedAt : Nat -> SubstEnv vs [] -> ClosedTerm -> ClosedTerm
substClosedAt Z     (t :: _)  _        = t
substClosedAt (S k) (_ :: ts) fallback = substClosedAt k ts fallback
substClosedAt _     []        fallback = fallback

expandBoundRefs : SubstEnv vs [] -> ClosedTerm -> ClosedTerm
expandBoundRefs sub t@(Ref _ Bound (MN _ k)) = if k >= 0 then substClosedAt (cast k) sub t else t
expandBoundRefs sub (App afc f a) = App afc (expandBoundRefs sub f) (expandBoundRefs sub a)
expandBoundRefs sub (As afc u a p) = As afc u (expandBoundRefs sub a) (expandBoundRefs sub p)
expandBoundRefs sub (Erased afc (Dotted p)) = Erased afc (Dotted (expandBoundRefs sub p))
expandBoundRefs sub (TDelayed afc r t) = TDelayed afc r (expandBoundRefs sub t)
expandBoundRefs _ t = t

buildRefinedSubst : FC -> Nat -> LocalEnv vs -> (SubstEnv vs [], List (ClosedTerm, ClosedTerm))
buildRefinedSubst _ _ LNil = ([], [])
buildRefinedSubst fc i (LCons (VRefined _ _ sh) vs) =
  let (rest, eqs) = buildRefinedSubst fc (S i) vs
  in ((if concreteRefined sh then sh else Ref fc Bound (MN (known Kx) (cast i))) :: rest, eqs)
buildRefinedSubst fc i (LCons (VStatic stm) vs) =
  let (rest, eqs) = buildRefinedSubst fc (S i) vs
  in ((if concreteRefined stm then stm else Ref fc Bound (MN (known Kx) (cast i))) :: rest, eqs)
buildRefinedSubst fc i (LCons _ vs) =
  let (rest, eqs) = buildRefinedSubst fc (S i) vs
  in (Ref fc Bound (MN (known Kx) (cast i)) :: rest, eqs)
buildRefinedSubst fc i (LIndex x vs) =
  let (rest, eqs) = buildRefinedSubst fc (S i) vs
  in (lookupClosedSubst x.varIdx rest x.varPrf :: rest, eqs)
buildRefinedSubst fc i (LTerm t v vs) =
  let (rest, eqs) = buildRefinedSubst fc (S i) vs
      tm = case v of
             VRefined _ _ sh => if concreteRefined sh then sh else expandBoundRefs rest t
             VStatic stm     => if concreteRefined stm then stm else expandBoundRefs rest t
             _               => expandBoundRefs rest t
  in (tm :: rest, eqs)
buildRefinedSubst fc i (LWitness eqs vs) =
  let (sub, more) = buildRefinedSubst fc i vs
      expanded = map (\(l, r) => (expandBoundRefs sub l, expandBoundRefs sub r)) eqs
  in (sub, expanded ++ more)

||| Like `closeWithIndexRefs`, but expands concrete constructor refinements
||| (`VRefined _ _ sh` without placeholders), `VStatic` terms, and `LTerm`
||| index expressions so type-level functions scrutinized by matched values
||| (such as `headingAt (l :: renv) Z`) can reduce while keeping outer index
||| references intact.
public export
closeWithRefinedRefs : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> ClosedTerm
closeWithRefinedRefs fc lenv tm =
  substs (envSize lenv) (fst (buildRefinedSubst fc 0 lenv)) (Core.Name.Scoped.embed tm)

||| Expand all recorded erased equality witnesses (`LWitness`) in `lenv` under
||| the current constructor refinements and `LTerm` bindings.
public export
collectEqWitnesses : {0 vars : Scope} -> FC -> LocalEnv vars -> List (ClosedTerm, ClosedTerm)
collectEqWitnesses fc lenv = snd (buildRefinedSubst fc 0 lenv)

||| Close a scoped term by substituting every `VStatic`/`VRefined` binding in `lenv`.
public export
substStaticEnv : {0 vars : Scope} -> LocalEnv vars -> Term vars -> ClosedTerm
substStaticEnv = closeUnderEnv (\_, v => staticValTerm v)

||| Weaken a closed term into the scope of `lenv`.
public export
weakenClosed : {0 vars : Scope} -> LocalEnv vars -> ClosedTerm -> Term vars
weakenClosed lenv tm = replace {p = Term} (appendNilRightNeutral vars) (weakenNs (envSize lenv) tm)

||| Prepend one `LocalVal` per binder in `args`, returning `Nothing` on any arity
||| mismatch rather than silently fabricating `VErased` or dropping excess values.
public export
prependLocalsExact : (args : Scope) -> List LocalVal -> LocalEnv vars ->
                     Maybe (LocalEnv (Scope.addInner vars args))
prependLocalsExact []        []        rest = Just rest
prependLocalsExact (_ :: ns) (v :: vs) rest = LCons v <$> prependLocalsExact ns vs rest
prependLocalsExact _         _         _    = Nothing

||| Prepend genuinely erased bindings for every binder in `args`.
public export
prependErased : (args : Scope) -> LocalEnv vars ->
                LocalEnv (Scope.addInner vars args)
prependErased []        rest = rest
prependErased (_ :: ns) rest = LCons VErased (prependErased ns rest)

public export
collectRuntimeVars : LocalEnv vars -> List (Nat, UOpId, Ty)
collectRuntimeVars = go 0
  where
    go : Nat -> LocalEnv vs -> List (Nat, UOpId, Ty)
    go _ LNil = []
    go i (LCons v rest) =
      maybe (go (S i) rest) (\(u, t) => (i, u, t) :: go (S i) rest) (rtValOf v)
    go i (LIndex _ rest) = go (S i) rest
    go i (LTerm _ v rest) =
      maybe (go (S i) rest) (\(u, t) => (i, u, t) :: go (S i) rest) (rtValOf v)
    go i (LWitness _ rest) = go i rest

collectCaptureSlotsWith : (Nat -> Bool) -> LocalEnv vars -> List (Nat, Nat, UOpId, Ty)
collectCaptureSlotsWith keepIdx = go 0
  where
    tagCaps : Nat -> Nat -> List (UOpId, Ty) -> List (Nat, Nat, UOpId, Ty)
    tagCaps _ _ []             = []
    tagCaps i j ((u, t) :: rs) = (i, j, u, t) :: tagCaps i (S j) rs

    go : Nat -> LocalEnv vs -> List (Nat, Nat, UOpId, Ty)
    go _ LNil = []
    go i (LCons v rest) =
      if not (keepIdx i) then go (S i) rest
      else case v of
        VRuntime u t    => (i, 0, u, t) :: go (S i) rest
        VRefined u t _    => (i, 0, u, t) :: go (S i) rest
        VStaticCap _ caps => tagCaps i 0 caps ++ go (S i) rest
        _                 => go (S i) rest
    go i (LIndex _ rest) = go (S i) rest
    go i (LTerm _ v rest) =
      if not (keepIdx i) then go (S i) rest
      else case v of
        VRuntime u t      => (i, 0, u, t) :: go (S i) rest
        VRefined u t _    => (i, 0, u, t) :: go (S i) rest
        VStaticCap _ caps => tagCaps i 0 caps ++ go (S i) rest
        _                 => go (S i) rest
    go i (LWitness _ rest) = go i rest

||| Collect every capture slot `(envIdx, subIdx, uid, ty)` referenced by `freeSet`,
||| including multi-capture `VStaticCap` bindings.
public export
collectCaptureSlotsSet : NatSet -> LocalEnv vars -> List (Nat, Nat, UOpId, Ty)
collectCaptureSlotsSet freeSet = collectCaptureSlotsWith (\i => NatSet.elem i freeSet)

||| Collect every capture slot `(envIdx, subIdx, uid, ty)` referenced by `freeIdxs`,
||| including multi-capture `VStaticCap` bindings.
public export
collectCaptureSlots : List Nat -> LocalEnv vars -> List (Nat, Nat, UOpId, Ty)
collectCaptureSlots freeIdxs = collectCaptureSlotsWith (\i => elem i freeIdxs)

public export
remapEnvCaps : List (Nat, Nat, UOpId, Ty) -> LocalEnv vars -> LocalEnv vars
remapEnvCaps mapping = go 0
  where
    findSlot : Nat -> Nat -> List (Nat, Nat, UOpId, Ty) -> Maybe (UOpId, Ty)
    findSlot _ _ [] = Nothing
    findSlot i j ((k, s, u, t) :: rs) = if i == k && j == s then Just (u, t) else findSlot i j rs

    remapCaps : Nat -> Nat -> List (UOpId, Ty) -> List (UOpId, Ty)
    remapCaps _ _ []             = []
    remapCaps i j ((u, t) :: rs) = fromMaybe (u, t) (findSlot i j mapping) :: remapCaps i (S j) rs

    go : Nat -> LocalEnv vs -> LocalEnv vs
    go _ LNil = LNil
    go i (LIndex ref rest) = LIndex ref (go (S i) rest)
    go i (LTerm t v rest) =
      let v' = case v of
                 VRuntime u ty       => let (u', ty') = fromMaybe (u, ty) (findSlot i 0 mapping) in VRuntime u' ty'
                 VRefined u ty stm   => let (u', ty') = fromMaybe (u, ty) (findSlot i 0 mapping) in VRefined u' ty' stm
                 VStaticCap stm caps => VStaticCap stm (remapCaps i 0 caps)
                 _                   => v
      in LTerm t v' (go (S i) rest)
    go i (LWitness eqs rest) = LWitness eqs (go i rest)
    go i (LCons v rest) =
      let v' = case v of
                 VRuntime u t      => let (u', t') = fromMaybe (u, t) (findSlot i 0 mapping) in VRuntime u' t'
                 VRefined u t stm    => let (u', t') = fromMaybe (u, t) (findSlot i 0 mapping) in VRefined u' t' stm
                 VStaticCap stm caps => VStaticCap stm (remapCaps i 0 caps)
                 _                   => v
      in LCons v' (go (S i) rest)

public export
peelCapLams : {0 vars : Scope} -> LocalEnv vars -> Term vars -> List (UOpId, Ty) -> List (Term vars) ->
              ({0 vs : Scope} -> LocalEnv vs -> Term vs -> List (Term vs) -> r) -> r
peelCapLams lenv (Bind _ x (Lam {}) sc) ((u, t) :: rest) args k =
  peelCapLams (LCons (VRuntime u t) lenv) sc rest (map weaken args) k
peelCapLams lenv tm _ args k = k lenv tm args

||| Static substitution terms corresponding to each lexical binding in `lenv`.
public export
localSubsts : LocalEnv vars -> List ClosedTerm
localSubsts LNil         = []
localSubsts (LCons v vs) = staticValTerm v :: localSubsts vs
localSubsts (LIndex _ vs) = Erased EmptyFC Placeholder :: localSubsts vs
localSubsts (LTerm _ v vs) = staticValTerm v :: localSubsts vs
localSubsts (LWitness _ vs) = localSubsts vs

public export
setLocalVal : Nat -> LocalVal -> LocalEnv vars -> LocalEnv vars
setLocalVal _ _ LNil = LNil
setLocalVal Z     v (LCons _ rest) = LCons v rest
setLocalVal (S k) v (LCons x rest) = LCons x (setLocalVal k v rest)
setLocalVal Z v (LIndex _ rest) = LCons v rest
setLocalVal (S k) v (LIndex x rest) = indexSlot x (setLocalVal k v rest)
setLocalVal Z v (LTerm t _ rest) = LTerm t v rest
setLocalVal (S k) v (LTerm t x rest) = LTerm t x (setLocalVal k v rest)
setLocalVal k v (LWitness eqs rest) = LWitness eqs (setLocalVal k v rest)

public export
refineLocalEnv : List (Nat, UOpId, Ty) -> LocalEnv vars -> LocalEnv vars
refineLocalEnv [] lenv = lenv
refineLocalEnv refs lenv = go 0 lenv
  where
    findRef : Nat -> List (Nat, UOpId, Ty) -> Maybe (UOpId, Ty)
    findRef _ []                = Nothing
    findRef k ((j, u, t) :: rs) = if k == j then Just (u, t) else findRef k rs

    refineVal : Nat -> LocalVal -> LocalVal
    refineVal i v = case (v, findRef i refs) of
      (VStatic stm, Just (u, t))       => VRefined u t stm
      (VStaticCap stm [], Just (u, t)) => VRefined u t stm
      (VErased,     Just (u, t))       => VRuntime u t
      _                                => v

    go : Nat -> LocalEnv vs -> LocalEnv vs
    go _ LNil = LNil
    go i (LIndex ref rest) = indexSlot ref (go (S i) rest)
    go i (LTerm t v rest) = LTerm t (refineVal i v) (go (S i) rest)
    go i (LWitness eqs rest) = LWitness eqs (go i rest)
    go i (LCons v rest) = LCons (refineVal i v) (go (S i) rest)

data CapSlots : Scope -> Type where
  CSNil  : CapSlots []
  CSCons : (nm : Name) -> (envI : Nat) -> (subI : Nat) -> (uid : UOpId) -> (ty : Ty) ->
           CapSlots sc -> CapSlots (nm :: sc)

data CapturedSlots : Type where
  Captured : {0 sc : Scope} -> SizeOf sc -> CapSlots sc -> CapturedSlots

-- pruneWrapCaps introduces each new binder outermost. Build the scope
-- inside out so a re-abstracted value keeps its capture order instead of
-- alternating two specializations at each recursive use.
mkCapSlots : SizeOf sc -> CapSlots sc -> List (Nat, Nat, UOpId, Ty) -> CapturedSlots
mkCapSlots sz cs [] = Captured sz cs
mkCapSlots sz cs ((envI, subI, uid, ty) :: rs) =
  let nm = MN (known Kx) (cast sz.size)
  in mkCapSlots (suc sz) (CSCons nm envI subI uid ty cs) rs

findCapSlot : FC -> CapSlots sc -> Nat -> Nat -> Maybe (Term sc)
findCapSlot _ CSNil _ _ = Nothing
findCapSlot fc (CSCons _ k s _ _ rest) envI subI =
  if k == envI && s == subI then Just (Local fc Nothing 0 First)
  else map weaken (findCapSlot fc rest envI subI)

||| Wrap only the capture slots that remain free in `t`, dropping dead captures
||| structurally via `shrink` so no `SACap` can carry unused capture lambdas.
pruneWrapCaps : FC -> CapSlots sc -> Term sc -> List (UOpId, Ty) -> (ClosedTerm, List (UOpId, Ty))
pruneWrapCaps _ CSNil t acc = (t, acc)
pruneWrapCaps fc (CSCons nm _ _ u ty rest) t acc =
  case shrink t (Drop Refl) of
    Just t' => pruneWrapCaps fc rest t' acc
    Nothing => pruneWrapCaps fc rest (Bind fc nm (Lam fc top Explicit (Erased fc Placeholder)) t) ((u, ty) :: acc)

||| Abstract live runtime locals of `tm` in `lenv` into leading `Lam` binders,
||| returning a closed template and the runtime capture list in application order.
public export
abstractRuntimeLocals : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars ->
                        (ClosedTerm, List (UOpId, Ty))
abstractRuntimeLocals fc lenv (Local _ _ idx p) =
  let idLam = Bind fc (MN (known Kx) 0) (Lam fc top Explicit (Erased fc Placeholder)) (Local fc Nothing 0 First) in
  case lookupLocal idx lenv p of
    VStaticCap cTm cCaps => (cTm, cCaps); VStatic sTm => (sTm, []); VErased => (Erased fc Placeholder, [])
    VRuntime u t => (idLam, [(u, t)]);  VRefined u t _ => (idLam, [(u, t)])
abstractRuntimeLocals fc lenv tm =
  let slots = collectCaptureSlotsSet (liveFreeIndicesSet 0 tm) lenv in
  case mkCapSlots zero CSNil slots of
    Captured {sc=capSc} capSz capSlots =>
      let wClosed : ClosedTerm -> Term capSc
          wClosed ct = replace {p = Term} (appendNilRightNeutral capSc) (weakenNs capSz ct)
          betaApply : Term capSc -> List (Term capSc) -> Term capSc
          betaApply (Bind _ _ (Lam {}) sc) (a :: as) = betaApply (subst a sc) as
          betaApply fn args = foldl (\acc, a => App fc acc a) fn args

          buildSlot : Nat -> LocalVal -> Term capSc
          buildSlot i (VRuntime {}) =
            fromMaybe (Erased fc Placeholder) (findCapSlot fc capSlots i 0)
          buildSlot i (VRefined _ _ stm) =
            fromMaybe (wClosed stm) (findCapSlot fc capSlots i 0)
          buildSlot _ (VStatic stm) = wClosed stm
          buildSlot i (VStaticCap cTm cCaps) =
            let collectSub : Nat -> List (UOpId, Ty) -> List (Term capSc)
                collectSub _ []        = []
                collectSub j (_ :: rs) = fromMaybe (Erased fc Placeholder) (findCapSlot fc capSlots i j) :: collectSub (S j) rs
            in betaApply (wClosed cTm) (collectSub 0 cCaps)
          buildSlot _ VErased = Erased fc Placeholder

          body = closeUnderEnv buildSlot lenv tm
      in pruneWrapCaps fc capSlots body []
