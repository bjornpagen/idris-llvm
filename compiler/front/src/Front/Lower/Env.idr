-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scope-indexed lexical environment, capture remapping, and runtime abstraction.
module Front.Lower.Env

import Algebra
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Primitives.Names
import Core.TT
import Data.List
import Data.Maybe
import Data.SnocList
import Data.SortedMap
import Front.Diag
import public Front.Lower.Unify
import Libraries.Data.List.SizeOf
import Libraries.Data.NatSet
import Libraries.Data.SnocList.SizeOf as Snoc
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
residualData = view []
  where
    view : {0 vs : Scope} -> SubstEnv vs [] -> Term vs -> List a -> ClosedTerm
    view env (Bind _ _ (Lam {}) sc) (_ :: xs) =
      view (Erased EmptyFC Placeholder :: env) sc xs
    view env tm [] = case getFn tm of
      Ref _ (DataCon {}) _ => instantiateAll env tm
      _ => Erased EmptyFC Placeholder
    view _ _ _ = Erased EmptyFC Placeholder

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

-- A function's type past some arguments. `uses` has the variables that the
-- rest past each binder mentions, or nothing if the rest computes.
public export
data Past : Type where
  MkPast : SubstEnv vs [] -> Term vs -> (uses : List NatSet) -> Past

public export
NextPi : Type
NextPi = (x : Name ** (RigCount, Lazy ClosedTerm, Lazy (Term [x]), ClosedTerm -> Core Past))

-- A function carrying a dictionary in either direction may be specialized
-- when its production is inert. This application decision is independent
-- of a first-class function's representation in a stored field.
public export
data TemplateKind = TypeOnly | StrictData

||| Authoritative classification of one `Pi` binder in a function telescope.
||| The call site records it in a `ParamStep`, which the callee reads.
public export
data BinderSlot
  = SlotErased
  | SlotTemplate TemplateKind
  | SlotDependent
  | SlotRuntime

-- A function's type as its latest call opened it: the next binder, its kind,
-- and the rest at the value it was opened at. An equal value finds that rest,
-- with its answers. A question that fails leaves nothing.
public export
record Opening where
  constructor MkOpening
  past : Past
  next : Maybe (NextPi, BinderSlot, Maybe (ClosedTerm, Opening))

||| Length- and scope-indexed lexical environment matching `Term vars`.
public export
data LocalEnv : Scope -> Type where
  LNil  : LocalEnv []
  LCons : LocalVal -> LocalEnv vars -> LocalEnv (x :: vars)
  LIndex : Var vars -> LocalEnv vars -> LocalEnv (x :: vars)
  LTerm : ClosedTerm -> LocalVal -> LocalEnv vars -> LocalEnv (x :: vars)
  LWitness : List (ClosedTerm, ClosedTerm) -> LocalEnv vars -> LocalEnv vars

-- The prefix witnesses the final slot while the walk follows each alias.
-- A term at that slot still belongs to its original suffix.
atSlot : Nat -> LocalEnv vs -> Maybe (Var vs, LocalVal, Maybe ClosedTerm)
atSlot = go [<] where
  go : Snoc.SizeOf seen -> Nat -> LocalEnv xs -> Maybe (Var (seen <>> xs), LocalVal, Maybe ClosedTerm)
  go _ _ LNil = Nothing
  go s Z (LCons v _) = Just (mkVarChiply s, v, Nothing)
  go s Z (LTerm t v _) = Just (mkVarChiply s, v, Just t)
  go s Z (LIndex ref rest) = go (s :< _) (varIdx ref) rest
  go s (S i) (LCons _ rest) = go (s :< _) i rest
  go s (S i) (LIndex _ rest) = go (s :< _) i rest
  go s (S i) (LTerm _ _ rest) = go (s :< _) i rest
  go s i (LWitness _ rest) = go s i rest

indexSlot : Nat -> LocalVal -> LocalEnv vs -> LocalEnv (x :: vs)
indexSlot i current rest = case atSlot i rest of
  Nothing => LCons current rest
  Just (ref, stored, source) =>
    let val = case current of VErased => stored; _ => current in
    case val of
      VErased => LIndex ref rest
      _ => if isJust source then LTerm (Ref EmptyFC Bound (MN (known Kx) (cast (varIdx ref)))) val rest
                            else LCons val rest

export
mapBoundRefs : (FC -> Ident -> Int -> ClosedTerm) -> ClosedTerm -> ClosedTerm
mapBoundRefs f t@(Ref fc Bound (MN nm k)) = if indexNeutral nm k then f fc nm k else t
mapBoundRefs f (App fc fn a) = App fc (mapBoundRefs f fn) (mapBoundRefs f a)
mapBoundRefs f (As fc u a p) = As fc u (mapBoundRefs f a) (mapBoundRefs f p)
mapBoundRefs f (TDelayed fc r t) = TDelayed fc r (mapBoundRefs f t)
mapBoundRefs _ t = t

shiftBoundRefs : Nat -> ClosedTerm -> ClosedTerm
shiftBoundRefs d = mapBoundRefs (\fc, nm, k => Ref fc Bound (MN nm (k + cast d)))

export
linkField : Nat -> Nat -> Either Nat ClosedTerm -> LocalEnv vs -> LocalEnv vs
linkField Z d (Right tm) (LCons val rest) = LTerm (shiftBoundRefs d tm) val rest
linkField Z d (Left i) (LCons VErased rest) = indexSlot (d + i) VErased rest
linkField Z d (Left i) (LCons v@(VStatic _) rest) = indexSlot (d + i) v rest
linkField (S i) d dest (LCons v rest) = LCons v (linkField i d dest rest)
linkField (S i) d dest (LIndex v rest) = LIndex v (linkField i d dest rest)
linkField (S i) d dest (LTerm t v rest) = LTerm t v (linkField i d dest rest)
linkField i d dest (LWitness eqs rest) = LWitness eqs (linkField i d dest rest)
linkField _ _ _ env = env

export
addEqWitnesses : List (ClosedTerm, ClosedTerm) -> LocalEnv vs -> LocalEnv vs
addEqWitnesses [] env = env
addEqWitnesses eqs env = LWitness eqs env

export
valueAt : Nat -> LocalEnv vars -> Maybe LocalVal
valueAt i env = (\(_, val, _) => val) <$> atSlot i env

||| The value of a term's variable. An index is not proved to be in its scope,
||| so a reader refuses one that has no slot, and never takes it as erased.
export
lookupLocal : Ix -> LocalEnv vars -> Maybe LocalVal
lookupLocal = valueAt . ixNat

export
lookupVar : FC -> Ix -> LocalEnv vars -> Either FrontErr LocalVal
lookupVar fc ix = maybe (Left (ErrInternal ("variable " ++ show ix ++ " at " ++ show fc) Misfit)) Right . lookupLocal ix

||| The runtime value of slot `i`, if it has one.
export
runtimeAt : Nat -> LocalEnv vars -> Maybe (UOpId, Ty)
runtimeAt i env = valueAt i env >>= rtValOf

-- Only reuse a stored operand. Evaluating an erased expression to
-- recover its bound would change when (or whether) it runs.
export
liveNat : LocalEnv vs -> Term vs -> Maybe UOpId
liveNat env (Local _ _ ix) = case runtimeAt (ixNat ix) env of
  Just (u, TBig) => Just u
  _ => Nothing
liveNat _ _ = Nothing

public export
envSize : LocalEnv vars -> SizeOf vars
envSize LNil         = zero
envSize (LCons _ vs) = suc (envSize vs)
envSize (LIndex _ vs) = suc (envSize vs)
envSize (LTerm _ _ vs) = suc (envSize vs)
envSize (LWitness _ vs) = envSize vs

||| Map each lexical slot to a term in the target scope.
public export
closeUnderEnv : {0 vars, tgt : Scope} ->
                (Nat -> LocalVal -> Term tgt) ->
                LocalEnv vars -> Term vars -> Term tgt
closeUnderEnv f lenv tm = instantiateAll (mkSubst 0 lenv) tm
  where
    mkSubst : Nat -> LocalEnv vs -> SubstEnv vs tgt
    mkSubst _ LNil         = []
    mkSubst i (LCons v vs) = f i v :: mkSubst (S i) vs
    mkSubst i (LIndex x vs) = let rest = mkSubst (S i) vs in index rest x :: rest
    mkSubst i (LTerm _ v vs) = f i v :: mkSubst (S i) vs
    mkSubst i (LWitness _ vs) = mkSubst i vs

||| Close a scoped term by replacing every local `i` with `Ref Bound (MN Kx i)`
||| so `normaliseHead` can reduce open type expressions.
public export
closeWithIndexRefs : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> ClosedTerm
closeWithIndexRefs fc = closeUnderEnv (\i, _ => Ref fc Bound (MN (known Kx) (cast i)))

concreteRefined : ClosedTerm -> Bool
concreteRefined (Ref _ (DataCon _ _) _) = True
concreteRefined (App _ f a) = concreteRefined f && concreteRefined a
concreteRefined (PrimVal _ _) = True
concreteRefined _ = False

substClosedAt : Nat -> SubstEnv vs [] -> ClosedTerm -> ClosedTerm
substClosedAt Z     (t :: _)  _        = t
substClosedAt (S k) (_ :: ts) fallback = substClosedAt k ts fallback
substClosedAt _     []        fallback = fallback

expandBoundRefs : SubstEnv vs [] -> ClosedTerm -> ClosedTerm
expandBoundRefs sub = mapBoundRefs (\fc, nm, k => substClosedAt (cast k) sub (Ref fc Bound (MN nm k)))

refinedTermOf : LocalVal -> ClosedTerm -> ClosedTerm
refinedTermOf (VRefined _ _ sh) fb = if concreteRefined sh then sh else fb
refinedTermOf (VStatic stm) fb     = if concreteRefined stm then stm else fb
refinedTermOf (VStaticCap stm []) fb = if concreteRefined stm then stm else fb
refinedTermOf _ fb                 = fb

buildRefinedSubst : FC -> Nat -> LocalEnv vs -> (SubstEnv vs [], Lazy (List (ClosedTerm, ClosedTerm)))
buildRefinedSubst _ _ LNil = ([], delay [])
buildRefinedSubst fc i (LCons v vs) =
  let (rest, eqs) = buildRefinedSubst fc (S i) vs
  in (refinedTermOf v (Ref fc Bound (MN (known Kx) (cast i))) :: rest, eqs)
buildRefinedSubst fc i (LIndex x vs) =
  let (rest, eqs) = buildRefinedSubst fc (S i) vs
  in (index rest x :: rest, eqs)
buildRefinedSubst fc i (LTerm t v vs) =
  let (rest, eqs) = buildRefinedSubst fc (S i) vs
  in (refinedTermOf v (expandBoundRefs rest t) :: rest, eqs)
buildRefinedSubst fc i (LWitness eqs vs) =
  let (sub, more) = buildRefinedSubst fc i vs
  in (sub, delay (map (\(l, r) => (expandBoundRefs sub l, expandBoundRefs sub r)) eqs ++ force more))

||| Like `closeWithIndexRefs`, but expands concrete constructor refinements
||| (`VRefined _ _ sh` without placeholders), `VStatic` terms, and `LTerm`
||| index expressions so type-level functions scrutinized by matched values
||| (such as `headingAt (l :: renv) Z`) can reduce while keeping outer index
||| references intact.
public export
closeWithRefinedRefs : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> ClosedTerm
closeWithRefinedRefs fc lenv tm =
  instantiateAll (fst (buildRefinedSubst fc 0 lenv)) tm

||| Expand all recorded erased equality witnesses (`LWitness`) in `lenv` under
||| the current constructor refinements and `LTerm` bindings.
public export
collectEqWitnesses : {0 vars : Scope} -> FC -> LocalEnv vars -> List (ClosedTerm, ClosedTerm)
collectEqWitnesses fc = seek 0 where
  seek : Nat -> LocalEnv vs -> List (ClosedTerm, ClosedTerm)
  seek _ LNil = []
  seek i (LCons _ vs) = seek (S i) vs
  seek i (LIndex _ vs) = seek (S i) vs
  seek i (LTerm _ _ vs) = seek (S i) vs
  seek i env@(LWitness _ _) = force (snd (buildRefinedSubst fc i env))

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

-- A captured static application contributes all its operands in application
-- order. The flattened row order is also the parameter order of the body.
captureRow : NatSet -> Nat -> LocalVal -> List (UOpId, Ty)
captureRow free i v = if not (NatSet.elem i free) then [] else case v of
  VStaticCap _ caps => caps
  _ => maybe [] (\x => [x]) (rtValOf v)

expandIndexFree : NatSet -> LocalEnv vars -> NatSet
expandIndexFree free = go 0 free
  where
    go : Nat -> NatSet -> LocalEnv vs -> NatSet
    go _ acc LNil = acc
    go i acc (LCons _ rest) = go (S i) acc rest
    go i acc (LTerm _ _ rest) = go (S i) acc rest
    go i acc (LWitness _ rest) = go i acc rest
    go i acc (LIndex ref rest) =
      let acc' = if NatSet.elem i acc then NatSet.insert (S (i + varIdx ref)) acc else acc
      in go (S i) acc' rest

captureSlots : NatSet -> LocalEnv vars -> List (Nat, UOpId, Ty)
captureSlots free = go 0
  where
    valSlots : Nat -> LocalVal -> List (Nat, UOpId, Ty)
    valSlots i v = map (i,) (captureRow free i v)

    go : Nat -> LocalEnv vs -> List (Nat, UOpId, Ty)
    go _ LNil             = []
    go i (LCons v rest)   = valSlots i v ++ go (S i) rest
    go i (LIndex _ rest)  = go (S i) rest
    go i (LTerm _ v rest) = valSlots i v ++ go (S i) rest
    go i (LWitness _ rest) = go i rest

-- The opening captures the original scope and selection. Consume each
-- parameter exactly once. A parent id has no meaning inside an isolated body.
export
prepareCaptures : NatSet -> LocalEnv vars -> (List (UOpId, Ty), List UOpId -> Maybe (LocalEnv vars))
prepareCaptures free env =
  let effFree = expandIndexFree free env
  in (map snd (captureSlots effFree env), go effFree 0 env)
  where
    takeRow : List (UOpId, Ty) -> List UOpId -> Maybe (List (UOpId, Ty), List UOpId)
    takeRow [] ids = Just ([], ids)
    takeRow (_ :: _) [] = Nothing
    takeRow ((_, ty) :: more) (u :: ids) = do
      (us, rest) <- takeRow more ids
      pure ((u, ty) :: us, rest)

    relocate : LocalVal -> List (UOpId, Ty) -> LocalVal
    relocate (VRuntime {}) [(u, t)] = VRuntime u t
    relocate (VRefined _ _ tm) [(u, t)] = VRefined u t tm
    relocate (VStaticCap tm _) row@(_ :: _) = VStaticCap tm row
    relocate (VRuntime {}) _ = VErased
    relocate (VRefined _ _ tm) _ = VStatic tm
    relocate v@(VStaticCap _ (_ :: _)) _ = VStatic (staticValTerm v)
    relocate v _ = v

    go : NatSet -> Nat -> LocalEnv vs -> List UOpId -> Maybe (LocalEnv vs)
    go _ _ LNil ids = toMaybe (isNil ids) LNil
    go effFree i (LIndex ref rest) ids = LIndex ref <$> go effFree (S i) rest ids
    go effFree i (LWitness eqs rest) ids = LWitness eqs <$> go effFree i rest ids
    go effFree i (LCons v rest) ids = do
      (us, more) <- takeRow (captureRow effFree i v) ids
      LCons (relocate v us) <$> go effFree (S i) rest more
    go effFree i (LTerm tm v rest) ids = do
      (us, more) <- takeRow (captureRow effFree i v) ids
      LTerm tm (relocate v us) <$> go effFree (S i) rest more

public export
peelCapLams : {0 vars : Scope} -> LocalEnv vars -> Term vars -> List (UOpId, Ty) -> List (Term vars) ->
              ({0 vs : Scope} -> LocalEnv vs -> Term vs -> List (Term vs) -> r) -> r
peelCapLams lenv (Bind _ x (Lam {}) sc) ((u, t) :: rest) args k =
  peelCapLams (LCons (VRuntime u t) lenv) sc rest (map weaken args) k
peelCapLams lenv tm _ args k = k lenv tm args

public export
setLocalVal : Nat -> LocalVal -> LocalEnv vars -> LocalEnv vars
setLocalVal _ _ LNil = LNil
setLocalVal Z     v (LCons _ rest) = LCons v rest
setLocalVal (S k) v (LCons x rest) = LCons x (setLocalVal k v rest)
setLocalVal Z v (LIndex _ rest) = LCons v rest
setLocalVal (S k) v (LIndex x rest) = indexSlot (varIdx x) VErased (setLocalVal k v rest)
setLocalVal Z v (LTerm t _ rest) = LTerm t v rest
setLocalVal (S k) v (LTerm t x rest) = LTerm t x (setLocalVal k v rest)
setLocalVal k v (LWitness eqs rest) = LWitness eqs (setLocalVal k v rest)

public export
refineLocalEnv : SortedMap Nat (UOpId, Ty) -> LocalEnv vars -> LocalEnv vars
refineLocalEnv refs lenv = if null refs then lenv else go 0 lenv
  where
    refineVal : Nat -> LocalVal -> LocalVal
    refineVal i v = case (v, SortedMap.lookup i refs) of
      (VStatic stm, Just (u, t))       => VRefined u t stm
      (VStaticCap stm [], Just (u, t)) => VRefined u t stm
      (VErased,     Just (u, t))       => VRuntime u t
      _                                => v

    go : Nat -> LocalEnv vs -> LocalEnv vs
    go _ LNil = LNil
    go i (LIndex ref rest) = indexSlot (varIdx ref) VErased (go (S i) rest)
    go i (LTerm t v rest) = LTerm t (refineVal i v) (go (S i) rest)
    go i (LWitness eqs rest) = LWitness eqs (go i rest)
    go i (LCons v rest) = LCons (refineVal i v) (go (S i) rest)

-- The last capture is innermost, so a re-abstracted value keeps its capture
-- order instead of alternating two specializations at each recursive use.
captureScope : (captures : Nat) -> Scope
captureScope Z     = []
captureScope (S k) = MN (known Kx) (cast k) :: captureScope k

captureLams : FC -> (sc : Scope) -> Term sc -> ClosedTerm
captureLams _ [] t = t
captureLams fc (x :: sc) t = captureLams fc sc (Bind fc x (Lam fc top Explicit (Erased fc Placeholder)) t)

-- A function's leading binders take their arguments in one substitution.
export
applyCaptured : {0 ds, vars : Scope} -> FC -> SubstEnv ds vars -> Term ds -> List (Term vars) -> Term vars
applyCaptured fc env (Bind _ _ (Lam {}) sc) (a :: as) = applyCaptured fc (a :: env) sc as
applyCaptured fc env fn args = apply fc (instantiateAll env fn) args

||| Abstract live runtime locals of `tm` in `lenv` into leading `Lam` binders,
||| returning a closed template and the runtime capture list in application order.
||| Every capture occurs in the template: a slot is one only where `tm` reads it,
||| and a `VStaticCap` there is itself a template that reads all of its own.
public export
abstractRuntimeLocals : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars ->
                        (ClosedTerm, List (UOpId, Ty))
abstractRuntimeLocals fc lenv tm =
  let idLam = Bind fc (MN (known Kx) 0) (Lam fc top Explicit (Erased fc Placeholder)) (Local fc Nothing (MkIx 0))
      slots = captureSlots (expandIndexFree (liveFreeIndicesSet 0 tm) lenv) lenv
  in case whole tm of
    Just (VStaticCap cTm cCaps) => (cTm, cCaps)
    Just (VStatic sTm)          => (sTm, [])
    Just VErased                => (Erased fc Placeholder, [])
    Just (VRuntime u t)         => (idLam, [(u, t)])
    Just (VRefined u t _)       => (idLam, [(u, t)])
    Nothing                     => (template (captureScope (length slots)) slots, map snd slots)
  where
    -- A variable with no slot stays in the template, where its reader refuses it.
    whole : Term vars -> Maybe LocalVal
    whole (Local _ _ ix) = lookupLocal ix lenv
    whole _ = Nothing

    template : (sc : Scope) -> List (Nat, UOpId, Ty) -> ClosedTerm
    template sc slots =
      -- rows prepends. Visit the innermost parameter first to restore source order.
      let owned : SortedMap Nat (List (Term sc)) = rows (zipWith (\(i, _), var => (i, localOf fc Nothing var)) (List.reverse slots) (allVars sc))
          mentioned = expandIndexFree (freeIndicesSet 0 tm) lenv
          -- A value is brought into the scope only for a slot that `tm` mentions.
          fill : Nat -> LocalVal -> Term sc
          fill i v = if not (NatSet.elem i mentioned) then Erased fc Placeholder else
            case (v, fromMaybe [] (SortedMap.lookup i owned)) of
              (VStaticCap fn (_ :: _), args@(_ :: _)) => applyCaptured fc [] fn args
              (VStaticCap fn caps@(_ :: _), []) => applyCaptured fc [] fn (map (const (Erased fc Placeholder)) caps)
              (VRuntime {}, var :: _) => var
              (VRefined {}, var :: _) => var
              _ => replace {p = Term} (appendNilRightNeutral sc) (weakenNs (mkSizeOf sc) (staticValTerm v))
      in captureLams fc sc (closeUnderEnv fill lenv tm)
