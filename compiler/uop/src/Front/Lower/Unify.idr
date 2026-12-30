-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure TT term inspection, canonical keys, and constructor-pattern unification.
module Front.Lower.Unify

import Algebra
import Core.FC
import Core.Name
import Core.Name.Naturals
import Core.Name.Scoped
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.String
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Data.NatSet

%default total

public export
unwindApp : Term vars -> (Term vars, List (Term vars))
unwindApp = go []
  where
    go : List (Term vars) -> Term vars -> (Term vars, List (Term vars))
    go acc (App _ f a) = go (a :: acc) f
    go acc t           = (t, acc)

data FreeVarMode = FVAll | FVLive

mutual
  -- One set goes through the whole term, so only a variable not seen before makes a new one.
  -- `d` counts the binders passed. An index below it is not free.
  -- A strict initializer can need a capture even when its result is unused.
  freeVars : FreeVarMode -> Nat -> Term vars -> NatSet -> NatSet
  freeVars _ d (Local _ _ idx _)      acc = if idx < d then acc else NatSet.insert (minus idx d) acc
  freeVars m d (Meta _ _ _ xs)        acc = freeVarsList m d xs acc
  freeVars m d (Bind _ _ b sc)        acc = freeVarsBinder m d b (freeVars m (S d) sc acc)
  freeVars m d (App _ f a)            acc = freeVars m d f (freeVars m d a acc)
  freeVars FVAll  d (As _ _ x p)      acc = freeVars FVAll d x (freeVars FVAll d p acc)
  freeVars FVLive d (As _ _ _ p)      acc = freeVars FVLive d p acc
  freeVars m d (TDelayed _ _ t)       acc = freeVars m d t acc
  freeVars FVAll  d (TDelay _ _ ty a) acc = freeVars FVAll d ty (freeVars FVAll d a acc)
  freeVars FVLive d (TDelay _ _ _ a)  acc = freeVars FVLive d a acc
  freeVars m d (TForce _ _ t)         acc = freeVars m d t acc
  freeVars m d (Erased _ (Dotted t))  acc = freeVars m d t acc
  freeVars _ _ _                      acc = acc

  freeVarsBinder : FreeVarMode -> Nat -> Binder (Term vars) -> NatSet -> NatSet
  freeVarsBinder FVLive d (Let _ rig v _)  acc = if isErased rig then acc else freeVars FVLive d v acc
  freeVarsBinder FVLive d (PLet _ rig v _) acc = if isErased rig then acc else freeVars FVLive d v acc
  freeVarsBinder FVLive _ (Lam {})         acc = acc
  freeVarsBinder FVAll d (Pi _ _ (DefImplicit x) t)   acc = freeVars FVAll d x (freeVars FVAll d t acc)
  freeVarsBinder FVAll d (Lam _ _ (DefImplicit x) t)  acc = freeVars FVAll d x (freeVars FVAll d t acc)
  freeVarsBinder FVAll d (PVar _ _ (DefImplicit x) t) acc = freeVars FVAll d x (freeVars FVAll d t acc)
  freeVarsBinder m d (Pi _ _ _ dom)        acc = freeVars m d dom acc
  freeVarsBinder _ d (Let _ _ v t)         acc = freeVars FVAll d v (freeVars FVAll d t acc)
  freeVarsBinder _ d (PLet _ _ v t)        acc = freeVars FVAll d v (freeVars FVAll d t acc)
  freeVarsBinder _ d (Lam _ _ _ t)         acc = freeVars FVAll d t acc
  freeVarsBinder _ d (PVar _ _ _ t)        acc = freeVars FVAll d t acc
  freeVarsBinder _ d (PVTy _ _ t)          acc = freeVars FVAll d t acc

  freeVarsList : FreeVarMode -> Nat -> List (Term vars) -> NatSet -> NatSet
  freeVarsList _ _ []        acc = acc
  freeVarsList m d (t :: ts) acc = freeVars m d t (freeVarsList m d ts acc)

public export
freeIndicesSet : Nat -> Term vars -> NatSet
freeIndicesSet d tm = freeVars FVAll d tm NatSet.empty

public export
liveFreeIndicesSet : Nat -> Term vars -> NatSet
liveFreeIndicesSet d tm = freeVars FVLive d tm NatSet.empty

public export
freeIndicesTerm : Nat -> Term vars -> List Nat
freeIndicesTerm d tm = NatSet.toList (freeIndicesSet d tm)

-- Only a final, unmodified forwarding argument may disappear. Count every
-- occurrence, including those in erased indices, before dropping its scope.
export
etaDrop : {0 x : Name} -> {0 vs : Scope} -> Term (x :: vs) -> Maybe (Term vs)
etaDrop (App _ f (Local _ _ 0 _)) =
  if NatSet.elem 0 (freeIndicesSet 0 f) then Nothing else Just (subst (Erased EmptyFC Placeholder) f)
etaDrop _ = Nothing

rigTag : RigCount -> String
rigTag r = if isErased r then "0" else if isLinear r then "1" else "w"

-- A prefix tree in preorder. Each constructor has a fixed arity except
-- Meta, which carries its own length. A match of one whole tree inside
-- another is therefore a subterm, even for indices and string literals.
public export
data KeyNode = Form String | Bound Nat | GlobalRef Name NameType | MetaHead Name Int Nat | Literal Constant | Level Name

export
refRole : NameType -> Either Bool (Maybe Int, Nat)
refRole Bound = Left False
refRole Func = Left True
refRole (TyCon a) = Right (Nothing, a)
refRole (DataCon tag a) = Right (Just tag, a)

keyTag : KeyNode -> Nat
keyTag (Form _)       = 0
keyTag (Bound _)      = 1
keyTag (GlobalRef {}) = 2
keyTag (MetaHead {})  = 3
keyTag (Literal _)    = 4
keyTag (Level _)      = 5

keyOrder : KeyNode -> KeyNode -> Ordering
keyOrder (Form x) (Form y) = compare x y
keyOrder (Bound x) (Bound y) = compare x y
keyOrder (GlobalRef x a) (GlobalRef y b) = case compare x y of EQ => compare (refRole a) (refRole b); ord => ord
keyOrder (MetaHead x i n) (MetaHead y j m) = compare (x, i, n) (y, j, m)
keyOrder (Literal x) (Literal y) = compare x y
keyOrder (Level x) (Level y) = compare x y
keyOrder x y = compare (keyTag x) (keyTag y)

public export
Eq KeyNode where
  x == y = keyOrder x y == EQ

public export
Ord KeyNode where
  compare = keyOrder

mutual
  structural : Term vars -> List KeyNode -> List KeyNode
  structural (Local _ _ i _) rest = Bound i :: rest
  structural (Ref _ kind n) rest = GlobalRef n kind :: rest
  structural (Meta _ n i xs) rest = MetaHead n i (length xs) :: arguments xs rest
  structural (Bind _ _ b sc) rest = binding b (structural sc rest)
  structural (App _ f x) rest = Form "app" :: structural f (structural x rest)
  structural (As _ side a t) rest = Form (case side of UseLeft => "left"; UseRight => "right") :: structural a (structural t rest)
  structural (TDelayed _ r t) rest = Form "delayed" :: Form (show r) :: structural t rest
  structural (TDelay _ d ty x) rest = Form (case d.origin of InSource => "delay"; ByElaborator => "inserted") ::
                                      Form (show d.reason) :: structural ty (structural x rest)
  structural (TForce _ r t) rest = Form "force" :: Form (show r) :: structural t rest
  structural (PrimVal _ c) rest = Literal c :: rest
  structural (Erased _ (Dotted t)) rest = Form "dot" :: structural t rest
  structural (Erased _ Placeholder) rest = Form "_" :: rest
  structural (Erased _ Impossible) rest = Form "impossible" :: rest
  structural (TType _ n) rest = Level n :: rest

  mode : PiInfo (Term vars) -> List KeyNode -> List KeyNode
  mode Explicit rest = Form "explicit" :: rest
  mode Implicit rest = Form "implicit" :: rest
  mode AutoImplicit rest = Form "auto" :: rest
  mode (DefImplicit t) rest = Form "default" :: structural t rest

  binding : Binder (Term vars) -> List KeyNode -> List KeyNode
  binding (Pi _ r p t) rest = Form "pi" :: Form (rigTag r) :: mode p (structural t rest)
  binding (Lam _ r p t) rest = Form "lam" :: Form (rigTag r) :: mode p (structural t rest)
  binding (Let _ r x t) rest = Form "let" :: Form (rigTag r) :: structural x (structural t rest)
  binding (PLet _ r x t) rest = Form "plet" :: Form (rigTag r) :: structural x (structural t rest)
  binding (PVar _ r p t) rest = Form "pvar" :: Form (rigTag r) :: mode p (structural t rest)
  binding (PVTy _ r t) rest = Form "pvty" :: Form (rigTag r) :: structural t rest

  arguments : List (Term vars) -> List KeyNode -> List KeyNode
  arguments [] rest = rest
  arguments (t :: ts) rest = structural t (arguments ts rest)

export
termKey : Term vars -> List KeyNode
termKey t = structural t []

||| Convert a De Bruijn index under `k` Pi binders into its 0-based outer binder position.
public export
binderPos : Nat -> Nat -> Maybe Nat
binderPos k dbIdx = if dbIdx < k then Just (minus (minus k 1) dbIdx) else Nothing

peelPiBinders : {0 bs : Scope} -> Nat -> Term bs -> ({0 vs : Scope} -> Nat -> Term vs -> r) -> r
peelPiBinders d (Bind _ _ (Pi {}) sc) k = peelPiBinders (S d) sc k
peelPiBinders d tm                    k = k d tm

public export
stripWrap : {0 vs : Scope} -> Term vs -> Term vs
stripWrap (As _ _ _ p)          = stripWrap p
stripWrap t                     = t

-- Only the neutrals introduced when closing a scope denote its slots.
export
indexNeutral : Ident -> Int -> Bool
indexNeutral nm i = i >= 0 && nm == known Kx

export
outerIndexRef : {0 ss : Scope} -> Term ss -> Maybe Nat
outerIndexRef tm = case stripWrap tm of
  Local _ _ outIdx _      => Just outIdx
  Ref _ Bound (MN nm outI) => toMaybe (indexNeutral nm outI) (cast outI)
  _                       => Nothing

||| What a constructor's result type says when it meets the type of a value:
||| beside each binder the term in its place, and for each outer index that must
||| be a constructor `(index, binder, constructor, argument, arity)`. Only equal
||| constructor heads are taken apart, since a type function need not be injective.
public export
record Meeting where
  constructor MkMeeting
  binds  : List (Nat, ClosedTerm)
  splits : List (Nat, Nat, Name, Nat, Nat)

public export
Semigroup Meeting where
  MkMeeting b s <+> MkMeeting c t = MkMeeting (b ++ c) (s ++ t)

-- Family, optional data tag, declared arity and applied arity.
SpineKey : Type
SpineKey = (Name, Maybe Int, Nat, Nat)

spineKey : Term vs -> Maybe SpineKey
spineKey = go 0
  where
    go : Nat -> Term vs -> Maybe SpineKey
    go n (App _ f _) = go (S n) f
    go n (Ref _ (TyCon a) x) = Just (x, Nothing, a, n)
    go n (Ref _ (DataCon t a) x) = Just (x, Just t, a, n)
    go _ _ = Nothing

-- An evaluated natural is its maker applied to a number.
export
bare : Term vs -> Term vs
bare t = case stripWrap t of
  App _ (Ref _ Func f) n@(PrimVal _ (BI i)) => case naturalOperationNamed f of Just OfInteger => if i >= 0 then n else t; _ => t
  u => u

public export
meeting : ClosedTerm -> ClosedTerm -> Meeting
meeting ctorTy valTy = peelPiBinders 0 ctorTy (\d, ret => meet d ret valTy (MkMeeting [] []))
  where
    meet : {0 bs : Scope} -> Nat -> Term bs -> ClosedTerm -> Meeting -> Meeting
    args : {0 bs : Scope} -> Nat -> Term bs -> ClosedTerm -> Meeting -> Meeting
    args k (App _ f a) (App _ g b) acc = args k f g (meet k a b acc)
    args _ _ _ acc = acc

    meet _ _ (Erased _ _) acc = acc
    meet k (As _ _ _ p) val acc = meet k p val acc
    meet k pat (As _ _ _ v) acc = meet k pat v acc
    meet k (Local _ _ i _) val acc = maybe acc (\bp => { binds $= ((bp, bare val) ::) } acc) (binderPos k i)
    meet k (TDelayed _ r a) (TDelayed _ s b) acc = if r == s then meet k a b acc else acc
    meet k (App _ f a) (App _ g b) acc =
      if maybe False (\key => spineKey g == Just key) (spineKey f) then args k f g (meet k a b acc) else acc
    meet k pat val acc =
      let Just idx = outerIndexRef (bare val) | _ => acc
          (Ref _ (DataCon _ _) cn, ts) = unwindApp (bare pat) | _ => acc
          n = length ts
          add = mapMaybe (\(ai, a) => case a of
            Local _ _ i _ => (\bp => (idx, bp, cn, ai, n)) <$> binderPos k i
            _ => Nothing) (zip [0 .. n] ts)
      in { splits $= (add ++) } acc

||| The binders an outer index, or a term over some, stands for.
export
indexLinks : Meeting -> List (Nat, Either Nat ClosedTerm)
indexLinks met = mapMaybe (\(bp, val) => (bp,) <$> maybe (toMaybe (hasIdx val) (Right val)) (Just . Left) (outerIndexRef val)) met.binds
  where
    hasIdx : ClosedTerm -> Bool
    hasIdx (Ref _ Bound (MN nm k)) = indexNeutral nm k
    hasIdx (App _ f a) = hasIdx f || hasIdx a
    hasIdx (As _ _ _ p) = hasIdx p
    hasIdx (TDelayed _ _ t) = hasIdx t
    hasIdx _ = False

||| Each outer index that is a binder under some successors: `(index, binder, successors)`.
public export
refinements : Meeting -> List (Nat, Nat, Nat)
refinements met = mapMaybe (\(bp, val) => (\(idx, d) => (idx, bp, d)) <$> peelSucc 0 val) met.binds
  where
    peelSucc : Nat -> ClosedTerm -> Maybe (Nat, Nat)
    peelSucc d (App _ (Ref _ (DataCon _ _) cn) arg) = if classifyDataCon cn == Just DCS then peelSucc (S d) arg else Nothing
    peelSucc d (As _ _ _ p)                         = peelSucc d p
    peelSucc d tm                                   = (, d) <$> outerIndexRef tm

export
rows : Ord k => List (k, a) -> SortedMap k (List a)
rows = foldl (\m, (k, v) => SortedMap.insertWith (++) k [v] m) SortedMap.empty

-- In each column a spanning star suffices. Descend only through the same
-- constructor at the same position. An opaque function contributes no edges.
export covering
injectiveEqualities : List ClosedTerm -> List (Nat, Nat)
injectiveEqualities [] = []
injectiveEqualities [_] = []
injectiveEqualities ts =
  let edges = case mapMaybe outerIndexRef ts of
        [] => []
        i :: js => concatMap (\j => if i == j then [] else [(i, j), (j, i)]) js
  in edges ++ concatMap injectiveEqualities (SortedMap.values (rows (concatMap children ts)))
  where
    children : ClosedTerm -> List (Either Nat (SpineKey, Nat), ClosedTerm)
    children t = case stripWrap t of
      TDelayed _ r x => [(Left (case r of LInf => 0; LLazy => 1; LUnknown => 2), x)]
      app@(App {}) => case spineKey app of
        Just k => let args = snd (unwindApp app) in
          zipWith (\i, arg => (Right (k, i), arg)) [0 .. length args] args
        Nothing => []
      _ => []

||| Extract `Equal lhs rhs` field types structurally from a constructor's `Pi`
||| telescope, closing earlier binder references either neutrally (`MN Kx pos`,
||| preserving `Nothing` on binders/delays/metas/dotted terms) or via an
||| instantiated substitution `σ`.
public export
data CloseMode = CloseNeutral | CloseSubst (IntMap ClosedTerm)

closeNeutral : Nat -> Term vs -> Maybe ClosedTerm
closeNeutral d (Local _ _ k _) = (\p => Ref EmptyFC Bound (MN (known Kx) (cast p))) <$> binderPos d k
closeNeutral _ (Ref fc nt n) = Just (Ref fc nt n)
closeNeutral d (App fc f a) = [| App (pure fc) (closeNeutral d f) (closeNeutral d a) |]
closeNeutral d (As fc u a p) = [| As (pure fc) (pure u) (closeNeutral d a) (closeNeutral d p) |]
closeNeutral _ (Erased fc Placeholder) = Just (Erased fc Placeholder)
closeNeutral _ (Erased fc Impossible) = Just (Erased fc Impossible)
closeNeutral _ (PrimVal fc c) = Just (PrimVal fc c)
closeNeutral _ (TType fc u) = Just (TType fc u)
closeNeutral d (TDelayed fc r t) = TDelayed fc r <$> closeNeutral d t
closeNeutral _ _ = Nothing

public export
ctorEqWitnessesWith : (skipErased : Bool) -> CloseMode -> ClosedTerm -> List (ClosedTerm, ClosedTerm)
ctorEqWitnessesWith skipErased mode = go 0 []
  where
    closePair : {0 vs : Scope} -> Nat -> SubstEnv vs [] -> Term vs -> Term vs -> Maybe (ClosedTerm, ClosedTerm)
    closePair d σ@_ lhs rhs = case mode of
      CloseNeutral => [| MkPair (closeNeutral d lhs) (closeNeutral d rhs) |]
      CloseSubst _ => Just (instantiateAll σ lhs, instantiateAll σ rhs)

    witness : {0 vs : Scope} -> Nat -> SubstEnv vs [] -> Term vs -> Maybe (ClosedTerm, ClosedTerm)
    witness d σ@_ (App _ (App _ h lhs) rhs) = do
      (Ref _ nt (NS ns n), args) <- pure (unwindApp h) | _ => Nothing
      guard (ns == builtinNS && elem n [knownUN KEqual, knownUN KHomoEq, knownUN KHeteroEq])
      guard (case nt of TyCon _ => True; Func => True; _ => False)
      guard (case args of [_] => True; [_, _] => True; _ => False)
      closePair d σ lhs rhs
    witness _ _ _ = Nothing

    go : {0 vs : Scope} -> Nat -> SubstEnv vs [] -> Term vs -> List (ClosedTerm, ClosedTerm)
    go pos σ@_ (Bind _ _ (Pi _ rig _ dom) sc) =
      let v = case mode of
                CloseNeutral => Erased EmptyFC Placeholder
                CloseSubst bMap => fromMaybe (Erased EmptyFC Placeholder) (IntMap.lookup (cast pos) bMap)
          rest = go (S pos) (v :: σ) sc
      in if skipErased && isErased rig then rest else maybe rest (:: rest) (witness pos σ dom)
    go _ _ _ = []

public export
ctorEqWitnesses : ClosedTerm -> List (ClosedTerm, ClosedTerm)
ctorEqWitnesses = ctorEqWitnessesWith False CloseNeutral

public export
instCtorEqWitnesses : IntMap ClosedTerm -> ClosedTerm -> List (ClosedTerm, ClosedTerm)
instCtorEqWitnesses bMap = ctorEqWitnessesWith True (CloseSubst bMap)

||| Extract the positional erased-binder mask directly from a constructor's
||| `Pi` telescope (`isErased rig` for each `Pi` binder in source order).
public export
ctorErasedMask : Term vs -> List Bool
ctorErasedMask (Bind _ _ (Pi _ rig _ _) sc) = isErased rig :: ctorErasedMask sc
ctorErasedMask _ = []

||| Per non-erased constructor field, `True` iff its type depends only on binders
||| appearing bare in `unchanged` return slots, absent from changing return slots,
||| with domains depending only on such fixed binders.
export
unchangedCtorFieldMask : NatSet -> ClosedTerm -> List Bool
unchangedCtorFieldMask unchanged cTy = fieldMask (refineFixed (peelPiBinders 0 cTy cand) NatSet.empty 0 cTy) 0 cTy
  where
    freeBinders : Nat -> Term vs -> NatSet
    freeBinders d tm = foldl (\s, db => maybe s (flip NatSet.insert s) (binderPos d db)) NatSet.empty (freeIndicesTerm 0 tm)
    allIn : NatSet -> NatSet -> Bool
    allIn allowed used = all (flip NatSet.elem allowed) (NatSet.toList used)
    cand : {0 vs : Scope} -> Nat -> Term vs -> NatSet
    cand d ret =
      let (_, ok, bad) = foldl (\(i, g, b), arg =>
            if NatSet.elem i unchanged
              then (S i, case stripWrap arg of Local _ _ db _ => maybe g (flip NatSet.insert g) (binderPos d db); _ => g, b)
              else (S i, g, NatSet.union (freeBinders d arg) b)) (0, NatSet.empty, NatSet.empty) (snd (unwindApp (stripWrap ret)))
      in foldl (\s, bp => if NatSet.elem bp bad then s else NatSet.insert bp s) NatSet.empty (NatSet.toList ok)
    refineFixed : {0 vs : Scope} -> NatSet -> NatSet -> Nat -> Term vs -> NatSet
    refineFixed c acc d (Bind _ _ (Pi _ _ _ dom) sc) =
      refineFixed c (if NatSet.elem d c && allIn acc (freeBinders d dom) then NatSet.insert d acc else acc) (S d) sc
    refineFixed _ acc _ _ = acc
    fieldMask : {0 vs : Scope} -> NatSet -> Nat -> Term vs -> List Bool
    fieldMask fx d (Bind _ _ (Pi _ rig _ dom) sc) =
      if isErased rig then fieldMask fx (S d) sc else allIn fx (freeBinders d dom) :: fieldMask fx (S d) sc
    fieldMask _ _ _ = []

||| Compare a `Nat` constructor (`Z`/`S`) against a nonnegative integer literal.
public export
natConVsInt : {0 vs : Scope} -> Name -> List (Term vs) -> Integer -> Maybe (Either Bool (Term vs, Integer))
natConVsInt cn args n =
  if n < 0 then Nothing
  else case (classifyDataCon cn, args) of
    (Just DCZ, [])  => Just (Left (n == 0))
    (Just DCS, [p]) => Just (if n == 0 then Left False else Right (p, n - 1))
    _              => Nothing

||| Extract the rigid head descriptor of an application spine (`TyCon` or `DataCon`).
spineHeadDesc : Term vs -> Maybe (Either (Name, Nat) (Name, Int, Nat))
spineHeadDesc (As _ _ _ p)            = spineHeadDesc p
spineHeadDesc (App _ f _)             = spineHeadDesc f
spineHeadDesc (Ref _ (TyCon a) n)     = Just (Left (n, a))
spineHeadDesc (Ref _ (DataCon i a) n) = Just (Right (n, i, a))
spineHeadDesc _                       = Nothing

data Heads = SameHeads | DistinctHeads | OpenHeads

headsOf : Term vs -> Term ws -> Heads
headsOf f g = case (spineHeadDesc f, spineHeadDesc g) of
  (Just p, Just q) => if p == q then SameHeads else DistinctHeads
  _ => OpenHeads

-- Supplying a lambda's arguments preserves a rigid result head. An
-- unknown family, even under a binder, establishes no contradiction.
public export
appliedFamily : Term vs -> Maybe Name
appliedFamily (Bind _ _ (Lam {}) sc) = appliedFamily sc
appliedFamily tm = case spineHeadDesc tm of
  Just (Left (n, _)) => Just n
  _ => Nothing

primitiveClash : PrimType -> Term vs -> Bool
primitiveClash _ (Bind _ _ (Pi {}) _) = True
primitiveClash c t = case spineHeadDesc t of
  Just (Left (n, _)) => isConstantType n /= Just c
  Just (Right _) => True
  Nothing => False

natLitConflict : Integer -> Term ws -> Bool
natLitConflict n (As _ _ _ p) = natLitConflict n p
natLitConflict n (App _ (Ref _ Func f) (PrimVal _ (BI m))) =
  case naturalOperationNamed f of
    Just OfInteger => if m >= 0 then n /= m else False
    _              => False
natLitConflict n (PrimVal _ (BI m)) = n /= m
natLitConflict n (Ref _ (DataCon _ _) vn) =
  if n < 0 then False
  else case classifyDataCon vn of
    Just DCZ => n /= 0
    Just DCS => True
    _        => False
natLitConflict n (App _ (Ref _ (DataCon _ _) vn) vArg) =
  if n < 0 then False
  else case classifyDataCon vn of
    Just DCS => if n == 0 then True else natLitConflict (n - 1) vArg
    _        => False
natLitConflict _ t = case spineHeadDesc t of Just (Left _) => True; _ => False

-- A rigid contradiction under `ExcludeConstructor` licenses dropping a GADT
-- branch; `Compat` additionally peels `OfInteger`, compares `Local` indices,
-- compares `Lam` bodies, ignores `TDelayed` reason differences, and treats
-- `TDelayed` vs `TyCon` and unequal spine lengths as conflicting.
public export
data ClashMode = ExcludeConstructor | Compat

public export
conflict : {0 vs, ws : Scope} -> ClashMode -> Term vs -> Term ws -> Bool
conflict d (As _ _ _ p) val = conflict d p val
conflict d pat (As _ _ _ v) = conflict d pat v
conflict Compat (App _ (Ref _ Func f) n@(PrimVal _ (BI i))) val =
  case naturalOperationNamed f of
    Just OfInteger => if i >= 0 then conflict Compat n val else False
    _              => False
conflict Compat pat (App _ (Ref _ Func f) n@(PrimVal _ (BI i))) =
  case naturalOperationNamed f of
    Just OfInteger => if i >= 0 then conflict Compat pat n else False
    _              => False
conflict _ (Erased _ _) _ = False
conflict _ _ (Erased _ _) = False
conflict ExcludeConstructor (TDelayed _ r a) (TDelayed _ s b) = r == s && conflict ExcludeConstructor a b
conflict Compat             (TDelayed _ _ a) (TDelayed _ _ b) = conflict Compat a b
conflict Compat             (TDelayed {})    t = case spineHeadDesc t of Just (Left _) => True; _ => False
conflict Compat             t (TDelayed {})    = case spineHeadDesc t of Just (Left _) => True; _ => False
conflict d (Bind _ _ (Pi _ _ _ a) b) (Bind _ _ (Pi _ _ _ c) e) = conflict d a c || conflict d b e
conflict _ (Bind _ _ (Pi {}) _) (Ref _ (DataCon _ _) _) = True
conflict _ (Ref _ (DataCon _ _) _) (Bind _ _ (Pi {}) _) = True
conflict _ (Bind _ _ (Pi {}) _) (PrimVal {}) = True
conflict _ (PrimVal {}) (Bind _ _ (Pi {}) _) = True
conflict ExcludeConstructor (Bind _ _ (Pi {}) _) (TType {}) = True
conflict Compat             (Bind _ _ (Pi {}) _) t = isJust (spineHeadDesc t)
conflict Compat             t (Bind _ _ (Pi {}) _) = isJust (spineHeadDesc t)
conflict Compat             (Bind _ _ (Lam {}) a) (Bind _ _ (Lam {}) b) = conflict Compat a b
conflict ExcludeConstructor (Bind _ _ (Lam {}) sc) (Ref _ (TyCon _) n) = maybe False (/= n) (appliedFamily sc)
conflict ExcludeConstructor (Ref _ (TyCon _) n) (Bind _ _ (Lam {}) sc) = maybe False (/= n) (appliedFamily sc)
conflict ExcludeConstructor (Bind _ _ (Lam {}) _) (PrimVal {}) = True
conflict Compat             (Local _ _ i _) (Local _ _ j _) = i /= j
conflict d (App _ f a) (App _ g b) = case headsOf f g of
  DistinctHeads => True
  OpenHeads     => False
  SameHeads     => conflict d f g || conflict d a b
conflict Compat (App _ f _) g@(Ref _ (TyCon _) _) = case headsOf f g of DistinctHeads => True; SameHeads => True; OpenHeads => False
conflict Compat f@(Ref _ (TyCon _) _) (App _ g _) = case headsOf f g of DistinctHeads => True; SameHeads => True; OpenHeads => False
conflict Compat (App _ f _) g@(Ref _ (DataCon _ _) _) = case headsOf f g of DistinctHeads => True; SameHeads => True; OpenHeads => False
conflict Compat f@(Ref _ (DataCon _ _) _) (App _ g _) = case headsOf f g of DistinctHeads => True; SameHeads => True; OpenHeads => False
conflict _ (PrimVal _ (BI n)) (PrimVal _ (BI m)) = n /= m
conflict _ (PrimVal _ (BI _)) (PrimVal {})       = True
conflict _ (PrimVal {})       (PrimVal _ (BI _)) = True
conflict _ (PrimVal _ (BI n)) val = natLitConflict n val
conflict _ pat (PrimVal _ (BI n)) = natLitConflict n pat
conflict _ (PrimVal _ (Db _)) (PrimVal _ (Db _)) = False
conflict _ (PrimVal _ c1) (PrimVal _ c2) = c1 /= c2
conflict ExcludeConstructor (TType {}) (PrimVal _ (PrT _)) = True
conflict ExcludeConstructor (PrimVal _ (PrT _)) (TType {}) = True
conflict _ (PrimVal _ (PrT c)) t = primitiveClash c t
conflict _ t (PrimVal _ (PrT c)) = primitiveClash c t
conflict _ (PrimVal {}) t = isJust (spineHeadDesc t)
conflict _ t (PrimVal {}) = isJust (spineHeadDesc t)
conflict ExcludeConstructor (TType {}) (Ref _ (DataCon _ _) _) = True
conflict ExcludeConstructor (Ref _ (DataCon _ _) _) (TType {}) = True
conflict _ p v = case headsOf p v of DistinctHeads => True; _ => False

public export
rigidConflict : {0 vs, ws : Scope} -> Term vs -> Term ws -> Bool
rigidConflict = conflict ExcludeConstructor

||| Whether two terms may be equal. False is a proof that the sides differ, on
||| which a cast tests its value; everything stuck, open, delayed or erased is True.
public export
termCompat : {0 vs, ws : Scope} -> Term vs -> Term ws -> Bool
termCompat pat val = not (conflict Compat pat val)
