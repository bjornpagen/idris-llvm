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
import Data.List
import Data.Maybe
import Data.String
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

mutual
  public export
  termSize : Term vars -> Nat
  termSize (Meta _ _ _ args)     = S (termSizeList args)
  termSize (Bind _ _ b sc)       = S (termSizeB b + termSize sc)
  termSize (App _ f a)           = S (termSize f + termSize a)
  termSize (As _ _ _ p)          = S (termSize p)
  termSize (TDelayed _ _ t)      = S (termSize t)
  termSize (TDelay _ _ ty a)     = S (termSize ty + termSize a)
  termSize (TForce _ _ t)        = S (termSize t)
  termSize _                     = 1

  termSizeB : Binder (Term vars) -> Nat
  termSizeB (Let _ _ v t) = termSize v + termSize t; termSizeB (PLet _ _ v t) = termSize v + termSize t
  termSizeB (Lam _ _ _ t) = termSize t; termSizeB (Pi _ _ _ t) = termSize t
  termSizeB (PVar _ _ _ t) = termSize t; termSizeB (PVTy _ _ t) = termSize t

  termSizeList : List (Term vars) -> Nat
  termSizeList [] = 0; termSizeList (t :: ts) = termSize t + termSizeList ts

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
  freeVars m d (As _ _ _ p)           acc = freeVars m d p acc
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

rigTag : RigCount -> String
rigTag r = if isErased r then "0" else if isLinear r then "1" else "w"

-- A prefix tree in preorder. Each constructor has a fixed arity except
-- Meta, which carries its own length. A match of one whole tree inside
-- another is therefore a subterm, even for indices and string literals.
public export
data KeyNode = Form String | Bound Nat | GlobalRef Name | MetaHead Name Nat | Literal Constant

keyTag : KeyNode -> Nat
keyTag (Form _)       = 0
keyTag (Bound _)      = 1
keyTag (GlobalRef _)  = 2
keyTag (MetaHead _ _) = 3
keyTag (Literal _)    = 4

keyOrder : KeyNode -> KeyNode -> Ordering
keyOrder (Form x) (Form y) = compare x y
keyOrder (Bound x) (Bound y) = compare x y
keyOrder (GlobalRef x) (GlobalRef y) = compare x y
keyOrder (MetaHead x n) (MetaHead y m) = compare (x, n) (y, m)
keyOrder (Literal x) (Literal y) = compare x y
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
  structural (Ref _ _ n) rest = GlobalRef n :: rest
  structural (Meta _ n _ xs) rest = MetaHead n (length xs) :: arguments xs rest
  structural (Bind _ _ b sc) rest = binding b (structural sc rest)
  structural (App _ f x) rest = Form "app" :: structural f (structural x rest)
  structural (As _ _ _ t) rest = structural t rest
  structural (TDelayed _ r t) rest = Form "delayed" :: Form (show r) :: structural t rest
  structural (TDelay _ _ ty x) rest = Form "delay" :: structural ty (structural x rest)
  structural (TForce _ _ t) rest = Form "force" :: structural t rest
  structural (PrimVal _ c) rest = Literal c :: rest
  structural (Erased _ (Dotted t)) rest = structural t rest
  structural (Erased _ _) rest = Form "_" :: rest
  structural (TType _ _) rest = Form "type" :: rest

  binding : Binder (Term vars) -> List KeyNode -> List KeyNode
  binding (Pi _ r _ t) rest = Form "pi" :: Form (rigTag r) :: structural t rest
  binding (Lam _ r _ t) rest = Form "lam" :: Form (rigTag r) :: structural t rest
  binding (Let _ r x t) rest = Form "let" :: Form (rigTag r) :: structural x (structural t rest)
  binding (PLet _ r x t) rest = Form "plet" :: Form (rigTag r) :: structural x (structural t rest)
  binding (PVar _ r _ t) rest = Form "pvar" :: Form (rigTag r) :: structural t rest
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

outerIndexRef : {0 ss : Scope} -> Term ss -> Maybe Nat
outerIndexRef tm = case stripWrap tm of
  Local _ _ outIdx _      => Just outIdx
  Ref _ Bound (MN _ outI) => if outI >= 0 then Just (cast outI) else Nothing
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

public export
meeting : ClosedTerm -> ClosedTerm -> Meeting
meeting ctorTy valTy = peelPiBinders 0 ctorTy (\d, ret => meet d ret valTy)
  where
    sameConstructor : {0 bs : Scope} -> Term bs -> ClosedTerm -> Bool
    sameConstructor (App _ f _) (App _ g _) = sameConstructor f g
    sameConstructor (Ref _ (TyCon _) x) (Ref _ (TyCon _) y) = x == y
    sameConstructor (Ref _ (DataCon tx _) x) (Ref _ (DataCon ty _) y) = tx == ty && x == y
    sameConstructor _ _ = False

    split : {0 bs : Scope} -> Nat -> Term bs -> ClosedTerm -> List (Nat, Nat, Name, Nat, Nat)
    split k pat val = case (unwindApp pat, outerIndexRef val) of
      ((Ref _ (DataCon _ _) cn, args), Just idx) =>
        mapMaybe (\(ai, a) => case a of
          Local _ _ i _ => (\bp => (idx, bp, cn, ai, length args)) <$> binderPos k i
          _             => Nothing) (zip [0 .. length args] args)
      _ => []

    meet : {0 bs : Scope} -> Nat -> Term bs -> ClosedTerm -> Meeting
    meet _ _ (Erased _ _)            = MkMeeting [] []
    meet k (As _ _ _ p) val          = meet k p val
    meet k pat (As _ _ _ v)          = meet k pat v
    meet k (Local _ _ i _) val       = MkMeeting (maybe [] (\bp => [(bp, val)]) (binderPos k i)) []
    meet k (TDelayed _ r a) (TDelayed _ s b) = if r == s then meet k a b else MkMeeting [] []
    meet k (App _ f a) (App _ g b)   = if sameConstructor f g then meet k f g <+> meet k a b else MkMeeting [] []
    meet k pat val                   = MkMeeting [] (split k pat val)

||| The binders an outer index, or a term over some, stands for.
export
indexLinks : Meeting -> List (Nat, Either Nat ClosedTerm)
indexLinks met = mapMaybe (\(bp, val) => (bp,) <$> maybe (toMaybe (hasIdx val) (Right val)) (Just . Left) (outerIndexRef val)) met.binds
  where
    hasIdx : ClosedTerm -> Bool
    hasIdx (Ref _ Bound (MN _ k)) = k >= 0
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
    peelSucc d (App _ (Ref _ (DataCon _ _) cn) arg) = case knownRoot (dropAllNS cn) of Just KS => peelSucc (S d) arg; _ => Nothing
    peelSucc d (As _ _ _ p)                         = peelSucc d p
    peelSucc d tm                                   = (, d) <$> outerIndexRef tm

||| Extract outer variable equalities implied by unifying two terms under
||| constructor injectivity (e.g. `Found x` and `Found y` yield `(x, y)`).
public export covering
injectiveEqualities : {0 ss : Scope} -> Term ss -> Term ss -> List (Nat, Nat)
injectiveEqualities raw1 raw2 = case (stripWrap raw1, stripWrap raw2) of
  (TDelayed _ _ a, TDelayed _ _ b) => injectiveEqualities a b
  (t1, t2) => case (outerIndexRef t1, outerIndexRef t2) of
    (Just i1, Just i2) => if i1 == i2 then [] else [(i1, i2), (i2, i1)]
    _ => case (unwindApp t1, unwindApp t2) of
      ((Ref _ (DataCon tag1 _) n1, as1), (Ref _ (DataCon tag2 _) n2, as2)) =>
        if tag1 == tag2 && n1 == n2 && length as1 == length as2 then concat (zipWith injectiveEqualities as1 as2) else []
      ((Ref _ (TyCon _) n1, as1), (Ref _ (TyCon _) n2, as2)) =>
        if n1 == n2 && length as1 == length as2 then concat (zipWith injectiveEqualities as1 as2) else []
      _ => []

||| Outer indices that are equal because one binder stands for both (`Refl` at
||| `Found x = Found y` yields `(x, y)`).
public export covering
equalities : Meeting -> List (Nat, Nat)
equalities met = go met.binds
  where
    go : List (Nat, ClosedTerm) -> List (Nat, Nat)
    go [] = []
    go ((bp, t) :: rest) = concatMap (\(other, u) => if bp == other then injectiveEqualities t u else []) rest ++ go rest

||| Extract `Equal lhs rhs` field types from a constructor's Pi telescope,
||| expressing references to earlier constructor binders `j` as `Ref Bound (MN Kx j)`.
public export covering
ctorEqWitnesses : ClosedTerm -> List (ClosedTerm, ClosedTerm)
ctorEqWitnesses = go 0 []
  where
    closeEarlier : {0 vs : Scope} -> Nat -> List ClosedTerm -> Term vs -> Maybe ClosedTerm
    closeEarlier d env (Local _ _ k _) =
      if k >= d then getAt (minus k d) env else Nothing
    closeEarlier d env (Ref fc nt n) = Just (Ref fc nt n)
    closeEarlier d env (App fc f a) = [| App (pure fc) (closeEarlier d env f) (closeEarlier d env a) |]
    closeEarlier d env (As fc u a p) = [| As (pure fc) (pure u) (closeEarlier d env a) (closeEarlier d env p) |]
    closeEarlier _ _ (Erased fc Placeholder) = Just (Erased fc Placeholder)
    closeEarlier _ _ (Erased fc Impossible) = Just (Erased fc Impossible)
    closeEarlier _ _ (PrimVal fc c) = Just (PrimVal fc c)
    closeEarlier _ _ (TType fc u) = Just (TType fc u)
    closeEarlier d env (TDelayed fc r t) = TDelayed fc r <$> closeEarlier d env t
    closeEarlier _ _ _ = Nothing

    isEqName : Name -> Bool
    isEqName tn =
      elem tn [NS builtinNS (knownUN KEqual), NS builtinNS (knownUN KHomoEq), NS builtinNS (knownUN KHeteroEq)]

    eqSides : {0 vs : Scope} -> Term vs -> Maybe (Term vs, Term vs)
    eqSides dom = case unwindApp dom of
      (Ref _ nt tn, args) => case (nt, isEqName tn, args) of
        (TyCon _, True, [_, _, l, r]) => Just (l, r)
        (Func,    True, [_, _, l, r]) => Just (l, r)
        (TyCon _, True, [_, l, r])    => Just (l, r)
        (Func,    True, [_, l, r])    => Just (l, r)
        _                             => Nothing
      _ => Nothing

    go : {0 vs : Scope} -> Nat -> List ClosedTerm -> Term vs -> List (ClosedTerm, ClosedTerm)
    go pos env (Bind _ _ (Pi _ _ _ dom) sc) =
      let here = case eqSides dom of
                   Just (lhs, rhs) =>
                     maybe [] (\p => [p]) [| MkPair (closeEarlier 0 env lhs) (closeEarlier 0 env rhs) |]
                   Nothing => []
      in here ++ go (S pos) (Ref EmptyFC Bound (MN (known Kx) (cast pos)) :: env) sc
    go _ _ _ = []

||| Compare a `Nat` constructor (`Z`/`S`) against a nonnegative integer literal.
public export
natConVsInt : {0 vs : Scope} -> Name -> List (Term vs) -> Integer -> Maybe (Either Bool (Term vs, Integer))
natConVsInt cn args n =
  if n < 0 then Nothing
  else case (knownRoot (dropAllNS cn), args) of
    (Just KZ, [])  => Just (Left (n == 0))
    (Just KS, [p]) => Just (if n == 0 then Left False else Right (p, n - 1))
    _              => Nothing

headKind : {0 ws : Scope} -> Term ws -> Maybe Nat
headKind (Ref _ (TyCon _) _)     = Just 0
headKind (Ref _ (DataCon _ _) _) = Just 1
headKind (PrimVal _ _)           = Just 2
headKind (Bind _ _ (Pi {}) _)    = Just 3
headKind (TDelayed {})           = Just 4
headKind _                       = Nothing

public export
headConflict : {0 ws1, ws2 : Scope} -> Term ws1 -> Term ws2 -> Bool
headConflict a b = case (headKind a, headKind b) of
  (Just x, Just y) => x /= y && (x == 0 || y == 0 || ((x == 2 || y == 2) && x /= 4 && y /= 4))
  _ => False

-- An evaluated natural is its maker applied to a number.
bare : Term vs -> Term vs
bare t = case stripWrap t of
  App _ (Ref _ Func f) n@(PrimVal _ (BI i)) => case naturalOperationNamed f of Just OfInteger => if i >= 0 then n else t; _ => t
  u => u

||| Whether two terms may be equal. False is a proof that the sides differ, on
||| which a cast tests its value; everything stuck, open, delayed or erased is True.
public export covering
termCompat : {0 vs, ws : Scope} -> Term vs -> Term ws -> Bool
termCompat rawP rawV = case (bare rawP, bare rawV) of
  (Erased _ _, _) => True
  (_, Erased _ _) => True
  (TDelayed _ _ a, TDelayed _ _ b) => termCompat a b
  (Bind _ _ (Pi _ _ _ a) b, Bind _ _ (Pi _ _ _ c) d) => termCompat a c && termCompat b d
  (pat, val) => case (unwindApp pat, unwindApp val) of
    ((Ref _ (TyCon _) pn, pArgs), (Ref _ (TyCon _) vn, vArgs)) =>
      pn == vn && all (\(p, v) => termCompat p v) (zip pArgs vArgs)
    ((Ref _ (DataCon _ _) pn, pArgs), (Ref _ (DataCon _ _) vn, vArgs)) =>
      pn == vn && all (\(p, v) => termCompat p v) (zip pArgs vArgs)
    ((Ref _ (DataCon _ _) pn, pArgs), (PrimVal _ (BI n), [])) =>
      case natConVsInt pn pArgs n of
        Just (Left same)       => same
        Just (Right (subP, m)) => termCompat {ws = []} subP (PrimVal EmptyFC (BI m))
        Nothing                => True
    ((PrimVal _ (BI _), []), (Ref _ (DataCon _ _) _, _)) => termCompat val pat
    -- Not a number is itself, though it does not compare equal.
    ((PrimVal _ (Db _), []), (PrimVal _ (Db _), [])) => True
    ((PrimVal _ c1, []), (PrimVal _ c2, [])) => c1 == c2
    -- A primitive type is a constant or a name.
    ((PrimVal _ (PrT c), []), (Ref _ (TyCon _) n, _)) => isConstantType n == Just c
    ((Ref _ (TyCon _) n, _), (PrimVal _ (PrT c), [])) => isConstantType n == Just c
    _ => True

||| Match a constructor's return-type arguments at relevant positions against concrete
||| `tyArgs`, returning `Nothing` when the return pattern conflicts (impossible ctor).
public export covering
binderParamMap : NatSet -> List ClosedTerm -> ClosedTerm -> Maybe (IntMap ClosedTerm)
binderParamMap relPos tyArgs = peel 0
  where
    matchPat : {0 vs : Scope} -> Nat -> Term vs -> ClosedTerm -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)
    matchList : {0 vs : Scope} -> Nat -> List (Term vs) -> List ClosedTerm -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)

    matchNat : {0 ws : Scope} -> (Term ws -> Integer -> Maybe (IntMap ClosedTerm)) ->
               Name -> List (Term ws) -> Integer -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)
    matchNat step cn args n acc = case natConVsInt cn args n of
      Just (Left True)      => Just acc
      Just (Right (sub, m)) => step sub m
      _                     => Nothing

    matchPat depth rawPat rawVal acc = case (stripWrap rawPat, stripWrap rawVal) of
      -- The same binder may occur again under a masked index.
      (_, Erased _ _) => Just acc
      (Local _ _ dbIdx _, val) => maybe (Just acc) (\bp => Just (insert (cast bp) val acc)) (binderPos depth dbIdx)
      (TDelayed _ r a, TDelayed _ s b) => if r == s then matchPat depth a b acc else if compatible r s then Just acc else Nothing
      (pat, val) => case (unwindApp pat, unwindApp val) of
        ((Ref _ (DataCon ptag _) _, pArgs), (Ref _ (DataCon vtag _) _, vArgs)) =>
          if ptag == vtag && length pArgs == length vArgs then matchList depth pArgs vArgs acc else Nothing
        ((Ref _ (TyCon _) pn, pArgs), (Ref _ (TyCon _) vn, vArgs)) =>
          if pn == vn && length pArgs == length vArgs then matchList depth pArgs vArgs acc else Nothing
        ((Ref _ (DataCon _ _) pn, pArgs), (PrimVal _ (BI n), [])) =>
          matchNat (\subP, m => matchPat depth subP (PrimVal EmptyFC (BI m)) acc) pn pArgs n acc
        ((PrimVal _ (BI n), []), (Ref _ (DataCon _ _) vn, vArgs)) =>
          matchNat (\subV, m => matchPat {vs = []} depth (PrimVal EmptyFC (BI m)) subV acc) vn vArgs n acc
        ((PrimVal _ c1, _), (PrimVal _ c2, _)) => if c1 == c2 then Just acc else Nothing
        ((ph, _), (vh, _)) => if headConflict ph vh then Nothing else Just acc

    matchList _ [] [] acc = Just acc
    matchList depth (p :: ps) (v :: vs) acc = matchPat depth p v acc >>= matchList depth ps vs
    matchList _ _ _ acc = Just acc

    go : {0 vs : Scope} -> Nat -> Nat -> List (Term vs) -> List ClosedTerm -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)
    go argIdx depth (rArg :: rest) (v :: vs) acc =
      (if NatSet.elem argIdx relPos then matchPat depth rArg v acc else Just acc) >>= go (S argIdx) depth rest vs
    go _ _ _ _ acc = Just acc

    peel : {0 vs : Scope} -> Nat -> Term vs -> Maybe (IntMap ClosedTerm)
    peel d (Bind _ _ (Pi {}) sc) = peel (S d) sc
    peel d tm = go 0 d (snd (unwindApp (stripWrap tm))) tyArgs empty
