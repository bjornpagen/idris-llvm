-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure TT term inspection, canonical keys, and constructor-pattern unification.
module Front.Lower.Unify

import Algebra
import Core.FC
import Core.Name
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
  termSize (Erased _ (Dotted t)) = S (termSize t)
  termSize _                     = 1

  termSizeB : Binder (Term vars) -> Nat
  termSizeB (Let _ _ v t) = termSize v + termSize t; termSizeB (PLet _ _ v t) = termSize v + termSize t
  termSizeB (Lam _ _ _ t) = termSize t; termSizeB (Pi _ _ _ t) = termSize t
  termSizeB (PVar _ _ _ t) = termSize t; termSizeB (PVTy _ _ t) = termSize t

  termSizeList : List (Term vars) -> Nat
  termSizeList [] = 0; termSizeList (t :: ts) = termSize t + termSizeList ts

data FreeVarMode = FVAll | FVLive

popN : Nat -> NatSet -> NatSet
popN Z     s = s
popN (S k) s = popN k (NatSet.popZ s)

mutual
  -- A strict initializer can need a capture even when its result is unused.
  freeVarsSet : FreeVarMode -> Term vars -> NatSet
  freeVarsSet _ (Local _ _ idx _)      = NatSet.insert idx NatSet.empty
  freeVarsSet m (Meta _ _ _ xs)        = freeVarsList m xs
  freeVarsSet m (Bind _ _ b sc)        =
    NatSet.union (freeVarsBinder m b) (NatSet.popZ (freeVarsSet m sc))
  freeVarsSet m (App _ f a)            = NatSet.union (freeVarsSet m f) (freeVarsSet m a)
  freeVarsSet m (As _ _ _ p)           = freeVarsSet m p
  freeVarsSet m (TDelayed _ _ t)       = freeVarsSet m t
  freeVarsSet FVAll  (TDelay _ _ ty a) = NatSet.union (freeVarsSet FVAll ty) (freeVarsSet FVAll a)
  freeVarsSet FVLive (TDelay _ _ _ a)  = freeVarsSet FVLive a
  freeVarsSet m (TForce _ _ t)         = freeVarsSet m t
  freeVarsSet m (Erased _ (Dotted t))  = freeVarsSet m t
  freeVarsSet _ _                      = NatSet.empty

  freeVarsBinder : FreeVarMode -> Binder (Term vars) -> NatSet
  freeVarsBinder FVAll  (Let _ _ v t) = NatSet.union (freeVarsSet FVAll v) (freeVarsSet FVAll t)
  freeVarsBinder FVAll  (PLet _ _ v t) = NatSet.union (freeVarsSet FVAll v) (freeVarsSet FVAll t)
  freeVarsBinder FVAll  (Lam _ _ _ t) = freeVarsSet FVAll t
  freeVarsBinder FVAll  (Pi _ _ _ t) = freeVarsSet FVAll t
  freeVarsBinder FVAll  (PVar _ _ _ t) = freeVarsSet FVAll t
  freeVarsBinder FVAll  (PVTy _ _ t) = freeVarsSet FVAll t
  freeVarsBinder FVLive (Let _ rig v _) = if isErased rig then NatSet.empty else freeVarsSet FVLive v
  freeVarsBinder FVLive (PLet _ rig v _) = if isErased rig then NatSet.empty else freeVarsSet FVLive v
  freeVarsBinder FVLive (Lam {}) = NatSet.empty
  freeVarsBinder FVLive (Pi _ _ _ dom) = freeVarsSet FVLive dom
  freeVarsBinder FVLive (PVar _ _ _ t) = freeVarsSet FVAll t
  freeVarsBinder FVLive (PVTy _ _ t) = freeVarsSet FVAll t

  freeVarsList : FreeVarMode -> List (Term vars) -> NatSet
  freeVarsList _ []        = NatSet.empty
  freeVarsList m (t :: ts) = NatSet.union (freeVarsSet m t) (freeVarsList m ts)

public export
freeIndicesSet : Nat -> Term vars -> NatSet
freeIndicesSet d tm = popN d (freeVarsSet FVAll tm)

public export
liveFreeIndicesSet : Nat -> Term vars -> NatSet
liveFreeIndicesSet d tm = popN d (freeVarsSet FVLive tm)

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
keyOrder (Literal x@(Db a)) (Literal y@(Db b)) =
  if a == b && not (identicalConstants x y) then compare (1.0 / a) (1.0 / b) else compare a b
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
stripWrap (Erased _ (Dotted p)) = stripWrap p
stripWrap t                     = t

outerIndexRef : {0 ss : Scope} -> Term ss -> Maybe Nat
outerIndexRef tm = case stripWrap tm of
  Local _ _ outIdx _      => Just outIdx
  Ref _ Bound (MN _ outI) => if outI >= 0 then Just (cast outI) else Nothing
  _                       => Nothing

-- Match bare arguments of the same nominal family. Decomposing a type
-- function here would assume that it was injective.
export
indexLinks : ClosedTerm -> ClosedTerm -> List (Nat, Either Nat ClosedTerm)
indexLinks ctor ty = peelPiBinders 0 ctor $ \d, ret =>
  case (unwindApp ret, unwindApp ty) of
    ((Ref _ (TyCon _) x, xs), (Ref _ (TyCon _) y, ys)) =>
      if x == y then mapMaybe (link d) (zip xs ys) else []
    _ => []
  where
    hasIdx : ClosedTerm -> Bool
    hasIdx (Ref _ Bound (MN _ k)) = k >= 0
    hasIdx (App _ f a) = hasIdx f || hasIdx a
    hasIdx (As _ _ _ p) = hasIdx p
    hasIdx (Erased _ (Dotted p)) = hasIdx p
    hasIdx (TDelayed _ _ t) = hasIdx t
    hasIdx _ = False

    link : {0 vs : Scope} -> Nat -> (Term vs, ClosedTerm) -> Maybe (Nat, Either Nat ClosedTerm)
    link n (Local _ _ i _, val) =
      case outerIndexRef val of
        Just idx => map (\bp => (bp, Left idx)) (binderPos n i)
        Nothing  => if hasIdx val then map (\bp => (bp, Right val)) (binderPos n i) else Nothing
    link _ _ = Nothing

||| Match a constructor's return type against a scrutinee type (supporting both
||| `Local` and `Ref Bound (MN Kx i)`) to map outer indices to `(ctorBinderPos, succDepth)`.
public export
collectCtorRefinements : ClosedTerm -> Term vars -> List (Nat, Nat, Nat)
collectCtorRefinements ctorTy scrutTy = peelPiBinders 0 ctorTy (\d, retPat => matchPat d retPat scrutTy)
  where
    peelSucc : {0 ss : Scope} -> Nat -> Term ss -> Maybe (Nat, Nat)
    peelSucc d (App _ (Ref _ (DataCon _ _) cn) arg) = case knownRoot (dropAllNS cn) of Just KS => peelSucc (S d) arg; _ => Nothing
    peelSucc d (As _ _ _ p)                         = peelSucc d p
    peelSucc d (Erased _ (Dotted p))                = peelSucc d p
    peelSucc d tm                                   = (\outIdx => (outIdx, d)) <$> outerIndexRef tm

    matchPat : {0 bs, ss : Scope} -> Nat -> Term bs -> Term ss -> List (Nat, Nat, Nat)
    matchPat k (Local _ _ dbIdx _) t2 =
      case (binderPos k dbIdx, peelSucc 0 t2) of
        (Just bp, Just (outIdx, d)) => [(outIdx, bp, d)]
        _                           => []
    matchPat k (App _ f1 a1) (App _ f2 a2) = matchPat k f1 f2 ++ matchPat k a1 a2
    matchPat k (As _ _ _ p1) t2            = matchPat k p1 t2
    matchPat k t1 (As _ _ _ p2)            = matchPat k t1 p2
    matchPat k (Erased _ (Dotted p1)) t2   = matchPat k p1 t2
    matchPat k t1 (Erased _ (Dotted p2))   = matchPat k t1 p2
    matchPat _ _ _                         = []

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

||| Match a constructor's return type against a scrutinee type to collect outer
||| variable equalities implied by repeated constructor binders (e.g. `Refl`
||| matching `Found x = Found y` yields `(x, y)` by constructor injectivity).
public export covering
collectCtorEqualities : ClosedTerm -> Term vars -> List (Nat, Nat)
collectCtorEqualities ctorTy scrutTy =
  pairEqual (peelPiBinders 0 ctorTy (\d, retPat => matchBinds d retPat scrutTy))
  where
    matchBinds : {0 bs, ss : Scope} -> Nat -> Term bs -> Term ss -> List (Nat, Term ss)
    matchBinds k raw1 raw2 = case (stripWrap raw1, stripWrap raw2) of
      (Local _ _ dbIdx _, t2) => maybe [] (\bp => [(bp, t2)]) (binderPos k dbIdx)
      (App _ f1 a1, App _ f2 a2) => matchBinds k f1 f2 ++ matchBinds k a1 a2
      _ => []

    pairEqual : {0 ss : Scope} -> List (Nat, Term ss) -> List (Nat, Nat)
    pairEqual [] = []
    pairEqual ((bp, t1) :: rs) =
      concatMap (\(bp2, t2) => if bp == bp2 then injectiveEqualities t1 t2 else []) rs ++ pairEqual rs

||| Extract `Equal lhs rhs` field types from a constructor's Pi telescope,
||| expressing references to earlier constructor binders `j` as `Ref Bound (MN Kx j)`
||| (adjusted by `- skipped`). Only keeps equalities whose referenced binders all
||| survive `skipped`.
public export covering
ctorEqWitnesses : Nat -> ClosedTerm -> List (ClosedTerm, ClosedTerm)
ctorEqWitnesses skipped = go 0 []
  where
    closeEarlier : {0 vs : Scope} -> Nat -> List (Maybe ClosedTerm) -> Term vs -> Maybe ClosedTerm
    closeEarlier d env (Local _ _ k _) =
      if k >= d then join (getAt (minus k d) env) else Nothing
    closeEarlier d env (Ref fc nt n) = Just (Ref fc nt n)
    closeEarlier d env (App fc f a) = [| App (pure fc) (closeEarlier d env f) (closeEarlier d env a) |]
    closeEarlier d env (As fc u a p) = [| As (pure fc) (pure u) (closeEarlier d env a) (closeEarlier d env p) |]
    closeEarlier d env (Erased fc (Dotted p)) = Erased fc . Dotted <$> closeEarlier d env p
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

    go : {0 vs : Scope} -> Nat -> List (Maybe ClosedTerm) -> Term vs -> List (ClosedTerm, ClosedTerm)
    go pos env (Bind _ _ (Pi _ _ _ dom) sc) =
      let refHere = if pos >= skipped
                      then Just (Ref EmptyFC Bound (MN (known Kx) (cast (minus pos skipped))))
                      else Nothing
          here = case eqSides dom of
                   Just (lhs, rhs) =>
                     maybe [] (\p => [p]) [| MkPair (closeEarlier 0 env lhs) (closeEarlier 0 env rhs) |]
                   Nothing => []
      in here ++ go (S pos) (refHere :: env) sc
    go _ _ _ = []

||| Match a constructor's return type against a closed scrutinee type to recover
||| instantiated static type arguments for erased constructor binders.
public export
collectCtorStaticBinds : ClosedTerm -> ClosedTerm -> List (Nat, ClosedTerm)
collectCtorStaticBinds ctorTy scrutTy = peelPiBinders 0 ctorTy (\d, retPat => matchSt d retPat scrutTy)
  where
    -- Only matching injective heads let us project a static binder.
    -- A stuck type family application gives no evidence about its arguments.
    sameConstructor : {0 bs : Scope} -> Term bs -> ClosedTerm -> Bool
    sameConstructor (App _ f _) (App _ g _) = sameConstructor f g
    sameConstructor (Ref _ (TyCon _) x) (Ref _ (TyCon _) y) = x == y
    sameConstructor (Ref _ (DataCon tx _) x) (Ref _ (DataCon ty _) y) = tx == ty && x == y
    sameConstructor _ _ = False

    matchSt : {0 bs : Scope} -> Nat -> Term bs -> ClosedTerm -> List (Nat, ClosedTerm)
    matchSt k (As _ _ _ p1) t2                 = matchSt k p1 t2
    matchSt k t1 (As _ _ _ p2)                 = matchSt k t1 p2
    matchSt k (Erased _ (Dotted p1)) t2        = matchSt k p1 t2
    matchSt k t1 (Erased _ (Dotted p2))        = matchSt k t1 p2
    matchSt _ _ (Erased _ _)                   = []
    matchSt k (Local _ _ dbIdx _) t2           = maybe [] (\bp => [(bp, t2)]) (binderPos k dbIdx)
    matchSt k (TDelayed _ r a) (TDelayed _ s b) = if r == s then matchSt k a b else []
    matchSt k (App _ f1 a1) (App _ f2 a2)      =
      if sameConstructor f1 f2 then matchSt k f1 f2 ++ matchSt k a1 a2 else []
    matchSt _ _ _                              = []

||| Reverse constructor-extraction refinement: outer runtime variable `rtIdx`
||| matched constructor `ctorName` at `cTy` argument index `argIdx` containing binder `bPos`.
public export
collectCtorExtractions : ClosedTerm -> Term vars -> List (Nat, Nat, Name, Nat, Nat)
collectCtorExtractions ctorTy scrutTy = peelPiBinders 0 ctorTy (\d, retPat => matchEx d retPat scrutTy)
  where
    scanArgs : {0 bs : Scope} -> Nat -> Nat -> Name -> Nat -> Nat -> List (Term bs) -> List (Nat, Nat, Name, Nat, Nat)
    scanArgs _ _ _ _ _ [] = []
    scanArgs k rtIdx cn totalN ai (a :: as) =
      let rest = scanArgs k rtIdx cn totalN (S ai) as in
      case a of
        Local _ _ dbIdx _ => maybe rest (\bp => (rtIdx, bp, cn, ai, totalN) :: rest) (binderPos k dbIdx)
        _                 => rest

    matchEx : {0 bs, ss : Scope} -> Nat -> Term bs -> Term ss -> List (Nat, Nat, Name, Nat, Nat)
    matchEx k (As _ _ _ p1) t2            = matchEx k p1 t2
    matchEx k t1 (As _ _ _ p2)            = matchEx k t1 p2
    matchEx k (Erased _ (Dotted p1)) t2   = matchEx k p1 t2
    matchEx k t1 (Erased _ (Dotted p2))   = matchEx k t1 p2
    matchEx k (App _ f1 a1) (App _ f2 a2) = matchEx k f1 f2 ++ matchEx k a1 a2
    matchEx k t1@(App {}) t2 =
      case (unwindApp t1, outerIndexRef t2) of
        ((Ref _ (DataCon _ _) cn, cArgs@(_ :: _)), Just rtIdx) => scanArgs k rtIdx cn (length cArgs) 0 cArgs
        _ => []
    matchEx _ _ _ = []

||| Three-state index compatibility separating proved constructor/literal
||| disjointness, proved syntactic match, and open/unevaluated comparisons.
public export
data IndexCompat = IdxDisjoint | IdxMatch | IdxUnknown

public export
Eq IndexCompat where
  IdxDisjoint == IdxDisjoint = True
  IdxMatch    == IdxMatch    = True
  IdxUnknown  == IdxUnknown  = True
  _           == _           = False

public export
andCompat : IndexCompat -> IndexCompat -> IndexCompat
andCompat IdxDisjoint _           = IdxDisjoint
andCompat _           IdxDisjoint = IdxDisjoint
andCompat IdxMatch    IdxMatch    = IdxMatch
andCompat _           _           = IdxUnknown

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

||| Pure three-state structural compatibility between two terms.
public export covering
termCompat : {0 vs, ws : Scope} -> Term vs -> Term ws -> IndexCompat
termCompat rawP rawV = case (stripWrap rawP, stripWrap rawV) of
  (Erased _ _, _) => IdxUnknown
  (_, Erased _ _) => IdxUnknown
  (TDelayed _ r1 a, TDelayed _ r2 b) =>
    if r1 == r2 then termCompat a b else if compatible r1 r2 then IdxUnknown else IdxDisjoint
  (pat, val) => case (unwindApp pat, unwindApp val) of
    ((Ref _ (TyCon _) pn, pArgs), (Ref _ (TyCon _) vn, vArgs)) =>
      if pn == vn && length pArgs == length vArgs then listCompat pArgs vArgs else IdxDisjoint
    ((Ref _ (DataCon ptag _) pn, pArgs), (Ref _ (DataCon vtag _) vn, vArgs)) =>
      if ptag == vtag && pn == vn && length pArgs == length vArgs then listCompat pArgs vArgs else IdxDisjoint
    ((Ref _ (DataCon _ _) pn, pArgs), (PrimVal _ (BI n), [])) =>
      case natConVsInt pn pArgs n of
        Just (Left True)       => IdxMatch
        Just (Right (subP, m)) => termCompat {ws = []} subP (PrimVal EmptyFC (BI m))
        _                      => IdxDisjoint
    ((PrimVal _ (BI _), []), (Ref _ (DataCon _ _) _, _)) => termCompat val pat
    ((PrimVal _ c1, []), (PrimVal _ c2, [])) => if c1 == c2 then IdxMatch else IdxDisjoint
    ((ph, _), (vh, _)) => if headConflict ph vh then IdxDisjoint else IdxUnknown
  where
    listCompat : {0 xs, ys : Scope} -> List (Term xs) -> List (Term ys) -> IndexCompat
    listCompat [] [] = IdxMatch
    listCompat (p :: ps) (v :: vs) = case termCompat p v of
      IdxDisjoint => IdxDisjoint
      c1 => andCompat c1 (listCompat ps vs)
    listCompat _ _ = IdxUnknown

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

    go : {0 vs : Scope} -> Nat -> Nat -> List (Term vs) -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)
    go _ _ [] acc = Just acc
    go argIdx depth (rArg :: rest) acc =
      let next = if NatSet.elem argIdx relPos then maybe (Just acc) (\v => matchPat depth rArg v acc) (getAt argIdx tyArgs) else Just acc in
      next >>= go (S argIdx) depth rest

    peel : {0 vs : Scope} -> Nat -> Term vs -> Maybe (IntMap ClosedTerm)
    peel d (Bind _ _ (Pi {}) sc) = peel (S d) sc
    peel d tm = go 0 d (snd (unwindApp (stripWrap tm))) empty
