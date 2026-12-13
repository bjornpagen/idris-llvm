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

public export
nubNat : List Nat -> List Nat
nubNat = go []
  where
    go : List Nat -> List Nat -> List Nat
    go acc []        = reverse acc
    go acc (x :: xs) = if elem x acc then go acc xs else go (x :: acc) xs

public export
etaExpandRigs : FC -> List RigCount -> Term vars -> Term vars
etaExpandRigs _ [] tm = tm
etaExpandRigs fc (r :: rs) tm =
  let body = etaExpandRigs fc rs (App fc (weaken tm) (Local fc Nothing 0 First))
  in Bind fc (MN (known Kx) (cast (length rs))) (Lam fc r Explicit (Erased fc Placeholder)) body

public export
etaExpandLam : FC -> Nat -> Term vars -> Term vars
etaExpandLam fc k = etaExpandRigs fc (replicate k top)

-- The tail holds the text following this subtree. Parents prepend
-- delimiters without copying a key already produced by a child.
nameParts : Name -> List String -> List String
nameParts (NS ns n)         rest = "NS(" :: show ns :: "," :: nameParts n (")" :: rest)
nameParts (UN u)            rest = "UN(" :: show u :: ")" :: rest
nameParts (MN i k)          rest = "MN(" :: show i :: "," :: show k :: ")" :: rest
nameParts (PV n k)          rest = "PV(" :: nameParts n ("," :: show k :: ")" :: rest)
nameParts (DN _ n)          rest = "DN(" :: nameParts n (")" :: rest)
nameParts (Nested (i, o) n) rest = "NT(" :: show i :: "," :: show o :: "," :: nameParts n (")" :: rest)
nameParts (CaseBlock n ord) rest = "CB(" :: nameParts n ("," :: show ord :: ")" :: rest)
nameParts (WithBlock n ord) rest = "WB(" :: nameParts n ("," :: show ord :: ")" :: rest)
nameParts (Resolved i)      rest = "RS(" :: show i :: ")" :: rest

||| Lossless canonical key preserving `CaseBlock`/`WithBlock` ordinals and nested indices.
public export
canonicalNameKey : Name -> String
canonicalNameKey n = fastConcat (nameParts n [])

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
  -- Single free-variable traversal supporting both syntactic (`FVAll`) and
  -- runtime-live (`FVLive`) queries. Computing `scSet` once per binder avoids
  -- exponential re-traversal of nested `PLet` bodies.
  freeVarsSet : FreeVarMode -> Term vars -> NatSet
  freeVarsSet _ (Local _ _ idx _)      = NatSet.insert idx NatSet.empty
  freeVarsSet m (Meta _ _ _ xs)        = freeVarsList m xs
  freeVarsSet m (Bind _ _ b sc)        =
    let scSet = freeVarsSet m sc
        bSet  = freeVarsBinder m b (NatSet.elem 0 scSet)
    in NatSet.union bSet (NatSet.popZ scSet)
  freeVarsSet m (App _ f a)            = NatSet.union (freeVarsSet m f) (freeVarsSet m a)
  freeVarsSet m (As _ _ _ p)           = freeVarsSet m p
  freeVarsSet m (TDelayed _ _ t)       = freeVarsSet m t
  freeVarsSet FVAll  (TDelay _ _ ty a) = NatSet.union (freeVarsSet FVAll ty) (freeVarsSet FVAll a)
  freeVarsSet FVLive (TDelay _ _ _ a)  = freeVarsSet FVLive a
  freeVarsSet m (TForce _ _ t)         = freeVarsSet m t
  freeVarsSet m (Erased _ (Dotted t))  = freeVarsSet m t
  freeVarsSet _ _                      = NatSet.empty

  freeVarsBinder : FreeVarMode -> Binder (Term vars) -> Bool -> NatSet
  freeVarsBinder FVAll  (Let _ _ v t) _       = NatSet.union (freeVarsSet FVAll v) (freeVarsSet FVAll t)
  freeVarsBinder FVAll  (PLet _ _ v t) _      = NatSet.union (freeVarsSet FVAll v) (freeVarsSet FVAll t)
  freeVarsBinder FVAll  (Lam _ _ _ t) _       = freeVarsSet FVAll t
  freeVarsBinder FVAll  (Pi _ _ _ t) _        = freeVarsSet FVAll t
  freeVarsBinder FVAll  (PVar _ _ _ t) _      = freeVarsSet FVAll t
  freeVarsBinder FVAll  (PVTy _ _ t) _        = freeVarsSet FVAll t
  freeVarsBinder FVLive (Let _ rig v _) _     = if isErased rig then NatSet.empty else freeVarsSet FVLive v
  freeVarsBinder FVLive (PLet _ rig v _) used = if not (isErased rig) && used then freeVarsSet FVLive v else NatSet.empty
  freeVarsBinder FVLive (Lam {}) _            = NatSet.empty
  freeVarsBinder FVLive (Pi _ _ _ dom) _      = freeVarsSet FVLive dom
  freeVarsBinder FVLive (PVar _ _ _ t) _      = freeVarsSet FVAll t
  freeVarsBinder FVLive (PVTy _ _ t) _        = freeVarsSet FVAll t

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

public export
liveFreeIndices : Nat -> Term vars -> List Nat
liveFreeIndices d tm = NatSet.toList (liveFreeIndicesSet d tm)

rigTag : RigCount -> String
rigTag r = if isErased r then "0" else if isLinear r then "1" else "w"

mutual
  termParts : Term vars -> List String -> List String
  termParts (Local _ _ idx _) rest = "L" :: show idx :: rest
  termParts (Ref _ _ n) rest = "R(" :: nameParts n (")" :: rest)
  termParts (Meta _ n _ args) rest = "M(" :: nameParts n ("," :: argParts args (")" :: rest))
  termParts (Bind _ _ b sc) rest = binderParts b ("," :: termParts sc (")" :: rest))
  termParts (App _ f a) rest = "(" :: termParts f (" " :: termParts a (")" :: rest))
  termParts (As _ _ _ p) rest = termParts p rest
  termParts (TDelayed _ r t) rest = "D(" :: show r :: "," :: termParts t (")" :: rest)
  termParts (TDelay _ _ ty a) rest = "d(" :: termParts ty ("," :: termParts a (")" :: rest))
  termParts (TForce _ _ t) rest = "f(" :: termParts t (")" :: rest)
  -- Numeric constants of different widths can have identical display text.
  termParts (PrimVal _ c) rest = "C(" :: maybe "Type" show (primType c) :: "," :: show c :: ")" :: rest
  termParts (Erased _ (Dotted t)) rest = termParts t rest
  termParts (Erased _ _) rest = "_" :: rest
  termParts (TType _ _) rest = "T" :: rest

  binderParts : Binder (Term vars) -> List String -> List String
  binderParts (Pi _ r _ d) rest   = "Pi(" :: rigTag r :: "," :: termParts d rest
  binderParts (Lam _ r _ d) rest  = "Lam(" :: rigTag r :: "," :: termParts d rest
  binderParts (Let _ r v t) rest  = "Let(" :: rigTag r :: "," :: termParts v ("," :: termParts t rest)
  binderParts (PLet _ r v t) rest = "Let(" :: rigTag r :: "," :: termParts v ("," :: termParts t rest)
  binderParts (PVar _ r _ t) rest = "PV(" :: rigTag r :: "," :: termParts t rest
  binderParts (PVTy _ r t) rest   = "PT(" :: rigTag r :: "," :: termParts t rest

  argParts : List (Term vars) -> List String -> List String
  argParts [] rest = rest
  argParts [x] rest = termParts x rest
  argParts (x :: xs) rest = termParts x ("," :: argParts xs rest)

||| Alpha-canonical De Bruijn term key. Delayed type indices distinguish
||| constructors even when their payloads share a runtime layout.
public export
termKey : Term vars -> String
termKey tm = fastConcat (termParts tm [])

||| Convert a De Bruijn index under `k` Pi binders into its 0-based outer binder position.
public export
binderPos : Nat -> Nat -> Maybe Nat
binderPos k dbIdx = if dbIdx < k then Just (minus (minus k 1) dbIdx) else Nothing

peelPiBinders : {0 bs : Scope} -> Nat -> Term bs -> ({0 vs : Scope} -> Nat -> Term vs -> r) -> r
peelPiBinders d (Bind _ _ (Pi {}) sc) k = peelPiBinders (S d) sc k
peelPiBinders d tm                    k = k d tm

outerIndexRef : {0 ss : Scope} -> Term ss -> Maybe Nat
outerIndexRef (Local _ _ outIdx _)      = Just outIdx
outerIndexRef (Ref _ Bound (MN _ outI)) = if outI >= 0 then Just (cast outI) else Nothing
outerIndexRef (As _ _ _ p)              = outerIndexRef p
outerIndexRef (Erased _ (Dotted p))     = outerIndexRef p
outerIndexRef _                         = Nothing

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

||| Match a constructor's return type against a closed scrutinee type to recover
||| instantiated static type arguments for erased constructor binders.
public export
collectCtorStaticBinds : ClosedTerm -> ClosedTerm -> List (Nat, ClosedTerm)
collectCtorStaticBinds ctorTy scrutTy = peelPiBinders 0 ctorTy (\d, retPat => matchSt d retPat scrutTy)
  where
    matchSt : {0 bs : Scope} -> Nat -> Term bs -> ClosedTerm -> List (Nat, ClosedTerm)
    matchSt k (As _ _ _ p1) t2                 = matchSt k p1 t2
    matchSt k t1 (As _ _ _ p2)                 = matchSt k t1 p2
    matchSt k (Erased _ (Dotted p1)) t2        = matchSt k p1 t2
    matchSt k t1 (Erased _ (Dotted p2))        = matchSt k t1 p2
    matchSt _ _ (Erased _ _)                   = []
    matchSt k (Local _ _ dbIdx _) t2           = maybe [] (\bp => [(bp, t2)]) (binderPos k dbIdx)
    matchSt k (TDelayed _ r a) (TDelayed _ s b) = if r == s then matchSt k a b else []
    matchSt k (App _ f1 a1) (App _ f2 a2)      = matchSt k f1 f2 ++ matchSt k a1 a2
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

||| Match a constructor's return-type arguments at relevant positions against concrete
||| `tyArgs`, returning `Nothing` when the return pattern conflicts (impossible ctor).
public export covering
binderParamMap : NatSet -> List ClosedTerm -> ClosedTerm -> Maybe (IntMap ClosedTerm)
binderParamMap relPos tyArgs = peel 0
  where
    matchPat : {0 vs : Scope} -> Nat -> Term vs -> ClosedTerm -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)
    matchList : {0 vs : Scope} -> Nat -> List (Term vs) -> List ClosedTerm -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)

    matchPat depth (As _ _ _ p) val acc = matchPat depth p val acc
    matchPat depth pat (As _ _ _ v) acc = matchPat depth pat v acc
    matchPat depth (Erased _ (Dotted p)) val acc = matchPat depth p val acc
    matchPat depth pat (Erased _ (Dotted v)) acc = matchPat depth pat v acc
    -- The same binder may occur again under a masked index.
    matchPat _ _ (Erased _ _) acc = Just acc
    matchPat depth (Local _ _ dbIdx _) val acc =
      maybe (Just acc) (\bp => Just (insert (cast bp) val acc)) (binderPos depth dbIdx)
    matchPat depth (TDelayed _ r a) (TDelayed _ s b) acc =
      if r == s then matchPat depth a b acc
      else if compatible r s then Just acc else Nothing
    matchPat depth pat val acc =
      let (ph, pArgs) = unwindApp pat
          (vh, vArgs) = unwindApp val
      in case (ph, vh) of
           (Ref _ (DataCon ptag _) _, Ref _ (DataCon vtag _) _) =>
             if ptag == vtag && length pArgs == length vArgs then matchList depth pArgs vArgs acc else Nothing
           (Ref _ (TyCon _) pn, Ref _ (TyCon _) vn) =>
             if pn == vn && length pArgs == length vArgs then matchList depth pArgs vArgs acc else Nothing
           (Ref _ (TyCon _) _, Ref _ Func _) => Nothing
           (Ref _ Func _, Ref _ (TyCon _) _) => Nothing
           _ => Just acc

    matchList _ [] [] acc = Just acc
    matchList depth (p :: ps) (v :: vs) acc = matchPat depth p v acc >>= matchList depth ps vs
    matchList _ _ _ acc = Just acc

    go : {0 vs : Scope} -> Nat -> Nat -> List (Term vs) -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)
    go _ _ [] acc = Just acc
    go argIdx depth (rArg :: rest) acc =
      if NatSet.elem argIdx relPos
        then case getAt argIdx tyArgs of
               Just val => matchPat depth rArg val acc >>= go (S argIdx) depth rest
               Nothing  => go (S argIdx) depth rest acc
        else go (S argIdx) depth rest acc

    peel : {0 vs : Scope} -> Nat -> Term vs -> Maybe (IntMap ClosedTerm)
    peel d (Bind _ _ (Pi {}) sc) = peel (S d) sc
    peel d (As _ _ _ p)          = peel d p
    peel d (Erased _ (Dotted p)) = peel d p
    peel d tm                    = go 0 d (snd (unwindApp tm)) empty
