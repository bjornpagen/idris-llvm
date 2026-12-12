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

||| Lossless canonical key preserving `CaseBlock`/`WithBlock` ordinals and nested indices.
public export
canonicalNameKey : Name -> String
canonicalNameKey (NS ns n)         = "NS(" ++ show ns ++ "," ++ canonicalNameKey n ++ ")"
canonicalNameKey (UN u)            = "UN(" ++ show u ++ ")"
canonicalNameKey (MN i k)          = "MN(" ++ show i ++ "," ++ show k ++ ")"
canonicalNameKey (PV n k)          = "PV(" ++ canonicalNameKey n ++ "," ++ show k ++ ")"
canonicalNameKey (DN _ n)          = "DN(" ++ canonicalNameKey n ++ ")"
canonicalNameKey (Nested (i, o) n) = "NT(" ++ show i ++ "," ++ show o ++ "," ++ canonicalNameKey n ++ ")"
canonicalNameKey (CaseBlock n ord) = "CB(" ++ canonicalNameKey n ++ "," ++ show ord ++ ")"
canonicalNameKey (WithBlock n ord) = "WB(" ++ canonicalNameKey n ++ "," ++ show ord ++ ")"
canonicalNameKey (Resolved i)      = "RS(" ++ show i ++ ")"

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

mutual
  public export
  freeIndicesTerm : Nat -> Term vars -> List Nat
  freeIndicesTerm d (Local _ _ idx _)     = if idx >= d then [minus idx d] else []
  freeIndicesTerm d (Meta _ _ _ xs)       = freeIndicesList d xs
  freeIndicesTerm d (Bind _ _ b sc)       = freeIndicesB d b ++ freeIndicesTerm (S d) sc
  freeIndicesTerm d (App _ f a)           = freeIndicesTerm d f ++ freeIndicesTerm d a
  freeIndicesTerm d (As _ _ _ p)          = freeIndicesTerm d p
  freeIndicesTerm d (TDelayed _ _ t)      = freeIndicesTerm d t
  freeIndicesTerm d (TDelay _ _ ty a)     = freeIndicesTerm d ty ++ freeIndicesTerm d a
  freeIndicesTerm d (TForce _ _ t)        = freeIndicesTerm d t
  freeIndicesTerm d (Erased _ (Dotted t)) = freeIndicesTerm d t
  freeIndicesTerm _ _                     = []

  freeIndicesB : Nat -> Binder (Term vars) -> List Nat
  freeIndicesB d (Let _ _ v t) = freeIndicesTerm d v ++ freeIndicesTerm d t; freeIndicesB d (PLet _ _ v t) = freeIndicesTerm d v ++ freeIndicesTerm d t
  freeIndicesB d (Lam _ _ _ t) = freeIndicesTerm d t; freeIndicesB d (Pi _ _ _ t) = freeIndicesTerm d t
  freeIndicesB d (PVar _ _ _ t) = freeIndicesTerm d t; freeIndicesB d (PVTy _ _ t) = freeIndicesTerm d t

  freeIndicesList : Nat -> List (Term vars) -> List Nat
  freeIndicesList _ [] = []; freeIndicesList d (t :: ts) = freeIndicesTerm d t ++ freeIndicesList d ts

mutual
  public export
  liveFreeIndices : Nat -> Term vars -> List Nat
  liveFreeIndices d (Local _ _ idx _)            = if idx >= d then [minus idx d] else []
  liveFreeIndices d (Meta _ _ _ xs)              = liveFreeList d xs
  liveFreeIndices d (Bind _ _ (Let _ rig v _) sc) =
    let scF = liveFreeIndices (S d) sc in if not (isErased rig) then liveFreeIndices d v ++ scF else scF
  liveFreeIndices d (Bind _ _ (PLet _ rig v _) sc) =
    -- In the body's scope, zero names this binding and indices above d
    -- name outer captures. Traversing twice here doubles work at each PLet.
    let uses = liveFreeIndices 0 sc
        outer = mapMaybe (\i => if i > d then Just (minus i (S d)) else Nothing) uses
    in if not (isErased rig) && elem 0 uses then liveFreeIndices d v ++ outer else outer
  liveFreeIndices d (Bind _ _ (Lam {}) sc)       = liveFreeIndices (S d) sc
  liveFreeIndices d (Bind _ _ (Pi _ _ _ dom) sc) = liveFreeIndices d dom ++ liveFreeIndices (S d) sc
  liveFreeIndices d (Bind _ _ (PVar _ _ _ t) sc) = freeIndicesTerm d t ++ liveFreeIndices (S d) sc
  liveFreeIndices d (Bind _ _ (PVTy _ _ t) sc)   = freeIndicesTerm d t ++ liveFreeIndices (S d) sc
  liveFreeIndices d (App _ f a)                  = liveFreeIndices d f ++ liveFreeIndices d a
  liveFreeIndices d (As _ _ _ p)                 = liveFreeIndices d p
  liveFreeIndices d (TDelayed _ _ t)             = liveFreeIndices d t
  liveFreeIndices d (TDelay _ _ _ a)             = liveFreeIndices d a
  liveFreeIndices d (TForce _ _ t)               = liveFreeIndices d t
  liveFreeIndices d (Erased _ (Dotted t))        = liveFreeIndices d t
  liveFreeIndices _ _                            = []

  liveFreeList : Nat -> List (Term vars) -> List Nat
  liveFreeList _ [] = []; liveFreeList d (t :: ts) = liveFreeIndices d t ++ liveFreeList d ts

mutual
  ||| Alpha-canonical De Bruijn term key. Delayed type indices distinguish
  ||| constructors even when their payloads share a runtime layout.
  public export
  termKey : Term vars -> String
  termKey (Local _ _ idx _)            = "L" ++ show idx
  termKey (Ref _ _ n)                  = "R(" ++ canonicalNameKey n ++ ")"
  termKey (Meta _ n _ args)            = "M(" ++ canonicalNameKey n ++ "," ++ termKeyList args ++ ")"
  termKey (Bind _ _ (Pi _ r _ d) sc)   = "Pi(" ++ rigTag r ++ "," ++ termKey d ++ "," ++ termKey sc ++ ")"
  termKey (Bind _ _ (Lam _ r _ d) sc)  = "Lam(" ++ rigTag r ++ "," ++ termKey d ++ "," ++ termKey sc ++ ")"
  termKey (Bind _ _ (Let _ r v t) sc)  = "Let(" ++ rigTag r ++ "," ++ termKey v ++ "," ++ termKey t ++ "," ++ termKey sc ++ ")"
  termKey (Bind _ _ (PLet _ r v t) sc) = "Let(" ++ rigTag r ++ "," ++ termKey v ++ "," ++ termKey t ++ "," ++ termKey sc ++ ")"
  termKey (Bind _ _ (PVar _ r _ t) sc) = "PV(" ++ rigTag r ++ "," ++ termKey t ++ "," ++ termKey sc ++ ")"
  termKey (Bind _ _ (PVTy _ r t) sc)   = "PT(" ++ rigTag r ++ "," ++ termKey t ++ "," ++ termKey sc ++ ")"
  termKey (App _ f a)                  = "(" ++ termKey f ++ " " ++ termKey a ++ ")"
  termKey (As _ _ _ p)                 = termKey p
  termKey (TDelayed _ r t)             = "D(" ++ show r ++ "," ++ termKey t ++ ")"
  termKey (TDelay _ _ ty a)            = "d(" ++ termKey ty ++ "," ++ termKey a ++ ")"
  termKey (TForce _ _ t)               = "f(" ++ termKey t ++ ")"
  -- Numeric constants of different widths can have identical display text.
  termKey (PrimVal _ c)                = "C(" ++ maybe "Type" show (primType c) ++ "," ++ show c ++ ")"
  termKey (Erased _ (Dotted t))        = termKey t
  termKey (Erased _ _)                 = "_"
  termKey (TType _ _)                  = "T"

  rigTag : RigCount -> String
  rigTag r = if isErased r then "0" else if isLinear r then "1" else "w"

  termKeyList : List (Term vars) -> String
  termKeyList []        = ""
  termKeyList [x]       = termKey x
  termKeyList (x :: xs) = termKey x ++ "," ++ termKeyList xs

||| Match a constructor's return type against a scrutinee type (supporting both
||| `Local` and `Ref Bound (MN Kx i)`) to map outer indices to `(ctorBinderPos, succDepth)`.
public export
collectCtorRefinements : ClosedTerm -> Term vars -> List (Nat, Nat, Nat)
collectCtorRefinements ctorTy scrutTy = peel 0 ctorTy
  where
    peelSucc : {0 ss : Scope} -> Nat -> Term ss -> Maybe (Nat, Nat)
    peelSucc d (Local _ _ outIdx _) = Just (outIdx, d)
    peelSucc d (Ref _ Bound (MN _ outI)) = if outI >= 0 then Just (cast outI, d) else Nothing
    peelSucc d (App _ (Ref _ (DataCon _ _) cn) arg) = case knownRoot (dropAllNS cn) of Just KS => peelSucc (S d) arg; _ => Nothing
    peelSucc d (As _ _ _ p) = peelSucc d p
    peelSucc d (Erased _ (Dotted p)) = peelSucc d p
    peelSucc _ _ = Nothing

    matchPat : {0 bs, ss : Scope} -> Nat -> Term bs -> Term ss -> List (Nat, Nat, Nat)
    matchPat k (Local _ _ dbIdx _) t2 =
      if dbIdx < k
        then maybe [] (\(outIdx, d) => [(outIdx, minus (minus k 1) dbIdx, d)]) (peelSucc 0 t2)
        else []
    matchPat k (App _ f1 a1) (App _ f2 a2) = matchPat k f1 f2 ++ matchPat k a1 a2
    matchPat k (As _ _ _ p1) t2            = matchPat k p1 t2
    matchPat k t1 (As _ _ _ p2)            = matchPat k t1 p2
    matchPat k (Erased _ (Dotted p1)) t2   = matchPat k p1 t2
    matchPat k t1 (Erased _ (Dotted p2))   = matchPat k t1 p2
    matchPat _ _ _                         = []

    peel : {0 bs : Scope} -> Nat -> Term bs -> List (Nat, Nat, Nat)
    peel d (Bind _ _ (Pi {}) sc) = peel (S d) sc
    peel d retPat                = matchPat d retPat scrutTy

||| Match a constructor's return type against a closed scrutinee type to recover
||| instantiated static type arguments for erased constructor binders.
public export
collectCtorStaticBinds : ClosedTerm -> ClosedTerm -> List (Nat, ClosedTerm)
collectCtorStaticBinds ctorTy scrutTy = peel 0 ctorTy
  where
    matchSt : {0 bs : Scope} -> Nat -> Term bs -> ClosedTerm -> List (Nat, ClosedTerm)
    matchSt k (As _ _ _ p1) t2            = matchSt k p1 t2
    matchSt k t1 (As _ _ _ p2)            = matchSt k t1 p2
    matchSt k (Erased _ (Dotted p1)) t2   = matchSt k p1 t2
    matchSt k t1 (Erased _ (Dotted p2))   = matchSt k t1 p2
    matchSt _ _ (Erased _ _)              = []
    matchSt k (Local _ _ dbIdx _) t2      = if dbIdx < k then [(minus (minus k 1) dbIdx, t2)] else []
    matchSt k (TDelayed _ r a) (TDelayed _ s b) = if r == s then matchSt k a b else []
    matchSt k (App _ f1 a1) (App _ f2 a2) = matchSt k f1 f2 ++ matchSt k a1 a2
    matchSt _ _ _                         = []

    peel : {0 bs : Scope} -> Nat -> Term bs -> List (Nat, ClosedTerm)
    peel d (Bind _ _ (Pi {}) sc) = peel (S d) sc
    peel d retPat                = matchSt d retPat scrutTy

||| Reverse constructor-extraction refinement: outer runtime variable `rtIdx`
||| matched constructor `ctorName` at `cTy` argument index `argIdx` containing binder `bPos`.
public export
collectCtorExtractions : ClosedTerm -> Term vars -> List (Nat, Nat, Name, Nat, Nat)
collectCtorExtractions ctorTy scrutTy = peel 0 ctorTy
  where
    outerIdx : {0 ss : Scope} -> Term ss -> Maybe Nat
    outerIdx (Local _ _ outIdx _)      = Just outIdx
    outerIdx (Ref _ Bound (MN _ outI)) = if outI >= 0 then Just (cast outI) else Nothing
    outerIdx (As _ _ _ p)              = outerIdx p
    outerIdx (Erased _ (Dotted p))     = outerIdx p
    outerIdx _                         = Nothing

    scanArgs : {0 bs : Scope} -> Nat -> Nat -> Name -> Nat -> Nat -> List (Term bs) -> List (Nat, Nat, Name, Nat, Nat)
    scanArgs _ _ _ _ _ [] = []
    scanArgs k rtIdx cn totalN ai (a :: as) =
      let rest = scanArgs k rtIdx cn totalN (S ai) as in
      case a of
        Local _ _ dbIdx _ => if dbIdx < k then (rtIdx, minus (minus k 1) dbIdx, cn, ai, totalN) :: rest else rest
        _                 => rest

    matchEx : {0 bs, ss : Scope} -> Nat -> Term bs -> Term ss -> List (Nat, Nat, Name, Nat, Nat)
    matchEx k (As _ _ _ p1) t2            = matchEx k p1 t2
    matchEx k t1 (As _ _ _ p2)            = matchEx k t1 p2
    matchEx k (Erased _ (Dotted p1)) t2   = matchEx k p1 t2
    matchEx k t1 (Erased _ (Dotted p2))   = matchEx k t1 p2
    matchEx k (App _ f1 a1) (App _ f2 a2) = matchEx k f1 f2 ++ matchEx k a1 a2
    matchEx k t1@(App {}) t2 =
      case (unwindApp t1, outerIdx t2) of
        ((Ref _ (DataCon _ _) cn, cArgs@(_ :: _)), Just rtIdx) => scanArgs k rtIdx cn (length cArgs) 0 cArgs
        _ => []
    matchEx _ _ _ = []

    peel : {0 bs : Scope} -> Nat -> Term bs -> List (Nat, Nat, Name, Nat, Nat)
    peel d (Bind _ _ (Pi {}) sc) = peel (S d) sc
    peel d retPat                = matchEx d retPat scrutTy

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
    matchPat depth (Local _ _ dbIdx _) val acc = Just (insert (cast (minus (minus depth 1) dbIdx)) val acc)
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
