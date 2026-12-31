-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Copyright (c) 2020, 2021, 2026 Edwin Brady, András Kovács, Bjorn Pagen
||| Unboxed `Int` de Bruijn indices (`Ix`, 0 = innermost) and levels
||| (`Lvl`, 0 = outermost) following `smalltt`, with phantom scope safety
||| on `Var` and legacy `IsVar`/`NVar` column proofs for `CaseTree`.
module Core.TT.Var

import Core.Name.Scoped
import Data.Fin
import Data.List.HasLength
import Data.Nat
import Data.So
import Libraries.Data.List.SizeOf
import Libraries.Data.SnocList.SizeOf

%default total

------------------------------------------------------------------------
-- Unboxed `Int` De Bruijn Indices (`Ix`) & Levels (`Lvl`)

public export
record Ix where
  constructor MkIx
  unIx : Int

public export %inline
Eq Ix where
  a == b = a.unIx == b.unIx

public export %inline
Ord Ix where
  compare a b = compare a.unIx b.unIx

export
Show Ix where
  show i = show i.unIx

public export
record Lvl where
  constructor MkLvl
  unLvl : Int

public export %inline
Eq Lvl where
  a == b = a.unLvl == b.unLvl

public export %inline
Ord Lvl where
  compare a b = compare a.unLvl b.unLvl

export
Show Lvl where
  show l = show l.unLvl

||| An index as a natural number; a negative one is above every scope's length.
public export %inline
ixNat : Ix -> Nat
ixNat ix = cast (cast {from = Int, to = Bits64} ix.unIx)

||| Convert a de Bruijn level `0 .. depth - 1` to a de Bruijn index at `depth`.
public export %inline
lvlToIx : (depth : Int) -> Lvl -> Ix
lvlToIx depth (MkLvl l) = MkIx (depth - l - 1)

||| Shift index `i` when inserting `width` binders above `cut` local binders.
public export %inline
shiftIx : (cut, width : Int) -> Ix -> Ix
shiftIx cut width (MkIx i) = MkIx (if i < cut then i else i + width)

||| The variable of no scope: what an index names that is past the end of a
||| substitution for its whole scope (`Core.TT.Term.FillScope`). Every scope
||| counts from 0, so it is no variable while it stays negative, and it does:
||| `shiftIx` (weakening, and thinning past a dropped binder) leaves a
||| negative index as it is; `locateVar` finds it left of any split, so
||| `embed` and a substitution give it back; and what counts down to a
||| variable (`thinVar`, `shrinkVarIx`, `valueAt`, `nameAt`, `finIdx`) starts
||| below 0 and moves it by one for a binder. Evaluation turns it into a level,
||| `depth - i - 1`, and reads that back at another depth, which moves it by
||| the binders between: from -1 that could reach 0, from here only 2^62
||| binders could. As a natural it is above every scope's length (`ixNat`), so
||| the linearity check and a stored term's root (`Core.TT.Stored.rootIn`)
||| refuse it, and a TTC's writer does before either.
public export
nowhere : Ix
nowhere = MkIx (-0x4000000000000000)

------------------------------------------------------------------------
-- Phantom-scoped unboxed `Var`

public export
record Var {0 a : Type} (vars : List a) where
  constructor MkVar
  varIx : Ix

public export %inline
varIdx : Var vars -> Nat
varIdx v = ixNat v.varIx

namespace Var
  public export %inline
  first : Var (n :: ns)
  first = MkVar (MkIx 0)

  public export %inline
  later : Var ns -> Var (n :: ns)
  later (MkVar (MkIx i)) = MkVar (MkIx (i + 1))

  public export %inline
  uncons : Var (n :: ns) -> Either () (Var ns)
  uncons (MkVar (MkIx i)) =
    if i == 0 then Left () else Right (MkVar (MkIx (i - 1)))

export %inline
mkVarChiply : SnocList.SizeOf.SizeOf inner -> Var (inner <>> nm :: outer)
mkVarChiply s = MkVar (MkIx s.sizeInt)

export
allVars : (vars : Scope) -> List (Var vars)
allVars = go [<]
  where
    go : SnocList.SizeOf.SizeOf local -> (vs : Scope) -> List (Var (local <>> vs))
    go _ [] = []
    go s (v :: vs) = mkVarChiply s :: go (s :< v) vs

export %inline
Eq (Var xs) where
  v == w = v.varIx == w.varIx

export
Show (Var ns) where
  show v = show v.varIx

||| Resolve the innermost variable matching `n` in `O(idx)` with unboxed `Int` count.
export
isVar : (n : Name) -> (ns : List Name) -> Maybe (Var ns)
isVar _ [] = Nothing
isVar n (m :: rest) = if n == m then Just Var.first else Var.later <$> isVar n rest

||| Recover the name at `v` in `vars` via unboxed `Int` countdown.
export
nameAt : (vars : List a) -> a -> Var vars -> a
nameAt [] def _ = def
nameAt (x :: xs) def (MkVar (MkIx i)) =
  if i == 0 then x else nameAt xs def (MkVar (MkIx (i - 1)))

export
scopeNameAt : {vars : Scope} -> Var vars -> Name
scopeNameAt = nameAt vars (UN Underscore)

export
finIdx : {vars : List a} -> Var vars -> Maybe (Fin (length vars))
finIdx {vars = []} _ = Nothing
finIdx {vars = _ :: _} (MkVar (MkIx i)) =
  if i < 0 then Nothing
  else if i == 0 then Just FZ
  else FS <$> finIdx (MkVar (MkIx (i - 1)))

||| Split a variable across `local ++ outer` in `O(1)` unboxed `Int` arithmetic.
export %inline
locateVar : List.SizeOf.SizeOf local -> Var (local ++ outer) -> Either (Var local) (Var outer)
locateVar s (MkVar (MkIx i)) =
  if i < s.sizeInt
    then Left (MkVar (MkIx i))
    else Right (MkVar (MkIx (i - s.sizeInt)))

insertVarNames : GenWeakenable Var
insertVarNames p q (MkVar ix) = MkVar (shiftIx p.sizeInt q.sizeInt ix)

strengthenVar : List.SizeOf.SizeOf inner -> Var (inner ++ vars) -> Maybe (Var vars)
strengthenVar s v = case locateVar s v of
  Left _  => Nothing
  Right w => Just w

compatVar : (0 _ : CompatibleVars xs ys) -> Var xs -> Var ys
compatVar _ (MkVar ix) = MkVar ix

export
thinVar : Var xs -> Thin xs ys -> Var ys
thinVar v Refl = v
thinVar v (Drop th) = MkVar (shiftIx 0 1 (thinVar v th).varIx)
thinVar (MkVar (MkIx i)) (Keep th) =
  if i == 0 then Var.first else Var.later (thinVar (MkVar (MkIx (i - 1))) th)

export
shrinkVarIx : Var xs -> Thin ys xs -> Maybe (Var ys)
shrinkVarIx v Refl = Just v
shrinkVarIx (MkVar (MkIx i)) (Drop th) =
  if i == 0 then Nothing else shrinkVarIx (MkVar (MkIx (i - 1))) th
shrinkVarIx (MkVar (MkIx i)) (Keep th) =
  if i == 0 then Just Var.first else Var.later <$> shrinkVarIx (MkVar (MkIx (i - 1))) th

export
GenWeaken (Var {a = Name}) where
  genWeakenNs = insertVarNames

%hint
export
WeakenVar : Weaken (Var {a = Name})
WeakenVar = GenWeakenWeakens

export
Strengthen (Var {a = Name}) where
  strengthenNs = strengthenVar

export
FreelyEmbeddable (Var {a = Name}) where
  embed (MkVar ix) = MkVar ix

export
IsScoped (Var {a = Name}) where
  compatNs prf = compatVar prf
  thin = thinVar
  shrink = shrinkVarIx

------------------------------------------------------------------------
-- Inductive `IsVar` & `NVar` (retained for `CaseTree` / `CaseBuilder` columns)

public export
data IsVar : a -> Nat -> List a -> Type where
  First : IsVar n Z (n :: ns)
  Later : IsVar n i ns -> IsVar n (S i) (m :: ns)

%name IsVar idx

public export
dropIsVar : (ns : List a) -> {idx : Nat} -> (0 p : IsVar name idx ns) -> List a
dropIsVar (_ :: xs) First = xs
dropIsVar (n :: xs) (Later p) = n :: dropIsVar xs p

export
0 embedIsVar : IsVar x idx xs -> IsVar x idx (xs ++ outer)
embedIsVar First = First
embedIsVar (Later p) = Later (embedIsVar p)

0 weakenHasLen : HasLength k ns -> IsVar x idx xs -> IsVar x (k + idx) (ns ++ xs)
weakenHasLen Z p = p
weakenHasLen (S h) p = Later (weakenHasLen h p)

export
0 weakenIsVar : (s : List.SizeOf.SizeOf ns) -> IsVar x idx xs -> IsVar x (s.sizeNat + idx) (ns ++ xs)
weakenIsVar (MkSizeOf _ hl) p = weakenHasLen hl p

public export
record NVar {0 a : Type} (nm : a) (vars : List a) where
  constructor MkNVar
  {nvarIdx : Nat}
  0 nvarPrf : IsVar nm nvarIdx vars

public export %inline
nvarToIx : NVar nm vars -> Ix
nvarToIx v = MkIx (cast v.nvarIdx)

namespace NVar
  export
  first : NVar n (n :: ns)
  first = MkNVar First

  export
  later : NVar nm ns -> NVar nm (n :: ns)
  later (MkNVar p) = MkNVar (Later p)

export
embedNVar : NVar name ns -> NVar name (ns ++ outer)
embedNVar (MkNVar p) = MkNVar (embedIsVar p)

export
shrinkVar : Thin xs ys -> {i : Nat} -> (0 p : IsVar n i ys) -> Maybe (NVar n xs)
shrinkVar Refl p = Just (MkNVar p)
shrinkVar (Drop _) First = Nothing
shrinkVar (Drop th) (Later p) = shrinkVar th p
shrinkVar (Keep _) First = Just NVar.first
shrinkVar (Keep th) (Later p) = NVar.later <$> shrinkVar th p

public export
shiftNat : (cut, width, i : Nat) -> Nat
shiftNat Z width i = width + i
shiftNat (S k) width i = if i < S k then i else width + i

0 locateLT : HasLength k local -> So (idx < k) -> IsVar x idx (local ++ outer) -> IsVar x idx local
locateLT Z _ First impossible
locateLT Z _ (Later _) impossible
locateLT (S _) _ First = First
locateLT (S h) so (Later v) = Later (locateLT h so v)

0 locateGE : HasLength k local -> So (not (idx < k)) -> IsVar x idx (local ++ outer) -> IsVar x (minus idx k) outer
locateGE Z _ v = rewrite minusZeroRight idx in v
locateGE (S h) so (Later v) = locateGE h so v

0 pastCutLen : {w, idx : Nat} -> HasLength k local -> HasLength w ns -> So (not (idx < k)) ->
               IsVar nm idx (local ++ outer) -> IsVar nm (w + idx) (local ++ (ns ++ outer))
pastCutLen Z hw _ v = weakenHasLen hw v
pastCutLen {w} (S hk) hw so (Later {i} v) =
  rewrite sym (plusSuccRightSucc w i) in Later (pastCutLen hk hw so v)

0 insertHasLen : {k, w, idx : Nat} -> HasLength k local -> HasLength w ns -> IsVar nm idx (local ++ outer) ->
                 IsVar nm (shiftNat k w idx) (local ++ (ns ++ outer))
insertHasLen Z hw v = weakenHasLen hw v
insertHasLen {k = S n} {idx} (S hk) hw v with (idx < S n) proof below
  _ | True  = embedIsVar (locateLT (S hk) (rewrite below in Oh) v)
  _ | False = pastCutLen (S hk) hw (rewrite below in Oh) v

export
insertNVarNames : GenWeakenable (NVar name)
insertNVarNames (MkSizeOf _ hp) (MkSizeOf _ hq) (MkNVar v) = MkNVar (insertHasLen hp hq v)

strengthenNVar : List.SizeOf.SizeOf inner -> NVar x (inner ++ vars) -> Maybe (NVar x vars)
strengthenNVar (MkSizeOf _ {sizeNat} hl) (MkNVar {nvarIdx} p) = case choose (nvarIdx < sizeNat) of
  Left _   => Nothing
  Right so => Just (MkNVar (locateGE hl so p))

export
GenWeaken (NVar {a = Name} nm) where
  genWeakenNs = insertNVarNames

export
Strengthen (NVar {a = Name} nm) where
  strengthenNs = strengthenNVar

export
FreelyEmbeddable (NVar {a = Name} nm) where
  embed (MkNVar p) = MkNVar (embedIsVar p)
