-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The sum dependency index. Admission, immutable-result queries and the
||| evaluator share one Red-Black balanced `SumTree` built directly by
||| `stBuildUnique`, including sparse IDs.
module UOp.SumIndex

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.SortedSet as SS
import Decidable.Equality
import UOp.Switch
import UOp.Types

%default total

public export
SumRows : Type
SumRows = List (Nat, List (List Ty))

public export
data RBColor = Red | Black

||| Red-Black balanced binary search tree indexed by `Nat` sum IDs, with pure
||| algebraic structure so erased proofs induct directly over lookup/updates.
public export
data SumTree : Type -> Type where
  STLeaf : SumTree a
  STNode : (color : RBColor) -> (key : Nat) -> (val : a) -> (left : SumTree a) -> (right : SumTree a) -> SumTree a

public export
stLookup : Nat -> SumTree a -> Maybe a
stLookup _ STLeaf = Nothing
stLookup q (STNode _ k v l r) = case compareNat q k of
  LT => stLookup q l
  EQ => Just v
  GT => stLookup q r

public export
stSize : SumTree a -> Nat
stSize STLeaf = Z
stSize (STNode _ _ _ l r) = S (stSize l + stSize r)

public export
stMap : (a -> b) -> SumTree a -> SumTree b
stMap _ STLeaf = STLeaf
stMap f (STNode c k v l r) = STNode c k (f v) (stMap f l) (stMap f r)

public export
stModify : Nat -> (a -> a) -> SumTree a -> SumTree a
stModify _ _ STLeaf = STLeaf
stModify q f (STNode c k v l r) = case compareNat q k of
  LT => STNode c k v (stModify q f l) r
  EQ => STNode c k (f v) l r
  GT => STNode c k v l (stModify q f r)

public export
stMarkFalse : Nat -> SumTree Bool -> (Bool, SumTree Bool)
stMarkFalse _ STLeaf = (False, STLeaf)
stMarkFalse q (STNode c k v l r) = case compareNat q k of
  LT => case stMarkFalse q l of
    (ch, l') => (ch, STNode c k v l' r)
  EQ => if v then (True, STNode c k False l r) else (False, STNode c k False l r)
  GT => case stMarkFalse q r of
    (ch, r') => (ch, STNode c k v l r')

-- Shared `Nat` equality & comparison helpers (reused by `UOp.Proofs.Value`,
-- `UOp.Pass.DirectResult.Certificate`, and the BST proofs below).
public export
0 natEqSelf : (n : Nat) -> (n == n) = True
natEqSelf Z = Refl
natEqSelf (S k) = natEqSelf k

public export
0 natEqSound : (a, b : Nat) -> (a == b) = True -> a = b
natEqSound Z Z _ = Refl
natEqSound (S a) (S b) h = cong S (natEqSound a b h)
natEqSound Z (S _) h = absurd h
natEqSound (S _) Z h = absurd h

public export
0 natNeqBoolFalse : (a, b : Nat) -> ((a = b) -> Void) -> (a == b) = False
natNeqBoolFalse a b neq with (a == b) proof eq
  _ | True  = void (neq (natEqSound a b eq))
  _ | False = Refl

public export
0 ltCompareNat : (a, b : Nat) -> LT a b -> compareNat a b = LT
ltCompareNat Z (S _) _ = Refl
ltCompareNat (S a) (S b) (LTESucc h) = ltCompareNat a b h

public export
0 gtCompareNat : (a, b : Nat) -> LT b a -> compareNat a b = GT
gtCompareNat (S _) Z _ = Refl
gtCompareNat (S a) (S b) (LTESucc h) = gtCompareNat a b h

public export
0 eqCompareNat : (a : Nat) -> compareNat a a = EQ
eqCompareNat Z = Refl
eqCompareNat (S k) = eqCompareNat k

-- Okasaki Red-Black unique-key BST insertion (guaranteed O(N log N) even on
-- strictly ascending sum IDs). Non-overlapping clauses make every rotation
-- lemma reduce definitionally without wildcards.
public export
makeBlack : SumTree a -> SumTree a
makeBlack STLeaf = STLeaf
makeBlack (STNode _ k v l r) = STNode Black k v l r

public export
balanceL : RBColor -> Nat -> a -> SumTree a -> SumTree a -> SumTree a
balanceL Red   k v l r = STNode Red k v l r
balanceL Black k v STLeaf r = STNode Black k v STLeaf r
balanceL Black k v l@(STNode Black _ _ _ _) r = STNode Black k v l r
balanceL Black z vz (STNode Red y vy (STNode Red x vx a b) c) d =
  STNode Red y vy (STNode Black x vx a b) (STNode Black z vz c d)
balanceL Black z vz (STNode Red x vx a (STNode Red y vy b c)) d =
  STNode Red y vy (STNode Black x vx a b) (STNode Black z vz c d)
balanceL Black k v l@(STNode Red _ _ STLeaf STLeaf) r = STNode Black k v l r
balanceL Black k v l@(STNode Red _ _ STLeaf (STNode Black _ _ _ _)) r = STNode Black k v l r
balanceL Black k v l@(STNode Red _ _ (STNode Black _ _ _ _) STLeaf) r = STNode Black k v l r
balanceL Black k v l@(STNode Red _ _ (STNode Black _ _ _ _) (STNode Black _ _ _ _)) r = STNode Black k v l r

public export
balanceR : RBColor -> Nat -> a -> SumTree a -> SumTree a -> SumTree a
balanceR Red   k v l r = STNode Red k v l r
balanceR Black k v l STLeaf = STNode Black k v l STLeaf
balanceR Black k v l r@(STNode Black _ _ _ _) = STNode Black k v l r
balanceR Black x vx a (STNode Red z vz (STNode Red y vy b c) d) =
  STNode Red y vy (STNode Black x vx a b) (STNode Black z vz c d)
balanceR Black x vx a (STNode Red y vy b (STNode Red z vz c d)) =
  STNode Red y vy (STNode Black x vx a b) (STNode Black z vz c d)
balanceR Black k v l r@(STNode Red _ _ STLeaf STLeaf) = STNode Black k v l r
balanceR Black k v l r@(STNode Red _ _ STLeaf (STNode Black _ _ _ _)) = STNode Black k v l r
balanceR Black k v l r@(STNode Red _ _ (STNode Black _ _ _ _) STLeaf) = STNode Black k v l r
balanceR Black k v l r@(STNode Red _ _ (STNode Black _ _ _ _) (STNode Black _ _ _ _)) = STNode Black k v l r

public export
stInsertGo : Nat -> a -> SumTree a -> Either Nat (SumTree a)
stInsertGo k v STLeaf = Right (STNode Red k v STLeaf STLeaf)
stInsertGo k v (STNode c k' v' l r) = case compareNat k k' of
  LT => case stInsertGo k v l of
    Left d   => Left d
    Right l' => Right (balanceL c k' v' l' r)
  EQ => Left k
  GT => case stInsertGo k v r of
    Left d   => Left d
    Right r' => Right (balanceR c k' v' l r')

public export
stInsertUnique : Nat -> a -> SumTree a -> Either Nat (SumTree a)
stInsertUnique k v t = case stInsertGo k v t of
  Left d   => Left d
  Right t' => Right (makeBlack t')

public export
stInsertWithGo : (a -> a -> a) -> Nat -> a -> SumTree a -> SumTree a
stInsertWithGo _ k v STLeaf = STNode Red k v STLeaf STLeaf
stInsertWithGo merge k v (STNode c k' v' l r) = case compareNat k k' of
  LT => balanceL c k' v' (stInsertWithGo merge k v l) r
  EQ => STNode c k (merge v v') l r
  GT => balanceR c k' v' l (stInsertWithGo merge k v r)

public export
stInsertWith : (a -> a -> a) -> Nat -> a -> SumTree a -> SumTree a
stInsertWith merge k v t = makeBlack (stInsertWithGo merge k v t)

public export
stInsert : Nat -> a -> SumTree a -> SumTree a
stInsert = stInsertWith const

||| Build a balanced Red-Black `SumTree` directly from `List (Nat, a)`.
||| Returns `Left dupKey` if any key repeats. Right-to-left insertion preserves
||| `lookupRow` order cleanly via `stLookupBuildUnique`.
public export
stBuildUnique : List (Nat, a) -> Either Nat (SumTree a)
stBuildUnique [] = Right STLeaf
stBuildUnique ((k, v) :: rest) = case stBuildUnique rest of
  Left d  => Left d
  Right t => stInsertUnique k v t

||| Linear row lookup matching `UOp.Types.lookupSum` on `rowsToSums`.
public export
lookupRow : Nat -> List (Nat, a) -> Maybe a
lookupRow _ [] = Nothing
lookupRow q ((k, v) :: rest) = if k == q then Just v else lookupRow q rest

-- BST invariant & exact lookup/membership laws for `stBuildUnique`

public export
0 AllKeys : (Nat -> Type) -> SumTree a -> Type
AllKeys _ STLeaf = ()
AllKeys p (STNode _ k _ l r) = (p k, AllKeys p l, AllKeys p r)

0 allKeysWeaken : {0 p, q : Nat -> Type} -> ((x : Nat) -> p x -> q x) ->
                  (t : SumTree a) -> AllKeys p t -> AllKeys q t
allKeysWeaken _ STLeaf _ = ()
allKeysWeaken f (STNode _ k _ l r) (pk, pl, pr) =
  (f k pk, allKeysWeaken f l pl, allKeysWeaken f r pr)

public export
0 BST : SumTree a -> Type
BST STLeaf = ()
BST (STNode _ k _ l r) = (AllKeys (\x => LT x k) l, AllKeys (\x => LT k x) r, BST l, BST r)

0 elimBalanceL : {0 a : Type} -> {0 P : SumTree a -> SumTree a -> Type} ->
                 (0 onLL : (z : Nat) -> (vz : a) -> (y : Nat) -> (vy : a) -> (x : Nat) -> (vx : a) -> (a1, b, c, d : SumTree a) ->
                           P (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
                             (STNode Black z vz (STNode Red y vy (STNode Red x vx a1 b) c) d)) ->
                 (0 onLR : (z : Nat) -> (vz : a) -> (x : Nat) -> (vx : a) -> (y : Nat) -> (vy : a) -> (a1, b, c, d : SumTree a) ->
                           P (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
                             (STNode Black z vz (STNode Red x vx a1 (STNode Red y vy b c)) d)) ->
                 (0 onSame : (col : RBColor) -> (k : Nat) -> (v : a) -> (l, r : SumTree a) ->
                             P (STNode col k v l r) (STNode col k v l r)) ->
                 (col : RBColor) -> (k : Nat) -> (v : a) -> (l, r : SumTree a) ->
                 P (balanceL col k v l r) (STNode col k v l r)
elimBalanceL _ _ s Red k v l r = s Red k v l r
elimBalanceL _ _ s Black k v STLeaf r = s Black k v STLeaf r
elimBalanceL _ _ s Black k v l@(STNode Black _ _ _ _) r = s Black k v l r
elimBalanceL ll _ _ Black z vz (STNode Red y vy (STNode Red x vx a1 b) c) d = ll z vz y vy x vx a1 b c d
elimBalanceL _ lr _ Black z vz (STNode Red x vx a1 (STNode Red y vy b c)) d = lr z vz x vx y vy a1 b c d
elimBalanceL _ _ s Black k v l@(STNode Red _ _ STLeaf STLeaf) r = s Black k v l r
elimBalanceL _ _ s Black k v l@(STNode Red _ _ STLeaf (STNode Black _ _ _ _)) r = s Black k v l r
elimBalanceL _ _ s Black k v l@(STNode Red _ _ (STNode Black _ _ _ _) STLeaf) r = s Black k v l r
elimBalanceL _ _ s Black k v l@(STNode Red _ _ (STNode Black _ _ _ _) (STNode Black _ _ _ _)) r = s Black k v l r

0 elimBalanceR : {0 a : Type} -> {0 P : SumTree a -> SumTree a -> Type} ->
                 (0 onRL : (x : Nat) -> (vx : a) -> (z : Nat) -> (vz : a) -> (y : Nat) -> (vy : a) -> (a1, b, c, d : SumTree a) ->
                           P (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
                             (STNode Black x vx a1 (STNode Red z vz (STNode Red y vy b c) d))) ->
                 (0 onRR : (x : Nat) -> (vx : a) -> (y : Nat) -> (vy : a) -> (z : Nat) -> (vz : a) -> (a1, b, c, d : SumTree a) ->
                           P (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
                             (STNode Black x vx a1 (STNode Red y vy b (STNode Red z vz c d)))) ->
                 (0 onSame : (col : RBColor) -> (k : Nat) -> (v : a) -> (l, r : SumTree a) ->
                             P (STNode col k v l r) (STNode col k v l r)) ->
                 (col : RBColor) -> (k : Nat) -> (v : a) -> (l, r : SumTree a) ->
                 P (balanceR col k v l r) (STNode col k v l r)
elimBalanceR _ _ s Red k v l r = s Red k v l r
elimBalanceR _ _ s Black k v l STLeaf = s Black k v l STLeaf
elimBalanceR _ _ s Black k v l r@(STNode Black _ _ _ _) = s Black k v l r
elimBalanceR rl _ _ Black x vx a1 (STNode Red z vz (STNode Red y vy b c) d) = rl x vx z vz y vy a1 b c d
elimBalanceR _ rr _ Black x vx a1 (STNode Red y vy b (STNode Red z vz c d)) = rr x vx y vy z vz a1 b c d
elimBalanceR _ _ s Black k v l r@(STNode Red _ _ STLeaf STLeaf) = s Black k v l r
elimBalanceR _ _ s Black k v l r@(STNode Red _ _ STLeaf (STNode Black _ _ _ _)) = s Black k v l r
elimBalanceR _ _ s Black k v l r@(STNode Red _ _ (STNode Black _ _ _ _) STLeaf) = s Black k v l r
elimBalanceR _ _ s Black k v l r@(STNode Red _ _ (STNode Black _ _ _ _) (STNode Black _ _ _ _)) = s Black k v l r

0 ltTrans : LT a b -> LT b c -> LT a c
ltTrans ab bc = transitive ab (lteSuccLeft bc)

0 rotAllKeysL : {0 p : Nat -> Type} ->
                AllKeys p (STNode Black z vz (STNode Red y vy (STNode Red x vx a1 b) c) d) ->
                AllKeys p (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
rotAllKeysL (pz, (py, (px, pa, pb), pc), pd) = (py, (px, pa, pb), (pz, pc, pd))

0 rotAllKeysLR : {0 p : Nat -> Type} ->
                 AllKeys p (STNode Black z vz (STNode Red x vx a1 (STNode Red y vy b c)) d) ->
                 AllKeys p (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
rotAllKeysLR (pz, (px, pa, (py, pb, pc)), pd) = (py, (px, pa, pb), (pz, pc, pd))

0 rotAllKeysRL : {0 p : Nat -> Type} ->
                 AllKeys p (STNode Black x vx a1 (STNode Red z vz (STNode Red y vy b c) d)) ->
                 AllKeys p (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
rotAllKeysRL (px, pa, (pz, (py, pb, pc), pd)) = (py, (px, pa, pb), (pz, pc, pd))

0 rotAllKeysRR : {0 p : Nat -> Type} ->
                 AllKeys p (STNode Black x vx a1 (STNode Red y vy b (STNode Red z vz c d))) ->
                 AllKeys p (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
rotAllKeysRR (px, pa, (py, pb, (pz, pc, pd))) = (py, (px, pa, pb), (pz, pc, pd))

0 rotBSTLL : BST (STNode Black z vz (STNode Red y vy (STNode Red x vx a1 b) c) d) ->
             BST (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
rotBSTLL ((lyz, _, _), rz, (lxy, lcy, (lx, lb, ba, bb), bc), bd) =
  ( lxy
  , (lyz, lcy, allKeysWeaken (\_, lw => ltTrans lyz lw) d rz)
  , (lx, lb, ba, bb)
  , (lcy, rz, bc, bd) )

0 rotBSTLR : BST (STNode Black z vz (STNode Red x vx a1 (STNode Red y vy b c)) d) ->
             BST (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
rotBSTLR ((_, (_, _, (lyz, _, _)), _), rz, (la, (lxy, _, _), ba, (lby, lcy, bb, bc)), bd) =
  ( (lxy, allKeysWeaken (\_, lw => ltTrans lw lxy) a1 la, lby)
  , (lyz, lcy, allKeysWeaken (\_, lw => ltTrans lyz lw) d rz)
  , (la, lby, ba, bb)
  , (lcy, rz, bc, bd) )

0 rotBSTRL : BST (STNode Black x vx a1 (STNode Red z vz (STNode Red y vy b c) d)) ->
             BST (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
rotBSTRL (lx, (_, (lxy, _, _), _), ba, ((lyz, lby, lcy), rz, (lby', lcy', bb, bc), bd)) =
  ( (lxy, allKeysWeaken (\_, lw => ltTrans lw lxy) a1 lx, lby')
  , (lyz, lcy, allKeysWeaken (\_, lw => ltTrans lyz lw) d rz)
  , (lx, lby', ba, bb)
  , (lcy', rz, bc, bd) )

0 rotBSTRR : BST (STNode Black x vx a1 (STNode Red y vy b (STNode Red z vz c d))) ->
             BST (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d))
rotBSTRR (lx, (lxy, lxb, _), ba, (lby, (lyz, lcz, ldz), bb, (lcz', rdz, bc, bd))) =
  ( (lxy, allKeysWeaken (\_, lw => ltTrans lw lxy) a1 lx, lby)
  , (lyz, lcz, ldz)
  , (lx, lby, ba, bb)
  , (lcz', rdz, bc, bd) )

0 balanceLAllKeys : {0 p : Nat -> Type} -> (c : RBColor) -> (k : Nat) -> (v : a) -> (l, r : SumTree a) ->
                    AllKeys p (STNode c k v l r) -> AllKeys p (balanceL c k v l r)
balanceLAllKeys = elimBalanceL {P = \out, inp => AllKeys p inp -> AllKeys p out}
  (\_, _, _, _, _, _, _, _, _, _ => rotAllKeysL)
  (\_, _, _, _, _, _, _, _, _, _ => rotAllKeysLR)
  (\_, _, _, _, _ => id)

0 balanceRAllKeys : {0 p : Nat -> Type} -> (c : RBColor) -> (k : Nat) -> (v : a) -> (l, r : SumTree a) ->
                    AllKeys p (STNode c k v l r) -> AllKeys p (balanceR c k v l r)
balanceRAllKeys = elimBalanceR {P = \out, inp => AllKeys p inp -> AllKeys p out}
  (\_, _, _, _, _, _, _, _, _, _ => rotAllKeysRL)
  (\_, _, _, _, _, _, _, _, _, _ => rotAllKeysRR)
  (\_, _, _, _, _ => id)

0 balanceLBST : (c : RBColor) -> (k : Nat) -> (v : a) -> (l, r : SumTree a) ->
                BST (STNode c k v l r) -> BST (balanceL c k v l r)
balanceLBST = elimBalanceL {P = \out, inp => BST inp -> BST out}
  (\_, _, _, _, _, _, _, _, _, _ => rotBSTLL)
  (\_, _, _, _, _, _, _, _, _, _ => rotBSTLR)
  (\_, _, _, _, _ => id)

0 balanceRBST : (c : RBColor) -> (k : Nat) -> (v : a) -> (l, r : SumTree a) ->
                BST (STNode c k v l r) -> BST (balanceR c k v l r)
balanceRBST = elimBalanceR {P = \out, inp => BST inp -> BST out}
  (\_, _, _, _, _, _, _, _, _, _ => rotBSTRL)
  (\_, _, _, _, _, _, _, _, _, _ => rotBSTRR)
  (\_, _, _, _, _ => id)

0 lookupRotLL : (q, z, y, x : Nat) -> (vz, vy, vx : a) -> (a1, b, c, d : SumTree a) ->
                (0 lyz : LT y z) ->
                stLookup q (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d)) =
                stLookup q (STNode Black z vz (STNode Red y vy (STNode Red x vx a1 b) c) d)
lookupRotLL q z y _ _ _ _ _ _ _ _ lyz with (compareNat q y) proof cy
  _ | LT = rewrite ltCompareNat q z (ltTrans (compareLess q y cy) lyz) in rewrite cy in Refl
  _ | EQ = rewrite ltCompareNat q z (replace {p = \w => LT w z} (sym (compareSame q y cy)) lyz) in rewrite cy in Refl
  _ | GT with (compareNat q z)
    _ | LT = rewrite cy in Refl
    _ | EQ = Refl
    _ | GT = Refl

0 lookupRotLR : (q, z, x, y : Nat) -> (vz, vx, vy : a) -> (a1, b, c, d : SumTree a) ->
                (0 lxy : LT x y) -> (0 lyz : LT y z) ->
                stLookup q (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d)) =
                stLookup q (STNode Black z vz (STNode Red x vx a1 (STNode Red y vy b c)) d)
lookupRotLR q z x y _ _ _ _ _ _ _ lxy lyz with (compareNat q y) proof cy
  _ | LT = rewrite ltCompareNat q z (ltTrans (compareLess q y cy) lyz) in
           case compareNat q x of
             LT => Refl
             EQ => Refl
             GT => rewrite cy in Refl
  _ | EQ =
    let eqQY = compareSame q y cy
        ltQZ = replace {p = \w => LT w z} (sym eqQY) lyz
        gtQX = replace {p = \w => LT x w} (sym eqQY) lxy
    in rewrite ltCompareNat q z ltQZ in rewrite gtCompareNat q x gtQX in rewrite cy in Refl
  _ | GT = rewrite gtCompareNat q x (ltTrans lxy (compareGreater q y cy)) in
           case compareNat q z of
             LT => rewrite cy in Refl
             EQ => Refl
             GT => Refl

0 lookupRotRL : (q, x, z, y : Nat) -> (vx, vz, vy : a) -> (a1, b, c, d : SumTree a) ->
                (0 lxy : LT x y) -> (0 lyz : LT y z) ->
                stLookup q (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d)) =
                stLookup q (STNode Black x vx a1 (STNode Red z vz (STNode Red y vy b c) d))
lookupRotRL q x z y _ _ _ _ _ _ _ lxy lyz with (compareNat q y) proof cy
  _ | LT = rewrite ltCompareNat q z (ltTrans (compareLess q y cy) lyz) in
           case compareNat q x of
             LT => Refl
             EQ => Refl
             GT => rewrite cy in Refl
  _ | EQ =
    let eqQY = compareSame q y cy
        gtQX = replace {p = \w => LT x w} (sym eqQY) lxy
        ltQZ = replace {p = \w => LT w z} (sym eqQY) lyz
    in rewrite gtCompareNat q x gtQX in rewrite ltCompareNat q z ltQZ in rewrite cy in Refl
  _ | GT = rewrite gtCompareNat q x (ltTrans lxy (compareGreater q y cy)) in
           case compareNat q z of
             LT => rewrite cy in Refl
             EQ => Refl
             GT => Refl

0 lookupRotRR : (q, x, y, z : Nat) -> (vx, vy, vz : a) -> (a1, b, c, d : SumTree a) ->
                (0 lxy : LT x y) ->
                stLookup q (STNode Red y vy (STNode Black x vx a1 b) (STNode Black z vz c d)) =
                stLookup q (STNode Black x vx a1 (STNode Red y vy b (STNode Red z vz c d)))
lookupRotRR q x y _ _ _ _ _ _ _ _ lxy with (compareNat q y) proof cy
  _ | LT with (compareNat q x)
    _ | LT = Refl
    _ | EQ = Refl
    _ | GT = rewrite cy in Refl
  _ | EQ = rewrite gtCompareNat q x (replace {p = \w => LT x w} (sym (compareSame q y cy)) lxy) in rewrite cy in Refl
  _ | GT = rewrite gtCompareNat q x (ltTrans lxy (compareGreater q y cy)) in rewrite cy in Refl

0 stLookupBalanceL : (c : RBColor) -> (k : Nat) -> (v : a) -> (l, r : SumTree a) ->
                     (0 bst : BST (STNode c k v l r)) ->
                     (q : Nat) -> stLookup q (balanceL c k v l r) = stLookup q (STNode c k v l r)
stLookupBalanceL = elimBalanceL {P = \out, inp => (0 _ : BST inp) -> (q : Nat) -> stLookup q out = stLookup q inp}
  (\z, vz, y, vy, x, vx, a1, b, c, d, ((lyz, _, _), _, _, _), q => lookupRotLL q z y x vz vy vx a1 b c d lyz)
  (\z, vz, x, vx, y, vy, a1, b, c, d, ((_, (_, _, (lyz, _, _)), _), _, (_, (lxy, _, _), _), _), q => lookupRotLR q z x y vz vx vy a1 b c d lxy lyz)
  (\_, _, _, _, _, _, _ => Refl)

0 stLookupBalanceR : (c : RBColor) -> (k : Nat) -> (v : a) -> (l, r : SumTree a) ->
                     (0 bst : BST (STNode c k v l r)) ->
                     (q : Nat) -> stLookup q (balanceR c k v l r) = stLookup q (STNode c k v l r)
stLookupBalanceR = elimBalanceR {P = \out, inp => (0 _ : BST inp) -> (q : Nat) -> stLookup q out = stLookup q inp}
  (\x, vx, z, vz, y, vy, a1, b, c, d, (_, (_, (lxy, _, _), _), _, ((lyz, _, _), _, _, _)), q => lookupRotRL q x z y vx vz vy a1 b c d lxy lyz)
  (\x, vx, y, vy, z, vz, a1, b, c, d, (_, (lxy, _, _), _, _), q => lookupRotRR q x y z vx vy vz a1 b c d lxy)
  (\_, _, _, _, _, _, _ => Refl)

0 stInsertGoAllKeys : {0 p : Nat -> Type} -> (k : Nat) -> (v : a) -> (t, t' : SumTree a) ->
                      (0 pk : p k) -> (0 pt : AllKeys p t) ->
                      stInsertGo k v t = Right t' -> AllKeys p t'
stInsertGoAllKeys _ _ STLeaf _ pk _ eq = case eq of Refl => (pk, (), ())
stInsertGoAllKeys k v (STNode c k' v' l r) t' pk (pk', pl, pr) eq with (compareNat k k')
  _ | LT with (stInsertGo k v l) proof hl
    _ | Left _   = absurd eq
    _ | Right l' = case eq of
          Refl => balanceLAllKeys c k' v' l' r (pk', stInsertGoAllKeys k v l l' pk pl hl, pr)
  _ | EQ = absurd eq
  _ | GT with (stInsertGo k v r) proof hr
    _ | Left _   = absurd eq
    _ | Right r' = case eq of
          Refl => balanceRAllKeys c k' v' l r' (pk', pl, stInsertGoAllKeys k v r r' pk pr hr)

0 stInsertGoBST : (k : Nat) -> (v : a) -> (t, t' : SumTree a) ->
                  (0 bst : BST t) -> stInsertGo k v t = Right t' -> BST t'
stInsertGoBST _ _ STLeaf _ _ eq = case eq of Refl => ((), (), (), ())
stInsertGoBST k v (STNode c k' v' l r) t' (lk, rk, bl, br) eq with (compareNat k k') proof cmp
  _ | LT with (stInsertGo k v l) proof hl
    _ | Left _   = absurd eq
    _ | Right l' = case eq of
          Refl => balanceLBST c k' v' l' r
                    (stInsertGoAllKeys k v l l' (compareLess k k' cmp) lk hl, rk, stInsertGoBST k v l l' bl hl, br)
  _ | EQ = absurd eq
  _ | GT with (stInsertGo k v r) proof hr
    _ | Left _   = absurd eq
    _ | Right r' = case eq of
          Refl => balanceRBST c k' v' l r'
                    (lk, stInsertGoAllKeys k v r r' (compareGreater k k' cmp) rk hr, bl, stInsertGoBST k v r r' br hr)

0 stLookupLeaf : (k, q : Nat) -> (v : a) ->
                 stLookup q (STNode Red k v STLeaf STLeaf) = (if k == q then Just v else Nothing)
stLookupLeaf k q _ with (compareNat q k) proof cmpQ
  _ | LT = rewrite natNeqBoolFalse k q (\e => succNotLTEpred (replace {p = \w => LT w k} e (compareLess q k cmpQ))) in Refl
  _ | EQ = rewrite compareSame q k cmpQ in rewrite natEqSelf k in Refl
  _ | GT = rewrite natNeqBoolFalse k q (\e => succNotLTEpred (replace {p = \w => LT k w} (sym e) (compareGreater q k cmpQ))) in Refl

0 stNodeEqL : (c : RBColor) -> (k, k', q : Nat) -> (v, v' : a) -> (l, l', r : SumTree a) ->
              (0 ltKK' : LT k k') ->
              (0 ih : stLookup q l' = (if k == q then Just v else stLookup q l)) ->
              stLookup q (STNode c k' v' l' r) = (if k == q then Just v else stLookup q (STNode c k' v' l r))
stNodeEqL _ k k' q _ _ l l' r ltKK' ih with (compareNat q k') proof cmpQ
  _ | LT = ih
  _ | EQ =
    let notEQ = \e => succNotLTEpred (replace {p = \w => LT w k'} (trans e (compareSame q k' cmpQ)) ltKK')
    in rewrite natNeqBoolFalse k q notEQ in Refl
  _ | GT =
    let notEQ = \e => succNotLTEpred (ltTrans ltKK' (replace {p = \w => LT k' w} (sym e) (compareGreater q k' cmpQ)))
    in rewrite natNeqBoolFalse k q notEQ in Refl

0 stNodeEqR : (c : RBColor) -> (k, k', q : Nat) -> (v, v' : a) -> (l, r, r' : SumTree a) ->
              (0 gtKK' : LT k' k) ->
              (0 ih : stLookup q r' = (if k == q then Just v else stLookup q r)) ->
              stLookup q (STNode c k' v' l r') = (if k == q then Just v else stLookup q (STNode c k' v' l r))
stNodeEqR _ k k' q _ _ l r r' gtKK' ih with (compareNat q k') proof cmpQ
  _ | LT =
    let notEQ = \e => succNotLTEpred (ltTrans (compareLess q k' cmpQ) (replace {p = \w => LT k' w} e gtKK'))
    in rewrite natNeqBoolFalse k q notEQ in Refl
  _ | EQ =
    let notEQ = \e => succNotLTEpred (replace {p = \w => LT k' w} (trans e (compareSame q k' cmpQ)) gtKK')
    in rewrite natNeqBoolFalse k q notEQ in Refl
  _ | GT = ih

0 stInsertGoLookup : (k : Nat) -> (v : a) -> (t, t' : SumTree a) ->
                     (0 bst : BST t) -> stInsertGo k v t = Right t' ->
                     (q : Nat) -> stLookup q t' = (if k == q then Just v else stLookup q t)
stInsertGoLookup k v STLeaf _ _ eq q = case eq of Refl => stLookupLeaf k q v
stInsertGoLookup k v (STNode c k' v' l r) t' (lk, rk, bl, br) eq q with (compareNat k k') proof cmpK
  _ | LT with (stInsertGo k v l) proof hl
    _ | Left _   = absurd eq
    _ | Right l' = case eq of
          Refl =>
            let bl' = (stInsertGoAllKeys k v l l' (compareLess k k' cmpK) lk hl, rk, stInsertGoBST k v l l' bl hl, br)
            in trans (stLookupBalanceL c k' v' l' r bl' q)
                     (stNodeEqL c k k' q v v' l l' r (compareLess k k' cmpK) (stInsertGoLookup k v l l' bl hl q))
  _ | EQ = absurd eq
  _ | GT with (stInsertGo k v r) proof hr
    _ | Left _   = absurd eq
    _ | Right r' = case eq of
          Refl =>
            let br' = (lk, stInsertGoAllKeys k v r r' (compareGreater k k' cmpK) rk hr, bl, stInsertGoBST k v r r' br hr)
            in trans (stLookupBalanceR c k' v' l r' br' q)
                     (stNodeEqR c k k' q v v' l r r' (compareGreater k k' cmpK) (stInsertGoLookup k v r r' br hr q))

0 stLookupMakeBlack : (q : Nat) -> (t : SumTree a) -> stLookup q (makeBlack t) = stLookup q t
stLookupMakeBlack _ STLeaf = Refl
stLookupMakeBlack _ (STNode _ _ _ _ _) = Refl

0 makeBlackBST : (t : SumTree a) -> BST t -> BST (makeBlack t)
makeBlackBST STLeaf _ = ()
makeBlackBST (STNode _ _ _ _ _) b = b

public export
0 stBuildUniqueBST : (ss : List (Nat, a)) -> (t : SumTree a) -> stBuildUnique ss = Right t -> BST t
stBuildUniqueBST [] _ eq = case eq of Refl => ()
stBuildUniqueBST ((k, v) :: rest) t eq with (stBuildUnique rest) proof hr
  _ | Left _  = absurd eq
  _ | Right tr with (stInsertGo k v tr) proof hg
    _ | Left _   = absurd eq
    _ | Right t' = case eq of
          Refl => makeBlackBST t' (stInsertGoBST k v tr t' (stBuildUniqueBST rest tr hr) hg)

public export
0 stLookupBuildUnique : (ss : List (Nat, a)) -> (t : SumTree a) ->
                        stBuildUnique ss = Right t ->
                        (q : Nat) -> stLookup q t = lookupRow q ss
stLookupBuildUnique [] _ eq _ = case eq of Refl => Refl
stLookupBuildUnique ((k, v) :: rest) t eq q with (stBuildUnique rest) proof hr
  _ | Left _  = absurd eq
  _ | Right tr with (stInsertGo k v tr) proof hg
    _ | Left _   = absurd eq
    _ | Right t' = case eq of
          Refl =>
            trans (stLookupMakeBlack q t') $
            trans (stInsertGoLookup k v tr t' (stBuildUniqueBST rest tr hr) hg q) $
            ifThenElseEq (k == q) (Just v) (stLookup q tr) (lookupRow q rest)
              (stLookupBuildUnique rest tr hr q)
  where
    0 ifThenElseEq : (b : Bool) -> (x, y, z : Maybe a) -> y = z ->
                     (if b then x else y) = (if b then x else z)
    ifThenElseEq True  _ _ _ _   = Refl
    ifThenElseEq False _ _ _ eqY = eqY

0 lookupRowIn : (xs : List (Nat, a)) -> (k : Nat) -> (v : a) ->
                lookupRow k xs = Just v -> Elem (k, v) xs
lookupRowIn [] _ _ h = absurd h
lookupRowIn ((k1, v1) :: rest) k v h with (k1 == k) proof eq
  _ | True = case h of Refl => rewrite natEqSound k1 k eq in Here
  _ | False = There (lookupRowIn rest k v h)

public export
0 stLookupBuildUniqueElem : (ss : List (Nat, a)) -> (t : SumTree a) ->
                            stBuildUnique ss = Right t ->
                            (k : Nat) -> (v : a) ->
                            stLookup k t = Just v -> Elem (k, v) ss
stLookupBuildUniqueElem ss t built k v lk =
  lookupRowIn ss k v (trans (sym (stLookupBuildUnique ss t built k)) lk)

0 stInsertGoFresh : (k : Nat) -> (v : a) -> (t, t' : SumTree a) ->
                    stInsertGo k v t = Right t' -> stLookup k t = Nothing
stInsertGoFresh _ _ STLeaf _ _ = Refl
stInsertGoFresh k v (STNode _ k' _ l r) _ eq with (compareNat k k')
  _ | LT with (stInsertGo k v l) proof hl
    _ | Left _   = absurd eq
    _ | Right l' = stInsertGoFresh k v l l' hl
  _ | EQ = absurd eq
  _ | GT with (stInsertGo k v r) proof hr
    _ | Left _   = absurd eq
    _ | Right r' = stInsertGoFresh k v r r' hr

0 elemNotFresh : (ss : List (Nat, a)) -> (t : SumTree a) ->
                 stBuildUnique ss = Right t ->
                 (k : Nat) -> (v : a) -> Elem (k, v) ss -> stLookup k t = Just v
elemNotFresh [] _ _ _ _ el = absurd el
elemNotFresh ((k1, v1) :: rest) t eq k v el with (stBuildUnique rest) proof hr
  _ | Left _  = absurd eq
  _ | Right tr with (stInsertGo k1 v1 tr) proof hg
    _ | Left _   = absurd eq
    _ | Right t' = case eq of
          Refl => case el of
            Here =>
              trans (stLookupMakeBlack k t') $
              rewrite stInsertGoLookup k v1 tr t' (stBuildUniqueBST rest tr hr) hg k in
              rewrite natEqSelf k in Refl
            There q =>
              let ih = elemNotFresh rest tr hr k v q
                  notEq : (k1 = k) -> Void
                  notEq e = absurd (trans (sym (rewrite e in stInsertGoFresh k v1 tr t' hg)) ih)
              in trans (stLookupMakeBlack k t') $
                 rewrite stInsertGoLookup k1 v1 tr t' (stBuildUniqueBST rest tr hr) hg k in
                 rewrite natNeqBoolFalse k1 k notEq in ih

public export
0 stBuildUniqueLookupElem : (ss : List (Nat, a)) -> (t : SumTree a) ->
                            stBuildUnique ss = Right t ->
                            (k : Nat) -> (v : a) ->
                            Elem (k, v) ss -> stLookup k t = Just v
stBuildUniqueLookupElem = elemNotFresh

public export
0 stBuildUniqueUnique : (ss : List (Nat, a)) -> (t : SumTree a) ->
                        stBuildUnique ss = Right t ->
                        (k : Nat) -> (v1, v2 : a) ->
                        Elem (k, v1) ss -> Elem (k, v2) ss -> v1 = v2
stBuildUniqueUnique ss t built k v1 v2 e1 e2 =
  case trans (sym (stBuildUniqueLookupElem ss t built k v1 e1))
             (stBuildUniqueLookupElem ss t built k v2 e2) of
    Refl => Refl

-- Reverse-edge immutable-sum BFS state & termination measure

public export
record ImmWork where
  constructor MkImmWork
  good  : SumTree Bool
  queue : List Nat
  rev   : SumTree (List Nat)

public export
addRevEdges : Nat -> List Nat -> SumTree (List Nat) -> SumTree (List Nat)
addRevEdges _ [] rev = rev
addRevEdges sid (d :: ds) rev = addRevEdges sid ds (stModify d (sid ::) rev)

public export
enqueueBad : SumTree Bool -> List Nat -> List Nat -> (SumTree Bool, List Nat)
enqueueBad good q [] = (good, q)
enqueueBad good q (p :: ps) = case stMarkFalse p good of
  (True, good')  => enqueueBad good' (p :: q) ps
  (False, good') => enqueueBad good' q ps

public export
stepImmutable : SumTree (List (List Ty)) -> ImmWork -> (Nat, List (List Ty)) -> ImmWork
stepImmutable base (MkImmWork good q rev) (sid, cs) =
  case inspectCtors ImmutableResult (\d, ds => Just (d :: ds)) cs (the (List Nat) []) of
    Nothing =>
      let bq = enqueueBad good q [sid]
      in MkImmWork (fst bq) (snd bq) rev
    Just deps =>
      if all (\d => isJust (stLookup d base)) deps
        then MkImmWork good q (addRevEdges sid deps rev)
        else let bq = enqueueBad good q [sid]
             in MkImmWork (fst bq) (snd bq) rev

public export
initImmutable : SumTree (List (List Ty)) -> SumRows -> ImmWork -> ImmWork
initImmutable _ [] st = st
initImmutable base (row :: rows) st = initImmutable base rows (stepImmutable base st row)

public export
0 countTrue : SumTree Bool -> Nat
countTrue STLeaf = Z
countTrue (STNode _ _ True  l r) = S (countTrue l + countTrue r)
countTrue (STNode _ _ False l r) = countTrue l + countTrue r

public export
0 countTrueAllTrue : (t : SumTree a) -> countTrue (stMap (\_ => True) t) = stSize t
countTrueAllTrue STLeaf = Refl
countTrueAllTrue (STNode _ _ _ l r) =
  cong S (cong2 (+) (countTrueAllTrue l) (countTrueAllTrue r))

public export
0 markedCount : (Bool, SumTree Bool) -> Nat
markedCount (True,  t) = S (countTrue t)
markedCount (False, t) = countTrue t

public export
0 stMarkFalseCount : (q : Nat) -> (t : SumTree Bool) ->
                     markedCount (stMarkFalse q t) = countTrue t
stMarkFalseCount _ STLeaf = Refl
stMarkFalseCount q (STNode _ k v l r) with (compareNat q k)
  _ | LT with (stMarkFalse q l) proof hl
    _ | (True, l') =
      let ih = replace {p = \x => markedCount x = countTrue l} hl (stMarkFalseCount q l)
      in case v of
           True  => cong S (cong (+ countTrue r) ih)
           False => cong (+ countTrue r) ih
    _ | (False, l') =
      let ih = replace {p = \x => markedCount x = countTrue l} hl (stMarkFalseCount q l)
      in case v of
           True  => cong S (cong (+ countTrue r) ih)
           False => cong (+ countTrue r) ih
  _ | EQ = case v of
             True  => Refl
             False => Refl
  _ | GT with (stMarkFalse q r) proof hr
    _ | (True, r') =
      let ih = replace {p = \x => markedCount x = countTrue r} hr (stMarkFalseCount q r)
      in case v of
           True  => cong S (trans (plusSuccRightSucc (countTrue l) (countTrue r')) (cong (countTrue l +) ih))
           False => trans (plusSuccRightSucc (countTrue l) (countTrue r')) (cong (countTrue l +) ih)
    _ | (False, r') =
      let ih = replace {p = \x => markedCount x = countTrue r} hr (stMarkFalseCount q r)
      in case v of
           True  => cong S (cong (countTrue l +) ih)
           False => cong (countTrue l +) ih

public export
0 enqueueBadMeasure : (good : SumTree Bool) -> (q, ps : List Nat) ->
                      countTrue (fst (enqueueBad good q ps)) + length (snd (enqueueBad good q ps)) = countTrue good + length q
enqueueBadMeasure _ _ [] = Refl
enqueueBadMeasure good q (p :: ps) with (stMarkFalse p good) proof hp
  _ | (True, good') =
    let ih = enqueueBadMeasure good' (p :: q) ps
        mc = replace {p = \x => markedCount x = countTrue good} hp (stMarkFalseCount p good)
    in trans ih (trans (sym (plusSuccRightSucc (countTrue good') (length q))) (cong (+ length q) mc))
  _ | (False, good') =
    let ih = enqueueBadMeasure good' q ps
        mc = replace {p = \x => markedCount x = countTrue good} hp (stMarkFalseCount p good)
    in trans ih (cong (+ length q) mc)

public export
0 stepImmutableMeasure : (base : SumTree (List (List Ty))) -> (st : ImmWork) -> (row : (Nat, List (List Ty))) ->
                         let st' = stepImmutable base st row
                         in countTrue st'.good + length st'.queue = countTrue st.good + length st.queue
stepImmutableMeasure base (MkImmWork good q rev) (sid, cs)
  with (inspectCtors ImmutableResult (\d, ds => Just (d :: ds)) cs (the (List Nat) []))
  _ | Nothing = enqueueBadMeasure good q [sid]
  _ | Just deps with (all (\d => isJust (stLookup d base)) deps)
    _ | True  = Refl
    _ | False = enqueueBadMeasure good q [sid]

public export
0 initImmutableMeasure : (base : SumTree (List (List Ty))) -> (rows : SumRows) -> (st : ImmWork) ->
                         let st' = initImmutable base rows st
                         in countTrue st'.good + length st'.queue = countTrue st.good + length st.queue
initImmutableMeasure _ [] _ = Refl
initImmutableMeasure base (row :: rows) st =
  trans (initImmutableMeasure base rows (stepImmutable base st row))
        (stepImmutableMeasure base st row)

public export
0 emptyQueueBudget : (a, b : Nat) -> LTE (a + S b) Z -> Void
emptyQueueBudget a b ok = uninhabited (replace {p = \n => LTE n Z} (sym (plusSuccRightSucc a b)) ok)

mutual
  ||| Drain the bad-sum reverse-edge queue under the exact invariant
  ||| `countTrue good + length q <= budget`. Each distinct sum flips from `True`
  ||| to `False` at most once, so `Z` with an inhabited queue is impossible.
  public export
  total
  propagateBad : (budget : Nat) -> (good : SumTree Bool) -> (q : List Nat) -> (rev : SumTree (List Nat)) ->
                 (0 ok : LTE (countTrue good + length q) budget) -> SumTree Bool
  propagateBad _ good [] _ _ = good
  propagateBad Z good (_ :: q) _ ok = void (emptyQueueBudget (countTrue good) (length q) ok)
  propagateBad (S k) good (u :: q) rev ok =
    let revU = fromMaybe [] (stLookup u rev)
    in propagateNext k (enqueueBad good q revU) rev
         (fromLteSucc (replace {p = \n => LTE n (S k)}
           (trans (sym (plusSuccRightSucc (countTrue good) (length q)))
                  (cong S (sym (enqueueBadMeasure good q revU)))) ok))

  public export
  total
  propagateNext : (k : Nat) -> (next : (SumTree Bool, List Nat)) -> (rev : SumTree (List Nat)) ->
                  (0 ok : LTE (countTrue (fst next) + length (snd next)) k) -> SumTree Bool
  propagateNext k next rev ok = propagateBad k (fst next) (snd next) rev ok

-- Single-key update and single true-to-false enqueue transition laws.
public export
0 stLookupMap : (f : a -> b) -> (t : SumTree a) -> (q : Nat) ->
                stLookup q (stMap f t) = map f (stLookup q t)
stLookupMap _ STLeaf _ = Refl
stLookupMap f (STNode _ k v l r) q with (compareNat q k)
  _ | LT = stLookupMap f l q
  _ | EQ = Refl
  _ | GT = stLookupMap f r q

public export
0 stLookupModifySame : (k : Nat) -> (f : a -> a) -> (t : SumTree a) ->
                       stLookup k (stModify k f t) = map f (stLookup k t)
stLookupModifySame _ _ STLeaf = Refl
stLookupModifySame k f (STNode _ k' v l r) with (compareNat k k') proof cmpK
  _ | LT = rewrite cmpK in stLookupModifySame k f l
  _ | EQ = rewrite cmpK in Refl
  _ | GT = rewrite cmpK in stLookupModifySame k f r

public export
0 stLookupModifyAt : u = d -> (f : a -> a) -> (t : SumTree a) ->
                     stLookup u (stModify d f t) = map f (stLookup d t)
stLookupModifyAt Refl = stLookupModifySame _

public export
0 stLookupModifyOther : (q, k : Nat) -> (Not (q = k)) -> (f : a -> a) -> (t : SumTree a) ->
                        stLookup q (stModify k f t) = stLookup q t
stLookupModifyOther _ _ _ _ STLeaf = Refl
stLookupModifyOther q k neq f (STNode _ k' v l r) with (compareNat k k') proof cmpK
  _ | LT with (compareNat q k')
    _ | LT = stLookupModifyOther q k neq f l
    _ | EQ = Refl
    _ | GT = Refl
  _ | EQ with (compareNat q k') proof cmpQ
    _ | LT = Refl
    _ | EQ = void (neq (trans (compareSame q k' cmpQ) (sym (compareSame k k' cmpK))))
    _ | GT = Refl
  _ | GT with (compareNat q k')
    _ | LT = Refl
    _ | EQ = Refl
    _ | GT = stLookupModifyOther q k neq f r

public export
0 stMarkFalseTrueIff : (k : Nat) -> (t : SumTree Bool) ->
                       fst (stMarkFalse k t) = (stLookup k t == Just True)
stMarkFalseTrueIff _ STLeaf = Refl
stMarkFalseTrueIff k (STNode _ k' v l r) with (compareNat k k')
  _ | LT with (stMarkFalse k l) proof hl
    _ | (ch, l') = replace {p = \p => fst p = (stLookup k l == Just True)} hl (stMarkFalseTrueIff k l)
  _ | EQ = case v of { True => Refl; False => Refl }
  _ | GT with (stMarkFalse k r) proof hr
    _ | (ch, r') = replace {p = \p => fst p = (stLookup k r == Just True)} hr (stMarkFalseTrueIff k r)

public export
0 stLookupMarkFalseSame : (k : Nat) -> (t : SumTree Bool) ->
                          stLookup k (snd (stMarkFalse k t)) = map (\_ => False) (stLookup k t)
stMarkFalseSame _ STLeaf = Refl
stLookupMarkFalseSame k (STNode _ k' v l r) with (compareNat k k') proof cmpK
  _ | LT with (stMarkFalse k l) proof hl
    _ | (ch, l') = rewrite cmpK in replace {p = \p => stLookup k (snd p) = map (\_ => False) (stLookup k l)} hl (stLookupMarkFalseSame k l)
  _ | EQ = case v of { True => rewrite cmpK in Refl; False => rewrite cmpK in Refl }
  _ | GT with (stMarkFalse k r) proof hr
    _ | (ch, r') = rewrite cmpK in replace {p = \p => stLookup k (snd p) = map (\_ => False) (stLookup k r)} hr (stLookupMarkFalseSame k r)

public export
0 stLookupMarkFalseOther : (q, k : Nat) -> (Not (q = k)) -> (t : SumTree Bool) ->
                           stLookup q (snd (stMarkFalse k t)) = stLookup q t
stMarkFalseOther _ _ _ STLeaf = Refl
stLookupMarkFalseOther q k neq (STNode _ k' v l r) with (compareNat k k') proof cmpK
  _ | LT with (stMarkFalse k l) proof hl
    _ | (_, l') with (compareNat q k')
      _ | LT = replace {p = \p => stLookup q (snd p) = stLookup q l} hl (stLookupMarkFalseOther q k neq l)
      _ | EQ = Refl
      _ | GT = Refl
  _ | EQ with (compareNat q k') proof cmpQ
    _ | LT = case v of
               True  => rewrite cmpQ in Refl
               False => rewrite cmpQ in Refl
    _ | EQ = void (neq (trans (compareSame q k' cmpQ) (sym (compareSame k k' cmpK))))
    _ | GT = case v of
               True  => rewrite cmpQ in Refl
               False => rewrite cmpQ in Refl
  _ | GT with (stMarkFalse k r) proof hr
    _ | (_, r') with (compareNat q k')
      _ | LT = Refl
      _ | EQ = Refl
      _ | GT = replace {p = \p => stLookup q (snd p) = stLookup q r} hr (stLookupMarkFalseOther q k neq r)

0 isJustMap : (f : a -> b) -> (m : Maybe a) -> isJust (map f m) = isJust m
isJustMap _ Nothing  = Refl
isJustMap _ (Just _) = Refl

public export
0 stLookupAddRevDom : (sid : Nat) -> (ds : List Nat) -> (rev : SumTree (List Nat)) -> (q : Nat) ->
                      isJust (stLookup q (addRevEdges sid ds rev)) = isJust (stLookup q rev)
stLookupAddRevDom _ [] _ _ = Refl
stLookupAddRevDom sid (d :: ds) rev q =
  let step = case decEq q d of
        Yes eq => rewrite eq in rewrite stLookupModifySame d (sid ::) rev in isJustMap (sid ::) (stLookup d rev)
        No neq => rewrite stLookupModifyOther q d neq (sid ::) rev in Refl
  in trans (stLookupAddRevDom sid ds (stModify d (sid ::) rev) q) step

0 elemConsMapJust : (sid : Nat) -> (m : Maybe (List Nat)) -> isJust m = True ->
                    elem sid (fromMaybe (the (List Nat) []) (map (sid ::) m)) = True
elemConsMapJust _ Nothing h = absurd h
elemConsMapJust sid (Just _) _ = rewrite natEqSelf sid in Refl

0 elemConsKeep : (sid, x : Nat) -> (m : Maybe (List Nat)) ->
                 elem sid (fromMaybe (the (List Nat) []) m) = True ->
                 elem sid (fromMaybe (the (List Nat) []) (map (x ::) m)) = True
elemConsKeep _ _ Nothing h = absurd h
elemConsKeep sid x (Just ys) h with (sid == x)
  _ | True  = Refl
  _ | False = h

public export
0 stLookupAddRevHit : (sid : Nat) -> (ds : List Nat) -> (rev : SumTree (List Nat)) ->
                      (d : Nat) -> elem d ds = True -> isJust (stLookup d rev) = True ->
                      elem sid (fromMaybe (the (List Nat) []) (stLookup d (addRevEdges sid ds rev))) = True
stLookupAddRevHit _ [] _ _ el _ = absurd el
stLookupAddRevHit sid (x :: ds) rev d el dom with (d == x) proof eq
  _ | True =
    let eqDX = natEqSound d x eq
        after = rewrite eqDX in rewrite stLookupModifySame x (sid ::) rev in
                elemConsMapJust sid (stLookup x rev) (replace {p = \y => isJust (stLookup y rev) = True} eqDX dom)
    in goKeep ds (stModify x (sid ::) rev) after
    where
      goKeep : (ys : List Nat) -> (t : SumTree (List Nat)) ->
               elem sid (fromMaybe (the (List Nat) []) (stLookup d t)) = True ->
               elem sid (fromMaybe (the (List Nat) []) (stLookup d (addRevEdges sid ys t))) = True
      goKeep [] _ h = h
      goKeep (y :: ys) t h = goKeep ys (stModify y (sid ::) t) $
        case decEq d y of
          Yes eqY => rewrite eqY in rewrite stLookupModifySame y (sid ::) t in
                     elemConsKeep sid sid (stLookup y t) (replace {p = \z => elem sid (fromMaybe (the (List Nat) []) (stLookup z t)) = True} eqY h)
          No neqY => rewrite stLookupModifyOther d y neqY (sid ::) t in h
  _ | False =
    let dom' = case decEq d x of
                 Yes e => absurd (trans (sym eq) (rewrite e in natEqSelf x))
                 No ne => rewrite stLookupModifyOther d x ne (sid ::) rev in dom
    in stLookupAddRevHit sid ds (stModify x (sid ::) rev) d el dom'

0 elemConsInv : (sid, p : Nat) -> (m : Maybe (List Nat)) ->
                elem p (fromMaybe (the (List Nat) []) (map (sid ::) m)) = True ->
                Either (elem p (fromMaybe (the (List Nat) []) m) = True) (p = sid)
elemConsInv _ _ Nothing h = absurd h
elemConsInv sid p (Just ys) h with (p == sid) proof epEq
  _ | True  = Right (natEqSound p sid epEq)
  _ | False = Left h

0 orTrueStep : (b : Bool) -> {0 rest : Bool} -> rest = True -> (b || Delay rest) = True
orTrueStep True  _ = Refl
orTrueStep False h = h

public export
0 stLookupAddRevFrom : (sid : Nat) -> (ds : List Nat) -> (rev : SumTree (List Nat)) ->
                       (u, p : Nat) ->
                       elem p (fromMaybe (the (List Nat) []) (stLookup u (addRevEdges sid ds rev))) = True ->
                       Either (elem p (fromMaybe (the (List Nat) []) (stLookup u rev)) = True) (p = sid, elem u ds = True)
stLookupAddRevFrom _ [] _ _ _ h = Left h
stLookupAddRevFrom sid (d :: ds) rev u p h =
  case stLookupAddRevFrom sid ds (stModify d (sid ::) rev) u p h of
    Right (ep, el) => Right (ep, orTrueStep (u == d) el)
    Left prev => case decEq u d of
      No ne => Left (replace {p = \m => elem p (fromMaybe (the (List Nat) []) m) = True} (stLookupModifyOther u d ne (sid ::) rev) prev)
      Yes eqUD =>
        let prev' = replace {p = \m => elem p (fromMaybe (the (List Nat) []) m) = True} (stLookupModifyAt eqUD (sid ::) rev) prev
        in case elemConsInv sid p (stLookup d rev) prev' of
             Right ep => Right (ep, rewrite eqUD in rewrite natEqSelf d in Refl)
             Left pr  => Left (rewrite eqUD in pr)

public export
initImmState : SumTree (List (List Ty)) -> SumRows -> ImmWork
initImmState base rows = initImmutable base rows (MkImmWork (stMap (\_ => True) base) [] (stMap (\_ => []) base))

public export
finishImmutable : (budget : Nat) -> (st : ImmWork) ->
                  (0 ok : LTE (countTrue st.good + length st.queue) budget) -> SumTree Bool
finishImmutable budget st ok = propagateBad budget st.good st.queue st.rev ok

public export
0 initImmutableBudget : (base : SumTree (List (List Ty))) -> (rows : SumRows) ->
                        LTE (countTrue (initImmState base rows).good + length (initImmState base rows).queue) (stSize base)
initImmutableBudget base rows =
  replace {p = \n => LTE n (stSize base)}
    (sym (trans (initImmutableMeasure base rows (MkImmWork (stMap (\_ => True) base) [] (stMap (\_ => []) base)))
                (trans (plusZeroRightNeutral (countTrue (stMap (\_ => True) base))) (countTrueAllTrue base))))
    reflexive

-- Called only on the `Left` duplicate error path to preserve exact
-- left-to-right duplicate error precedence.
public export
firstDupKey : Nat -> List (Nat, a) -> Nat
firstDupKey fallback = go SS.empty
  where
    go : SS.SortedSet Nat -> List (Nat, a) -> Nat
    go _ [] = fallback
    go seen ((k, _) :: rest) =
      if SS.contains k seen then k else go (SS.insert k seen) rest

public export
finishImmutableBase : SumTree (List (List Ty)) -> SumRows -> SumTree Bool
finishImmutableBase base rows =
  finishImmutable (stSize base) (initImmState base rows) (initImmutableBudget base rows)
