-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Switch

import Data.List
import Data.Maybe
import Data.Nat
import Data.DPair
import Decidable.Equality
import Data.SortedMap as SM
import UOp.Id

%default total

public export
data SwitchFact = SoleKey Integer | ExcludesZero | ExcludesOne | AnyKey

-- Nothing denotes a default or a confluence. Only an unmerged case
-- may supply an equality. The ordered index holds one row per destination.
Row : Type
Row = (RegionId, Maybe Integer)

data Rising : Nat -> List Row -> Type where
  End : Rising lo []
  Step : LTE lo r.ordinal -> Rising (S r.ordinal) rest -> Rising lo ((r, label) :: rest)

data Via : RegionId -> Maybe Integer -> List Row -> Type where
  Exact : Via r k ((r, k) :: xs)
  Common : Via r k ((r, Nothing) :: xs)
  More : Via r k xs -> Via r k (x :: xs)

data Member : RegionId -> List Row -> Type where
  Front : Member r ((r, k) :: xs)
  Back : Member r xs -> Member r (x :: xs)

-- An insertion either introduces a fresh row or forgets the old key.
-- The surrounding rows do not change when a full node splits.
data Edit : RegionId -> Integer -> List Row -> List Row -> Type where
  Added : Edit r k xs ((r,Just k) :: xs)
  Shared : r = i -> Edit r k ((i,label) :: xs) ((i,Nothing) :: xs)
  Past : Edit r k xs ys -> Edit r k (row :: xs) (row :: ys)

0 brings : Edit r k xs ys -> Via r (Just k) ys
brings Added = Exact
brings (Shared Refl) = Common
brings (Past e) = More (brings e)

0 retains : Edit r k xs ys -> Via s label xs -> Via s label ys
retains Added p = More p
retains (Shared _) Exact = Common
retains (Shared _) Common = Common
retains (Shared _) (More p) = More p
retains (Past _) Exact = Exact
retains (Past _) Common = Common
retains (Past e) (More p) = More (retains e p)

0 origin : Edit r k xs ys -> Member s ys -> Either (s = r) (Member s xs)
origin Added Front = Left Refl
origin Added (Back p) = Right p
origin (Shared _) Front = Right Front
origin (Shared _) (Back p) = Right (Back p)
origin (Past _) Front = Right Front
origin (Past e) (Back p) = map Back (origin e p)

export
0 compareLess : (x, y : Nat) -> compareNat x y = LT -> LT x y
compareLess Z Z Refl impossible
compareLess Z (S _) _ = LTESucc LTEZero
compareLess (S _) Z Refl impossible
compareLess (S x) (S y) prf = LTESucc (compareLess x y prf)

export
0 compareSame : (x, y : Nat) -> compareNat x y = EQ -> x = y
compareSame Z Z _ = Refl
compareSame Z (S _) Refl impossible
compareSame (S _) Z Refl impossible
compareSame (S x) (S y) prf = cong S (compareSame x y prf)

0 same : (x, y : RegionId) -> compareNat x.ordinal y.ordinal = EQ -> x = y
same x y prf = ordinalInjective (compareSame x.ordinal y.ordinal prf)

export
0 compareGreater : (x, y : Nat) -> compareNat x y = GT -> LT y x
compareGreater Z Z Refl impossible
compareGreater Z (S _) Refl impossible
compareGreater (S _) Z _ = LTESucc LTEZero
compareGreater (S x) (S y) prf = LTESucc (compareGreater x y prf)

-- The erased gaps witness strict destination order. Equal child heights
-- bound the path rebuilt for any occurrence, even with sparse labels.
Room : Nat -> Maybe Nat -> Type
Room lo Nothing = ()
Room lo (Just hi) = LTE lo hi

data Tree : Nat -> Nat -> Maybe Nat -> Type where
  Leaf : (0 room : Room lo hi) -> Tree 0 lo hi
  Two : (i : RegionId) -> Maybe Integer ->
        Tree n lo (Just i.ordinal) -> Tree n (S i.ordinal) hi -> Tree (S n) lo hi
  Three : (i : RegionId) -> Maybe Integer -> (j : RegionId) -> Maybe Integer ->
          Tree n lo (Just i.ordinal) -> Tree n (S i.ordinal) (Just j.ordinal) ->
          Tree n (S j.ordinal) hi -> Tree (S n) lo hi

collect : (RegionId -> Maybe Integer -> a) -> Tree n lo hi -> List a -> List a
collect f (Leaf _) tail = tail
collect f (Two i a l r) tail = collect f l (f i a :: collect f r tail)
collect f (Three i a j b l m r) tail =
  collect f l (f i a :: collect f m (f j b :: collect f r tail))

0 through : (t : Tree n lo hi) -> Edit r k xs ys ->
            Edit r k (collect MkPair t xs) (collect MkPair t ys)
through (Leaf _) p = p
through (Two _ _ l r) p = through l (Past (through r p))
through (Three _ _ _ _ l m r) p = through l (Past (through m (Past (through r p))))

data Growth : Nat -> Nat -> Maybe Nat -> Type where
  Fit : Tree n lo hi -> Growth n lo hi
  Split : (i : RegionId) -> Maybe Integer ->
          Tree n lo (Just i.ordinal) -> Tree n (S i.ordinal) hi -> Growth n lo hi

0 grown : Growth n lo hi -> List Row -> List Row
grown (Fit t) xs = collect MkPair t xs
grown (Split i a l r) xs = collect MkPair l ((i,a) :: collect MkPair r xs)

insertDestination : (r : RegionId) -> (k : Integer) -> (t : Tree n lo hi) ->
                    (0 low : LTE lo r.ordinal) -> (0 high : Room (S r.ordinal) hi) ->
                    Subset (Growth n lo hi) (\u => (xs : List Row) ->
                      Edit r k (collect MkPair t xs) (grown u xs))
insertDestination r k (Leaf _) low high =
  Element (Split r (Just k) (Leaf low) (Leaf high)) (\_ => Added)
insertDestination r k (Two i a l h) low high with (compareNat r.ordinal i.ordinal) proof c
  _ | EQ = Element (Fit (Two i Nothing l h)) (\_ => through l (Shared (same r i c)))
  _ | LT = case insertDestination r k l low (compareLess r.ordinal i.ordinal c) of
    Element (Fit u) p => Element (Fit (Two i a u h)) (\xs => p ((i,a) :: collect MkPair h xs))
    Element (Split j b u v) p =>
      Element (Fit (Three j b i a u v h)) (\xs => p ((i,a) :: collect MkPair h xs))
  _ | GT = case insertDestination r k h (compareGreater r.ordinal i.ordinal c) high of
    Element (Fit u) p => Element (Fit (Two i a l u)) (\xs => through l (Past (p xs)))
    Element (Split j b u v) p =>
      Element (Fit (Three i a j b l u v)) (\xs => through l (Past (p xs)))
insertDestination r k (Three i a j b l m h) low high with (compareNat r.ordinal i.ordinal) proof c
  _ | EQ = Element (Fit (Three i Nothing j b l m h)) (\_ => through l (Shared (same r i c)))
  _ | LT = case insertDestination r k l low (compareLess r.ordinal i.ordinal c) of
    Element (Fit u) p => Element (Fit (Three i a j b u m h))
        (\xs => p ((i,a) :: collect MkPair m ((j,b) :: collect MkPair h xs)))
    Element (Split s z u v) p => Element (Split i a (Two s z u v) (Two j b m h))
        (\xs => p ((i,a) :: collect MkPair m ((j,b) :: collect MkPair h xs)))
  _ | GT with (compareNat r.ordinal j.ordinal) proof e
    _ | EQ = Element (Fit (Three i a j Nothing l m h))
        (\_ => through l (Past (through m (Shared (same r j e)))))
    _ | LT = case insertDestination r k m (compareGreater r.ordinal i.ordinal c) (compareLess r.ordinal j.ordinal e) of
      Element (Fit u) p => Element (Fit (Three i a j b l u h))
          (\xs => through l (Past (p ((j,b) :: collect MkPair h xs))))
      Element (Split s z u v) p => Element (Split s z (Two i a l u) (Two j b v h))
          (\xs => through l (Past (p ((j,b) :: collect MkPair h xs))))
    _ | GT = case insertDestination r k h (compareGreater r.ordinal j.ordinal e) high of
      Element (Fit u) p => Element (Fit (Three i a j b l m u))
          (\xs => through l (Past (through m (Past (p xs)))))
      Element (Split s z u v) p => Element (Split j b (Two i a l m) (Two s z u v))
          (\xs => through l (Past (through m (Past (p xs)))))

data Table : Type where
  Root : Tree n 0 Nothing -> Table

entries : (RegionId -> Maybe Integer -> a) -> Table -> List a
entries f (Root t) = collect f t []

0 tableRows : Table -> List Row
tableRows = entries MkPair

record Insertion (0 r : RegionId) (0 k : Integer) (0 old : Table) where
  constructor Change
  updated : Table
  0 edit : Edit r k (tableRows old) (tableRows updated)

recordEdge : (r : RegionId) -> (k : Integer) -> (t : Table) -> Insertion r k t
recordEdge r k (Root t) = case insertDestination r k t LTEZero () of
  Element (Fit u) p => Change (Root u) (p [])
  Element (Split i a l h) p => Change (Root (Two i a l h)) (p [])

indexArms : List (Integer,RegionId) -> RegionId -> Table
indexArms [] d = Root (Two d Nothing (Leaf LTEZero) (Leaf ()))
indexArms ((k,r) :: rest) d = (recordEdge r k (indexArms rest d)).updated

data Boundary : Maybe Nat -> List Row -> Type where
  Upper : Boundary Nothing []
  Below : Rising (S i.ordinal) xs -> Boundary (Just i.ordinal) ((i,k) :: xs)

0 ordered : (t : Tree n lo hi) -> Boundary hi xs -> Rising lo (collect MkPair t xs)
ordered (Leaf _) Upper = End
ordered (Leaf le) (Below rest) = Step le rest
ordered (Two _ _ l r) p = ordered l (Below (ordered r p))
ordered (Three _ _ _ _ l m r) p = ordered l (Below (ordered m (Below (ordered r p))))

0 treeOrder : (t : Table) -> Rising 0 (tableRows t)
treeOrder (Root t) = ordered t Upper

-- The predicate uses exactly the comparison in Data.List.lookup.
-- Integer equality is a primitive on either execution host.
public export
Holds : Integer -> SwitchFact -> Type
Holds x (SoleKey k) = (x == k) = True
Holds x ExcludesZero = Not (x = 0)
Holds x ExcludesOne = Not (x = 1)
Holds x AnyKey = ()

public export
dispatch : Integer -> List (Integer,RegionId) -> RegionId -> RegionId
dispatch x arms d = fromMaybe d (Data.List.lookup x arms)

data Match : Integer -> Maybe Integer -> Type where
  Hit : (x == k) = True -> Match x (Just k)
  DefaultEdge : Match x Nothing

data Reached : Integer -> RegionId -> List Row -> Type where
  Arrival : Match x k -> Via r k xs -> Reached x r xs

0 route : (x : Integer) -> (arms : List (Integer,RegionId)) -> (d : RegionId) ->
          Reached x (dispatch x arms d) (tableRows (indexArms arms d))
route x [] d = Arrival DefaultEdge Common
route x ((k,r) :: rest) d with (x == k) proof eq
  _ | True = Arrival (Hit eq) (brings (recordEdge r k (indexArms rest d)).edit)
  _ | False = case route x rest d of
    Arrival m occurs => Arrival m (retains (recordEdge r k (indexArms rest d)).edit occurs)

emitFact : RegionId -> RegionId -> RegionId -> Maybe Integer -> (RegionId, SwitchFact)
emitFact z o r label = (r, case label of
  Just k => SoleKey k
  Nothing => if r /= z then ExcludesZero else if r /= o then ExcludesOne else AnyKey)

0 summary : RegionId -> RegionId -> Row -> (RegionId, SwitchFact)
summary z o (r, key) = emitFact z o r key

-- Clients that only visit destinations need neither discriminator facts
-- nor the two exceptional dispatches used for Boolean refinements.
export
switchTargets : List (Integer,RegionId) -> RegionId -> List RegionId
switchTargets arms d = entries (\r,_ => r) (indexArms arms d)

export
switchEntries : List (Integer,RegionId) -> RegionId -> List (RegionId,SwitchFact)
switchEntries arms d = entries (emitFact (dispatch 0 arms d) (dispatch 1 arms d)) (indexArms arms d)

0 projection : (f : a -> b) -> (g : RegionId -> Maybe Integer -> a) ->
               (t : Tree n lo hi) -> (xs : List a) ->
               collect (\i,k => f (g i k)) t (map f xs) = map f (collect g t xs)
projection f g (Leaf _) xs = Refl
projection f g (Two i a l h) xs =
  trans (cong (\ys => collect (\u,v => f (g u v)) l (f (g i a) :: ys)) (projection f g h xs))
        (projection f g l (g i a :: collect g h xs))
projection f g (Three i a j b l m h) xs =
  trans (cong (\ys => collect (\u,v => f (g u v)) l
                       (f (g i a) :: collect (\u,v => f (g u v)) m (f (g j b) :: ys)))
              (projection f g h xs))
    (trans (cong (\ys => collect (\u,v => f (g u v)) l (f (g i a) :: ys))
                 (projection f g m (g j b :: collect g h xs)))
           (projection f g l (g i a :: collect g m (g j b :: collect g h xs))))

0 projected : (f : a -> b) -> (g : RegionId -> Maybe Integer -> a) -> (t : Table) ->
              entries (\i,k => f (g i k)) t = map f (entries g t)
projected f g (Root t) = projection f g t []

0 entriesAsRows : (arms : List (Integer,RegionId)) -> (d : RegionId) ->
                  switchEntries arms d = map (summary (dispatch 0 arms d) (dispatch 1 arms d))
                                               (tableRows (indexArms arms d))
entriesAsRows arms d = projected (summary (dispatch 0 arms d) (dispatch 1 arms d)) MkPair (indexArms arms d)

export
0 sameTargets : (arms : List (Integer,RegionId)) -> (d : RegionId) ->
                switchTargets arms d = map Builtin.fst (switchEntries arms d)
sameTargets arms d = projected Builtin.fst (emitFact (dispatch 0 arms d) (dispatch 1 arms d)) (indexArms arms d)

public export
data EvidenceAt : Integer -> RegionId -> List (RegionId,SwitchFact) -> Type where
  Applies : Holds x f -> EvidenceAt x r ((r,f) :: rest)
  Next : EvidenceAt x r rest -> EvidenceAt x r (entry :: rest)

export
0 apart : (a,b : Nat) -> (a /= b) = True -> Not (a = b)
apart Z Z Refl _ impossible
apart Z (S _) _ Refl impossible
apart (S _) Z _ Refl impossible
apart (S a) (S a) p Refl = apart a a p Refl

0 other : (x,c : Integer) -> (arms : List (Integer,RegionId)) -> (def : RegionId) ->
          (dispatch x arms def /= dispatch c arms def) = True -> Not (x = c)
other x x arms def ne Refl = apart _ _ ne Refl

0 shared : (x : Integer) -> (arms : List (Integer,RegionId)) -> (def : RegionId) ->
           Holds x (snd (summary (dispatch 0 arms def) (dispatch 1 arms def)
                                 (dispatch x arms def, Nothing)))
shared x arms def with (dispatch x arms def /= dispatch 0 arms def) proof u
  _ | True = other x 0 arms def u
  _ | False with (dispatch x arms def /= dispatch 1 arms def) proof v
    _ | True = other x 1 arms def v
    _ | False = ()

0 support : (x : Integer) -> (arms : List (Integer,RegionId)) -> (def : RegionId) ->
            (rows : List Row) -> Match x k -> Via (dispatch x arms def) k rows ->
            EvidenceAt x (dispatch x arms def)
              (map (summary (dispatch 0 arms def) (dispatch 1 arms def)) rows)
support x arms def (_ :: xs) (Hit eq) Exact = Applies eq
support x arms def (_ :: xs) DefaultEdge Exact = Applies (shared x arms def)
support x arms def (_ :: xs) _ Common = Applies (shared x arms def)
support x arms def (_ :: xs) m (More later) = Next (support x arms def xs m later)

export
0 sound : (x : Integer) -> (arms : List (Integer,RegionId)) -> (def : RegionId) ->
          EvidenceAt x (fromMaybe def (Data.List.lookup x arms)) (switchEntries arms def)
sound x arms def = rewrite entriesAsRows arms def in case route x arms def of
  Arrival m p => support x arms def _ m p

public export
data Ascending : Nat -> List (RegionId,SwitchFact) -> Type where
  Done : Ascending lo []
  Higher : LTE lo r.ordinal -> Ascending (S r.ordinal) xs -> Ascending lo ((r,f) :: xs)

0 sortedMap : (z,o : RegionId) -> (rows : List Row) -> Rising lo rows ->
              Ascending lo (map (summary z o) rows)
sortedMap _ _ [] End = Done
sortedMap z o ((_,Just _)::rows) (Step le more) = Higher le (sortedMap z o rows more)
sortedMap z o ((_,Nothing)::rows) (Step le more) = Higher le (sortedMap z o rows more)

export
0 once : (arms : List (Integer,RegionId)) -> (d : RegionId) -> Ascending 0 (switchEntries arms d)
once arms d = rewrite entriesAsRows arms d in sortedMap _ _ _ (treeOrder (indexArms arms d))

public export
data AtEntry : RegionId -> SwitchFact -> List (RegionId,SwitchFact) -> Type where
  ThisEntry : AtEntry r f ((r,f) :: rest)
  InTail : AtEntry r f rest -> AtEntry r f (entry :: rest)

0 lower : Ascending lo xs -> AtEntry r f xs -> LTE lo r.ordinal
lower (Higher le _) ThisEntry = le
lower (Higher le sorted) (InTail more) =
  transitive (lteSuccRight le) (lower sorted more)

0 only : Ascending lo xs -> EvidenceAt x r xs -> AtEntry r f xs -> Holds x f
only (Higher _ _) (Applies ok) ThisEntry = ok
only (Higher _ tail) (Applies _) (InTail late) =
  void (succNotLTEpred (lower tail late))
only (Higher _ tail) (Next late) ThisEntry =
  void (succNotLTEpred (lowerEvidence tail late))
  where
    lowerEvidence : Ascending bound rest -> EvidenceAt y t rest -> LTE bound t.ordinal
    lowerEvidence (Higher le _) (Applies _) = le
    lowerEvidence (Higher le rest) (Next later) =
      transitive (lteSuccRight le) (lowerEvidence rest later)
only (Higher _ tail) (Next later) (InTail at) = only tail later at

||| A fact used by an editor holds on every path to its destination,
||| even with duplicate keys, shared destinations and shared defaults.
export
0 everyArrival : (x : Integer) -> (arms : List (Integer,RegionId)) -> (d : RegionId) ->
                 AtEntry (fromMaybe d (Data.List.lookup x arms)) f (switchEntries arms d) -> Holds x f
everyArrival x arms d = only (once arms d) (sound x arms d)

public export
data Target : RegionId -> List (Integer,RegionId) -> RegionId -> Type where
  ByDefault : Target r [] r
  ByCase : Target r ((k,r) :: rest) d
  Further : Target r rest d -> Target r (arm :: rest) d

0 traceOrigin : (arms : List (Integer,RegionId)) -> (d : RegionId) ->
                Member r (tableRows (indexArms arms d)) -> Target r arms d
traceOrigin [] d Front = ByDefault
traceOrigin ((k,a)::rest) d p = case origin (recordEdge a k (indexArms rest d)).edit p of
  Left Refl => ByCase
  Right v => Further (traceOrigin rest d v)

0 original : (z,o : RegionId) -> (rows : List Row) ->
             AtEntry r f (map (summary z o) rows) -> Member r rows
original z o ((_,Nothing)::xs) ThisEntry = Front
original z o ((_,Just _)::xs) ThisEntry = Front
original z o (_::xs) (InTail p) = Back (original z o xs p)

export
0 noExtra : (arms : List (Integer,RegionId)) -> (d : RegionId) ->
            AtEntry r f (switchEntries arms d) -> Target r arms d
noExtra arms d p =
  traceOrigin arms d (original (dispatch 0 arms d) (dispatch 1 arms d) (tableRows (indexArms arms d))
    (rewrite sym (entriesAsRows arms d) in p))

data Point : RegionId -> List Row -> Type where
  Present : Via r k xs -> Point r xs

0 point : (arms : List (Integer,RegionId)) -> (d : RegionId) -> Target r arms d ->
          Point r (tableRows (indexArms arms d))
point [] d ByDefault = Present Exact
point ((k,r) :: rest) d ByCase =
  Present (brings (recordEdge r k (indexArms rest d)).edit)
point ((k,r) :: rest) d (Further t) = case point rest d t of
  Present p => Present (retains (recordEdge r k (indexArms rest d)).edit p)

public export
data Included : RegionId -> List (RegionId, SwitchFact) -> Type where
  Found : AtEntry r f summaries -> Included r summaries

0 emitted : (z,o : RegionId) -> (rows : List Row) -> Via r k rows ->
            Included r (map (summary z o) rows)
emitted z o ((_,Just _)::xs) Exact = Found ThisEntry
emitted z o ((_,Nothing)::xs) Exact = Found ThisEntry
emitted z o (_::xs) Common = Found ThisEntry
emitted z o (_::xs) (More p) = case emitted z o xs p of
  Found here => Found (InTail here)

export
0 complete : (arms : List (Integer,RegionId)) -> (d : RegionId) ->
             Target r arms d -> Included r (switchEntries arms d)
complete arms d t = rewrite entriesAsRows arms d in case point arms d t of
  Present p => emitted _ _ _ p

-- The default of an open integer switch proves no equality. For a
-- constructor tag, enumerate only the closed domain. An explicit edge
-- to the default belongs to it just as much as an omitted key does.
data Arrivals : (0 reaches : Nat -> Bool) -> (0 count : Nat) -> Type where
  Absent : (0 none : (k : Nat) -> LT k n -> reaches k = True -> Void) -> Arrivals reaches n
  Single : (tag : Nat) ->
           (0 same : (k : Nat) -> LT k n -> reaches k = True -> k = tag) -> Arrivals reaches n
  Mixed : Arrivals reaches n

0 lastOrBefore : (k,n : Nat) -> LT k (S n) -> Either (k = n) (LT k n)
lastOrBefore 0 0 _ = Left Refl
lastOrBefore 0 (S _) _ = Right (LTESucc LTEZero)
lastOrBefore (S _) 0 (LTESucc x) = absurd x
lastOrBefore (S k) (S n) (LTESucc x) = case lastOrBefore k n x of
  Left eq => Left (cong S eq)
  Right lt => Right (LTESucc lt)

arrivals : (reaches : Nat -> Bool) -> (n : Nat) -> Arrivals reaches n
arrivals p Z = Absent (\_, lt, _ => absurd lt)
arrivals p (S n) with (p n) proof here
  _ | True = case arrivals p n of
    Absent none => Single n (\k, lt, yes => either id (\prev => absurd (none k prev yes)) (lastOrBefore k n lt))
    _ => Mixed
  _ | False = case arrivals p n of
    Absent none => Absent (\k, lt, yes => none k (earlier k lt yes) yes)
    Single c same => Single c (\k, lt, yes => same k (earlier k lt yes) yes)
    Mixed => Mixed
    where
      0 earlier : (k : Nat) -> LT k (S n) -> p k = True -> LT k n
      earlier k lt yes = case lastOrBefore k n lt of
        Right before => before
        Left eq => absurd (trans (sym here) (trans (sym (cong p eq)) yes))

export
defaultCtor : Nat -> List (Integer,RegionId) -> RegionId -> Maybe Nat
defaultCtor size arms def =
  if size > S (length arms) then Nothing else
    let table = foldr (\(k,v), rest => SM.insert k v rest) SM.empty arms
        reaches = \k => fromMaybe def (SM.lookup (cast (the Nat k)) table) == def
    in case arrivals reaches size of
         Single c _ => Just c
         _ => Nothing

-- Dropping a key is sound only when precisely that constructor arrives
-- at the new default. Keep the original arm list in the witness.
public export
data ClosedSwitch : Nat -> List (Integer,RegionId) -> Type where
  OmitArm : (rest : List (Integer,RegionId)) -> (d : RegionId) -> {0 tag : Nat} ->
            (0 removed : arms = (cast tag,d) :: rest) ->
            (0 only : defaultCtor size rest d = Just tag) -> ClosedSwitch size arms

export
closedSwitch : (size : Nat) -> (arms : List (Integer,RegionId)) -> Maybe (ClosedSwitch size arms)
closedSwitch size ((k,d) :: arm :: more) with (size == S (S (length more)))
  _ | False = Nothing
  _ | True with (defaultCtor size (arm :: more) d) proof exact
    _ | Nothing = Nothing
    _ | Just tag = case decEq k (cast tag) of
      Yes eq => Just (OmitArm (arm :: more) d {tag} (cong (\key => (key,d) :: arm :: more) eq) exact)
      No _ => Nothing
closedSwitch _ _ = Nothing

-- A machine switch can include keys outside the source sum. Only a
-- lossless conversion into its domain identifies a live constructor.
export
constructorKey : (size : Nat) -> (k : Integer) ->
                 Maybe (Subset Nat (\c => (k = cast c, (c < size) = True)))
constructorKey size k = do
  let c = the Nat (cast k)
  Yes exact <- pure (decEq k (cast c)) | No _ => Nothing
  Yes valid <- pure (decEq (c < size) True) | No _ => Nothing
  Just (Element c (exact, valid))

-- A single destination query does not need the ordered table of all
-- destinations. Carry the only possible explicit arrival, if seen.
data SeenKey : Integer -> Maybe Integer -> Type where
  Seen : (x == k) = True -> SeenKey x (Just k)

0 branch : (x, k : Integer) -> (r, d, child : RegionId) ->
           (rest : List (Integer, RegionId)) ->
           dispatch x ((k,r) :: rest) d = child ->
           Either ((x == k) = True, r = child) (dispatch x rest d = child)
branch x k r d child rest edge with (x == k) proof hit
  _ | True = Left (Refl, edge)
  _ | False = Right edge

export
soleArrival : (child : RegionId) -> (arms : List (Integer,RegionId)) -> (d : RegionId) ->
              (0 distinct : Not (d = child)) ->
              Maybe (Subset Integer (\k => (x : Integer) ->
                dispatch x arms d = child -> (x == k) = True))
soleArrival child arms d distinct = go arms Nothing (\_, edge => Right edge)
  where
    go : (xs : List (Integer,RegionId)) -> (prior : Maybe Integer) ->
         (0 route : (x : Integer) -> dispatch x arms d = child ->
                    Either (SeenKey x prior) (dispatch x xs d = child)) ->
         Maybe (Subset Integer (\k => (x : Integer) ->
           dispatch x arms d = child -> (x == k) = True))
    go [] Nothing _ = Nothing
    go [] (Just k) route = Just (Element k (\x, edge => case route x edge of
      Left (Seen found) => found
      Right miss => absurd (distinct miss)))
    go ((k,r) :: rest) prior route with (r /= child) proof diff
      _ | True = go rest prior (\x, edge => case route x edge of
        Left seen => Left seen
        Right next => case branch x k r d child rest next of
          Left (_, same) => absurd (apart r.ordinal child.ordinal diff (cong (.ordinal) same))
          Right later => Right later)
      _ | False = case prior of
        Just _ => Nothing
        Nothing => go rest (Just k) (\x, edge => case route x edge of
          Right next => case branch x k r d child rest next of
            Left (found, _) => Left (Seen found)
            Right later => Right later)

export
armCtor : Nat -> RegionId -> List (Integer,RegionId) -> RegionId -> Maybe Nat
armCtor size child arms def with (def /= child) proof diff
  _ | False = defaultCtor size arms def
  _ | True = do
    Element k _ <- soleArrival child arms def (\same => apart def.ordinal child.ordinal diff (cong (.ordinal) same))
    Element c _ <- constructorKey size k
    Just c
