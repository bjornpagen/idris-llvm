-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Switch

import Data.List
import Data.Maybe
import Data.Nat

%default total

public export
data SwitchFact = SoleKey Integer | ExcludesZero | ExcludesOne | AnyKey

-- Nothing denotes a default or a confluence. Only an unmerged case
-- may supply an equality. A run keeps one row per destination.
Row : Type
Row = (Nat, Maybe Integer)

data Rising : Nat -> List Row -> Type where
  End : Rising lo []
  Step : LTE lo r -> Rising (S r) rest -> Rising lo ((r, label) :: rest)

data Via : Nat -> Maybe Integer -> List Row -> Type where
  Exact : Via r k ((r, k) :: xs)
  Common : Via r k ((r, Nothing) :: xs)
  More : Via r k xs -> Via r k (x :: xs)

data Member : Nat -> List Row -> Type where
  Front : Member r ((r, k) :: xs)
  Back : Member r xs -> Member r (x :: xs)

-- Every forward edge retains an applicable fact. Every emitted
-- destination comes from one of the two inputs.
data Combined : List Row -> List Row -> List Row -> Type where
  TakeR : Combined [] ys ys
  TakeL : Combined xs [] xs
  First : LT r s -> Combined xs ((s,b) :: ys) zs ->
          Combined ((r,a) :: xs) ((s,b) :: ys) ((r,a) :: zs)
  Second : LT s r -> Combined ((r,a) :: xs) ys zs ->
           Combined ((r,a) :: xs) ((s,b) :: ys) ((s,b) :: zs)
  Both : Combined xs ys zs ->
         Combined ((r,a) :: xs) ((r,b) :: ys) ((r,Nothing) :: zs)

0 less : (x, y : Nat) -> compareNat x y = LT -> LT x y
less Z Z Refl impossible
less Z (S _) _ = LTESucc LTEZero
less (S _) Z Refl impossible
less (S x) (S y) prf = LTESucc (less x y prf)

0 same : (x, y : Nat) -> compareNat x y = EQ -> x = y
same Z Z _ = Refl
same Z (S _) Refl impossible
same (S _) Z Refl impossible
same (S x) (S y) prf = cong S (same x y prf)

0 greater : (x, y : Nat) -> compareNat x y = GT -> LT y x
greater Z Z Refl impossible
greater Z (S _) Refl impossible
greater (S _) Z _ = LTESucc LTEZero
greater (S x) (S y) prf = LTESucc (greater x y prf)

record Joint (0 xs, ys : List Row) where
  constructor Joined
  rows : List Row
  0 derivation : Combined xs ys rows

advance : (r : Nat) -> (a : Maybe Integer) -> (xs : List Row) ->
          ((ys : List Row) -> Joint xs ys) -> (ys : List Row) -> Joint ((r,a)::xs) ys
advance r a xs next [] = Joined ((r,a)::xs) TakeL
advance r a xs next ((s,b)::ys) with (compareNat r s) proof c
  _ | LT = let j = next ((s,b)::ys) in
           Joined ((r,a)::j.rows) (First (less r s c) j.derivation)
  _ | GT = let j = advance r a xs next ys in
           Joined ((s,b)::j.rows) (Second (greater r s c) j.derivation)
  _ | EQ = let j = next ys in
           Joined ((r,Nothing)::j.rows) (case same r s c of Refl => Both j.derivation)

joinRows : (xs,ys : List Row) -> Joint xs ys
joinRows [] ys = Joined ys TakeR
joinRows ((r,a)::xs) ys = advance r a xs (joinRows xs) ys

0 rising : Combined xs ys zs -> Rising lo xs -> Rising lo ys -> Rising lo zs
rising TakeR _ y = y
rising TakeL x _ = x
rising (First lt m) (Step le x) (Step _ y) = Step le (rising m x (Step lt y))
rising (Second lt m) (Step _ x) (Step le y) = Step le (rising m (Step lt x) y)
rising (Both m) (Step le x) (Step _ y) = Step le (rising m x y)

0 onLeft : Combined xs ys zs -> Via r k xs -> Via r k zs
onLeft TakeL p = p
onLeft (First _ _) Exact = Exact
onLeft (First _ _) Common = Common
onLeft (First _ m) (More p) = More (onLeft m p)
onLeft (Second _ m) p = More (onLeft m p)
onLeft (Both _) Exact = Common
onLeft (Both _) Common = Common
onLeft (Both m) (More p) = More (onLeft m p)

0 onRight : Combined xs ys zs -> Via r k ys -> Via r k zs
onRight TakeR p = p
onRight (First _ m) p = More (onRight m p)
onRight (Second _ _) Exact = Exact
onRight (Second _ _) Common = Common
onRight (Second _ m) (More p) = More (onRight m p)
onRight (Both _) Exact = Common
onRight (Both _) Common = Common
onRight (Both m) (More p) = More (onRight m p)

0 origin : Combined xs ys zs -> Member r zs -> Either (Member r xs) (Member r ys)
origin TakeR p = Right p
origin TakeL p = Left p
origin (First _ _) Front = Left Front
origin (Second _ _) Front = Right Front
origin (Both _) Front = Left Front
origin (First _ m) (Back p) = case origin m p of
  Left l => Left (Back l)
  Right r => Right r
origin (Second _ m) (Back p) = case origin m p of
  Left l => Left l
  Right r => Right (Back r)
origin (Both m) (Back p) = case origin m p of
  Left l => Left (Back l)
  Right r => Right (Back r)

record Run where
  constructor Ranked
  items : List Row
  0 sorted : Rising 0 items

emptyRun : Run
emptyRun = Ranked [] End

single : Nat -> Maybe Integer -> Run
single r k = Ranked [(r,k)] (Step LTEZero End)

unionRuns : Run -> Run -> Run
unionRuns x y =
  let j = joinRows x.items y.items
  in Ranked j.rows (rising j.derivation x.sorted y.sorted)

0 combines : (x,y : Run) -> Combined x.items y.items (unionRuns x y).items
combines x y = (joinRows x.items y.items).derivation

-- Each occupied digit summarizes a power of two incoming edges.
-- A carry therefore visits each edge at most once per level.
carry : Run -> List Run -> List Run
carry a [] = [a]
carry a (b :: bs) = case b.items of
  [] => a :: bs
  _ :: _ => emptyRun :: carry (unionRuns a b) bs

flush : List Run -> Run
flush [] = emptyRun
flush (x :: xs) = unionRuns x (flush xs)

digits : List (Integer,Nat) -> Nat -> List Run
digits [] d = [single d Nothing]
digits ((k,r) :: rest) d = carry (single r (Just k)) (digits rest d)

data Somewhere : (List Row -> Type) -> List Run -> Type where
  Now : p a.items -> Somewhere p (a :: as)
  Later : Somewhere p as -> Somewhere p (a :: as)

0 push : (a : Run) -> (bs : List Run) -> Somewhere (Via r k) (a :: bs) ->
         Somewhere (Via r k) (carry a bs)
push a [] p = p
push a (b :: bs) p with (b.items) proof eq
  push a (b :: bs) (Now v) | [] = Now v
  push a (b :: bs) (Later (Now v)) | [] = absurdVia (rewrite sym eq in v)
    where
      absurdVia : Via d z [] -> t
      absurdVia Exact impossible
  push a (b :: bs) (Later (Later v)) | [] = Later v
  push a (b :: bs) (Now v) | _::_ =
    Later (push (unionRuns a b) bs (Now (onLeft (combines a b) v)))
  push a (b :: bs) (Later (Now v)) | _::_ =
    Later (push (unionRuns a b) bs (Now (onRight (combines a b) v)))
  push a (b :: bs) (Later (Later v)) | _::_ =
    Later (push (unionRuns a b) bs (Later v))

0 pull : (a : Run) -> (bs : List Run) -> Somewhere (Member r) (carry a bs) ->
         Somewhere (Member r) (a :: bs)
pull a [] p = p
pull a ((Ranked [] ord) :: bs) (Now v) = Now v
pull a ((Ranked [] ord) :: bs) (Later v) = Later (Later v)
pull a ((Ranked (x::xs) ord) :: bs) (Later v) =
    case pull (unionRuns a (Ranked (x::xs) ord)) bs v of
      Now there => case origin (combines a (Ranked (x::xs) ord)) there of
        Left l => Now l
        Right r => Later (Now r)
      Later rest => Later (Later rest)

0 publish : (bs : List Run) -> Somewhere (Via r k) bs -> Via r k (flush bs).items
publish (a :: bs) (Now p) = onLeft (combines a (flush bs)) p
publish (a :: bs) (Later p) = onRight (combines a (flush bs)) (publish bs p)

0 recover : (bs : List Run) -> Member r (flush bs).items -> Somewhere (Member r) bs
recover [] Front impossible
recover [] (Back _) impossible
recover (a :: bs) p = case origin (combines a (flush bs)) p of
  Left l => Now l
  Right r => Later (recover bs r)

-- The predicate uses exactly the comparison in Data.List.lookup.
-- Integer equality is a primitive on either execution host.
public export
Holds : Integer -> SwitchFact -> Type
Holds x (SoleKey k) = (x == k) = True
Holds x ExcludesZero = Not (x = 0)
Holds x ExcludesOne = Not (x = 1)
Holds x AnyKey = ()

public export
dispatch : Integer -> List (Integer,Nat) -> Nat -> Nat
dispatch x arms d = fromMaybe d (Data.List.lookup x arms)

data Match : Integer -> Maybe Integer -> Type where
  Hit : (x == k) = True -> Match x (Just k)
  DefaultEdge : Match x Nothing

data Reached : Integer -> Nat -> List Run -> Type where
  Arrival : Match x k -> Somewhere (Via r k) bs -> Reached x r bs

0 route : (x : Integer) -> (arms : List (Integer,Nat)) -> (d : Nat) ->
          Reached x (dispatch x arms d) (digits arms d)
route x [] d = Arrival DefaultEdge (Now Common)
route x ((k,r) :: rest) d with (x == k) proof eq
  _ | True = Arrival (Hit eq) (push (single r (Just k)) (digits rest d) (Now Exact))
  _ | False = case route x rest d of
    Arrival m occurs => Arrival m (push (single r (Just k)) (digits rest d) (Later occurs))

summary : Nat -> Nat -> Row -> (Nat, SwitchFact)
summary z o (r, Just k) = (r, SoleKey k)
summary z o (r, Nothing) =
  (r, if r /= z then ExcludesZero else if r /= o then ExcludesOne else AnyKey)

export
switchEntries : List (Integer,Nat) -> Nat -> List (Nat,SwitchFact)
switchEntries arms def =
  map (summary (dispatch 0 arms def) (dispatch 1 arms def)) (flush (digits arms def)).items

public export
data EvidenceAt : Integer -> Nat -> List (Nat,SwitchFact) -> Type where
  Applies : Holds x f -> EvidenceAt x r ((r,f) :: rest)
  Next : EvidenceAt x r rest -> EvidenceAt x r (entry :: rest)

export
0 apart : (a,b : Nat) -> (a /= b) = True -> Not (a = b)
apart Z Z Refl _ impossible
apart Z (S _) _ Refl impossible
apart (S _) Z _ Refl impossible
apart (S a) (S a) p Refl = apart a a p Refl

0 other : (x,c : Integer) -> (arms : List (Integer,Nat)) -> (def : Nat) ->
          (dispatch x arms def /= dispatch c arms def) = True -> Not (x = c)
other x x arms def ne Refl = apart _ _ ne Refl

0 shared : (x : Integer) -> (arms : List (Integer,Nat)) -> (def : Nat) ->
           Holds x (snd (summary (dispatch 0 arms def) (dispatch 1 arms def)
                                 (dispatch x arms def, Nothing)))
shared x arms def with (dispatch x arms def /= dispatch 0 arms def) proof u
  _ | True = other x 0 arms def u
  _ | False with (dispatch x arms def /= dispatch 1 arms def) proof v
    _ | True = other x 1 arms def v
    _ | False = ()

0 support : (x : Integer) -> (arms : List (Integer,Nat)) -> (def : Nat) ->
            (rows : List Row) -> Match x k -> Via (dispatch x arms def) k rows ->
            EvidenceAt x (dispatch x arms def)
              (map (summary (dispatch 0 arms def) (dispatch 1 arms def)) rows)
support x arms def (_ :: xs) (Hit eq) Exact = Applies eq
support x arms def (_ :: xs) DefaultEdge Exact = Applies (shared x arms def)
support x arms def (_ :: xs) _ Common = Applies (shared x arms def)
support x arms def (_ :: xs) m (More later) = Next (support x arms def xs m later)

export
0 sound : (x : Integer) -> (arms : List (Integer,Nat)) -> (def : Nat) ->
          EvidenceAt x (fromMaybe def (Data.List.lookup x arms)) (switchEntries arms def)
sound x arms def = case route x arms def of
  Arrival m p => support x arms def _ m (publish (digits arms def) p)

public export
data Ascending : Nat -> List (Nat,SwitchFact) -> Type where
  Done : Ascending lo []
  Higher : LTE lo r -> Ascending (S r) xs -> Ascending lo ((r,f) :: xs)

0 sortedMap : (z,o : Nat) -> (rows : List Row) -> Rising lo rows ->
              Ascending lo (map (summary z o) rows)
sortedMap _ _ [] End = Done
sortedMap z o ((_,Just _)::rows) (Step le more) = Higher le (sortedMap z o rows more)
sortedMap z o ((_,Nothing)::rows) (Step le more) = Higher le (sortedMap z o rows more)

export
0 once : (arms : List (Integer,Nat)) -> (d : Nat) -> Ascending 0 (switchEntries arms d)
once arms d = sortedMap _ _ _ (flush (digits arms d)).sorted

public export
data AtEntry : Nat -> SwitchFact -> List (Nat,SwitchFact) -> Type where
  ThisEntry : AtEntry r f ((r,f) :: rest)
  InTail : AtEntry r f rest -> AtEntry r f (entry :: rest)

0 lower : Ascending lo xs -> AtEntry r f xs -> LTE lo r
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
    lowerEvidence : Ascending bound rest -> EvidenceAt y t rest -> LTE bound t
    lowerEvidence (Higher le _) (Applies _) = le
    lowerEvidence (Higher le rest) (Next later) =
      transitive (lteSuccRight le) (lowerEvidence rest later)
only (Higher _ tail) (Next later) (InTail at) = only tail later at

||| A fact used by an editor holds on every path to its destination,
||| even with duplicate keys, shared destinations and shared defaults.
export
0 everyArrival : (x : Integer) -> (arms : List (Integer,Nat)) -> (d : Nat) ->
                 AtEntry (fromMaybe d (Data.List.lookup x arms)) f (switchEntries arms d) -> Holds x f
everyArrival x arms d = only (once arms d) (sound x arms d)

public export
data Target : Nat -> List (Integer,Nat) -> Nat -> Type where
  ByDefault : Target r [] r
  ByCase : Target r ((k,r) :: rest) d
  Further : Target r rest d -> Target r (arm :: rest) d

0 traceOrigin : (arms : List (Integer,Nat)) -> (d : Nat) ->
                Somewhere (Member r) (digits arms d) -> Target r arms d
traceOrigin [] d (Now Front) = ByDefault
traceOrigin ((k,a)::rest) d p = case pull (single a (Just k)) (digits rest d) p of
  Now Front => ByCase
  Later v => Further (traceOrigin rest d v)

0 original : (z,o : Nat) -> (rows : List Row) ->
             AtEntry r f (map (summary z o) rows) -> Member r rows
original z o ((_,Nothing)::xs) ThisEntry = Front
original z o ((_,Just _)::xs) ThisEntry = Front
original z o (_::xs) (InTail p) = Back (original z o xs p)

export
0 noExtra : (arms : List (Integer,Nat)) -> (d : Nat) ->
            AtEntry r f (switchEntries arms d) -> Target r arms d
noExtra arms d p = traceOrigin arms d (recover (digits arms d) (original _ _ _ p))

data Point : Nat -> List Run -> Type where
  Present : Somewhere (Via r k) bs -> Point r bs

0 point : (arms : List (Integer,Nat)) -> (d : Nat) -> Target r arms d -> Point r (digits arms d)
point [] d ByDefault = Present (pushDefault d)
  where
    pushDefault : (n : Nat) -> Somewhere (Via n Nothing) [single n Nothing]
    pushDefault _ = Now Exact
point ((k,r) :: rest) d ByCase =
  Present (push (single r (Just k)) (digits rest d) (Now Exact))
point ((k,r) :: rest) d (Further t) = case point rest d t of
  Present p => Present (push (single r (Just k)) (digits rest d) (Later p))

public export
data Included : Nat -> List (Nat, SwitchFact) -> Type where
  Found : AtEntry r f summaries -> Included r summaries

0 emitted : (z,o : Nat) -> (rows : List Row) -> Via r k rows ->
            Included r (map (summary z o) rows)
emitted z o ((_,Just _)::xs) Exact = Found ThisEntry
emitted z o ((_,Nothing)::xs) Exact = Found ThisEntry
emitted z o (_::xs) Common = Found ThisEntry
emitted z o (_::xs) (More p) = case emitted z o xs p of
  Found here => Found (InTail here)

export
0 complete : (arms : List (Integer,Nat)) -> (d : Nat) ->
             Target r arms d -> Included r (switchEntries arms d)
complete arms d t = case point arms d t of
  Present p => emitted _ _ _ (publish (digits arms d) p)
