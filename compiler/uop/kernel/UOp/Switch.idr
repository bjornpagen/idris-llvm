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

-- An ordered destination table holds one row per reachable destination.
-- Nothing denotes a default or a confluence; only an unmerged case supplies
-- a unique key.
public export
Holds : Integer -> SwitchFact -> Type
Holds x (SoleKey k) = (x == k) = True
Holds x ExcludesZero = Not (x = 0)
Holds x ExcludesOne = Not (x = 1)
Holds x AnyKey = ()

public export
dispatch : Integer -> List (Integer,RegionId) -> RegionId -> RegionId
dispatch x arms d = fromMaybe d (Data.List.lookup x arms)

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

export
0 compareGreater : (x, y : Nat) -> compareNat x y = GT -> LT y x
compareGreater Z Z Refl impossible
compareGreater Z (S _) Refl impossible
compareGreater (S _) Z _ = LTESucc LTEZero
compareGreater (S x) (S y) prf = LTESucc (compareGreater x y prf)

export
0 apart : (a,b : Nat) -> (a /= b) = True -> Not (a = b)
apart Z Z Refl _ impossible
apart Z (S _) _ Refl impossible
apart (S _) Z _ Refl impossible
apart (S a) (S a) p Refl = apart a a p Refl

indexArms : List (Integer,RegionId) -> RegionId -> SM.SortedMap RegionId (Maybe Integer)
indexArms arms d = foldr step (SM.singleton d Nothing) arms
  where
    step : (Integer, RegionId) -> SM.SortedMap RegionId (Maybe Integer) ->
           SM.SortedMap RegionId (Maybe Integer)
    step (k, r) m = case SM.lookup r m of
      Just _  => SM.insert r Nothing m
      Nothing => SM.insert r (Just k) m

emitFact : RegionId -> RegionId -> RegionId -> Maybe Integer -> (RegionId, SwitchFact)
emitFact z o r label = (r, case label of
  Just k => SoleKey k
  Nothing => if r /= z then ExcludesZero else if r /= o then ExcludesOne else AnyKey)

-- Clients that only visit destinations need neither discriminator facts
-- nor the two exceptional dispatches used for Boolean refinements.
export
switchTargets : List (Integer,RegionId) -> RegionId -> List RegionId
switchTargets arms d = SM.keys (indexArms arms d)

export
switchEntries : List (Integer,RegionId) -> RegionId -> List (RegionId,SwitchFact)
switchEntries arms d =
  let z = dispatch 0 arms d
      o = dispatch 1 arms d
  in map (\(r, lbl) => emitFact z o r lbl) (SM.toList (indexArms arms d))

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
    go ((k,r) :: rest) prior route with (decEq r child)
      _ | No diff = go rest prior (\x, edge => case route x edge of
        Left seen => Left seen
        Right next => case branch x k r d child rest next of
          Left (_, same) => absurd (diff same)
          Right later => Right later)
      _ | Yes _ = case prior of
        Just _ => Nothing
        Nothing => go rest (Just k) (\x, edge => case route x edge of
          Right next => case branch x k r d child rest next of
            Left (found, _) => Left (Seen found)
            Right later => Right later)

export
armCtor : Nat -> RegionId -> List (Integer,RegionId) -> RegionId -> Maybe Nat
armCtor size child arms def with (decEq def child)
  _ | Yes _ = defaultCtor size arms def
  _ | No diff = do
    Element k _ <- soleArrival child arms def diff
    Element c _ <- constructorKey size k
    Just c
