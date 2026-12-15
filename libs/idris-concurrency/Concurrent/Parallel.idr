-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Parallel

import public Concurrent.Partition
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total

||| Sequential meaning of a parallel map. The compiler admits another
||| placement only after proving this recursion and the worker contract.
public export
mapOrdered : {0 a, b : Type} -> (a -> b) -> List a -> List b
mapOrdered f [] = []
mapOrdered f (x :: xs) = f x :: mapOrdered f xs

export
0 sequential : (f : a -> b) -> (xs : List a) -> mapOrdered f xs = map f xs
sequential f [] = Refl
sequential f (x :: xs) = cong (f x ::) (sequential f xs)

export
0 outputSize : (lo : Nat) -> (f : a -> b) -> (xs : List a) ->
               endAt lo (mapOrdered f xs) = endAt lo xs
outputSize lo f [] = Refl
outputSize lo f (_ :: xs) = outputSize (S lo) f xs

||| The schedule identifies its exact input, including element order.
||| Cold and hot fragments can finish in either order.
public export
data Schedule : List a -> Type where
  Slice : (xs : List a) -> Schedule xs
  Beside : Schedule xs -> Schedule ys -> Schedule (xs ++ ys)

export
mapSlice : (f : a -> b) -> (xs : List a) ->
           (1 dst : Output epoch lo (endAt lo xs)) ->
           Written epoch lo (endAt lo xs) (mapOrdered f xs)
mapSlice f xs dst = write dst (mapOrdered f xs) (outputSize _ f xs)

export
0 orderedJoin : (f : a -> b) -> (xs, ys : List a) ->
                mapOrdered f (xs ++ ys) = mapOrdered f xs ++ mapOrdered f ys
orderedJoin f [] ys = Refl
orderedJoin f (x :: xs) ys = cong (f x ::) (orderedJoin f xs ys)

-- Equality transport consumes the original capability once.
align : (0 eq : hi = limit) -> (1 out : Output epoch lo hi) -> Output epoch lo limit
align Refl out = out

finish : (0 bound : hi = limit) -> (0 exact : answer = expected) ->
         (1 out : Written epoch lo hi answer) -> Written epoch lo limit expected
finish Refl Refl out = out

export
mapSchedule : (f : a -> b) -> Schedule xs ->
              (1 dst : Output epoch lo (endAt lo xs)) ->
              Written epoch lo (endAt lo xs) (mapOrdered f xs)
mapSchedule f (Slice xs) dst = mapSlice f xs dst
mapSchedule {lo} f (Beside {xs} {ys} x y) dst =
  let left # right = Concurrent.Partition.split (align (adjacent lo xs ys) dst)
                           (endAt lo xs) (through lo xs) (through (endAt lo xs) ys)
  in finish (sym (adjacent lo xs ys)) (sym (orderedJoin f xs ys))
            (join (mapSchedule f x left) (mapSchedule f y right))

||| Preserve the user-specified fold order, including for floating point.
export
foldOrdered : (a -> b) -> (c -> b -> c) -> c -> List a -> c
foldOrdered f step seed xs = foldl step seed (mapOrdered f xs)

-- Pure failures are data. Each interval exports only the position of
-- the first failure. Absolute positions make adjacent joins constant work.
public export
0 firstFailure : (a -> Either e ()) -> Nat -> List a -> Maybe Nat
firstFailure check lo [] = Nothing
firstFailure check lo (x :: xs) = case check x of
  Left _ => Just lo
  Right () => firstFailure check (S lo) xs

public export
0 leftChoice : Maybe Nat -> Maybe Nat -> Maybe Nat
leftChoice (Just n) _ = Just n
leftChoice Nothing r = r

export
0 associativeChoice : (x,y,z : Maybe Nat) ->
                       leftChoice (leftChoice x y) z = leftChoice x (leftChoice y z)
associativeChoice (Just _) _ _ = Refl
associativeChoice Nothing _ _ = Refl

export
0 emptyRight : (x : Maybe Nat) -> leftChoice x Nothing = x
emptyRight Nothing = Refl
emptyRight (Just _) = Refl

export
0 adjacentChoice : (f : a -> Either e ()) -> (lo : Nat) -> (xs,ys : List a) ->
                   firstFailure f lo (xs ++ ys) =
                   leftChoice (firstFailure f lo xs) (firstFailure f (endAt lo xs) ys)
adjacentChoice f lo [] ys = Refl
adjacentChoice f lo (x :: xs) ys with (f x)
  _ | Left _ = Refl
  _ | Right () = adjacentChoice f (S lo) xs ys

public export
0 firstResult : (a -> Either e ()) -> List a -> Either e ()
firstResult f [] = Right ()
firstResult f (x :: xs) = case f x of
  Left err => Left err
  Right () => firstResult f xs

0 sameOffset : (f : a -> Either e ()) -> (lo : Nat) -> (xs : List a) ->
               firstFailure f (S lo) xs = map S (firstFailure f lo xs)
sameOffset f lo [] = Refl
sameOffset f lo (x :: xs) with (f x)
  _ | Left _ = Refl
  _ | Right () = sameOffset f (S lo) xs

0 peel : (i : Maybe Nat) -> map S i = Just (S k) -> i = Just k
peel (Just _) Refl = Refl
peel Nothing Refl impossible

0 tooEarly : Just Z = Just (S k) -> Void
tooEarly Refl impossible

0 later : (f : a -> Either e ()) -> (x : a) -> (xs : List a) ->
          firstFailure f 0 (x :: xs) = Just (S k) -> firstFailure f 0 xs = Just k
later f x xs eq with (f x)
  _ | Left _ = void (tooEarly eq)
  _ | Right () = peel _ (trans (sym (sameOffset f 0 xs)) eq)

-- A successful worker hands back no payload. On rejection the owner
-- follows exactly the winning position and evaluates only that check.
recover : (f : a -> Either e ()) -> (xs : List a) -> (pos : Maybe Nat) ->
          (0 exact : firstFailure f 0 xs = pos) -> Either e ()
recover f xs Nothing _ = Right ()
recover f [] (Just _) Refl impossible
recover f (x :: xs) (Just Z) _ = f x
recover f (x :: xs) (Just (S k)) eq = recover f xs (Just k) (later f x xs eq)

0 missing : (i : Maybe Nat) -> map S i = Nothing -> i = Nothing
missing Nothing _ = Refl
missing (Just _) Refl impossible

0 notFirst : (i : Maybe Nat) -> map S i = Just Z -> Void
notFirst Nothing Refl impossible
notFirst (Just _) Refl impossible

0 recoverExact : (f : a -> Either e ()) -> (xs : List a) -> (pos : Maybe Nat) ->
                 (eq : firstFailure f 0 xs = pos) -> recover f xs pos eq = firstResult f xs
recoverExact f [] Nothing _ = Refl
recoverExact f [] (Just _) Refl impossible
recoverExact f (x :: xs) Nothing eq with (f x)
  _ | Left _ = absurd eq
  _ | Right () = recoverExact f xs Nothing (missing _ (trans (sym (sameOffset f 0 xs)) eq))
recoverExact f (x :: xs) (Just Z) eq with (f x)
  _ | Left _ = Refl
  _ | Right () = void (notFirst _ (trans (sym (sameOffset f 0 xs)) eq))
recoverExact f (x :: xs) (Just (S k)) eq with (f x)
  _ | Left _ = void (tooEarly eq)
  _ | Right () = recoverExact f xs (Just k) (peel _ (trans (sym (sameOffset f 0 xs)) eq))

export
0 inside : (f : a -> Either e ()) -> (lo : Nat) -> (xs : List a) ->
           firstFailure f lo xs = Just k -> (LTE lo k, LT k (endAt lo xs))
inside f lo [] Refl impossible
inside f lo (x :: xs) eq with (f x)
  _ | Left _ = case eq of Refl => (reflexive, through (S lo) xs)
  _ | Right () =
    let (lower, upper) = inside f (S lo) xs eq in (lteSuccLeft lower, upper)

-- All intervals share the global exclusive end. It cannot denote a row,
-- even for the last interval, and is available without adding one.
public export
0 encode : Nat -> Maybe Nat -> Nat
encode limit Nothing = limit
encode _ (Just k) = k

public export
decode : Nat -> Nat -> Maybe Nat
decode limit k = case decEq k limit of
  Yes _ => Nothing
  No _ => Just k

0 strict : LT i j -> i = j -> Void
strict (LTESucc p) Refl = strict p Refl

0 invert : (f : a -> Either e ()) -> (lo : Nat) -> (xs : List a) -> (limit : Nat) ->
           LTE (endAt lo xs) limit -> (answer : Maybe Nat) ->
           firstFailure f lo xs = answer -> decode limit (encode limit answer) = answer
invert f lo xs limit bound Nothing eq with (decEq limit limit)
  _ | Yes _ = Refl
  _ | No neq = void (neq Refl)
invert f lo xs limit bound (Just k) eq with (decEq k limit)
  _ | No _ = Refl
  _ | Yes same = void (strict (transitive (snd (inside f lo xs eq)) bound) same)

export
0 exactOrdinal : (f : a -> Either e ()) -> (lo : Nat) -> (xs : List a) -> (limit : Nat) ->
                 LTE (endAt lo xs) limit ->
                 decode limit (encode limit (firstFailure f lo xs)) = firstFailure f lo xs
exactOrdinal f lo xs limit bound = invert f lo xs limit bound _ Refl

-- Logical minimum. Implementations choosing a machine word must prove
-- that the end is representable and use its unsigned ordering.
public export
earlier : Nat -> Nat -> Nat
earlier i j = case isLTE i j of
  Yes _ => i
  No _ => j

0 leftEarlier : (i,j : Nat) -> LTE i j -> earlier i j = i
leftEarlier i j smaller with (isLTE i j)
  _ | Yes _ = Refl
  _ | No larger = void (larger smaller)

0 rightEarlier : (i,j : Nat) -> LTE j i -> earlier i j = j
rightEarlier i j smaller with (isLTE i j)
  _ | Yes le = antisymmetric le smaller
  _ | No _ = Refl

0 combine : (f : a -> Either e ()) -> (lo : Nat) -> (xs, ys : List a) -> (limit : Nat) ->
            LTE (endAt (endAt lo xs) ys) limit -> (l,r : Maybe Nat) ->
            firstFailure f lo xs = l -> firstFailure f (endAt lo xs) ys = r ->
            earlier (encode limit l) (encode limit r) = encode limit (leftChoice l r)
combine f lo xs ys limit bound Nothing Nothing _ _ = leftEarlier limit limit reflexive
combine f lo xs ys limit bound Nothing (Just j) _ rp =
  rightEarlier limit j (lteSuccLeft (transitive (snd (inside f _ ys rp)) bound))
combine f lo xs ys limit bound (Just i) Nothing lp _ =
  leftEarlier i limit (lteSuccLeft (transitive (snd (inside f lo xs lp))
                          (transitive (through _ ys) bound)))
combine f lo xs ys limit bound (Just i) (Just j) lp rp =
  leftEarlier i j (lteSuccLeft (transitive (snd (inside f lo xs lp)) (fst (inside f _ ys rp))))

export
0 adjacentMinimum : (f : a -> Either e ()) -> (lo : Nat) -> (xs, ys : List a) -> (limit : Nat) ->
                    LTE (endAt (endAt lo xs) ys) limit ->
                    earlier (encode limit (firstFailure f lo xs))
                            (encode limit (firstFailure f (endAt lo xs) ys)) =
                    encode limit (firstFailure f lo (xs ++ ys))
adjacentMinimum f lo xs ys limit bound =
  trans (combine f lo xs ys limit bound _ _ Refl Refl)
        (cong (encode limit) (sym (adjacentChoice f lo xs ys)))

-- The physical reduction reserves zero for unwritten reports. Even an
-- earlier hit cannot obscure an unfinished interval under minimum.
export
0 shiftMin : (i,j : Nat) -> earlier (S i) (S j) = S (earlier i j)
shiftMin i j with (isLTE i j)
  _ | Yes p with (isLTE (S i) (S j))
    _ | Yes _ = Refl
    _ | No bad = void (bad (LTESucc p))
  _ | No bad with (isLTE (S i) (S j))
    _ | No _ = Refl
    _ | Yes (LTESucc p) = void (bad p)

export
0 wordJoin : (f : a -> Either e ()) -> (lo : Nat) -> (xs,ys : List a) -> (limit : Nat) ->
             LTE (endAt (endAt lo xs) ys) limit ->
             earlier (S (encode limit (firstFailure f lo xs)))
                     (S (encode limit (firstFailure f (endAt lo xs) ys))) =
             S (encode limit (firstFailure f lo (xs ++ ys)))
wordJoin f lo xs ys limit bound =
  trans (shiftMin _ _) (cong S (adjacentMinimum f lo xs ys limit bound))

export
0 missingLeft : (i : Nat) -> earlier 0 i = 0
missingLeft i = Refl

export
0 missingRight : (i : Nat) -> earlier i 0 = 0
missingRight Z = Refl
missingRight (S k) = Refl

-- These are erased equations over the sequence of retirements. There is
-- no materialized list of successful checks or per-row result slots.
public export
0 foldWords : Nat -> List Nat -> Nat
foldWords limit [] = S limit
foldWords limit (x :: xs) = earlier x (foldWords limit xs)

export
0 noMissing : (limit : Nat) -> (xs,ys : List Nat) ->
              foldWords limit (xs ++ 0 :: ys) = 0
noMissing limit [] ys = missingLeft (foldWords limit ys)
noMissing limit (x :: xs) ys = rewrite noMissing limit xs ys in missingRight x

export
0 allPaid : (limit : Nat) -> (xs : List Nat) ->
            foldWords limit (map S xs) = S (foldr Concurrent.Parallel.earlier limit xs)
allPaid limit [] = Refl
allPaid limit (x :: xs) = rewrite allPaid limit xs in shiftMin x _

-- Both outcomes require evidence. Only their discriminant crosses the
-- physical worker boundary, never a proof chain or a diagnostic payload.
public export
data ErasedDec : (0 p : Type) -> Type where
  EYes : (0 why : p) -> ErasedDec p
  ENo : (0 why : p -> Void) -> ErasedDec p

public export
data Reflects : (0 p : Type) -> Bool -> Type where
  Affirms : (0 yes : p) -> Reflects p True
  Refutes : (0 no : p -> Void) -> Reflects p False

public export
bit : ErasedDec p -> Bool
bit (EYes _) = True
bit (ENo _) = False

public export
0 reflectsBit : (d : ErasedDec p) -> Reflects p (bit d)
reflectsBit (EYes yes) = Affirms yes
reflectsBit (ENo no) = Refutes no

0 rejected : {err : e} -> the (Either e ()) (Left err) = Right () -> Void
rejected Refl impossible

checked : (r : Either e ()) -> ErasedDec (r = Right ())
checked (Left _) = ENo rejected
checked (Right ()) = EYes Refl

accepted : (a -> Either e ()) -> a -> Bool
accepted check x = bit (checked (check x))

||| Fused worker. Success and a first failing ordinal use the same field.
public export
scanOrdinal : {0 p : a -> Type} -> (f : a -> Bool) -> (lo, limit : Nat) -> (xs : List a) ->
              (0 bound : LTE (endAt lo xs) limit) ->
              (0 reflects : (x : a) -> Reflects (p x) (f x)) -> Nat
scanOrdinal f lo limit [] _ _ = limit
scanOrdinal {p} f lo limit (x :: xs) bound reflects =
  if f x then scanOrdinal {p} f (S lo) limit xs bound reflects else lo

-- Reconstruct the actual row evidence from the interval result. The
-- converse turns a hit into a refutation of the universal proposition.
0 allAtEnd : {0 p : a -> Type} -> (f : a -> Bool) ->
             (reflects : (x : a) -> Reflects (p x) (f x)) ->
             (lo, limit : Nat) -> (xs : List a) -> (bound : LTE (endAt lo xs) limit) ->
             let k = scanOrdinal {p} f lo limit xs bound reflects in
             (k = limit -> All p xs, All p xs -> k = limit)
allAtEnd f reflects lo limit [] bound = (\_ => [], \_ => Refl)
allAtEnd {p} f reflects lo limit (x :: xs) bound with (f x) proof outcome
  _ | False =
    let Refutes no = replace {p = Reflects (p x)} outcome (reflects x)
    in (\eq => void (strict (transitive (through (S lo) xs) bound) eq),
        \case h :: _ => void (no h))
  _ | True =
    let Affirms yes = replace {p = Reflects (p x)} outcome (reflects x)
        (intro, elim) = allAtEnd {p} f reflects (S lo) limit xs bound
    in (\eq => yes :: intro eq, \case _ :: rest => elim rest)

export
decideAll : {0 p : a -> Type} -> {0 xs : List a} -> (0 f : a -> Bool) ->
            (0 reflects : (x : a) -> Reflects (p x) (f x)) ->
            (limit, k : Nat) -> (0 bound : LTE (endAt 0 xs) limit) ->
            (0 exact : k = scanOrdinal {p} f 0 limit xs bound reflects) -> ErasedDec (All p xs)
decideAll {p} {xs} f reflects limit k bound exact =
  case decEq k limit of
    Yes hit => EYes (fst (allAtEnd {p} f reflects 0 limit xs bound) (trans (sym exact) hit))
    No miss => ENo (\rows => miss (trans exact (snd (allAtEnd {p} f reflects 0 limit xs bound) rows)))

checkedOrdinal : (f : a -> Either e ()) -> (lo, limit : Nat) -> (xs : List a) ->
                 (0 bound : LTE (endAt lo xs) limit) -> Nat
checkedOrdinal f lo limit xs bound =
  scanOrdinal {p = \x => f x = Right ()} (accepted f) lo limit xs bound
              (\x => reflectsBit (checked (f x)))

export
0 scanExact : (f : a -> Either e ()) -> (lo, limit : Nat) -> (xs : List a) ->
              (bound : LTE (endAt lo xs) limit) ->
              checkedOrdinal f lo limit xs bound = encode limit (firstFailure f lo xs)
scanExact f lo limit [] _ = Refl
scanExact f lo limit (x :: xs) bound with (f x)
  _ | Left _ = Refl
  _ | Right () = scanExact f (S lo) limit xs bound

-- Each operand carries exactly one ordinal. The checker, input, range
-- and correctness equations are indices or erased arguments.
export
data Verdict : (a -> Either e ()) -> Nat -> Nat -> List a -> Type where
  Scanned : (k : Nat) -> (0 bound : LTE (endAt lo xs) limit) ->
            (0 exact : k = S (encode limit (firstFailure f lo xs))) ->
            Verdict f lo limit xs

export
scanCheck : (f : a -> Either e ()) -> (lo, limit : Nat) -> (xs : List a) ->
            (0 bound : LTE (endAt lo xs) limit) -> Verdict f lo limit xs
scanCheck f lo limit xs bound =
  Scanned (S (checkedOrdinal f lo limit xs bound)) bound
          (cong S (scanExact f lo limit xs bound))

export
mergeVerdicts : (1 left : Verdict f lo limit xs) ->
                (1 right : Verdict f (endAt lo xs) limit ys) ->
                Verdict f lo limit (xs ++ ys)
mergeVerdicts {f} {lo} {xs} {ys} {limit} (Scanned l _ lp) (Scanned r bound rp) =
  Scanned (earlier l r) (rewrite adjacent lo xs ys in bound)
          (trans (cong2 earlier lp rp) (wordJoin f lo xs ys limit bound))

0 unshift : S i = S j -> i = j
unshift Refl = Refl

0 restores : (f : a -> Either e ()) -> (xs : List a) -> (limit, k : Nat) ->
             LTE (endAt 0 xs) limit -> k = encode limit (firstFailure f 0 xs) ->
             firstFailure f 0 xs = decode limit k
restores f xs limit k bound exact =
  sym (trans (cong (decode limit) exact) (exactOrdinal f 0 xs limit bound))

export
finishCheck : (f : a -> Either e ()) -> (xs : List a) -> (limit : Nat) ->
              (1 rows : Verdict f 0 limit xs) -> Either e ()
finishCheck f xs limit (Scanned Z _ Refl) impossible
finishCheck f xs limit (Scanned (S k) b eq) =
  recover f xs (decode limit k) (restores f xs limit k b (unshift eq))

export
0 finishExact : (f : a -> Either e ()) -> (xs : List a) -> (limit : Nat) ->
                (rows : Verdict f 0 limit xs) ->
                finishCheck f xs limit rows = firstResult f xs
finishExact f xs limit (Scanned Z _ Refl) impossible
finishExact f xs limit (Scanned (S k) b eq) =
  recoverExact f xs (decode limit k) (restores f xs limit k b (unshift eq))

0 countExact : (lo : Nat) -> (xs : List a) -> endAt lo xs = length xs + lo
countExact lo [] = Refl
countExact lo (x :: xs) = trans (countExact (S lo) xs) (sym (plusSuccRightSucc (length xs) lo))

export
0 fullExtent : (xs : List a) -> endAt 0 xs = length xs
fullExtent xs = trans (countExact 0 xs) (plusZeroRightNeutral (length xs))

||| One exact bound, one final answer. The owner retains the input to
||| recover the first diagnostic, independently of interval subdivision.
export
checkOrdered : (a -> Either e ()) -> List a -> Either e ()
checkOrdered f xs with (length xs) proof size
  _ | limit = finishCheck f xs limit (scanCheck f 0 limit xs
                (rewrite trans (fullExtent xs) size in reflexive))

export
0 checkedExactly : (f : a -> Either e ()) -> (xs : List a) ->
                   checkOrdered f xs = firstResult f xs
checkedExactly f xs with (length xs) proof size
  _ | limit = finishExact f xs limit (scanCheck f 0 limit xs
                (rewrite trans (fullExtent xs) size in reflexive))

-- A worker may use local positions starting at zero. Relocate a hit
-- only. Success denotes the global end, never the end of that worker.
export
0 shifted : (f : a -> Either e ()) -> (base, lo : Nat) -> (xs : List a) ->
            firstFailure f (base + lo) xs = map (\i => i + lo) (firstFailure f base xs)
shifted f base lo [] = Refl
shifted f base lo (x :: xs) with (f x)
  _ | Left _ = Refl
  _ | Right () = shifted f (S base) lo xs

public export
0 translateWord : (lo, count, limit : Nat) -> Nat -> Nat
translateWord lo count limit Z = Z
translateWord lo count limit (S i) =
  S (encode limit (map (\j => j + lo) (decode count i)))

export
0 translateScan : (f : a -> Either e ()) -> (lo, limit : Nat) -> (xs : List a) ->
                  (localBound : LTE (endAt 0 xs) (length xs)) ->
                  (wholeBound : LTE (endAt lo xs) limit) ->
                  translateWord lo (length xs) limit
                    (S (checkedOrdinal f 0 (length xs) xs localBound)) =
                  S (checkedOrdinal f lo limit xs wholeBound)
translateScan f lo limit xs localBound wholeBound =
  rewrite scanExact f 0 (length xs) xs localBound in
  rewrite scanExact f lo limit xs wholeBound in
  rewrite exactOrdinal f 0 xs (length xs) localBound in
  rewrite shifted f 0 lo xs in Refl

-- A nonzero report is the successor of an offset. The gate doubles
-- that report and subtracts one on a hit. Even success carries the
-- physical length so the owner needs no second traversal.
public export
0 ownerCode : Nat -> Maybe Nat -> Nat
ownerCode count Nothing = S (S (count + count))
ownerCode _ (Just i) = S (i + i)

public export
0 finishWord : (limit : Nat) -> Nat -> Maybe Nat
finishWord limit Z = Nothing
finishWord limit (S i) = Just (ownerCode limit (decode limit i))

-- This is the native gate's double-and-subtract, on the validated
-- shifted minimum. The subtraction applies exactly to a non-end hit.
export
0 packMinimum : (n, i : Nat) ->
               finishWord n (S i) =
               Just (case decEq i n of
                       Yes _ => S i + S i
                       No _ => i + S i)
packMinimum n i with (decEq i n)
  packMinimum n n | Yes Refl = rewrite sym (plusSuccRightSucc n n) in Refl
  _ | No _ = rewrite sym (plusSuccRightSucc i i) in Refl

export
0 finishScan : (f : a -> Either e ()) -> (lo, limit : Nat) -> (xs : List a) ->
               (bound : LTE (endAt lo xs) limit) ->
               finishWord limit (S (checkedOrdinal f lo limit xs bound)) =
               Just (ownerCode limit (firstFailure f lo xs))
finishScan f lo limit xs bound =
  rewrite scanExact f lo limit xs bound in
  rewrite exactOrdinal f lo xs limit bound in Refl

-- The success report is N+1. Proving only the largest row fits would
-- allow the exclusive end or the successor to overflow.
export
0 reportFits : (f : a -> Either e ()) -> (lo, limit, maximum : Nat) -> (xs : List a) ->
               LTE (endAt lo xs) limit -> LTE (S limit) maximum ->
               LTE (S (encode limit (firstFailure f lo xs))) maximum
reportFits f lo limit maximum xs bound room with (firstFailure f lo xs) proof hit
  _ | Nothing = room
  _ | Just k =
      transitive (transitive (snd (inside f lo xs hit)) bound) (lteSuccLeft room)
