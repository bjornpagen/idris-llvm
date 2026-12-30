-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Feature situations, phase-indexed dense tallies, Good-Turing and 95%
||| telescoping residual risk bounds, steered spaces, and witness discovery.
module Test.Search.Features

import Array
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.Vect
import Linear.ST
import Test.Search.Finite
import Test.Search.Gen
import Test.Search.Tape

%default total

public export
data Situation : Type -> Type where
  Single : f -> Situation f
  Pair   : f -> f -> Situation f

public export
Eq f => Eq (Situation f) where
  (Single a) == (Single b) = a == b
  (Pair a b) == (Pair c d) = a == c && b == d
  _          == _          = False

public export
Show f => Show (Situation f) where
  show (Single a) = show a
  show (Pair a b) = show a ++ " -> " ++ show b

sitToEither : Situation f -> Either f (f, f)
sitToEither (Single x)   = Left x
sitToEither (Pair x y)   = Right (x, y)

eitherToSit : Either f (f, f) -> Situation f
eitherToSit (Left x)       = Single x
eitherToSit (Right (x, y)) = Pair x y

0 sitRound : (s : Situation f) -> eitherToSit (sitToEither s) = s
sitRound (Single _) = Refl; sitRound (Pair _ _) = Refl

0 eitherRound : (e : Either f (f, f)) -> sitToEither (eitherToSit e) = e
eitherRound (Left _) = Refl; eitherRound (Right (_, _)) = Refl

public export
{0 f : Type} -> Finite f => Finite (Situation f) where
  count = Finite.count {a = Either f (f, f)}
  toFin s = toFin (sitToEither s)
  fromFin i = eitherToSit (fromFin i)
  toFrom s = rewrite toFrom (sitToEither s) in sitRound s
  fromTo i = rewrite eitherRound (fromFin {a = Either f (f, f)} i) in fromTo {a = Either f (f, f)} i

public export
data Phase = Witness | Independent | Fuzzed

public export
record Tally (0 p : Phase) (0 f : Type) {auto fin : Finite f} where
  constructor MkTally
  cases, discoveries, sinceNew : Nat
  counts : Array [<Finite.count {a = Situation f}] Nat

public export emptyTally : {0 p : Phase} -> {0 f : Type} -> Finite f => Tally p f
emptyTally {f} = MkTally 0 0 0 (fill [<Finite.count {a = Situation f}] 0)

public export countOf : {0 p : Phase} -> {0 f : Type} -> Finite f => Situation f -> Tally p f -> Nat
countOf s t = index1 t.counts (toFin s)

public export hasReached : {0 p : Phase} -> {0 f : Type} -> Finite f => Situation f -> Tally p f -> Bool
hasReached s t = countOf s t > 0

public export
addCases : {0 p : Phase} -> {0 f : Type} -> Finite f
        => List (List (Situation f)) -> Tally p f -> Tally p f
addCases {f} [] t = t
addCases {f} batch t = runST (\s => do
  arr <- newSTArray (Finite.count {a = Situation f}) 0
  forRangeST 0 (Finite.count {a = Situation f}) (\i => whenJustST (checkIndex (Finite.count {a = Situation f}) i) (\fi => writeSTArrayNat arr i (index1 t.counts fi)))
  seen <- newSTBitSet (Finite.count {a = Situation f})
  (c, d, sn) <- goBatch arr seen batch t.cases t.discoveries t.sinceNew
  frozen <- freezeSTArray arr
  pure (MkTally c d sn frozen))
  where
    goNotes : STArray s m Nat -> STBitSet s -> List (Situation f) -> Bool -> ST s Bool
    goNotes _ _ [] disc = pure disc
    goNotes arr seen (sit :: rest) disc = do
      let idx = finToNat (toFin sit)
      already <- testBitST seen idx
      if already then goNotes arr seen rest disc else do
        setBitST seen idx
        prev <- fromMaybe 0 <$> readSTArrayNat arr idx
        writeSTArrayNat arr idx (S prev)
        goNotes arr seen rest (disc || prev == 0)

    goBatch : STArray s m Nat -> STBitSet s -> List (List (Situation f)) -> Nat -> Nat -> Nat -> ST s (Nat, Nat, Nat)
    goBatch _ _ [] c d sn = pure (c, d, sn)
    goBatch arr seen (notes :: rest) c d sn = do
      clearAllST seen
      isNew <- goNotes arr seen notes False
      goBatch arr seen rest (S c) (if isNew then S d else d) (if isNew then 0 else S sn)

public export addCase : {0 p : Phase} -> {0 f : Type} -> Finite f => List (Situation f) -> Tally p f -> Tally p f
addCase notes t = addCases [notes] t

public export
mergeWitness : {0 f : Type} -> Finite f => Tally Witness f -> Tally Witness f -> Tally Witness f
mergeWitness a b = MkTally (a.cases + b.cases) (a.discoveries + b.discoveries) b.sinceNew (zipWith (+) a.counts b.counts)

public export unreached : {0 f : Type} -> Finite f => List (Situation f) -> Tally Witness f -> List (Situation f)
unreached reqs t = filter (\s => not (hasReached s t)) reqs

public export riskBoundMiss : Double; riskBoundMiss = 0.05
public export riskTarget : Double; riskTarget = 0.02

public export riskShareOf : (discoveries : Nat) -> Double
riskShareOf d = riskBoundMiss / cast ((d + 1) * (d + 2))

public export riskBoundOf : (discoveries, sinceNew : Nat) -> Double
riskBoundOf _ Z  = 1.0
riskBoundOf d sn = 1.0 - pow (riskShareOf d) (1.0 / cast sn)

public export
stretchOf : (discoveries : Nat) -> Nat
stretchOf d =
  let approx = ceiling (log (riskShareOf d) / log (1.0 - riskTarget))
      raw : Nat = max 1 (cast {to = Nat} (cast {to = Integer} approx))
  in goUp 16 (goDown 16 raw)
  where
    goDown : Nat -> Nat -> Nat
    goDown Z s = s
    goDown (S l) (S (S k)) = if riskBoundOf d (S k) <= riskTarget then goDown l (S k) else S (S k)
    goDown _ s = s
    goUp : Nat -> Nat -> Nat
    goUp Z s = s
    goUp (S l) s = if riskBoundOf d s > riskTarget then goUp l (S s) else s

public export casesToTarget : (discoveries, sinceNew : Nat) -> Nat
casesToTarget d sn = minus (stretchOf d) sn

public export
data RiskUnknownWhy = NoCases | NothingNoted
public export
Eq RiskUnknownWhy where
  NoCases == NoCases = True
  NothingNoted == NothingNoted = True
  _ == _ = False
public export
Show RiskUnknownWhy where
  show NoCases = "no-cases"
  show NothingNoted = "nothing-noted"

public export
data Risk : Type where
  Unknown   : RiskUnknownWhy -> Risk
  Estimated : (estimate : Double) -> (bound : Double) -> Risk

public export
Show Risk where
  show (Unknown why)   = "unknown(" ++ show why ++ ")"
  show (Estimated e b) = "f1/n=" ++ show e ++ ", bound95=" ++ show b

public export
record Residual where
  constructor MkResidual
  cases, observed, singletons, doubletons, sinceNew : Nat
  risk   : Risk
  unseen : Maybe Double

public export
residualOf : {0 f : Type} -> Finite f => Tally Independent f -> Residual
residualOf t =
  let (obs, f1, f2) = foldl (\(o, s1, s2), c =>
                              ( if c > 0 then S o else o
                              , if c == 1 then S s1 else s1
                              , if c == 2 then S s2 else s2 )) (Z, Z, Z) t.counts
      r = if t.cases == 0 then Unknown NoCases
          else if obs == 0 then Unknown NothingNoted
          else Estimated (cast f1 / cast t.cases) (riskBoundOf t.discoveries t.sinceNew)
      u = case r of
            Unknown _     => Nothing
            Estimated _ _ => Just (if f2 > 0 then cast (f1 * f1) / cast (2 * f2) else cast (f1 * minus f1 1) / 2.0)
  in MkResidual t.cases obs f1 f2 t.sinceNew r u

public export residualRisk : {0 f : Type} -> Finite f => Tally Independent f -> Risk
residualRisk = (.risk) . residualOf

public export
record Pending (f : Type) where
  constructor MkPending
  has   : Situation f -> Bool
  names : f -> Bool
  aimed : Situation f -> Bool

public export
pendingFrom : {0 f : Type} -> Finite f => List (Situation f) -> Maybe (Pending f)
pendingFrom [] = Nothing
pendingFrom xs@(aim :: _) = Just (MkPending
  (\s => any (finiteEq s) xs)
  (\feat => any (\case Single a => finiteEq a feat; Pair a b => finiteEq a feat || finiteEq b feat) xs)
  (\s => finiteEq s aim))

public export
data Steered : Type -> Type -> Type where
  Plain   : Gen a -> Steered f a
  Aimed   : Gen a -> List (Situation f, Gen a) -> Steered f a
  Dynamic : (Maybe (Pending f) -> Gen a) -> Steered f a

public export aimed : Gen a -> List (Situation f, Gen a) -> Steered f a; aimed = Aimed
public export steered : (Maybe (Pending f) -> Gen a) -> Steered f a; steered = Dynamic

public export
spaceUnder : {0 f : Type} -> Finite f => Steered f a -> Maybe (Pending f) -> Gen a
spaceUnder (Plain g) _           = g
spaceUnder (Dynamic k) mp        = k mp
spaceUnder (Aimed base _) Nothing = base
spaceUnder (Aimed base ov) (Just p) = maybe base snd (find (\(s, _) => p.aimed s) ov)

public export
record WitnessTable (0 f : Type) (a : Type) {auto fin : Finite f} where
  constructor MkWitnessTable
  cases      : List a
  indexBySit : Array [<Finite.count {a = Situation f}] (Maybe Nat)

public export
witnessFor : {0 f : Type} -> Finite f => WitnessTable f a -> Situation f -> Maybe a
witnessFor tbl s = index1 tbl.indexBySit (toFin s) >>= \idx => head' (drop idx tbl.cases)

shorterPrint : String -> String -> Bool
shorterPrint a b = length a < length b || (length a == length b && a < b)

public export
findWitnesses : {0 f : Type} -> (Finite f, Show f)
             => (label : String) -> (maxCases : Nat) -> Gen a -> (a -> String)
             -> List (Situation f) -> (a -> Either String (List (Situation f)))
             -> Either String (WitnessTable f a)
findWitnesses {f} label maxCases gen showVal reqs judge =
  let want = SM.fromList (map (\r => (finToNat (toFin r), ())) reqs)
  in go (floorSeed ("witnesses " ++ label)) 0 maxCases want SM.empty
  where
    buildTable : SM.SortedMap Nat (a, String) -> WitnessTable f a
    buildTable best =
      let uniqs = nubBy (\(_, p), (_, q) => p == q) (map snd (SM.toList best))
          idxOf : Nat -> String -> List (a, String) -> Maybe Nat
          idxOf _ _ [] = Nothing
          idxOf i p ((_, q) :: xs) = if p == q then Just i else idxOf (S i) p xs
          arr = tabulate [<Finite.count {a = Situation f}] (\idx =>
                  SM.lookup (finToNat (toFin1 idx)) best >>= \(_, p) => idxOf 0 p uniqs)
      in MkWitnessTable (map fst uniqs) arr

    go : Seed LabelStream -> Nat -> Nat -> SM.SortedMap Nat () -> SM.SortedMap Nat (a, String)
      -> Either String (WitnessTable f a)
    go _ _ Z _ best =
      let missing = filter (\r => isNothing (SM.lookup (finToNat (toFin r)) best)) reqs
      in if null missing then Right (buildTable best)
         else Left (label ++ ": unreached witness situations: " ++ fastConcat (intersperse ", " (map show missing)))
    go sd idx (S left) want best =
      if all (\r => isJust (SM.lookup (finToNat (toFin r)) best)) reqs then Right (buildTable best)
      else let (val, _) = generateWith gen (caseSeed sd idx) in
        case judge val of
          Left e => Left (label ++ ": witness case " ++ show idx ++ " failed: " ++ e)
          Right notes =>
            let p = showVal val
                best1 = foldl (\m, sit => let k = finToNat (toFin sit) in
                  if isNothing (SM.lookup k want) then m
                  else case SM.lookup k m of
                    Just (_, oldP) => if shorterPrint p oldP then SM.insert k (val, p) m else m
                    Nothing        => SM.insert k (val, p) m) best notes
            in go sd (S idx) left want best1
