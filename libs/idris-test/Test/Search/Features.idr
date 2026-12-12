-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Feature situations, phase-indexed dense tallies, Good-Turing and 95%
||| telescoping residual risk bounds, steered spaces, and deterministic
||| shortest-printing witness discovery.
module Test.Search.Features

import Array
import Data.Fin
import Data.Fin.Split
import Data.List
import Data.Nat
import Data.Vect
import Linear.ST
import Test.Search.Finite
import Test.Search.Gen
import Test.Search.Tape

%default total

------------------------------------------------------------------------------
-- Situations with Automatic Finite Bijection
------------------------------------------------------------------------------

||| A situation worth noticing: one feature or an ordered pair of features
||| reached within a single case.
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
sitToEither (Single x) = Left x
sitToEither (Pair x y) = Right (x, y)

eitherToSit : Either f (f, f) -> Situation f
eitherToSit (Left x)       = Single x
eitherToSit (Right (x, y)) = Pair x y

0 sitRound : (s : Situation f) -> eitherToSit (sitToEither s) = s
sitRound (Single _) = Refl
sitRound (Pair _ _) = Refl

0 eitherRound : (e : Either f (f, f)) -> sitToEither (eitherToSit e) = e
eitherRound (Left _)       = Refl
eitherRound (Right (_, _)) = Refl

public export
{0 f : Type} -> Finite f => Finite (Situation f) where
  count = Finite.count {a = Either f (f, f)}
  toFin s = toFin (sitToEither s)
  fromFin i = eitherToSit (fromFin i)
  toFrom s = rewrite toFrom (sitToEither s) in sitRound s
  fromTo i = rewrite eitherRound (fromFin {a = Either f (f, f)} i) in fromTo {a = Either f (f, f)} i

------------------------------------------------------------------------------
-- Phase-Indexed Dense Tallies
------------------------------------------------------------------------------

||| Search phase tagging a tally:
||| - `Witness`: deterministic label-fixed cases (floor, steered, exhaustive)
|||   that alone judge coverage requirements and kill verification.
||| - `Independent`: run-seeded fresh draws that alone feed Good-Turing and
|||   the 95% telescoping residual risk bound.
||| - `Fuzzed`: run-seeded mutation stream that steers fuzzing and decides no
|||   coverage requirement or statistical bound.
public export
data Phase = Witness | Independent | Fuzzed

public export
record Tally (0 p : Phase) (0 f : Type) {auto fin : Finite f} where
  constructor MkTally
  cases, discoveries, sinceNew : Nat
  counts : Array [<Finite.count {a = Situation f}] Nat

public export
emptyTally : {0 p : Phase} -> {0 f : Type} -> Finite f => Tally p f
emptyTally {f} = MkTally 0 0 0 (fill [<Finite.count {a = Situation f}] 0)

public export
countOf : {0 p : Phase} -> {0 f : Type} -> Finite f => Situation f -> Tally p f -> Nat
countOf s t = index1 t.counts (toFin s)

public export
hasReached : {0 p : Phase} -> {0 f : Type} -> Finite f => Situation f -> Tally p f -> Bool
hasReached s t = countOf s t > 0

copyInitCounts : (n : Nat) -> STArray s n Nat -> Array [<n] Nat -> ST s ()
copyInitCounts n dst src =
  forRangeST 0 n (\i =>
    case checkIndex n i of
      Nothing => pure ()
      Just fi => writeSTArrayNat dst i (index1 src fi))

addNotesST : {0 f : Type} -> Finite f => STArray s (Finite.count {a = Situation f}) Nat
          -> STBitSet s -> List (Situation f) -> ST s Bool
addNotesST arr seen notes = do
  clearAllST seen
  discovered <- newSTRef False
  forEachST notes (\s => do
    let idx = finToNat (toFin s)
    already <- testBitST seen idx
    unlessST already $ do
      setBitST seen idx
      cur <- readSTArrayNat arr idx
      let prev = fromMaybe 0 cur
      whenST (prev == 0) (writeSTRef discovered True)
      writeSTArrayNat arr idx (S prev))
  readSTRef discovered

||| Record a batch of cases' noted situations in one `Linear.ST` pass,
||| deduplicating per-case notes with `STBitSet`.
public export
addCases : {0 p : Phase} -> {0 f : Type} -> Finite f
        => List (List (Situation f)) -> Tally p f -> Tally p f
addCases {f} [] t = t
addCases {f} batch t = runST (\s => do
  arr <- newSTArray (Finite.count {a = Situation f}) 0
  copyInitCounts (Finite.count {a = Situation f}) arr t.counts
  seen <- newSTBitSet (Finite.count {a = Situation f})
  casesRef <- newSTRef t.cases
  discRef <- newSTRef t.discoveries
  sinceRef <- newSTRef t.sinceNew
  forEachST batch (\notes => do
    isNew <- addNotesST arr seen notes
    modifySTRef casesRef S
    ifST isNew (modifySTRef discRef S >> writeSTRef sinceRef 0) (modifySTRef sinceRef S))
  frozen <- freezeSTArray arr
  c <- readSTRef casesRef
  d <- readSTRef discRef
  sn <- readSTRef sinceRef
  pure (MkTally c d sn frozen))

||| Record one passing case's noted situations into a tally.
public export
addCase : {0 p : Phase} -> {0 f : Type} -> Finite f
       => List (Situation f) -> Tally p f -> Tally p f
addCase notes t = addCases [notes] t

||| Merge two `Witness` tallies (e.g., floor + steered) for coverage checking.
public export
mergeWitness : {0 f : Type} -> Finite f => Tally Witness f -> Tally Witness f -> Tally Witness f
mergeWitness a b =
  let merged = zipWith (+) a.counts b.counts
  in MkTally (a.cases + b.cases) (a.discoveries + b.discoveries) b.sinceNew merged

------------------------------------------------------------------------------
-- Type-Enforced Statistical Hygiene: Witness Coverage & Independent Risk
------------------------------------------------------------------------------

||| Required situations no case of the deterministic `Witness` tally reached,
||| in declared order. Rejects `Independent` and `Fuzzed` tallies at compile time.
public export
unreached : {0 f : Type} -> Finite f => List (Situation f) -> Tally Witness f -> List (Situation f)
unreached reqs t = filter (\s => not (hasReached s t)) reqs

||| Miss probability of the telescoping upper bound (0.05 => 95% confidence).
public export
riskBoundMiss : Double
riskBoundMiss = 0.05

||| Default rotating stream target bound (2% at 95% confidence).
public export
riskTarget : Double
riskTarget = 0.02

||| Share of `riskBoundMiss` spent after the `d`-th discovery:
||| `0.05 / ((d + 1) * (d + 2))`, telescoping to `0.05` over all `d`.
public export
riskShareOf : (discoveries : Nat) -> Double
riskShareOf d = riskBoundMiss / cast ((d + 1) * (d + 2))

||| Distribution-free 95% upper bound on the probability that the next
||| independent case reaches a new situation:
||| `b = 1 - (0.05 / ((d + 1)(d + 2)))^(1 / sinceNew)`, or `1.0` if `sinceNew = 0`.
public export
riskBoundOf : (discoveries : Nat) -> (sinceNew : Nat) -> Double
riskBoundOf _ Z = 1.0
riskBoundOf d sn = 1.0 - pow (riskShareOf d) (1.0 / cast sn)

adjustStretchDown : Nat -> Nat -> Nat -> Nat
adjustStretchDown Z _ s = s
adjustStretchDown (S left) d s =
  case s of
    Z   => 1
    S Z => 1
    S k => if riskBoundOf d k <= riskTarget then adjustStretchDown left d k else S k

adjustStretchUp : Nat -> Nat -> Nat -> Nat
adjustStretchUp Z _ s = s
adjustStretchUp (S left) d s =
  if riskBoundOf d s > riskTarget then adjustStretchUp left d (S s) else s

||| Minimum consecutive non-discovery cases after `d` discoveries needed to
||| drive `riskBoundOf d s <= riskTarget`.
public export
stretchOf : (discoveries : Nat) -> Nat
stretchOf d =
  let approx = ceiling (log (riskShareOf d) / log (1.0 - riskTarget))
      raw : Nat = max 1 (cast {to = Nat} (cast {to = Integer} approx))
  in adjustStretchUp 16 d (adjustStretchDown 16 d raw)

||| Remaining independent cases needed before `riskBoundOf` meets `riskTarget`.
public export
casesToTarget : (discoveries : Nat) -> (sinceNew : Nat) -> Nat
casesToTarget d sn = minus (stretchOf d) sn

public export
data RiskUnknownWhy = NoCases | NothingNoted

public export
Eq RiskUnknownWhy where
  NoCases      == NoCases      = True
  NothingNoted == NothingNoted = True
  _            == _            = False

public export
Show RiskUnknownWhy where
  show NoCases      = "no-cases"
  show NothingNoted = "nothing-noted"

||| Residual novelty risk estimated solely from `Independent` cases.
public export
data Risk : Type where
  Unknown   : RiskUnknownWhy -> Risk
  Estimated : (estimate : Double) -> (bound : Double) -> Risk

public export
Show Risk where
  show (Unknown why)  = "unknown(" ++ show why ++ ")"
  show (Estimated e b) = "f1/n=" ++ show e ++ ", bound95=" ++ show b

public export
record Residual where
  constructor MkResidual
  cases, observed, singletons, doubletons, sinceNew : Nat
  risk   : Risk
  unseen : Maybe Double

||| Good-Turing `f1 / n` estimate and distribution-free 95% telescoping bound.
||| Statically accepts ONLY an `Independent` tally.
public export
residualRisk : {0 f : Type} -> Finite f => Tally Independent f -> Risk
residualRisk t =
  if t.cases == 0 then Unknown NoCases
  else
    let (obs, f1) = foldl (\(o, s), c => (if c > 0 then S o else o, if c == 1 then S s else s))
                          (Z, Z) t.counts
    in if obs == 0 then Unknown NothingNoted
       else Estimated (cast f1 / cast t.cases) (riskBoundOf t.discoveries t.sinceNew)

||| Full residual summary (Good-Turing, 95% bound, Chao1 unseen estimate).
||| Statically accepts ONLY an `Independent` tally.
public export
residualOf : {0 f : Type} -> Finite f => Tally Independent f -> Residual
residualOf t =
  let (obs, f1, f2) = foldl (\(o, s1, s2), c =>
                              ( if c > 0 then S o else o
                              , if c == 1 then S s1 else s1
                              , if c == 2 then S s2 else s2 ))
                            (Z, Z, Z) t.counts
      r = if t.cases == 0 then Unknown NoCases
          else if obs == 0 then Unknown NothingNoted
          else Estimated (cast f1 / cast t.cases) (riskBoundOf t.discoveries t.sinceNew)
      u = case r of
            Unknown _     => Nothing
            Estimated _ _ =>
              Just (if f2 > 0 then cast (f1 * f1) / cast (2 * f2) else cast (f1 * minus f1 1) / 2.0)
  in MkResidual t.cases obs f1 f2 t.sinceNew r u

------------------------------------------------------------------------------
-- Steered and Aimed Generator Spaces
------------------------------------------------------------------------------

||| Snapshot of currently unreached required situations in turn order (head is aimed).
public export
record Pending (f : Type) where
  constructor MkPending
  has   : Situation f -> Bool
  names : f -> Bool
  aimed : Situation f -> Bool

||| Build a `Pending f` snapshot from the unreached situations in turn order.
public export
pendingFrom : {0 f : Type} -> Finite f => List (Situation f) -> Maybe (Pending f)
pendingFrom [] = Nothing
pendingFrom xs@(aim :: _) =
  Just (MkPending
    (\s => any (finiteEq s) xs)
    (\feat => any (\s => case s of Single a => finiteEq a feat; Pair a b => finiteEq a feat || finiteEq b feat) xs)
    (\s => finiteEq s aim))

||| A generator space that is plain, aimed at specific required situations, or
||| dynamically steered by the pending snapshot.
public export
data Steered : Type -> Type -> Type where
  Plain   : Gen a -> Steered f a
  Aimed   : Gen a -> List (Situation f, Gen a) -> Steered f a
  Dynamic : (Maybe (Pending f) -> Gen a) -> Steered f a

public export
aimed : Gen a -> List (Situation f, Gen a) -> Steered f a
aimed = Aimed

public export
steered : (Maybe (Pending f) -> Gen a) -> Steered f a
steered = Dynamic

||| Select the concrete `Gen a` for a given steering snapshot.
public export
spaceUnder : {0 f : Type} -> Finite f => Steered f a -> Maybe (Pending f) -> Gen a
spaceUnder (Plain g) _ = g
spaceUnder (Dynamic k) mp = k mp
spaceUnder (Aimed base _) Nothing = base
spaceUnder (Aimed base overrides) (Just p) =
  case find (\(s, _) => p.aimed s) overrides of
    Just (_, g) => g
    Nothing     => base

------------------------------------------------------------------------------
-- Deterministic Shortest-Printing Witness Table
------------------------------------------------------------------------------

||| Compact deduplicated table of shortest-printing witnesses per `Situation f`.
public export
record WitnessTable (0 f : Type) (a : Type) {auto fin : Finite f} where
  constructor MkWitnessTable
  cases      : List a
  indexBySit : Array [<Finite.count {a = Situation f}] (Maybe Nat)

listAt : Nat -> List a -> Maybe a
listAt _     []        = Nothing
listAt Z     (x :: _)  = Just x
listAt (S k) (_ :: xs) = listAt k xs

||| O(1) index lookup of a situation's witness in `WitnessTable`.
public export
witnessFor : {0 f : Type} -> Finite f => WitnessTable f a -> Situation f -> Maybe a
witnessFor tbl s = case index1 tbl.indexBySit (toFin s) of
  Nothing  => Nothing
  Just idx => listAt idx tbl.cases

shorterPrint : String -> String -> Bool
shorterPrint a b =
  let la = length a
      lb = length b
  in la < lb || (la == lb && a < b)

||| Deterministically search `floorSeed ("witnesses " ++ label)` for the
||| shortest-printing passing case reaching each required situation.
public export
findWitnesses : {0 f : Type} -> (Finite f, Show f)
             => (label : String)
             -> (maxCases : Nat)
             -> Gen a
             -> (a -> String)
             -> List (Situation f)
             -> (a -> Either String (List (Situation f)))
             -> Either String (WitnessTable f a)
findWitnesses {f} label maxCases gen showVal reqs judge = runST (\s => do
  wantBits <- newSTBitSet (Finite.count {a = Situation f})
  forEachST reqs (\sit => setBitST wantBits (finToNat (toFin sit)))
  foundBits <- newSTBitSet (Finite.count {a = Situation f})
  bestArr <- newSTArray (Finite.count {a = Situation f}) (the (Maybe (a, String)) Nothing)
  errRef <- newSTRef (the (Maybe String) Nothing)
  wantCount <- countBitsST wantBits
  go wantCount (floorSeed ("witnesses " ++ label)) 0 maxCases wantBits foundBits bestArr errRef
  mErr <- readSTRef errRef
  case mErr of
    Just e => pure (Left e)
    Nothing => do
      gotCount <- countBitsST foundBits
      if gotCount < wantCount
        then do
          missing <- collectMissing reqs foundBits [<]
          pure (Left (label ++ ": unreached witness situations: " ++ fastConcat (intersperse ", " (map show missing))))
        else buildTable (Finite.count {a = Situation f}) bestArr)
  where
    collectMissing : List (Situation f) -> STBitSet s -> SnocList (Situation f) -> ST s (List (Situation f))
    collectMissing [] _ acc = pure (acc <>> [])
    collectMissing (r :: rs) fb acc = do
      hit <- testBitST fb (finToNat (toFin r))
      collectMissing rs fb (if hit then acc else acc :< r)

    updateBest : STBitSet s -> STBitSet s -> STArray s (Finite.count {a = Situation f}) (Maybe (a, String))
              -> a -> String -> List (Situation f) -> ST s ()
    updateBest wb fb bestArr val printed notes =
      forEachST notes (\sit => do
        let idx = finToNat (toFin sit)
        wanted <- testBitST wb idx
        whenST wanted $ do
          setBitST fb idx
          cur <- readSTArrayNat bestArr idx
          case cur of
            Just (Just (_, oldP)) => whenST (shorterPrint printed oldP) (writeSTArrayNat bestArr idx (Just (val, printed)))
            _ => writeSTArrayNat bestArr idx (Just (val, printed)))

    go : Nat -> Seed LabelStream -> Nat -> Nat -> STBitSet s -> STBitSet s
      -> STArray s (Finite.count {a = Situation f}) (Maybe (a, String)) -> STRef s (Maybe String) -> ST s ()
    go _ _ _ Z _ _ _ _ = pure ()
    go wantCount seed idx (S left) wb fb bestArr errRef = do
      got <- countBitsST fb
      unlessST (got >= wantCount) $ do
        let (val, _) = generateWith gen (caseSeed seed idx)
        case judge val of
          Left e => writeSTRef errRef (Just (label ++ ": witness case " ++ show idx ++ " failed: " ++ e))
          Right notes => do
            let printed = showVal val
            updateBest wb fb bestArr val printed notes
            go wantCount seed (S idx) left wb fb bestArr errRef

    findPrinted : String -> Nat -> List (a, String) -> Maybe Nat
    findPrinted _ _ [] = Nothing
    findPrinted p i ((_, q) :: xs) = if p == q then Just i else findPrinted p (S i) xs

    buildTable : (n : Nat) -> STArray s n (Maybe (a, String)) -> ST s (Either String (WitnessTable f a))
    buildTable n bestArr = do
      idxArr <- newSTArray (Finite.count {a = Situation f}) (the (Maybe Nat) Nothing)
      uniqRef <- newSTRef (the (List (a, String)) [])
      forRangeST 0 n (\i => do
        mEntry <- readSTArrayNat bestArr i
        case mEntry of
          Just (Just (val, p)) => do
            uniqs <- readSTRef uniqRef
            case findPrinted p 0 uniqs of
              Just pos => writeSTArrayNat idxArr i (Just pos)
              Nothing  => do
                let pos = length uniqs
                writeSTRef uniqRef (uniqs ++ [(val, p)])
                writeSTArrayNat idxArr i (Just pos)
          _ => pure ())
      uniqs <- readSTRef uniqRef
      frozenIdx <- freezeSTArray idxArr
      pure (Right (MkWitnessTable (map fst uniqs) frozenIdx))
