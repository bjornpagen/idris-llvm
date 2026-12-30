-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Swarm testing over closed `Finite` feature vocabularies.
module Test.Search.Swarm

import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import Test.Search.Finite
import Test.Search.Gen
import public Test.Search.Random
import Test.Search.Tape

%default total

public export
data SwarmWeight = Off | Third | TwoThirds | Always

public export
weightNat : SwarmWeight -> Nat
weightNat Off = 0; weightNat Third = 1; weightNat TwoThirds = 2; weightNat Always = 3

public export
Eq SwarmWeight where a == b = weightNat a == weightNat b
public export
Ord SwarmWeight where compare a b = compare (weightNat a) (weightNat b)
public export
Show SwarmWeight where show = show . weightNat

public export
Finite SwarmWeight where
  count = 4
  toFin Off = FZ; toFin Third = FS FZ; toFin TwoThirds = FS (FS FZ); toFin Always = FS (FS (FS FZ))
  fromFin FZ = Off; fromFin (FS FZ) = Third; fromFin (FS (FS FZ)) = TwoThirds; fromFin (FS (FS (FS FZ))) = Always
  toFrom Off = Refl; toFrom Third = Refl; toFrom TwoThirds = Refl; toFrom Always = Refl
  fromTo FZ = Refl; fromTo (FS FZ) = Refl; fromTo (FS (FS FZ)) = Refl; fromTo (FS (FS (FS FZ))) = Refl

public export
data Presence = PThird | PTwoThirds | PAlways

public export
presenceToWeight : Presence -> SwarmWeight
presenceToWeight PThird = Third; presenceToWeight PTwoThirds = TwoThirds; presenceToWeight PAlways = Always

public export
Eq Presence where a == b = presenceToWeight a == presenceToWeight b
public export
Show Presence where show = show . presenceToWeight

public export
Finite Presence where
  count = 3
  toFin PThird = FZ; toFin PTwoThirds = FS FZ; toFin PAlways = FS (FS FZ)
  fromFin FZ = PThird; fromFin (FS FZ) = PTwoThirds; fromFin (FS (FS FZ)) = PAlways
  toFrom PThird = Refl; toFrom PTwoThirds = Refl; toFrom PAlways = Refl
  fromTo FZ = Refl; fromTo (FS FZ) = Refl; fromTo (FS (FS FZ)) = Refl

public export
data Omission = FiveSixths | Half | OneSixth

public export
Show Omission where
  show FiveSixths = "five-sixths"; show Half = "half"; show OneSixth = "one-sixth"

public export
Eq Omission where a == b = show a == show b

public export
Finite Omission where
  count = 3
  toFin FiveSixths = FZ; toFin Half = FS FZ; toFin OneSixth = FS (FS FZ)
  fromFin FZ = FiveSixths; fromFin (FS FZ) = Half; fromFin (FS (FS FZ)) = OneSixth
  toFrom FiveSixths = Refl; toFrom Half = Refl; toFrom OneSixth = Refl
  fromTo FZ = Refl; fromTo (FS FZ) = Refl; fromTo (FS (FS FZ)) = Refl

public export
gateWeights : Omission -> Vect 4 Nat
gateWeights FiveSixths = [15, 1, 1, 1]
gateWeights Half       = [9,  3, 3, 3]
gateWeights OneSixth   = [3,  5, 5, 5]

public export 0 gateSum18 : (o : Omission) -> sumWeights (gateWeights o) = 18
gateSum18 FiveSixths = Refl; gateSum18 Half = Refl; gateSum18 OneSixth = Refl

public export 0 gateNonZero : (o : Omission) -> NonZero (sumWeights (gateWeights o))
gateNonZero FiveSixths = ItIsSucc; gateNonZero Half = ItIsSucc; gateNonZero OneSixth = ItIsSucc

public export drawGate : Omission -> Gen SwarmWeight
drawGate o = map fromFin (weigh (gateWeights o) @{gateNonZero o})

public export
record Swarm (0 f : Type) {auto fin : Finite f} where
  constructor MkSwarm
  weights : Vect (Finite.count {a = f}) SwarmWeight

public export
{0 f : Type} -> Finite f => Eq (Swarm f) where
  (MkSwarm a) == (MkSwarm b) = a == b

public export
weightOf : {0 f : Type} -> Finite f => Swarm f -> f -> SwarmWeight
weightOf sw feat = index (toFin feat) sw.weights

public export
fullSwarm : {0 f : Type} -> Finite f => Swarm f
fullSwarm = MkSwarm (replicate (Finite.count {a = f}) Always)

public export
hasActiveFeature : {0 f : Type} -> Finite f => Swarm f -> Bool
hasActiveFeature sw = any (/= Off) sw.weights

public export
genSwarm : {0 f : Type} -> Finite f => {auto 0 nz : NonZero (Finite.count {a = f})} -> Gen (Swarm f)
genSwarm {f} @{_} @{nz} = withSpan SwarmSpan $ do
  forced <- genFin (Finite.count {a = f}) @{nz}
  omission <- genFinite {a = Omission}
  ws <- traverse (\i => if i == forced then map presenceToWeight (genFinite {a = Presence}) else drawGate omission)
                 (allFins (Finite.count {a = f}))
  pure (MkSwarm ws)

public export
swarmKeep : {0 f : Type} -> Finite f => Swarm f -> f -> Gen Bool
swarmKeep sw feat = case weightOf sw feat of
  Off       => pure False
  Always    => pure True
  Third     => map (== FS FZ) (weigh [2, 1])
  TwoThirds => map (== FS FZ) (weigh [1, 2])

public export
swarmChoice : {0 f : Type} -> Finite f => Swarm f -> Vect (S k) f -> Gen f
swarmChoice sw options =
  case mapMaybe (\x => case weightNat (weightOf sw x) of Z => Nothing; S m => Just (x, S m)) (toList options) of
    []               => pure (head options)
    [(only, _)]      => pure only
    ((x, Z) :: _)    => pure x
    ((x, S m) :: rs) => pickWeighted x (S m) ItIsSucc rs
