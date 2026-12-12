-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Swarm testing over closed `Finite` feature vocabularies.
|||
||| Each case draws a random `Swarm f` that turns at least one feature on
||| (the forced feature) and gates all other features through an exact 18-part
||| omission schedule (`FiveSixths`, `Half`, `OneSixth`) shrinking toward `Off`.
module Test.Search.Swarm

import Data.Fin
import Data.Nat
import Data.Vect
import Test.Search.Finite
import Test.Search.Gen
import public Test.Search.Random
import Test.Search.Tape

%default total

------------------------------------------------------------------------------
-- Swarm Weights, Presence, and 18-Part Omission Gates
------------------------------------------------------------------------------

||| A feature's weight in one swarm case: off (0) or present at 1/3, 2/3, or 3/3.
public export
data SwarmWeight = Off | Third | TwoThirds | Always

public export
Eq SwarmWeight where
  Off       == Off       = True
  Third     == Third     = True
  TwoThirds == TwoThirds = True
  Always    == Always    = True
  _         == _         = False

public export
Ord SwarmWeight where
  compare a b = compare (toFin a) (toFin b)
    where
      toFin : SwarmWeight -> Nat
      toFin Off       = 0
      toFin Third     = 1
      toFin TwoThirds = 2
      toFin Always    = 3

public export
Show SwarmWeight where
  show Off       = "0"
  show Third     = "1"
  show TwoThirds = "2"
  show Always    = "3"

public export
weightNat : SwarmWeight -> Nat
weightNat Off       = 0
weightNat Third     = 1
weightNat TwoThirds = 2
weightNat Always    = 3

public export
Finite SwarmWeight where
  count = 4
  toFin Off       = FZ
  toFin Third     = FS FZ
  toFin TwoThirds = FS (FS FZ)
  toFin Always    = FS (FS (FS FZ))
  fromFin FZ                = Off
  fromFin (FS FZ)           = Third
  fromFin (FS (FS FZ))      = TwoThirds
  fromFin (FS (FS (FS FZ))) = Always
  toFrom Off       = Refl
  toFrom Third     = Refl
  toFrom TwoThirds = Refl
  toFrom Always    = Refl
  fromTo FZ                = Refl
  fromTo (FS FZ)           = Refl
  fromTo (FS (FS FZ))      = Refl
  fromTo (FS (FS (FS FZ))) = Refl

||| Non-zero weight of an active feature (used for the forced feature so no
||| drawn swarm can ever turn every feature off).
public export
data Presence = PThird | PTwoThirds | PAlways

public export
Eq Presence where
  PThird     == PThird     = True
  PTwoThirds == PTwoThirds = True
  PAlways    == PAlways    = True
  _          == _          = False

public export
Show Presence where
  show PThird     = "1"
  show PTwoThirds = "2"
  show PAlways    = "3"

public export
presenceToWeight : Presence -> SwarmWeight
presenceToWeight PThird     = Third
presenceToWeight PTwoThirds = TwoThirds
presenceToWeight PAlways    = Always

public export
Finite Presence where
  count = 3
  toFin PThird     = FZ
  toFin PTwoThirds = FS FZ
  toFin PAlways    = FS (FS FZ)
  fromFin FZ           = PThird
  fromFin (FS FZ)      = PTwoThirds
  fromFin (FS (FS FZ)) = PAlways
  toFrom PThird     = Refl
  toFrom PTwoThirds = Refl
  toFrom PAlways    = Refl
  fromTo FZ           = Refl
  fromTo (FS FZ)      = Refl
  fromTo (FS (FS FZ)) = Refl

||| Fraction of non-forced features omitted in one swarm case. Ordered most
||| omitting first so shrinking drops features toward the minimal subset.
public export
data Omission = FiveSixths | Half | OneSixth

public export
Eq Omission where
  FiveSixths == FiveSixths = True
  Half       == Half       = True
  OneSixth   == OneSixth   = True
  _          == _          = False

public export
Show Omission where
  show FiveSixths = "five-sixths"
  show Half       = "half"
  show OneSixth   = "one-sixth"

public export
Finite Omission where
  count = 3
  toFin FiveSixths = FZ
  toFin Half       = FS FZ
  toFin OneSixth   = FS (FS FZ)
  fromFin FZ           = FiveSixths
  fromFin (FS FZ)      = Half
  fromFin (FS (FS FZ)) = OneSixth
  toFrom FiveSixths = Refl
  toFrom Half       = Refl
  toFrom OneSixth   = Refl
  fromTo FZ           = Refl
  fromTo (FS FZ)      = Refl
  fromTo (FS (FS FZ)) = Refl

||| Exact 18-part gate weights `[off, third, two-thirds, always]` for each
||| omission tier. 18 is divisible by both 6 and 3 so every tier is exact and
||| shrinks toward index `0` (`Off`).
public export
gateWeights : Omission -> Vect 4 Nat
gateWeights FiveSixths = [15, 1, 1, 1]
gateWeights Half       = [9,  3, 3, 3]
gateWeights OneSixth   = [3,  5, 5, 5]

public export
0 gateSum18 : (o : Omission) -> sumWeights (gateWeights o) = 18
gateSum18 FiveSixths = Refl
gateSum18 Half       = Refl
gateSum18 OneSixth   = Refl

public export
0 gateNonZero : (o : Omission) -> NonZero (sumWeights (gateWeights o))
gateNonZero FiveSixths = ItIsSucc
gateNonZero Half       = ItIsSucc
gateNonZero OneSixth   = ItIsSucc

||| Draw one `SwarmWeight` from an omission tier's 18-part gate.
public export
drawGate : Omission -> Gen SwarmWeight
drawGate o = map fromFin (weigh (gateWeights o) @{gateNonZero o})

------------------------------------------------------------------------------
-- Finite-Indexed Swarm Configuration
------------------------------------------------------------------------------

||| Per-case feature weights indexed by `Finite f`.
public export
record Swarm (0 f : Type) {auto fin : Finite f} where
  constructor MkSwarm
  weights : Vect (Finite.count {a = f}) SwarmWeight

public export
{0 f : Type} -> Finite f => Eq (Swarm f) where
  (MkSwarm a) == (MkSwarm b) = a == b

||| Look up a feature's weight in a swarm (total O(n) on the feature vector).
public export
weightOf : {0 f : Type} -> Finite f => Swarm f -> f -> SwarmWeight
weightOf sw feat = index (toFin feat) sw.weights

||| Every feature enabled at full weight (`Always`).
public export
fullSwarm : {0 f : Type} -> Finite f => Swarm f
fullSwarm = MkSwarm (replicate (Finite.count {a = f}) Always)

||| Whether at least one feature in the swarm is active (non-`Off`).
public export
hasActiveFeature : {0 f : Type} -> Finite f => Swarm f -> Bool
hasActiveFeature sw = any (/= Off) sw.weights

||| Draw a `Swarm f` over a non-empty `Finite` feature set: picks 1 forced
||| feature (guaranteed `Third | TwoThirds | Always`), an `Omission` tier, and
||| gates every other feature via the 18-part gate.
public export
genSwarm : {0 f : Type} -> Finite f => {auto 0 nz : NonZero (Finite.count {a = f})} -> Gen (Swarm f)
genSwarm {f} @{_} @{nz} = withSpan SwarmSpan $ do
  forced <- genFin (Finite.count {a = f}) @{nz}
  omission <- genFinite {a = Omission}
  ws <- traverse (\i => if i == forced
                          then map presenceToWeight (genFinite {a = Presence})
                          else drawGate omission)
                 (allFins (Finite.count {a = f}))
  pure (MkSwarm ws)

||| Whether `feat` appears at the next opportunity: never when `Off`, always
||| when `Always`, else drawn at 1/3 or 2/3 shrinking toward `False`.
public export
swarmKeep : {0 f : Type} -> Finite f => Swarm f -> f -> Gen Bool
swarmKeep sw feat = case weightOf sw feat of
  Off       => pure False
  Always    => pure True
  Third     => map (== FS FZ) (weigh [2, 1])
  TwoThirds => map (== FS FZ) (weigh [1, 2])

activeChoices : {0 f : Type} -> Finite f => Swarm f -> List f -> List (f, Nat)
activeChoices _ [] = []
activeChoices sw (x :: xs) = case weightNat (weightOf sw x) of
  Z   => activeChoices sw xs
  S k => (x, S k) :: activeChoices sw xs

0 nonZeroAdd : (a, b : Nat) -> NonZero a -> NonZero (a + b)
nonZeroAdd Z     _ nz = void (uninhabited nz)
nonZeroAdd (S _) _ _  = ItIsSucc

choosePositive : (x : a) -> (wx : Nat) -> (0 nzx : NonZero wx) -> List (a, Nat) -> Gen a
choosePositive x wx nzx rest =
  let restV = fromList rest
  in map (\i => Builtin.fst (index i ((x, wx) :: restV)))
         (weigh (wx :: map Builtin.snd restV) @{nonZeroAdd wx (sumWeights (map Builtin.snd restV)) nzx})

||| Choose one of `options` in proportion to their active swarm weights.
||| When every option is `Off`, falls back to the head (`options`'s floor) with
||| zero tape decisions — no draw is ever a dead end.
public export
swarmChoice : {0 f : Type} -> Finite f => Swarm f -> Vect (S k) f -> Gen f
swarmChoice sw options = case activeChoices sw (toList options) of
  []               => pure (head options)
  [(only, _)]      => pure only
  ((x, Z) :: _)    => pure x
  ((x, S m) :: rs) => choosePositive x (S m) ItIsSucc rs
