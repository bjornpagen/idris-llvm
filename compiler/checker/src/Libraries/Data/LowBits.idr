-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| How many numbers some bits hold, and the low bits of a number read with
||| the evidence that they are fewer.
|||
||| The count (`capacity`) is computed once per bit: each count doubles the
||| one before it, `2 *` it, which the Prelude's `mult` unfolds to
||| `n + (n + 0)`, the bound `doubled` reads one more bit below. A reading
||| of one more bit is below the count of one more bit by the count's own
||| definition, one step of it. A frozen context reads each entry's number
||| so, once, into the entry's slot (`Idris.Host.Slot`): the address every
||| reader of the entry reads.
module Libraries.Data.LowBits

import Data.Bits
import public Data.Fin
import Data.Fin.Properties
import Data.Nat

%default total

||| How many numbers `d` bits hold: 2^d.
export
capacity : Nat -> Nat
capacity Z = 1
capacity (S d) = 2 * capacity d

||| One more bit holds twice as many, as the sum `doubled` bounds: the one
||| step of the count a proof outside this module takes, the Prelude's
||| `mult` by 2 unfolded.
export
0 capacitySucc : (d : Nat) -> capacity (S d) = capacity d + (capacity d + 0)
capacitySucc d = Refl

||| The count `d` bits hold is 2^d, where a type needs it written out.
export
0 capacityIsPower : (d : Nat) -> capacity d = power 2 d
capacityIsPower Z = Refl
capacityIsPower (S d) = rewrite capacityIsPower d in Refl

-- A bit, as the number it adds.
bitOf : Bool -> Nat
bitOf False = 0
bitOf True = 1

0 bitAtMostOne : (b : Bool) -> LTE (bitOf b) 1
bitAtMostOne False = LTEZero
bitAtMostOne True = reflexive

-- A bit and twice a number below `n` are together below twice `n`.
0 twiceBelow : (b : Bool) -> LT x n -> LT (bitOf b + (x + x)) (n + (n + 0))
twiceBelow b lt =
  rewrite plusZeroRightNeutral n in
  transitive (LTESucc (plusLteMonotoneRight (x + x) (bitOf b) 1 (bitAtMostOne b)))
             (replace {p = \z => LTE (S z) (n + n)} (sym (plusSuccRightSucc x x)) (plusLteMonotone lt lt))

-- Twice a number below `n`, and one more for a set bit: a number below
-- twice `n`, computed on the number itself (`finToNat` and `natToFinLT`
-- are the identity at run time), so that a bit costs one step whatever
-- the number.
doubled : (bit : Bool) -> Fin n -> Fin (n + (n + 0))
doubled bit f = natToFinLT (bitOf bit + (finToNat f + finToNat f)) {prf = twiceBelow bit (elemSmallerThanBound f)}

-- The count some bits hold is never none.
0 capacityPositive : (d : Nat) -> LT 0 (capacity d)
capacityPositive Z = LTESucc LTEZero
capacityPositive (S d) = transitive (capacityPositive d) (lteAddRight (capacity d))

||| The low `d` bits of a non-negative number, a number below the count
||| they hold, read bit by bit, each by a mask and a shift, up to its
||| highest set bit, the bits above it none: an address, a character's
||| halves.
export
lowBits : (d : Nat) -> Integer -> Fin (capacity d)
lowBits Z _ = FZ
lowBits (S d) v = if v == 0 then natToFinLT 0 {prf = capacityPositive (S d)} else doubled (testBit v 0) (lowBits d (shiftR v 1))
