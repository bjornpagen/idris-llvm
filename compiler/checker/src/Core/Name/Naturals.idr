-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| The Prelude's `Nat` as the evaluator holds a closed natural, by its
||| count, and the functions on it the evaluator computes on counts: each
||| known by its name, as Idris's backends and this compiler's registry
||| know them, and each a fact of the pinned Prelude and base, so every name
||| and tag here is a constant, read into the context's names once, where
||| a function's flag is set.
module Core.Name.Naturals

import Core.Name
import Core.Name.Namespace
import Hash.KT128
import Hash.KT128.Raw
import Typecomb.Core.Cursor

%default total

||| A function on the Prelude's `Nat` that the evaluator computes on the
||| counts of closed naturals, as Idris's backends compute it on their
||| integers, instead of by its unary recursion, which takes as many steps
||| as the count. Its body stays its meaning: where an operand is no closed
||| natural, the evaluator runs the body.
public export
data NaturalOperation
  = ||| `integerToNat` (and `prim__integerToNat`, which means the same): the
    ||| natural of an `Integer`, 0 for one below 0.
    OfInteger
  | ||| `natToInteger`: the `Integer` of a natural.
    ToInteger
  | ||| `plus`.
    Plus
  | ||| `mult`.
    Mult
  | ||| `minus`: the difference, 0 where the second is the larger.
    Minus
  | ||| base's `power`: the first raised to the second.
    Power
  | ||| `equalNat`, a `Bool`.
    Equal
  | ||| `compareNat`, an `Ordering`.
    Compare
  | ||| base's `lte`, a `Bool`.
    AtMost
  | ||| base's `gte`, a `Bool`.
    AtLeast
  | ||| base's `lt`, a `Bool`.
    Below
  | ||| base's `gt`, a `Bool`.
    Above
  | ||| base's `divNatNZ`: the quotient by a divisor its erased third
    ||| argument proves nonzero.
    Quotient
  | ||| base's `modNatNZ`: the remainder, as `Quotient`.
    Remainder

export
Eq NaturalOperation where
  OfInteger == OfInteger = True
  ToInteger == ToInteger = True
  Plus == Plus = True
  Mult == Mult = True
  Minus == Minus = True
  Power == Power = True
  Equal == Equal = True
  Compare == Compare = True
  AtMost == AtMost = True
  AtLeast == AtLeast = True
  Below == Below = True
  Above == Above = True
  Quotient == Quotient = True
  Remainder == Remainder = True
  _ == _ = False

export
Show NaturalOperation where
  show OfInteger = "integerToNat"
  show ToInteger = "natToInteger"
  show Plus = "plus"
  show Mult = "mult"
  show Minus = "minus"
  show Power = "power"
  show Equal = "equalNat"
  show Compare = "compareNat"
  show AtMost = "lte"
  show AtLeast = "gte"
  show Below = "lt"
  show Above = "gt"
  show Quotient = "divNatNZ"
  show Remainder = "modNatNZ"

||| What an operation's value is: a natural, a truth value, an ordering,
||| or an `Integer`.
public export
data NaturalValued = ValuedNatural | ValuedTruth | ValuedOrdering | ValuedInteger

||| What an operation's value is.
public export
operationValued : NaturalOperation -> NaturalValued
operationValued OfInteger = ValuedNatural
operationValued ToInteger = ValuedInteger
operationValued Plus = ValuedNatural
operationValued Mult = ValuedNatural
operationValued Minus = ValuedNatural
operationValued Power = ValuedNatural
operationValued Equal = ValuedTruth
operationValued Compare = ValuedOrdering
operationValued AtMost = ValuedTruth
operationValued AtLeast = ValuedTruth
operationValued Below = ValuedTruth
operationValued Above = ValuedTruth
operationValued Quotient = ValuedNatural
operationValued Remainder = ValuedNatural

||| What an operation reads of each operand: an `Integer` constant, which
||| `OfInteger` makes the natural of, or a closed natural, which every other
||| operation computes on.
public export
data OperandKind = IntegerOperand | NaturalOperand

||| What an operation reads of each operand.
public export
operandKind : NaturalOperation -> OperandKind
operandKind OfInteger = IntegerOperand
operandKind ToInteger = NaturalOperand
operandKind Plus = NaturalOperand
operandKind Mult = NaturalOperand
operandKind Minus = NaturalOperand
operandKind Power = NaturalOperand
operandKind Equal = NaturalOperand
operandKind Compare = NaturalOperand
operandKind AtMost = NaturalOperand
operandKind AtLeast = NaturalOperand
operandKind Below = NaturalOperand
operandKind Above = NaturalOperand
operandKind Quotient = NaturalOperand
operandKind Remainder = NaturalOperand

||| The Prelude's constructors a value of each kind is built of, each named
||| as the context names it, the way a definition's terms name it: a
||| natural's `Z` and `S`, a truth value's `False` and `True`, an
||| ordering's `LT`, `EQ` and `GT`. An `Integer` is built of none. An
||| operation's flag carries those of its value (`NaturalPrimitive`), so
||| that a value the evaluator computes names its constructors as every
||| other value does.
public export
data ValueConstructors : NaturalValued -> Type where
  NaturalOf : (zero, succ : Name) -> ValueConstructors ValuedNatural
  TruthOf : (false, true : Name) -> ValueConstructors ValuedTruth
  OrderingOf : (lt, eq, gt : Name) -> ValueConstructors ValuedOrdering
  IntegerOf : ValueConstructors ValuedInteger

||| Each name of a value's constructors, renamed in an effect given by its
||| `pure` and its application, in the order the constructors are tagged:
||| the checker's `Core` has both but no `Applicative` implementation.
public export
traverseConstructors : {0 f : Type -> Type} -> (pure : forall a. a -> f a) -> (ap : forall a, b. f (a -> b) -> f a -> f b) ->
                       (Name -> f Name) -> ValueConstructors v -> f (ValueConstructors v)
traverseConstructors pure ap rename (NaturalOf zero succ) = ap (ap (pure NaturalOf) (rename zero)) (rename succ)
traverseConstructors pure ap rename (TruthOf false true) = ap (ap (pure TruthOf) (rename false)) (rename true)
traverseConstructors pure ap rename (OrderingOf lt eq gt) = ap (ap (ap (pure OrderingOf) (rename lt)) (rename eq)) (rename gt)
traverseConstructors pure ap rename IntegerOf = pure IntegerOf

||| Whether two values' constructors are the same.
export
sameConstructors : ValueConstructors v -> ValueConstructors w -> Bool
sameConstructors (NaturalOf z s) (NaturalOf z' s') = z == z' && s == s'
sameConstructors (TruthOf f t) (TruthOf f' t') = f == f' && t == t'
sameConstructors (OrderingOf l e g) (OrderingOf l' e' g') = l == l' && e == e' && g == g'
sameConstructors IntegerOf IntegerOf = True
sameConstructors _ _ = False

||| An operation on naturals and the constructors its value is built of.
public export
Operating : Type
Operating = (op : NaturalOperation ** ValueConstructors (operationValued op))

||| The constructors a closed natural held as its count is read and built
||| by: the function that made it, which makes the natural of an
||| `Integer`, and the Prelude's `Z` and `S`, as that function's flag
||| names them (`NaturalOf`).
public export
record NaturalMaker where
  constructor MkNaturalMaker
  maker : Name
  zero : Name
  succ : Name

||| The tags a natural's zero and successor are declared at, as the
||| Prelude's `Z` and `S` are, the zero taking no argument and the successor
||| one: what a reader presenting a count a constructor at a time builds.
public export
zeroTag : Int
zeroTag = 0

public export
succTag : Int
succTag = 1

||| How many arguments an operation reads: the first ones it is applied to.
public export
operands : NaturalOperation -> Nat
operands OfInteger = 1
operands ToInteger = 1
operands _ = 2

||| How many arguments an operation is applied to: its operands and, for a
||| division, the erased proof after them, which it never reads.
public export
applied : NaturalOperation -> Nat
applied Quotient = 3
applied Remainder = 3
applied op = operands op

||| `Data.Nat`, where base defines the operations the Prelude does not.
dataNatNS : Namespace
dataNatNS = nsOf [known KData, known KNat]

||| `Prelude.EqOrd`, where the Prelude defines `Ordering`.
eqOrdNS : Namespace
eqOrdNS = nsOf [known KPrelude, known KEqOrd]

-- Only the staged library sources implement these operations. A change to
-- either source requires reviewing the equations before renewing its pin.
export
data NaturalProvider = Pinned Namespace

export
naturalProvider : Namespace -> SourceBuf -> IO (Maybe NaturalProvider)
naturalProvider ns src =
  if ns == typesNS then check "7470f5b6b911b6a2572af3851dc4c6d2f0d90346c367fe73e182f8fd486607b7"
  else if ns == dataNatNS then check "86ab1ef37afb30fdb71090ef88d10aac88d6d94ff3b9627602f1024de4c7f475"
  else pure Nothing
  where
    check : String -> IO (Maybe NaturalProvider)
    check expected = do
      Just bytes <- slice (sourceBuffer src) 0 (sourceLen src)
        | Nothing => pure Nothing
      actual <- toHex <$> hashRawSlices [bytes]
      pure (if actual == expected then Just (Pinned ns) else Nothing)

export
naturalOperationNamed : Name -> Maybe NaturalOperation
naturalOperationNamed (NS ns n) = case knownRoot n of
  Just KintegerToNat => under typesNS OfInteger
  Just Kprim__integerToNat => under typesNS OfInteger
  Just KnatToInteger => under typesNS ToInteger
  Just Kplus => under typesNS Plus
  Just Kmult => under typesNS Mult
  Just Kminus => under typesNS Minus
  Just Kpower => under dataNatNS Power
  Just KequalNat => under typesNS Equal
  Just KcompareNat => under typesNS Compare
  Just Klte => under dataNatNS AtMost
  Just Kgte => under dataNatNS AtLeast
  Just Klt => under dataNatNS Below
  Just Kgt => under dataNatNS Above
  Just KdivNatNZ => under dataNatNS Quotient
  Just KmodNatNZ => under dataNatNS Remainder
  _ => Nothing
  where
    under : Namespace -> NaturalOperation -> Maybe NaturalOperation
    under home op = if ns == home then Just op else Nothing
naturalOperationNamed _ = Nothing

export
providedOperation : Maybe NaturalProvider -> Name -> Maybe NaturalOperation
providedOperation (Just (Pinned owner)) n@(NS ns _) =
  if ns == owner then naturalOperationNamed n else Nothing
providedOperation _ _ = Nothing

||| The constructors of each kind of value by their full names, as the
||| Prelude defines them, each tagged in the order written: what the
||| context names an operation's constructors by is read from these once,
||| where its flag is set.
export
writtenConstructors : (v : NaturalValued) -> ValueConstructors v
writtenConstructors ValuedNatural = NaturalOf (NS typesNS (knownUN KZ)) (NS typesNS (knownUN KS))
writtenConstructors ValuedTruth = TruthOf (NS basicsNS (knownUN KFalse)) (NS basicsNS (knownUN KTrue))
writtenConstructors ValuedOrdering = OrderingOf (NS eqOrdNS (knownUN KLT)) (NS eqOrdNS (knownUN KEQ)) (NS eqOrdNS (knownUN KGT))
writtenConstructors ValuedInteger = IntegerOf
