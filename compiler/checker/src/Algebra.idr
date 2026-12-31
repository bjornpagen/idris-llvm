-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Algebra

%default total

-- Public, so a reader matches on a quantity rather than asking a chain of
-- tests of it.
public export
data ZeroOneOmega = Rig0 | Rig1 | RigW

%name ZeroOneOmega rig

public export
Eq ZeroOneOmega where
  (==) Rig0 Rig0 = True
  (==) Rig1 Rig1 = True
  (==) RigW RigW = True
  (==) _ _ = False

export
Show ZeroOneOmega where
  show Rig0 = "Rig0"
  show Rig1 = "Rig1"
  show RigW = "RigW"

-- Rig0, then Rig1, then RigW
export
Ord ZeroOneOmega where
  compare x y = if x == y then EQ else if x == Rig0 || y == RigW then LT else GT

export infixl 8 |+|
export infixl 9 |*|

export
(|+|) : ZeroOneOmega -> ZeroOneOmega -> ZeroOneOmega
Rig0 |+| a = a
a |+| Rig0 = a
_ |+| _ = RigW

export
rigMult : ZeroOneOmega -> ZeroOneOmega -> ZeroOneOmega
rigMult Rig0 _ = Rig0
rigMult _ Rig0 = Rig0
rigMult Rig1 a = a
rigMult a Rig1 = a
rigMult _ _ = RigW

export
(|*|) : ZeroOneOmega -> ZeroOneOmega -> ZeroOneOmega
(|*|) = rigMult

||| Erased: neutral for |+|
public export
erased : ZeroOneOmega
erased = Rig0

||| Purely linear: neutral for |*|
public export
linear : ZeroOneOmega
linear = Rig1

||| The greatest quantity
public export
top : ZeroOneOmega
top = RigW

||| A quantity's eliminator
public export
elimSemi : (zero : b) -> (one : b) -> (ZeroOneOmega -> b) -> ZeroOneOmega -> b
elimSemi zero _ _ Rig0 = zero
elimSemi _ one _ Rig1 = one
elimSemi _ _ other RigW = other RigW

export
isErased : ZeroOneOmega -> Bool
isErased Rig0 = True
isErased _ = False

export
isLinear : ZeroOneOmega -> Bool
isLinear Rig1 = True
isLinear _ = False

export
branchVal : Lazy b -> Lazy b -> ZeroOneOmega -> b
branchVal yes _ RigW = yes
branchVal _ no _ = no

public export
RigCount : Type
RigCount = ZeroOneOmega

export
showCount : RigCount -> String
showCount = elimSemi "0 " "1 " (const "")
