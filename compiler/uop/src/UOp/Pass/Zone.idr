-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Miné Difference-Bound Matrix (DBM) zone abstract domain over exact
||| mathematical integers (`Integer` + `BInf` — zero overflow or sentinel
||| collisions), backed by `SortedMap`/`SortedSet` for O(log N) queries and
||| updates, with guard redundancy checks and boolean branch refinement.
module UOp.Pass.Zone

import Data.List
import Data.SortedMap
import Data.SortedSet
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

-- Exact extended-integer bounds (overflow & magic sentinel collision unrepresentable)

public export
data Bound = BFin Integer | BInf

public export
Eq Bound where
  BInf   == BInf   = True
  BFin a == BFin b = a == b
  _      == _      = False

public export
Show Bound where
  show BInf     = "+inf"
  show (BFin x) = show x

public export
addBound : Bound -> Bound -> Bound
addBound BInf     _        = BInf
addBound _        BInf     = BInf
addBound (BFin a) (BFin b) = BFin (a + b)

public export
minBound : Bound -> Bound -> Bound
minBound BInf     b        = b
minBound a        BInf     = a
minBound (BFin a) (BFin b) = if a <= b then BFin a else BFin b

public export
leBound : Bound -> Bound -> Bool
leBound _        BInf     = True
leBound BInf     (BFin _) = False
leBound (BFin a) (BFin b) = a <= b

public export
leConstBound : Bound -> Integer -> Bool
leConstBound BInf     _ = False
leConstBound (BFin a) c = a <= c

public export
addBoundInfL : (b : Bound) -> addBound BInf b = BInf
addBoundInfL _ = Refl

public export
addBoundInfR : (b : Bound) -> addBound b BInf = BInf
addBoundInfR BInf     = Refl
addBoundInfR (BFin _) = Refl

public export
minBoundInfL : (b : Bound) -> minBound BInf b = b
minBoundInfL _ = Refl

public export
minBoundInfR : (b : Bound) -> minBound b BInf = b
minBoundInfR BInf     = Refl
minBoundInfR (BFin _) = Refl

-- Sparse Difference-Bound Matrix (variable 0 represents the constant 0)

public export
maxZoneVars : Nat
maxZoneVars = 48

-- Packed matrix key: i, j < maxZoneVars (48) < 64, so `i * 64 + j` is injective.
edgeKey : Nat -> Nat -> Nat
edgeKey i j = i * 64 + j

public export
record ZoneState where
  constructor MkZoneState
  dim        : Nat
  slots      : SortedMap UOpId Nat
  edges      : SortedMap Nat Integer
  nonZero    : SortedSet UOpId
  infeasible : Bool

public export
emptyZone : ZoneState
emptyZone = MkZoneState 1 empty empty empty False

public export
zoneLookup : ZoneState -> UOpId -> Maybe Nat
zoneLookup z u = lookup u z.slots

public export
zoneAt : ZoneState -> Nat -> Nat -> Bound
zoneAt z i j =
  case lookup (edgeKey i j) z.edges of
    Just c  => BFin c
    Nothing => if i == j then BFin 0 else BInf

tightenEdge : Nat -> Nat -> Integer -> SortedMap Nat Integer -> SortedMap Nat Integer
tightenEdge i j c es =
  let k = edgeKey i j
  in case lookup k es of
       Just old => if c < old then insert k c es else es
       Nothing  => insert k c es

public export
zoneIntern : UOpId -> ZoneState -> (Maybe Nat, ZoneState)
zoneIntern u z =
  case lookup u z.slots of
    Just idx => (Just idx, z)
    Nothing  =>
      if z.dim >= maxZoneVars then (Nothing, z)
      else
        let idx = z.dim
        in (Just idx, { dim := S idx, slots := insert u idx z.slots } z)

||| Assert difference constraint `v_u - v_v <= c` and restore incremental
||| Floyd-Warshall closure over finite incident edges (`inU x outV`).
public export
addDiff : Nat -> Nat -> Integer -> ZoneState -> ZoneState
addDiff u v c z =
  if z.infeasible || leBound (zoneAt z u v) (BFin c) then z
  else
    let es0  = tightenEdge u v c z.edges
        inU  = (u, 0) :: collectIn z.dim u es0
        outV = (v, 0) :: collectOut z.dim v es0
        (bad, es1) = closePairs inU outV es0
    in { edges := es1, infeasible := bad } z
  where
    collectIn : Nat -> Nat -> SortedMap Nat Integer -> List (Nat, Integer)
    collectIn Z _ _ = []
    collectIn (S i) target es =
      let rest = collectIn i target es
      in if i == target then rest
         else case lookup (edgeKey i target) es of
                Just w  => (i, w) :: rest
                Nothing => rest

    collectOut : Nat -> Nat -> SortedMap Nat Integer -> List (Nat, Integer)
    collectOut Z _ _ = []
    collectOut (S j) src es =
      let rest = collectOut j src es
      in if j == src then rest
         else case lookup (edgeKey src j) es of
                Just w  => (j, w) :: rest
                Nothing => rest

    closeOne : Nat -> Integer -> List (Nat, Integer) -> SortedMap Nat Integer ->
               (Bool, SortedMap Nat Integer)
    closeOne _ _ [] es = (False, es)
    closeOne i a ((j, b) :: rest) es =
      let cand = a + c + b
      in if i == j && cand < 0
           then (True, es)
           else
             let es' = if i == j then es else tightenEdge i j cand es
             in closeOne i a rest es'

    closePairs : List (Nat, Integer) -> List (Nat, Integer) -> SortedMap Nat Integer ->
                 (Bool, SortedMap Nat Integer)
    closePairs [] _ es = (False, es)
    closePairs ((i, a) :: rest) outs es =
      case closeOne i a outs es of
        (True, es1)  => (True, es1)
        (False, es1) => closePairs rest outs es1

public export
addNonZero : UOpId -> ZoneState -> ZoneState
addNonZero x z =
  if contains x z.nonZero then z else { nonZero := insert x z.nonZero } z

public export
addLeConst : UOpId -> Integer -> ZoneState -> ZoneState
addLeConst x hi z =
  case zoneIntern x z of
    (Nothing, z1) => z1
    (Just ix, z1) => addDiff ix 0 hi z1

public export
addGeConst : UOpId -> Integer -> ZoneState -> ZoneState
addGeConst x lo z =
  case zoneIntern x z of
    (Nothing, z1) => z1
    (Just ix, z1) => addDiff 0 ix (negate lo) z1

public export
addEqConst : UOpId -> Integer -> ZoneState -> ZoneState
addEqConst x c z =
  let z1 = addGeConst x c (addLeConst x c z)
  in if c /= 0 then addNonZero x z1 else z1

public export
addVarDiff : UOpId -> UOpId -> Integer -> ZoneState -> ZoneState
addVarDiff x y c z =
  case zoneIntern x z of
    (Nothing, z1) => z1
    (Just ix, z1) =>
      case zoneIntern y z1 of
        (Nothing, z2) => z2
        (Just iy, z2) => addDiff ix iy c z2

public export
addAlias : UOpId -> UOpId -> ZoneState -> ZoneState
addAlias x y z =
  let z1 = addVarDiff y x 0 (addVarDiff x y 0 z)
      z2 = if contains y z1.nonZero then addNonZero x z1 else z1
  in if contains x z2.nonZero then addNonZero y z2 else z2

-- Entailment queries (exact mirrors of core/Opt/Zone.cpp)

public export
impliesNonZero : ZoneState -> UOpId -> Bool
impliesNonZero z x =
  if z.infeasible then False
  else if contains x z.nonZero then True
  else case zoneLookup z x of
    Nothing => False
    Just ix => leConstBound (zoneAt z ix 0) (-1) || leConstBound (zoneAt z 0 ix) (-1)

public export
impliesInBounds : ZoneState -> UOpId -> UOpId -> Bool
impliesInBounds z idx len =
  if z.infeasible then False
  else case (zoneLookup z idx, zoneLookup z len) of
    (Just ii, Just il) =>
      leConstBound (zoneAt z 0 ii) 0 && leConstBound (zoneAt z ii il) (-1)
    _ => False

public export
impliesFitsByte : ZoneState -> UOpId -> Bool
impliesFitsByte z x =
  if z.infeasible then False
  else case zoneLookup z x of
    Nothing => False
    Just ix => leConstBound (zoneAt z 0 ix) 0 && leConstBound (zoneAt z ix 0) 255

public export
impliesInRange : ZoneState -> UOpId -> UOpId -> UOpId -> Bool
impliesInRange z off cnt sz =
  if z.infeasible then False
  else case (zoneLookup z off, zoneLookup z cnt, zoneLookup z sz) of
    (Just io, Just ic, Just is) =>
      if not (leConstBound (zoneAt z 0 io) 0)
         || not (leConstBound (zoneAt z 0 ic) 0)
         || not (leConstBound (zoneAt z io is) 0)
        then False
      else if leConstBound (zoneAt z ic 0) 0
              || (leConstBound (zoneAt z io 0) 0 && leConstBound (zoneAt z ic is) 0)
        then True
      else case (zoneAt z io is, zoneAt z ic 0) of
        (BFin d, BFin ch) =>
          if d + ch <= 0 then True
          else case (zoneAt z io 0, zoneAt z 0 is) of
            (BFin oh, BFin sln) => oh + ch <= negate sln
            _ => False
        _ =>
          case (zoneAt z io 0, zoneAt z ic 0, zoneAt z 0 is) of
            (BFin oh, BFin ch, BFin sln) => oh + ch <= negate sln
            _ => False
    _ => False

-- Machine-checked soundness: infeasible zones never license dropping guards

public export
infeasibleImpliesNoNonZero : (z : ZoneState) -> z.infeasible = True -> (x : UOpId) ->
                             impliesNonZero z x = False
infeasibleImpliesNoNonZero (MkZoneState _ _ _ _ True) Refl _ = Refl

public export
infeasibleImpliesNoInBounds : (z : ZoneState) -> z.infeasible = True -> (i, l : UOpId) ->
                              impliesInBounds z i l = False
infeasibleImpliesNoInBounds (MkZoneState _ _ _ _ True) Refl _ _ = Refl

public export
infeasibleImpliesNoFitsByte : (z : ZoneState) -> z.infeasible = True -> (x : UOpId) ->
                              impliesFitsByte z x = False
infeasibleImpliesNoFitsByte (MkZoneState _ _ _ _ True) Refl _ = Refl

public export
infeasibleImpliesNoInRange : (z : ZoneState) -> z.infeasible = True -> (o, c, s : UOpId) ->
                             impliesInRange z o c s = False
infeasibleImpliesNoInRange (MkZoneState _ _ _ _ True) Refl _ _ _ = Refl

-- Scalar fact extraction, guard checking/recording, and boolean branch refinement

getConstWith : (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> UOpId -> Maybe ConstVal
getConstWith getNd resolve u =
  case getNd (resolve u) of
    Just nd =>
      case (nd.op, nd.arg) of
        (OpConst, ArgConst cv) => Just cv
        _ => Nothing
    Nothing => Nothing

getSignedConstWith : (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> UOpId -> Maybe Integer
getSignedConstWith getNd resolve u =
  case getConstWith getNd resolve u of
    Just (CBits w _ raw) => Just (toSigned w raw)
    _ => Nothing

public export
recordScalarFactsWith : (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> UOpId -> ZoneState -> ZoneState
recordScalarFactsWith getNd resolve u z =
  case getNd u of
    Nothing => z
    Just nd =>
      case (nd.op, nd.arg, nd.src) of
        (OpConst, ArgConst (CBits w Signed raw), _) =>
          addEqConst u (toSigned w raw) z
        (OpConst, ArgConst (CBits w Unsigned raw), _) =>
          addEqConst u (maskBits w raw) z
        (OpConst, ArgConst (CBool b), _) =>
          addEqConst u (if b then 1 else 0) z
        (OpConst, ArgConst (CChar c), _) =>
          addEqConst u (cast (ord c)) z
        (OpCast, ArgCast CastZExt, [s0Raw]) =>
          let s0 = resolve s0Raw
          in case getNd s0 of
               Just sn =>
                 case sn.ty of
                   TInt w _ =>
                     if widthBits w <= 32
                       then addLeConst u (widthMod w - 1) (addGeConst u 0 z)
                       else z
                   _ => z
               Nothing => z
        _ => z

public export
recordScalarFacts : FnGraph -> (UOpId -> UOpId) -> UOpId -> ZoneState -> ZoneState
recordScalarFacts fg = recordScalarFactsWith (\u => lookupNode u fg.nodes)

public export
checkGuardRedundantWith : (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> UOpNode -> ZoneState -> Bool
checkGuardRedundantWith getNd resolve nd z =
  case (nd.arg, nd.src) of
    (ArgGuard GuardNonZero _ _, [x]) =>
      (case getConstWith getNd resolve x of
         Just (CBits w _ raw) => maskBits w raw /= 0
         _ => False)
      || impliesNonZero z x
    (ArgGuard GuardInBounds _ _, [i, len]) =>
      (case (getSignedConstWith getNd resolve i, getSignedConstWith getNd resolve len) of
         (Just si, Just sl) => si >= 0 && si < sl
         _ => False)
      || impliesInBounds z i len
    (ArgGuard GuardInRange _ _, [off, cnt, sz]) =>
      (case (getSignedConstWith getNd resolve off, getSignedConstWith getNd resolve cnt, getSignedConstWith getNd resolve sz) of
         (Just so, Just sc, Just ss) => so >= 0 && sc >= 0 && so <= ss && sc <= ss - so
         _ => False)
      || impliesInRange z off cnt sz
    (ArgGuard GuardFitsByte _ _, [x]) =>
      (case getSignedConstWith getNd resolve x of
         Just sx => sx >= 0 && sx < 256
         _ => False)
      || impliesFitsByte z x
    (ArgGuard GuardFinite _ _, [x]) =>
      case getConstWith getNd resolve x of
        Just (CF64 bits) => isFiniteF64Bits bits
        _ => False
    (ArgGuard GuardNonEmpty _ _, [x]) =>
      case getConstWith getNd resolve x of
        Just (CStr s) => s /= ""
        _ => False
    _ => False

public export
checkGuardRedundant : FnGraph -> (UOpId -> UOpId) -> UOpNode -> ZoneState -> Bool
checkGuardRedundant fg = checkGuardRedundantWith (\u => lookupNode u fg.nodes)

public export
recordGuardFacts : UOpNode -> ZoneState -> ZoneState
recordGuardFacts nd z =
  case (nd.arg, nd.src) of
    (ArgGuard GuardNonZero _ _, [x]) =>
      addAlias nd.nodeId x (addNonZero x z)
    (ArgGuard GuardInBounds _ _, [i, len]) =>
      addAlias nd.nodeId i (addVarDiff i len (-1) (addGeConst i 0 z))
    (ArgGuard GuardInRange _ _, [off, cnt, sz]) =>
      addAlias nd.nodeId off
        (addVarDiff cnt sz 0 (addVarDiff off sz 0 (addGeConst cnt 0 (addGeConst off 0 z))))
    (ArgGuard GuardFitsByte _ _, [x]) =>
      addAlias nd.nodeId x (addLeConst x 255 (addGeConst x 0 z))
    _ => z

public export
refineBoolWith : Nat -> (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> UOpId -> Bool -> ZoneState -> ZoneState
refineBoolWith fuel getNd resolve startScrut startVal z0 = go fuel startScrut startVal z0
  where
    isZeroConst : UOpId -> Bool
    isZeroConst u =
      case getConstWith getNd resolve u of
        Just (CBits w _ raw) => maskBits w raw == 0
        _ => False

    go : Nat -> UOpId -> Bool -> ZoneState -> ZoneState
    go Z _ _ z = z
    go (S k) scrut val z =
      case getNd scrut of
        Nothing => z
        Just sn =>
          case (sn.op, sn.arg, sn.src) of
            (OpAlu, ArgAlu AluNot, [inner]) => go k (resolve inner) (not val) z
            (OpAlu, ArgAlu aop, [aRaw, bRaw]) =>
              let a = resolve aRaw
                  b = resolve bRaw
              in case (getNd a, getNd b) of
                (Just an, Just bn) =>
                  let bothS = case an.ty of
                                TInt _ Signed => bn.ty == an.ty
                                _ => False
                  in case aop of
                    AluSLt => if bothS then (if val then addVarDiff a b (-1) z else addVarDiff b a 0 z) else z
                    AluSLe => if bothS then (if val then addVarDiff a b 0 z else addVarDiff b a (-1) z) else z
                    AluULt =>
                      if val && bothS then
                        let bNonNeg = (case zoneLookup z b of
                                         Just ib => leConstBound (zoneAt z 0 ib) 0
                                         Nothing => False)
                                   || (case getSignedConstWith getNd resolve b of
                                         Just sb => sb >= 0
                                         Nothing => False)
                        in if bNonNeg then addVarDiff a b (-1) (addGeConst a 0 z) else z
                      else z
                    AluEq =>
                      if val then addAlias a b z
                      else
                        let z1 = if isZeroConst b then addNonZero a z else z
                        in if isZeroConst a then addNonZero b z1 else z1
                    AluNe =>
                      if not val then addAlias a b z
                      else
                        let z1 = if isZeroConst b then addNonZero a z else z
                        in if isZeroConst a then addNonZero b z1 else z1
                    _ => z
                _ => z
            _ => z

public export
refineBool : FnGraph -> (UOpId -> UOpId) -> UOpId -> Bool -> ZoneState -> ZoneState
refineBool fg = refineBoolWith (length fg.nodes) (\u => lookupNode u fg.nodes)
