-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure structural IR properties, flow-insensitive intervals, reverse use-def
||| lists, and fuel-free Knaster-Tarski interprocedural call-graph effect fixpoint.
module UOp.Props

import Data.List
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

||| Flow-insensitive closed integer interval `[lo, hi]` for scalar bounds.
public export
record IntInterval where
  constructor MkInterval
  lo : Integer
  hi : Integer

public export
Eq IntInterval where
  a == b = a.lo == b.lo && a.hi == b.hi

public export
joinInterval : IntInterval -> IntInterval -> IntInterval
joinInterval a b = MkInterval (min a.lo b.lo) (max a.hi b.hi)

public export
singletonInterval : Integer -> IntInterval
singletonInterval x = MkInterval x x

public export
widthInterval : Width -> Signedness -> IntInterval
widthInterval w Unsigned = MkInterval 0 (widthMod w - 1)
widthInterval w Signed   = MkInterval (negate (widthSignBit w)) (widthSignBit w - 1)

public export
intervalNonZero : IntInterval -> Bool
intervalNonZero iv = iv.hi < 0 || iv.lo > 0

public export
intervalFitsByte : IntInterval -> Bool
intervalFitsByte iv = iv.lo >= 0 && iv.hi < 256

||| Exact local 5-bit effect row of a single UOp node given a callee effect table.
public export
nodeLocalEffects : TypeEnv -> (String -> Effects) -> UOpNode -> Effects
nodeLocalEffects tenv fnEff nd =
  case nd.op of
    OpConst       => pureEff
    OpParam       => pureEff
    OpAlu         => pureEff
    OpCast        => pureEff
    OpWhere       => pureEff
    OpField       => pureEff
    OpTag         => pureEff
    OpArrayIndex  => pureEff
    OpArrayView   => pureEff
    OpJoin        => pureEff
    OpJump        => pureEff
    OpSwitch      => pureEff
    OpReturn      => pureEff
    OpCon         => pureEff
    OpLambda      => pureEff
    OpMemoDelay   => pureEff
    OpArrayBuild  => pureEff
    OpRange       => pureEff
    OpReduce      => pureEff
    OpBarrier     => pureEff
    OpAlloc       => pureEff
    OpLoad        => pureEff
    OpStore       => pureEff
    OpExchange    => pureEff
    OpSwap        => pureEff
    OpArrayUpdate => pureEff
    OpStrConcat   => pureEff
    OpStrWrite    => pureEff
    OpDup         => pureEff
    OpIsUnique    => pureEff
    OpReset       => pureEff
    OpReuse       => pureEff
    OpHole        => pureEff
    OpFrameOp     => pureEff
    OpUnreachable => pureEff
    OpGuard       => effCrash
    OpCrash       => effCrash
    OpLoop        => effDiverge
    OpWait        => effWait
    OpMemoForce   => joinEff effCrash effDiverge
    OpApply       => joinEff effIO (joinEff effCrash effDiverge)
    OpDrop        => if hasEffectfulDrop tenv nd.ty then effIO else pureEff
    OpCall        =>
      case nd.arg of
        ArgCall _ nm => fnEff nm
        _            => effIO
    OpTailCall    =>
      case nd.arg of
        ArgCall _ nm => fnEff nm
        _            => effIO
    OpExtCall     =>
      case nd.arg of
        ArgExtSym sid _ =>
          case lookupExtSym sid coreExtSyms of
            Just sym => sym.effects
            Nothing  => MkEffects True True True True True
        _ => MkEffects True True True True True

||| Join effects across every node in a function graph.
public export
fnBodyEffects : TypeEnv -> (String -> Effects) -> FnGraph -> Effects
fnBodyEffects tenv fnEff fg =
  foldl (\acc, nd => joinEff acc (nodeLocalEffects tenv fnEff nd)) pureEff fg.nodes

lookupFnEff : String -> List (String, Effects) -> Effects
lookupFnEff _ [] = pureEff
lookupFnEff nm ((k, e) :: rest) = if nm == k then e else lookupFnEff nm rest

iterateEff : Nat -> (List (String, Effects) -> List (String, Effects)) ->
             List (String, Effects) -> List (String, Effects)
iterateEff Z     _ vals = vals
iterateEff (S k) step vals = iterateEff k step (step vals)

||| Fuel-free exact Knaster-Tarski interprocedural call-graph effect fixpoint.
||| Each function has 5 boolean effect bits, so the product lattice height across
||| `N` functions is at most `5 * N` monotone steps.
public export
computeFnEffects : TypeEnv -> List FnGraph -> List (String, Effects)
computeFnEffects tenv fns =
  let init = map (\fg => (fg.fnName, pureEff)) fns
      step : List (String, Effects) -> List (String, Effects)
      step cur = map (\fg => (fg.fnName, fnBodyEffects tenv (\nm => lookupFnEff nm cur) fg)) fns
      steps = 5 * length fns
  in iterateEff (S steps) step init

||| Compute reverse use lists `(defId, [userIds...])` for every node in a function.
public export
computeUses : FnGraph -> List (UOpId, List UOpId)
computeUses fg =
  map (\nd => (nd.nodeId, map (.nodeId) (filter (\u => elem nd.nodeId u.src) fg.nodes))) fg.nodes

||| Number of uses of node `u` in `fg`.
public export
useCount : FnGraph -> UOpId -> Nat
useCount fg u = length (filter (\nd => elem u nd.src) fg.nodes)
