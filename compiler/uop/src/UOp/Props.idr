-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure structural IR properties and fuel-free Knaster-Tarski interprocedural
||| call-graph effect fixpoint.
module UOp.Props

import Data.List
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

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
    OpMma         => pureEff
    OpArrayUpdate => pureEff
    OpShuffle     => pureEff
    OpAsyncCopy   => pureEff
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
