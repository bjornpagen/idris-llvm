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

||| Unknown callees and unresolved external names provide no evidence of purity.
public export
nodeLocalEffects : TypeEnv -> (String -> Effects) -> UOpNode -> Effects
nodeLocalEffects tenv fnEff nd =
  case nd.instr of
    InstGuard _ _ _    => effCrash
    InstCrash _ _      => effCrash
    InstLoop _         => effDiverge
    InstWait _ _       => effWait
    InstMemoForce _ _  => joinEff effCrash effDiverge
    InstApply          => allEffects
    InstDrop _         => if hasEffectfulDrop tenv nd.ty then effIO else pureEff
    InstCall _ nm      => fnEff nm
    InstTailCall _ nm  => fnEff nm
    InstExtCall sid nm =>
      case resolveBuiltinSym sid nm of
        Just bs => (builtinExtSym bs).effects
        Nothing => allEffects
    _                  => pureEff

||| Join effects across every node in a function graph.
public export
fnBodyEffects : TypeEnv -> (String -> Effects) -> FnGraph -> Effects
fnBodyEffects tenv fnEff fg =
  foldl (\acc, nd => joinEff acc (nodeLocalEffects tenv fnEff nd)) pureEff fg.nodes

lookupFnEff : String -> List (String, Effects) -> Effects
lookupFnEff _ [] = allEffects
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
