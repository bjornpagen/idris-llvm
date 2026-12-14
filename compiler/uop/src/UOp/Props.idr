-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Intrinsic effects at the instruction boundary. Control progress belongs to the graph.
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
