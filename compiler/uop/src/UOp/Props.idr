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

%default total

||| Unknown callees and unresolved external names provide no evidence of purity.
public export
nodeLocalEffects : UOpNode -> Effects
nodeLocalEffects nd =
  case nd.instr of
    InstAlloc AllocBuilder => pureEff
    InstAlloc AllocIORef   => pureEff
    InstAlloc _        => effCrash
    InstArrayIndex     => effCrash
    InstArrayBuild _ _ => effCrash
    InstGuard _ _ _    => effCrash
    InstCrash _ _      => effCrash
    InstMemoForce _    => allEffects
    InstApply          => allEffects
    -- Drop returns unit. Without its operand, the release cannot be
    -- distinguished from an effectful foreign destructor.
    InstDrop _         => allEffects
    InstCall _         => allEffects
    InstTailCall _     => allEffects
    InstExtCall sid nm =>
      case resolveBuiltinSym sid nm of
        Just bs => (builtinExtSym bs).effects
        Nothing => allEffects
    _                  => pureEff
