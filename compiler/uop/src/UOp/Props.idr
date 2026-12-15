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

||| Unknown callees and Rust imports provide no evidence of purity.
public export
localEffects : Instruction -> Effects
localEffects ins =
  case ins of
    InstAlloc AllocBuilder => pureEff
    InstAlloc AllocIORef   => pureEff
    InstAlloc _        => effCrash
    InstArrayIndex     => effCrash
    InstArrayBuild _ _ => effCrash
    InstGuard _ _ _    => effCrash
    InstCrash _ _      => effCrash
    InstMemoForce _    => allEffects
    InstApply          => allEffects
    -- Release changes ownership even when no value is returned.
    InstDrop _         => allEffects
    InstCall _         => allEffects
    InstTailCall _     => allEffects
    InstExtCall (BuiltinCall bs) => (builtinExtSym bs).effects
    InstExtCall (RustCall _) => allEffects
    _                  => pureEff
