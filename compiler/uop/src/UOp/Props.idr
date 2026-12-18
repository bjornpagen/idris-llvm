-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Intrinsic effects at the instruction boundary. Control progress belongs to the graph.
module UOp.Props

import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op

%default total

||| Allocation kinds that take a signed extent or manage CAF storage may fail.
public export
allocEffects : AllocKind -> Effects
allocEffects AllocBuilder       = pureEff
allocEffects AllocIORef         = pureEff
allocEffects AllocHeapUncounted = effCrash
allocEffects AllocHeapObject    = effCrash
allocEffects AllocBuffer        = effCrash
allocEffects AllocArena         = effCrash
allocEffects AllocLocal         = effCrash
allocEffects AllocShared        = effCrash
allocEffects AllocPeer          = effCrash
allocEffects AllocCaf           = effCrash

||| Exhaustive intrinsic effects across all 38 instructions.
||| Unknown callees and Rust imports provide no evidence of purity.
public export
localEffects : Instruction -> Effects
localEffects ins =
  case ins of
    -- Group 1: Values & Pure Scalar (4)
    InstConst _                  => pureEff
    InstAlu op                   => if aluRequiresNonZero op then effCrash else pureEff
    InstCast op                  => if castNeedsFinite op then effCrash else pureEff
    InstWhere                    => pureEff
    -- Group 2: Structured Regions, Control & Guards (7)
    InstJump _                   => pureEff
    InstSwitch _ _               => pureEff
    InstReturn                   => pureEff
    InstCall _                   => allEffects
    InstTailCall _               => allEffects
    InstGuard _ _ _              => effCrash
    InstCrash _ _                => effCrash
    -- Group 3: ADTs, Closures & Suspensions (7)
    InstCon _ _ _                => pureEff
    InstField _ _ _              => pureEff
    InstTag                      => pureEff
    InstLambda _ _               => pureEff
    InstApply                    => allEffects
    InstMemoDelay _ _            => pureEff
    InstMemoForce _              => allEffects
    -- Group 4: Pull-Arrays, Rangeify Kernels, Linear Mutable Memory & Hardware Primitives (12)
    InstArrayBuild _ _           => effCrash
    InstArrayIndex               => effCrash
    InstArrayView _              => pureEff
    InstRange _ _                => pureEff
    InstReduce _ _ _             => pureEff
    InstBarrier _                => pureEff
    InstAlloc kind               => allocEffects kind
    InstLoad                     => pureEff
    InstStore                    => pureEff
    InstExchange _ _             => pureEff
    InstArrayUpdate _            => pureEff
    InstShuffle _                => pureEff
    -- Group 5: Perceus RC, FBIP Reuse, TRMC Holes & LIFO Frames (7)
    InstDup                      => pureEff
    -- Release changes ownership even when no value is returned.
    InstDrop _                   => allEffects
    InstIsUnique                 => pureEff
    InstReset _                  => pureEff
    InstReuse _ _ _              => pureEff
    InstHole _                   => pureEff
    InstFrameOp _ _              => pureEff
    -- Group 6: Builtin or Rust call (1)
    InstExtCall (BuiltinCall bs) => (builtinExtSym bs).effects
    InstExtCall (RustCall _)     => allEffects
