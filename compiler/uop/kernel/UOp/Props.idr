-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified intrinsic instruction properties projected from the single-source
||| `UOp.Op.opSpec` table, refining only payload-sensitive arms (`InstAlu`,
||| `InstCast`, `InstAlloc`, `InstHole`, `InstExtCall`) and `TFin` narrowing.
module UOp.Props

import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import public UOp.Op
import UOp.Types

%default total

public export
rawExtProps : Effects -> MemEffect -> Bool -> InstrProps
rawExtProps eff mem alloc =
  let inv = mem == MemWrite
      mcls = if inv then IMemWrite
             else if alloc then IMemAlloc
             else if mem == MemNone then IMemPure
             else IMemRead
      llvm = MkLlvmInstrAttrs (mem /= MemWrite) (canEliminate eff)
               (not (eff.diverge || eff.wait))
  in MkInstrProps eff mcls IOwnNone inv (not (canEliminate eff) || inv) llvm

public export
extBuiltinProps : ExtSym -> InstrProps
extBuiltinProps s = rawExtProps s.effects s.mem s.allocates

public export
rustLeafProps : RustLeaf -> InstrProps
rustLeafProps leaf = rawExtProps leaf.effects leaf.mem leaf.allocates

||| Single payload-dispatch view eliminating the parallel 38-row `instrProps`
||| and `instrPropsLaws` tables.
public export
data InstrPayload
  = PAlu AluOp | PCast CastOp | PAlloc AllocKind | PHole HoleKind | PExt External | PByOp Op

public export
instrPayload : Instruction -> InstrPayload
instrPayload (InstAlu op)  = PAlu op
instrPayload (InstCast op) = PCast op
instrPayload (InstAlloc k) = PAlloc k
instrPayload (InstHole hk) = PHole hk
instrPayload (InstExtCall t) = PExt t
instrPayload ins           = PByOp (instructionOp ins)

public export
payloadProps : InstrPayload -> InstrProps
payloadProps (PAlu op)               = aluProps (aluRequiresNonZero op)
payloadProps (PCast op)              = aluProps (castNeedsFinite op)
payloadProps (PAlloc k)              = allocProps k
payloadProps (PHole hk)              = holeProps hk
payloadProps (PExt (BuiltinCall bs)) = extBuiltinProps (builtinExtSym bs)
payloadProps (PExt (RustCall _))     = callRow
payloadProps (PByOp o)               = (opSpec o).defaultProps

||| Single-source instruction properties derived directly from `UOp.Op.opSpec`.
||| Unknown callees and Rust imports provide no evidence of purity.
public export
instrProps : Instruction -> InstrProps
instrProps ins = payloadProps (instrPayload ins)

public export localEffects : Instruction -> Effects
localEffects ins = (instrProps ins).effects

public export instrInvalidatesHeapReads : Instruction -> Bool
instrInvalidatesHeapReads ins = (instrProps ins).invalidatesHeapReads

public export instrRetainsInSlot : Instruction -> Bool
instrRetainsInSlot ins = ownershipRetainsSlot (instrProps ins).ownership

public export instrMustKeep : Instruction -> Bool
instrMustKeep ins = (instrProps ins).mustKeep

public export instrDroppable : Instruction -> Bool
instrDroppable ins = not (instrProps ins).mustKeep

public export instrLlvmAttrs : Instruction -> LlvmInstrAttrs
instrLlvmAttrs ins = (instrProps ins).llvm

public export instrMustProgress : Instruction -> Bool
instrMustProgress ins = (instrProps ins).llvm.mustProgress

public export
payloadCastOp : InstrPayload -> Maybe CastOp
payloadCastOp (PCast op) = Just op
payloadCastOp _          = Nothing

public export
castInstrOp : Instruction -> Maybe CastOp
castInstrOp ins = payloadCastOp (instrPayload ins)

public export
payloadIsFinNarrow : InstrPayload -> Ty -> Bool
payloadIsFinNarrow (PCast op) t = castNeedsFinGuard op t
payloadIsFinNarrow _          _ = False

public export
instrIsFinNarrow : Instruction -> Ty -> Bool
instrIsFinNarrow ins t = payloadIsFinNarrow (instrPayload ins) t

||| True iff `nd` is a checked `CTUIntFin` narrowing cast into `TFin`.
public export
nodeIsFinNarrow : UOpNode -> Bool
nodeIsFinNarrow nd = instrIsFinNarrow nd.instr nd.ty

public export
nodePropsAt : Instruction -> Ty -> InstrProps
nodePropsAt ins t = if instrIsFinNarrow ins t then aluProps True else instrProps ins

||| Single-source node-level intrinsic properties, refining `instrProps`
||| with result-type-dependent domain guards (`CTUIntFin` into `TFin`).
public export
nodeProps : UOpNode -> InstrProps
nodeProps nd = nodePropsAt nd.instr nd.ty

public export nodeMustKeep : UOpNode -> Bool
nodeMustKeep nd = (nodeProps nd).mustKeep

public export nodeDroppable : UOpNode -> Bool
nodeDroppable nd = not (nodeProps nd).mustKeep

public export
data All2 : {0 a, b : Type} -> (0 r : a -> b -> Type) -> List a -> List b -> Type where
  Nil2  : All2 r [] []
  Cons2 : {0 x : a} -> {0 y : b} -> r x y -> All2 r xs ys -> All2 r (x :: xs) (y :: ys)
