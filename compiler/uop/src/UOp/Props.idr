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
extBuiltinProps : ExtSym -> InstrProps
extBuiltinProps s =
  let inv = extSymInvalidatesHeapReads s
      mem = if inv then IMemWrite
            else if s.allocates then IMemAlloc
            else if s.mem == MemNone then IMemPure
            else IMemRead
      llvm = MkLlvmInstrAttrs (s.mem /= MemWrite) (canEliminate s.effects)
               (not (s.effects.diverge || s.effects.wait))
  in MkInstrProps s.effects mem IOwnNone inv (not (canEliminate s.effects) || inv) llvm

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
instrRetainsInSlot ins = case (instrProps ins).ownership of
  IOwnRetainSlot => True
  _              => False

public export instrMustKeep : Instruction -> Bool
instrMustKeep ins = (instrProps ins).mustKeep

public export instrDroppable : Instruction -> Bool
instrDroppable ins = not (instrProps ins).mustKeep

public export instrLlvmAttrs : Instruction -> LlvmInstrAttrs
instrLlvmAttrs ins = (instrProps ins).llvm

public export instrMustProgress : Instruction -> Bool
instrMustProgress ins = (instrProps ins).llvm.mustProgress

public export
castInstrOp : Instruction -> Maybe CastOp
castInstrOp ins = case instrPayload ins of
  PCast op => Just op
  _        => Nothing

public export
instrIsFinNarrow : Instruction -> Ty -> Bool
instrIsFinNarrow ins t = maybe False (\op => castNeedsFinGuard op t) (castInstrOp ins)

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

-- Internal consistency laws derived directly from `UOp.Op.opSpec`.

public export
record PropsLaws (ins : Instruction) where
  constructor CheckedProps
  0 nonPureKept    : canEliminate (localEffects ins) = False -> instrMustKeep ins = True
  0 invKept        : instrInvalidatesHeapReads ins = True -> instrMustKeep ins = True
  0 retKept        : instrRetainsInSlot ins = True -> instrMustKeep ins = True
  0 finNarrowNoInv : (t : Ty) -> instrIsFinNarrow ins t = True -> instrInvalidatesHeapReads ins = False

0 noCastFinNarrow : {0 ins : Instruction} -> castInstrOp ins = Nothing ->
                    (t : Ty) -> instrIsFinNarrow ins t = True -> instrInvalidatesHeapReads ins = False
noCastFinNarrow eq t h = absurd (trans (sym (cong (maybe False (\op => castNeedsFinGuard op t)) eq)) h)

0 okKeep : {0 ins : Instruction} ->
           {auto 0 np : instrMustKeep ins = True} ->
           {auto 0 nc : castInstrOp ins = Nothing} ->
           PropsLaws ins
okKeep = CheckedProps (\_ => np) (\_ => np) (\_ => np) (noCastFinNarrow nc)

0 orTrueR : (a : Bool) -> (a || True) = True
orTrueR True  = Refl
orTrueR False = Refl

0 extPropsLaws : {0 ins : Instruction} -> (s : ExtSym) ->
                 (0 eq : instrProps ins = extBuiltinProps s) ->
                 (0 nc : castInstrOp ins = Nothing) ->
                 PropsLaws ins
extPropsLaws s eq nc = CheckedProps keepExt invExt
  (\h => absurd (trans (sym (cong (\p => case p.ownership of IOwnRetainSlot => True; _ => False) eq)) h))
  (noCastFinNarrow nc)
  where
    0 keepExt : canEliminate (localEffects ins) = False -> instrMustKeep ins = True
    keepExt h =
      let h' : canEliminate s.effects = False
          h' = trans (sym (cong (canEliminate . (.effects)) eq)) h
      in trans (cong (.mustKeep) eq) (rewrite h' in Refl)

    0 invExt : instrInvalidatesHeapReads ins = True -> instrMustKeep ins = True
    invExt h =
      let h' : extSymInvalidatesHeapReads s = True
          h' = trans (sym (cong (.invalidatesHeapReads) eq)) h
      in trans (cong (.mustKeep) eq) (rewrite h' in orTrueR (not (canEliminate s.effects)))

0 aluPropsNoInv : (b : Bool) -> (aluProps b).invalidatesHeapReads = False
aluPropsNoInv True  = Refl
aluPropsNoInv False = Refl

0 aluRowProps : {0 ins : Instruction} -> (b : Bool) ->
                (0 eq : instrProps ins = aluProps b) ->
                PropsLaws ins
aluRowProps True  eq = CheckedProps
  (\_ => cong (.mustKeep) eq)
  (\_ => cong (.mustKeep) eq)
  (\_ => cong (.mustKeep) eq)
  (\_, _ => trans (cong (.invalidatesHeapReads) eq) (aluPropsNoInv True))
aluRowProps False eq = CheckedProps
  (\h => absurd (trans (sym (cong (canEliminate . (.effects)) eq)) h))
  (\h => absurd (trans (sym (cong (.invalidatesHeapReads) eq)) h))
  (\h => absurd (trans (sym (cong (\p => case p.ownership of IOwnRetainSlot => True; _ => False) eq)) h))
  (\_, _ => trans (cong (.invalidatesHeapReads) eq) (aluPropsNoInv False))

public export
0 instrPropsLaws : (ins : Instruction) -> PropsLaws ins
instrPropsLaws ins with (instrPayload ins)
  _ | PAlu op               = aluRowProps (aluRequiresNonZero op) Refl
  _ | PCast op              = aluRowProps (castNeedsFinite op) Refl
  _ | PAlloc _              = okKeep
  _ | PHole HoleFill        = okKeep
  _ | PHole HoleRoot        = okKeep
  _ | PHole (HoleField _)   = okKeep
  _ | PHole HoleTake        = okKeep
  _ | PExt (BuiltinCall bs) = extPropsLaws (builtinExtSym bs) Refl Refl
  _ | PExt (RustCall _)     = okKeep
  _ | PByOp o               =
    let (eOk, iOk, rOk) = (opSpec o).defaultValid
    in CheckedProps eOk iOk rOk (noCastFinNarrow Refl)

public export
0 droppableIsNotMustKeep : (ins : Instruction) -> instrDroppable ins = not (instrMustKeep ins)
droppableIsNotMustKeep _ = Refl

public export
0 mustKeepCoversNonPure : (ins : Instruction) -> canEliminate (localEffects ins) = False -> instrMustKeep ins = True
mustKeepCoversNonPure ins = (instrPropsLaws ins).nonPureKept

public export
0 invalidatesImpliesMustKeep : (ins : Instruction) -> instrInvalidatesHeapReads ins = True -> instrMustKeep ins = True
invalidatesImpliesMustKeep ins = (instrPropsLaws ins).invKept

public export
0 retainsImpliesMustKeep : (ins : Instruction) -> instrRetainsInSlot ins = True -> instrMustKeep ins = True
retainsImpliesMustKeep ins = (instrPropsLaws ins).retKept

public export
0 pureEffDoesNotImplyDroppable :
  (localEffects InstLoad = UOp.Effects.pureEff, instrMustKeep InstLoad = True,
   localEffects (InstSync FenceDevice) = UOp.Effects.pureEff, instrMustKeep (InstSync FenceDevice) = True)
pureEffDoesNotImplyDroppable = (Refl, Refl, Refl, Refl)

public export
0 nodeFinNarrowMustKeep :
  (nd : UOpNode) -> (b : Bits64) ->
  (0 iEq : nd.instr = InstCast CastBitcast) ->
  (0 tEq : nd.ty = TFin b) ->
  (nodeMustKeep nd = True, nodeDroppable nd = False, (nodeProps nd).effects = UOp.Effects.effCrash)
nodeFinNarrowMustKeep _ _ iEq tEq = rewrite iEq in rewrite tEq in (Refl, Refl, Refl)

public export
0 nodeDroppableIsNotMustKeep : (nd : UOpNode) -> nodeDroppable nd = not (nodeMustKeep nd)
nodeDroppableIsNotMustKeep _ = Refl

0 castGuardRowEq : (op : CastOp) -> (t : Ty) ->
                   nodePropsAt (InstCast op) t = aluProps (castNeedsGuard op t)
castGuardRowEq CastZExt      _ = Refl
castGuardRowEq CastSExt      _ = Refl
castGuardRowEq CastTrunc     _ = Refl
castGuardRowEq CastSIToFP    _ = Refl
castGuardRowEq CastUIToFP    _ = Refl
castGuardRowEq CastFPToSI    _ = Refl
castGuardRowEq CastFPToUI    _ = Refl
castGuardRowEq CastNumWiden  _ = Refl
castGuardRowEq CastNumNarrow _ = Refl
castGuardRowEq CastBitcast   t with (castNeedsFinGuard CastBitcast t)
  _ | True  = Refl
  _ | False = Refl

public export
0 nodeCastAgreesWithGuard :
  (nd : UOpNode) -> (op : CastOp) -> (0 iEq : nd.instr = InstCast op) ->
  nodeProps nd = aluProps (castNeedsGuard op nd.ty)
nodeCastAgreesWithGuard nd op iEq = rewrite iEq in castGuardRowEq op nd.ty

public export
0 nodeMustKeepCoversInstr : (nd : UOpNode) -> instrMustKeep nd.instr = True -> nodeMustKeep nd = True
nodeMustKeepCoversInstr nd h with (nodeIsFinNarrow nd)
  _ | True  = Refl
  _ | False = h

public export
0 nodeDroppableImpliesInstrDroppable : (nd : UOpNode) -> nodeDroppable nd = True -> instrDroppable nd.instr = True
nodeDroppableImpliesInstrDroppable nd h with (nodeIsFinNarrow nd)
  _ | True  = absurd h
  _ | False = h

public export
0 nodePropsNonPureKept : (nd : UOpNode) -> canEliminate (nodeProps nd).effects = False -> nodeMustKeep nd = True
nodePropsNonPureKept nd h with (nodeIsFinNarrow nd)
  _ | True  = Refl
  _ | False = mustKeepCoversNonPure nd.instr h
