-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified intrinsic instruction properties: effects, memory, ownership,
||| heap-read invalidation, DCE/inline retention, and LLVM function attributes.
||| Control progress across jumps belongs to the graph.
module UOp.Props

import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Types

%default total

||| Allocation kinds that take a signed extent or manage CAF storage may fail.
public export
allocEffects : AllocKind -> Effects
allocEffects AllocBuilder = pureEff
allocEffects AllocIORef   = pureEff
allocEffects _            = effCrash

public export
data InstrMemory = IMemPure | IMemAlloc | IMemRead | IMemWrite | IMemBarrier | IMemFull

public export
data InstrOwnership
  = IOwnNone | IOwnRetainSlot | IOwnBorrowRC | IOwnReuse
  | IOwnHole | IOwnFrame | IOwnSuspension

public export
record LlvmInstrAttrs where
  constructor MkLlvmInstrAttrs
  noFree, noSync, mustProgress : Bool

public export
record InstrProps where
  constructor MkInstrProps
  effects              : Effects
  memory               : InstrMemory
  ownership            : InstrOwnership
  invalidatesHeapReads : Bool
  mustKeep             : Bool
  llvm                 : LlvmInstrAttrs

public export
llvmPure, llvmWrite, llvmSync, llvmUnknown : LlvmInstrAttrs
llvmPure    = MkLlvmInstrAttrs True  True  True
llvmWrite   = MkLlvmInstrAttrs False False True
llvmSync    = MkLlvmInstrAttrs True  False True
llvmUnknown = MkLlvmInstrAttrs False False False

public export
pureRow, crashRow, callRow : InstrProps
pureRow  = MkInstrProps pureEff    IMemPure IOwnNone False False llvmPure
crashRow = MkInstrProps effCrash   IMemPure IOwnNone False True  llvmUnknown
callRow  = MkInstrProps allEffects IMemFull IOwnNone True  True  llvmUnknown

public export
barrierRow : Bool -> LlvmInstrAttrs -> InstrProps
barrierRow inv attr = MkInstrProps pureEff IMemBarrier IOwnNone inv True attr

public export
writeRow : InstrOwnership -> Bool -> InstrProps
writeRow own inv = MkInstrProps pureEff IMemWrite own inv True llvmWrite

public export
aluProps : Bool -> InstrProps
aluProps True  = MkInstrProps effCrash IMemPure IOwnNone False True llvmPure
aluProps False = pureRow

public export
allocRetains : AllocKind -> Bool
allocRetains AllocIORef = True
allocRetains AllocCaf   = True
allocRetains _          = False

public export
allocProps : AllocKind -> InstrProps
allocProps kind =
  let ret = allocRetains kind
      mem = if ret then IMemWrite else IMemAlloc
      own = if ret then IOwnRetainSlot else IOwnNone
  in MkInstrProps (allocEffects kind) mem own ret True llvmUnknown

public export
holeProps : HoleKind -> InstrProps
holeProps HoleFill = MkInstrProps pureEff IMemWrite IOwnHole True  True llvmPure
holeProps _        = MkInstrProps pureEff IMemRead  IOwnHole False True llvmPure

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

||| Exhaustive intrinsic properties across all 38 instructions (zero wildcards).
||| Unknown callees and Rust imports provide no evidence of purity.
public export
instrProps : Instruction -> InstrProps
-- Group 1: Values & Pure Scalar (4)
instrProps (InstConst _)                  = pureRow
instrProps (InstAlu op)                   = aluProps (aluRequiresNonZero op)
instrProps (InstCast op)                  = aluProps (castNeedsFinite op)
instrProps InstWhere                      = pureRow
-- Group 2: Structured Regions, Control & Guards (7)
instrProps (InstJump _)                   = pureRow
instrProps (InstSwitch _ _)               = pureRow
instrProps InstReturn                     = pureRow
instrProps (InstCall _)                   = callRow
instrProps (InstTailCall _)               = callRow
instrProps (InstGuard _ _ _)              = crashRow
instrProps (InstCrash _ _)                = crashRow
-- Group 3: ADTs, Closures & Suspensions (7)
instrProps (InstCon _ _ _)                = MkInstrProps pureEff    IMemAlloc IOwnNone       False False llvmWrite
instrProps (InstField _ _ _)              = pureRow
instrProps InstTag                        = pureRow
instrProps (InstLambda _ _)               = MkInstrProps pureEff    IMemAlloc IOwnNone       False False llvmPure
instrProps InstApply                      = callRow
instrProps (InstMemoDelay _ _)            = MkInstrProps pureEff    IMemAlloc IOwnSuspension False False llvmWrite
instrProps (InstMemoForce _)              = MkInstrProps allEffects IMemFull  IOwnSuspension True  True  llvmUnknown
-- Group 4: Pull-Arrays, Rangeify Kernels, Linear Mutable Memory & Hardware Primitives (12)
instrProps (InstArrayBuild _ _)           = MkInstrProps effCrash   IMemBarrier IOwnNone True  True llvmWrite
instrProps InstArrayIndex                 = MkInstrProps effCrash   IMemPure    IOwnNone False True llvmPure
instrProps (InstArrayView _)              = pureRow
instrProps (InstRange _ _)                = barrierRow True llvmPure
instrProps (InstReduce _ _ _)             = barrierRow True llvmPure
instrProps (InstSync _)                   = barrierRow True llvmSync
instrProps (InstAlloc kind)               = allocProps kind
instrProps InstLoad                       = MkInstrProps pureEff IMemRead IOwnNone False True llvmPure
instrProps InstStore                      = writeRow IOwnRetainSlot True
instrProps (InstExchange _ _)             = MkInstrProps pureEff IMemWrite IOwnNone True True llvmSync
instrProps (InstArrayUpdate _)            = writeRow IOwnNone True
instrProps (InstShuffle _)                = barrierRow False llvmPure
-- Group 5: Perceus RC, FBIP Reuse, TRMC Holes & LIFO Frames (7)
instrProps InstDup                        = writeRow IOwnBorrowRC False
-- Release changes ownership even when no value is returned.
instrProps (InstDrop _)                   = MkInstrProps allEffects IMemWrite IOwnBorrowRC True  True  llvmWrite
instrProps InstIsUnique                   = MkInstrProps pureEff    IMemRead  IOwnBorrowRC False False llvmPure
instrProps (InstReset _)                  = writeRow IOwnReuse True
instrProps (InstReuse _ _ _)              = writeRow IOwnReuse True
instrProps (InstHole hk)                  = holeProps hk
instrProps (InstFrameOp _ _)              = writeRow IOwnFrame True
-- Group 6: Builtin or Rust call (1)
instrProps (InstExtCall (BuiltinCall bs)) = extBuiltinProps (builtinExtSym bs)
instrProps (InstExtCall (RustCall _))     = callRow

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
castInstrOp (InstCast op) = Just op
castInstrOp _             = Nothing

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

-- Internal consistency laws for the single-source `instrProps`/`nodeProps` table.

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

0 okPure : {0 ins : Instruction} ->
           {auto 0 pu : canEliminate (localEffects ins) = True} ->
           {auto 0 ninv : instrInvalidatesHeapReads ins = False} ->
           {auto 0 nret : instrRetainsInSlot ins = False} ->
           {auto 0 nc : castInstrOp ins = Nothing} ->
           PropsLaws ins
okPure = CheckedProps
  (\h => absurd (trans (sym pu) h))
  (\h => absurd (trans (sym ninv) h))
  (\h => absurd (trans (sym nret) h))
  (noCastFinNarrow nc)

0 allocPropsLaws : (k : AllocKind) -> PropsLaws (InstAlloc k)
allocPropsLaws AllocHeapUncounted = okKeep
allocPropsLaws AllocHeapObject    = okKeep
allocPropsLaws AllocBuffer        = okKeep
allocPropsLaws AllocIORef         = okKeep
allocPropsLaws AllocArena         = okKeep
allocPropsLaws AllocLocal         = okKeep
allocPropsLaws AllocShared        = okKeep
allocPropsLaws AllocPeer          = okKeep
allocPropsLaws AllocBuilder       = okKeep
allocPropsLaws AllocCaf           = okKeep

0 holePropsLaws : (hk : HoleKind) -> PropsLaws (InstHole hk)
holePropsLaws HoleRoot      = okKeep
holePropsLaws (HoleField _) = okKeep
holePropsLaws HoleFill      = okKeep
holePropsLaws HoleTake      = okKeep

0 orTrueR : (a : Bool) -> (a || True) = True
orTrueR True  = Refl
orTrueR False = Refl

0 extPropsLaws : (bs : BuiltinSym) -> PropsLaws (InstExtCall (BuiltinCall bs))
extPropsLaws bs = CheckedProps (keepExt (builtinExtSym bs)) (invExt (builtinExtSym bs)) absurd (\_, h => absurd h)
  where
    0 keepExt : (s : ExtSym) -> canEliminate s.effects = False ->
                (not (canEliminate s.effects) || extSymInvalidatesHeapReads s) = True
    keepExt s h = rewrite h in Refl

    0 invExt : (s : ExtSym) -> extSymInvalidatesHeapReads s = True ->
               (not (canEliminate s.effects) || extSymInvalidatesHeapReads s) = True
    invExt s h = rewrite h in orTrueR (not (canEliminate s.effects))

0 aluRowProps : {0 ins : Instruction} -> (b : Bool) ->
                (0 eq : instrProps ins = aluProps b) ->
                (0 inv : instrInvalidatesHeapReads ins = False) ->
                PropsLaws ins
aluRowProps True  eq inv = CheckedProps
  (\_ => cong (.mustKeep) eq)
  (\_ => cong (.mustKeep) eq)
  (\_ => cong (.mustKeep) eq)
  (\_, _ => inv)
aluRowProps False eq inv = CheckedProps
  (\h => absurd (trans (sym (cong (canEliminate . (.effects)) eq)) h))
  (\h => absurd (trans (sym (cong (.invalidatesHeapReads) eq)) h))
  (\h => absurd (trans (sym (cong (\p => case p.ownership of IOwnRetainSlot => True; _ => False) eq)) h))
  (\_, _ => inv)

public export
0 instrPropsLaws : (ins : Instruction) -> PropsLaws ins
instrPropsLaws (InstConst _)                  = okPure
instrPropsLaws (InstAlu op)                   = aluRowProps (aluRequiresNonZero op) Refl Refl
instrPropsLaws (InstCast op)                  = aluRowProps (castNeedsFinite op) Refl Refl
instrPropsLaws InstWhere                      = okPure
instrPropsLaws (InstJump _)                   = okPure
instrPropsLaws (InstSwitch _ _)               = okPure
instrPropsLaws InstReturn                     = okPure
instrPropsLaws (InstCall _)                   = okKeep
instrPropsLaws (InstTailCall _)               = okKeep
instrPropsLaws (InstGuard _ _ _)              = okKeep
instrPropsLaws (InstCrash _ _)                = okKeep
instrPropsLaws (InstCon _ _ _)                = okPure
instrPropsLaws (InstField _ _ _)              = okPure
instrPropsLaws InstTag                        = okPure
instrPropsLaws (InstLambda _ _)               = okPure
instrPropsLaws InstApply                      = okKeep
instrPropsLaws (InstMemoDelay _ _)            = okPure
instrPropsLaws (InstMemoForce _)              = okKeep
instrPropsLaws (InstArrayBuild _ _)           = okKeep
instrPropsLaws InstArrayIndex                 = okKeep
instrPropsLaws (InstArrayView _)              = okPure
instrPropsLaws (InstRange _ _)                = okKeep
instrPropsLaws (InstReduce _ _ _)             = okKeep
instrPropsLaws (InstSync _)                   = okKeep
instrPropsLaws (InstAlloc k)                  = allocPropsLaws k
instrPropsLaws InstLoad                       = okKeep
instrPropsLaws InstStore                      = okKeep
instrPropsLaws (InstExchange _ _)             = okKeep
instrPropsLaws (InstArrayUpdate _)            = okKeep
instrPropsLaws (InstShuffle _)                = okKeep
instrPropsLaws InstDup                        = okKeep
instrPropsLaws (InstDrop _)                   = okKeep
instrPropsLaws InstIsUnique                   = okPure
instrPropsLaws (InstReset _)                  = okKeep
instrPropsLaws (InstReuse _ _ _)              = okKeep
instrPropsLaws (InstHole hk)                  = holePropsLaws hk
instrPropsLaws (InstFrameOp _ _)              = okKeep
instrPropsLaws (InstExtCall (BuiltinCall bs)) = extPropsLaws bs
instrPropsLaws (InstExtCall (RustCall _))     = okKeep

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
