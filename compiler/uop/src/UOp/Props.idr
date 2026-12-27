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
