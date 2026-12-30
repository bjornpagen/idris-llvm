-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Phase windows, memory effects and certified instruction properties.
module UOp.Op.Properties

import Data.Maybe
import UOp.Control
import UOp.Effects
import UOp.Op.Memory

%default total

public export
data Phase
  = PhPreDefunc
  | PhPostDefunc
  | PhPostArrays
  | PhPostMemory
  | PhPostTRMC
  | PhPostFrames

public export
phaseCode : Phase -> Bits8
phaseCode PhPreDefunc  = 0
phaseCode PhPostDefunc = 1
phaseCode PhPostArrays = 2
phaseCode PhPostMemory = 3
phaseCode PhPostTRMC   = 4
phaseCode PhPostFrames = 5

public export
Eq Phase where
  a == b = phaseCode a == phaseCode b

public export
data PhaseStep : Phase -> Phase -> Type where
  StepDefunc : PhaseStep PhPreDefunc  PhPostDefunc
  StepArrays : PhaseStep PhPostDefunc PhPostArrays
  StepMemory : PhaseStep PhPostArrays PhPostMemory
  StepTRMC   : PhaseStep PhPostMemory PhPostTRMC
  StepFrames : PhaseStep PhPostTRMC   PhPostFrames

public export
data PhaseLe : Phase -> Phase -> Type where
  PhRefl : PhaseLe p p
  PhStep : PhaseStep a b -> PhaseLe b c -> PhaseLe a c

public export
fromFrames : (b : Phase) -> Maybe (PhaseLe PhPostFrames b)
fromFrames PhPostFrames = Just PhRefl
fromFrames _            = Nothing

public export
fromTRMC : (b : Phase) -> Maybe (PhaseLe PhPostTRMC b)
fromTRMC PhPostTRMC = Just PhRefl
fromTRMC b          = map (PhStep StepFrames) (fromFrames b)

public export
fromMemory : (b : Phase) -> Maybe (PhaseLe PhPostMemory b)
fromMemory PhPostMemory = Just PhRefl
fromMemory b            = map (PhStep StepTRMC) (fromTRMC b)

public export
fromArrays : (b : Phase) -> Maybe (PhaseLe PhPostArrays b)
fromArrays PhPostArrays = Just PhRefl
fromArrays b            = map (PhStep StepMemory) (fromMemory b)

public export
fromDefunc : (b : Phase) -> Maybe (PhaseLe PhPostDefunc b)
fromDefunc PhPostDefunc = Just PhRefl
fromDefunc b            = map (PhStep StepArrays) (fromArrays b)

public export
decidePhaseLe : (a, b : Phase) -> Maybe (PhaseLe a b)
decidePhaseLe PhPreDefunc  PhPreDefunc = Just PhRefl
decidePhaseLe PhPreDefunc  b           = map (PhStep StepDefunc) (fromDefunc b)
decidePhaseLe PhPostDefunc b           = fromDefunc b
decidePhaseLe PhPostArrays b           = fromArrays b
decidePhaseLe PhPostMemory b           = fromMemory b
decidePhaseLe PhPostTRMC   b           = fromTRMC b
decidePhaseLe PhPostFrames b           = fromFrames b

||| Non-empty phase window `[minPh, maxPh]` with ordering and upper-bound
||| endpoints proved by construction so phase monotonicity never enumerates ops.
public export
record PhaseWindow where
  constructor MkPhaseWindow
  minPh   : Phase
  maxPh   : Phase
  0 valid : PhaseLe minPh maxPh
  0 endOk : Either (maxPh = PhPreDefunc) (Either (maxPh = PhPostArrays) (maxPh = PhPostFrames))

public export
winAll : PhaseWindow
winAll = MkPhaseWindow PhPreDefunc PhPostFrames
  (PhStep StepDefunc (PhStep StepArrays (PhStep StepMemory (PhStep StepTRMC (PhStep StepFrames PhRefl)))))
  (Right (Right Refl))

public export
winPreDefunc : PhaseWindow
winPreDefunc = MkPhaseWindow PhPreDefunc PhPreDefunc PhRefl (Left Refl)

public export
winPreMemory : PhaseWindow
winPreMemory = MkPhaseWindow PhPreDefunc PhPostArrays
  (PhStep StepDefunc (PhStep StepArrays PhRefl))
  (Right (Left Refl))

public export
winPostMemory : PhaseWindow
winPostMemory = MkPhaseWindow PhPostMemory PhPostFrames
  (PhStep StepTRMC (PhStep StepFrames PhRefl))
  (Right (Right Refl))

public export
winPostTRMC : PhaseWindow
winPostTRMC = MkPhaseWindow PhPostTRMC PhPostFrames
  (PhStep StepFrames PhRefl)
  (Right (Right Refl))

public export
winPostFrames : PhaseWindow
winPostFrames = MkPhaseWindow PhPostFrames PhPostFrames PhRefl (Right (Right Refl))

||| Earliest pipeline phase admitting each `AllocKind` (`AllocCaf` starts at `PhPostArrays`).
public export
allocMinPhase : AllocKind -> Phase
allocMinPhase AllocCaf = PhPostArrays
allocMinPhase _        = PhPreDefunc

||| Static CAF suspensions (`True`) require `PhPostArrays` (`allocMinPhase AllocCaf`),
||| matching `Arena.checkNodePhase`.
public export
memoDelayPhaseOk : Bool -> Phase -> Bool
memoDelayPhaseOk True  ph = isJust (decidePhaseLe (allocMinPhase AllocCaf) ph)
memoDelayPhaseOk False _  = True

-- Unified zero-wildcard OpSpec: role, memory class, phase window, intrinsic effect upper bound

public export
data OpRole = RolePure | RoleStmt | RoleTerm

public export
opRoleCode : OpRole -> Bits8
opRoleCode RolePure = 0
opRoleCode RoleStmt = 1
opRoleCode RoleTerm = 2

public export
Eq OpRole where
  a == b = opRoleCode a == opRoleCode b

||| Closed memory-effect classification for every opcode.
||| Makes illegal combinations unrepresentable: every write invalidates cached
||| heap reads, every memory effect implies `memMayHaveEffect = True`, and
||| `RolePure` ops are constrained to `MemPure` in `OpSpec`.
public export
data MemEffectClass
  = MemPure
  | MemEffectOnly
  | MemRcOnly
  | MemAlloc
  | MemAllocBarrier
  | MemBarrier
  | MemReadMut
  | MemWrite
  | MemReadWrite
  | MemAllocWrite
  | MemFull

public export
memAllocates : MemEffectClass -> Bool
memAllocates MemAlloc        = True
memAllocates MemAllocBarrier = True
memAllocates MemAllocWrite   = True
memAllocates MemFull         = True
memAllocates _               = False

public export
memReadsMutable : MemEffectClass -> Bool
memReadsMutable MemReadMut   = True
memReadsMutable MemReadWrite = True
memReadsMutable MemFull      = True
memReadsMutable _            = False

public export
memWritesMemory : MemEffectClass -> Bool
memWritesMemory MemWrite      = True
memWritesMemory MemReadWrite  = True
memWritesMemory MemAllocWrite = True
memWritesMemory MemFull       = True
memWritesMemory _             = False

public export
memInvalidatesHeapReads : MemEffectClass -> Bool
memInvalidatesHeapReads MemAllocBarrier = True
memInvalidatesHeapReads MemBarrier      = True
memInvalidatesHeapReads MemWrite        = True
memInvalidatesHeapReads MemReadWrite    = True
memInvalidatesHeapReads MemAllocWrite   = True
memInvalidatesHeapReads MemFull         = True
memInvalidatesHeapReads _               = False

public export
memMutatesRc : MemEffectClass -> Bool
memMutatesRc MemRcOnly     = True
memMutatesRc MemWrite      = True
memMutatesRc MemReadWrite  = True
memMutatesRc MemAllocWrite = True
memMutatesRc MemFull       = True
memMutatesRc _             = False

public export
memMayHaveEffect : MemEffectClass -> Bool
memMayHaveEffect MemPure = False
memMayHaveEffect _       = True

public export
0 memWritesImpliesInvalidates : (m : MemEffectClass) -> memWritesMemory m = True -> memInvalidatesHeapReads m = True
memWritesImpliesInvalidates MemPure         p = absurd p
memWritesImpliesInvalidates MemEffectOnly   p = absurd p
memWritesImpliesInvalidates MemRcOnly       p = absurd p
memWritesImpliesInvalidates MemAlloc        p = absurd p
memWritesImpliesInvalidates MemAllocBarrier p = absurd p
memWritesImpliesInvalidates MemBarrier      p = absurd p
memWritesImpliesInvalidates MemReadMut      p = absurd p
memWritesImpliesInvalidates MemWrite        _ = Refl
memWritesImpliesInvalidates MemReadWrite    _ = Refl
memWritesImpliesInvalidates MemAllocWrite   _ = Refl
memWritesImpliesInvalidates MemFull         _ = Refl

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
holeProps HoleTake = MkInstrProps pureEff IMemWrite IOwnHole True  True llvmPure
holeProps _        = MkInstrProps pureEff IMemRead  IOwnHole False True llvmPure

public export
ownershipRetainsSlot : InstrOwnership -> Bool
ownershipRetainsSlot IOwnRetainSlot = True
ownershipRetainsSlot _              = False

public export
record DefaultPropsOk (p : InstrProps) where
  constructor MkDefaultPropsOk
  0 nonPureKept : canEliminate p.effects = False -> p.mustKeep = True
  0 invKept     : p.invalidatesHeapReads = True -> p.mustKeep = True
  0 retKept     : ownershipRetainsSlot p.ownership = True -> p.mustKeep = True

public export
record CertifiedProps where
  constructor CertProps
  props   : InstrProps
  0 valid : DefaultPropsOk props

public export
certKeep : (p : InstrProps) -> {auto 0 mk : p.mustKeep = True} -> CertifiedProps
certKeep p = CertProps p (MkDefaultPropsOk (\_ => mk) (\_ => mk) (\_ => mk))

public export
certPure : (p : InstrProps) ->
           {auto 0 pu : canEliminate p.effects = True} ->
           {auto 0 ni : p.invalidatesHeapReads = False} ->
           {auto 0 nr : ownershipRetainsSlot p.ownership = False} ->
           CertifiedProps
certPure p = CertProps p (MkDefaultPropsOk
  (\h => absurd (trans (sym pu) h))
  (\h => absurd (trans (sym ni) h))
  (\h => absurd (trans (sym nr) h)))
