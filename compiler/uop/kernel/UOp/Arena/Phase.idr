-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Phase legality and the proofs that transport it across pipeline transitions.
module UOp.Arena.Phase

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena.Declare
import UOp.Arena.Error
import UOp.Arena.Graph
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types

%default total

public export
data PhaseUpgrade : (0 from, to : Phase) -> Type where
  UpgradeRefl   : (ph : Phase) -> PhaseUpgrade ph ph
  UpgradeArrays : PhaseUpgrade PhPostDefunc PhPostArrays
  UpgradeTRMC   : PhaseUpgrade PhPostMemory PhPostTRMC
  UpgradeFrames : PhaseUpgrade PhPostTRMC PhPostFrames

export
0 isPreUpgrade : PhaseUpgrade ph0 ph1 -> (ph0 == PhPreDefunc) = (ph1 == PhPreDefunc)
isPreUpgrade (UpgradeRefl _) = Refl
isPreUpgrade UpgradeArrays   = Refl
isPreUpgrade UpgradeTRMC     = Refl
isPreUpgrade UpgradeFrames   = Refl

export
0 declareUpgrade : {0 imports : RustRegistry} -> {0 sums : SumRows} -> {0 closures : ClosEnv} -> {0 ds : Declarations} -> {0 ph0, ph1 : Phase} -> PhaseUpgrade ph0 ph1 ->
                   declare ph0 imports sums closures = Right ds ->
                   declare ph1 imports sums closures = Right ds
declareUpgrade (UpgradeRefl _) eq = eq
declareUpgrade UpgradeArrays   eq = eq
declareUpgrade UpgradeTRMC     eq = eq
declareUpgrade UpgradeFrames   eq = eq

0 opPhaseMono : (o : Op) ->
                (allowedInPhase PhPostDefunc o = True -> allowedInPhase PhPostArrays o = True,
                 allowedInPhase PhPostMemory o = True -> allowedInPhase PhPostTRMC o = True,
                 allowedInPhase PhPostTRMC o = True -> allowedInPhase PhPostFrames o = True)
opPhaseMono OpConst       = (id, id, id)
opPhaseMono OpAlu         = (id, id, id)
opPhaseMono OpCast        = (id, id, id)
opPhaseMono OpWhere       = (id, id, id)
opPhaseMono OpJump        = (id, id, id)
opPhaseMono OpSwitch      = (id, id, id)
opPhaseMono OpReturn      = (id, id, id)
opPhaseMono OpCall        = (id, id, id)
opPhaseMono OpTailCall    = (id, id, id)
opPhaseMono OpGuard       = (id, id, id)
opPhaseMono OpCrash       = (id, id, id)
opPhaseMono OpCon         = (id, id, id)
opPhaseMono OpField       = (id, id, id)
opPhaseMono OpTag         = (id, id, id)
opPhaseMono OpLambda      = (\case Refl impossible, \case Refl impossible, \case Refl impossible)
opPhaseMono OpApply       = (\case Refl impossible, \case Refl impossible, \case Refl impossible)
opPhaseMono OpMemoDelay   = (id, \case Refl impossible, \case Refl impossible)
opPhaseMono OpMemoForce   = (id, \case Refl impossible, \case Refl impossible)
opPhaseMono OpArrayBuild  = (id, id, id)
opPhaseMono OpArrayIndex  = (id, id, id)
opPhaseMono OpArrayView   = (id, id, id)
opPhaseMono OpRange       = (id, id, id)
opPhaseMono OpReduce      = (id, id, id)
opPhaseMono OpSync        = (id, id, id)
opPhaseMono OpAlloc       = (id, id, id)
opPhaseMono OpLoad        = (id, id, id)
opPhaseMono OpStore       = (id, id, id)
opPhaseMono OpExchange    = (id, id, id)
opPhaseMono OpArrayUpdate = (id, id, id)
opPhaseMono OpShuffle     = (id, id, id)
opPhaseMono OpDup         = (\case Refl impossible, id, id)
opPhaseMono OpDrop        = (\case Refl impossible, id, id)
opPhaseMono OpIsUnique    = (\case Refl impossible, id, id)
opPhaseMono OpReset       = (\case Refl impossible, id, id)
opPhaseMono OpReuse       = (\case Refl impossible, id, id)
opPhaseMono OpHole        = (\case Refl impossible, \case Refl impossible, id)
opPhaseMono OpFrameOp     = (\case Refl impossible, \case Refl impossible, \case Refl impossible)
opPhaseMono OpExtCall     = (id, id, id)

data PhaseGate : Type where
  GateHole     : Bits64 -> PhaseGate
  GateOpenHole : PhaseGate
  GateMemo     : Bool -> PhaseGate
  GateAlloc    : AllocKind -> PhaseGate
  GateNone     : PhaseGate

phaseGate : Instruction -> PhaseGate
phaseGate (InstCon _ _ kind)                = GateHole (holeMask kind)
phaseGate (InstReuse _ _ (OpenReuse _ _ _)) = GateOpenHole
phaseGate (InstReuse _ _ _)                 = GateNone
phaseGate (InstMemoDelay caf _)             = GateMemo caf
phaseGate (InstAlloc kind)                  = GateAlloc kind
phaseGate _                                 = GateNone

checkPhaseGate : Phase -> UOpNode -> PhaseGate -> Either VerifyError ()
checkPhaseGate ph nd (GateHole mask) =
  if mask /= 0 && not (allowedInPhase ph OpHole)
    then Left (ErrPhaseViolation ph OpHole nd.nodeId)
    else Right ()
checkPhaseGate ph nd GateOpenHole =
  if allowedInPhase ph OpHole
    then Right ()
    else Left (ErrPhaseViolation ph OpHole nd.nodeId)
checkPhaseGate ph nd (GateMemo caf) =
  if memoDelayPhaseOk caf ph then Right () else Left (ErrPhaseViolation ph nd.op nd.nodeId)
checkPhaseGate ph nd (GateAlloc kind) =
  if isJust (decidePhaseLe (allocMinPhase kind) ph) then Right () else Left (ErrPhaseViolation ph nd.op nd.nodeId)
checkPhaseGate _ _ GateNone = Right ()

||| Phase legality of an instruction node, including sub-opcode phase gates:
||| constructor TRMC holes (`OpHole`), `AllocCaf`, and shared CAF delays
||| (`InstMemoDelay True _`) all require their minimum pipeline phase
||| (`allocMinPhase AllocCaf = PhPostArrays`).
export
checkNodePhase : Phase -> UOpNode -> Either VerifyError ()
checkNodePhase ph nd =
  if allowedInPhase ph nd.op
    then checkPhaseGate ph nd (phaseGate nd.instr)
    else Left (ErrPhaseViolation ph nd.op nd.nodeId)

0 checkPhaseGateUpgrade : {0 ph0, ph1 : Phase} -> PhaseUpgrade ph0 ph1 -> (nd : UOpNode) -> (g : PhaseGate) ->
                          checkPhaseGate ph0 nd g = Right () -> checkPhaseGate ph1 nd g = Right ()
checkPhaseGateUpgrade (UpgradeRefl _) _ _ eq = eq
checkPhaseGateUpgrade UpgradeArrays _ (GateHole mask) eq with (mask /= 0)
  _ | False = Refl
  _ | True  = case eq of {}
checkPhaseGateUpgrade UpgradeTRMC _ (GateHole mask) eq with (mask /= 0)
  _ | False = Refl
  _ | True  = case eq of {}
checkPhaseGateUpgrade UpgradeFrames _ (GateHole mask) _ with (mask /= 0)
  _ | False = Refl
  _ | True  = Refl
checkPhaseGateUpgrade UpgradeArrays _ GateOpenHole eq = case eq of {}
checkPhaseGateUpgrade UpgradeTRMC _ GateOpenHole eq = case eq of {}
checkPhaseGateUpgrade UpgradeFrames _ GateOpenHole _ = Refl
checkPhaseGateUpgrade UpgradeArrays _ (GateMemo False) _ = Refl
checkPhaseGateUpgrade UpgradeArrays _ (GateMemo True) eq = case eq of {}
checkPhaseGateUpgrade UpgradeTRMC _ (GateMemo False) _ = Refl
checkPhaseGateUpgrade UpgradeTRMC _ (GateMemo True) _ = Refl
checkPhaseGateUpgrade UpgradeFrames _ (GateMemo False) _ = Refl
checkPhaseGateUpgrade UpgradeFrames _ (GateMemo True) _ = Refl
checkPhaseGateUpgrade UpgradeArrays _ (GateAlloc kind) eq with (allocMinPhase kind)
  _ | PhPreDefunc  = Refl
  _ | PhPostDefunc = Refl
  _ | PhPostArrays = case eq of {}
  _ | PhPostMemory = case eq of {}
  _ | PhPostTRMC   = case eq of {}
  _ | PhPostFrames = case eq of {}
checkPhaseGateUpgrade UpgradeTRMC _ (GateAlloc kind) eq with (allocMinPhase kind)
  _ | PhPreDefunc  = Refl
  _ | PhPostDefunc = Refl
  _ | PhPostArrays = Refl
  _ | PhPostMemory = Refl
  _ | PhPostTRMC   = case eq of {}
  _ | PhPostFrames = case eq of {}
checkPhaseGateUpgrade UpgradeFrames _ (GateAlloc kind) eq with (allocMinPhase kind)
  _ | PhPreDefunc  = Refl
  _ | PhPostDefunc = Refl
  _ | PhPostArrays = Refl
  _ | PhPostMemory = Refl
  _ | PhPostTRMC   = Refl
  _ | PhPostFrames = case eq of {}
checkPhaseGateUpgrade _ _ GateNone _ = Refl

export
0 checkNodePhaseUpgrade : {0 ph0, ph1 : Phase} -> PhaseUpgrade ph0 ph1 -> (nd : UOpNode) ->
                          checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()
checkNodePhaseUpgrade (UpgradeRefl _) _ eq = eq
checkNodePhaseUpgrade UpgradeArrays nd eq with (allowedInPhase PhPostDefunc nd.op) proof h0
  _ | False = case eq of {}
  _ | True = rewrite fst (opPhaseMono nd.op) h0 in checkPhaseGateUpgrade UpgradeArrays nd (phaseGate nd.instr) eq
checkNodePhaseUpgrade UpgradeTRMC nd eq with (allowedInPhase PhPostMemory nd.op) proof h0
  _ | False = case eq of {}
  _ | True = rewrite fst (snd (opPhaseMono nd.op)) h0 in checkPhaseGateUpgrade UpgradeTRMC nd (phaseGate nd.instr) eq
checkNodePhaseUpgrade UpgradeFrames nd eq with (allowedInPhase PhPostTRMC nd.op) proof h0
  _ | False = case eq of {}
  _ | True = rewrite snd (snd (opPhaseMono nd.op)) h0 in checkPhaseGateUpgrade UpgradeFrames nd (phaseGate nd.instr) eq

||| Check that an opcode is allowed to cross `PhPostArrays -> PhPostMemory`
||| without re-running `checkBody` (`OpMemoDelay` and `OpMemoForce` end at
||| `PhPostArrays`).
public export
isMemoFreeOp : Op -> Bool
isMemoFreeOp OpMemoDelay = False
isMemoFreeOp OpMemoForce = False
isMemoFreeOp _           = True

0 opMemoryMono : (o : Op) -> isMemoFreeOp o = True ->
                 allowedInPhase PhPostArrays o = True -> allowedInPhase PhPostMemory o = True
opMemoryMono OpConst       _ = id
opMemoryMono OpAlu         _ = id
opMemoryMono OpCast        _ = id
opMemoryMono OpWhere       _ = id
opMemoryMono OpJump        _ = id
opMemoryMono OpSwitch      _ = id
opMemoryMono OpReturn      _ = id
opMemoryMono OpCall        _ = id
opMemoryMono OpTailCall    _ = id
opMemoryMono OpGuard       _ = id
opMemoryMono OpCrash       _ = id
opMemoryMono OpCon         _ = id
opMemoryMono OpField       _ = id
opMemoryMono OpTag         _ = id
opMemoryMono OpLambda      _ = \case Refl impossible
opMemoryMono OpApply       _ = \case Refl impossible
opMemoryMono OpMemoDelay   h = absurd h
opMemoryMono OpMemoForce   h = absurd h
opMemoryMono OpArrayBuild  _ = id
opMemoryMono OpArrayIndex  _ = id
opMemoryMono OpArrayView   _ = id
opMemoryMono OpRange       _ = id
opMemoryMono OpReduce      _ = id
opMemoryMono OpSync        _ = id
opMemoryMono OpAlloc       _ = id
opMemoryMono OpLoad        _ = id
opMemoryMono OpStore       _ = id
opMemoryMono OpExchange    _ = id
opMemoryMono OpArrayUpdate _ = id
opMemoryMono OpShuffle     _ = id
opMemoryMono OpDup         _ = \case Refl impossible
opMemoryMono OpDrop        _ = \case Refl impossible
opMemoryMono OpIsUnique    _ = \case Refl impossible
opMemoryMono OpReset       _ = \case Refl impossible
opMemoryMono OpReuse       _ = \case Refl impossible
opMemoryMono OpHole        _ = \case Refl impossible
opMemoryMono OpFrameOp     _ = \case Refl impossible
opMemoryMono OpExtCall     _ = id

0 checkPhaseGateMemoryMono : (nd : UOpNode) -> (g : PhaseGate) ->
                             checkPhaseGate PhPostArrays nd g = Right () ->
                             checkPhaseGate PhPostMemory nd g = Right ()
checkPhaseGateMemoryMono _ (GateHole mask) eq with (mask /= 0)
  _ | False = Refl
  _ | True  = case eq of {}
checkPhaseGateMemoryMono _ GateOpenHole eq = case eq of {}
checkPhaseGateMemoryMono _ (GateMemo False) _ = Refl
checkPhaseGateMemoryMono _ (GateMemo True)  _ = Refl
checkPhaseGateMemoryMono _ (GateAlloc kind) eq with (allocMinPhase kind)
  _ | PhPreDefunc  = Refl
  _ | PhPostDefunc = Refl
  _ | PhPostArrays = Refl
  _ | PhPostMemory = case eq of {}
  _ | PhPostTRMC   = case eq of {}
  _ | PhPostFrames = case eq of {}
checkPhaseGateMemoryMono _ GateNone _ = Refl

export
0 checkNodePhaseMemoryMono : (nd : UOpNode) -> isMemoFreeOp nd.op = True ->
                             checkNodePhase PhPostArrays nd = Right () ->
                             checkNodePhase PhPostMemory nd = Right ()
checkNodePhaseMemoryMono nd mf eq with (allowedInPhase PhPostArrays nd.op) proof h0
  _ | False = case eq of {}
  _ | True  = rewrite opMemoryMono nd.op mf h0 in checkPhaseGateMemoryMono nd (phaseGate nd.instr) eq

public export
allNodesOk : (UOpNode -> Bool) -> List UOpNode -> Bool
allNodesOk _ [] = True
allNodesOk ok (n :: ns) = ok n && allNodesOk ok ns

export
0 allTrueNodes : (ns : List UOpNode) -> allNodesOk (const True) ns = True
allTrueNodes [] = Refl
allTrueNodes (_ :: ns) = allTrueNodes ns

||| Explicit recursion (via `allNodesOk`) so `allMemoFreeNodes (n :: ns) = True`
||| splits cleanly under `with (isMemoFreeOp n.op)`.
public export
allMemoFreeNodes : List UOpNode -> Bool
allMemoFreeNodes = allNodesOk (isMemoFreeOp . (.op))

export
0 declareMemoryMono : {0 imports : RustRegistry} -> {0 sums : SumRows} -> {0 closures : ClosEnv} -> {0 ds : Declarations} ->
                      declare PhPostArrays imports sums closures = Right ds ->
                      declare PhPostMemory imports sums closures = Right ds
declareMemoryMono eq = eq
