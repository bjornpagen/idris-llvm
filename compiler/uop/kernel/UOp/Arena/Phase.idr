-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Phase legality and window-derived proofs that transport it across pipeline transitions.
module UOp.Arena.Phase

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

0 allowedDef : (ph : Phase) -> (o : Op) ->
               allowedInPhase ph o = (isJust (decidePhaseLe (opSpec o).window.minPh ph)
                                      && isJust (decidePhaseLe ph (opSpec o).window.maxPh))
allowedDef ph o with (decidePhaseLe (opSpec o).window.minPh ph)
  _ | Nothing = Refl
  _ | Just _ with (decidePhaseLe ph (opSpec o).window.maxPh)
    _ | Nothing = Refl
    _ | Just _  = Refl

0 andElimL : (a, b : Bool) -> (a && b) = True -> a = True
andElimL True  _ _ = Refl
andElimL False _ h = absurd h

0 andElimR : (a, b : Bool) -> (a && b) = True -> b = True
andElimR True  True  _ = Refl
andElimR True  False h = absurd h
andElimR False _     h = absurd h

0 opAllowedMono : (p0, p1 : Phase) -> (o : Op) ->
                  (0 loOk : isJust (decidePhaseLe (opSpec o).window.minPh p0) = True ->
                            isJust (decidePhaseLe (opSpec o).window.minPh p1) = True) ->
                  (0 hiOk : isJust (decidePhaseLe p0 (opSpec o).window.maxPh) = True ->
                            isJust (decidePhaseLe p1 (opSpec o).window.maxPh) = True) ->
                  allowedInPhase p0 o = True -> allowedInPhase p1 o = True
opAllowedMono p0 p1 o loOk hiOk h =
  let 0 both = replace {p = \b => b = True} (allowedDef p0 o) h
  in rewrite allowedDef p1 o in rewrite loOk (andElimL _ _ both) in rewrite hiOk (andElimR _ _ both) in Refl

0 loArrays : (lo : Phase) -> isJust (decidePhaseLe lo PhPostDefunc) = True -> isJust (decidePhaseLe lo PhPostArrays) = True
loArrays PhPreDefunc  _ = Refl
loArrays PhPostDefunc _ = Refl
loArrays PhPostArrays h = absurd h
loArrays PhPostMemory h = absurd h
loArrays PhPostTRMC   h = absurd h
loArrays PhPostFrames h = absurd h

0 loMemory : (lo : Phase) -> isJust (decidePhaseLe lo PhPostArrays) = True -> isJust (decidePhaseLe lo PhPostMemory) = True
loMemory PhPreDefunc  _ = Refl
loMemory PhPostDefunc _ = Refl
loMemory PhPostArrays _ = Refl
loMemory PhPostMemory h = absurd h
loMemory PhPostTRMC   h = absurd h
loMemory PhPostFrames h = absurd h

0 loTRMC : (lo : Phase) -> isJust (decidePhaseLe lo PhPostMemory) = True -> isJust (decidePhaseLe lo PhPostTRMC) = True
loTRMC PhPreDefunc  _ = Refl
loTRMC PhPostDefunc _ = Refl
loTRMC PhPostArrays _ = Refl
loTRMC PhPostMemory _ = Refl
loTRMC PhPostTRMC   h = absurd h
loTRMC PhPostFrames h = absurd h

0 loFrames : (lo : Phase) -> isJust (decidePhaseLe lo PhPostTRMC) = True -> isJust (decidePhaseLe lo PhPostFrames) = True
loFrames PhPreDefunc  _ = Refl
loFrames PhPostDefunc _ = Refl
loFrames PhPostArrays _ = Refl
loFrames PhPostMemory _ = Refl
loFrames PhPostTRMC   _ = Refl
loFrames PhPostFrames h = absurd h

maxNotArrays : Phase -> Bool
maxNotArrays PhPostArrays = False
maxNotArrays _            = True

||| Check that an opcode is allowed to cross `PhPostArrays -> PhPostMemory`
||| without re-running `checkBody` (`OpMemoDelay` and `OpMemoForce` end at
||| `PhPostArrays`).
public export
isMemoFreeOp : Op -> Bool
isMemoFreeOp o = maxNotArrays (opSpec o).window.maxPh

0 hiArrays : (w : PhaseWindow) -> isJust (decidePhaseLe PhPostDefunc w.maxPh) = True ->
             isJust (decidePhaseLe PhPostArrays w.maxPh) = True
hiArrays (MkPhaseWindow _ mx _ (Left eq))          h =
  absurd (replace {p = \x => isJust (decidePhaseLe PhPostDefunc x) = True} eq h)
hiArrays (MkPhaseWindow _ mx _ (Right (Left eq)))  _ = rewrite eq in Refl
hiArrays (MkPhaseWindow _ mx _ (Right (Right eq))) _ = rewrite eq in Refl

0 hiMemory : (w : PhaseWindow) -> maxNotArrays w.maxPh = True ->
             isJust (decidePhaseLe PhPostArrays w.maxPh) = True ->
             isJust (decidePhaseLe PhPostMemory w.maxPh) = True
hiMemory (MkPhaseWindow _ mx _ (Left eq))          _   h =
  absurd (replace {p = \x => isJust (decidePhaseLe PhPostArrays x) = True} eq h)
hiMemory (MkPhaseWindow _ mx _ (Right (Left eq)))  neq _ =
  absurd (replace {p = \x => maxNotArrays x = True} eq neq)
hiMemory (MkPhaseWindow _ mx _ (Right (Right eq))) _   _ = rewrite eq in Refl

0 hiTRMC : (w : PhaseWindow) -> isJust (decidePhaseLe PhPostMemory w.maxPh) = True ->
           isJust (decidePhaseLe PhPostTRMC w.maxPh) = True
hiTRMC (MkPhaseWindow _ mx _ (Left eq))          h =
  absurd (replace {p = \x => isJust (decidePhaseLe PhPostMemory x) = True} eq h)
hiTRMC (MkPhaseWindow _ mx _ (Right (Left eq)))  h =
  absurd (replace {p = \x => isJust (decidePhaseLe PhPostMemory x) = True} eq h)
hiTRMC (MkPhaseWindow _ mx _ (Right (Right eq))) _ = rewrite eq in Refl

0 hiFrames : (w : PhaseWindow) -> isJust (decidePhaseLe PhPostTRMC w.maxPh) = True ->
             isJust (decidePhaseLe PhPostFrames w.maxPh) = True
hiFrames (MkPhaseWindow _ mx _ (Left eq))          h =
  absurd (replace {p = \x => isJust (decidePhaseLe PhPostTRMC x) = True} eq h)
hiFrames (MkPhaseWindow _ mx _ (Right (Left eq)))  h =
  absurd (replace {p = \x => isJust (decidePhaseLe PhPostTRMC x) = True} eq h)
hiFrames (MkPhaseWindow _ mx _ (Right (Right eq))) _ = rewrite eq in Refl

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

0 boolMonoRight : (b0, b1 : Bool) -> (0 e0, e1 : VerifyError) ->
                  (0 step : b0 = True -> b1 = True) ->
                  the (Either VerifyError ()) (if b0 then Right () else Left e0) = the (Either VerifyError ()) (Right ()) ->
                  the (Either VerifyError ()) (if b1 then Right () else Left e1) = the (Either VerifyError ()) (Right ())
boolMonoRight True  _ _ _ step _ = rewrite step Refl in Refl
boolMonoRight False _ _ _ _    h = case h of {}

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
checkPhaseGateUpgrade UpgradeArrays _ (GateAlloc kind) eq with (isJust (decidePhaseLe (allocMinPhase kind) PhPostDefunc)) proof h
  _ | False = case eq of {}
  _ | True  = rewrite loArrays (allocMinPhase kind) h in Refl
checkPhaseGateUpgrade UpgradeTRMC _ (GateAlloc kind) eq with (isJust (decidePhaseLe (allocMinPhase kind) PhPostMemory)) proof h
  _ | False = case eq of {}
  _ | True  = rewrite loTRMC (allocMinPhase kind) h in Refl
checkPhaseGateUpgrade UpgradeFrames _ (GateAlloc kind) eq with (isJust (decidePhaseLe (allocMinPhase kind) PhPostTRMC)) proof h
  _ | False = case eq of {}
  _ | True  = rewrite loFrames (allocMinPhase kind) h in Refl
checkPhaseGateUpgrade _ _ GateNone _ = Refl

export
0 checkNodePhaseUpgrade : {0 ph0, ph1 : Phase} -> PhaseUpgrade ph0 ph1 -> (nd : UOpNode) ->
                          checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()
checkNodePhaseUpgrade (UpgradeRefl _) _ eq = eq
checkNodePhaseUpgrade UpgradeArrays nd eq with (allowedInPhase PhPostDefunc nd.op) proof h0
  _ | False = case eq of {}
  _ | True =
    let w = (opSpec nd.op).window
    in rewrite opAllowedMono PhPostDefunc PhPostArrays nd.op (loArrays w.minPh) (hiArrays w) h0 in
       checkPhaseGateUpgrade UpgradeArrays nd (phaseGate nd.instr) eq
checkNodePhaseUpgrade UpgradeTRMC nd eq with (allowedInPhase PhPostMemory nd.op) proof h0
  _ | False = case eq of {}
  _ | True =
    let w = (opSpec nd.op).window
    in rewrite opAllowedMono PhPostMemory PhPostTRMC nd.op (loTRMC w.minPh) (hiTRMC w) h0 in
       checkPhaseGateUpgrade UpgradeTRMC nd (phaseGate nd.instr) eq
checkNodePhaseUpgrade UpgradeFrames nd eq with (allowedInPhase PhPostTRMC nd.op) proof h0
  _ | False = case eq of {}
  _ | True =
    let w = (opSpec nd.op).window
    in rewrite opAllowedMono PhPostTRMC PhPostFrames nd.op (loFrames w.minPh) (hiFrames w) h0 in
       checkPhaseGateUpgrade UpgradeFrames nd (phaseGate nd.instr) eq

0 checkPhaseGateMemoryMono : (nd : UOpNode) -> (g : PhaseGate) ->
                             checkPhaseGate PhPostArrays nd g = Right () ->
                             checkPhaseGate PhPostMemory nd g = Right ()
checkPhaseGateMemoryMono _ (GateHole mask) eq with (mask /= 0)
  _ | False = Refl
  _ | True  = case eq of {}
checkPhaseGateMemoryMono _ GateOpenHole eq = case eq of {}
checkPhaseGateMemoryMono _ (GateMemo False) _ = Refl
checkPhaseGateMemoryMono _ (GateMemo True)  _ = Refl
checkPhaseGateMemoryMono _ (GateAlloc kind) eq with (isJust (decidePhaseLe (allocMinPhase kind) PhPostArrays)) proof h
  _ | False = case eq of {}
  _ | True  = rewrite loMemory (allocMinPhase kind) h in Refl
checkPhaseGateMemoryMono _ GateNone _ = Refl

export
0 checkNodePhaseMemoryMono : (nd : UOpNode) -> isMemoFreeOp nd.op = True ->
                             checkNodePhase PhPostArrays nd = Right () ->
                             checkNodePhase PhPostMemory nd = Right ()
checkNodePhaseMemoryMono nd mf eq with (allowedInPhase PhPostArrays nd.op) proof h0
  _ | False = case eq of {}
  _ | True =
    rewrite opAllowedMono PhPostArrays PhPostMemory nd.op (loMemory (opSpec nd.op).window.minPh) (hiMemory (opSpec nd.op).window mf) h0 in
    checkPhaseGateMemoryMono nd (phaseGate nd.instr) eq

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
