-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Front

import Data.List
import Data.List.Quantifiers
import Hash.KT128
import Idris.Snapshot
import UOp.Arena
import UOp.ExtSym
import UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Wire
import Concurrent.Process

%default total

-- Two conversions selecting the same value still have distinct ordinals.
public export
record Discharge where
  constructor Forwarded
  site : (FnId, RegionId, Nat, UOpId)
  home : FnId
  law : Lazy (List Bits8)

public export
record Interpretation where
  constructor Interpreted
  producers : List (String, Bits64, Bits64, Bits64, Bits64)
  uses : List Discharge

export
producerKeys : CheckedWorld -> List (String, Bits64, Bits64, Bits64, Bits64)
producerKeys w = map (mapSnd toWordsLE) (worldInputs w)

public export
PlacedAt : (FnId -> Either WireError FnId) -> Discharge -> Type
PlacedAt place u = place (fst u.site) = Right u.home

public export
data RequestUse = Save | Revalidate

public export
data Delivery = RequestOnly | GenerateCode (Maybe (RequestUse, String))

-- Array LLVM and managed LLVM have different entry and storage contracts.
public export
data EmitKind = EmitExe | EmitObj | EmitLlvm | EmitAsm | EmitUir | EmitMetal | EmitPtx
              | EmitKernel KernelSource KernelOrder

public export
machineOutput : EmitKind -> Bool
machineOutput EmitExe = True
machineOutput EmitObj = True
machineOutput EmitLlvm = True
machineOutput EmitAsm = True
machineOutput _ = False

-- Retain the identity of the admission, including non-serializable
-- inputs. The runtime only needs the selected execution fields.
public export
data Origin : Type where
  BoundInputs : {0 t : Type} -> (0 value : t) -> Origin

-- A compiler process grant is distinct from any execution domain
-- requested by the program itself. Neither can imply the other.
public export
record Execution where
  constructor Requested
  units : Nat
  tools : Maybe ProcessBudget
  checked : Bool
  improve : Bool
  debug : Bool
  thin : Bool
  rules : List String
  providers : List String
  artifact : EmitKind
  programName : String
  delivery : Delivery
  0 binding : Origin

-- Only Front.Lower can issue a source. A linked module alone establishes
-- nothing about its producer. Never retain the checker context in a plan.
namespace Lower
  export
  data Admission : ImageKind -> VerifiedModule PhPreDefunc imports -> Interpretation -> Type where
    Issued : (0 world : CheckedWorld) -> (0 fromWorld : facts.producers = producerKeys world) ->
             (0 raw : UIRModule) -> (0 place : FnId -> Either WireError FnId) ->
             (0 numbering : numbered raw = Right (checked.mod, place)) ->
             (0 labels : distinctLabels checked.mod.fns = Right ()) ->
             (0 root : FnGraph) ->
             (0 entry : imageEntry image checked.mod.entry id (find (\f => f.fnId == checked.mod.entry) checked.mod.fns) = Right root) ->
             (0 sites : All (PlacedAt place) facts.uses) -> Admission image checked facts

  export
  data SourceGraph : (0 hw : HwTarget) -> (0 imports : RustRegistry) -> Type where
    Translated : Execution -> (image : ImageKind) -> String -> (checked : VerifiedModule PhPreDefunc imports) ->
                 (facts : Interpretation) -> (0 issued : Admission image checked facts) -> SourceGraph hw imports

  export (.intent) : SourceGraph hw imports -> Execution
  (.intent) (Translated intent _ _ _ _ _) = intent
  export (.product) : SourceGraph hw imports -> ImageKind
  (.product) (Translated _ image _ _ _ _) = image
  export (.origin) : SourceGraph hw imports -> String
  (.origin) (Translated _ _ path _ _ _) = path
  export (.input) : SourceGraph hw imports -> VerifiedModule PhPreDefunc imports
  (.input) (Translated _ _ _ graph _ _) = graph
  export (.interpretation) : SourceGraph hw imports -> Interpretation
  (.interpretation) (Translated _ _ _ _ facts _) = facts
