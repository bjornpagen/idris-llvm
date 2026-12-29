-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass

import public Front
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.Layout
import UOp.Pass.OptNotes
import public UOp.Pass.Sweep
import public UOp.TargetProofs

%default total

-- The receiving stage fixes the before/after layout placement and the
-- projection of the answer. Only a Revision can install a changed program.
public export
data Change : {0 chip : HwTarget} -> {0 imports : RustRegistry} ->
              (0 source : Subject chip imports) ->
              (0 pl0, pl1 : Maybe LayoutTable) ->
              (0 p, q : Phase) ->
              (0 before : UIRModule) -> (0 graph : a -> UIRModule) -> Type where
  Revised : {0 source : Subject chip imports} -> (answer : a) ->
            (0 meaning : Revision source pl0 pl1 p q before (graph answer)) ->
            Change source pl0 pl1 p q before graph

namespace Pipeline
  public export
  data Boundary = StartInline | TransitionsAt | ColumnsAt | SimplifyAt
                | PromoteAt | MemoryAt | TailAt

  public export
  StageCtx : Boundary -> Type
  StageCtx StartInline   = OptNotesConfig
  StageCtx TransitionsAt = ()
  StageCtx ColumnsAt     = HwTarget
  StageCtx SimplifyAt    = (HwTarget, OptNotesConfig)
  StageCtx PromoteAt     = RustRegistry
  StageCtx MemoryAt      = (OptNotesConfig, FnId -> Bool, LayoutTable)
  StageCtx TailAt        = (OptNotesConfig, LayoutTable)

  public export
  StageSubject : Boundary -> RustRegistry -> Type
  StageSubject StartInline imports = Program PhPostDefunc imports
  StageSubject (MemoryAt)  _       = Demands
  StageSubject _           _       = UIRModule

  public export
  stageGraph : (at : Boundary) -> StageSubject at imports -> UIRModule
  stageGraph StartInline p = programModule p
  stageGraph MemoryAt    d = demandProgram d
  stageGraph _           m = m

  public export
  stageLayout : (at : Boundary) -> StageCtx at -> Maybe LayoutTable
  stageLayout StartInline   _               = Nothing
  stageLayout TransitionsAt _               = Nothing
  stageLayout ColumnsAt     _               = Nothing
  stageLayout SimplifyAt    _               = Nothing
  stageLayout PromoteAt     _               = Nothing
  stageLayout MemoryAt      (_, _, layouts) = Just layouts
  stageLayout TailAt        (_, layouts)    = Just layouts

  public export
  stagePhase : Boundary -> Phase
  stagePhase StartInline   = PhPostDefunc
  stagePhase TransitionsAt = PhPostDefunc
  stagePhase ColumnsAt     = PhPostDefunc
  stagePhase SimplifyAt    = PhPostArrays
  stagePhase PromoteAt     = PhPostArrays
  stagePhase MemoryAt      = PhPostArrays
  stagePhase TailAt        = PhPostMemory

  ||| Exact target, import registry, context, layout placement, and phase
  ||| required at each stage entry. Target and registry are tied to `src`.
  ||| Post-layout stages (`AtMemory`, `AtTail`) require the single runtime
  ||| `LayoutPlan` issued once at `CrossLayout`.
  public export
  data StageSpec : (0 hw : HwTarget) -> (0 imports : RustRegistry) ->
                   (at : Boundary) -> (0 ctx : StageCtx at) -> Type where
    AtStartInline : (cfg : OptNotesConfig) -> StageSpec hw imports StartInline cfg
    AtTransitions : StageSpec hw imports TransitionsAt ()
    AtColumns     : (hw : HwTarget) -> StageSpec hw imports ColumnsAt hw
    AtSimplify    : (hw : HwTarget) -> (cfg : OptNotesConfig) ->
                    StageSpec hw imports SimplifyAt (hw, cfg)
    AtPromote     : (imports : RustRegistry) -> StageSpec hw imports PromoteAt imports
    AtMemory      : (cfg : OptNotesConfig) -> (protect : FnId -> Bool) ->
                    (layouts : LayoutTable) -> (plan : LayoutPlan layouts) ->
                    (0 planExact : buildLayoutPlan layouts = Right plan) ->
                    StageSpec hw imports MemoryAt (cfg, protect, layouts)
    AtTail        : (cfg : OptNotesConfig) -> (layouts : LayoutTable) ->
                    (plan : LayoutPlan layouts) ->
                    (0 planExact : buildLayoutPlan layouts = Right plan) ->
                    StageSpec hw imports TailAt (cfg, layouts)

  export
  data Start : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
               (0 src : Subject hw imports) ->
               (0 at : Boundary) -> (0 context : StageCtx at) ->
               (0 subject : StageSubject at imports) -> Type where
    Begin : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
            {0 src : Subject hw imports} ->
            {0 at : Boundary} -> {0 context : StageCtx at} ->
            {0 subject : StageSubject at imports} ->
            (spec : StageSpec hw imports at context) ->
            (x : StageSubject at imports) ->
            (0 same : x = subject) ->
            (0 prev : Revision src Nothing (stageLayout at context) PhPreDefunc (stagePhase at) src.input.mod (stageGraph at subject)) ->
            (linked : LinkedProof (stagePhase at) imports (stageGraph at subject)) ->
            Start src at context subject

  ||| Sole sealed stage-entry issuer (keeps `Begin` strictly private).
  export
  enterStage : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
               {0 src : Subject hw imports} ->
               {0 at : Boundary} -> {0 ctx : StageCtx at} ->
               (spec : StageSpec hw imports at ctx) ->
               (x : StageSubject at imports) ->
               (0 prev : Revision src Nothing (stageLayout at ctx) PhPreDefunc (stagePhase at) src.input.mod (stageGraph at x)) ->
               (linked : LinkedProof (stagePhase at) imports (stageGraph at x)) ->
               Start src at ctx x
  enterStage spec x prev linked = Begin spec x Refl prev linked

  export
  data Taken : (0 hw : HwTarget) -> (0 imports : RustRegistry) ->
               (0 at : Boundary) -> (0 context : StageCtx at) ->
               (0 subject : StageSubject at imports) -> Type where
    Given : (spec : StageSpec hw imports at context) ->
            (x : StageSubject at imports) ->
            (0 same : x = subject) ->
            (linked : LinkedProof (stagePhase at) imports (stageGraph at subject)) ->
            Taken hw imports at context subject

  export
  stageSpec : Taken hw imports at context subject -> StageSpec hw imports at context
  stageSpec (Given spec _ _ _) = spec

  export
  stageSubject : Taken hw imports at context subject -> Subset (StageSubject at imports) (\x => x = subject)
  stageSubject (Given _ x same _) = Element x same

  export
  stageLinked : Taken hw imports at context subject -> LinkedProof (stagePhase at) imports (stageGraph at subject)
  stageLinked (Given _ _ _ linked) = linked

  export
  takeInput : (1 job : Start {hw} {imports} src at context subject) ->
              (Taken hw imports at context subject -> r) -> r
  takeInput (Begin spec x same _ linked) use = use (Given spec x same linked)
