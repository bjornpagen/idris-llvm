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
              (0 source : SourceGraph chip imports) ->
              (0 pl0, pl1 : Maybe LayoutTable) ->
              (0 p, q : Phase) ->
              (0 before : UIRModule) -> (0 graph : a -> UIRModule) -> Type where
  Revised : {0 source : SourceGraph chip imports} -> (answer : a) ->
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
  StageCtx ColumnsAt     = ()
  StageCtx SimplifyAt    = (HwTarget, OptNotesConfig)
  StageCtx PromoteAt     = RustRegistry
  StageCtx MemoryAt      = (OptNotesConfig, FnId -> Bool, LayoutTable)
  StageCtx TailAt        = (OptNotesConfig, LayoutTable)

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
    AtColumns     : StageSpec hw imports ColumnsAt ()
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
               (0 src : SourceGraph hw imports) ->
               (0 at : Boundary) -> (0 context : StageCtx at) ->
               (0 subject : a) -> (0 before : UIRModule) -> Type where
    Begin : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
            {0 src : SourceGraph hw imports} ->
            {0 at : Boundary} -> {0 context : StageCtx at} ->
            {0 before : UIRModule} ->
            (x : a) ->
            (0 prev : Revision src Nothing (stageLayout at context) PhPreDefunc (stagePhase at) src.input.mod before) ->
            (0 linked : LinkedProof (stagePhase at) imports before) ->
            Start src at context x before

  ||| Sole sealed stage-entry issuer (keeps `Begin` strictly private).
  export
  enterStage : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
               {0 src : SourceGraph hw imports} ->
               {0 at : Boundary} -> {0 ctx : StageCtx at} ->
               {0 before : UIRModule} ->
               (0 spec : StageSpec hw imports at ctx) ->
               (x : a) ->
               (0 prev : Revision src Nothing (stageLayout at ctx) PhPreDefunc (stagePhase at) src.input.mod before) ->
               (0 linked : LinkedProof (stagePhase at) imports before) ->
               Start src at ctx x before
  enterStage _ x prev linked = Begin x prev linked

  public export
  data Taken : (0 _ : a) -> Type where
    Given : (x : a) -> Taken x

  export
  takeInput : (1 job : Start src at context subject before) -> (Taken subject -> r) -> r
  takeInput (Begin x _ _) use = use (Given x)
