-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass

import Data.Singleton
import UOp.Pass.Carrier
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
  StageSubject MemoryAt    _       = Demands
  StageSubject _           _       = UIRModule

  public export
  stageGraph : (at : Boundary) -> StageSubject at imports -> UIRModule
  stageGraph StartInline p = programModule p
  stageGraph MemoryAt    d = demandProgram d
  stageGraph TransitionsAt m = m
  stageGraph ColumnsAt     m = m
  stageGraph SimplifyAt    m = m
  stageGraph PromoteAt     m = m
  stageGraph TailAt        m = m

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
  settings : StageSpec hw imports at ctx -> Singleton ctx
  settings (AtStartInline cfg) = Val cfg
  settings AtTransitions = Val ()
  settings (AtColumns chip) = Val chip
  settings (AtSimplify chip cfg) = Val (chip, cfg)
  settings (AtPromote reg) = Val reg
  settings (AtMemory cfg protect lay _ _) = Val (cfg, protect, lay)
  settings (AtTail cfg lay _ _) = Val (cfg, lay)

  public export
  record ErasedLink (0 p : Type) where
    constructor KeepLink
    0 evidence : p

  public export
  0 StageLink : (at : Boundary) -> (0 p : Type) -> Type
  StageLink MemoryAt p = ErasedLink p
  StageLink _ p = p

  export
  data Start : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
               (0 src : Subject hw imports) ->
               (0 at : Boundary) -> (0 context : StageCtx at) ->
               (0 subject : StageSubject at imports) -> Type where
    Begin : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
            {0 src : Subject hw imports} ->
            {0 at : Boundary} -> {0 context : StageCtx at} ->
            (spec : StageSpec hw imports at context) ->
            (x : StageSubject at imports) ->
            (0 prev : Revision src Nothing (stageLayout at context) PhPreDefunc (stagePhase at) src.input.mod (stageGraph at x)) ->
            (linked : StageLink at (LinkedProof (stagePhase at) imports (stageGraph at x))) ->
            Start src at context x

  public export
  data RoutedPolicy : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                      (0 src : Subject hw imports) -> (0 d : Demands) -> (0 protect : FnId -> Bool) -> Type where
    RoutedBy : {0 src : Subject hw imports} -> {0 calls : PromotedCalls imports} -> {0 d : Demands} ->
               (0 returns : DirectReturns src calls d) -> RoutedPolicy src d (isDirectTransfer returns)

  public export
  data AfterReuse : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
           (0 src : Subject hw imports) -> (0 table : LayoutTable) -> (0 output : UIRModule) ->
           (0 path : Revision src Nothing (Just table) PhPreDefunc PhPostMemory src.input.mod output) -> Type where
    ReuseEnd : {0 src : Subject hw imports} -> {0 m,n : UIRModule} -> {0 t : LayoutTable} ->
       (0 pre : Revision src Nothing (Just t) PhPreDefunc PhPostMemory src.input.mod m) ->
       (0 step : StageEvidence src (Just t) (Just t) PhPostMemory PhPostMemory m n) ->
       AfterReuse src t n (compose pre (recordStep step))

  public export
  0 PermitEntry : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                    (0 src : Subject hw imports) -> (at : Boundary) -> (c : StageCtx at) ->
                    (x : StageSubject at imports) ->
                    (0 prev : Revision src Nothing (stageLayout at c) PhPreDefunc (stagePhase at) src.input.mod (stageGraph at x)) -> Type
  PermitEntry src MemoryAt (_, p, _) d _ = RoutedPolicy src d p
  PermitEntry src TailAt (_, t) m h = AfterReuse src t m h
  PermitEntry _ _ _ _ _ = ()

  ||| Sole sealed stage-entry issuer (keeps `Begin` strictly private).
  export
  enterStage : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
               {0 src : Subject hw imports} ->
               {0 at : Boundary} -> {0 ctx : StageCtx at} ->
               (spec : StageSpec hw imports at ctx) ->
               (x : StageSubject at imports) ->
               (0 prev : Revision src Nothing (stageLayout at ctx) PhPreDefunc (stagePhase at) src.input.mod (stageGraph at x)) ->
               (linked : StageLink at (LinkedProof (stagePhase at) imports (stageGraph at x))) ->
               {auto 0 licence : PermitEntry src at ctx x prev} ->
               Start src at ctx x
  enterStage spec x prev linked = Begin spec x prev linked

  export
  takeInput : {0 src : Subject hw imports} -> {0 at : Boundary} ->
              {0 context : StageCtx at} -> {0 subject : StageSubject at imports} ->
              (0 result : StageSubject at imports -> Type) ->
              (1 job : Start src at context subject) ->
              ((spec : StageSpec hw imports at context) ->
               (x : StageSubject at imports) ->
               (0 prev : Revision src Nothing (stageLayout at context) PhPreDefunc (stagePhase at) src.input.mod (stageGraph at x)) ->
               StageLink at (LinkedProof (stagePhase at) imports (stageGraph at x)) -> result x) ->
              result subject
  takeInput _ (Begin spec x prev linked) use = use spec x prev linked
