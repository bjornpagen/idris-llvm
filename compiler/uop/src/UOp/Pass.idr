-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass

import public Front
import UOp.Arena
import UOp.ExtSym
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

  ||| Exact context, layout placement, and phase required at each stage entry.
  ||| Post-layout stages (`AtMemory`, `AtTail`) require the single runtime
  ||| `LayoutPlan` issued once at `CrossLayout`.
  public export
  data StageSpec : (at : Boundary) -> {0 c : Type} -> (0 ctx : c) ->
                   (0 pl : Maybe LayoutTable) -> (0 p : Phase) -> Type where
    AtStartInline : (cfg : OptNotesConfig) -> StageSpec StartInline cfg Nothing PhPostDefunc
    AtTransitions : StageSpec TransitionsAt () Nothing PhPostDefunc
    AtColumns     : StageSpec ColumnsAt () Nothing PhPostDefunc
    AtSimplify    : (hw : HwTarget) -> (cfg : OptNotesConfig) ->
                    StageSpec SimplifyAt (hw, cfg) Nothing PhPostArrays
    AtPromote     : (imports : RustRegistry) -> StageSpec PromoteAt imports Nothing PhPostArrays
    AtMemory      : (cfg : OptNotesConfig) -> (protect : FnId -> Bool) ->
                    (layouts : LayoutTable) -> (plan : LayoutPlan layouts) ->
                    (0 planExact : buildLayoutPlan layouts = Right plan) ->
                    StageSpec MemoryAt (cfg, protect, layouts) (Just layouts) PhPostArrays
    AtTail        : (cfg : OptNotesConfig) -> (layouts : LayoutTable) ->
                    (plan : LayoutPlan layouts) ->
                    (0 planExact : buildLayoutPlan layouts = Right plan) ->
                    StageSpec TailAt (cfg, layouts) (Just layouts) PhPostMemory

  export
  data Start : (0 at : Boundary) -> (0 context : c) -> (0 subject : a) -> Type where
    Begin : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
            {0 src : SourceGraph hw imports} ->
            {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 before : UIRModule} ->
            (0 at : Boundary) -> (0 context : c) -> (x : a) ->
            (0 proj : a -> UIRModule) ->
            (0 prev : Revision src Nothing pl PhPreDefunc p src.input.mod before) ->
            (0 matchMod : proj x = before) ->
            (0 linked : LinkedProof p imports before) ->
            Start at context x

  ||| Sole sealed stage-entry issuer (keeps `Begin` strictly private).
  export
  enterStage : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
               {0 src : SourceGraph hw imports} ->
               {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 before : UIRModule} ->
               {0 c : Type} -> {0 ctx : c} -> {0 at : Boundary} ->
               (spec : StageSpec at ctx pl p) ->
               (x : a) ->
               (0 proj : a -> UIRModule) ->
               (0 prev : Revision src Nothing pl PhPreDefunc p src.input.mod before) ->
               (0 matchMod : proj x = before) ->
               (0 linked : LinkedProof p imports before) ->
               Start at ctx x
  enterStage _ x proj prev matchMod linked = Begin _ _ x proj prev matchMod linked

  public export
  data Taken : (0 _ : a) -> Type where
    Given : (x : a) -> Taken x

  export
  takeInput : (1 job : Start at context subject) -> (Taken subject -> r) -> r
  takeInput (Begin _ _ x _ _ _ _) use = use (Given x)

  public export
  data StageEvidence : (0 at : Boundary) -> (0 _ : a) -> Type where
    Evidenced : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                {0 src : SourceGraph hw imports} ->
                {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 before : UIRModule} ->
                (x : a) ->
                (0 proj : a -> UIRModule) ->
                (0 prev : Revision src Nothing pl PhPreDefunc p src.input.mod before) ->
                (0 matchMod : proj x = before) ->
                (0 linked : LinkedProof p imports before) ->
                StageEvidence at x

  export
  takeStage : (1 job : Start at context subject) -> (StageEvidence at subject -> r) -> r
  takeStage (Begin _ _ x proj prev matchMod linked) use =
    use (Evidenced x proj prev matchMod linked)
