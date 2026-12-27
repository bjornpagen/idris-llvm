-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass

import public Front
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.Layout
import public UOp.Pass.Sweep
import UOp.TargetProofs

%default total

-- The receiving stage fixes the placement and the projection of the answer.
public export
data Change : {0 chip : HwTarget} -> {0 imports : RustRegistry} ->
              (0 source : SourceGraph chip imports) -> (0 place : Maybe LayoutTable) -> (0 p, q : Phase) ->
              (0 before : UIRModule) -> (0 graph : a -> UIRModule) -> Type where
  Revised : {0 source : SourceGraph chip imports} -> (answer : a) ->
            (0 meaning : Revision source place p q before (graph answer)) ->
            Change source place p q before graph

namespace Pipeline
  public export
  data Boundary = StartInline | TransitionsAt | ColumnsAt | SimplifyAt
                | PromoteAt | MemoryAt | TailAt

  export
  data Start : (0 at : Boundary) -> (0 context : c) -> (0 subject : a) -> Type where
    Begin : (0 at : Boundary) -> (0 context : c) -> (x : a) -> Start at context x

  public export
  data Taken : a -> Type where
    Given : (x : a) -> Taken x

  export
  takeInput : (1 job : Start at context subject) -> (Taken subject -> r) -> r
  takeInput (Begin _ _ x) use = use (Given x)

-- Only the producing namespace can submit a body or a group. The
-- operation consumes its actual input, including any observed facts.
namespace Inline
  public export
  data InlineTask = CleanBody | OpenClone | FoldFields | FoldSwitches | InlineMemos

  export
  data InlineEdit : (0 task : InlineTask) -> Type where
    InlinedBody : FnGraph -> (1 token : ()) -> InlineEdit task

  export
  finishInline : (1 edit : InlineEdit task) -> (FnGraph -> a) -> a
  finishInline (InlinedBody g ()) k = k g

namespace Defunc
  export
  data ClosureWork : Type -> Type where
    ForClosures : a -> ClosureWork a

  export
  fromClosures : (1 work : ClosureWork a) -> (a -> b) -> b
  fromClosures (ForClosures group) k = k group

namespace FoldWorker
  export
  data FoldProjection : Type -> Type where
    ProjectFold : a -> FoldProjection a

  export
  fromProjection : (1 work : FoldProjection a) -> (a -> b) -> b
  fromProjection (ProjectFold row) k = k row

namespace Borrow
  export
  data Retirement : Type -> Type where
    RetireForBorrow : a -> Retirement a

  export
  fromBorrow : (1 work : Retirement a) -> (a -> b) -> b
  fromBorrow (RetireForBorrow rows) k = k rows

namespace FoldPlan
  export
  data Requested : Type -> Type where
    RequestFold : a -> Requested a

  export
  fromRequest : (1 work : Requested a) -> (a -> b) -> b
  fromRequest (RequestFold reading) k = k reading

  export
  data Participants : Type -> Type where
    RetireProjected : a -> Participants a

  export
  fromFolds : (1 work : Participants a) -> (a -> b) -> b
  fromFolds (RetireProjected rows) k = k rows

namespace Suspension
  export
  data DelayWork : Type -> Type where
    ForDelays : a -> DelayWork a

  export
  fromDelays : (1 work : DelayWork a) -> (a -> b) -> b
  fromDelays (ForDelays group) k = k group

namespace StrWriter
  export
  data WriterEdit : Type -> Type where
    WriterBody : p -> FnGraph -> WriterEdit p

  export
  finishWriter : (1 edit : WriterEdit p) -> (p -> FnGraph -> a) -> a
  finishWriter (WriterBody facts g) k = k facts g

namespace Rewrite
  export
  data RewriteEdit : Type -> Type -> Type where
    ExpandedBody : FnGraph -> RewriteEdit p FnGraph
    RewrittenBody : p -> FnGraph -> RewriteEdit p (FnGraph, Nat)

  export
  finishRewrite : (1 edit : RewriteEdit p result) -> (FnGraph -> FnGraph) ->
                  (p -> FnGraph -> (FnGraph, Nat)) -> result
  finishRewrite (ExpandedBody g) compact _ = compact g
  finishRewrite (RewrittenBody facts g) _ sink = sink facts g
