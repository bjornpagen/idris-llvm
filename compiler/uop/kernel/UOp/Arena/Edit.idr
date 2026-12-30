-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Certified substitutions and the laws of single-function graph edits.
module UOp.Arena.Edit

import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Arena.Body
import UOp.Arena.Declare
import UOp.Arena.Error
import UOp.Arena.Graph
import UOp.Arena.Index
import UOp.Bits
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Types

%default total

-- Closed lawful body-edit algebra anchored to verified `CheckedBody`s.
-- Every replacement requires a proved law over the exact old and new graphs —
-- never signature equality alone.
public export
record AddZeroRequest where
  constructor MkAddZeroRequest
  reqAddId  : UOpId
  reqKeepId : UOpId

public export
rewriteBatchNodes : ById UOpId UOpId -> List UOpNode -> List UOpNode
rewriteBatchNodes _ [] = []
rewriteBatchNodes subst (nd :: ns) =
  case atId nd.nodeId subst of
    Just _  => rewriteBatchNodes subst ns
    Nothing => withNodeSrc nd (remapSrc (\u => fromMaybe u (atId u subst)) nd.src)
               :: rewriteBatchNodes subst ns

public export
applyAddZeroBatch : ById UOpId UOpId -> FnGraph -> FnGraph
applyAddZeroBatch subst fg = { nodes := rewriteBatchNodes subst fg.nodes } fg

export
0 addZeroBatchSignature : (subst : ById UOpId UOpId) -> (fg : FnGraph) ->
                          graphSignature (applyAddZeroBatch subst fg) = graphSignature fg
addZeroBatchSignature _ (MkFnGraph _ _ _ _ _ _) = Refl

||| Sealed batch certificate minted solely by `admitAddZeroBatchMeasured`.
export
data AddZeroBatchSite : (0 ph : Phase) -> (0 ds : Declarations) -> (0 cb : CheckedBody ph ds) -> Type where
  MkAddZeroBatchSite :
    {0 ph : Phase} -> {0 ds : Declarations} -> {0 cb : CheckedBody ph ds} ->
    (subst : ById UOpId UOpId) -> AddZeroBatchSite ph ds cb

||| Closed, sealed family of lawful single-function graph edits.
||| Constructors are strictly private; callers can build laws only through
||| composition and `admitAddZeroBatchMeasured` / `admitAddZeroBatch`.
export
data BodyLaw : (0 ph : Phase) -> (0 before, after : FnGraph) -> Type where
  LawRefl         : {0 f : FnGraph} -> BodyLaw ph f f
  LawSeq          : {0 a, mid, b : FnGraph} ->
                    (0 first : BodyLaw ph a mid) -> (0 second : BodyLaw ph mid b) ->
                    BodyLaw ph a b
  LawAddZeroBatch : {0 ds : Declarations} -> {0 cb : CheckedBody ph ds} ->
                    (0 subst : ById UOpId UOpId) ->
                    (0 batch : AddZeroBatchSite ph ds cb) ->
                    BodyLaw ph (checkedGraph cb) (applyAddZeroBatch subst (checkedGraph cb))

export
0 lawSeq : {0 ph : Phase} -> {0 a, b, c : FnGraph} ->
           (0 _ : BodyLaw ph a b) -> (0 _ : BodyLaw ph b c) -> BodyLaw ph a c
lawSeq = LawSeq

export
0 lawSignature : {0 ph : Phase} -> {0 f, g : FnGraph} -> BodyLaw ph f g ->
                 graphSignature g = graphSignature f
lawSignature LawRefl = Refl
lawSignature (LawSeq a b) = trans (lawSignature b) (lawSignature a)
lawSignature (LawAddZeroBatch subst _) = addZeroBatchSignature subst _

public export
record LawfulGraphEdit (0 ph : Phase) (0 before : FnGraph) where
  constructor MkLawfulGraphEdit
  after : FnGraph
  0 law : BodyLaw ph before after

checkAddZeroSite : {0 ph : Phase} -> {0 ds : Declarations} -> (cb : CheckedBody ph ds) ->
                   (req : AddZeroRequest) -> Either VerifyError (UOpId, UOpId)
checkAddZeroSite cb req = do
  Just nd <- pure (bodyNode cb req.reqAddId) | Nothing => Left (ErrMissingNode req.reqAddId)
  unless (nd.nodeId == req.reqAddId) (Left (ErrMissingNode req.reqAddId))
  when (req.reqKeepId == nd.nodeId) (Left (ErrTypeMismatch req.reqAddId (TCRInvalidOp nd.op [nd.ty] nd.ty)))
  Just kDef <- pure (bodyDef cb req.reqKeepId) | Nothing => Left (ErrMissingNode req.reqKeepId)
  when (bodyHasPosition cb nd.nodeId) (Left (ErrFloatingStmt nd.op nd.nodeId))
  case (nd.ty, nd.instr, nd.src) of
    (TInt w s, InstAlu AluAdd, [x, y]) => do
      unless (defTy kDef == TInt w s) (Left (ErrTypeMismatch nd.nodeId (TCRInvalidOp nd.op [defTy kDef] nd.ty)))
      if (x == req.reqKeepId && isZeroConst w s y) || (y == req.reqKeepId && isZeroConst w s x)
        then Right (nd.nodeId, req.reqKeepId)
        else Left (ErrTypeMismatch nd.nodeId (TCRInvalidOp nd.op [nd.ty, nd.ty] nd.ty))
    _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidOp nd.op [] nd.ty))
  where
    isZeroConst : Width -> Signedness -> UOpId -> Bool
    isZeroConst w s u = case bodyNode cb u of
      Just z => case (z.ty, z.instr) of
        (TInt zw zs, InstConst (CBits cw cs raw)) =>
          z.nodeId == u && zw == w && zs == s && cw == w && cs == s && maskBits w raw == 0
        _ => False
      Nothing => False

record CompressState (0 cap : Nat) where
  constructor MkCompressState
  remEdges  : SM.SortedMap UOpId UOpId
  memoMap   : SM.SortedMap UOpId UOpId
  remBudget : Nat
  0 withinCap : LTE remBudget cap

cacheTrail : List UOpId -> UOpId -> SM.SortedMap UOpId UOpId -> SM.SortedMap UOpId UOpId
cacheTrail [] _ memo = memo
cacheTrail (x :: xs) root memo = cacheTrail xs root (SM.insert x root memo)

compressFrom : {0 cap : Nat} -> (rem : SM.SortedMap UOpId UOpId) ->
               (memo : SM.SortedMap UOpId UOpId) ->
               (budget : Nat) -> (0 ok : LTE budget cap) ->
               (active : SS.SortedSet UOpId) -> (trail : List UOpId) -> (u : UOpId) ->
               Either VerifyError (UOpId, CompressState cap)
compressFrom rem memo budget ok active trail u =
  case SM.lookup u memo of
    Just rt => Right (rt, MkCompressState rem (cacheTrail trail rt memo) budget ok)
    Nothing =>
      if SS.contains u active
        then Left (ErrCyclicPureDag u)
        else case SM.lookup u rem of
          Nothing => Right (u, MkCompressState rem (cacheTrail trail u memo) budget ok)
          Just next => case budget of
            Z   => Left (ErrCyclicPureDag u)
            S b => compressFrom (SM.delete u rem) memo b (lteSuccLeft ok)
                                (SS.insert u active) (u :: trail) next

||| Separate work metrics reported by `admitAddZeroBatchMeasured` so callers
||| can distinguish input-edge compression visits and body rebuilds from output
||| node count.
public export
record BatchEditMetrics where
  constructor MkBatchEditMetrics
  inputEdgeVisits, bodyRebuilds : Nat

public export
emptyBatchMetrics : BatchEditMetrics
emptyBatchMetrics = MkBatchEditMetrics 0 0

public export
addBatchMetrics : BatchEditMetrics -> BatchEditMetrics -> BatchEditMetrics
addBatchMetrics a b = MkBatchEditMetrics (a.inputEdgeVisits + b.inputEdgeVisits) (a.bodyRebuilds + b.bodyRebuilds)

public export
record MeasuredBatchEdit (0 ph : Phase) (0 before : FnGraph) where
  constructor MkMeasuredBatchEdit
  edit    : LawfulGraphEdit ph before
  metrics : BatchEditMetrics

||| Sole checked batched producer for `LawAddZeroBatch` (shared by HB2 05 and 08).
||| Validates every request in O(1) against `cb`, compresses the entire mapping
||| in one shared-budget memoized pass (each edge expanded at most once across
||| all `k` rows, immediate `SS.SortedSet` cycle refusal), and applies ONE fused
||| graph traversal (`rewriteBatchNodes`) per touched body.
export
admitAddZeroBatchMeasured : {0 ph : Phase} -> {0 ds : Declarations} ->
                            (cb : CheckedBody ph ds) -> (reqs : List AddZeroRequest) ->
                            Either VerifyError (MeasuredBatchEdit ph (checkedGraph cb))
admitAddZeroBatchMeasured cb [] =
  Right (MkMeasuredBatchEdit (MkLawfulGraphEdit (checkedGraph cb) LawRefl) emptyBatchMetrics)
admitAddZeroBatchMeasured cb reqs@(_ :: _) = do
  (ids, edges) <- validateList reqs SM.empty
  let cap = length ids
      st0 = MkCompressState edges SM.empty cap reflexive
  (pairs, stFinal) <- compressList st0 ids
  let table = byIdFromPairsWithSize cap pairs
      visits = minus cap stFinal.remBudget
  Right (MkMeasuredBatchEdit
          (MkLawfulGraphEdit (applyAddZeroBatch table (checkedGraph cb))
            (LawAddZeroBatch table (MkAddZeroBatchSite table)))
          (MkBatchEditMetrics visits 1))
  where
    validateList : List AddZeroRequest -> SM.SortedMap UOpId UOpId ->
                   Either VerifyError (List UOpId, SM.SortedMap UOpId UOpId)
    validateList [] edges = Right ([], edges)
    validateList (q :: qs) edges = case SM.lookup q.reqAddId edges of
      Just _ => Left (ErrDuplicateNodeId q.reqAddId)
      Nothing => do
        (addId, keepId) <- checkAddZeroSite cb q
        (rest, edges') <- validateList qs (SM.insert addId keepId edges)
        Right (addId :: rest, edges')

    compressList : {0 cap : Nat} -> CompressState cap -> List UOpId ->
                   Either VerifyError (List (UOpId, UOpId), CompressState cap)
    compressList st [] = Right ([], st)
    compressList st (u :: us) = do
      (rt, st1) <- compressFrom st.remEdges st.memoMap st.remBudget st.withinCap SS.empty [] u
      (more, st2) <- compressList st1 us
      Right ((u, rt) :: more, st2)

export
admitAddZeroBatch : {0 ph : Phase} -> {0 ds : Declarations} ->
                    (cb : CheckedBody ph ds) -> (reqs : List AddZeroRequest) ->
                    Either VerifyError (LawfulGraphEdit ph (checkedGraph cb))
admitAddZeroBatch cb reqs = map (.edit) (admitAddZeroBatchMeasured cb reqs)
