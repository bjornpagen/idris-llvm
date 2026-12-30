-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked batched add-zero graph substitutions.
module UOp.Arena.Edit

import Data.List
import Data.Maybe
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

record CompressState where
  constructor MkCompressState
  remEdges  : SM.SortedMap UOpId UOpId
  memoMap   : SM.SortedMap UOpId UOpId
  remBudget : Nat

cacheTrail : List UOpId -> UOpId -> SM.SortedMap UOpId UOpId -> SM.SortedMap UOpId UOpId
cacheTrail [] _ memo = memo
cacheTrail (x :: xs) root memo = cacheTrail xs root (SM.insert x root memo)

compressFrom : (rem : SM.SortedMap UOpId UOpId) ->
               (memo : SM.SortedMap UOpId UOpId) ->
               (budget : Nat) ->
               (active : SS.SortedSet UOpId) -> (trail : List UOpId) -> (u : UOpId) ->
               Either VerifyError (UOpId, CompressState)
compressFrom rem memo budget active trail u =
  case SM.lookup u memo of
    Just rt => Right (rt, MkCompressState rem (cacheTrail trail rt memo) budget)
    Nothing =>
      if SS.contains u active
        then Left (ErrCyclicPureDag u)
        else case SM.lookup u rem of
          Nothing => Right (u, MkCompressState rem (cacheTrail trail u memo) budget)
          Just next => case budget of
            Z   => Left (ErrCyclicPureDag u)
            S b => compressFrom (SM.delete u rem) memo b (SS.insert u active) (u :: trail) next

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
record MeasuredBatchEdit where
  constructor MkMeasuredBatchEdit
  after   : FnGraph
  metrics : BatchEditMetrics

||| Checked batched add-zero editor (shared by CPU rewrites 05 and GPU 08).
||| Validates every request in O(1) against `cb`, compresses the mapping in
||| one budgeted memoized pass (immediate `SS.SortedSet` cycle refusal), and
||| applies ONE fused graph traversal (`rewriteBatchNodes`) per touched body.
export
admitAddZeroBatchMeasured : {0 ph : Phase} -> {0 ds : Declarations} ->
                            (cb : CheckedBody ph ds) -> (reqs : List AddZeroRequest) ->
                            Either VerifyError MeasuredBatchEdit
admitAddZeroBatchMeasured cb [] =
  Right (MkMeasuredBatchEdit (checkedGraph cb) emptyBatchMetrics)
admitAddZeroBatchMeasured cb reqs@(_ :: _) = do
  (ids, edges) <- validateList reqs SM.empty
  let cap = length ids
      st0 = MkCompressState edges SM.empty cap
  (pairs, stFinal) <- compressList st0 ids
  let table = byIdFromPairsWithSize cap pairs
      visits = minus cap stFinal.remBudget
  Right (MkMeasuredBatchEdit (applyAddZeroBatch table (checkedGraph cb)) (MkBatchEditMetrics visits 1))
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

    compressList : CompressState -> List UOpId ->
                   Either VerifyError (List (UOpId, UOpId), CompressState)
    compressList st [] = Right ([], st)
    compressList st (u :: us) = do
      (rt, st1) <- compressFrom st.remEdges st.memoMap st.remBudget SS.empty [] u
      (more, st2) <- compressList st1 us
      Right ((u, rt) :: more, st2)

export
admitAddZeroBatch : {0 ph : Phase} -> {0 ds : Declarations} ->
                    (cb : CheckedBody ph ds) -> (reqs : List AddZeroRequest) ->
                    Either VerifyError FnGraph
admitAddZeroBatch cb reqs = map (.after) (admitAddZeroBatchMeasured cb reqs)
