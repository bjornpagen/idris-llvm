-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Close applications against the admitted signatures and collect
||| environments in declaration and source order.
module UOp.Pass.DefuncCollect

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.DefuncTypes
import public UOp.Pass.DefuncGraph
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

target : UOpNode -> Maybe RegionId
target nd = case nd.instr of
  InstLambda _ r => Just r
  InstMemoDelay _ r => Just r
  _ => Nothing

-- A capture is used precisely when its isolated parameter is read.
-- Forwarding through another environment adds a backwards edge. Other
-- operands seed demand, including every eager computation in the parent.
-- Single ownership of each body gives at most one edge per parameter.
liveCaptures : FnGraph -> STTable s RegionNode -> ST s (Maybe (STWorklist s VisitOnce))
liveCaptures fg regions =
  if not (any (\n => not (null n.src) && isJust (target n)) fg.nodes)
    then pure Nothing
    else do
      let cap = definitionCapacity fg
      live <- newVisitWorklist cap
      edges <- newSTTable cap
      forEachST fg.nodes (\n => case target n of
        Nothing => pushAllWorklist live n.src
        Just r => do
          Just br <- lookupST regions r | _ => pure ()
          let caps = drop (minus (length br.args) (length n.src)) br.args
          forEachST (zip caps n.src) (\(a, u) => insertST edges a.argId u))
      drainVisitOnce live (\u => do
        Just source <- lookupST edges u | _ => pure ()
        _ <- pushWorklist live source
        pure ())
      pure (Just live)

-- Project the same slots from the instruction and the body. Do not
-- move the computations producing the captured operands, even if a
-- slot dies. The checked declaration fixes the formal prefix.
project : STTable s RegionNode -> Maybe (STWorklist s VisitOnce) ->
          UOpNode -> RegionId -> Nat -> ST s (Maybe (UOpNode, List BlockArg))
project regions live n r arity = do
  Just body <- lookupST regions r | _ => pure Nothing
  let (params, caps) = splitAtN arity body.args
  if length params /= arity || length caps /= length n.src then pure Nothing
    else case live of
      Nothing => pure (Just (n, caps))
      Just demand => do
        kept <- filterListST (\(_, a) => isVisited demand a.argId) (zip n.src caps)
        if length kept == length caps then pure (Just (n, caps))
          else do
            let (xs, ps) = unzip kept
            insertST regions r ({args := params ++ ps} body)
            pure (Just (pruneCaptureNode xs n, ps))

record FamilyRow where
  constructor Row
  family : ResolvedFamily
  nextTag : Nat
  calls : Nat

collectFn : STTable s FamilyRow -> (Nat, FnGraph) -> ST s (Either DefuncError FnGraph)
collectFn families (i, fg) =
  if not (any (\n => n.op == OpApply || isJust (target n)) fg.nodes)
    then pure (Right fg)
    else do
      regions <- loadRgnTblST fg.regions
      live <- liveCaptures fg regions
      defs <- definitionTableST fg
      let limit = length fg.regions
      Right nodes <- mapCheckedST (collect regions limit live defs) fg.nodes
        | Left err => pure (Left err)
      case live of
        Nothing => pure (Right (withGraphNodes nodes fg))
        Just _ => do
          Just rs <- mapStrictST (lookupST regions . (.rgnId)) fg.regions
            | _ => pure (Left (InvalidBody fg.fnName "missing captured region"))
          pure (Right (withGraphBody nodes rs fg))
  where
    collect : STTable s RegionNode -> Nat -> Maybe (STWorklist s VisitOnce) ->
              STTable s Definition -> UOpNode -> ST s (Either DefuncError UOpNode)
    collect regions limit live defs nd =
      let bad : String -> ST s (Either DefuncError UOpNode)
          bad msg = pure (Left (InvalidBody fg.fnName ("v" ++ show nd.nodeId ++ " " ++ msg))) in
      case nd.instr of
        InstLambda cid r => do
          Just row <- lookupST families cid | _ => pure (Left (InvalidFamily cid "undeclared lambda"))
          Just (out, ps) <- project regions live nd r (length row.family.sig.argParams)
            | _ => bad "lost lambda capture slots"
          Just depth <- regionDepthST limit regions fg.root r
            | _ => bad "lambda body has no path to the root"
          let name = "__idris_lam_" ++ show i ++ "_" ++ show nd.nodeId
              site = MkLambdaSite i cid depth row.nextTag nd.nodeId r name (map argSpec ps)
          insertST families cid ({ nextTag $= S, family->sites $= (site ::) } row)
          pure (Right out)
        InstMemoDelay _ r => do
          Just (out, _) <- project regions live nd r 0 | _ => bad "lost delay capture slots"
          pure (Right out)
        -- Resolve the family before moving the body or replacing its
        -- producer by a constructor. The admitted apply fixes all types.
        InstApply => do
          let u :: _ = nd.src | [] => bad "has no closure operand"
          Just value <- lookupST defs u | _ => bad ("lost operand v" ++ show u)
          let TClosure cid = defTy value | _ => bad "lost closure type"
          Just row <- lookupST families cid | _ => pure (Left (InvalidFamily cid "undeclared application"))
          insertST families cid ({ calls $= S } row)
          pure (Right (rewriteApplyToCall row.family.dispatchName nd))
        _ => pure (Right nd)

export
collectPlan : UIRModule -> ST s (Either DefuncError (List FnGraph, List (ResolvedFamily, Nat)))
collectPlan m = do
  let start = foldl (\n, (sid, _) => max n (S sid)) 0 m.sums
  families <- newSTTable (length m.closures)
  forEachST (indexFrom 0 m.closures) (\(cid, sig) => do
    let fam = MkResolvedFamily cid (start + cid) (dispatchNameFor cid) sig []
    insertST families cid (Row fam 0 0))
  Right originals <- mapCheckedST (collectFn families) (indexFrom 0 m.fns)
    | Left e => pure (Left e)
  rows <- valuesNatMap families
  pure (Right (originals, map (\row => ({sites $= reverse} row.family, row.calls)) rows))
