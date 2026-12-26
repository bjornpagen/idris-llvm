-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Uniform-argument and product-constructor join-parameter unboxing (Rule 4)
||| with simultaneous rewriting of actuals and their block arguments.
module UOp.Pass.InlineJoinUnbox

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineFold
import UOp.Pass.InlineGraph
import UOp.Pass.RewritePure
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Only a binding visible in the strict parent may replace a join argument
-- across all incoming transfers. A jump never proves its own scope.
visibleAtJoin : STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> List RegionNode ->
                UOpId -> Maybe RegionId -> ST s Bool
visibleAtJoin nm rm path u start = do
  n <- lookupST nm u
  let go : List RegionNode -> Maybe RegionId -> ST s Bool
      go [] _ = pure False
      go _ Nothing = pure False
      go (_ :: rest) (Just k) = do
        Just r <- lookupST rm k | Nothing => pure False
        let here = case n of
              Nothing => isJust (parameterAt r u)
              Just nd => nd.home == k
        if here then pure True else if isIsolatedKind r.kind then pure False else go rest r.parent
  go path start

-- Forward the same actual or split a known product. Only the edited
-- argument changes. Every surviving argument keeps its mode.
export
tryUnboxJoinParamST : Nat -> STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> STMap RegionId s RegionNode ->
                      STSet RegionId s -> STMap UOpId s (RegionId, Nat) -> Nat -> RegionId ->
                      List RegionId -> FnGraph -> ST s (Maybe FnGraph)
tryUnboxJoinParamST rLim nm ps rm reachBits anchors cut jr jrs fg = do
  Just body <- lookupST rm jr | Nothing => pure Nothing
  Just jumps <- mapStrictST jump jrs | Nothing => pure Nothing
  True <- pure (length jumps >= 2) | False => pure Nothing
  result <- newSTRef (the (Maybe FnGraph) Nothing)
  slot <- newSTRef (the Nat 0)
  rows <- newSTRef (map (.src) jumps)
  forEachST body.args (\a => do
    Nothing <- readSTRef result | Just _ => pure ()
    k <- readSTRef slot
    writeSTRef slot (S k)
    Just column <- map (traverse next) (readSTRef rows) | Nothing => pure ()
    let (actuals, rest) = unzip column
    writeSTRef rows rest
    x :: xs <- pure actuals | [] => pure ()
    same <- ifST (all (== x) xs) (visibleAtJoin nm rm fg.regions x body.parent) (pure False)
    ifST same (do
      -- Ancestors of the owner supply the same environment on all
      -- incoming jumps. Its own statement prefix stops at declaration,
      -- even for an anchored scalar buried in a larger recipe.
      ready <- readyValuesST nm ps (definitionCapacity fg) (\u => do
        Just (r, pos) <- lookupST anchors u | Nothing => pure Nothing
        pure (Just (Just r /= body.parent || pos < cut))) [x]
      whenST ready (do
        let rename = \u => if u == a.argId then x else u
            change = \n => if n.instr == InstJump jr
                           then (mkTermNode n.nodeId n.home (map rename (removeAt k n.src)) (InstJump jr)).node
                           else withNodeSrc n (remapSrc rename n.src)
            next = { args $= removeAt k } body
        writeSTRef result (Just ({ nodes $= map change, regions $= replaceRegion next } fg))))
      (do TSum sid <- pure a.argTy | _ => pure ()
          False <- pure (a.argMode == Unique) | True => pure ()
          Just cells <- mapStrictST (\(r,u) => findKnownConST rLim nm rm r u) (zip jrs actuals)
            | Nothing => pure ()
          (_, cid, fields) :: _ <- pure cells | [] => pure ()
          let width = length fields
          True <- pure (width > 0 && width <= 4 && length body.args + width <= 9 &&
                        all (\(s,c,fs) => s == sid && c == cid && length fs == width) cells)
            | False => pure ()
          Just tys <- mapStrictST (lookupValueTyST nm ps) fields | Nothing => pure ()
          let cap = definitionCapacity fg
              args = freshArgs cap (map (\t => (t, Owned)) tys)
          refs <- filterListST (\n => ifST (elem a.argId n.src) (testBitST reachBits n.home) (pure False)) fg.nodes
          True <- pure (not (null refs) && all (projection sid cid width) refs) | False => pure ()
          edits <- newSTTable cap
          subst <- newSTTable cap
          erased <- newSTBitSet cap
          forEachST refs (\n => do
            setBitST erased n.nodeId
            case n.instr of
              -- Every projection was checked against the width of `args`.
              InstField _ _ i => whenJustST (nthList i args) (insertST subst n.nodeId . argId)
              _ => insertST edits n.nodeId (knownTag n cid))
          forEachST (zip jumps cells) (\(n, (_, _, fs)) =>
            insertST edits n.nodeId (mkTermNode n.nodeId n.home (spliceReplace k fs n.src) (InstJump jr)).node)
          nodes <- mapListST (\n => do
            Nothing <- lookupST subst n.nodeId | Just _ => pure (mkUnitTombstoneNode n.nodeId n.home)
            next <- lookupOrST edits n.nodeId n
            ss <- remapSrcM (\u => lookupOrST subst u u) next.src
            pure (withNodeSrc next ss)) fg.nodes
          regions <- mapListST (\r => do
            ss <- filterListST (\u => map not (testBitST erased u)) r.stmts
            let next = retainBindings r ss
            pure (if r.rgnId == jr then { args $= spliceReplace k args } next else next)) fg.regions
          writeSTRef result (Just ({ nodes := nodes, regions := regions } fg))))
  readSTRef result
  where
    next : List UOpId -> Maybe (UOpId, List UOpId)
    next [] = Nothing
    next (x :: xs) = Just (x, xs)

    jump : RegionId -> ST s (Maybe UOpNode)
    jump k = do
      Just r <- lookupST rm k | Nothing => pure Nothing
      lookupST nm r.term

    projection : Nat -> Nat -> Nat -> UOpNode -> Bool
    projection sid cid width n = case (n.instr, n.src) of
      (InstTag, [_]) => True
      (InstField s c i, [_]) => sid == s && cid == c && i < width
      _ => False
