-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Inliner switch splicing and constant tag construction.
module UOp.Pass.InlineFold

import Data.List
import Linear.ST
import UOp.Arena
import UOp.Pass.STTables
import UOp.Bits
import UOp.Op
import UOp.Pass.RewritePure
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

export
knownTag : UOpNode -> Nat -> UOpNode
knownTag nd cid = mkConstNode nd.nodeId nd.home (CBits W32 Unsigned (cast cid))

-- A tail splice always continues in the surviving region. Even a run of
-- nested constant switches therefore needs just one lookup per home.
export
movedHome : STMap RegionId s RegionId -> RegionId -> ST s RegionId
movedHome moves r = lookupNatMapOr moves r r

export
movedParent : STMap RegionId s RegionId -> RegionNode -> ST s RegionNode
movedParent moves rn = do
  let Just p = rn.parent | Nothing => pure rn
  Just owner <- lookupST moves p | Nothing => pure rn
  pure (reparentRegion (Just owner) rn)

export
spliceArm : STMap RegionId s RegionId -> STMap RegionId s RegionNode ->
            RegionId -> RegionId -> ST s (Maybe (List SpineItem, UOpId))
spliceArm moves regions into arm = do
  Just r <- lookupST regions arm | Nothing => pure Nothing
  let Just p = r.parent | Nothing => pure Nothing
  owner <- movedHome moves p
  let True = arm /= into && null r.args && owner == into | False => pure Nothing
  let Right body = orderedSpine r | Left _ => pure Nothing
  insertST moves arm into
  deleteST regions arm
  pure (Just (body, r.term))
