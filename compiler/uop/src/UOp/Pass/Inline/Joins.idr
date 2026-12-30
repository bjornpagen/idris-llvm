-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Inline.Joins

import Control.WellFounded
import Data.List
import Data.Maybe
import Data.Nat
import Linear.ST
import UOp.Arena
import UOp.Op
import UOp.Pass.Inline.Fold
import UOp.Pass.Inline.Graph
import UOp.Pass.Rewrite.Body
import UOp.Types

%hide Prelude.(>>)
%default total

-- Each join splices one ordered block. Its left statement count determines
-- the declaration shift on the right, independent of how merges associate.
-- The erased node count pays for one tail-recursive flattening traversal.
data JoinRope : Nat -> Nat -> Type where
  JLeaf : (ss : List UOpId) -> List (Nat, RegionId) -> JoinRope 1 (length ss)
  JCat  : {0 n, m, b : Nat} -> {a : Nat} ->
          JoinRope n a -> JoinRope m b -> JoinRope (S (n + m)) (a + b)

data JoinStack : Nat -> Type where
  JNil  : JoinStack 0
  JCons : {0 n, m, w : Nat} -> Nat -> JoinRope n w -> JoinStack m -> JoinStack (n + m)

record LiveRgn where
  constructor MkLiveRgn
  0 size  : Nat
  stmtLen : Nat
  rope    : JoinRope size stmtLen
  term    : UOpId

initLiveRgn : RegionNode -> LiveRgn
initLiveRgn rn = MkLiveRgn 1 (length rn.stmts) (JLeaf rn.stmts rn.decls) rn.term

splice : LiveRgn -> LiveRgn -> LiveRgn
splice (MkLiveRgn n a l _) (MkLiveRgn m b r t) = MkLiveRgn (S (n + m)) (a + b) (JCat l r) t

flattenJoin : LiveRgn -> (List UOpId, List (Nat, RegionId))
flattenJoin (MkLiveRgn n _ r _) =
  go (JCons 0 r JNil) (sizeAccessible (n + 0)) [] []
  where
    revShift : Nat -> List (Nat, RegionId) -> List (Nat, RegionId) -> List (Nat, RegionId)
    revShift _ [] acc = acc
    revShift base ((i, k) :: ds) acc = revShift base ds ((base + i, k) :: acc)

    go : {0 rem : Nat} -> JoinStack rem -> (0 _ : Accessible LT rem) ->
         List UOpId -> List (Nat, RegionId) -> (List UOpId, List (Nat, RegionId))
    go JNil _ ss ds = (reverse ss, reverse ds)
    go (JCons {m} base (JLeaf xs ys) stk) (Access rec) ss ds =
      go stk (rec m reflexive) (reverseOnto ss xs) (revShift base ys ds)
    go (JCons {m} base (JCat {n = nl} {m = nr} {a} l r) stk) (Access rec) ss ds =
      go (JCons base l (JCons (base + a) r stk))
         (rec (nl + (nr + m)) (rewrite plusAssociative nl nr m in reflexive)) ss ds

data MergeOutcome = NoMerge | Merged Bool

export
simplifyJoinsST : ConstructorRows -> FnGraph -> ST s (Either RewriteError (FnGraph, Nat))
simplifyJoinsST rows original =
  if not (anyList (\nd => nd.op == OpJump) original.nodes)
    then pure (Right (original, 0))
    else do
      let rCap = regionCapacity original
          nCap0 = definitionCapacity original
      nm <- loadNodeTblST original.nodes
      ps <- argumentTableST nCap0 original.regions
      rm <- loadRgnTblST original.regions
      subst <- newSTTable nCap0
      split <- newSTBitSet rCap
      nCapRef <- newSTRef nCap0
      opened <- openJoinsInPlaceST rows nm ps rm subst split nCapRef original
      nCap <- readSTRef nCapRef
      rq <- collectReachableRegionsST childRegionsOfNode rCap nm rm original.root
      liveBufs <- newSTTable rCap
      anchors <- newSTBitSet nCap
      -- One predecessor, or permanently ambiguous. Count unreachable edges too.
      predOne <- newSTTable {a=Maybe RegionId} rCap
      homeMap <- newSTTable rCap
      homeVis <- newSTBitSet rCap
      ancVis <- newSTBitSet rCap
      deadTerms <- newSTBitSet nCap
      substVis <- newSTBitSet nCap
      queued <- newSTBitSet rCap
      candQueue <- newSTVec (max 4 (length original.regions))
      liveJoinsRef <- newSTRef (the Nat 0)
      forEachST original.regions (\r0 => unlessST !(testBitST split r0.rgnId) $ do
        rn <- lookupNatMapOr rm r0.rgnId r0
        Just tn <- lookupST nm rn.term | Nothing => pure ()
        InstJump j <- pure tn.instr | _ => pure ()
        modifyST predOne j (\prev => Just (if isJust prev then Nothing else Just rn.rgnId)))
      let hOf : RegionId -> ST s (Either RewriteError RegionId)
          hOf h = map (mapFst ErrRegionCycle) (resolveChainST rCap homeMap homeVis (const (pure True)) h)
          enqueue : RegionId -> ST s Bool
          enqueue jr = do
            False <- testBitST split jr | True => pure False
            Just r <- lookupST rm jr | Nothing => pure False
            True <- pure (r.kind == RgnJoin && jr /= original.root) | False => pure False
            False <- containsST homeMap jr | True => pure False
            False <- testBitST queued jr | True => pure False
            setBitST queued jr
            ignore (pushSTVec candQueue jr)
            pure True
      seedCount <- foldListST (\count, r => do
        Just rn <- lookupST rm r | Nothing => pure count
        whenST (rn.kind == RgnJoin && r /= original.root) (modifySTRef liveJoinsRef S)
        insertST liveBufs r (initLiveRgn rn)
        forEachST rn.stmts (setBitST anchors)
        foldListST (\n, (_, jr) => map (\pushed => if pushed then S n else n) (enqueue jr)) count rn.decls) Z rq
      let ready = readyValuesST nm ps nCap (map (\seen => if seen then Just True else Nothing) . testBitST anchors)
          tryMerge : RegionId -> ST s (Either RewriteError MergeOutcome)
          tryMerge jr = do
            False <- containsST homeMap jr | True => pure (Right NoMerge)
            Just target <- lookupST rm jr | Nothing => pure (Right NoMerge)
            Just (Just rawPred) <- lookupST predOne jr | _ => pure (Right NoMerge)
            Right predId <- hOf rawPred | Left err => pure (Left err)
            False <- pure (predId == jr) | True => pure (Right NoMerge)
            Right isDesc <- walkParentST (S rCap.size) ancVis (lookupST rm) hOf ErrMissingRegion ErrRegionCycle predId jr
              | Left err => pure (Left err)
            False <- pure isDesc | True => pure (Right NoMerge)
            Just predBuf <- lookupST liveBufs predId | Nothing => pure (Right NoMerge)
            Just bodyBuf <- lookupST liveBufs jr | Nothing => pure (Right NoMerge)
            Just jmp <- lookupST nm predBuf.term | Nothing => pure (Right NoMerge)
            let (InstJump jTgt) = jmp.instr | _ => pure (Right NoMerge)
            True <- pure (jTgt == jr && length jmp.src == length target.args) | False => pure (Right NoMerge)
            True <- ready jmp.src | False => pure (Right NoMerge)
            forEachST (zip target.params jmp.src) (uncurry (insertST subst))
            setBitST deadTerms predBuf.term
            insertST homeMap jr predId
            insertST liveBufs predId (splice predBuf bodyBuf)
            -- A single successor's predecessor follows the same home map.
            Just term <- lookupST nm bodyBuf.term | Nothing => pure (Right (Merged False))
            InstJump next <- pure term.instr | _ => pure (Right (Merged False))
            pure (Right (Merged !(enqueue next)))
          -- Only retiring a live join can add work. Never treat a bad read or
          -- exhausted live count as an empty queue.
          drainQueue : Nat -> Nat -> Nat -> ST s (Either RewriteError Nat)
          drainQueue liveLeft Z _ = pure (Right liveLeft)
          drainQueue liveLeft (S pend) qIdx = do
            Just jr <- readSTVec candQueue qIdx
              | Nothing => pure (Left (ErrMalformedSpine original.root))
            clearBitST queued jr
            Right outcome <- tryMerge jr | Left err => pure (Left err)
            case outcome of
              NoMerge => drainQueue liveLeft pend (S qIdx)
              Merged pushed => case liveLeft of
                Z => pure (Left (ErrRegionCycle jr))
                S l => drainQueue l (if pushed then S pend else pend) (S qIdx)
      liveInit <- readSTRef liveJoinsRef
      qLen <- lenSTVec candQueue
      if qLen /= seedCount
        then pure (Left (ErrMalformedSpine original.root))
        else do
          Right left <- drainQueue liveInit seedCount 0 | Left err => pure (Left err)
          let merges = minus liveInit left
          if opened + merges == 0
            then pure (Right (original, 0))
            else do
              let alive = map not . containsST subst
                  relabel : UOpNode -> ST s (Either RewriteError (Maybe UOpNode))
                  relabel nd0 = do
                    False <- testBitST split nd0.home | True => pure (Right Nothing)
                    False <- containsST subst nd0.nodeId | True => pure (Right Nothing)
                    nd <- lookupNatMapOr nm nd0.nodeId nd0
                    Right h <- hOf nd.home | Left err => pure (Left err)
                    False <- testBitST deadTerms nd.nodeId | True => pure (Right (Just (mkUnitTombstoneNode nd.nodeId h)))
                    Right src <- resolveRemapCapST nCap subst substVis alive nd.src | Left u => pure (Left (ErrPureDepCycle u))
                    pure (Right (Just (relabelNode nd.nodeId h nd src)))
                  rebuildRgns : List RegionNode -> List RegionNode -> ST s (Either RewriteError (List RegionNode))
                  rebuildRgns [] acc = pure (Right (reverse acc))
                  rebuildRgns (r0 :: rest) acc = do
                    if !(testBitST split r0.rgnId) || !(containsST homeMap r0.rgnId)
                      then rebuildRgns rest acc
                      else do
                        r <- lookupNatMapOr rm r0.rgnId r0
                        mp <- case r.parent of
                          Nothing => pure (Right Nothing)
                          Just p => map (map Just) (hOf p)
                        Right p' <- pure mp | Left err => pure (Left err)
                        buf <- lookupNatMapOr liveBufs r.rgnId (initLiveRgn r)
                        let (flatS, flatD) = flattenJoin buf
                        ds <- filterListST (\(_, k) => map not (containsST homeMap k)) flatD
                        rebuildRgns rest (MkRegionNode r.rgnId p' r.kind r.args ds flatS buf.term :: acc)
              Right ndsOpt <- mapCheckedST relabel original.nodes | Left err => pure (Left err)
              Right rgs' <- rebuildRgns original.regions [] | Left err => pure (Left err)
              pure (Right ({ nodes := catMaybes ndsOpt, regions := rgs' } original, opened + merges))
