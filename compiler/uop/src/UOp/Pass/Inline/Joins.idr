-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Inline.Joins

import Control.WellFounded
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.Op
import UOp.Pass.Inline.Fold
import UOp.Pass.Inline.Graph
import UOp.Pass.Rewrite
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

-- Tail-recursive path-compressing representative lookup. Clears only touched
-- bits on both success and failure (zero dense fillSlots clears per lookup).
resolveHomeST : Bound Regions -> STMap RegionId s RegionId -> STSet RegionId s ->
                RegionId -> ST s (Either RegionId RegionId)
resolveHomeST rCap homeMap vis start = go rCap.size [] start
  where
    finish : List RegionId -> RegionId -> ST s (Either RegionId RegionId)
    finish path root = do
      forEachST path (\x => insertST homeMap x root >> clearBitST vis x)
      pure (Right root)

    go : Nat -> List RegionId -> RegionId -> ST s (Either RegionId RegionId)
    go Z path cur = forEachST path (clearBitST vis) >> pure (Left cur)
    go (S fuel) path cur = do
      False <- testBitST vis cur | True => forEachST path (clearBitST vis) >> pure (Left cur)
      case !(lookupST homeMap cur) of
        Nothing => finish path cur
        Just next =>
          if next == cur then finish path cur else do
            setBitST vis cur
            go fuel (cur :: path) next

-- Follow live parents, separating a legal backedge from a broken region tree.
isLiveDescST : Bound Regions -> STMap RegionId s RegionId -> STSet RegionId s ->
               STSet RegionId s -> STMap RegionId s RegionNode ->
               RegionId -> RegionId -> ST s (Either RewriteError Bool)
isLiveDescST rCap homeMap homeVis ancVis rm start target = go (S rCap.size) [] start
  where
    finish : List RegionId -> Either RewriteError Bool -> ST s (Either RewriteError Bool)
    finish trail result = forEachST trail (clearBitST ancVis) $> result
    go : Nat -> List RegionId -> RegionId -> ST s (Either RewriteError Bool)
    go Z trail cur = finish trail (Left (ErrRegionCycle cur))
    go (S fuel) trail cur = do
      Right r <- resolveHomeST rCap homeMap homeVis cur | Left cyc => finish trail (Left (ErrRegionCycle cyc))
      False <- pure (r == target) | True => finish trail (Right True)
      Just rn <- lookupST rm r | Nothing => finish trail (Left (ErrMissingRegion r))
      False <- testBitST ancVis r | True => finish trail (Left (ErrRegionCycle r))
      Just p <- pure rn.parent | Nothing => finish trail (Right False)
      setBitST ancVis r >> go fuel (r :: trail) p

data MergeOutcome = NoMerge | Merged Bool

export
simplifyJoinsST : ConstructorRows -> FnGraph -> ST s (Either RewriteError (FnGraph, Nat))
simplifyJoinsST rows original =
  if not (anyList (\nd => nd.op == OpJump) original.nodes)
    then pure (Right (original, 0))
    else do
      (fg0, opened) <- openJoinInputsST rows original
      let rCap = regionCapacity fg0
          nCap = definitionCapacity fg0
      nm <- loadNodeTblST fg0.nodes
      ps <- argumentTableST nCap fg0.regions
      rm <- loadRgnTblST fg0.regions
      rq <- collectReachableRegionsST childRegionsOfNode rCap nm rm fg0.root
      liveBufs <- newSTTable rCap
      anchors <- newSTBitSet nCap
      -- One predecessor, or permanently ambiguous. Count unreachable edges too.
      predOne <- newSTTable {a=Maybe RegionId} rCap
      homeMap <- newSTTable rCap
      homeVis <- newSTBitSet rCap
      ancVis <- newSTBitSet rCap
      deadTerms <- newSTBitSet nCap
      subst <- newSTTable nCap
      substVis <- newSTBitSet nCap
      queued <- newSTBitSet rCap
      candQueue <- newSTVec (max 4 (length fg0.regions))
      liveJoinsRef <- newSTRef (the Nat 0)
      forEachST fg0.regions (\rn => do
        Just tn <- lookupST nm rn.term | Nothing => pure ()
        InstJump j <- pure tn.instr | _ => pure ()
        modifyST predOne j (\prev => Just (if isJust prev then Nothing else Just rn.rgnId)))
      let enqueue : RegionId -> ST s Bool
          enqueue jr = do
            Just r <- lookupST rm jr | Nothing => pure False
            True <- pure (r.kind == RgnJoin && jr /= fg0.root) | False => pure False
            False <- containsST homeMap jr | True => pure False
            False <- testBitST queued jr | True => pure False
            setBitST queued jr
            ignore (pushSTVec candQueue jr)
            pure True
      seedCount <- foldListST (\count, r => do
        Just rn <- lookupST rm r | Nothing => pure count
        whenST (rn.kind == RgnJoin && r /= fg0.root) (modifySTRef liveJoinsRef S)
        insertST liveBufs r (initLiveRgn rn)
        forEachST rn.stmts (setBitST anchors)
        foldListST (\n, (_, jr) => map (\pushed => if pushed then S n else n) (enqueue jr)) count rn.decls) Z rq
      let ready = readyValuesST nm ps nCap (map (\seen => if seen then Just True else Nothing) . testBitST anchors)
          tryMerge : RegionId -> ST s (Either RewriteError MergeOutcome)
          tryMerge jr = do
            False <- containsST homeMap jr | True => pure (Right NoMerge)
            Just target <- lookupST rm jr | Nothing => pure (Right NoMerge)
            Just (Just rawPred) <- lookupST predOne jr | _ => pure (Right NoMerge)
            Right predId <- resolveHomeST rCap homeMap homeVis rawPred | Left cyc => pure (Left (ErrRegionCycle cyc))
            False <- pure (predId == jr) | True => pure (Right NoMerge)
            Right isDesc <- isLiveDescST rCap homeMap homeVis ancVis rm predId jr | Left err => pure (Left err)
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
              | Nothing => pure (Left (ErrMalformedSpine fg0.root))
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
        then pure (Left (ErrMalformedSpine fg0.root))
        else do
          Right left <- drainQueue liveInit seedCount 0 | Left err => pure (Left err)
          let merges = minus liveInit left
          if merges == 0
            then pure (Right (fg0, opened))
            else do
              let hOf : RegionId -> ST s (Either RewriteError RegionId)
                  hOf h = map (mapFst ErrRegionCycle) (resolveHomeST rCap homeMap homeVis h)
                  alive = map not . containsST subst
                  relabel : UOpNode -> ST s (Either RewriteError UOpNode)
                  relabel nd = do
                    Right h <- hOf nd.home | Left err => pure (Left err)
                    False <- testBitST deadTerms nd.nodeId | True => pure (Right (mkUnitTombstoneNode nd.nodeId h))
                    Right src <- resolveRemapCapST nCap subst substVis alive nd.src | Left u => pure (Left (ErrPureDepCycle u))
                    pure (Right (relabelNode nd.nodeId h nd src))
                  rebuildRgns : List RegionNode -> List RegionNode -> ST s (Either RewriteError (List RegionNode))
                  rebuildRgns [] acc = pure (Right (reverse acc))
                  rebuildRgns (r :: rest) acc = do
                    if !(containsST homeMap r.rgnId) then rebuildRgns rest acc else do
                      mp <- case r.parent of
                        Nothing => pure (Right Nothing)
                        Just p => map (map Just) (hOf p)
                      Right p' <- pure mp | Left err => pure (Left err)
                      buf <- lookupNatMapOr liveBufs r.rgnId (initLiveRgn r)
                      let (flatS, flatD) = flattenJoin buf
                      ds <- filterListST (\(_, k) => map not (containsST homeMap k)) flatD
                      rebuildRgns rest (MkRegionNode r.rgnId p' r.kind r.args ds flatS buf.term :: acc)
              Right nds' <- mapCheckedST relabel fg0.nodes | Left err => pure (Left err)
              Right rgs' <- rebuildRgns fg0.regions [] | Left err => pure (Left err)
              pure (Right ({ nodes := nds', regions := rgs' } fg0, opened + merges))
