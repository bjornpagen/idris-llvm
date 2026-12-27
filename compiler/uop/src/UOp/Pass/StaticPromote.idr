-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Static `.rodata` promotion for pure closed constant constructor cells.
|||
||| Before ownership lowering, a worklist discovers closed constructors.
||| Only literals and other closed cells can supply a static field.
module UOp.Pass.StaticPromote

import Data.Bits
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Types
import UOp.Pass
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.Sweep

%hide Prelude.(>>)
%default total

||| A static cell is a closed constant expression. Traverse a cut's lexical
||| prefix backwards to close the needed set over its fields. The returned
||| cells run in definition order, with their literals marked in needed.
export
staticDependencies : (UOpId -> ST s (Maybe UOpNode)) -> STSet UOpId s -> List UOpId -> ST s (List UOpNode)
staticDependencies nodeAt needed spine = do
  cells <- newSTRef []
  forEachST (reverse spine) (\u => do
    True <- testBitST needed u | False => pure ()
    Just n <- nodeAt u | Nothing => pure ()
    whenST (n.op == OpCon && isImmortalVal n) $ do
      forEachST n.src (setBitST needed)
      modifySTRef cells (n ::))
  readSTRef cells

-- Propagate rejected fields back to their containers once, including
-- across cycles. Only promotion also seeds the Unique ABI boundaries.
export closedSumsST : (SumMeta -> Maybe (List Nat)) -> TypeEnv -> List FnGraph -> ST s (Nat -> ST s Bool)
closedSumsST dependencies env fns = do
  let cap = length env.sums
      keys = ranks (.sumId) env.sums
  outer <- newSTNatMap cap
  blockedSeeds <- newSTVec 16
  let forbid : Nat -> ST s ()
      forbid i = ignore (pushSTVec blockedSeeds i)
      register : Nat -> SumMeta -> ST s Nat
      register i sm = do
        case dependencies sm of
          Nothing => forbid i
          Just deps => forEachST deps $ \sid => case lookupKey sid keys of
            Nothing => forbid i
            Just j => consNatMap outer j i
        pure (S i)
  _ <- foldListST register 0 env.sums
  forEachST fns $ \f => forPromisedSumsST f (\sid => whenJustST (lookupKey sid keys) forbid)
  seeds <- toListSTVec blockedSeeds
  res <- visitOnceCheckedST cap seeds (\i => lookupNatMapOr outer i [])
  pure $ case res of
    Left _ => \_ => pure False
    Right denied => \sid => maybe (pure False) (\i => map not (memberVisited denied i)) (lookupKey sid keys)

-- ---------------------------------------------------------------------------
-- Pure O(1)-bucket radix trie with erased membership & lookup soundness
-- ---------------------------------------------------------------------------

private
data PTrie : (depth : Nat) -> Type -> Type -> Type where
  PTEmpty : PTrie d k v
  PTLeaf  : List (k, v) -> PTrie 0 k v
  PTNode  : PTrie d k v -> PTrie d k v -> PTrie (S d) k v

private
lookupAssoc : DecEq k => k -> List (k, v) -> Maybe v
lookupAssoc _ [] = Nothing
lookupAssoc k ((k', v) :: rest) = case decEq k k' of
  Yes _ => Just v
  No _  => lookupAssoc k rest

private
0 lookupAssocSelf : DecEq k => (k : k) -> (v : v) -> (xs : List (k, v)) ->
                    lookupAssoc k ((k, v) :: xs) = Just v
lookupAssocSelf k v xs with (decEq k k)
  _ | Yes _  = Refl
  _ | No neq = void (neq Refl)

private
0 lookupAssocOther : DecEq k => (j, k : k) -> (v : v) -> (xs : List (k, v)) ->
                     Not (j = k) -> lookupAssoc j ((k, v) :: xs) = lookupAssoc j xs
lookupAssocOther j k v xs neq with (decEq j k)
  _ | Yes eq = void (neq eq)
  _ | No _   = Refl

private
ptGetAt : (Key k, DecEq k) => (d : Nat) -> Bits32 -> k -> PTrie d k v -> Maybe v
ptGetAt _ _ _ PTEmpty = Nothing
ptGetAt Z _ k (PTLeaf xs) = lookupAssoc k xs
ptGetAt (S d) b k (PTNode l r) with ((b .&. 1) /= 0)
  _ | True  = ptGetAt d (shiftR b 1) k r
  _ | False = ptGetAt d (shiftR b 1) k l

private
ptGet : (Key k, DecEq k) => k -> PTrie 12 k v -> Maybe v
ptGet k t = ptGetAt 12 (cast (slot k)) k t

private
ptPutAt : (Key k, DecEq k) => (d : Nat) -> Bits32 -> k -> v -> PTrie d k v -> PTrie d k v
ptPutAt Z _ k v PTEmpty = PTLeaf [(k, v)]
ptPutAt (S d) b k v PTEmpty with ((b .&. 1) /= 0)
  _ | True  = PTNode PTEmpty (ptPutAt d (shiftR b 1) k v PTEmpty)
  _ | False = PTNode (ptPutAt d (shiftR b 1) k v PTEmpty) PTEmpty
ptPutAt Z _ k v (PTLeaf xs) = PTLeaf ((k, v) :: xs)
ptPutAt (S d) b k v (PTNode l r) with ((b .&. 1) /= 0)
  _ | True  = PTNode l (ptPutAt d (shiftR b 1) k v r)
  _ | False = PTNode (ptPutAt d (shiftR b 1) k v l) r

private
ptPut : (Key k, DecEq k) => k -> v -> PTrie 12 k v -> PTrie 12 k v
ptPut k v t = ptPutAt 12 (cast (slot k)) k v t

private
0 ptGetAtSelf : (Key k, DecEq k) => (d : Nat) -> (b : Bits32) -> (k : k) -> (v : v) -> (t : PTrie d k v) ->
                ptGetAt d b k (ptPutAt d b k v t) = Just v
ptGetAtSelf Z _ k v PTEmpty = lookupAssocSelf k v []
ptGetAtSelf Z _ k v (PTLeaf xs) = lookupAssocSelf k v xs
ptGetAtSelf (S d) b k v PTEmpty with ((b .&. 1) /= 0)
  _ | True  = ptGetAtSelf d (shiftR b 1) k v PTEmpty
  _ | False = ptGetAtSelf d (shiftR b 1) k v PTEmpty
ptGetAtSelf (S d) b k v (PTNode l r) with ((b .&. 1) /= 0)
  _ | True  = ptGetAtSelf d (shiftR b 1) k v r
  _ | False = ptGetAtSelf d (shiftR b 1) k v l

private
0 ptGetAtOther : (Key k, DecEq k) => (d : Nat) -> (bj, bk : Bits32) -> (j, k : k) -> (v : v) -> (t : PTrie d k v) ->
                 Not (j = k) -> ptGetAt d bj j (ptPutAt d bk k v t) = ptGetAt d bj j t
ptGetAtOther Z _ _ j k v PTEmpty neq = lookupAssocOther j k v [] neq
ptGetAtOther Z _ _ j k v (PTLeaf xs) neq = lookupAssocOther j k v xs neq
ptGetAtOther (S d) bj bk j k v PTEmpty neq with ((bk .&. 1) /= 0) | ((bj .&. 1) /= 0)
  _ | True  | True  = ptGetAtOther d (shiftR bj 1) (shiftR bk 1) j k v PTEmpty neq
  _ | True  | False = Refl
  _ | False | True  = Refl
  _ | False | False = ptGetAtOther d (shiftR bj 1) (shiftR bk 1) j k v PTEmpty neq
ptGetAtOther (S d) bj bk j k v (PTNode l r) neq with ((bk .&. 1) /= 0) | ((bj .&. 1) /= 0)
  _ | True  | True  = ptGetAtOther d (shiftR bj 1) (shiftR bk 1) j k v r neq
  _ | True  | False = Refl
  _ | False | True  = Refl
  _ | False | False = ptGetAtOther d (shiftR bj 1) (shiftR bk 1) j k v l neq

private
record KeySet (k : Type) (0 xs : List k) where
  constructor MkKeySet
  trie : PTrie 12 k ()
  0 sound    : (Key k, DecEq k) => (x : k) -> ptGet x trie = Just () -> Elem x xs
  0 complete : (Key k, DecEq k) => (x : k) -> Elem x xs -> ptGet x trie = Just ()

private
emptyKeySet : KeySet k []
emptyKeySet = MkKeySet PTEmpty (\_, eq => absurd eq) (\_, el => absurd el)

private
insertKeySet : (Key k, DecEq k) => (x : k) -> KeySet k xs -> KeySet k (x :: xs)
insertKeySet x ks = MkKeySet
  (ptPut x () ks.trie)
  (\j, eq => case decEq j x of
    Yes Refl => Here
    No neq =>
      let 0 oldEq = trans (sym (ptGetAtOther 12 (cast (slot j)) (cast (slot x)) j x () ks.trie neq)) eq
      in There (ks.sound j oldEq))
  (\j, el => case el of
    Here => ptGetAtSelf 12 (cast (slot x)) x () ks.trie
    There el' => case decEq j x of
      Yes Refl => ptGetAtSelf 12 (cast (slot x)) x () ks.trie
      No neq => trans (ptGetAtOther 12 (cast (slot j)) (cast (slot x)) j x () ks.trie neq) (ks.complete j el'))

private
0 keySetNotElem : (Key k, DecEq k) => (x : k) -> (ks : KeySet k xs) ->
                  ptGet x ks.trie = Nothing -> Not (Elem x xs)
keySetNotElem x ks eq el = absurd (trans (sym eq) (ks.complete x el))

private
0 keySetElem : (Key k, DecEq k) => (x : k) -> (ks : KeySet k xs) ->
               ptGet x ks.trie = Just () -> Elem x xs
keySetElem x ks eq = ks.sound x eq

-- ---------------------------------------------------------------------------
-- Constructive certification helpers (zero axioms, zero second graph replay)
-- ---------------------------------------------------------------------------

private
checkSumAllowed : {0 allowed : List Nat} -> (allowedSet : KeySet Nat allowed) ->
                  (ds : List Nat) -> Maybe (0 _ : All (\d => Elem d allowed) ds)
checkSumAllowed _ [] = Just []
checkSumAllowed allowedSet (d :: ds) with (ptGet d allowedSet.trie) proof eq
  _ | Nothing = Nothing
  _ | Just () = do
    Just rest <- pure (checkSumAllowed allowedSet ds) | Nothing => Nothing
    Just (keySetElem d allowedSet eq :: rest)

private
checkOneSumDeps : {0 env : TypeEnv} -> {0 allowed : List Nat} ->
                  (allowedSet : KeySet Nat allowed) ->
                  (sm : SumMeta) -> (0 inEnv : Elem sm env.sums) ->
                  (sid : Nat) -> (0 eqId : sm.sumId = sid) ->
                  Maybe (0 _ : SumPromoClosed env allowed sid)
checkOneSumDeps allowedSet sm inEnv sid eqId with (promotionDependencies sm) proof depEq
  _ | Nothing = Nothing
  _ | Just deps = do
    Just allOk <- pure (checkSumAllowed allowedSet deps) | Nothing => Nothing
    Just (MkSumPromoClosed sm inEnv eqId deps depEq allOk)

private
checkAllowedSums : {0 env : TypeEnv} -> {0 allowed : List Nat} ->
                   (metaMap : PTrie 12 Nat (sm : SumMeta ** 0 _ : Elem sm env.sums)) ->
                   (allowedSet : KeySet Nat allowed) ->
                   (sids : List Nat) -> Maybe (0 _ : All (SumPromoClosed env allowed) sids)
checkAllowedSums _ _ [] = Just []
checkAllowedSums metaMap allowedSet (sid :: sids) = do
  Just (sm ** inEnv) <- pure (ptGet sid metaMap) | Nothing => Nothing
  Yes eqId <- pure (decNat sm.sumId sid) | No _ => Nothing
  Just okHead <- pure (checkOneSumDeps allowedSet sm inEnv sid eqId) | Nothing => Nothing
  Just okRest <- pure (checkAllowedSums metaMap allowedSet sids) | Nothing => Nothing
  Just (okHead :: okRest)

private
checkUniqueArg : {0 allowed : List Nat} -> (allowedSet : KeySet Nat allowed) ->
                 (arg : BlockArg) ->
                 Maybe (0 _ : (sid : Nat) -> argPromisedUniqueSum arg = Just sid -> Not (Elem sid allowed))
checkUniqueArg allowedSet arg with (argPromisedUniqueSum arg) proof eq
  _ | Nothing = Just (\_, eq' => absurd (trans (sym eq) eq'))
  _ | Just sid with (ptGet sid allowedSet.trie) proof getEq
    _ | Just () = Nothing
    _ | Nothing = Just (\sid', eq' =>
        let 0 same : sid = sid'
            same = justInjective (trans (sym eq) eq')
        in replace {p = \s => Not (Elem s allowed)} same (keySetNotElem sid allowedSet getEq))

private
checkNoUniqueArgs : {0 allowed : List Nat} -> (allowedSet : KeySet Nat allowed) ->
                    (args : List BlockArg) ->
                    Maybe (0 _ : All (\a => (sid : Nat) -> argPromisedUniqueSum a = Just sid -> Not (Elem sid allowed)) args)
checkNoUniqueArgs _ [] = Just []
checkNoUniqueArgs allowedSet (a :: as) = do
  Just okHead <- pure (checkUniqueArg allowedSet a) | Nothing => Nothing
  Just okRest <- pure (checkNoUniqueArgs allowedSet as) | Nothing => Nothing
  Just (okHead :: okRest)

private
checkNoUniqueRegions : {0 allowed : List Nat} -> (allowedSet : KeySet Nat allowed) ->
                       (rs : List RegionNode) ->
                       Maybe (0 _ : All (\r => All (\a => (sid : Nat) -> argPromisedUniqueSum a = Just sid -> Not (Elem sid allowed)) r.args) rs)
checkNoUniqueRegions _ [] = Just []
checkNoUniqueRegions allowedSet (r :: rs) = do
  Just okHead <- pure (checkNoUniqueArgs allowedSet r.args) | Nothing => Nothing
  Just okRest <- pure (checkNoUniqueRegions allowedSet rs) | Nothing => Nothing
  Just (okHead :: okRest)

private
checkNoUniqueFn : {0 allowed : List Nat} -> (allowedSet : KeySet Nat allowed) ->
                  (f : FnGraph) -> Maybe (0 _ : FnNoUniquePromoted allowed f)
checkNoUniqueFn allowedSet f with (isUniqueIdentityFn f) proof eq
  _ | True  = Just (UniqueIdExempt eq)
  _ | False = map NoPromotedUniqueArg (checkNoUniqueRegions allowedSet f.regions)

private
checkNoUniqueFns : {0 allowed : List Nat} -> (allowedSet : KeySet Nat allowed) ->
                   (fns : List FnGraph) -> Maybe (0 _ : All (FnNoUniquePromoted allowed) fns)
checkNoUniqueFns _ [] = Just []
checkNoUniqueFns allowedSet (fg :: fgs) = do
  Just okHead <- pure (checkNoUniqueFn allowedSet fg) | Nothing => Nothing
  Just okRest <- pure (checkNoUniqueFns allowedSet fgs) | Nothing => Nothing
  Just (okHead :: okRest)

private
indexSumMetas : (sms : List SumMeta) -> PTrie 12 Nat (sm : SumMeta ** 0 _ : Elem sm sms)
indexSumMetas [] = PTEmpty
indexSumMetas (sm :: sms) =
  let rest = indexSumMetas sms
  in ptPut sm.sumId (sm ** Here) (mapTrie (\x => (x.fst ** There x.snd)) rest)
  where
    mapTrie : {0 d : Nat} -> (a -> b) -> PTrie d k a -> PTrie d k b
    mapTrie _ PTEmpty = PTEmpty
    mapTrie f (PTLeaf xs) = PTLeaf (map (\(k, v) => (k, f v)) xs)
    mapTrie f (PTNode l r) = PTNode (mapTrie f l) (mapTrie f r)

private
indexFgNodes : (xs : List UOpNode) -> PTrie 12 UOpId (nd : UOpNode ** 0 _ : Elem nd xs)
indexFgNodes [] = PTEmpty
indexFgNodes (nd :: ns) =
  let rest = indexFgNodes ns
  in ptPut nd.nodeId (nd ** Here) (mapTrie (\x => (x.fst ** There x.snd)) rest)
  where
    mapTrie : {0 d : Nat} -> (a -> b) -> PTrie d k a -> PTrie d k b
    mapTrie _ PTEmpty = PTEmpty
    mapTrie f (PTLeaf xs) = PTLeaf (map (\(k, v) => (k, f v)) xs)
    mapTrie f (PTNode l r) = PTNode (mapTrie f l) (mapTrie f r)

private
collectAllowedST : (Nat -> ST s Bool) -> List SumMeta ->
                   ST s (allowed : List Nat ** KeySet Nat allowed)
collectAllowedST eligible [] = pure ([] ** emptyKeySet)
collectAllowedST eligible (sm :: sms) = do
  (rest ** ks) <- collectAllowedST eligible sms
  ok <- eligible sm.sumId
  if not ok then pure (rest ** ks)
  else case ptGet sm.sumId ks.trie of
    Just () => pure (rest ** ks)
    Nothing => pure (sm.sumId :: rest ** insertKeySet sm.sumId ks)

private
certifyClosedSums : (env : TypeEnv) -> (fns : List FnGraph) -> (Nat -> ST s Bool) ->
                    ST s (Maybe (allowed : List Nat ** (KeySet Nat allowed, 0 _ : ClosedPromotableSums env fns allowed)))
certifyClosedSums env fns eligible = do
  (allowed ** allowedSet) <- collectAllowedST eligible env.sums
  let metaMap = indexSumMetas env.sums
  pure $ case (checkAllowedSums metaMap allowedSet allowed, checkNoUniqueFns allowedSet fns) of
    (Just closedOk, Just noUniqOk) => Just (allowed ** (allowedSet, MkClosedPromotableSums closedOk noUniqOk))
    _ => Nothing

private
decEqOpCon : (o : Op) -> Maybe (o = OpCon)
decEqOpCon OpCon = Just Refl
decEqOpCon _     = Nothing

private
checkImmortalNode : {0 fgNodes : List UOpNode} -> {0 seen : List UOpId} ->
                    (srcNd : UOpNode) -> (0 inFg : Elem srcNd fgNodes) ->
                    (w : UOpId) -> (0 eqId : srcNd.nodeId = w) ->
                    Maybe (0 _ : PromoOpProof fgNodes seen w)
checkImmortalNode srcNd inFg w eqId with (isImmortalVal srcNd) proof imm
  _ | True  = Just (PromoOpImmortal srcNd inFg eqId imm)
  _ | False = Nothing

private
checkOneOp : {0 fgNodes : List UOpNode} -> {0 seen : List UOpId} ->
             (nodeMap : PTrie 12 UOpId (nd : UOpNode ** 0 _ : Elem nd fgNodes)) ->
             (seenSet : KeySet UOpId seen) ->
             (w : UOpId) -> Maybe (0 _ : PromoOpProof fgNodes seen w)
checkOneOp nodeMap seenSet w with (ptGet w seenSet.trie) proof eq
  _ | Just () = Just (PromoOpEarlier (keySetElem w seenSet eq))
  _ | Nothing = case ptGet w nodeMap of
      Nothing => Nothing
      Just (srcNd ** inFg) => case decEq srcNd.nodeId w of
        No _ => Nothing
        Yes eqId => checkImmortalNode srcNd inFg w eqId

private
certifyOps : {0 fgNodes : List UOpNode} -> {0 seen : List UOpId} ->
             (nodeMap : PTrie 12 UOpId (nd : UOpNode ** 0 _ : Elem nd fgNodes)) ->
             (seenSet : KeySet UOpId seen) ->
             (xs : List UOpId) -> Maybe (0 _ : All (PromoOpProof fgNodes seen) xs)
certifyOps _ _ [] = Just []
certifyOps nodeMap seenSet (v :: vs) = do
  Just opOk <- pure (checkOneOp nodeMap seenSet v) | Nothing => Nothing
  Just rest <- pure (certifyOps nodeMap seenSet vs) | Nothing => Nothing
  Just (opOk :: rest)

private
checkStepNode : {0 fgNodes : List UOpNode} -> {0 allowed : List Nat} -> {0 seen : List UOpId} ->
                (nodeMap : PTrie 12 UOpId (nd : UOpNode ** 0 _ : Elem nd fgNodes)) ->
                (allowedSet : KeySet Nat allowed) ->
                (seenSet : KeySet UOpId seen) ->
                (u : UOpId) -> (0 notSeen : Not (Elem u seen)) ->
                (nd : UOpNode) -> (0 inFg : Elem nd fgNodes) -> (0 eqId : nd.nodeId = u) ->
                Maybe (0 _ : PromotionStep fgNodes allowed seen u)
checkStepNode nodeMap allowedSet seenSet u notSeen nd inFg eqId with (nd.instr) proof instrEq
  _ | InstCon sid cid FreshCell with (ptGet sid allowedSet.trie) proof sumEq
    _ | Just () =
      case (decEqTy nd.ty (TSum sid), decEqOpCon nd.op, certifyOps nodeMap seenSet nd.src) of
        (Yes isSumTy, Just isConOp, Just opsOk) =>
          Just (MkPromotionStep nd sid cid inFg eqId notSeen instrEq isSumTy isConOp
                  (keySetElem sid allowedSet sumEq) opsOk)
        _ => Nothing
    _ | Nothing = Nothing
  _ | _ = Nothing

private
certifyChain : {0 fgNodes : List UOpNode} -> {0 allowed : List Nat} -> {0 seen : List UOpId} ->
               (nodeMap : PTrie 12 UOpId (nd : UOpNode ** 0 _ : Elem nd fgNodes)) ->
               (allowedSet : KeySet Nat allowed) ->
               (seenSet : KeySet UOpId seen) ->
               (order : List UOpId) ->
               Maybe (KeySet UOpId order, 0 _ : PromotionChain fgNodes allowed seen order)
certifyChain _ _ _ [] = Just (emptyKeySet, PromoNil)
certifyChain nodeMap allowedSet seenSet (u :: us) with (ptGet u seenSet.trie) proof notEq
  _ | Just () = Nothing
  _ | Nothing = case ptGet u nodeMap of
      Nothing => Nothing
      Just (nd ** inFg) => case decEq nd.nodeId u of
        No _ => Nothing
        Yes eqId => do
          Just step <- pure (checkStepNode nodeMap allowedSet seenSet u (keySetNotElem u seenSet notEq) nd inFg eqId)
            | Nothing => Nothing
          Just (promRest, chainRest) <- pure (certifyChain nodeMap allowedSet (insertKeySet u seenSet) us)
            | Nothing => Nothing
          Just (insertKeySet u promRest, PromoCons step chainRest)

private
matchOneNode : {0 allowed : List Nat} -> {0 promoted : List UOpId} ->
               {0 bs, as : List UOpNode} ->
               (allowedSet : KeySet Nat allowed) ->
               (promSet : KeySet UOpId promoted) ->
               (b : UOpNode) ->
               (asLive : List UOpNode) -> {0 eqAs : asLive = as} ->
               (0 rest : PromotedNodesMatch allowed promoted bs as) ->
               (out : List UOpNode ** 0 _ : PromotedNodesMatch allowed promoted (b :: bs) out)
matchOneNode allowedSet promSet b asLive {eqAs = Refl} rest with (b.instr) proof bInstr
  _ | InstCon sid cid FreshCell with (ptGet b.nodeId promSet.trie) proof pEq
    _ | Just () with (ptGet sid allowedSet.trie) proof sEq
      _ | Just () with (decEqTy b.ty (TSum sid))
        _ | Yes bTy =
          let a = (mkStmtNode b.nodeId (TSum sid) b.home b.src (InstCon sid cid StaticCell)).node
          in (a :: asLive ** FlipToStatic (keySetElem b.nodeId promSet pEq)
                                          (keySetElem sid allowedSet sEq)
                                          bInstr bTy Refl (sym bTy) Refl Refl Refl rest)
        _ | No _ = (b :: asLive ** KeepPromoNode Refl rest)
      _ | Nothing = (b :: asLive ** KeepPromoNode Refl rest)
    _ | Nothing = (b :: asLive ** KeepPromoNode Refl rest)
  _ | _ = (b :: asLive ** KeepPromoNode Refl rest)

private
buildMatchedNodes : {0 allowed : List Nat} -> {0 promoted : List UOpId} ->
                    (allowedSet : KeySet Nat allowed) ->
                    (promSet : KeySet UOpId promoted) ->
                    (bs : List UOpNode) ->
                    (as : List UOpNode ** 0 _ : PromotedNodesMatch allowed promoted bs as)
buildMatchedNodes _ _ [] = ([] ** PromoMatchNil)
buildMatchedNodes allowedSet promSet (b :: bs) =
  let (as ** rest) = buildMatchedNodes allowedSet promSet bs
  in matchOneNode allowedSet promSet b as {eqAs = Refl} rest

private
certifyFnPromotion : {0 env : TypeEnv} -> {0 fns : List FnGraph} -> {0 allowed : List Nat} ->
                     (allowedSet : KeySet Nat allowed) ->
                     (0 closedOk : ClosedPromotableSums env fns allowed) ->
                     (fg : FnGraph) -> (order : List UOpId) ->
                     Maybe (Subset FnGraph (StaticPromoteFnWitness env fns fg))
certifyFnPromotion allowedSet closedOk fg order = do
  let nodeMap = indexFgNodes fg.nodes
  Just (promSet, chainOk) <- pure (certifyChain nodeMap allowedSet emptyKeySet order) | Nothing => Nothing
  let (afterNodes ** matchedOk) = buildMatchedNodes allowedSet promSet fg.nodes
      after = { nodes := afterNodes } fg
      0 w = MkStaticPromoteFnWitness allowed order closedOk chainOk matchedOk Refl Refl Refl Refl Refl
  Just (Element after w)

private
hasFreshCon : FnGraph -> Bool
hasFreshCon fg = any (\n => case n.instr of InstCon _ _ FreshCell => True; _ => False) fg.nodes

-- Only a fresh constructor can become static. A reference to a static
-- literal by itself does not require a worklist.
-- Returns the exact Kahn pop order of promoted node IDs.
promoteFnST : (Nat -> ST s Bool) -> FnGraph -> ST s (Maybe (List UOpId))
promoteFnST eligible fg = do
    let nCap = definitionCapacity fg
    immortals  <- newSTBitSet nCap
    readySeeds <- newSTVec 16
    elig       <- newSTVec 16
    orderVec   <- newSTVec 16
    forEachST fg.nodes $ \nd => case nd.instr of
      InstCon sid _ FreshCell => whenST !(eligible sid) $ do
        ignore (pushSTVec elig nd)
      _ => whenST (isImmortalVal nd) (setBitST immortals nd.nodeId)
    nElig <- lenSTVec elig
    ifST (nElig == 0) (pure Nothing) $ do
      waiting <- newSTTable nCap
      remDeps <- newSTArray nElig (the Nat 0)
      -- Record one edge per outstanding operand, including repeated fields.
      -- Initial satisfied `immortals` are kept strictly disjoint from `readySeeds`
      -- so an immortal can never appear in the promoted `VisitedView`.
      forRangeST 0 nElig $ \ci => do
        Just nd <- readSTVec elig ci | Nothing => pure ()
        let owe : Nat -> UOpId -> ST s Nat
            owe count u = do
              False <- testBitST immortals u | True => pure count
              consNatMap waiting u ci
              pure (S count)
        unk <- foldListST owe 0 nd.src
        ifST (unk == 0) (ignore (pushSTVec readySeeds nd.nodeId)) (writeSTArrayNat remDeps ci unk)
      seeds <- toListSTVec readySeeds
      Right _ <- visitOnceCheckedST nCap seeds (\u => do
        ignore (pushSTVec orderVec u)
        nexts <- newSTVec 4
        forEachST !(lookupNatMapOr waiting u []) $ \ci => do
          Just (S k) <- readSTArrayNat remDeps ci | _ => pure ()
          writeSTArrayNat remDeps ci k
          whenST (k == 0) $
            whenJustST !(readSTVec elig ci) (\nd => ignore (pushSTVec nexts nd.nodeId))
        toListSTVec nexts) | Left _ => pure Nothing
      ord <- toListSTVec orderVec
      pure (if isNil ord then Nothing else Just ord)

export
data Promotion : (0 imports : RustRegistry) -> (0 input : UIRModule) -> Type where
  StaticCells : (out : UIRModule) -> (0 ok : LinkedProof PhPostArrays imports out) ->
                Nat -> Promotion imports input

export (.promoted) : Promotion imports m -> UIRModule
(.promoted) (StaticCells m _ _) = m
export (.promotedCount) : Promotion imports m -> Nat
(.promotedCount) (StaticCells _ _ n) = n
export
0 promotionOk : (p : Promotion imports m) -> LinkedProof PhPostArrays imports p.promoted
promotionOk (StaticCells _ ok _) = ok

||| The input phase excludes resets. Reuse pairing only sees the resulting
||| allocation forms, so a promoted cell cannot be its fresh destination.
export
runStaticPromotion : (imports : RustRegistry) -> (0 src : SourceGraph hw imports) -> {0 m : UIRModule} ->
                     (1 job : Pipeline.Start src PromoteAt imports m m) -> LinkedProof PhPostArrays imports m ->
                     Either VerifyError (Change {a=Promotion imports m} src Nothing Nothing PhPostArrays PhPostArrays m (.promoted))
runStaticPromotion imports src job linked = takeInput job (\(Given input) => do
    let env = moduleTypeEnvOf input
        (mCompleted, tally, certErr) = runST (\s => do
          eligible <- closedSumsST {s} promotionDependencies env input.fns
          Just (allowed ** (allowedSet, closedOk)) <- certifyClosedSums env input.fns eligible
            | Nothing => pure (Nothing, 0, Just (ErrDuplicateSum 0))
          cnt <- newSTRef (the Nat 0)
          err <- newSTRef (the (Maybe VerifyError) Nothing)
          done <- sweep {stable = \_ => ()} {task = \_ => ()} src Nothing PhPostArrays input linked
                    (\fg => pure (if hasFreshCon fg then Run () else Reuse ()))
                    (\fg, () => do
                      Just ord <- promoteFnST eligible fg | Nothing => pure keep
                      case certifyFnPromotion allowedSet closedOk fg ord of
                        Nothing => do
                          let badId = case ord of
                                (u :: _) => u
                                []       => fst (allot emptyBound)
                          writeSTRef err (Just (ErrInFunction fg.fnName (ErrPhaseViolation PhPostArrays OpCon badId)))
                          pure keep
                        Just (Element after witness) => do
                          modifySTRef cnt (+ length ord)
                          pure (promoteStaticEdit after witness))
                    (\_ => pure ())
          pure (Just done, !(readSTRef cnt), !(readSTRef err)))
    case (certErr, mCompleted) of
      (Just err, _) => Left err
      (Nothing, Nothing) => Left (ErrDuplicateSum 0)
      (Nothing, Just completed) =>
        if tally == 0
          then Right (Revised (StaticCells input linked 0) (unchanged linked))
          else do
            let out = output completed
            ok <- checkLinked PhPostArrays imports out
            Right (Revised (StaticCells out ok tally) (evidence completed)))
