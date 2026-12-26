-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Fuse checked producers into their consumers without changing the
||| consumer's iteration order, accumulator, or arithmetic contract.
module UOp.Pass.ArraysFuse

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.SoAUnbox
import UOp.Pass.SoAUnboxPlan
import UOp.Pass.STTables
import UOp.Pass.Sweep
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Arrays & Rangeify statistics

public export
record ArraysStats where
  constructor MkArraysStats
  arrayBuildsLowered, larrayMovesVerified : Nat

public export
Eq ArraysStats where
  a == b = a.arrayBuildsLowered == b.arrayBuildsLowered && a.larrayMovesVerified == b.larrayMovesVerified

public export
Show ArraysStats where
  show s = "ArraysStats{builds=" ++ show s.arrayBuildsLowered ++ ", larrayMoves=" ++ show s.larrayMovesVerified ++ "}"

public export zeroArraysStats : ArraysStats; zeroArraysStats = MkArraysStats 0 0

-- Mutable `Linear.ST` arena state & O(1) graph helpers

record ArrST (0 s : Type) where
  constructor MkArrST
  nodes   : STMap UOpId s UOpNode
  rgns    : STMap RegionId s RegionNode

-- An induction parameter and a checked index both denote [0, extent)
-- within their verified scope. A recursive argument gives no such fact.
indexDomainST : ArrST s -> STMap UOpId s UOpId -> UOpNode -> ST s ()
indexDomainST st bounds n = case (n.instr, n.src) of
  (InstRange _ body, [ext]) => bind body [ext]
  (InstReduce _ _ body, [ext, _]) => bind body [ext]
  (InstArrayBuild _ body, exts) => bind body exts
  (InstGuard g _ _, xs) => case guardCondition g xs of
    Just (Guarded _ (SignedIndexBelow ext) _) => insertNatMap bounds n.nodeId ext
    _ => pure ()
  _ => pure ()
  where
    bind : RegionId -> List UOpId -> ST s ()
    bind rid exts = do
      Just body <- lookupNatMap st.rgns rid | Nothing => pure ()
      forEachST (zip body.params exts) (\(iv, ext) => insertNatMap bounds iv ext)

record Pull where
  constructor MkPull
  access, producer : UOpId
  home : RegionId
  body : RegionNode
  bindings : List (UOpId, UOpId)
  value : UOpId

-- Each use can run zero or many times. In a verified empty spine only
-- floating recipes remain. A captured owner would still be retained for
-- each element and released on array destruction, even for a pure body.
pullST : ArrST s -> STIdTable UOpId s Nat -> STMap UOpId s UOpId -> UOpNode -> ST s (Maybe Pull)
pullST st uses bounds n = do
  let (OpArrayIndex, prodId :: args) = (n.op, n.src) | _ => pure Nothing
  Just prod <- lookupNatMap st.nodes prodId | Nothing => pure Nothing
  let InstArrayBuild rank rid = prod.instr | _ => pure Nothing
  Just 1 <- readIdTable uses prodId | _ => pure Nothing
  Just body <- lookupNatMap st.rgns rid | Nothing => pure Nothing
  let ([], []) = (body.stmts, body.decls) | _ => pure Nothing
  Just term <- lookupNatMap st.nodes body.term | Nothing => pure Nothing
  let (InstReturn, [v]) = (term.instr, term.src) | _ => pure Nothing
  True <- ifST (isManagedTy n.ty) (map (maybe False isImmortalVal) (lookupNatMap st.nodes v)) (pure True)
    | False => pure Nothing
  True <- fitsExtentsST upper (denseArrayLimit rank (tySize n.ty)) prod.src | False => pure Nothing
  Just bindings <- bindAxes rank body.params args prod.src | Nothing => pure Nothing
  pure (Just (MkPull n.nodeId prodId n.home body bindings v))
  where
    literal : UOpId -> ST s (Maybe Integer)
    literal = literalExtentST st.nodes

    -- Preserve the checked allocation even for rank one. A successful
    -- guard gives an upper bound without duplicating the guard itself.
    upper : UOpId -> ST s (Maybe Integer)
    upper u = do
      Nothing <- lookupNatMap bounds u | Just len => map (map (subtract 1)) (literal len)
      Just nd <- lookupNatMap st.nodes u | Nothing => pure Nothing
      let InstGuard g _ _ = nd.instr | _ => pure (extentLiteral nd)
      let Just (Guarded _ (SignedSliceWithin _ len) _) = guardCondition g nd.src | _ => pure Nothing
      literal len

    binding : UOpId -> UOpId -> UOpId -> ST s (Maybe (UOpId, UOpId))
    binding p i e = do
      bound <- lookupNatMap bounds i
      if bound == Just e
        then pure (Just (p, i))
        else do
          Just k <- literal e | Nothing => pure Nothing
          ok <- case bound of
            Just len => map (maybe False (<= k)) (upper len)
            Nothing => map (maybe False (\v => 0 <= v && v < k)) (literal i)
          pure (if ok then Just (p, i) else Nothing)

    -- Construct the substitution as we consume the rank. A partial
    -- zip cannot strand a parameter when the old body is deleted.
    bindAxes : Nat -> List UOpId -> List UOpId -> List UOpId ->
               ST s (Maybe (List (UOpId, UOpId)))
    bindAxes Z [] [] [] = pure (Just [])
    bindAxes (S rk) (p :: ps) (i :: is) (e :: es) = do
      Just pair <- binding p i e | Nothing => pure Nothing
      map (map (pair ::)) (bindAxes rk ps is es)
    bindAxes _ _ _ _ = pure Nothing

-- A producer can forward a read from an earlier producer directly.
-- Follow and compress these aliases without assuming a node numbering.
resolve : STMap UOpId s UOpId -> List Pull -> UOpId -> ST s Bool
resolve subst = go []
  where
    go : List UOpId -> List Pull -> UOpId -> ST s Bool
    go path rest u = do
      Just v <- lookupNatMap subst u
        | Nothing => do forEachST path (\k => insertNatMap subst k u); pure True
      case rest of
        [] => pure False
        _ :: ps => go (u :: path) ps v

-- Every chosen producer owns a distinct statement-free body. A read is
-- anchored, so its destination cannot itself be one of the removed bodies.
fusePulls : FnGraph -> ST s (Maybe (Nat, FnGraph))
fusePulls fg0 = do
    let nCap = definitionCapacity fg0
    let st = MkArrST !(newSTNatMap nCap) !(newSTNatMap (regionCapacity fg0))
    forEachST fg0.regions (\r => insertNatMap st.rgns r.rgnId r)
    uses <- newSTIdTable nCap (the Nat 0)
    bounds <- newSTNatMap nCap
    forEachST fg0.nodes (\nd => do
      insertNatMap st.nodes nd.nodeId nd
      forEachST nd.src (\u => modifyIdTable uses u S)
      indexDomainST st bounds nd)
    ps <- foldListST (\acc, n => do
      Just p <- pullST st uses bounds n | Nothing => pure acc
      pure (p :: acc)) [] fg0.nodes
    False <- pure (isNil ps) | True => pure Nothing
    subst <- newSTNatMap nCap
    moves <- newSTNatMap (regionCapacity fg0)
    forEachST ps (\p => do
      forEachST p.bindings (\(u, v) => insertNatMap subst u v)
      v <- lookupNatMapOr subst p.value p.value
      insertNatMap subst p.access v
      insertNatMap moves p.body.rgnId p.home
      deleteNatMap st.nodes p.access
      deleteNatMap st.nodes p.producer
      deleteNatMap st.nodes p.body.term
      deleteNatMap st.rgns p.body.rgnId)
    True <- foldListST (\ok, p => ifST ok (resolve subst ps p.access) (pure False)) True ps
      | False => pure Nothing
    ns <- valuesNatMap st.nodes
    nodes <- mapListST (\n => do
      r <- lookupNatMapOr moves n.home n.home
      src <- remapSrcM (\u => lookupNatMapOr subst u u) n.src
      pure (relabelNode n.nodeId r n src)) ns
    rs <- valuesNatMap st.rgns
    regions <- mapListST (expandStmtsST (\u => do
      live <- containsNatMap st.nodes u
      pure (if live then [u] else []))) rs
    pure (Just (length ps, {nodes := nodes, regions := regions} fg0))

-- Build lowering can change the buffer operand but never introduces an
-- exchange or update. Resolve only the original update IDs after lowering.
verifyLinearMoves : List UOpId -> FnGraph -> ST s Nat
verifyLinearMoves [] _ = pure 0
verifyLinearMoves updates fg = do
  let cap = definitionCapacity fg
  duped <- newSTBitSet cap; nodes <- newSTNatMap cap; home <- newSTNatMap (regionCapacity fg)
  args <- argumentTableST cap fg.regions
  forEachST fg.nodes (\n => do
    insertNatMap nodes n.nodeId n; consNatMap home n.home n
    case (n.op, n.src) of (OpDup, x :: _) => setBitST duped x; _ => pure ())
  foldListST (\count, u => do
    Just n <- lookupNatMap nodes u | Nothing => pure count
    let (buf :: rest) = n.src | [] => pure count
    Just (TLArray _ _) <- lookupValueTyST nodes args buf | _ => pure count
    False <- testBitST duped buf | True => pure count
    False <- pure (elem buf rest) | True => pure count
    case n.instr of
      InstArrayUpdate r => do
        body <- lookupNatMapOr home r []
        pure (if any (\x => elem buf x.src) body then count else S count)
      _ => pure (S count)) 0 updates

-- Every pull consumes one build and one index. Moves have independent
-- accounting even in a function with no possible pulls.
work : List UOpNode -> Nat -> Nat -> List UOpId -> Maybe (Nat, List UOpId)
work [] builds reads updates = case (min builds reads, updates) of
  (0, []) => Nothing
  job => Just job
work (n :: ns) b r us = case n.op of
  OpArrayBuild => work ns (S b) r us
  OpArrayIndex => work ns b (S r) us
  OpExchange => work ns b r (n.nodeId :: us)
  OpArrayUpdate => work ns b r (n.nodeId :: us)
  _ => work ns b r us

lower : STRef s ArraysStats -> (f : FnGraph) -> (Nat, List UOpId) -> ST s (Edit f)
lower stats f (limit, updates) = fuse limit 0 f Keep
  where
    finish : Nat -> FnGraph -> Edit f -> ST s (Edit f)
    finish n g edit = do
      moves <- verifyLinearMoves updates g
      modifySTRef stats (\st => MkArraysStats (st.arrayBuildsLowered + n) (st.larrayMovesVerified + moves))
      pure edit
    fuse : Nat -> Nat -> FnGraph -> Edit f -> ST s (Edit f)
    fuse Z n g edit = finish n g edit
    fuse (S k) n g edit = do
      Just (count, next) <- fusePulls g | Nothing => finish n g edit
      let changed = Replace next.root next.nodes next.regions
      if n + count == limit then finish limit next changed else fuse k (n + count) next changed

export
runArraysPassWithStats : {0 m : VerifiedModule PhPostDefunc imports} -> Unboxed m -> (UIRModule, ArraysStats)
runArraysPassWithStats input = runST (\s => do
  stats <- newSTRef {s} zeroArraysStats
  done <- sweep {stable = \f => work f.nodes 0 0 [] = Nothing} {task = \_ => (Nat, List UOpId)}
                (unboxedModule input) (\f => pure (planned (work f.nodes 0 0 []))) (lower stats) (\_ => pure ())
  pure (output done, !(readSTRef stats)))
