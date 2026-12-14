-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Fuse a pure producer into a checked index. A residual build owns its
||| initializer and shape until emission, even when its result stays local.
module UOp.Pass.ArraysFuse

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Pass.STTables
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
  nodes   : STNatMap s UOpNode
  rgns    : STNatMap s RegionNode

loadArrST : Nat -> FnGraph -> ST s (ArrST s)
loadArrST nCap fg = do
  nodes <- newSTNatMap nCap; rgns <- newSTNatMap (regionCapacity fg)
  forEachST fg.nodes (\nd => insertNatMap nodes nd.nodeId nd)
  forEachST fg.regions (\rn => insertNatMap rgns rn.rgnId rn)
  pure (MkArrST nodes rgns)

remapListST : STNatMap s UOpId -> List UOpId -> ST s (List UOpId)
remapListST _ [] = pure []
remapListST mp (u :: us) = do u' <- lookupNatMapOr mp u u; map (u' ::) (remapListST mp us)

rehomeBodyST : ArrST s -> RegionNode -> RegionId -> STNatMap s UOpId -> ST s ()
rehomeBodyST st oldBody newHome subst = do
  deleteNatMap st.nodes oldBody.term
  deleteNatMap st.rgns oldBody.rgnId
  allN <- valuesNatMap st.nodes
  forEachST allN (\nd => do
    let moved = if nd.home == oldBody.rgnId then { home := newHome } nd else nd
    ss <- remapListST subst nd.src
    insertNatMap st.nodes nd.nodeId ({ src := ss } moved))

-- An induction parameter denotes [0, extent) only inside its own
-- counted body. A recursive argument has no such evidence here.
indexDomainST : ArrST s -> STNatMap s UOpId -> UOpNode -> ST s ()
indexDomainST st bounds n = case (n.instr, n.src) of
  (InstRange _ body, [ext]) => bind body [ext]
  (InstReduce _ body, [ext, _]) => bind body [ext]
  (InstArrayBuild _ body, exts) => bind body exts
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

-- A single syntactic use may execute zero or many times. Only a body
-- with no anchored reads or statements can be skipped or duplicated.
-- Resolve every index before erasing the original indexing operation.
pullST : ArrST s -> STIdTable s Nat -> STNatMap s UOpId -> UOpNode -> ST s (Maybe Pull)
pullST st uses bounds n = do
  let (OpArrayIndex, prodId :: args) = (n.op, n.src) | _ => pure Nothing
  Just prod <- lookupNatMap st.nodes prodId | Nothing => pure Nothing
  let InstArrayBuild rank rid = prod.instr | _ => pure Nothing
  1 <- readIdTableOr uses prodId 0 | _ => pure Nothing
  Just body <- lookupNatMap st.rgns rid | Nothing => pure Nothing
  let ([], []) = (body.stmts, body.decls) | _ => pure Nothing
  Just term <- lookupNatMap st.nodes body.term | Nothing => pure Nothing
  let (InstReturn, [v]) = (term.instr, term.src) | _ => pure Nothing
  True <- shapeFits prod.src | False => pure Nothing
  Just bindings <- bindAxes rank body.params args prod.src | Nothing => pure Nothing
  pure (Just (MkPull n.nodeId prodId n.home body bindings v))
  where
    literal : UOpId -> ST s (Maybe Integer)
    literal u = do
      Just nd <- lookupNatMap st.nodes u | Nothing => pure Nothing
      let InstConst (CBits W64 Signed raw) = nd.instr | _ => pure Nothing
      pure (Just (interpBits W64 Signed raw))

    -- A rank-one count already fits in i64. A larger domain must not
    -- lose a checked multiplication when the build disappears.
    fits : Integer -> List UOpId -> ST s Bool
    fits _ [] = pure True
    fits acc (u :: us) = do
      Just k <- literal u | Nothing => pure False
      let next = acc * k
      if k < 0 || next > 9223372036854775807 then pure False else fits next us

    shapeFits : List UOpId -> ST s Bool
    shapeFits es@(_ :: _ :: _) = fits 1 es
    shapeFits _ = pure True

    binding : UOpId -> UOpId -> UOpId -> ST s (Maybe (UOpId, UOpId))
    binding p i e = do
      bound <- lookupNatMap bounds i
      if bound == Just e
        then pure (Just (p, i))
        else do
          Just v <- literal i | Nothing => pure Nothing
          Just k <- literal e | Nothing => pure Nothing
          pure (if 0 <= v && v < k then Just (p, i) else Nothing)

    -- Construct the substitution as we consume the rank. A partial
    -- zip cannot strand a parameter when the old body is deleted.
    bindAxes : Nat -> List UOpId -> List UOpId -> List UOpId ->
               ST s (Maybe (List (UOpId, UOpId)))
    bindAxes Z [] [] [] = pure (Just [])
    bindAxes (S rk) (p :: ps) (i :: is) (e :: es) = do
      Just pair <- binding p i e | Nothing => pure Nothing
      map (map (pair ::)) (bindAxes rk ps is es)
    bindAxes _ _ _ _ = pure Nothing

findPullST : ArrST s -> STIdTable s Nat -> STNatMap s UOpId -> List UOpNode -> ST s (Maybe Pull)
findPullST _ _ _ [] = pure Nothing
findPullST st uses bounds (n :: ns) = do
  Just p <- pullST st uses bounds n | Nothing => findPullST st uses bounds ns
  pure (Just p)

public export
fuseOnePullArray : FnGraph -> Maybe FnGraph
fuseOnePullArray fg0 = runST (\s => do
    let nCap = definitionCapacity fg0
    st <- loadArrST {s} nCap fg0
    uses <- newSTIdTable nCap (the Nat 0)
    bounds <- newSTNatMap nCap
    forEachST fg0.nodes (\nd => do
      forEachST nd.src (\u => modifyIdTable uses u S)
      indexDomainST st bounds nd)
    Just p <- findPullST st uses bounds fg0.nodes | Nothing => pure Nothing
    substMap <- fromListNatMap nCap p.bindings
    retVal <- lookupNatMapOr substMap p.value p.value
    insertNatMap substMap p.access retVal
    deleteNatMap st.nodes p.access
    deleteNatMap st.nodes p.producer
    rehomeBodyST st p.body p.home substMap
    ns <- valuesNatMap st.nodes; rs <- valuesNatMap st.rgns
    let live = \u => u /= p.access && u /= p.producer
    pure (Just ({ nodes := ns, regions := map (\r => retainBindings r (filter live r.stmts)) rs } fg0)))

-- Build lowering can change the buffer operand but never introduces an
-- exchange or update. Resolve only the original update IDs after lowering.
verifyLinearMoves : List UOpId -> FnGraph -> Nat
verifyLinearMoves [] _ = 0
verifyLinearMoves updates fg =
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
  in runST (\s => do
       duped <- newSTBitSet {s} nCap; nodesTbl <- newSTNatMap nCap; rgnNodes <- newSTNatMap rCap
       args <- argumentTableST nCap fg.regions
       forEachST fg.nodes (\nd => do
         insertNatMap nodesTbl nd.nodeId nd; consNatMap rgnNodes nd.home nd
         case (nd.op, nd.src) of (OpDup, x :: _) => setBitST duped x; _ => pure ())
       cntRef <- newSTRef (the Nat 0)
       forEachST updates (\u => do
         Just n <- lookupNatMap nodesTbl u | Nothing => pure ()
         let (bufId :: restSrc) = n.src | [] => pure ()
         Just (TLArray _ _) <- lookupValueTyST nodesTbl args bufId | _ => pure ()
         isDup <- testBitST duped bufId
         unlessST (isDup || elem bufId restSrc) (
           case n.instr of
             InstArrayUpdate updR => do
               inR <- lookupNatMapOr rgnNodes updR []
               unlessST (any (\inNd => elem bufId inNd.src) inR) (modifySTRef cntRef S)
             _ => modifySTRef cntRef S))
       readSTRef cntRef)

-- Each successful rewrite consumes one build. Resolve move operands
-- on the final graph, retaining all unfused initializers as builds.
lowerBuilds : Nat -> List UOpId -> FnGraph -> (FnGraph, ArraysStats)
lowerBuilds builds updates fg = fuse builds fg
  where
    finish : Nat -> FnGraph -> (FnGraph, ArraysStats)
    finish remaining g =
      (g, MkArraysStats (minus builds remaining) (verifyLinearMoves updates g))

    fuse : Nat -> FnGraph -> (FnGraph, ArraysStats)
    fuse Z g = finish 0 g
    fuse n@(S rest) g = case fuseOnePullArray g of
      Nothing => finish n g
      Just next => fuse rest next

||| One traversal identifies the exact work before allocating mutable
||| tables. Only exchanges and updates can enter the private move list.
export
runArraysOnFn : FnGraph -> (FnGraph, ArraysStats)
runArraysOnFn fg = collect fg.nodes 0 []
  where
    collect : List UOpNode -> Nat -> List UOpId -> (FnGraph, ArraysStats)
    collect [] builds updates = lowerBuilds builds updates fg
    collect (u :: us) builds updates = case u.op of
      OpArrayBuild => collect us (S builds) updates
      OpExchange => collect us builds (u.nodeId :: updates)
      OpArrayUpdate => collect us builds (u.nodeId :: updates)
      _ => collect us builds updates
