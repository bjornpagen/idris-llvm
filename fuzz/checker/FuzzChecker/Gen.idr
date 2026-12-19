-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Swarm-driven `%default total` choice-stream generator for acyclic and
||| error-contract module dependency DAGs (`genParallelCase`).
module FuzzChecker.Gen

import Core.ParallelCheck
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import FuzzChecker.AST
import Test.Search

%default total

unitName : Nat -> String
unitName i = "Mod_" ++ (if i < 10 then "0" else "") ++ show i

genBudget : Swarm ParFeat -> Gen CoreBudget
genBudget sw = do
  single <- swarmKeep sw PFSingleCore
  many   <- swarmKeep sw PFManyCores
  if single && not many
    then pure (MkCoreBudget 0)
    else do k <- pickNatRange 1 15; pure (MkCoreBudget k)

genCost : Swarm ParFeat -> Gen Nat
genCost sw = do
  wantZero <- swarmKeep sw PFZeroCost
  wantTied <- swarmKeep sw PFTiedCosts
  if wantZero
    then pure 0
    else if wantTied
      then map (\i => index i [10, 50, 200]) (genFin 3)
      else pickNatRange 1 5000

pickSubset : List a -> Gen (List a)
pickSubset [] = pure []
pickSubset (x :: xs) = do
  keep <- genBool
  rest <- pickSubset xs
  pure (if keep then x :: rest else rest)

genAcyclicUnits : Swarm ParFeat -> (n : Nat) -> Gen (List RawUnit)
genAcyclicUnits _ Z = pure []
genAcyclicUnits sw n = do
  let rawNames = map (unitName . finToNat) (range {len = n})
  namesV <- genShuffle rawNames
  let names = toList namesV
  shape <- swarmChoice sw [PFChain, PFDiamond, PFWideLayer, PFDupDeps, PFExtDeps]
  addDups <- swarmKeep sw PFDupDeps
  addExt  <- swarmKeep sw PFExtDeps
  go 0 names [] shape addDups addExt
  where
    go : Nat -> List String -> List String -> ParFeat -> Bool -> Bool -> Gen (List RawUnit)
    go _ [] _ _ _ _ = pure []
    go idx (nm :: rest) prev shape addDups addExt = do
      c <- genCost sw
      kind <- map (\b => if b then ModuleUnit else DeclBodyUnit) genBool
      baseDeps <- case (shape, prev) of
        (_, []) => pure []
        (PFChain, p :: _) => pure [p]
        (PFWideLayer, _) => if idx < divNatNZ n 2 ItIsSucc then pure [] else pickSubset (take 2 prev)
        (PFDiamond, _) =>
          if idx == 0 then pure []
          else if idx + 1 == n then pure prev
          else pure (take 1 (reverse prev))
        _ => pickSubset prev
      let dupDeps = if addDups then baseDeps ++ take 1 baseDeps else baseDeps
          extDeps = if addExt then dupDeps ++ ["Prelude", "Data.List"] else dupDeps
      tl <- go (S idx) rest (nm :: prev) shape addDups addExt
      pure (MkRawUnit nm kind c extDeps :: tl)

public export
genParallelCase : Gen ParallelCase
genParallelCase = do
  sw <- genSwarm {f = ParFeat}
  budget <- genBudget sw
  wantEmpty <- swarmKeep sw PFEmpty
  wantCycle <- swarmKeep sw PFCycle
  wantSelf  <- swarmKeep sw PFSelfDep
  if wantCycle && not wantEmpty
    then do
      k <- pickNatRange 0 4
      let n = S (S k)
      costs <- genVect n (genCost sw)
      let cycUnits = zipWith (\i, c =>
            let nextIdx = modNatNZ (S i) (S (S k)) ItIsSucc
            in MkRawUnit (unitName i) ModuleUnit c [unitName nextIdx]) [0 .. S k] (toList costs)
      pure (MkParallelCase DagCycle budget cycUnits cycUnits [] [])
    else if wantSelf && not wantEmpty
      then do
        c <- genCost sw
        let u0 = MkRawUnit "Mod_self" ModuleUnit c ["Mod_self"]
        pure (MkParallelCase DagSelfDep budget [u0] [u0] [] [])
      else do
    n <- if wantEmpty then pure 0 else pickNatRange 1 14
    units <- genAcyclicUnits sw n
    let uVec = fromList units
    shufVec <- genShuffle uVec
    let idxs = map finToNat (range {len = n})
    arrPerm <- genShuffle idxs
    digests <- genVect n pickBits64
    pure (MkParallelCase DagAcyclic budget units (toList shufVec) (toList arrPerm) (toList digests))
