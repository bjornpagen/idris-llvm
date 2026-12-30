-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Swarm-driven `%default total` choice-stream generator for module dependency DAGs.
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
  single <- swarmKeep sw pfSingleCore
  many <- swarmKeep sw pfManyCores
  if single && not many then pure (MkCoreBudget 0) else map MkCoreBudget (pickNatRange 1 15)

genCost : Swarm ParFeat -> Gen Nat
genCost sw = do
  if !(swarmKeep sw pfZeroCost) then pure 0
  else if !(swarmKeep sw pfTiedCosts) then map (\i => index i [10, 50, 200]) (genFin 3)
  else pickNatRange 1 5000

pickSubset : List a -> Gen (List a)
pickSubset [] = pure []
pickSubset (x :: xs) = do keep <- genBool; rest <- pickSubset xs; pure (if keep then x :: rest else rest)

genAcyclicUnits : Swarm ParFeat -> Nat -> Gen (List RawUnit)
genAcyclicUnits _ Z = pure []
genAcyclicUnits sw n = do
  names <- map toList (genShuffle (map (unitName . finToNat) (range {len = n})))
  shape <- swarmChoice sw [pfChain, pfDiamond, pfWideLayer, pfDupDeps, pfExtDeps]
  go 0 names [] shape !(swarmKeep sw pfDupDeps) !(swarmKeep sw pfExtDeps)
  where
    go : Nat -> List String -> List String -> ParFeat -> Bool -> Bool -> Gen (List RawUnit)
    go _ [] _ _ _ _ = pure []
    go idx (nm :: rest) prev shape addDups addExt = do
      c <- genCost sw
      kind <- map (\b => if b then ModuleUnit else DeclBodyUnit) genBool
      baseDeps <- case (prev, finToNat shape.idx) of
        ([], _) => pure []
        (p :: _, 1) => pure [p]
        (_, 3) => if idx < divNatNZ n 2 ItIsSucc then pure [] else pickSubset (take 2 prev)
        (_, 2) => pure (if idx == 0 then [] else if idx + 1 == n then prev else take 1 (reverse prev))
        _ => pickSubset prev
      let deps = (if addDups then baseDeps ++ take 1 baseDeps else baseDeps)
              ++ (if addExt then ["Prelude", "Data.List"] else [])
      map (MkRawUnit nm kind c deps ::) (go (S idx) rest (nm :: prev) shape addDups addExt)

public export
genParallelCase : Gen ParallelCase
genParallelCase = do
  sw <- genSwarm {f = ParFeat}
  budget <- genBudget sw
  wantEmpty <- swarmKeep sw pfEmpty
  wantCycle <- swarmKeep sw pfCycle
  wantSelf  <- swarmKeep sw pfSelfDep
  if wantCycle && not wantEmpty then do
    k <- pickNatRange 0 4
    costs <- genVect (S (S k)) (genCost sw)
    let cycUnits = zipWith (\i, c => MkRawUnit (unitName i) ModuleUnit c [unitName (modNatNZ (S i) (S (S k)) ItIsSucc)]) [0 .. S k] (toList costs)
    pure (MkParallelCase DagCycle budget cycUnits cycUnits [] [])
  else if wantSelf && not wantEmpty then do
    c <- genCost sw
    let u0 = MkRawUnit "Mod_self" ModuleUnit c ["Mod_self"]
    pure (MkParallelCase DagSelfDep budget [u0] [u0] [] [])
  else do
    n <- if wantEmpty then pure 0 else pickNatRange 1 14
    units <- genAcyclicUnits sw n
    shuf <- map toList (genShuffle (fromList units))
    arrPerm <- map toList (genShuffle (map finToNat (range {len = n})))
    digests <- map toList (genVect n pickBits64)
    pure (MkParallelCase DagAcyclic budget units shuf arrPerm digests)
