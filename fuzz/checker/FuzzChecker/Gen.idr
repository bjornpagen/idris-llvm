-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Swarm-driven `%default total` choice-stream generator for module dependency DAGs.
module FuzzChecker.Gen

import Core.ParallelCheck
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

genAcyclicUnits : Swarm ParFeat -> ParFeat -> (n : Nat) -> Gen (Vect n RawUnit)
genAcyclicUnits sw shape n = do
  names <- genShuffle (map (unitName . finToNat) (range {len = n}))
  go 0 names [] shape !(swarmKeep sw pfDupDeps) !(swarmKeep sw pfExtDeps)
  where
    go : Nat -> Vect m String -> List String -> ParFeat -> Bool -> Bool -> Gen (Vect m RawUnit)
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
  let refused = \why, units => MkParallelCase (Just why) budget units units
  shape <- swarmChoice sw [pfChain, pfDiamond, pfWideLayer, pfDupDeps, pfExtDeps, pfEmpty, pfCycle, pfSelfDep, pfDuplicate]
  case finToNat shape.idx of
    10 => do
      k <- pickNatRange 0 4
      costs <- genVect (S (S k)) (genCost sw)
      pure (refused shape (zipWith (\i, c => MkRawUnit (unitName i) ModuleUnit c [unitName (modNatNZ (S i) (S (S k)) ItIsSucc)]) [0 .. S k] (toList costs)))
    11 => pure (refused shape [MkRawUnit "Mod_self" ModuleUnit !(genCost sw) ["Mod_self"]])
    12 => do
      m <- pickNatRange 0 13
      units <- genAcyclicUnits sw pfDupDeps (S m)
      cost <- genCost sw
      shuffled <- genShuffle ({ cost := cost } (head units) :: units)
      pure (refused shape (toList shuffled))
    _ => do
      n <- if shape == pfEmpty then pure 0 else pickNatRange 1 14
      units <- genAcyclicUnits sw shape n
      shuffled <- genShuffle units
      pure (MkParallelCase Nothing budget (toList units) (toList shuffled))
