-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module DAG cases and closed `Finite` swarm vocabulary for `Core.ParallelCheck` fuzzing.
module FuzzChecker.AST

import Core.ParallelCheck
import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import Test.Search.Finite

%default total

public export
record ParFeat where
  constructor MkFeat
  idx : Fin 13

public export
Eq ParFeat where
  a == b = a.idx == b.idx

public export
Finite ParFeat where
  count = 13; toFin = (.idx); fromFin = MkFeat; toFrom (MkFeat _) = Refl; fromTo _ = Refl

public export
Show ParFeat where
  show (MkFeat i) = index i
    [ "empty", "chain", "diamond", "wide-layer", "dup-deps", "ext-deps", "zero-cost"
    , "tied-costs", "single-core", "many-cores", "cycle-err", "self-dep-err", "duplicate-err" ]

public export
pfEmpty, pfChain, pfDiamond, pfWideLayer, pfDupDeps, pfExtDeps, pfZeroCost,
  pfTiedCosts, pfSingleCore, pfManyCores, pfCycle, pfSelfDep, pfDuplicate : ParFeat
pfEmpty = MkFeat 0; pfChain = MkFeat 1; pfDiamond = MkFeat 2; pfWideLayer = MkFeat 3
pfDupDeps = MkFeat 4; pfExtDeps = MkFeat 5; pfZeroCost = MkFeat 6; pfTiedCosts = MkFeat 7
pfSingleCore = MkFeat 8; pfManyCores = MkFeat 9; pfCycle = MkFeat 10; pfSelfDep = MkFeat 11
pfDuplicate = MkFeat 12

||| `refusal` is the error the graph must be refused with, or Nothing for a graph with a plan.
public export
record ParallelCase where
  constructor MkParallelCase
  refusal       : Maybe ParFeat
  budget        : CoreBudget
  units         : List RawUnit
  shuffledUnits : List RawUnit

public export
Show ParallelCase where
  show c = "ParallelCase(refusal=" ++ show c.refusal ++ ", cores=" ++ show (pCoreCount c.budget)
        ++ ", n=" ++ show (length c.units) ++ ")"
