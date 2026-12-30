-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module DAG cases and closed `Finite` swarm vocabulary for `Core.ParallelCheck` fuzzing.
module FuzzChecker.AST

import Core.ParallelCheck
import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import Test.Search.Finite

%default total

public export
data DagCaseKind = DagAcyclic | DagSelfDep | DagDuplicate | DagCycle

public export
Eq DagCaseKind where
  DagAcyclic == DagAcyclic = True; DagSelfDep == DagSelfDep = True
  DagDuplicate == DagDuplicate = True; DagCycle == DagCycle = True; _ == _ = False

public export
Show DagCaseKind where
  show DagAcyclic = "acyclic"; show DagSelfDep = "self-dep"; show DagDuplicate = "duplicate"; show DagCycle = "cycle"

public export
record ParallelCase where
  constructor MkParallelCase
  kind          : DagCaseKind
  budget        : CoreBudget
  units         : List RawUnit
  shuffledUnits : List RawUnit
  arrivalPerm   : List Nat
  digests       : List Bits64

public export
Show ParallelCase where
  show c = "ParallelCase(kind=" ++ show c.kind ++ ", cores=" ++ show (pCoreCount c.budget)
        ++ ", n=" ++ show (length c.units) ++ ")"

public export
record Tag (0 tag : Type) (n : Nat) where
  constructor MkTag
  idx : Fin n

public export
{0 tag : Type} -> {0 n : Nat} -> Eq (Tag tag n) where
  a == b = a.idx == b.idx

public export
{0 tag : Type} -> {n : Nat} -> Finite (Tag tag n) where
  count = n; toFin = (.idx); fromFin = MkTag; toFrom (MkTag _) = Refl; fromTo _ = Refl

public export data ParTag : Type where
public export ParFeat : Type; ParFeat = Tag ParTag 12

public export
Show (Tag ParTag 12) where
  show (MkTag i) = index i
    [ "empty", "chain", "diamond", "wide-layer", "dup-deps", "ext-deps"
    , "zero-cost", "tied-costs", "single-core", "many-cores", "cycle-err", "self-dep-err" ]

public export
pfEmpty, pfChain, pfDiamond, pfWideLayer, pfDupDeps, pfExtDeps,
  pfZeroCost, pfTiedCosts, pfSingleCore, pfManyCores, pfCycle, pfSelfDep : ParFeat
pfEmpty = MkTag 0; pfChain = MkTag 1; pfDiamond = MkTag 2; pfWideLayer = MkTag 3
pfDupDeps = MkTag 4; pfExtDeps = MkTag 5; pfZeroCost = MkTag 6; pfTiedCosts = MkTag 7
pfSingleCore = MkTag 8; pfManyCores = MkTag 9; pfCycle = MkTag 10; pfSelfDep = MkTag 11
