-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module DAG cases and closed `Finite` swarm vocabulary for
||| `Core.ParallelCheck` fuzzing.
module FuzzChecker.AST

import Core.ParallelCheck
import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Test.Search.Finite

%default total

||| Kind of module dependency DAG case for `Core.ParallelCheck`.
public export
data DagCaseKind = DagAcyclic | DagSelfDep | DagDuplicate | DagCycle

public export
Eq DagCaseKind where
  DagAcyclic   == DagAcyclic   = True
  DagSelfDep   == DagSelfDep   = True
  DagDuplicate == DagDuplicate = True
  DagCycle     == DagCycle     = True
  _            == _            = False

public export
Show DagCaseKind where
  show DagAcyclic   = "acyclic"
  show DagSelfDep   = "self-dep"
  show DagDuplicate = "duplicate"
  show DagCycle     = "cycle"

||| Case for `Core.ParallelCheck` wave partition & `setSlotComm`.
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

||| `Core.ParallelCheck` swarm & coverage feature vocabulary.
public export
data ParFeat
  = PFEmpty | PFChain | PFDiamond | PFWideLayer | PFDupDeps | PFExtDeps
  | PFZeroCost | PFTiedCosts | PFSingleCore | PFManyCores | PFCycle | PFSelfDep

public export
Show ParFeat where
  show PFEmpty = "empty"; show PFChain = "chain"; show PFDiamond = "diamond"
  show PFWideLayer = "wide-layer"; show PFDupDeps = "dup-deps"; show PFExtDeps = "ext-deps"
  show PFZeroCost = "zero-cost"; show PFTiedCosts = "tied-costs"
  show PFSingleCore = "single-core"; show PFManyCores = "many-cores"
  show PFCycle = "cycle-err"; show PFSelfDep = "self-dep-err"

public export
Finite ParFeat where
  count = 12
  toFin PFEmpty = 0; toFin PFChain = 1; toFin PFDiamond = 2; toFin PFWideLayer = 3
  toFin PFDupDeps = 4; toFin PFExtDeps = 5; toFin PFZeroCost = 6; toFin PFTiedCosts = 7
  toFin PFSingleCore = 8; toFin PFManyCores = 9; toFin PFCycle = 10; toFin PFSelfDep = 11
  fromFin 0  = PFEmpty; fromFin 1  = PFChain; fromFin 2  = PFDiamond; fromFin 3  = PFWideLayer
  fromFin 4  = PFDupDeps; fromFin 5  = PFExtDeps; fromFin 6  = PFZeroCost; fromFin 7  = PFTiedCosts
  fromFin 8  = PFSingleCore; fromFin 9  = PFManyCores; fromFin 10 = PFCycle; fromFin 11 = PFSelfDep
  toFrom PFEmpty = Refl; toFrom PFChain = Refl; toFrom PFDiamond = Refl; toFrom PFWideLayer = Refl
  toFrom PFDupDeps = Refl; toFrom PFExtDeps = Refl; toFrom PFZeroCost = Refl; toFrom PFTiedCosts = Refl
  toFrom PFSingleCore = Refl; toFrom PFManyCores = Refl; toFrom PFCycle = Refl; toFrom PFSelfDep = Refl
  fromTo 0  = Refl; fromTo 1  = Refl; fromTo 2  = Refl; fromTo 3  = Refl
  fromTo 4  = Refl; fromTo 5  = Refl; fromTo 6  = Refl; fromTo 7  = Refl
  fromTo 8  = Refl; fromTo 9  = Refl; fromTo 10 = Refl; fromTo 11 = Refl

public export
Eq ParFeat where
  a == b = finiteEq a b
