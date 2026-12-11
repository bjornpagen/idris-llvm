-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Automatic Struct-of-Arrays (SoA) unboxing pass for flat single-constructor
||| scalar products (`TArray rank elemTy` and `TLArray 1 elemTy`), backed by
||| flat O(1) `Linear.ST` graph indexing, escape analysis, and column rewriting.
|||
||| Splits non-escaping arrays of flat scalar products (`(F64, F64)`, `Vec3`,
||| nested `((F32, F32), F32)`, etc.) into K contiguous unboxed scalar column
||| arrays, eliminates per-element `OpCon` allocations inside `OpArrayBuild`
||| and `OpStore`, rewrites `OpField (OpArrayIndex arr idx) j` chains directly
||| into unit-stride scalar `OpArrayIndex col_j idx` (and `OpLoad col_j idx`),
||| and lowers `OpDrop arr` directly to K column drops.
module UOp.Pass.SoAUnbox

import Linear.ST
import UOp.Arena
import UOp.Types
import UOp.Wire
import public UOp.Pass.SoAUnboxTypes
import public UOp.Pass.SoAUnboxPlan
import public UOp.Pass.SoAUnboxApply

%hide Prelude.(>>)
%default total

||| Unbox all non-escaping flat-product arrays in one function `fg`.
||| Each step strictly reduces the number of flat-product array nodes, so the
||| fixpoint converges in at most `length fg.nodes` steps.
public export
runSoAUnboxFnWithStats : List (Nat, List (List Ty)) -> FnGraph -> (FnGraph, SoAStats)
runSoAUnboxFnWithStats sums fg0 =
  if not (any (isRawFlatProductArrayNode sums) fg0.nodes)
    then (fg0, zeroSoAStats)
    else runST (\s => do
      fgRef  <- newSTRef {s} fg0
      accRef <- newSTRef {s} zeroSoAStats
      whileFuelST (S (length fg0.nodes)) (do
        fg <- readSTRef fgRef
        gi <- buildGraphIndexST fg
        (mPlan, declined) <- findFirstSoAPlanST sums fg gi
        case mPlan of
          Nothing => do
            modifySTRef accRef (\acc => { candidatesDeclined := acc.candidatesDeclined + declined } acc)
            pure False
          Just plan => do
            (fg1, _, st1) <- applySoAPlanST fg gi plan
            writeSTRef fgRef fg1
            modifySTRef accRef (\acc => addSoAStats acc st1)
            pure True)
      fgF <- readSTRef fgRef
      stF <- readSTRef accRef
      pure (fgF, stF))

public export
runSoAUnboxFn : List (Nat, List (List Ty)) -> FnGraph -> FnGraph
runSoAUnboxFn sums fg = Builtin.fst (runSoAUnboxFnWithStats sums fg)

||| Run Struct-of-Arrays unboxing across every function in a `UIRModule`.
public export
runSoAUnboxWithStats : UIRModule -> (UIRModule, SoAStats)
runSoAUnboxWithStats mod =
  let (fns', st) = go mod.fns
  in ({ fns := fns' } mod, st)
  where
    go : List FnGraph -> (List FnGraph, SoAStats)
    go [] = ([], zeroSoAStats)
    go (fg :: rest) =
      let (fg1, s1) = runSoAUnboxFnWithStats mod.sums fg
          (rs1, s2) = go rest
      in (fg1 :: rs1, addSoAStats s1 s2)

public export
runSoAUnbox : UIRModule -> UIRModule
runSoAUnbox mod = Builtin.fst (runSoAUnboxWithStats mod)
