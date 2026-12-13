-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Human-readable layout diagnostics and native atom encodings.
module UOp.Emit.Analysis

import Data.List
import Data.Nat
import Data.String
import UOp.Bits
import UOp.Pass.Layout
import UOp.TargetProofs
import UOp.Types

%default total

||| Niche integer value assigned to atom constructor `ctorId` in a `Niched` sum.
public export
nicheValueForAtom : SumLayoutInfo -> Nat -> Maybe Nat
nicheValueForAtom si ctorId =
  let firstN = case si.repr of
                 SLPtrNiche _ f _ => f
                 _                => 0
  in go firstN si.ctors
  where
    go : Nat -> List CtorLayout -> Maybe Nat
    go _    []         = Nothing
    go rank (cl :: cs) =
      if ctorIsAtom cl
        then if cl.ctorId == ctorId then Just rank else go (S rank) cs
        else go rank cs

||| Human-readable physical ADT layout summary for `--dump-layout`.
public export
dumpLayoutTable : LayoutTable -> String
dumpLayoutTable lt =
  "=== Physical ADT Layouts (" ++ lt.target.name
  ++ ", DMP=" ++ (if lt.target.hasDmp then "on" else "off") ++ ") ===\n"
  ++ concatMap dumpSum lt.sums
  where
    dumpSlot : FieldSlot -> String
    dumpSlot fs =
      "    off=" ++ show fs.byteOffset ++ " sz=" ++ show fs.byteSize
      ++ " logical=" ++ show fs.logicalIdx
      ++ (if fs.isDmpPtr then " [DMP-ptr] " else " [scalar]  ")
      ++ showTy fs.ty ++ "\n"

    dumpCtor : CtorLayout -> String
    dumpCtor cl =
      "  ctor #" ++ show cl.ctorId ++ (if ctorIsAtom cl then " [atom]" else " [cell]")
      ++ " size=" ++ show (ctorTotalBytes cl) ++ "B align=" ++ show (ctorAlign cl)
      ++ " dmpPtrs=" ++ show (ctorPtrFieldCount cl) ++ "\n"
      ++ concatMap dumpSlot (ctorFields cl)

    dumpSum : SumLayoutInfo -> String
    dumpSum si =
      let (untagged, firstN, niches) : (Nat, Nat, Nat) =
            case si.repr of
              SLZeroWord       => (0, 0, 0)
              SLPureEnum n     => (0, 0, n)
              SLSingle         => (0, 0, 0)
              SLPtrNiche u f n => (u, f, n)
              SLTagged _       => (0, 0, 0)
      in "sum #" ++ show si.sumId ++ " [" ++ show (sumKind si) ++ "] maxCell="
         ++ show si.maxCellBytes ++ "B untagged=" ++ show untagged
         ++ " niches=" ++ show niches ++ " (first=" ++ show firstN ++ ")\n"
         ++ concatMap dumpCtor si.ctors
