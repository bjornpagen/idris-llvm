-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Human-readable layout diagnostics.
module UOp.Emit.Analysis

import Data.List
import Data.Nat
import Data.String
import UOp.Bits
import UOp.Pass.Layout
import UOp.TargetProofs
import UOp.Types

%default total

||| Human-readable physical ADT layout summary for `--dump-layout`.
public export
dumpLayoutTable : LayoutTable -> String
dumpLayoutTable lt =
  "=== Physical ADT Layouts (" ++ targetName (hwTargetId lt.target)
  ++ ", DMP=" ++ (if hwHasDmp lt.target then "on" else "off") ++ ") ===\n"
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
      let (untagged, niches) : (Nat, Nat) =
            case si.repr of
              SLZeroWord                   => (0, 0)
              SLPureEnum n                 => (0, n)
              SLNullPtrOption _ _ _ _      => (0, 1)
              SLScalarNiche _ _ _ _ _ _    => (0, 1)
              SLScalarEither _ _ _ _ _ _ _ => (0, 0)
              SLBitPacked _ _ _            => (0, 0)
              SLInlineProd _ _             => (0, 0)
              SLInlineOption _ _ _ _       => (0, 1)
              SLInlineEither _ _ _ _ _     => (0, 0)
              SLSingle                     => (0, 0)
              SLPtrNiche u n               => (u, n)
              SLTagged                     => (0, 0)
      in "sum #" ++ show si.sumId ++ " [" ++ show (sumKind si) ++ "] maxCell="
         ++ show si.maxCellBytes ++ "B untagged=" ++ show untagged
         ++ " niches=" ++ show niches ++ " repr=" ++ show si.repr ++ "\n"
         ++ concatMap dumpCtor si.ctors
