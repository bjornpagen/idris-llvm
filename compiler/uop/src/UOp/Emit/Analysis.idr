-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Human-readable layout diagnostics.
module UOp.Emit.Analysis

import Data.String
import UOp.Pass.Layout
import UOp.TargetProofs
import UOp.Types

%default total

||| Human-readable physical ADT layout summary for `--dump-layout`.
public export
dumpLayoutTable : LayoutTable -> String
dumpLayoutTable lt =
  fastConcat $
    ("=== Physical ADT Layouts (" ++ targetName (hwTargetId lt.target)
     ++ ", DMP=" ++ (if hwHasDmp lt.target then "on" else "off") ++ ") ===\n")
    :: map dumpSum lt.sums
  where
    dumpSlot : FieldSlot -> String
    dumpSlot fs =
      "    off=" ++ show fs.byteOffset ++ " sz=" ++ show fs.byteSize
      ++ " logical=" ++ show fs.logicalIdx
      ++ (if fs.isDmpPtr then " [DMP-ptr] " else " [scalar]  ")
      ++ showTy fs.ty ++ "\n"

    dumpCtor : CtorLayout -> String
    dumpCtor cl =
      fastConcat $
        ("  ctor #" ++ show cl.ctorId ++ (if ctorIsAtom cl then " [atom]" else " [cell]")
         ++ " size=" ++ show (ctorTotalBytes cl) ++ "B align=" ++ show (ctorAlign cl)
         ++ " dmpPtrs=" ++ show (ctorPtrFieldCount cl) ++ "\n")
        :: map dumpSlot (ctorFields cl)

    reprCounts : SumRepr -> (Nat, Nat)
    reprCounts SLZeroWord                    = (0, 0)
    reprCounts (SLPureEnum n)                = (0, n)
    reprCounts (SLNullPtrOption _ _ _ _)     = (0, 1)
    reprCounts (SLScalarNiche _ _ _ _ _ _)   = (0, 1)
    reprCounts (SLScalarEither _ _ _ _ _ _ _) = (0, 0)
    reprCounts (SLBitPacked _ _ _)           = (0, 0)
    reprCounts (SLInlineProd _ _)            = (0, 0)
    reprCounts (SLInlineOption _ _ _ _)      = (0, 1)
    reprCounts (SLInlineEither _ _ _ _ _)    = (0, 0)
    reprCounts SLSingle                      = (0, 0)
    reprCounts (SLPtrNiche u n)              = (u, n)
    reprCounts SLTagged                      = (0, 0)

    dumpSum : SumLayoutInfo -> String
    dumpSum si =
      let (untagged, niches) = reprCounts si.repr
      in fastConcat $
           ("sum #" ++ show si.sumId ++ " [" ++ show (sumKind si) ++ "] maxCell="
            ++ show si.maxCellBytes ++ "B untagged=" ++ show untagged
            ++ " niches=" ++ show niches ++ " repr=" ++ show si.repr ++ "\n")
           :: map dumpCtor si.ctors
