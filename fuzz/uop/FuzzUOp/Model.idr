-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed search vocabularies and the inputs each property consumes.
module FuzzUOp.Model

import Data.Fin
import Data.List
import Test.Search
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Schedule.Apply
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

------------------------------------------------------------------------------
-- 1. Closed Finite Swarm Knobs (12 orthogonal compiler-stress axes)
------------------------------------------------------------------------------

public export
data SwarmKnob
  = KArithCancel
  | KDivConst
  | KHwBitOps
  | KFpFma
  | KAdtReuse
  | KClosures
  | KTrmcLoops
  | KFrameCycles
  | KArrayFuse
  | KSoAUnbox
  | KZoneGuards
  | KDevicePlan

public export
Show SwarmKnob where
  show KArithCancel = "arith-cancel"
  show KDivConst    = "divconst"
  show KHwBitOps    = "hw-bitops"
  show KFpFma       = "fp-fma"
  show KAdtReuse    = "adt-reuse"
  show KClosures    = "closures"
  show KTrmcLoops   = "trmc-loops"
  show KFrameCycles = "frame-cycles"
  show KArrayFuse   = "array-fuse"
  show KSoAUnbox    = "soa-unbox"
  show KZoneGuards  = "zone-guards"
  show KDevicePlan  = "device-plan"

public export
Finite SwarmKnob where
  count = 12
  toFin KArithCancel = FZ
  toFin KDivConst    = FS FZ
  toFin KHwBitOps    = FS (FS FZ)
  toFin KFpFma       = FS (FS (FS FZ))
  toFin KAdtReuse    = FS (FS (FS (FS FZ)))
  toFin KClosures    = FS (FS (FS (FS (FS FZ))))
  toFin KTrmcLoops   = FS (FS (FS (FS (FS (FS FZ)))))
  toFin KFrameCycles = FS (FS (FS (FS (FS (FS (FS FZ))))))
  toFin KArrayFuse   = FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))
  toFin KSoAUnbox    = FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))
  toFin KZoneGuards  = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))
  toFin KDevicePlan  = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
  fromFin FZ                                                = KArithCancel
  fromFin (FS FZ)                                           = KDivConst
  fromFin (FS (FS FZ))                                      = KHwBitOps
  fromFin (FS (FS (FS FZ)))                                 = KFpFma
  fromFin (FS (FS (FS (FS FZ))))                            = KAdtReuse
  fromFin (FS (FS (FS (FS (FS FZ)))))                       = KClosures
  fromFin (FS (FS (FS (FS (FS (FS FZ))))))                  = KTrmcLoops
  fromFin (FS (FS (FS (FS (FS (FS (FS FZ)))))))             = KFrameCycles
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))        = KArrayFuse
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))   = KSoAUnbox
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) = KZoneGuards
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) = KDevicePlan
  toFrom KArithCancel = Refl
  toFrom KDivConst    = Refl
  toFrom KHwBitOps    = Refl
  toFrom KFpFma       = Refl
  toFrom KAdtReuse    = Refl
  toFrom KClosures    = Refl
  toFrom KTrmcLoops   = Refl
  toFrom KFrameCycles = Refl
  toFrom KArrayFuse   = Refl
  toFrom KSoAUnbox    = Refl
  toFrom KZoneGuards  = Refl
  toFrom KDevicePlan  = Refl
  fromTo FZ                                                = Refl
  fromTo (FS FZ)                                           = Refl
  fromTo (FS (FS FZ))                                      = Refl
  fromTo (FS (FS (FS FZ)))                                 = Refl
  fromTo (FS (FS (FS (FS FZ))))                            = Refl
  fromTo (FS (FS (FS (FS (FS FZ)))))                       = Refl
  fromTo (FS (FS (FS (FS (FS (FS FZ))))))                  = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS FZ)))))))             = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))        = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))   = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) = Refl

public export
Eq SwarmKnob where
  a == b = finiteEq a b

------------------------------------------------------------------------------
-- 2. Closed Finite Pipeline Feature Vocabulary (18 pass & IR situations)
------------------------------------------------------------------------------

public export
data PipeFeat
  = HitAegraphElim
  | HitDivConstNeg
  | HitDivConstPow2
  | HitDivConstOdd
  | HitDivConstIntMin
  | HitHwBitOps
  | HitFpStrictFma
  | HitDefuncLambda
  | HitZoneGuardElim
  | HitReusePair
  | HitDropSpec
  | HitTrmcLoop
  | HitSelfOrAccumLoop
  | HitFrameCycle
  | HitArrayFuse
  | HitSoAUnbox
  | HitDevicePlan
  | HitZeroLeaks

public export
Show PipeFeat where
  show HitAegraphElim     = "aegraph-elim"
  show HitDivConstNeg     = "divconst-neg"
  show HitDivConstPow2    = "divconst-pow2"
  show HitDivConstOdd     = "divconst-odd"
  show HitDivConstIntMin  = "divconst-intmin"
  show HitHwBitOps        = "hw-bitops"
  show HitFpStrictFma     = "fp-strict-fma"
  show HitDefuncLambda    = "defunc-lambda"
  show HitZoneGuardElim   = "zone-guard-elim"
  show HitReusePair       = "reuse-pair"
  show HitDropSpec        = "dropspec-expand"
  show HitTrmcLoop        = "trmc-loop"
  show HitSelfOrAccumLoop = "self-or-accum-loop"
  show HitFrameCycle      = "frame-cycle"
  show HitArrayFuse       = "array-fuse"
  show HitSoAUnbox        = "soa-unbox"
  show HitDevicePlan      = "device-plan"
  show HitZeroLeaks       = "zero-leaks"

public export
Finite PipeFeat where
  count = 18
  toFin HitAegraphElim     = FZ
  toFin HitDivConstNeg     = FS FZ
  toFin HitDivConstPow2    = FS (FS FZ)
  toFin HitDivConstOdd     = FS (FS (FS FZ))
  toFin HitDivConstIntMin  = FS (FS (FS (FS FZ)))
  toFin HitHwBitOps        = FS (FS (FS (FS (FS FZ))))
  toFin HitFpStrictFma     = FS (FS (FS (FS (FS (FS FZ)))))
  toFin HitDefuncLambda    = FS (FS (FS (FS (FS (FS (FS FZ))))))
  toFin HitZoneGuardElim   = FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))
  toFin HitReusePair       = FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))
  toFin HitDropSpec        = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))
  toFin HitTrmcLoop        = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
  toFin HitSelfOrAccumLoop = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))
  toFin HitFrameCycle      = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))
  toFin HitArrayFuse       = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))
  toFin HitSoAUnbox        = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))
  toFin HitDevicePlan      = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))
  toFin HitZeroLeaks       = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))
  fromFin FZ                                                                          = HitAegraphElim
  fromFin (FS FZ)                                                                     = HitDivConstNeg
  fromFin (FS (FS FZ))                                                                = HitDivConstPow2
  fromFin (FS (FS (FS FZ)))                                                           = HitDivConstOdd
  fromFin (FS (FS (FS (FS FZ))))                                                      = HitDivConstIntMin
  fromFin (FS (FS (FS (FS (FS FZ)))))                                                 = HitHwBitOps
  fromFin (FS (FS (FS (FS (FS (FS FZ))))))                                            = HitFpStrictFma
  fromFin (FS (FS (FS (FS (FS (FS (FS FZ)))))))                                       = HitDefuncLambda
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))                                  = HitZoneGuardElim
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))                             = HitReusePair
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))                        = HitDropSpec
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))                   = HitTrmcLoop
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))              = HitSelfOrAccumLoop
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))         = HitFrameCycle
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))    = HitArrayFuse
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) = HitSoAUnbox
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))) = HitDevicePlan
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))) = HitZeroLeaks
  toFrom HitAegraphElim     = Refl
  toFrom HitDivConstNeg     = Refl
  toFrom HitDivConstPow2    = Refl
  toFrom HitDivConstOdd     = Refl
  toFrom HitDivConstIntMin  = Refl
  toFrom HitHwBitOps        = Refl
  toFrom HitFpStrictFma     = Refl
  toFrom HitDefuncLambda    = Refl
  toFrom HitZoneGuardElim   = Refl
  toFrom HitReusePair       = Refl
  toFrom HitDropSpec        = Refl
  toFrom HitTrmcLoop        = Refl
  toFrom HitSelfOrAccumLoop = Refl
  toFrom HitFrameCycle      = Refl
  toFrom HitArrayFuse       = Refl
  toFrom HitSoAUnbox        = Refl
  toFrom HitDevicePlan      = Refl
  toFrom HitZeroLeaks       = Refl
  fromTo FZ                                                                          = Refl
  fromTo (FS FZ)                                                                     = Refl
  fromTo (FS (FS FZ))                                                                = Refl
  fromTo (FS (FS (FS FZ)))                                                           = Refl
  fromTo (FS (FS (FS (FS FZ))))                                                      = Refl
  fromTo (FS (FS (FS (FS (FS FZ)))))                                                 = Refl
  fromTo (FS (FS (FS (FS (FS (FS FZ))))))                                            = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS FZ)))))))                                       = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))                                  = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))                             = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))                        = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))                   = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))              = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))         = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))    = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))) = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))) = Refl

public export
Eq PipeFeat where
  a == b = finiteEq a b

------------------------------------------------------------------------------
-- 3. Wire and codec observations
------------------------------------------------------------------------------

public export
data WireFeat
  = WFGroup1Scalar
  | WFGroup2Control
  | WFGroup3AdtClos
  | WFGroup4ArraysMem
  | WFGroup5PerceusFrame
  | WFGroup6ExtCall
  | WFReduceNode
  | WFShuffleNode
  | WFSyncNode
  | WFLop3Prmt
  | WFVecPacked4F8
  | WFWireEvalParity

public export
Show WireFeat where
  show WFGroup1Scalar       = "wire-g1-scalar"
  show WFGroup2Control      = "wire-g2-control"
  show WFGroup3AdtClos      = "wire-g3-adt-clos"
  show WFGroup4ArraysMem    = "wire-g4-arrays-mem"
  show WFGroup5PerceusFrame = "wire-g5-perceus-frame"
  show WFGroup6ExtCall      = "wire-g6-extcall"
  show WFReduceNode         = "wire-reduce"
  show WFShuffleNode        = "wire-shuffle"
  show WFSyncNode           = "wire-sync"
  show WFLop3Prmt           = "wire-lop3-prmt"
  show WFVecPacked4F8       = "wire-vec-p4-f8"
  show WFWireEvalParity     = "wire-eval-parity"

public export
Finite WireFeat where
  count = 12
  toFin WFGroup1Scalar       = FZ
  toFin WFGroup2Control      = FS FZ
  toFin WFGroup3AdtClos      = FS (FS FZ)
  toFin WFGroup4ArraysMem    = FS (FS (FS FZ))
  toFin WFGroup5PerceusFrame = FS (FS (FS (FS FZ)))
  toFin WFGroup6ExtCall      = FS (FS (FS (FS (FS FZ))))
  toFin WFReduceNode         = FS (FS (FS (FS (FS (FS FZ)))))
  toFin WFShuffleNode        = FS (FS (FS (FS (FS (FS (FS FZ))))))
  toFin WFSyncNode           = FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))
  toFin WFLop3Prmt           = FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))
  toFin WFVecPacked4F8       = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))
  toFin WFWireEvalParity     = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
  fromFin FZ                                                = WFGroup1Scalar
  fromFin (FS FZ)                                           = WFGroup2Control
  fromFin (FS (FS FZ))                                      = WFGroup3AdtClos
  fromFin (FS (FS (FS FZ)))                                 = WFGroup4ArraysMem
  fromFin (FS (FS (FS (FS FZ))))                            = WFGroup5PerceusFrame
  fromFin (FS (FS (FS (FS (FS FZ)))))                       = WFGroup6ExtCall
  fromFin (FS (FS (FS (FS (FS (FS FZ))))))                  = WFReduceNode
  fromFin (FS (FS (FS (FS (FS (FS (FS FZ)))))))             = WFShuffleNode
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))        = WFSyncNode
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))   = WFLop3Prmt
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) = WFVecPacked4F8
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) = WFWireEvalParity
  toFrom WFGroup1Scalar       = Refl
  toFrom WFGroup2Control      = Refl
  toFrom WFGroup3AdtClos      = Refl
  toFrom WFGroup4ArraysMem    = Refl
  toFrom WFGroup5PerceusFrame = Refl
  toFrom WFGroup6ExtCall      = Refl
  toFrom WFReduceNode         = Refl
  toFrom WFShuffleNode        = Refl
  toFrom WFSyncNode           = Refl
  toFrom WFLop3Prmt           = Refl
  toFrom WFVecPacked4F8       = Refl
  toFrom WFWireEvalParity     = Refl
  fromTo FZ                                                = Refl
  fromTo (FS FZ)                                           = Refl
  fromTo (FS (FS FZ))                                      = Refl
  fromTo (FS (FS (FS FZ)))                                 = Refl
  fromTo (FS (FS (FS (FS FZ))))                            = Refl
  fromTo (FS (FS (FS (FS (FS FZ)))))                       = Refl
  fromTo (FS (FS (FS (FS (FS (FS FZ))))))                  = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS FZ)))))))             = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))        = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))   = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) = Refl

public export
Eq WireFeat where
  a == b = finiteEq a b

------------------------------------------------------------------------------
-- 4. Closed Finite Native Differential Feature Vocabulary (8 native targets)
------------------------------------------------------------------------------

public export
data NativeFeat
  = NFDivConstScalar
  | NFHwBitOps
  | NFAdtReuseDrop
  | NFClosureDefunc
  | NFTrmcAndLoops
  | NFArrayFuseRange
  | NFSoAUnbox
  | NFFrameCycle

public export
Show NativeFeat where
  show NFDivConstScalar = "nat-divconst-scalar"
  show NFHwBitOps       = "nat-hw-bitops"
  show NFAdtReuseDrop   = "nat-adt-reuse-drop"
  show NFClosureDefunc  = "nat-closure-defunc"
  show NFTrmcAndLoops   = "nat-trmc-loops"
  show NFArrayFuseRange = "nat-array-fuse"
  show NFSoAUnbox       = "nat-soa-unbox"
  show NFFrameCycle     = "nat-frame-cycle"

public export
Finite NativeFeat where
  count = 8
  toFin NFDivConstScalar = FZ
  toFin NFHwBitOps       = FS FZ
  toFin NFAdtReuseDrop   = FS (FS FZ)
  toFin NFClosureDefunc  = FS (FS (FS FZ))
  toFin NFTrmcAndLoops   = FS (FS (FS (FS FZ)))
  toFin NFArrayFuseRange = FS (FS (FS (FS (FS FZ))))
  toFin NFSoAUnbox       = FS (FS (FS (FS (FS (FS FZ)))))
  toFin NFFrameCycle     = FS (FS (FS (FS (FS (FS (FS FZ))))))
  fromFin FZ                               = NFDivConstScalar
  fromFin (FS FZ)                          = NFHwBitOps
  fromFin (FS (FS FZ))                     = NFAdtReuseDrop
  fromFin (FS (FS (FS FZ)))                = NFClosureDefunc
  fromFin (FS (FS (FS (FS FZ))))           = NFTrmcAndLoops
  fromFin (FS (FS (FS (FS (FS FZ)))))      = NFArrayFuseRange
  fromFin (FS (FS (FS (FS (FS (FS FZ)))))) = NFSoAUnbox
  fromFin (FS (FS (FS (FS (FS (FS (FS FZ))))))) = NFFrameCycle
  toFrom NFDivConstScalar = Refl
  toFrom NFHwBitOps       = Refl
  toFrom NFAdtReuseDrop   = Refl
  toFrom NFClosureDefunc  = Refl
  toFrom NFTrmcAndLoops   = Refl
  toFrom NFArrayFuseRange = Refl
  toFrom NFSoAUnbox       = Refl
  toFrom NFFrameCycle     = Refl
  fromTo FZ                               = Refl
  fromTo (FS FZ)                          = Refl
  fromTo (FS (FS FZ))                     = Refl
  fromTo (FS (FS (FS FZ)))                = Refl
  fromTo (FS (FS (FS (FS FZ))))           = Refl
  fromTo (FS (FS (FS (FS (FS FZ)))))      = Refl
  fromTo (FS (FS (FS (FS (FS (FS FZ)))))) = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS FZ))))))) = Refl

public export
Eq NativeFeat where
  a == b = finiteEq a b

------------------------------------------------------------------------------
-- 5. Shared scalar and sum types
------------------------------------------------------------------------------

public export i64Ty, u64Ty, i32Ty, u32Ty, i16Ty, u16Ty, i8Ty, u8Ty : Ty
i64Ty = TInt W64 Signed
u64Ty = TInt W64 Unsigned
i32Ty = TInt W32 Signed
u32Ty = TInt W32 Unsigned
i16Ty = TInt W16 Signed
u16Ty = TInt W16 Unsigned
i8Ty  = TInt W8 Signed
u8Ty  = TInt W8 Unsigned

||| Shared canonical sum types used across generated modules:
||| - `sum#1` (`listTy`): `Nil | Cons(i64, List)` (tests niche/atom + TRMC + Reuse)
||| - `sum#2` (`boxTy`):  `MkBox(i64)` (nested heap cell for `DropSpec` & `ExpandReuse`)
||| - `sum#3` (`treeTy`): `Leaf(i64) | Node(Tree, Box, Tree)` (multi-branch TRMC + nested drop)
||| - `sum#4` (`pairTy`): `MkPair(i64, i64)` (flat single-ctor scalar product for `SoAUnbox`)
||| - `sum#5` (`optTy`):  `None | SomeA(i64, Box) | SomeB(i64, Box)` (cross-ctor same-size FBIP reuse!)
public export listTy, boxTy, treeTy, pairTy, optTy : Ty
listTy = TSum 1
boxTy  = TSum 2
treeTy = TSum 3
pairTy = TSum 4
optTy  = TSum 5

public export
fuzzSums : List (Nat, List (List Ty))
fuzzSums =
  [ (1, [[], [i64Ty, listTy]])
  , (2, [[i64Ty]])
  , (3, [[i64Ty], [treeTy, boxTy, treeTy]])
  , (4, [[i64Ty, i64Ty]])
  , (5, [[], [i64Ty, boxTy], [i64Ty, boxTy]])
  ]

public export
locFuzz : Loc
locFuzz = MkLoc "fuzz-uop" 3 7

------------------------------------------------------------------------------
-- 6. Generated Test-Case Wrappers (carrying intent metadata for diagnostics)
------------------------------------------------------------------------------

public export
data DivCorner
  = DCNegOne
  | DCNegPow2
  | DCNegOdd
  | DCNegEvenNonPow2
  | DCPosPow2
  | DCPosOdd
  | DCPosEvenNonPow2
  | DCIntMin

public export
Show DivCorner where
  show DCNegOne         = "neg-one"
  show DCNegPow2        = "neg-pow2"
  show DCNegOdd         = "neg-odd"
  show DCNegEvenNonPow2 = "neg-even-nonpow2"
  show DCPosPow2        = "pos-pow2"
  show DCPosOdd         = "pos-odd"
  show DCPosEvenNonPow2 = "pos-even-nonpow2"
  show DCIntMin         = "int-min"

public export
record FuzzProgram where
  constructor MkFuzzProgram
  summary     : String
  mod         : UIRModule
  fpFn        : Maybe FnGraph
  devicePlan  : Maybe (GpuProfileId, KernelSource, UIRModule)
  divCorners  : List DivCorner
  usesBitOps  : Bool
  expectFrame : Bool
  expectStatic : Bool

public export
Show FuzzProgram where
  show fp = fp.summary ++ " (fns=" ++ show (length fp.mod.fns) ++ ")"

public export
record WireCase where
  constructor MkWireCase
  wSummary   : String
  wMod       : UIRModule

public export
Show WireCase where
  show (MkWireCase s m) = s ++ " (fns=" ++ show (length m.fns) ++ ")"

public export
record NativeCase where
  constructor MkNativeCase
  nSummary : String
  nMod     : UIRModule
  nFeats   : List NativeFeat

public export
Show NativeCase where
  show (MkNativeCase s m _) = s ++ " (fns=" ++ show (length m.fns) ++ ")"
