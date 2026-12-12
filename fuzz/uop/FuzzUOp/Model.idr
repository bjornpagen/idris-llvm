-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed `Finite` swarm-knob and feature vocabularies plus flat well-scoped
||| `ArenaBuilder` primitives for generative 45-op `UOp` IR fuzzing.
module FuzzUOp.Model

import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import Test.Search
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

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
  | KHw45Nodes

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
  show KHw45Nodes   = "hw45-nodes"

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
  toFin KHw45Nodes   = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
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
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) = KHw45Nodes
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
  toFrom KHw45Nodes   = Refl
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
  | HitMmaShflAsync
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
  show HitMmaShflAsync    = "mma-shfl-async"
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
  toFin HitMmaShflAsync    = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))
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
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))) = HitMmaShflAsync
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
  toFrom HitMmaShflAsync    = Refl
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
-- 3. Closed Finite Wire & Codec Feature Vocabulary (12 45-op codec checks)
------------------------------------------------------------------------------

public export
data WireFeat
  = WFGroup1Scalar
  | WFGroup2Control
  | WFGroup3AdtClos
  | WFGroup4ArraysMem
  | WFGroup5PerceusFrame
  | WFGroup6ExtCall
  | WFMmaNode
  | WFShuffleNode
  | WFAsyncCopyNode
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
  show WFMmaNode            = "wire-mma"
  show WFShuffleNode        = "wire-shuffle"
  show WFAsyncCopyNode      = "wire-async-copy"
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
  toFin WFMmaNode            = FS (FS (FS (FS (FS (FS FZ)))))
  toFin WFShuffleNode        = FS (FS (FS (FS (FS (FS (FS FZ))))))
  toFin WFAsyncCopyNode      = FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))
  toFin WFLop3Prmt           = FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))
  toFin WFVecPacked4F8       = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))
  toFin WFWireEvalParity     = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
  fromFin FZ                                                = WFGroup1Scalar
  fromFin (FS FZ)                                           = WFGroup2Control
  fromFin (FS (FS FZ))                                      = WFGroup3AdtClos
  fromFin (FS (FS (FS FZ)))                                 = WFGroup4ArraysMem
  fromFin (FS (FS (FS (FS FZ))))                            = WFGroup5PerceusFrame
  fromFin (FS (FS (FS (FS (FS FZ)))))                       = WFGroup6ExtCall
  fromFin (FS (FS (FS (FS (FS (FS FZ))))))                  = WFMmaNode
  fromFin (FS (FS (FS (FS (FS (FS (FS FZ)))))))             = WFShuffleNode
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))        = WFAsyncCopyNode
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))   = WFLop3Prmt
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) = WFVecPacked4F8
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) = WFWireEvalParity
  toFrom WFGroup1Scalar       = Refl
  toFrom WFGroup2Control      = Refl
  toFrom WFGroup3AdtClos      = Refl
  toFrom WFGroup4ArraysMem    = Refl
  toFrom WFGroup5PerceusFrame = Refl
  toFrom WFGroup6ExtCall      = Refl
  toFrom WFMmaNode            = Refl
  toFrom WFShuffleNode        = Refl
  toFrom WFAsyncCopyNode      = Refl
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
-- 5. Shared Sum Schema & Typed Arena Builder Primitives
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
extArg : BuiltinSym -> ArgPayload
extArg bs = ArgExtSym (symId bs) (symName bs)

public export
locFuzz : Loc
locFuzz = MkLoc "fuzz-uop" 1 1

||| Flat monotonic arena builder guaranteeing unique `UOpId` and `RegionId`.
public export
record ArenaBuilder where
  constructor MkArenaBuilder
  nextN    : UOpId
  nextR    : RegionId
  nodesRev : List UOpNode
  rgnsRev  : List RegionNode

public export
emptyBuilder : ArenaBuilder
emptyBuilder = MkArenaBuilder 0 0 [] []

public export
allocRgn : ArenaBuilder -> (RegionId, ArenaBuilder)
allocRgn b = (b.nextR, { nextR := S b.nextR } b)

public export
addNodeFl : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> ArenaBuilder -> (UOpId, ArenaBuilder)
addNodeFl op fl ty r srcs arg b =
  let nid = b.nextN
      nd  = MkUOpNode nid op fl ty r srcs arg
  in (nid, { nextN := S nid, nodesRev := nd :: b.nodesRev } b)

public export
addNode : Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> ArenaBuilder -> (UOpId, ArenaBuilder)
addNode op = addNodeFl op 0

public export
addRgn : RegionId -> Maybe RegionId -> RegionKind -> List UOpId -> List UOpId -> UOpId -> ArenaBuilder -> ArenaBuilder
addRgn rid par knd ps ss tm b =
  { rgnsRev := MkRegionNode rid par knd ps ss tm :: b.rgnsRev } b

public export
finishFn : String -> List (Ty, OwnershipMode) -> Ty -> RegionId -> ArenaBuilder -> FnGraph
finishFn nm ps rt rootR b =
  MkFnGraph nm ps rt rootR (reverse b.nodesRev) (reverse b.rgnsRev)

------------------------------------------------------------------------------
-- 6. Generated Test-Case Wrappers (carrying intent metadata for diagnostics)
------------------------------------------------------------------------------

public export
data DivCorner
  = DCNegOne
  | DCNegPow2
  | DCNegOdd
  | DCPosPow2
  | DCPosOdd
  | DCPosEvenNonPow2
  | DCIntMin

public export
Show DivCorner where
  show DCNegOne         = "neg-one"
  show DCNegPow2        = "neg-pow2"
  show DCNegOdd         = "neg-odd"
  show DCPosPow2        = "pos-pow2"
  show DCPosOdd         = "pos-odd"
  show DCPosEvenNonPow2 = "pos-even-nonpow2"
  show DCIntMin         = "int-min"

public export
record FuzzProgram where
  constructor MkFuzzProgram
  summary     : String
  mod         : UIRModule
  hasFpTest   : Bool
  fpFn        : Maybe FnGraph
  hasHw45     : Bool
  hw45Fn      : Maybe FnGraph
  divCorners  : List DivCorner
  usesBitOps  : Bool
  expectFrame : Bool

public export
Show FuzzProgram where
  show (MkFuzzProgram s m _ _ _ _ _ _ _) = s ++ " (fns=" ++ show (length m.fns) ++ ")"

public export
record WireCase where
  constructor MkWireCase
  wSummary   : String
  wMod       : UIRModule
  wEvalEntry : Maybe (String, List Val)
  wFeats     : List WireFeat

public export
Show WireCase where
  show (MkWireCase s m _ _) = s ++ " (fns=" ++ show (length m.fns) ++ ")"

public export
record NativeCase where
  constructor MkNativeCase
  nSummary : String
  nMod     : UIRModule
  nFeats   : List NativeFeat

public export
Show NativeCase where
  show (MkNativeCase s m _) = s ++ " (fns=" ++ show (length m.fns) ++ ")"
