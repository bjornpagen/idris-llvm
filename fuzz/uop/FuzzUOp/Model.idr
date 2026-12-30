-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed search vocabularies and the inputs each property consumes.
module FuzzUOp.Model

import Data.Fin
import Data.List
import Data.Vect
import Test.Search
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Literal
import UOp.Op
import UOp.TargetProofs
import UOp.Types

%default total

------------------------------------------------------------------------------
-- Generic Tagged Vocabulary
------------------------------------------------------------------------------

public export
record Tag (0 tag : Type) (n : Nat) where
  constructor MkTag
  idx : Fin n

public export
{0 tag : Type} -> {0 n : Nat} -> Eq (Tag tag n) where
  a == b = a.idx == b.idx

public export
{0 tag : Type} -> {n : Nat} -> Finite (Tag tag n) where
  count = n
  toFin = (.idx)
  fromFin = MkTag
  toFrom (MkTag _) = Refl
  fromTo _ = Refl

------------------------------------------------------------------------------
-- 1. Swarm Knobs (12 orthogonal compiler-stress axes)
------------------------------------------------------------------------------

public export data KnobTag : Type where
public export SwarmKnob : Type; SwarmKnob = Tag KnobTag 12

public export
Show (Tag KnobTag 12) where
  show (MkTag i) = index i
    [ "arith-cancel", "divconst", "hw-bitops", "fp-fma", "adt-reuse", "closures"
    , "trmc-loops", "frame-cycles", "array-fuse", "soa-unbox", "zone-guards", "device-plan" ]

public export
kArithCancel, kDivConst, kHwBitOps, kFpFma, kAdtReuse, kClosures,
  kTrmcLoops, kFrameCycles, kArrayFuse, kSoAUnbox, kZoneGuards, kDevicePlan : SwarmKnob
kArithCancel = MkTag 0; kDivConst = MkTag 1; kHwBitOps = MkTag 2; kFpFma = MkTag 3
kAdtReuse = MkTag 4; kClosures = MkTag 5; kTrmcLoops = MkTag 6; kFrameCycles = MkTag 7
kArrayFuse = MkTag 8; kSoAUnbox = MkTag 9; kZoneGuards = MkTag 10; kDevicePlan = MkTag 11

------------------------------------------------------------------------------
-- 2. Pipeline Features (18 pass & IR situations)
------------------------------------------------------------------------------

public export data PipeTag : Type where
public export PipeFeat : Type; PipeFeat = Tag PipeTag 18

public export
Show (Tag PipeTag 18) where
  show (MkTag i) = index i
    [ "aegraph-elim", "divconst-neg", "divconst-pow2", "divconst-odd", "divconst-intmin"
    , "hw-bitops", "fp-strict-fma", "defunc-lambda", "zone-guard-elim", "reuse-pair"
    , "dropspec-expand", "trmc-loop", "self-or-accum-loop", "frame-cycle", "array-fuse"
    , "soa-unbox", "device-plan", "zero-leaks" ]

public export
hitAegraphElim, hitDivConstNeg, hitDivConstPow2, hitDivConstOdd, hitDivConstIntMin,
  hitHwBitOps, hitFpStrictFma, hitDefuncLambda, hitZoneGuardElim, hitReusePair,
  hitDropSpec, hitTrmcLoop, hitSelfOrAccumLoop, hitFrameCycle, hitArrayFuse,
  hitSoAUnbox, hitDevicePlan, hitZeroLeaks : PipeFeat
hitAegraphElim = MkTag 0; hitDivConstNeg = MkTag 1; hitDivConstPow2 = MkTag 2
hitDivConstOdd = MkTag 3; hitDivConstIntMin = MkTag 4; hitHwBitOps = MkTag 5
hitFpStrictFma = MkTag 6; hitDefuncLambda = MkTag 7; hitZoneGuardElim = MkTag 8
hitReusePair = MkTag 9; hitDropSpec = MkTag 10; hitTrmcLoop = MkTag 11
hitSelfOrAccumLoop = MkTag 12; hitFrameCycle = MkTag 13; hitArrayFuse = MkTag 14
hitSoAUnbox = MkTag 15; hitDevicePlan = MkTag 16; hitZeroLeaks = MkTag 17

------------------------------------------------------------------------------
-- 3. Wire and Codec Observations (12 situations)
------------------------------------------------------------------------------

public export data WireTag : Type where
public export WireFeat : Type; WireFeat = Tag WireTag 12

public export
Show (Tag WireTag 12) where
  show (MkTag i) = index i
    [ "wire-g1-scalar", "wire-g2-control", "wire-g3-adt-clos", "wire-g4-arrays-mem"
    , "wire-g5-perceus-frame", "wire-g6-extcall", "wire-reduce", "wire-shuffle"
    , "wire-sync", "wire-lop3-prmt", "wire-vec-p4-f8", "wire-eval-parity" ]

public export
wfGroup1Scalar, wfGroup2Control, wfGroup3AdtClos, wfGroup4ArraysMem,
  wfGroup5PerceusFrame, wfGroup6ExtCall, wfReduceNode, wfShuffleNode,
  wfSyncNode, wfLop3Prmt, wfVecPacked4F8, wfWireEvalParity : WireFeat
wfGroup1Scalar = MkTag 0; wfGroup2Control = MkTag 1; wfGroup3AdtClos = MkTag 2
wfGroup4ArraysMem = MkTag 3; wfGroup5PerceusFrame = MkTag 4; wfGroup6ExtCall = MkTag 5
wfReduceNode = MkTag 6; wfShuffleNode = MkTag 7; wfSyncNode = MkTag 8
wfLop3Prmt = MkTag 9; wfVecPacked4F8 = MkTag 10; wfWireEvalParity = MkTag 11

------------------------------------------------------------------------------
-- 4. Native Differential Features (8 targets)
------------------------------------------------------------------------------

public export data NativeTag : Type where
public export NativeFeat : Type; NativeFeat = Tag NativeTag 8

public export
Show (Tag NativeTag 8) where
  show (MkTag i) = index i
    [ "nat-divconst-scalar", "nat-hw-bitops", "nat-adt-reuse-drop", "nat-closure-defunc"
    , "nat-trmc-loops", "nat-array-fuse", "nat-soa-unbox", "nat-frame-cycle" ]

public export
nfDivConstScalar, nfHwBitOps, nfAdtReuseDrop, nfClosureDefunc,
  nfTrmcAndLoops, nfArrayFuseRange, nfSoAUnbox, nfFrameCycle : NativeFeat
nfDivConstScalar = MkTag 0; nfHwBitOps = MkTag 1; nfAdtReuseDrop = MkTag 2; nfClosureDefunc = MkTag 3
nfTrmcAndLoops = MkTag 4; nfArrayFuseRange = MkTag 5; nfSoAUnbox = MkTag 6; nfFrameCycle = MkTag 7

------------------------------------------------------------------------------
-- 5. Shared Scalar and Sum Types
------------------------------------------------------------------------------

public export i64Ty, u64Ty, i32Ty, u32Ty, i16Ty, u16Ty, i8Ty, u8Ty : Ty
i64Ty = TInt W64 Signed; u64Ty = TInt W64 Unsigned
i32Ty = TInt W32 Signed; u32Ty = TInt W32 Unsigned
i16Ty = TInt W16 Signed; u16Ty = TInt W16 Unsigned
i8Ty  = TInt W8 Signed;  u8Ty  = TInt W8 Unsigned

public export listTy, boxTy, treeTy, pairTy, optTy : Ty
listTy = TSum 1; boxTy = TSum 2; treeTy = TSum 3; pairTy = TSum 4; optTy = TSum 5

public export
fuzzSums : List (Nat, List (List Ty))
fuzzSums =
  [ (1, [[], [i64Ty, listTy]])
  , (2, [[i64Ty]])
  , (3, [[i64Ty], [treeTy, boxTy, treeTy]])
  , (4, [[i64Ty, i64Ty]])
  , (5, [[], [i64Ty, boxTy], [i64Ty, boxTy]]) ]

public export
locFuzz : Loc
locFuzz = MkLoc "fuzz-uop" 3 7

fuzzDigest : String
fuzzDigest = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

export
fuzzImports : RustRegistry
fuzzImports = either (const noImports) id $ do
  putS <- mkRustLeaf SealedRuntime "Prelude.IO" "prim__putS" fuzzDigest
            (ExplicitSymbol "idris_rt_io_put_s")
            (RustDirect [(RustValue (RustInt W64 Signed), Borrow)] Nothing)
            effIO MemWrite False 0
  putC <- mkRustLeaf SealedRuntime "Prelude.IO" "prim__putChar" fuzzDigest
            (ExplicitSymbol "idris_rt_io_put_char")
            (RustDirect [(RustValue RustChar, Borrow)] Nothing)
            effIO MemWrite False 0
  indexImports [putS, putC]

------------------------------------------------------------------------------
-- 6. Generated Test-Case Wrappers
------------------------------------------------------------------------------

public export
data DivCorner
  = DCNegOne | DCNegPow2 | DCNegOdd | DCNegEvenNonPow2
  | DCPosPow2 | DCPosOdd | DCPosEvenNonPow2 | DCIntMin

public export
Show DivCorner where
  show DCNegOne = "neg-one"; show DCNegPow2 = "neg-pow2"; show DCNegOdd = "neg-odd"
  show DCNegEvenNonPow2 = "neg-even-nonpow2"; show DCPosPow2 = "pos-pow2"
  show DCPosOdd = "pos-odd"; show DCPosEvenNonPow2 = "pos-even-nonpow2"; show DCIntMin = "int-min"

public export
record FuzzProgram where
  constructor MkFuzzProgram
  summary      : String
  mod          : UIRModule
  fpFn         : Maybe FnGraph
  devicePlan   : Maybe (GpuProfileId, KernelSource, UIRModule)
  divCorners   : List DivCorner
  usesBitOps   : Bool
  expectFrame  : Bool
  expectStatic : Bool

public export
Show FuzzProgram where
  show fp = fp.summary ++ " (fns=" ++ show (length fp.mod.fns) ++ ")"

public export
record WireCase where
  constructor MkWireCase
  wSummary : String
  wMod     : UIRModule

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
  show (MkNativeCase s _ _) = s
