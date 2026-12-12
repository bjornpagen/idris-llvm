-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked soundness proofs for the 45-op Scoped-Region UOp kernel.
|||
||| Covers:
||| 1. Closed 45-op cardinality, completeness, uniqueness (`NoDup`), and codecs.
||| 2. Unforgeability of linear capabilities (`TReuseTok`, `THolePtr`, `TSum`, `TLArray`).
||| 3. Scoped hash-consing soundness (op purity, scoped table dominance/isolation,
|||    and read-only deterministic `evalPureTyped` + `where`/DCE semantic proofs).
||| 4. Perceus heap-conservation & linear capability proofs directly over `UOp.Eval`
|||    (`swapSlot`, `exchangeSlot`, `resetCell`, `reuseCell`, `fillHole`, `takeHole`).
||| 5. General niche layout round-trip proofs (arbitrary parameters) + sentinels.
||| 6. Binary `.uir` wire codec bijections across all 14 sub-enums & primitives.
||| 7. Totality, borrow, phase-boundary, and fuel-free `TypeEnv` fixpoint soundness.
module UOp.Proofs

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Props
import UOp.Rewrite
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- 1. Closed 45-Op Algebra, Completeness, NoDup & Codec Bijections

public export
data NoDup : List a -> Type where
  NDNil  : NoDup []
  NDCons : {0 x : a} -> {0 xs : List a} -> (Not (Elem x xs)) -> NoDup xs -> NoDup (x :: xs)

public export
opCountIs45 : length UOp.Op.allOps = 45
opCountIs45 = Refl

lteSelf : (n : Nat) -> LTE n n
lteSelf Z     = LTEZero
lteSelf (S k) = LTESucc (lteSelf k)

public export
opCountWithinCap : LTE (length UOp.Op.allOps) 45
opCountWithinCap = lteSelf 45

public export
allOpsComplete : (o : Op) -> Elem o UOp.Op.allOps
allOpsComplete OpConst       = Here
allOpsComplete OpParam       = There Here
allOpsComplete OpAlu         = There (There Here)
allOpsComplete OpCast        = There (There (There Here))
allOpsComplete OpWhere       = There (There (There (There Here)))
allOpsComplete OpJoin        = There (There (There (There (There Here))))
allOpsComplete OpLoop        = There (There (There (There (There (There Here)))))
allOpsComplete OpJump        = There (There (There (There (There (There (There Here))))))
allOpsComplete OpSwitch      = There (There (There (There (There (There (There (There Here)))))))
allOpsComplete OpReturn      = There (There (There (There (There (There (There (There (There Here))))))))
allOpsComplete OpCall        = There (There (There (There (There (There (There (There (There (There Here)))))))))
allOpsComplete OpTailCall    = There (There (There (There (There (There (There (There (There (There (There Here))))))))))
allOpsComplete OpGuard       = There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))
allOpsComplete OpCrash       = There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))
allOpsComplete OpUnreachable = There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))
allOpsComplete OpWait        = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))
allOpsComplete OpCon         = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))
allOpsComplete OpField       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))
allOpsComplete OpTag         = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))
allOpsComplete OpLambda      = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))
allOpsComplete OpApply       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))
allOpsComplete OpMemoDelay   = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))
allOpsComplete OpMemoForce   = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))
allOpsComplete OpArrayBuild  = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))
allOpsComplete OpArrayIndex  = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))
allOpsComplete OpArrayView   = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))
allOpsComplete OpRange       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))
allOpsComplete OpReduce      = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))
allOpsComplete OpBarrier     = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))
allOpsComplete OpAlloc       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))
allOpsComplete OpLoad        = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))
allOpsComplete OpStore       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))
allOpsComplete OpExchange    = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))
allOpsComplete OpMma         = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))
allOpsComplete OpArrayUpdate = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))
allOpsComplete OpShuffle     = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))))
allOpsComplete OpAsyncCopy   = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))))
allOpsComplete OpDup         = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))))))
allOpsComplete OpDrop        = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))))))
allOpsComplete OpIsUnique    = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))))))))
allOpsComplete OpReset       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))))))))
allOpsComplete OpReuse       = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))))))))))
allOpsComplete OpHole        = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))))))))))
allOpsComplete OpFrameOp     = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here))))))))))))))))))))))))))))))))))))))))))
allOpsComplete OpExtCall     = There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There (There Here)))))))))))))))))))))))))))))))))))))))))))

public export
parsePrintOpRoundtrip : (o : Op) -> parseOpName (opName o) = Just o
parsePrintOpRoundtrip OpConst       = Refl
parsePrintOpRoundtrip OpParam       = Refl
parsePrintOpRoundtrip OpAlu         = Refl
parsePrintOpRoundtrip OpCast        = Refl
parsePrintOpRoundtrip OpWhere       = Refl
parsePrintOpRoundtrip OpJoin        = Refl
parsePrintOpRoundtrip OpLoop        = Refl
parsePrintOpRoundtrip OpJump        = Refl
parsePrintOpRoundtrip OpSwitch      = Refl
parsePrintOpRoundtrip OpReturn      = Refl
parsePrintOpRoundtrip OpCall        = Refl
parsePrintOpRoundtrip OpTailCall    = Refl
parsePrintOpRoundtrip OpGuard       = Refl
parsePrintOpRoundtrip OpCrash       = Refl
parsePrintOpRoundtrip OpUnreachable = Refl
parsePrintOpRoundtrip OpWait        = Refl
parsePrintOpRoundtrip OpCon         = Refl
parsePrintOpRoundtrip OpField       = Refl
parsePrintOpRoundtrip OpTag         = Refl
parsePrintOpRoundtrip OpLambda      = Refl
parsePrintOpRoundtrip OpApply       = Refl
parsePrintOpRoundtrip OpMemoDelay   = Refl
parsePrintOpRoundtrip OpMemoForce   = Refl
parsePrintOpRoundtrip OpArrayBuild  = Refl
parsePrintOpRoundtrip OpArrayIndex  = Refl
parsePrintOpRoundtrip OpArrayView   = Refl
parsePrintOpRoundtrip OpRange       = Refl
parsePrintOpRoundtrip OpReduce      = Refl
parsePrintOpRoundtrip OpBarrier     = Refl
parsePrintOpRoundtrip OpAlloc       = Refl
parsePrintOpRoundtrip OpLoad        = Refl
parsePrintOpRoundtrip OpStore       = Refl
parsePrintOpRoundtrip OpExchange    = Refl
parsePrintOpRoundtrip OpMma         = Refl
parsePrintOpRoundtrip OpArrayUpdate = Refl
parsePrintOpRoundtrip OpShuffle     = Refl
parsePrintOpRoundtrip OpAsyncCopy   = Refl
parsePrintOpRoundtrip OpDup         = Refl
parsePrintOpRoundtrip OpDrop        = Refl
parsePrintOpRoundtrip OpIsUnique    = Refl
parsePrintOpRoundtrip OpReset       = Refl
parsePrintOpRoundtrip OpReuse       = Refl
parsePrintOpRoundtrip OpHole        = Refl
parsePrintOpRoundtrip OpFrameOp     = Refl
parsePrintOpRoundtrip OpExtCall     = Refl

public export
opCodeRoundtrip : (o : Op) -> opFromCode (opCode o) = Just o
opCodeRoundtrip OpConst       = Refl
opCodeRoundtrip OpParam       = Refl
opCodeRoundtrip OpAlu         = Refl
opCodeRoundtrip OpCast        = Refl
opCodeRoundtrip OpWhere       = Refl
opCodeRoundtrip OpJoin        = Refl
opCodeRoundtrip OpLoop        = Refl
opCodeRoundtrip OpJump        = Refl
opCodeRoundtrip OpSwitch      = Refl
opCodeRoundtrip OpReturn      = Refl
opCodeRoundtrip OpCall        = Refl
opCodeRoundtrip OpTailCall    = Refl
opCodeRoundtrip OpGuard       = Refl
opCodeRoundtrip OpCrash       = Refl
opCodeRoundtrip OpUnreachable = Refl
opCodeRoundtrip OpWait        = Refl
opCodeRoundtrip OpCon         = Refl
opCodeRoundtrip OpField       = Refl
opCodeRoundtrip OpTag         = Refl
opCodeRoundtrip OpLambda      = Refl
opCodeRoundtrip OpApply       = Refl
opCodeRoundtrip OpMemoDelay   = Refl
opCodeRoundtrip OpMemoForce   = Refl
opCodeRoundtrip OpArrayBuild  = Refl
opCodeRoundtrip OpArrayIndex  = Refl
opCodeRoundtrip OpArrayView   = Refl
opCodeRoundtrip OpRange       = Refl
opCodeRoundtrip OpReduce      = Refl
opCodeRoundtrip OpBarrier     = Refl
opCodeRoundtrip OpAlloc       = Refl
opCodeRoundtrip OpLoad        = Refl
opCodeRoundtrip OpStore       = Refl
opCodeRoundtrip OpExchange    = Refl
opCodeRoundtrip OpMma         = Refl
opCodeRoundtrip OpArrayUpdate = Refl
opCodeRoundtrip OpShuffle     = Refl
opCodeRoundtrip OpAsyncCopy   = Refl
opCodeRoundtrip OpDup         = Refl
opCodeRoundtrip OpDrop        = Refl
opCodeRoundtrip OpIsUnique    = Refl
opCodeRoundtrip OpReset       = Refl
opCodeRoundtrip OpReuse       = Refl
opCodeRoundtrip OpHole        = Refl
opCodeRoundtrip OpFrameOp     = Refl
opCodeRoundtrip OpExtCall     = Refl

public export
opCodeInjective : (o1, o2 : Op) -> opCode o1 = opCode o2 -> o1 = o2
opCodeInjective o1 o2 eq =
  let h : (Just o1 = Just o2)
      h = trans (sym (opCodeRoundtrip o1)) (trans (cong opFromCode eq) (opCodeRoundtrip o2))
  in justInj h
  where
    justInj : {0 x, y : a} -> Just x = Just y -> x = y
    justInj Refl = Refl

elemOpCode : Op -> List Op -> Bool
elemOpCode _ []        = False
elemOpCode x (y :: ys) = (opCode x == opCode y) || elemOpCode x ys

public export
allOpCodesDistinct : Bool
allOpCodesDistinct = distinctOps UOp.Op.allOps
  where
    distinctOps : List Op -> Bool
    distinctOps []        = True
    distinctOps (x :: xs) = not (elemOpCode x xs) && distinctOps xs

public export
allOpCodesDistinctHolds : UOp.Proofs.allOpCodesDistinct = True
allOpCodesDistinctHolds = Refl

opCodeEqRefl : (o : Op) -> (opCode o == opCode o) = True
opCodeEqRefl OpConst       = Refl
opCodeEqRefl OpParam       = Refl
opCodeEqRefl OpAlu         = Refl
opCodeEqRefl OpCast        = Refl
opCodeEqRefl OpWhere       = Refl
opCodeEqRefl OpJoin        = Refl
opCodeEqRefl OpLoop        = Refl
opCodeEqRefl OpJump        = Refl
opCodeEqRefl OpSwitch      = Refl
opCodeEqRefl OpReturn      = Refl
opCodeEqRefl OpCall        = Refl
opCodeEqRefl OpTailCall    = Refl
opCodeEqRefl OpGuard       = Refl
opCodeEqRefl OpCrash       = Refl
opCodeEqRefl OpUnreachable = Refl
opCodeEqRefl OpWait        = Refl
opCodeEqRefl OpCon         = Refl
opCodeEqRefl OpField       = Refl
opCodeEqRefl OpTag         = Refl
opCodeEqRefl OpLambda      = Refl
opCodeEqRefl OpApply       = Refl
opCodeEqRefl OpMemoDelay   = Refl
opCodeEqRefl OpMemoForce   = Refl
opCodeEqRefl OpArrayBuild  = Refl
opCodeEqRefl OpArrayIndex  = Refl
opCodeEqRefl OpArrayView   = Refl
opCodeEqRefl OpRange       = Refl
opCodeEqRefl OpReduce      = Refl
opCodeEqRefl OpBarrier     = Refl
opCodeEqRefl OpAlloc       = Refl
opCodeEqRefl OpLoad        = Refl
opCodeEqRefl OpStore       = Refl
opCodeEqRefl OpExchange    = Refl
opCodeEqRefl OpMma         = Refl
opCodeEqRefl OpArrayUpdate = Refl
opCodeEqRefl OpShuffle     = Refl
opCodeEqRefl OpAsyncCopy   = Refl
opCodeEqRefl OpDup         = Refl
opCodeEqRefl OpDrop        = Refl
opCodeEqRefl OpIsUnique    = Refl
opCodeEqRefl OpReset       = Refl
opCodeEqRefl OpReuse       = Refl
opCodeEqRefl OpHole        = Refl
opCodeEqRefl OpFrameOp     = Refl
opCodeEqRefl OpExtCall     = Refl

distinctOpsList : List Op -> Bool
distinctOpsList []        = True
distinctOpsList (x :: xs) = not (elemOpCode x xs) && distinctOpsList xs

notElemByCode : (x : Op) -> (xs : List Op) -> elemOpCode x xs = False -> Not (Elem x xs)
notElemByCode x (x :: ys) h Here =
  absurd (replace {p = \b => (b || elemOpCode x ys) = False} (opCodeEqRefl x) h)
notElemByCode x (y :: ys) h (There e) =
  notElemByCode x ys (orFalseR (opCode x == opCode y) (elemOpCode x ys) h) e
  where
    orFalseR : (a, b : Bool) -> (a || b) = False -> b = False
    orFalseR False _ p = p
    orFalseR True  _ p = absurd p

distinctOpsSound : (xs : List Op) -> distinctOpsList xs = True -> NoDup xs
distinctOpsSound []        _   = NDNil
distinctOpsSound (x :: xs) prf =
  let (hNot, hRest) = splitAnd prf
      hFalse        = notTrueIsFalse hNot
  in NDCons (notElemByCode x xs hFalse) (distinctOpsSound xs hRest)
  where
    splitAnd : {a, b : Bool} -> (a && b) = True -> (a = True, b = True)
    splitAnd {a = True}  p = (Refl, p)
    splitAnd {a = False} p = absurd p

    notTrueIsFalse : {b : Bool} -> not b = True -> b = False
    notTrueIsFalse {b = False} _ = Refl
    notTrueIsFalse {b = True}  p = absurd p

public export
allOpsNoDup : NoDup UOp.Op.allOps
allOpsNoDup = distinctOpsSound UOp.Op.allOps Refl

-- 2. Unforgeability of Linear Capabilities (Impossible by Type & Verifier)

||| No cast operation can ever fabricate a `TReuseTok`.
public export
castNeverForgesReuseTok : CastTyping cop a TReuseTok -> Void
castNeverForgesReuseTok (CTBitcast bc) impossible

||| No cast operation can ever fabricate a `THolePtr`.
public export
castNeverForgesHolePtr : CastTyping cop a (THolePtr b) -> Void
castNeverForgesHolePtr (CTBitcast bc) impossible

||| No cast operation can ever fabricate a heap sum cell.
public export
castNeverForgesSum : CastTyping cop a (TSum sid) -> Void
castNeverForgesSum (CTBitcast bc) impossible

||| No cast operation can ever fabricate a linear array handle.
public export
castNeverForgesLArray : CastTyping cop a (TLArray r b) -> Void
castNeverForgesLArray (CTBitcast bc) impossible

||| Verifier mirror agrees: `castTypesOk` rejects `TReuseTok` and `THolePtr`
||| for EVERY cast op and EVERY input type in a single `Refl`!
public export
castTypesOkRejectsReuseTok : (cop : CastOp) -> (a : Ty) -> castTypesOk cop a TReuseTok = False
castTypesOkRejectsReuseTok _ _ = Refl

public export
castTypesOkRejectsHolePtr : (cop : CastOp) -> (a, b : Ty) -> castTypesOk cop a (THolePtr b) = False
castTypesOkRejectsHolePtr _ _ _ = Refl

-- 3. Scoped Hash-Consing & Pure Operational Semantics Soundness

public export
hashConsSound : (o : Op) -> opCanHashCons o = True ->
                (opMayHaveEffect o = False,
                 opAllocates o = False,
                 opReadsMutable o = False,
                 opWritesMemory o = False)
hashConsSound OpConst       Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpAlu         Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpCast        Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpWhere       Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpField       Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpTag         Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpArrayIndex  Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpArrayView   Refl = (Refl, Refl, Refl, Refl)
hashConsSound OpParam       p = absurd p
hashConsSound OpJoin        p = absurd p
hashConsSound OpLoop        p = absurd p
hashConsSound OpJump        p = absurd p
hashConsSound OpSwitch      p = absurd p
hashConsSound OpReturn      p = absurd p
hashConsSound OpCall        p = absurd p
hashConsSound OpTailCall    p = absurd p
hashConsSound OpGuard       p = absurd p
hashConsSound OpCrash       p = absurd p
hashConsSound OpUnreachable p = absurd p
hashConsSound OpWait        p = absurd p
hashConsSound OpCon         p = absurd p
hashConsSound OpLambda      p = absurd p
hashConsSound OpApply       p = absurd p
hashConsSound OpMemoDelay   p = absurd p
hashConsSound OpMemoForce   p = absurd p
hashConsSound OpArrayBuild  p = absurd p
hashConsSound OpRange       p = absurd p
hashConsSound OpReduce      p = absurd p
hashConsSound OpBarrier     p = absurd p
hashConsSound OpAlloc       p = absurd p
hashConsSound OpLoad        p = absurd p
hashConsSound OpStore       p = absurd p
hashConsSound OpExchange    p = absurd p
hashConsSound OpMma         p = absurd p
hashConsSound OpArrayUpdate p = absurd p
hashConsSound OpShuffle     p = absurd p
hashConsSound OpAsyncCopy   p = absurd p
hashConsSound OpDup         p = absurd p
hashConsSound OpDrop        p = absurd p
hashConsSound OpIsUnique    p = absurd p
hashConsSound OpReset       p = absurd p
hashConsSound OpReuse       p = absurd p
hashConsSound OpHole        p = absurd p
hashConsSound OpFrameOp     p = absurd p
hashConsSound OpExtCall     p = absurd p

public export
fieldAlwaysPure : opCanHashCons OpField = True
fieldAlwaysPure = Refl

public export
conNeverConsed : opCanHashCons OpCon = False
conNeverConsed = Refl

public export
resetNeverConsed : opCanHashCons OpReset = False
resetNeverConsed = Refl

public export
reuseNeverConsed : opCanHashCons OpReuse = False
reuseNeverConsed = Refl

public export
holeNeverConsed : opCanHashCons OpHole = False
holeNeverConsed = Refl

public export
storeNeverConsed : opCanHashCons OpStore = False
storeNeverConsed = Refl

public export
extHashConsSound : (s : ExtSym) -> extCanHashCons s = True ->
                   (s.effects = UOp.Effects.pureEff, s.mem = MemNone, s.allocates = False,
                    s.flags.writesRc = False, s.flags.isFork = False)
extHashConsSound (MkExtSym _ _ _ _ eff mem alloc (MkExtFlags isFk _ _ wRc _ _ _)) prf =
  let (pEff, rest1)   = splitAnd prf
      (pMem, rest2)   = splitAnd rest1
      (pAlloc, rest3) = splitAnd rest2
      (pWRc, pFork)   = splitAnd rest3
  in ( canEliminateOnlyPure eff pEff
     , memEqNone mem pMem
     , notTrueFalse alloc pAlloc
     , notTrueFalse wRc pWRc
     , notTrueFalse isFk pFork
     )
  where
    splitAnd : {x, y : Bool} -> (x && y) = True -> (x = True, y = True)
    splitAnd {x = True} p = (Refl, p)
    splitAnd {x = False} p = absurd p

    notTrueFalse : (b : Bool) -> not b = True -> b = False
    notTrueFalse False _ = Refl
    notTrueFalse True  p = absurd p

    memEqNone : (m : MemEffect) -> (m == MemNone) = True -> m = MemNone
    memEqNone MemNone       _ = Refl
    memEqNone MemRead       p = absurd p
    memEqNone MemArgMemRead p = absurd p
    memEqNone MemWrite      p = absurd p

public export
paramKeyDisjointRegions : (r1, r2 : RegionId) -> (s1, s2 : Nat) ->
                          Not (r1 = r2) -> Not (MkParamKey r1 s1 = MkParamKey r2 s2)
paramKeyDisjointRegions _ _ _ _ neq Refl = neq Refl

||| Popping a child scope discards every pure node inserted inside that child,
||| guaranteeing sibling switch arms can never leak SSA definitions to each other.
public export
popScopeDiscardsChildBindings : (k : PureKey) -> (u : UOpId) -> (st : ScopedTable) ->
                                popScope (insertScope k u (pushScope st)) = st
popScopeDiscardsChildBindings _ _ _ = Refl

||| Helper: `lookup` on a filtered layer never finds a key whose predicate is False.
lookupFilterHeapReadNone : (k : PureKey) -> isHeapReadKey k = True ->
                           (layer : List (PureKey, UOpId)) ->
                           lookup k (evictLayer layer) = Nothing
lookupFilterHeapReadNone _ _ [] = Refl
lookupFilterHeapReadNone k hk ((k', v) :: rest) with (isHeapReadKey k') proof hkp
  lookupFilterHeapReadNone k hk ((k', v) :: rest) | True = lookupFilterHeapReadNone k hk rest
  lookupFilterHeapReadNone k hk ((k', v) :: rest) | False with (k == k') proof eqkk
    lookupFilterHeapReadNone k hk ((k', v) :: rest) | False | False = lookupFilterHeapReadNone k hk rest
    lookupFilterHeapReadNone k hk ((k', v) :: rest) | False | True =
      void (heapKeyEqFalse k k' hk hkp eqkk)
      where
        heapKeyEqFalse : (a, b : PureKey) -> isHeapReadKey a = True -> isHeapReadKey b = False ->
                         (a == b) = True -> Void
        heapKeyEqFalse (PKField _ _ _ _ _) (PKConst _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKAlu _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKCast _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKWhere _ _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKArrayView _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKExtPure _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKConst _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKAlu _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKCast _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKWhere _ _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKArrayView _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKTag _) (PKExtPure _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKConst _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKAlu _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKCast _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKWhere _ _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKArrayView _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKExtPure _ _ _) _ _ eq = absurd eq
        heapKeyEqFalse (PKField _ _ _ _ _) (PKField _ _ _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKField _ _ _ _ _) (PKTag _) _ hb _ = absurd hb
        heapKeyEqFalse (PKField _ _ _ _ _) (PKArrayIndex _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKTag _) (PKField _ _ _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKTag _) (PKTag _) _ hb _ = absurd hb
        heapKeyEqFalse (PKTag _) (PKArrayIndex _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKField _ _ _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKTag _) _ hb _ = absurd hb
        heapKeyEqFalse (PKArrayIndex _ _ _) (PKArrayIndex _ _ _) _ hb _ = absurd hb
        heapKeyEqFalse (PKConst _) _ ha _ _ = absurd ha
        heapKeyEqFalse (PKAlu _ _ _) _ ha _ _ = absurd ha
        heapKeyEqFalse (PKCast _ _ _) _ ha _ _ = absurd ha
        heapKeyEqFalse (PKWhere _ _ _ _) _ ha _ _ = absurd ha
        heapKeyEqFalse (PKArrayView _ _ _) _ ha _ _ = absurd ha
        heapKeyEqFalse (PKExtPure _ _ _) _ ha _ _ = absurd ha

||| Machine-checked memory-barrier hash-consing soundness:
||| after `evictHeapReads`, NO heap-reading key (`PKField`, `PKTag`, `PKArrayIndex`)
||| can ever be retrieved from ANY layer of `ScopedTable`.
public export
evictHeapReadsClearsHeapKeys : (k : PureKey) -> isHeapReadKey k = True -> (st : ScopedTable) ->
                               lookupScope k (evictHeapReads st) = Nothing
evictHeapReadsClearsHeapKeys _ _ [] = Refl
evictHeapReadsClearsHeapKeys k hk (layer :: rest) =
  rewrite lookupFilterHeapReadNone k hk layer in evictHeapReadsClearsHeapKeys k hk rest

||| Pure memory-free keys (constants, ALU, casts, where) survive `evictHeapReads`
||| untouched when inserted in the top scope!
public export
evictHeapReadsKeepsMemoryFreeKey : (k : PureKey) -> isHeapReadKey k = False ->
                                   (u : UOpId) -> (st : ScopedTable) ->
                                   evictHeapReads (insertScope k u (pushScope st)) =
                                   insertScope k u (pushScope (evictHeapReads st))
evictHeapReadsKeepsMemoryFreeKey k hk u st = rewrite hk in Refl

||| Semantic soundness of `where(true, t, f) = t` on `evalPureTyped`.
public export
whereTrueSound : (env : Env ctx Val) -> (h : Heap) ->
                 (vc : Var ctx TBool) -> (vt, vf : Var ctx a) ->
                 lookupVar env vc = VBool True ->
                 evalPureTyped {tenv} (EWhere a vc vt vf) env h = Right (lookupVar env vt)
whereTrueSound env h vc vt vf eq = rewrite eq in Refl

||| Semantic soundness of `where(false, t, f) = f` on `evalPureTyped`.
public export
whereFalseSound : (env : Env ctx Val) -> (h : Heap) ->
                  (vc : Var ctx TBool) -> (vt, vf : Var ctx a) ->
                  lookupVar env vc = VBool False ->
                  evalPureTyped {tenv} (EWhere a vc vt vf) env h = Right (lookupVar env vf)
whereFalseSound env h vc vt vf eq = rewrite eq in Refl

||| Semantic soundness of dead pure binding elimination before `TReturn (There v)`:
||| discarding an unused pure binding that succeeds yields the identical outcome & heap.
public export
dcePureReturnSound :
  {0 tenv : TypeEnv} -> {0 sigs : List FnSig} -> {ph : Phase} ->
  {joins, loops : List (List Ty)} -> {ctx : List Ty} -> {t, retT : Ty} ->
  (fuel : Nat) ->
  (jEnv : JoinEnv tenv sigs ph joins retT) ->
  (lEnv : LoopEnv tenv sigs ph loops retT) ->
  (vEnv : Env ctx Val) -> (h : Heap) ->
  (e : PureExpr tenv ctx t) -> (v : Var ctx retT) -> (val : Val) ->
  evalPureTyped e vEnv h = Right val ->
  evalRegionTyped (S (S fuel)) jEnv lEnv vEnv (SPure e (TReturn (There v))) h =
  evalRegionTyped (S fuel) jEnv lEnv vEnv (TReturn v) h
dcePureReturnSound fuel jEnv lEnv vEnv h e v val ok = rewrite ok in Refl

-- 4. Perceus Heap-Conservation & Linear Capability Proofs Over `UOp.Eval`

lookupSetAssocSame : (a : Addr) -> (v : valT) -> (xs : List (Addr, valT)) ->
                     lookup a (setAssoc a v xs) = Just v
lookupSetAssocSame a v [] = rewrite eqNatRefl a in Refl
  where
    eqNatRefl : (n : Nat) -> (n == n) = True
    eqNatRefl Z = Refl
    eqNatRefl (S k) = eqNatRefl k
lookupSetAssocSame a v ((k, u) :: rest) with (a == k) proof eqak
  lookupSetAssocSame a v ((k, u) :: rest) | True = rewrite eqNatRefl a in Refl
    where
      eqNatRefl : (n : Nat) -> (n == n) = True
      eqNatRefl Z = Refl
      eqNatRefl (S m) = eqNatRefl m
  lookupSetAssocSame a v ((k, u) :: rest) | False =
    rewrite eqak in lookupSetAssocSame a v rest

||| `swapSlot` performs 0 allocations, 0 frees, and 0 RC ops on any valid swap.
public export
swapPreservesHeapCounters :
  (h : Heap) -> (a : Addr) -> (i, k : Nat) -> (h' : Heap) ->
  swapSlot h a i k = Right h' ->
  (h'.liveAllocCount = h.liveAllocCount,
   h'.allocsMade     = h.allocsMade,
   h'.rcOpsCount     = h.rcOpsCount)
swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq with (lookup a as)
  swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Nothing = absurd eq
  swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just ArrDead = absurd eq
  swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) with (i == k)
    swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | True with (listGet i slots)
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | True | Nothing = absurd eq
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | True | Just SlotVacated = absurd eq
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | True | Just (SlotVal _) =
        case eq of Refl => (Refl, Refl, Refl)
    swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False with (listGet i slots)
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Nothing with (listGet k slots)
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Nothing | Nothing = absurd eq
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Nothing | Just SlotVacated = absurd eq
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Nothing | Just (SlotVal _) = absurd eq
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just SlotVacated = absurd eq
      swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) with (listGet k slots)
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Nothing = absurd eq
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just SlotVacated = absurd eq
        swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just (SlotVal vk) with (listSet i (SlotVal vk) slots)
          swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Nothing = absurd eq
          swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Just s1 with (listSet k (SlotVal vi) s1)
            swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Just s1 | Nothing = absurd eq
            swapPreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a i k h' eq | Just (ArrLive rc slots) | False | Just (SlotVal vi) | Just (SlotVal vk) | Just s1 | Just slots' =
              case eq of Refl => (Refl, Refl, Refl)

||| Self-swap `swapSlot h a i i` on any live non-vacated slot is a pure identity on `Heap`.
public export
selfSwapIsIdentity :
  (h : Heap) -> (a : Addr) -> (i : Nat) -> (h' : Heap) ->
  swapSlot h a i i = Right h' -> h' = h
selfSwapIsIdentity h a i h' eq with (lookup a h.arrays)
  selfSwapIsIdentity h a i h' eq | Nothing = absurd eq
  selfSwapIsIdentity h a i h' eq | Just ArrDead = absurd eq
  selfSwapIsIdentity h a i h' eq | Just (ArrLive rc slots) with (i == i) proof eqii
    selfSwapIsIdentity h a i h' eq | Just (ArrLive rc slots) | True with (listGet i slots)
      selfSwapIsIdentity h a i h' eq | Just (ArrLive rc slots) | True | Nothing = absurd eq
      selfSwapIsIdentity h a i h' eq | Just (ArrLive rc slots) | True | Just SlotVacated = absurd eq
      selfSwapIsIdentity h a i h Refl | Just (ArrLive rc slots) | True | Just (SlotVal _) = Refl
    selfSwapIsIdentity h a i h' eq | Just (ArrLive rc slots) | False =
      void (eqReflFalse i eqii)
      where
        eqReflFalse : (n : Nat) -> (n == n) = False -> Void
        eqReflFalse Z p = absurd p
        eqReflFalse (S m) p = eqReflFalse m p

-- Universal list-slot involution lemmas for `doubleSwapIsIdentity`

mapConsJust : (x : a) -> (my : Maybe (List a)) -> (zs : List a) ->
              map (x ::) my = Just zs ->
              (ys : List a ** (my = Just ys, zs = x :: ys))
mapConsJust _ Nothing  _ prf = absurd prf
mapConsJust _ (Just ys) _ Refl = (ys ** (Refl, Refl))

eqNatSymBool : (i, k : Nat) -> (i == k) = (k == i)
eqNatSymBool Z Z = Refl
eqNatSymBool Z (S _) = Refl
eqNatSymBool (S _) Z = Refl
eqNatSymBool (S i) (S k) = eqNatSymBool i k

listGetSetSame : (i : Nat) -> (v : a) -> (xs, ys : List a) ->
                 listSet i v xs = Just ys -> listGet i ys = Just v
listGetSetSame _ _ [] _ prf = absurd prf
listGetSetSame Z _ (_ :: _) _ Refl = Refl
listGetSetSame (S i) v (x :: xs) ys prf =
  let (ys' ** (eq1, eq2)) = mapConsJust x (listSet i v xs) ys prf
  in rewrite eq2 in listGetSetSame i v xs ys' eq1

listGetSetOther : (i, k : Nat) -> (i == k) = False -> (v : a) -> (xs, ys : List a) ->
                  listSet i v xs = Just ys -> listGet k ys = listGet k xs
listGetSetOther _ _ _ _ [] _ prf = absurd prf
listGetSetOther Z Z neq _ (_ :: _) _ _ = absurd neq
listGetSetOther Z (S k) _ _ (_ :: _) _ Refl = Refl
listGetSetOther (S i) Z _ v (x :: xs) ys prf =
  let (_ ** (_, eq2)) = mapConsJust x (listSet i v xs) ys prf
  in rewrite eq2 in Refl
listGetSetOther (S i) (S k) neq v (x :: xs) ys prf =
  let (ys' ** (eq1, eq2)) = mapConsJust x (listSet i v xs) ys prf
  in rewrite eq2 in listGetSetOther i k neq v xs ys' eq1

listSetOwn : (i : Nat) -> (v : a) -> (xs : List a) ->
             listGet i xs = Just v -> listSet i v xs = Just xs
listSetOwn _ _ [] prf = absurd prf
listSetOwn Z v (x :: xs) prf = case prf of Refl => Refl
listSetOwn (S i) v (x :: xs) prf =
  rewrite listSetOwn i v xs prf in Refl

listSetSetSame : (i : Nat) -> (v1, v2 : a) -> (xs, ys : List a) ->
                 listSet i v1 xs = Just ys -> listSet i v2 ys = listSet i v2 xs
listSetSetSame _ _ _ [] _ prf = absurd prf
listSetSetSame Z _ _ (_ :: _) _ Refl = Refl
listSetSetSame (S i) v1 v2 (x :: xs) ys prf =
  let (ys' ** (eq1, eq2)) = mapConsJust x (listSet i v1 xs) ys prf
  in rewrite eq2 in rewrite listSetSetSame i v1 v2 xs ys' eq1 in Refl

listSetSetComm : (i, k : Nat) -> (i == k) = False -> (v1, v2 : a) -> (xs, ys, zs : List a) ->
                 listSet i v1 xs = Just ys -> listSet k v2 ys = Just zs ->
                 (ys' : List a ** (listSet k v2 xs = Just ys', listSet i v1 ys' = Just zs))
listSetSetComm _ _ _ _ _ [] _ _ p1 _ = absurd p1
listSetSetComm Z Z neq _ _ (_ :: _) _ _ _ _ = absurd neq
listSetSetComm Z (S k) _ v1 v2 (x :: xs) (v1 :: xs) zs Refl p2 =
  let (t ** (eq1, eq2)) = mapConsJust v1 (listSet k v2 xs) zs p2
  in (x :: t ** (rewrite eq1 in Refl, rewrite eq2 in Refl))
listSetSetComm (S i) Z _ v1 v2 (x :: xs) ys zs p1 p2 =
  let (t ** (eq1, eq2)) = mapConsJust x (listSet i v1 xs) ys p1
  in case eq2 of
       Refl => case p2 of
         Refl => (v2 :: xs ** (Refl, rewrite eq1 in Refl))
listSetSetComm (S i) (S k) neq v1 v2 (x :: xs) ys zs p1 p2 =
  let (ys' ** (eq1, eq2)) = mapConsJust x (listSet i v1 xs) ys p1
  in case eq2 of
       Refl =>
         let (zs' ** (eq3, eq4)) = mapConsJust x (listSet k v2 ys') zs p2
             (mid ** (eq5, eq6)) = listSetSetComm i k neq v1 v2 xs ys' zs' eq1 eq3
         in (x :: mid ** (rewrite eq5 in Refl, rewrite eq6 in rewrite eq4 in Refl))

swapSlotsInvolution : (i, k : Nat) -> (i == k) = False -> (vi, vk : a) ->
                      (slots, s1, s2 : List a) ->
                      listGet i slots = Just vi -> listGet k slots = Just vk ->
                      listSet i vk slots = Just s1 -> listSet k vi s1 = Just s2 ->
                      (listGet i s2 = Just vk,
                       listGet k s2 = Just vi,
                       (t1 : List a ** (listSet i vi s2 = Just t1, listSet k vk t1 = Just slots)))
swapSlotsInvolution i k neq vi vk slots s1 s2 getI getK setI setK =
  let (t1 ** (setKOrig, setIT1)) = listSetSetComm i k neq vk vi slots s1 s2 setI setK
  in let neqRev : ((k == i) = False)
         neqRev = rewrite eqNatSymBool k i in neq
         getIS1 : (listGet i s1 = Just vk)
         getIS1 = listGetSetSame i vk slots s1 setI
         getIS2 : (listGet i s2 = Just vk)
         getIS2 = rewrite listGetSetOther k i neqRev vi s1 s2 setK in getIS1
         getKS2 : (listGet k s2 = Just vi)
         getKS2 = listGetSetSame k vi s1 s2 setK
         getIT1 : (listGet i t1 = Just vi)
         getIT1 = rewrite listGetSetOther k i neqRev vi slots t1 setKOrig in getI
         setIS2 : (listSet i vi s2 = Just t1)
         setIS2 = rewrite listSetSetSame i vk vi t1 s2 setIT1 in listSetOwn i vi t1 getIT1
         setKT1 : (listSet k vk t1 = Just slots)
         setKT1 = rewrite listSetSetSame k vi vk slots t1 setKOrig in listSetOwn k vk slots getK
     in (getIS2, getKS2, (t1 ** (setIS2, setKT1)))

||| Universal double-swap involution theorem: swapping indices `(i, k)` twice on
||| any live array restores the exact array state with 0 allocs and 0 RC ops.
public export
doubleSwapIsIdentity :
  (h : Heap) -> (a : Addr) -> (i, k : Nat) -> (h1, h2 : Heap) ->
  swapSlot h a i k = Right h1 ->
  swapSlot h1 a i k = Right h2 ->
  lookup a h2.arrays = lookup a h.arrays
doubleSwapIsIdentity (MkHeap na cs as hs ms fr tr live made rcOps) a i k h1 h2 eq1 eq2
    with (lookup a as) proof lkA
  _ | Nothing = absurd eq1
  _ | Just ArrDead = absurd eq1
  _ | Just (ArrLive rc slots) with (i == k) proof eqik
    _ | True with (listGet i slots) proof getIT
      _ | Nothing = absurd eq1
      _ | Just SlotVacated = absurd eq1
      _ | Just (SlotVal _) =
        case eq1 of
          Refl =>
            let step2 : (swapSlot (MkHeap na cs as hs ms fr tr live made rcOps) a i k = Right (MkHeap na cs as hs ms fr tr live made rcOps))
                step2 = rewrite lkA in rewrite eqik in rewrite getIT in Refl
                h2Eq : (h2 = MkHeap na cs as hs ms fr tr live made rcOps)
                h2Eq = case trans (sym eq2) step2 of Refl => Refl
            in rewrite h2Eq in lkA
    _ | False with (listGet i slots) proof getI
      _ | Nothing with (listGet k slots)
        _ | Nothing = absurd eq1
        _ | Just SlotVacated = absurd eq1
        _ | Just (SlotVal _) = absurd eq1
      _ | Just SlotVacated = absurd eq1
      _ | Just (SlotVal vi) with (listGet k slots) proof getK
        _ | Nothing = absurd eq1
        _ | Just SlotVacated = absurd eq1
        _ | Just (SlotVal vk) with (listSet i (SlotVal vk) slots) proof setI
          _ | Nothing = absurd eq1
          _ | Just s1 with (listSet k (SlotVal vi) s1) proof setK
            _ | Nothing = absurd eq1
            _ | Just s2 =
              case eq1 of
                Refl =>
                  let (getIS2, getKS2, (t1 ** (setIS2, setKT1))) =
                        swapSlotsInvolution i k eqik (SlotVal vi) (SlotVal vk) slots s1 s2 getI getK setI setK
                  in let lk1 : (lookup a (setAssoc a (ArrLive rc s2) as) = Just (ArrLive rc s2))
                         lk1 = lookupSetAssocSame a (ArrLive rc s2) as
                         step2 : (swapSlot (MkHeap na cs (setAssoc a (ArrLive rc s2) as) hs ms fr tr live made rcOps) a i k
                                    = Right (MkHeap na cs (setAssoc a (ArrLive rc slots) (setAssoc a (ArrLive rc s2) as)) hs ms fr tr live made rcOps))
                         step2 = rewrite lk1 in rewrite eqik in rewrite getIS2 in rewrite getKS2 in rewrite setIS2 in rewrite setKT1 in Refl
                         h2Eq : (h2 = MkHeap na cs (setAssoc a (ArrLive rc slots) (setAssoc a (ArrLive rc s2) as)) hs ms fr tr live made rcOps)
                         h2Eq = case trans (sym eq2) step2 of Refl => Refl
                     in rewrite h2Eq in
                        rewrite lookupSetAssocSame a (ArrLive rc slots) (setAssoc a (ArrLive rc s2) as) in
                        Refl

||| `exchangeSlot` performs 0 allocations, 0 hidden releases, and 0 RC ops.
public export
exchangePreservesHeapCounters :
  (h : Heap) -> (a : Addr) -> (idx : Nat) -> (newVal, oldVal : Val) -> (h' : Heap) ->
  exchangeSlot h a idx newVal = Right (oldVal, h') ->
  (h'.liveAllocCount = h.liveAllocCount,
   h'.allocsMade     = h.allocsMade,
   h'.rcOpsCount     = h.rcOpsCount)
exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq with (lookup a as)
  exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Nothing = absurd eq
  exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just ArrDead = absurd eq
  exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) with (listGet idx slots)
    exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) | Nothing = absurd eq
    exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) | Just SlotVacated = absurd eq
    exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) | Just (SlotVal _) with (listSet idx (SlotVal nv) slots)
      exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) | Just (SlotVal _) | Nothing = absurd eq
      exchangePreservesHeapCounters (MkHeap na cs as hs ms fr tr live made rcOps) a idx nv ov h' eq | Just (ArrLive rc slots) | Just (SlotVal _) | Just slots' =
        case eq of Refl => (Refl, Refl, Refl)

||| Perceus `resetCell` on a unique cell (`rc == 1`) mints `VToken (Just a)`
||| with 0 allocations, 0 frees, and 0 RC ops.
public export
resetUniqueMintsTokenZeroAlloc :
  (h : Heap) -> (a : Addr) -> (sid, cid : Nat) -> (fs : List Val) ->
  lookup a h.cells = Just (CellLive 1 sid cid fs) ->
  (h' : Heap ** (resetCell (VCell a) h = Right (VToken (Just a), h'),
                 h'.liveAllocCount = h.liveAllocCount,
                 h'.allocsMade     = h.allocsMade,
                 h'.rcOpsCount     = h.rcOpsCount))
resetUniqueMintsTokenZeroAlloc (MkHeap na cs as hs ms fr tr live made rcOps) a sid cid fs prf =
  (_ ** (rewrite prf in Refl, Refl, Refl, Refl))

||| Perceus `resetCell` on a shared cell (`rc >= 2`) decrements `rc` by 1,
||| preserves `liveAllocCount`, does 0 allocations, and yields `VToken Nothing`.
public export
resetSharedDecrementsAndMintsNull :
  (h : Heap) -> (a : Addr) -> (k, sid, cid : Nat) -> (fs : List Val) ->
  lookup a h.cells = Just (CellLive (S (S k)) sid cid fs) ->
  (h' : Heap ** (resetCell (VCell a) h = Right (VToken Nothing, h'),
                 h'.liveAllocCount = h.liveAllocCount,
                 h'.allocsMade     = h.allocsMade,
                 h'.rcOpsCount     = S h.rcOpsCount))
resetSharedDecrementsAndMintsNull (MkHeap na cs as hs ms fr tr live made rcOps) a k sid cid fs prf =
  (_ ** (rewrite prf in Refl, Refl, Refl, Refl))

||| `reuseCell` on a valid `CellToken` overwrites the cell in place with
||| strictly 0 new allocations, invariant `liveAllocCount`, and 0 RC ops.
public export
reuseTokenZeroAlloc :
  (h : Heap) -> (a : Addr) -> (s0, c0, sid, cid : Nat) -> (f0, fs : List Val) ->
  lookup a h.cells = Just (CellToken s0 c0 f0) ->
  (h' : Heap ** (reuseCell (VToken (Just a)) sid cid fs h = Right (VCell a, h'),
                 h'.liveAllocCount = h.liveAllocCount,
                 h'.allocsMade     = h.allocsMade,
                 h'.rcOpsCount     = h.rcOpsCount))
reuseTokenZeroAlloc (MkHeap na cs as hs ms fr tr live made rcOps) a s0 c0 sid cid f0 fs prf =
  (_ ** (rewrite prf in Refl, Refl, Refl, Refl))

||| End-to-end Perceus FBIP zero-allocation in-place update theorem:
||| `resetCell` followed by `reuseCell` on any unique (`rc == 1`) heap cell
||| overwrites the exact same cell address `a` with 0 new allocations, invariant
||| `liveAllocCount`, 0 RC ops, and the new constructor live at `a`.
public export
resetThenReuseZeroAlloc :
  (h : Heap) -> (a : Addr) -> (s0, c0, s1, c1 : Nat) -> (f0, f1 : List Val) ->
  lookup a h.cells = Just (CellLive 1 s0 c0 f0) ->
  (h1 : Heap ** (h2 : Heap **
    (resetCell (VCell a) h = Right (VToken (Just a), h1),
     reuseCell (VToken (Just a)) s1 c1 f1 h1 = Right (VCell a, h2),
     lookup a h2.cells = Just (CellLive 1 s1 c1 f1),
     h2.liveAllocCount = h.liveAllocCount,
     h2.allocsMade     = h.allocsMade,
     h2.rcOpsCount     = h.rcOpsCount)))
resetThenReuseZeroAlloc (MkHeap na cs as hs ms fr tr live made rcOps) a s0 c0 s1 c1 f0 f1 prf =
  let lk1 : (lookup a (setAssoc a (CellToken s0 c0 f0) cs) = Just (CellToken s0 c0 f0))
      lk1 = lookupSetAssocSame a (CellToken s0 c0 f0) cs
      lk2 : (lookup a (setAssoc a (CellLive 1 s1 c1 f1) (setAssoc a (CellToken s0 c0 f0) cs)) = Just (CellLive 1 s1 c1 f1))
      lk2 = lookupSetAssocSame a (CellLive 1 s1 c1 f1) (setAssoc a (CellToken s0 c0 f0) cs)
  in (_ ** (_ ** (rewrite prf in Refl, rewrite lk1 in Refl, lk2, Refl, Refl, Refl)))

||| Filling an empty TRMC hole once and immediately taking it yields the exact
||| written value, and double-filling or premature taking fails deterministically.
public export
holeFillThenTakeExact :
  (h : Heap) -> (a : Addr) -> (v : Val) ->
  lookup a h.holes = Just HoleEmpty ->
  (h1 : Heap ** (fillHole a v h = Right h1,
                 (h2 : Heap ** takeHole a h1 = Right (v, h2))))
holeFillThenTakeExact (MkHeap na cs as hs ms fr tr live made rcOps) a v prf =
  let lk : (lookup a (setAssoc a (HoleFilled v) hs) = Just (HoleFilled v))
      lk = lookupSetAssocSame a (HoleFilled v) hs
  in (_ ** (rewrite prf in Refl, (_ ** rewrite lk in Refl)))

public export
holePrematureTakeFaults :
  (h : Heap) -> (a : Addr) ->
  lookup a h.holes = Just HoleEmpty ->
  takeHole a h = Left (FaultPrematureHoleRead a)
holePrematureTakeFaults h a prf = rewrite prf in Refl

public export
holeDoubleFillFaults :
  (h : Heap) -> (a : Addr) -> (v0, v : Val) ->
  lookup a h.holes = Just (HoleFilled v0) ->
  fillHole a v h = Left (FaultDoubleHoleFill a)
holeDoubleFillFaults h a v0 v prf = rewrite prf in Refl

-- 5. General Niche Layout Round-Trip Proofs & Count-Free Sentinels

andFalseR : (b : Bool) -> (b && False) = False
andFalseR False = Refl
andFalseR True  = Refl

lteFalseImpliesLtFalse : (a, b : Nat) -> (a >= b) = False -> ((a >= b) && c) = False
lteFalseImpliesLtFalse _ _ p = rewrite p in Refl

||| General theorem: any payload word below `firstNiche` decodes to `untagged`.
public export
nichePayloadBelowUntagged :
  (untagged, firstNiche, nicheCount, word : Nat) ->
  (word >= firstNiche) = False ->
  decodeNicheWord untagged firstNiche nicheCount word = untagged
nichePayloadBelowUntagged untagged firstNiche nicheCount word h =
  rewrite h in Refl

||| General theorem: any payload word at or above `firstNiche + nicheCount` decodes to `untagged`.
public export
nichePayloadAboveUntagged :
  (untagged, firstNiche, nicheCount, word : Nat) ->
  (word < firstNiche + nicheCount) = False ->
  decodeNicheWord untagged firstNiche nicheCount word = untagged
nichePayloadAboveUntagged untagged firstNiche nicheCount word h =
  rewrite h in rewrite andFalseR (word >= firstNiche) in Refl

plusMinusLeft : (a, b : Nat) -> minus (a + b) a = b
plusMinusLeft Z     b = minusZeroRight b
plusMinusLeft (S a) b = plusMinusLeft a b

gtePlusLeft : (a, b : Nat) -> ((a + b) >= a) = True
gtePlusLeft Z     Z     = Refl
gtePlusLeft Z     (S _) = Refl
gtePlusLeft (S a) b     = gtePlusLeft a b

ltPlusLeft : (a, b, c : Nat) -> (b < c) = True -> ((a + b) < (a + c)) = True
ltPlusLeft Z     _ _ h = h
ltPlusLeft (S a) b c h = ltPlusLeft a b c h

||| General niche round-trip for every atom constructor below `untagged`:
||| encoding `ctor < untagged` into `firstNiche + ctor` and decoding recovers `ctor`.
public export
nicheAtomBelowRoundtrip :
  (untagged, firstNiche, nicheCount, ctor : Nat) ->
  (ctor < untagged) = True ->
  (ctor < nicheCount) = True ->
  decodeNicheWord untagged firstNiche nicheCount (firstNiche + ctor) = ctor
nicheAtomBelowRoundtrip untagged firstNiche nicheCount ctor hLtU hLtN =
  rewrite gtePlusLeft firstNiche ctor in
  rewrite ltPlusLeft firstNiche ctor nicheCount hLtN in
  rewrite plusMinusLeft firstNiche ctor in
  rewrite hLtU in Refl

||| General niche round-trip for every atom constructor above `untagged`:
||| encoding `S c` (with `c >= untagged`) into `firstNiche + c` and decoding recovers `S c`.
public export
nicheAtomAboveRoundtrip :
  (untagged, firstNiche, nicheCount, c : Nat) ->
  (c < untagged) = False ->
  (c < nicheCount) = True ->
  decodeNicheWord untagged firstNiche nicheCount (firstNiche + c) = S c
nicheAtomAboveRoundtrip untagged firstNiche nicheCount c hGeU hLtN =
  rewrite gtePlusLeft firstNiche c in
  rewrite ltPlusLeft firstNiche c nicheCount hLtN in
  rewrite plusMinusLeft firstNiche c in
  rewrite hGeU in Refl

public export
nicheZeroUncounted : wordHoldsHeapCell 0 = False
nicheZeroUncounted = Refl

public export
nicheOneUncounted : wordHoldsHeapCell 1 = False
nicheOneUncounted = Refl

evenDoubleOddFalse : (k : Nat) -> isEvenNat (S (k + k)) = False
evenDoubleOddFalse Z = Refl
evenDoubleOddFalse (S k) = rewrite sym (plusSuccRightSucc k k) in evenDoubleOddFalse k

public export
oddSmallBigUncounted : (k : Nat) -> wordHoldsHeapCell (S (k + k)) = False
oddSmallBigUncounted Z = Refl
oddSmallBigUncounted (S k) = rewrite sym (plusSuccRightSucc k k) in evenDoubleOddFalse k

public export
staticCountUncounted : (sat : Nat) -> headerIsCounted 0 sat = False
staticCountUncounted _ = Refl

public export
saturatedCountUncounted : (sat : Nat) -> headerIsCounted sat sat = False
saturatedCountUncounted Z = Refl
saturatedCountUncounted (S k) =
  rewrite ltIrrefl (S k) in rewrite andFalseR (S k > 0) in Refl
  where
    ltIrrefl : (n : Nat) -> (n < n) = False
    ltIrrefl Z = Refl
    ltIrrefl (S m) = ltIrrefl m

-- 6. Binary `.uir` Wire Codec Bijection Proofs

public export
wireByteRoundtrip : (b : Bits8) -> (rest : List Bits8) ->
                    decodeByte (encodeByte b ++ rest) = Right (b, rest)
wireByteRoundtrip _ _ = Refl

public export
wireBoolRoundtrip : (b : Bool) -> (rest : List Bits8) ->
                    decodeBool (encodeBool b ++ rest) = Right (b, rest)
wireBoolRoundtrip False _ = Refl
wireBoolRoundtrip True  _ = Refl

public export
wireWidthRoundtrip : (w : Width) -> widthFromCode (widthCode w) = Just w
wireWidthRoundtrip W8  = Refl
wireWidthRoundtrip W16 = Refl
wireWidthRoundtrip W32 = Refl
wireWidthRoundtrip W64 = Refl

public export
wireSignedRoundtrip : (s : Signedness) -> signedFromCode (signedCode s) = Just s
wireSignedRoundtrip Signed   = Refl
wireSignedRoundtrip Unsigned = Refl

public export
wireOwnershipRoundtrip : (m : OwnershipMode) -> ownershipFromCode (ownershipCode m) = Just m
wireOwnershipRoundtrip Borrow = Refl
wireOwnershipRoundtrip Owned  = Refl
wireOwnershipRoundtrip Unique = Refl

public export
wirePacked4Roundtrip : (k : Packed4Kind) -> packed4FromCode (packed4Code k) = Just k
wirePacked4Roundtrip P4E2M1 = Refl
wirePacked4Roundtrip P4S4   = Refl
wirePacked4Roundtrip P4U4   = Refl

public export
wireAluRoundtrip : (a : AluOp) -> (rest : List Bits8) -> decodeAluOp (encodeAluOp a ++ rest) = Right (a, rest)
wireAluRoundtrip AluNeg       _ = Refl
wireAluRoundtrip AluBitNot    _ = Refl
wireAluRoundtrip AluNot       _ = Refl
wireAluRoundtrip AluFNeg      _ = Refl
wireAluRoundtrip AluSqrt      _ = Refl
wireAluRoundtrip AluSin       _ = Refl
wireAluRoundtrip AluCos       _ = Refl
wireAluRoundtrip AluTan       _ = Refl
wireAluRoundtrip AluASin      _ = Refl
wireAluRoundtrip AluACos      _ = Refl
wireAluRoundtrip AluATan      _ = Refl
wireAluRoundtrip AluExp       _ = Refl
wireAluRoundtrip AluLog       _ = Refl
wireAluRoundtrip AluFloor     _ = Refl
wireAluRoundtrip AluCeil      _ = Refl
wireAluRoundtrip AluRecip     _ = Refl
wireAluRoundtrip AluPopcnt    _ = Refl
wireAluRoundtrip AluClz       _ = Refl
wireAluRoundtrip AluCtz       _ = Refl
wireAluRoundtrip AluBswap     _ = Refl
wireAluRoundtrip AluExp2      _ = Refl
wireAluRoundtrip AluLog2      _ = Refl
wireAluRoundtrip AluRsqrt     _ = Refl
wireAluRoundtrip AluSplat     _ = Refl
wireAluRoundtrip AluAdd       _ = Refl
wireAluRoundtrip AluSub       _ = Refl
wireAluRoundtrip AluMul       _ = Refl
wireAluRoundtrip AluUDiv      _ = Refl
wireAluRoundtrip AluURem      _ = Refl
wireAluRoundtrip AluEuclidDiv _ = Refl
wireAluRoundtrip AluEuclidMod _ = Refl
wireAluRoundtrip AluFAdd      _ = Refl
wireAluRoundtrip AluFSub      _ = Refl
wireAluRoundtrip AluFMul      _ = Refl
wireAluRoundtrip AluFDiv      _ = Refl
wireAluRoundtrip AluFPow      _ = Refl
wireAluRoundtrip AluAnd       _ = Refl
wireAluRoundtrip AluOr        _ = Refl
wireAluRoundtrip AluXor       _ = Refl
wireAluRoundtrip AluShlS      _ = Refl
wireAluRoundtrip AluShlU      _ = Refl
wireAluRoundtrip AluShrS      _ = Refl
wireAluRoundtrip AluShrU      _ = Refl
wireAluRoundtrip AluEq        _ = Refl
wireAluRoundtrip AluNe        _ = Refl
wireAluRoundtrip AluSLt       _ = Refl
wireAluRoundtrip AluSLe       _ = Refl
wireAluRoundtrip AluULt       _ = Refl
wireAluRoundtrip AluULe       _ = Refl
wireAluRoundtrip AluFEq       _ = Refl
wireAluRoundtrip AluFNe       _ = Refl
wireAluRoundtrip AluFLt       _ = Refl
wireAluRoundtrip AluFLe       _ = Refl
wireAluRoundtrip AluMin       _ = Refl
wireAluRoundtrip AluMax       _ = Refl
wireAluRoundtrip AluRotl      _ = Refl
wireAluRoundtrip AluMulHi     _ = Refl
wireAluRoundtrip AluLut4      _ = Refl
wireAluRoundtrip AluExtract   _ = Refl
wireAluRoundtrip AluZipLo     _ = Refl
wireAluRoundtrip AluZipHi     _ = Refl
wireAluRoundtrip AluFma       _ = Refl
wireAluRoundtrip (AluLop3 _)  _ = Refl
wireAluRoundtrip AluPrmt      _ = Refl
wireAluRoundtrip AluInsert    _ = Refl

public export
wireCastRoundtrip : (c : CastOp) -> castOpFromCode (castOpCode c) = Just c
wireCastRoundtrip CastZExt      = Refl
wireCastRoundtrip CastSExt      = Refl
wireCastRoundtrip CastTrunc     = Refl
wireCastRoundtrip CastSIToFP    = Refl
wireCastRoundtrip CastUIToFP    = Refl
wireCastRoundtrip CastFPToSI    = Refl
wireCastRoundtrip CastFPToUI    = Refl
wireCastRoundtrip CastBitcast   = Refl
wireCastRoundtrip CastNumWiden  = Refl
wireCastRoundtrip CastNumNarrow = Refl

public export
wireGuardRoundtrip : (g : GuardKind) -> guardKindFromCode (guardKindCode g) = Just g
wireGuardRoundtrip GuardNonZero     = Refl
wireGuardRoundtrip GuardInBounds    = Refl
wireGuardRoundtrip GuardInRange     = Refl
wireGuardRoundtrip GuardNonEmpty    = Refl
wireGuardRoundtrip GuardFinite      = Refl
wireGuardRoundtrip GuardFitsByte    = Refl
wireGuardRoundtrip GuardHoldsString = Refl
wireGuardRoundtrip GuardDistinctBuf = Refl

public export
wireCrashRoundtrip : (c : CrashCause) -> crashCauseFromCode (crashCauseCode c) = Just c
wireCrashRoundtrip CrashDivisionByZero         = Refl
wireCrashRoundtrip CrashIndexOutOfBounds       = Refl
wireCrashRoundtrip CrashStringIndexOutOfRange  = Refl
wireCrashRoundtrip CrashHeadOfEmptyString      = Refl
wireCrashRoundtrip CrashTailOfEmptyString      = Refl
wireCrashRoundtrip CrashByteRangeOutsideBuffer = Refl
wireCrashRoundtrip CrashNonFiniteCast          = Refl
wireCrashRoundtrip CrashNotAString             = Refl
wireCrashRoundtrip CrashNoClauseMatched        = Refl
wireCrashRoundtrip CrashSuspensionForcedItself = Refl
wireCrashRoundtrip CrashExitStatusOutOfRange   = Refl
wireCrashRoundtrip CrashPremiseFalse           = Refl
wireCrashRoundtrip CrashUserMessage            = Refl

public export
wireMemoRoundtrip : (m : MemoMode) -> memoModeFromCode (memoModeCode m) = Just m
wireMemoRoundtrip MemoShared  = Refl
wireMemoRoundtrip MemoConsume = Refl

public export
wireAxisRoundtrip : (a : AxisKind) -> axisKindFromCode (axisKindCode a) = Just a
wireAxisRoundtrip AxisLoop   = Refl
wireAxisRoundtrip AxisUnroll = Refl
wireAxisRoundtrip AxisUpcast = Refl
wireAxisRoundtrip AxisThread = Refl
wireAxisRoundtrip AxisGlobal = Refl
wireAxisRoundtrip AxisLocal  = Refl
wireAxisRoundtrip AxisWarp   = Refl
wireAxisRoundtrip AxisTensor = Refl

public export
wireAcOpRoundtrip : (a : AcOp) -> acOpFromCode (acOpCode a) = Just a
wireAcOpRoundtrip AcAdd = Refl
wireAcOpRoundtrip AcMul = Refl
wireAcOpRoundtrip AcMin = Refl
wireAcOpRoundtrip AcMax = Refl
wireAcOpRoundtrip AcAnd = Refl
wireAcOpRoundtrip AcOr  = Refl
wireAcOpRoundtrip AcXor = Refl

public export
wireAllocRoundtrip : (a : AllocKind) -> allocKindFromCode (allocKindCode a) = Just a
wireAllocRoundtrip AllocHeapUncounted = Refl
wireAllocRoundtrip AllocHeapObject    = Refl
wireAllocRoundtrip AllocBuffer        = Refl
wireAllocRoundtrip AllocIORef         = Refl
wireAllocRoundtrip AllocIOArray       = Refl
wireAllocRoundtrip AllocArena         = Refl
wireAllocRoundtrip AllocLocal         = Refl
wireAllocRoundtrip AllocShared        = Refl
wireAllocRoundtrip AllocPeer          = Refl

public export
wireMmaShapeRoundtrip : (s : MmaShape) -> mmaShapeFromCode (mmaShapeCode s) = Just s
wireMmaShapeRoundtrip Mma8x8x8   = Refl
wireMmaShapeRoundtrip Mma16x8x16 = Refl
wireMmaShapeRoundtrip Mma16x8x64 = Refl
wireMmaShapeRoundtrip Mma32x32   = Refl
wireMmaShapeRoundtrip Mma256x256 = Refl

public export
wireMmaDTypeRoundtrip : (d : MmaDType) -> mmaDTypeFromCode (mmaDTypeCode d) = Just d
wireMmaDTypeRoundtrip MmaF16F32    = Refl
wireMmaDTypeRoundtrip MmaBF16F32   = Refl
wireMmaDTypeRoundtrip MmaF32       = Refl
wireMmaDTypeRoundtrip MmaF8E4M3F32 = Refl
wireMmaDTypeRoundtrip MmaMxf4F32   = Refl
wireMmaDTypeRoundtrip MmaS8S32     = Refl

public export
wireShuffleRoundtrip : (m : ShuffleMode) -> shuffleModeFromCode (shuffleModeCode m) = Just m
wireShuffleRoundtrip ShflXor       = Refl
wireShuffleRoundtrip ShflDown      = Refl
wireShuffleRoundtrip ShflUp        = Refl
wireShuffleRoundtrip ShflIdx       = Refl
wireShuffleRoundtrip ShflBroadcast = Refl

public export
wireAsyncCopyRoundtrip : (k : AsyncCopyKind) -> asyncCopyKindFromCode (asyncCopyKindCode k) = Just k
wireAsyncCopyRoundtrip CopyGlobalToShared = Refl
wireAsyncCopyRoundtrip CopyTma2D          = Refl
wireAsyncCopyRoundtrip CopyVmemDma        = Refl
wireAsyncCopyRoundtrip CopyIciSend        = Refl
wireAsyncCopyRoundtrip CopyPeerStore      = Refl

public export
wireCacheHintRoundtrip : (c : CacheHint) -> cacheHintFromCode (cacheHintCode c) = Just c
wireCacheHintRoundtrip CacheDefault   = Refl
wireCacheHintRoundtrip CacheStreaming = Refl
wireCacheHintRoundtrip CachePersist   = Refl

public export
wireMemScopeRoundtrip : (s : MemScope) -> memScopeFromCode (memScopeCode s) = Just s
wireMemScopeRoundtrip ScopeThread = Refl
wireMemScopeRoundtrip ScopeWarp   = Refl
wireMemScopeRoundtrip ScopeCta    = Refl
wireMemScopeRoundtrip ScopeDevice = Refl
wireMemScopeRoundtrip ScopeSystem = Refl

public export
wireLoadRoundtrip : (l : LoadMode) -> loadModeFromCode (loadModeCode l) = Just l
wireLoadRoundtrip LoadBorrow         = Refl
wireLoadRoundtrip LoadMaybeCell      = Refl
wireLoadRoundtrip LoadUnalignedBytes = Refl

public export
wireStoreRoundtrip : (s : StoreMode) -> storeModeFromCode (storeModeCode s) = Just s
wireStoreRoundtrip StoreRaw            = Refl
wireStoreRoundtrip StoreUnalignedBytes = Refl

public export
wireDropRoundtrip : (d : DropKind) -> dropKindFromCode (dropKindCode d) = Just d
wireDropRoundtrip DropFull       = Refl
wireDropRoundtrip DropUniqueDeep = Refl
wireDropRoundtrip DropUnshare    = Refl
wireDropRoundtrip DropToken      = Refl
wireDropRoundtrip DropMaybeToken = Refl

public export
wireFrameRoundtrip : (f : FrameKind) -> frameKindFromCode (frameKindCode f) = Just f
wireFrameRoundtrip FramePush       = Refl
wireFrameRoundtrip FrameTop        = Refl
wireFrameRoundtrip FramePop        = Refl
wireFrameRoundtrip FrameFieldLoad  = Refl
wireFrameRoundtrip FrameFieldStore = Refl

public export
wireRgnKindRoundtrip : (r : RegionKind) -> rgnKindFromCode (rgnKindCode r) = Just r
wireRgnKindRoundtrip RgnFnBody     = Refl
wireRgnKindRoundtrip RgnJoin       = Refl
wireRgnKindRoundtrip RgnLoop       = Refl
wireRgnKindRoundtrip RgnSwitchArm  = Refl
wireRgnKindRoundtrip RgnLambda     = Refl
wireRgnKindRoundtrip RgnMemo       = Refl
wireRgnKindRoundtrip RgnArrayBody  = Refl
wireRgnKindRoundtrip RgnRangeBody  = Refl
wireRgnKindRoundtrip RgnReduceBody = Refl
wireRgnKindRoundtrip RgnUpdateBody = Refl
wireRgnKindRoundtrip RgnWaitResume = Refl
wireRgnKindRoundtrip RgnWaitCancel = Refl

-- 7. Erased-Premise Gate, Borrow Safety, Phase Boundaries & Fuel-Free TypeEnv Fixpoints

public export
untrustedImpossibleAlwaysCrashes :
  {0 tenv : TypeEnv} -> {0 sigs : List FnSig} -> {ph : Phase} ->
  {joins, loops : List (List Ty)} -> {ctx : List Ty} -> {retT : Ty} ->
  (t : PremiseTrust) -> Not (t = TrustedTotal) -> (loc : Loc) ->
  emitImpossible {tenv} {sigs} {ph} {joins} {loops} {ctx} {retT} t loc =
    TCrash CrashPremiseFalse loc Nothing
untrustedImpossibleAlwaysCrashes TrustedTotal neq _   = void (neq Refl)
untrustedImpossibleAlwaysCrashes Untrusted    _   loc = Refl

public export
record CallSiteFacts where
  constructor MkCallSiteFacts
  isTailCall       : Bool
  feedsReuse       : Bool
  crossesWaitUnpin : Bool
  isForkSite       : Bool
  ownerLiveAfter   : Bool

public export
mayBorrowArg : CallSiteFacts -> Bool
mayBorrowArg f =
     f.ownerLiveAfter
  && not f.isTailCall
  && not f.feedsReuse
  && not f.crossesWaitUnpin
  && not f.isForkSite

public export
borrowNeverBreaksMustTail : (f : CallSiteFacts) -> f.isTailCall = True -> mayBorrowArg f = False
borrowNeverBreaksMustTail (MkCallSiteFacts True _ _ _ live) Refl = andFalseR live

public export
borrowNeverFeedsReuse : (f : CallSiteFacts) -> f.feedsReuse = True -> mayBorrowArg f = False
borrowNeverFeedsReuse (MkCallSiteFacts tc True _ _ live) Refl =
  rewrite andFalseR (not tc) in andFalseR live

public export
borrowNeverCrossesWaitUnpin : (f : CallSiteFacts) -> f.crossesWaitUnpin = True -> mayBorrowArg f = False
borrowNeverCrossesWaitUnpin (MkCallSiteFacts tc fr True _ live) Refl =
  rewrite andFalseR (not fr) in rewrite andFalseR (not tc) in andFalseR live

public export
borrowNeverCrossesFork : (f : CallSiteFacts) -> f.isForkSite = True -> mayBorrowArg f = False
borrowNeverCrossesFork (MkCallSiteFacts tc fr wu True live) Refl =
  rewrite andFalseR (not wu) in rewrite andFalseR (not fr) in rewrite andFalseR (not tc) in andFalseR live

public export
closuresGonePostDefunc : (allowedInPhase PhPostDefunc OpLambda = False,
                          allowedInPhase PhPostDefunc OpApply  = False)
closuresGonePostDefunc = (Refl, Refl)

public export
arrayBuildGonePostArrays : allowedInPhase PhPostArrays OpArrayBuild = False
arrayBuildGonePostArrays = Refl

public export
rcAbsentPreMemory : (allowedInPhase PhPostTRMC OpDup      = False,
                     allowedInPhase PhPostTRMC OpDrop     = False,
                     allowedInPhase PhPostTRMC OpIsUnique = False,
                     allowedInPhase PhPostTRMC OpReset    = False,
                     allowedInPhase PhPostTRMC OpReuse    = False)
rcAbsentPreMemory = (Refl, Refl, Refl, Refl, Refl)

public export
framesAbsentPreFrames : allowedInPhase PhPostMemory OpFrameOp = False
framesAbsentPreFrames = Refl

-- Fuel-free Knaster-Tarski convergence proofs on recursive & deeply nested ADTs

public export
recursiveListEnv : TypeEnv
recursiveListEnv = MkTypeEnv
  [ MkSumMeta 1 [[], [TInt W64 Signed, TSum 1]] False
  , MkSumMeta 2 [[], [TIORef (TInt W64 Signed), TSum 2]] False
  , MkSumMeta 3 [[TSum 2]] False
  , MkSumMeta 4 [[TForeign 7]] False
  , MkSumMeta 5 [[TSum 4]] False
  , MkSumMeta 6 [[TSum 5]] False
  ]
  [ MkForeignMeta 7 True False ]

||| Recursive `List Int` (sum#1) converges to `isSendTy = True` with zero fuel.
public export
recursiveListIntIsSend : isSendTy UOp.Proofs.recursiveListEnv (TSum 1) = True
recursiveListIntIsSend = Refl

||| Deep wrapper around recursive `List (IORef Int)` (sum#3 -> sum#2) converges to `isSendTy = False`.
public export
deepWrapListIORefNotSend : isSendTy UOp.Proofs.recursiveListEnv (TSum 3) = False
deepWrapListIORefNotSend = Refl

||| 3-level wrapper around foreign destructor (sum#6 -> sum#5 -> sum#4 -> foreign#7) detects drop.
public export
deepForeignDropDetected : hasEffectfulDrop UOp.Proofs.recursiveListEnv (TSum 6) = True
deepForeignDropDetected = Refl

||| Undeclared sum IDs default conservatively (not Send, hasEffectfulDrop = True, coveredPromise = True).
public export
undeclaredSumConservative :
  (isSendTy UOp.Types.emptyTypeEnv (TSum 99) = False,
   hasEffectfulDrop UOp.Types.emptyTypeEnv (TSum 99) = True,
   coveredPromise UOp.Types.emptyTypeEnv (TSum 99) = True)
undeclaredSumConservative = (Refl, Refl, Refl)
