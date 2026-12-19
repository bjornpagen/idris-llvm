-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract, differential-oracle, and bit-exact verification suite for
||| `UOp.Pass.DivConst` (total, dual-host Chez + LLVM).
module UOp.Pass.DivConstTest

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DivConst
import UOp.Pass.Rewrite
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

nextSeed : Bits64 -> Bits64
nextSeed s = s * 6364136223846793005 + 1442695040888963407

allL : (a -> Bool) -> List a -> Bool
allL _ []        = True
allL p (x :: xs) = if p x then allL p xs else False

-- 1. DivConst: exhaustive & edge-case bit-exact verification against UOp.Bits
trickyDivs : List Integer
trickyDivs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 31, 32, 63, 64, 100, 127, 255, 1000]

edgeInputs : Width -> Integer -> List Integer
edgeInputs w d =
  let minS = negate (widthSignBit w); maxS = widthSignBit w - 1; maxU = widthMod w - 1
  in [0, 1, -1, minS, maxS, minS + 1, maxS - 1, maxU, maxU - 1, d, d - 1, d + 1, 2 * d, -d, -(2 * d), -d - 1, -d + 1]

checkUnsignedDiv : Width -> Integer -> List Integer -> Bool
checkUnsignedDiv w d xs = case (planUDivConst w d (widthMod w - 1), planURemConst w d (widthMod w - 1), planDivisibleConst w d) of
  (Just dp, Just rp, Just vp) => allL (\n => evalUDivPlan w dp n == bitUDiv w n d && evalURemPlan w rp n == bitURem w n d && evalDivisibilityPlan w vp n == (bitURem w n d == 0)) xs
  _ => False

checkSignedEuclid : Width -> Integer -> List Integer -> Bool
checkSignedEuclid w d xs = case (planEuclidDivConst w d, planEuclidModConst w d) of
  (Just dp, Just ep) => allL (\a => let (qR, rR) = bitEuclidDivMod w a d in evalEuclidDivPlan w dp a == qR && evalEuclidModPlan w ep a == rR) xs
  _ => False

rangeInts : Nat -> Integer -> List Integer -> List Integer
rangeInts Z _ acc = acc
rangeInts (S k) cur acc = rangeInts k (cur + 1) (cur :: acc)

testDivConstExact : Either String String
testDivConstExact =
  let zeroNone = isNothing (planUDivConst W64 0 100) && isNothing (planURemConst W64 0 100)
        && isNothing (planDivisibleConst W64 0) && isNothing (planEuclidDivConst W64 0) && isNothing (planEuclidModConst W64 0)
      allU8 = rangeInts 256 0 []
      u8Divs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 24, 31, 32, 63, 64, 100, 127, 128, 129, 254, 255]
      s8Divs = [-128, -127, -100, -64, -63, -32, -31, -16, -12, -10, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 31, 32, 63, 64, 100, 127]
      okW8 = allL (\d => checkUnsignedDiv W8 d allU8) u8Divs && allL (\d => checkSignedEuclid W8 d allU8) s8Divs
      goRnd : Nat -> Bits64 -> List Integer -> List Integer
      goRnd Z _ acc = acc; goRnd (S k) sd acc = let s1 = nextSeed sd in goRnd k s1 (cast s1 :: acc)
      rnd64 = goRnd 16 0x9e3779b97f4a7c15 []
      checkW : Width -> Bool
      checkW w =
        let maxU = widthMod w - 1; maxS = widthSignBit w - 1; minS = negate (widthSignBit w)
            uDs = trickyDivs ++ [maxS, maxS + 1, maxU]; sDs = minS :: maxS :: (trickyDivs ++ map negate trickyDivs)
        in allL (\d => checkUnsignedDiv w d (edgeInputs w d ++ rnd64)) uDs && allL (\d => checkSignedEuclid w d (edgeInputs w d ++ rnd64)) sDs
      fast7 = case planUDivConst W64 7 (widthSignBit W64 - 1) of
        Just p@(UDivFastMul _ _) => allL (\n => evalUDivPlan W64 p n == bitUDiv W64 n 7) [0, 1, 6, 7, 8, 13, 14, widthSignBit W64 - 2, widthSignBit W64 - 1]
        _ => False
  in if zeroNone && okW8 && checkW W16 && checkW W32 && checkW W64 && fast7
       then Right "PASS: DivConst exact UDiv/URem/fastmod/Divisible/EuclidDivMod (W8 exhaustive + W16/W32/W64)"
       else Left "FAIL: DivConst exact bit-level verification"

-- 2. DivConst pure UOp peephole transformer differential evaluation
data PVal = PInt Width Signedness Integer | PBool Bool

Eq PVal where
  PInt w1 s1 a == PInt w2 s2 b = w1 == w2 && s1 == s2 && maskBits w1 a == maskBits w2 b
  PBool a == PBool b = a == b
  _ == _ = False

evalPureFn : FnGraph -> List PVal -> Maybe PVal
evalPureFn fg args = do
  rn <- lookupRegion fg.root fg.regions; tnd <- lookupNode rn.term fg.nodes
  case (tnd.instr, tnd.src) of (InstReturn, [retId]) => go (S (length fg.nodes)) retId; _ => Nothing
  where
    getArg : Nat -> List PVal -> Maybe PVal
    getArg _ [] = Nothing; getArg Z (v :: _) = Just v; getArg (S k) (_ :: vs) = getArg k vs

    go : Nat -> UOpId -> Maybe PVal
    go Z _ = Nothing
    go (S f) u = do
      Just nd <- pure (lookupNode u fg.nodes)
        | Nothing => do
          root <- fastRootRegion fg
          (idx, _) <- parameterAt root u
          getArg idx args
      case (nd.instr, nd.src) of
        (InstConst (CBits w s r), _) => Just (PInt w s (maskBits w r))
        (InstConst (CBool b), _) => Just (PBool b)
        (InstCast cop, [s0]) => case go f s0 of
          Just (PInt w1 _ a) => case (cop, nd.ty) of
            (CastZExt, TInt w2 s2)    => Just (PInt w2 s2 (castZExtBits w1 w2 a))
            (CastTrunc, TInt w2 s2)   => Just (PInt w2 s2 (castTruncBits w1 w2 a))
            (CastBitcast, TInt w2 s2) => Just (PInt w2 s2 (maskBits w2 a))
            _                         => Nothing
          _ => Nothing
        (InstWhere, [c, t, e]) => case go f c of Just (PBool b) => if b then go f t else go f e; _ => Nothing
        (InstAlu AluNeg, [a]) => case go f a of Just (PInt w s x) => Just (PInt w s (bitNeg w x)); _ => Nothing
        (InstAlu AluBitNot, [a]) => case go f a of Just (PInt w s x) => Just (PInt w s (bitNot w x)); _ => Nothing
        (InstAlu aop, [a, b]) => case (go f a, go f b) of
          (Just (PInt w s x), Just (PInt _ _ y)) => case aop of
            AluAdd => Just (PInt w s (bitAdd w x y)); AluSub => Just (PInt w s (bitSub w x y))
            AluMul => Just (PInt w s (bitMul w x y)); AluAnd => Just (PInt w s (bitAnd w x y))
            AluOr  => Just (PInt w s (bitOr w x y));  AluXor => Just (PInt w s (bitXor w x y))
            AluShlU => Just (PInt w Unsigned (bitShl w Unsigned x y)); AluShrU => Just (PInt w Unsigned (bitShr w Unsigned x y))
            AluShrS => Just (PInt w Signed (bitShr w Signed x y)); AluMax => Just (PInt w s (bitMax w s x y))
            AluUDiv => Just (PInt w Unsigned (bitUDiv w x y)); AluURem => Just (PInt w Unsigned (bitURem w x y))
            AluEuclidDiv => Just (PInt w Signed (bitEuclidDiv w x y)); AluEuclidMod => Just (PInt w Signed (bitEuclidMod w x y))
            AluEq => Just (PBool (bitEq w x y)); AluNe => Just (PBool (not (bitEq w x y)))
            AluSLt => Just (PBool (bitSLt w x y)); AluSLe => Just (PBool (bitSLe w x y))
            AluULt => Just (PBool (bitULt w x y)); AluULe => Just (PBool (bitULe w x y))
            _ => Nothing
          _ => Nothing
        _ => Nothing

mkFn : List Ty -> Ty -> List UOpNode -> UOpId -> FnGraph
mkFn ps ret ns resId =
  let retId = S (foldl (\m, n => max m n.nodeId) (length ps) ns)
  in MkFnGraph "t" ret 0 (ns ++ [(mkTermNode retId 0 [resId] InstReturn).node])
       [MkRegionNode 0 Nothing RgnFnBody (goP 0 ps) [] [] retId]
  where
    goP : Nat -> List Ty -> List BlockArg
    goP _ [] = []
    goP i (t :: ts) = MkBlockArg i t Owned :: goP (S i) ts

rewriteScalar : FnGraph -> Either String FnGraph
rewriteScalar f = do
  let input = MkUIRModule f.fnName [] [] [f]
  Right _ <- pure (checkLinked PhPreDefunc noImports input) | Left err => Left (show err)
  let (output, _) = rewriteModuleWithStats targetAppleHost input
  Right _ <- pure (checkLinked PhPreDefunc noImports output) | Left err => Left (show err)
  case output.fns of
    [g] => Right g
    _ => Left "scalar rewrite lost the sole definition"

reachAny : (UOpNode -> Bool) -> FnGraph -> Bool
reachAny p fg = case lookupRegion fg.root fg.regions of
  Nothing => False
  Just rn => go (S (length fg.nodes)) rn.term
  where
    go : Nat -> UOpId -> Bool
    go Z _ = False
    go (S f) u = case lookupNode u fg.nodes of Nothing => False; Just nd => p nd || any (go f) nd.src

sameEval : FnGraph -> FnGraph -> List (List PVal) -> Bool
sameEval orig opt inputs = allL (\xs => evalPureFn orig xs == evalPureFn opt xs && isJust (evalPureFn opt xs)) inputs

-- The scalar selector can decline an expensive replacement. Check
-- recognition at the returned expression independently of that price.
recognized : FnGraph -> Bool
recognized g = isJust $ do
  let node = \u => lookupNode u g.nodes
  root <- fastRootRegion g
  term <- node root.term
  [u] <- pure term.src | _ => Nothing
  n <- node u
  tryPeepNodeWith node id node n n

testDivConstPeepholes : Either String String
testDivConstPeepholes = do
  let i64 = TInt W64 Signed; u64 = TInt W64 Unsigned; i32 = TInt W32 Signed; u32 = TInt W32 Unsigned
      cN : UOpId -> ConstVal -> UOpNode
      cN i v = bindNode i (constTy v) 0 [] (InstConst v)
      aN : UOpId -> (o : AluOp) -> Ty -> (ss : List UOpId) -> {auto 0 arity : Fits (InstAlu o) ss} -> UOpNode
      aN i o t ss = bindNode i t 0 ss (InstAlu o)
      hasA : AluOp -> FnGraph -> Bool; hasA a = reachAny (\n => n.instr == InstAlu a)
      hasW : FnGraph -> Bool; hasW = reachAny (\n => n.instr == InstWhere)
      fU32 = mkFn [u32] u32 [cN 1 (CBits W32 Unsigned 7), aN 2 AluUDiv u32 [0, 1]] 2
      fE32 = mkFn [i32] i32 [cN 1 (CBits W32 Signed (-7)), aN 2 AluEuclidDiv i32 [0, 1]] 2
      fM64 = mkFn [i64] i64 [cN 1 (CBits W64 Signed (negate (widthSignBit W64))), aN 2 AluEuclidMod i64 [0, 1]] 2
      fD64 = mkFn [i64] i64 [cN 1 (CBits W64 Signed (-8)), aN 2 AluEuclidDiv i64 [0, 1]] 2
      fDiv7  = mkFn [u64] TBool [cN 1 (CBits W64 Unsigned 7), aN 2 AluURem u64 [0, 1], cN 3 (CBits W64 Unsigned 0), aN 4 AluEq TBool [2, 3]] 4
      fDiv12 = mkFn [u64] TBool [cN 1 (CBits W64 Unsigned 12), aN 2 AluURem u64 [0, 1], cN 3 (CBits W64 Unsigned 0), aN 4 AluNe TBool [2, 3]] 4
      fDiv32 = mkFn [u32] TBool [cN 1 (CBits W32 Unsigned 7), aN 2 AluURem u32 [0, 1], cN 3 (CBits W32 Unsigned 0), aN 4 AluEq TBool [2, 3]] 4
      fRng = mkFn [i64] TBool [cN 1 (CBits W64 Signed (-10)), cN 2 (CBits W64 Signed 10), aN 3 AluSLe TBool [1, 0], aN 4 AluSLt TBool [0, 2], cN 5 (CBool False), bindNode 6 TBool 0 [3, 4, 5] InstWhere] 6
      fAbs = mkFn [i64] i64 [cN 1 (CBits W64 Signed 0), aN 2 AluSLt TBool [0, 1], aN 3 AluNeg i64 [0], bindNode 4 i64 0 [2, 3, 0] InstWhere] 4
      fMon = mkFn [u64, u64] u64 [aN 2 AluULt TBool [0, 1], cN 3 (CBits W64 Unsigned 0), aN 4 AluSub u64 [0, 1], bindNode 5 u64 0 [2, 3, 4] InstWhere] 5
      fSel = mkFn [u64, u64, u64] u64 [aN 3 AluAnd u64 [0, 2], aN 4 AluBitNot u64 [2], aN 5 AluAnd u64 [1, 4], aN 6 AluOr u64 [3, 5]] 6
  oU32 <- rewriteScalar fU32; oE32 <- rewriteScalar fE32; oM64 <- rewriteScalar fM64; oD64 <- rewriteScalar fD64
  oDiv7 <- rewriteScalar fDiv7; oDiv12 <- rewriteScalar fDiv12; oDiv32 <- rewriteScalar fDiv32
  oRng <- rewriteScalar fRng; oAbs <- rewriteScalar fAbs; oMon <- rewriteScalar fMon; oSel <- rewriteScalar fSel
  let
      s64Vs = map (\x => [PInt W64 Signed x]) [0, 1, -1, -11, -10, -9, 9, 10, 11, -8, -16, -7, -9, negate (widthSignBit W64), widthSignBit W64 - 1]
      u64Vs = map (\x => [PInt W64 Unsigned x]) [0, 1, 6, 7, 8, 12, 14, 24, 25, widthMod W64 - 1]
      u32Vs = map (\x => [PInt W32 Unsigned x]) [0, 1, 6, 7, 8, 14, 251, 252, widthMod W32 - 1]
      i32Vs = map (\x => [PInt W32 Signed x]) [0, 1, -1, -7, -14, -8, -6, 7, 14, negate (widthSignBit W32), widthSignBit W32 - 1]
      monVs = [[PInt W64 Unsigned 0, PInt W64 Unsigned 0], [PInt W64 Unsigned 3, PInt W64 Unsigned 10], [PInt W64 Unsigned 10, PInt W64 Unsigned 3], [PInt W64 Unsigned (widthMod W64 - 1), PInt W64 Unsigned 1]]
      selVs = [[PInt W64 Unsigned 0x123456789abcdef0, PInt W64 Unsigned 0xfedcba9876543210, PInt W64 Unsigned 0x0f0f0f0f0f0f0f0f]]
      cases = [("udiv", hasA AluUDiv oU32, sameEval fU32 oU32 u32Vs)
              ,("ediv32", hasA AluEuclidDiv oE32, sameEval fE32 oE32 i32Vs)
              ,("emod", hasA AluEuclidMod oM64, sameEval fM64 oM64 s64Vs)
              ,("ediv64", hasA AluEuclidDiv oD64, sameEval fD64 oD64 s64Vs)
              ,("divisible7", hasA AluURem oDiv7, sameEval fDiv7 oDiv7 u64Vs)
              ,("divisible12", hasA AluURem oDiv12, sameEval fDiv12 oDiv12 u64Vs)
              ,("divisible32", hasA AluURem oDiv32 || hasA AluSub oDiv32, sameEval fDiv32 oDiv32 u32Vs)
              ,("range", hasW oRng, sameEval fRng oRng s64Vs)
              ,("abs", not (recognized fAbs), sameEval fAbs oAbs s64Vs)
              ,("monus", hasW oMon, sameEval fMon oMon monVs)
              ,("mask-select", not (recognized fSel), sameEval fSel oSel selVs)]
  case filter (\(_, missed, same) => missed || not same) cases of
    [] => Right "PASS: DivConst pure UOp peepholes (div/mod, divisibility, range, abs, monus, mask-select)"
    failures => Left ("FAIL: DivConst (case, missed, same result): " ++ show failures)

export
runDivConstSuite : Either String (List String)
runDivConstSuite = sequence [testDivConstExact, testDivConstPeepholes]
