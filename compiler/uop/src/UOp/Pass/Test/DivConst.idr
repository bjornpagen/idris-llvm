-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Every replacement the constant-divisor and branchless rules make is run
||| beside the operation it replaces, under the scalar meaning of `UOp.Value`.
module UOp.Pass.Test.DivConst

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Eval
import UOp.Id.Numbered
import UOp.Op
import UOp.Pass.Test.Rewrite
import UOp.Pass.DivConst
import UOp.Pass.Rewrite
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Value

%default total

divisors : List Integer
divisors = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 24, 31, 32, 63, 64, 100, 127, 128, 129, 254, 255, 1000]

edgeInputs : Width -> Integer -> List Integer
edgeInputs w d =
  let half = widthSignBit w
      top = widthMod w
  in [0, 1, 2, -1, half, half - 1, half + 1, half - 2, top - 2, d, d - 1, d + 1, 2 * d, -d, -(2 * d), -d - 1, -d + 1]

randomInputs : List Integer
randomInputs = go 16 0x9e3779b97f4a7c15
  where
    go : Nat -> Bits64 -> List Integer
    go Z _ = []
    go (S k) seed = let next = seed * 6364136223846793005 + 1442695040888963407 in cast next :: go k next

meaning : ConstVal -> PeepExpr -> Maybe ConstVal
meaning x (PVar _) = Just x
meaning _ (PConst c) = Just c
meaning x (PCast op t e) = meaning x e >>= foldCast op t
meaning x (PUnary op t e) = do
  a <- meaning x e
  foldAlu op t [a]
meaning x (PBin op t e f) = do
  a <- meaning x e
  b <- meaning x f
  foldAlu op t [a,b]

replacementOf : UOpNode -> List UOpNode -> Maybe PeepExpr
replacementOf n known = tryPeepNodeWith node id node n n
  where
    node : UOpId -> Maybe UOpNode
    node u = find (\n => n.nodeId == u) known

-- A word without a wider word keeps its division unless a shift replaces it.
-- Every other nonzero divisor has a replacement, and zero never has one.
divides : Width -> Signedness -> Integer -> (op : AluOp) -> {auto 0 two : aluArity op = 2} -> List Integer -> Bool
divides w s d op {two} xs =
  let divisor = mkConstNode 1 0 (CBits w s d)
      n = bindNode 2 (TInt w s) 0 [0,1] (InstAlu op) {arity = two}
      known = [divisor, n, mkConstNode 3 0 (CBits w s 0)]
      direct = \x => foldAlu op (TInt w s) [CBits w s x, CBits w s d]
      observed = \cmp, x => direct x >>= \r => foldAlu cmp TBool [r, CBits w s 0]
      same = \e, wanted => all (\x => isJust (wanted x) && meaning (CBits w s x) e == wanted x) xs
      isZero = replacementOf (bindNode 4 TBool 0 [2,3] (InstAlu AluEq)) known
      nonZero = replacementOf (bindNode 4 TBool 0 [2,3] (InstAlu AluNe)) known
  in if maskBits w d == 0 then isNothing (replacementOf n known)
     else maybe (w == W64) (\e => same e direct) (replacementOf n known) &&
          (op /= AluURem || (maybe False (\e => same e (observed AluEq)) isZero &&
                             maybe False (\e => same e (observed AluNe)) nonZero))

constantDivisors : Width -> Bool
constantDivisors w = flip all (0 :: widthSignBit w :: widthSignBit w - 1 :: widthMod w - 1 :: divisors) $ \d =>
  let xs = if w == W8 then [0..255] else edgeInputs w d ++ randomInputs
      signed = \k => divides w Signed k AluEuclidDiv xs && divides w Signed k AluEuclidMod xs
  in divides w Unsigned d AluUDiv xs && divides w Unsigned d AluURem xs && signed d && signed (-d)

-- The scalar selector can decline a replacement for its price, so the rule's
-- recognition is checked apart from the program that comes out.
record Idiom where
  constructor MkIdiom
  graph : FnGraph
  gone  : Maybe Instruction
  args  : List (List Val)

idioms : List Idiom
idioms =
  let i64 = TInt W64 Signed
      u64 = TInt W64 Unsigned
      i32 = TInt W32 Signed
      u32 = TInt W32 Unsigned
      signs = [[mkVBits W64 Signed x] | x <- [0, 1, -1, -11, -10, -9, 9, 10, 11, -8, -16, -7, widthSignBit W64, widthSignBit W64 - 1]]
      narrow = \s => [[mkVBits W32 s x] | x <- [0, 1, 6, 7, 8, 14, 251, 252, -1, -7, -14, -8, -6, widthSignBit W32, widthSignBit W32 - 1]]
      pairs = [[mkVBits W64 Unsigned x, mkVBits W64 Unsigned y] | (x,y) <- the (List (Integer, Integer)) [(0,0), (3,10), (10,3), (-1,1), (1,-1)]]
      select3 = [map (mkVBits W64 Unsigned) [0x123456789abcdef0, 0xfedcba9876543210, 0x0f0f0f0f0f0f0f0f]]
  in [ MkIdiom (body "udiv" [u32] u32 [] [mkConstNode 1 0 (CBits W32 Unsigned 7), alu 2 u32 AluUDiv [0,1]] 2)
         (Just (InstAlu AluUDiv)) (narrow Unsigned)
     , MkIdiom (body "ediv32" [i32] i32 [] [mkConstNode 1 0 (CBits W32 Signed (-7)), alu 2 i32 AluEuclidDiv [0,1]] 2)
         (Just (InstAlu AluEuclidDiv)) (narrow Signed)
     , MkIdiom (body "emod" [i64] i64 [] [mkConstNode 1 0 (CBits W64 Signed (negate (widthSignBit W64))), alu 2 i64 AluEuclidMod [0,1]] 2)
         (Just (InstAlu AluEuclidMod)) signs
     , MkIdiom (body "ediv64" [i64] i64 [] [mkConstNode 1 0 (CBits W64 Signed (-8)), alu 2 i64 AluEuclidDiv [0,1]] 2)
         (Just (InstAlu AluEuclidDiv)) signs
     , MkIdiom (body "divisible" [u32] TBool []
         [mkConstNode 1 0 (CBits W32 Unsigned 7), alu 2 u32 AluURem [0,1], mkConstNode 3 0 (CBits W32 Unsigned 0), alu 4 TBool AluEq [2,3]] 4)
         (Just (InstAlu AluURem)) (narrow Unsigned)
     , MkIdiom (body "range" [i64] TBool []
         [mkConstNode 1 0 (CBits W64 Signed (-10)), mkConstNode 2 0 (CBits W64 Signed 10), alu 3 TBool AluSLe [1,0],
          alu 4 TBool AluSLt [0,2], mkConstNode 5 0 (CBool False), select 6 TBool 3 4 5] 6)
         (Just InstWhere) signs
     , MkIdiom (body "abs" [i64] i64 []
         [mkConstNode 1 0 (CBits W64 Signed 0), alu 2 TBool AluSLt [0,1], alu 3 i64 AluNeg [0], select 4 i64 2 3 0] 4)
         Nothing signs
     , MkIdiom (body "monus" [u64,u64] u64 []
         [alu 2 TBool AluULt [0,1], mkConstNode 3 0 (CBits W64 Unsigned 0), alu 4 u64 AluSub [0,1], select 5 u64 2 3 4] 5)
         (Just InstWhere) pairs
     , MkIdiom (body "mask" [u64,u64,u64] u64 []
         [alu 3 u64 AluAnd [0,2], alu 4 u64 AluBitNot [2], alu 5 u64 AluAnd [1,4], alu 6 u64 AluOr [3,5]] 6)
         Nothing select3 ]

holds : Idiom -> Tested String
holds i = do
  out <- checked targetAppleHost i.graph
  [answer] <- pure (concatMap (.src) (filter (\node => node.instr == InstReturn) i.graph.nodes))
    | _ => Left (Broken (i.graph.fnName ++ " returns no value"))
  Just root <- pure (find (\n => n.nodeId == answer) i.graph.nodes)
    | Nothing => Left (Broken (i.graph.fnName ++ " returns an argument"))
  expect (i.graph.fnName ++ " was not recognized") True (isJust (replacementOf root i.graph.nodes))
  expect (i.graph.fnName ++ " kept the operation") True (maybe True (\ins => count out ins == 0) i.gone)
  for_ i.args $ \xs => do
    wanted <- result i.graph xs
    returns out xs wanted
  pure ("PASS: " ++ i.graph.fnName)

export
runDivConstSuite : Tested (List String)
runDivConstSuite = do
  exact <- assertEq "constant divisors at every width, W8 exhaustively" [] (filter (not . constantDivisors) [W8, W16, W32, W64])
  map (exact ::) (traverse holds idioms)
