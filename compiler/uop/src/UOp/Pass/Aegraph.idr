-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Competing scalar expressions share the source graph. Only the selected
||| expression enters the lexical value table at the original definition.
module UOp.Pass.Aegraph

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Op
import public UOp.Pass.DivConst
import UOp.Typed
import UOp.Types

%default total

-- Operands have already been canonicalized by the dominating scope.
-- Operate on fixed-width bit patterns even for signed literals.
bits : (UOpId -> Maybe UOpNode) -> UOpId -> Maybe Integer
bits get u = do
  n <- get u
  InstConst (CBits w _ raw) <- pure n.instr | _ => Nothing
  Just (maskBits w raw)

binary : (UOpId -> Maybe UOpNode) -> UOpId -> Maybe (AluOp, UOpId, UOpId)
binary get u = do
  n <- get u
  (InstAlu op, [x,y]) <- pure (n.instr,n.src) | _ => Nothing
  Just (op,x,y)

unary : (UOpId -> Maybe UOpNode) -> AluOp -> UOpId -> Maybe UOpId
unary get op u = do
  n <- get u
  (InstAlu a, [x]) <- pure (n.instr,n.src) | _ => Nothing
  guard (a == op)
  Just x

exactPow2 : Width -> Integer -> Maybe Nat
exactPow2 w v = if v > 1 && v < widthMod w && bitAnd w v (v - 1) == 0
                   then Just (countTrailingZeros w v) else Nothing
invertCmp : AluOp -> PeepExpr -> PeepExpr -> Maybe PeepExpr
invertCmp AluEq  a b = Just (PBin AluNe TBool a b)
invertCmp AluNe  a b = Just (PBin AluEq TBool a b)
invertCmp AluSLt a b = Just (PBin AluSLe TBool b a)
invertCmp AluSLe a b = Just (PBin AluSLt TBool b a)
invertCmp AluULt a b = Just (PBin AluULe TBool b a)
invertCmp AluULe a b = Just (PBin AluULt TBool b a)
invertCmp _ _ _ = Nothing

data AssocRes : Type where
  ARNone : AssocRes
  ARSelf : AssocRes
  ARConst : Integer -> AssocRes
  ARBin : (op : AluOp) -> Integer -> {auto 0 two : aluArity op = 2} -> AssocRes

combineAssoc : Width -> AluOp -> AluOp -> Integer -> Integer -> AssocRes
combineAssoc w op1 op2 c1 c2 = case (op1, op2) of
  (AluAdd, AluAdd) => let c = bitAdd w c1 c2 in if c == 0 then ARSelf else ARBin AluAdd c
  (AluAdd, AluSub) => let c = bitSub w c2 c1 in if c == 0 then ARSelf else ARBin AluAdd c
  (AluSub, AluAdd) => let c = bitSub w c1 c2 in if c == 0 then ARSelf else ARBin AluAdd c
  (AluSub, AluSub) => let c = bitAdd w c1 c2 in if c == 0 then ARSelf else ARBin AluSub c
  (AluXor, AluXor) => let c = bitXor w c1 c2 in if c == 0 then ARSelf else ARBin AluXor c
  (AluMul, AluMul) => let c = bitMul w c1 c2 in if c == 0 then ARConst 0 else if c == 1 then ARSelf else ARBin AluMul c
  (AluAnd, AluAnd) => let c = bitAnd w c1 c2 in if c == 0 then ARConst 0 else ARBin AluAnd c
  (AluOr,  AluOr)  => let c = bitOr w c1 c2 in if c == widthMod w - 1 then ARConst c else ARBin AluOr c
  (AluOr,  AluAnd) => if bitOr w c1 c2 == widthMod w - 1 then ARBin AluOr c2 else ARNone
  (AluAnd, AluOr)  => let m = bitAnd w c1 c2 in if m == c2 then ARConst c2 else if m == 0 then ARBin AluAnd c2 else ARNone
  _ => ARNone


multiply : Width -> Signedness -> UOpId -> Integer -> PeepExpr
multiply w s x raw =
  let t = TInt w s
      u = maskBits w raw
      v = PVar x
      shift = \k => let amount = pBits w s (cast k)
                    in if s == Signed then PBin AluShlS t v amount else PBin AluShlU t v amount
  in if u == 0 then pBits w s 0 else if u == 1 then v
     else if u == 2 then PBin AluAdd t v v
     else if u == widthMod w - 1 then PUnary AluNeg t v
     else case exactPow2 w u of
       Just k => shift k
       Nothing => case exactPow2 w (u - 1) of
         Just k => PBin AluAdd t (shift k) v
         Nothing => case exactPow2 w (u + 1) of
           Just k => PBin AluSub t (shift k) v
           Nothing => PBin AluMul t v (pBits w s u)

associate : (UOpId -> Maybe UOpNode) -> Width -> Signedness -> AluOp -> UOpId -> UOpId -> Maybe PeepExpr
associate get w s op x y = do
  (inner, base, k) <- binary get x
  a <- bits get k
  case (op,inner,binary get y) of
    (AluAdd,AluMul,Just (AluMul, other, h)) => do
      guard (base == other)
      b <- bits get h
      Just (multiply w s base (bitAdd w a b))
    _ => do
      b <- bits get y
      case combineAssoc w op inner a b of
        ARNone => Nothing
        ARSelf => Just (PVar base)
        ARConst c => Just (pBits w s c)
        ARBin AluMul c => Just (multiply w s base c)
        ARBin o c {two} => Just (PBin o (TInt w s) (PVar base) (pBits w s c) {two})

cancel : (UOpId -> Maybe UOpNode) -> AluOp -> UOpId -> UOpId -> Maybe PeepExpr
cancel get op x y = do
  (inner,a,b) <- binary get x
  let other = if a == y then Just b else if b == y then Just a else Nothing
  case (op,inner) of
    (AluAdd,AluSub) => guard (b == y) $> PVar a
    (AluSub,AluAdd) => PVar <$> other
    (AluXor,AluXor) => PVar <$> other
    (AluAnd,AluOr) => PVar y <$ other
    (AluOr,AluAnd) => PVar y <$ other
    _ => Nothing

algebra : (UOpId -> Maybe UOpNode) -> UOpNode -> Maybe PeepExpr
algebra get n = case (n.instr,n.src,n.ty) of
  (InstAlu AluNot,[u],TBool) => do
    (op,a,b) <- binary get u
    invertCmp op (PVar a) (PVar b)
  (InstAlu op,[x,y],TInt w s) =>
    let neg = unary get AluNeg
        deMorgan = \dual => do
          a <- unary get AluBitNot x
          b <- unary get AluBitNot y
          Just (PUnary AluBitNot n.ty (dual (PVar a) (PVar b)))
    in cancel get op x y <|> (if op == AluSub then Nothing else cancel get op y x) <|>
       associate get w s op x y <|> case op of
         AluAdd => if neg x == Just y || neg y == Just x then Just (pBits w s 0) else Nothing
         AluSub => map (PBin AluAdd n.ty (PVar x) . PVar) (neg y)
         AluMul => multiply w s x <$> bits get y
         AluAnd => deMorgan (PBin AluOr n.ty)
         AluOr => deMorgan (PBin AluAnd n.ty)
         AluXor => guard (bits get y == Just (widthMod w - 1)) $> PUnary AluBitNot n.ty (PVar x)
         _ => Nothing
  (InstWhere,[c,t,f],TInt w s) => do
    (cmp,x,k) <- binary get c
    guard (cmp == AluNe || cmp == AluEq)
    key <- bits get k
    a <- bits get t
    b <- bits get f
    guard ((a == 1 && b == 0 && ((cmp == AluNe && key == 0) || (cmp == AluEq && key == 1))) ||
           (a == 0 && b == 1 && ((cmp == AluEq && key == 0) || (cmp == AluNe && key == 1))))
    (op,_,m) <- binary get x
    Just node <- pure (get x) | _ => Nothing
    TInt v sign <- pure node.ty | _ => Nothing
    val <- bits get m
    guard ((op == AluAnd && val == 1) || (op == AluShrU && val == cast (minus (widthBits v) 1)))
    Just $ if w == v && s == sign then PVar x
           else if v == w then PCast CastBitcast (TInt w s) (PVar x)
           else if widthBits v < widthBits w then PCast CastZExt (TInt w s) (PVar x)
           else PCast CastTrunc (TInt w s) (PVar x)
  _ => Nothing

-- Score only work strictly inside the cut. Values produced by other
-- statements and shared operands cost nothing to reuse.
price : Bool -> Instruction -> Nat
price _ (InstConst _) = 0
price _ InstWhere = 2
price hasFma (InstAlu op) = case op of
  AluFma => if hasFma then 3 else 10
  AluMul => 3
  AluXor => 2
  _ => if aluRequiresNonZero op then 18 else 1
price _ _ = 1

weighOp : Bool -> AluOp -> Ty -> List Ty -> Nat -> Maybe (Ty, Nat)
weighOp hasFma op t ts c = do
  guard (not (aluRequiresNonZero op) && aluTypesOk op ts t)
  Just (t,c + price hasFma (InstAlu op))

weigh : Bool -> (UOpId -> Maybe Ty) -> PeepExpr -> Maybe (Ty,Nat)
weigh _ ty (PVar u) = map (\t => (t,0)) (ty u)
weigh _ _ (PConst cv) = let t = constTy cv in guard (not (isManagedTy t)) $> (t,0)
weigh hasFma ty (PCast op t e) = do
  (a,c) <- weigh hasFma ty e
  guard (not (isManagedTy t || isManagedTy a) && castTypesOk op a t)
  Just (t,S c)
weigh hasFma ty (PUnary op t x) = do
  (a,c) <- weigh hasFma ty x
  weighOp hasFma op t [a] c
weigh hasFma ty (PBin op t x y) = do
  (a,c) <- weigh hasFma ty x
  (b,d) <- weigh hasFma ty y
  weighOp hasFma op t [a,b] (c+d)

export
selectScalar : Bool -> (UOpId -> Maybe Ty) -> (UOpId -> Maybe UOpNode) ->
               (UOpId -> UOpId) -> UOpNode -> UOpNode -> Maybe PeepExpr
selectScalar hasFma ty get resolve orig n =
  if not (floatingRecipe n) then Nothing else
  case (algebra get n, tryPeepNodeWith get resolve get orig n) of
    (Nothing,Nothing) => Nothing
    (a,b) => snd (foldl choose (budget, Nothing) [a,b])
  where
    budget : Nat
    budget = foldl (\c,u => case get u of
      Just v => if floatingRecipe v then c + price hasFma v.instr else c
      Nothing => c) (price hasFma n.instr) (nub n.src)

    choose : (Nat, Maybe PeepExpr) -> Maybe PeepExpr -> (Nat, Maybe PeepExpr)
    choose best Nothing = best
    choose best (Just e) = case weigh hasFma ty e of
      Just (t,c) => if t == n.ty && c < fst best then (c,Just e) else best
      Nothing => best
