-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Integers in a machine word mean what they meant unbounded: the ranges the
||| rewriter promises hold for every operand near zero, and random functions
||| answer alike in the evaluator before and after `demoteSmallNats`.
module UOp.Pass.Rewrite.Search

import Control.Monad.State
import Data.Bits
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Codec
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Pass.Rewrite.Engine
import UOp.Pass.Rewrite.Rules
import UOp.Types
import UOp.Value

%default total

-- ---------------------------------------------------------------------------
-- 1. Every range against every pair of operands within it
-- ---------------------------------------------------------------------------

-- What each operation gives on plain integers, and where it is defined.
means : BigOp -> Maybe (Integer -> Integer -> Maybe Integer)
means BOAdd = Just (\x, y => Just (x + y))
means BOSub = Just (\x, y => Just (x - y))
means BOMul = Just (\x, y => Just (x * y))
means BODiv = Just (\x, y => if y == 0 then Nothing else Just (x `div` y))
means BOMod = Just (\x, y => if y == 0 then Nothing else Just (x `mod` y))
means BOAnd = Just (\x, y => Just (x .&. y))
means BOOr  = Just (\x, y => Just (x .|. y))
means BOXor = Just (\x, y => Just (x `xor` y))
means _ = Nothing

ranges : List VBounds
ranges = mapMaybe (uncurry mkBounds) [(lo, hi) | lo <- [-3 .. 4], hi <- [-3 .. 4]]

outside : (String, BigOp) -> List String
outside (name, op) = case (binSpec op, means op) of
  (Just spec, Just f) => take 1 $ do
    a <- ranges
    b <- ranges
    out <- toList (spec.xfer a b)
    x <- [a.lo .. a.hi]
    y <- [b.lo .. b.hi]
    r <- toList (f x y)
    if r < out.lo || r > out.hi
      then [name ++ " " ++ show x ++ " " ++ show y ++ " = " ++ show r ++ ", promised " ++ show out.lo ++ ".." ++ show out.hi]
      else []
  (Nothing, Nothing) => []
  _ => [name ++ " has a range or a meaning, not both"]

checkRanges : Tested String
checkRanges = assertEq "every big operation stays within its promised range" [] $ concatMap outside
  [ ("add", BOAdd), ("sub", BOSub), ("mul", BOMul), ("neg", BONeg), ("pred", BOPred), ("div", BODiv), ("mod", BOMod), ("and", BOAnd)
  , ("or", BOOr), ("xor", BOXor), ("cmp", BOCmp), ("from_int_s", BOFromIntS), ("from_int_u", BOFromIntU), ("small_word", BOSmallWord)
  , ("to_int", BOToInt), ("nat_from_big", BONatFromBig) ]

-- ---------------------------------------------------------------------------
-- 2. Random functions, before and after
-- ---------------------------------------------------------------------------

record G where
  constructor MkG
  seed : Integer
  next : Nat
  nodes : List UOpNode

Gen : Type -> Type
Gen = State G

rnd : Integer -> Gen Integer
rnd n = do
  g <- get
  let s = (g.seed * 6364136223846793005 + 1442695040888963407) `mod` 18446744073709551616
  put ({ seed := s } g)
  pure ((s `div` 8589934592) `mod` n)

pick : a -> List a -> Gen a
pick d xs = do i <- rnd (cast (length xs)); pure (fromMaybe d (head' (drop (cast i) xs)))

fresh : Gen UOpId
fresh = do g <- get; put ({ next $= S } g); pure (idAt g.next)

add : UOpNode -> Gen ()
add n = modify { nodes $= (n ::) }

i64, i32 : Ty
i64 = TInt W64 Signed
i32 = TInt W32 Signed

ext : RegionId -> Ty -> String -> List UOpId -> Gen UOpId
ext r t s xs = do u <- fresh; add (allocatedNode u t r xs (InstExtCall (RustCall s))); pure u

consts : List Integer
consts = [0, 1, 1, 1, 2, 3, 5, -1, -2, 7, 4611686018427387903, 4611686018427387904, 2305843009213693952, -4611686018427387904, 9223372036854775807]

con : RegionId -> Gen UOpId
con r = do k <- pick 1 consts; u <- fresh; add (allocatedNode u TBig r [] (InstConst (CBig k))); pure u

val : RegionId -> List UOpId -> Gen UOpId
val r vs = do
  c <- rnd 3
  if c == 0 then con r else maybe (con r) (\v => pick v vs) (head' vs)

divideBy : RegionId -> UOpId -> UOpId -> String -> Gen (List UOpId, UOpId)
divideBy r a b sym = do
  g <- fresh; add (allocatedNode g TBig r [b] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "src" 1 1)))
  u <- ext r TBig sym [a, g]
  pure ([g, u], u)

-- One random operation: its statements in order, and its value.
op : (UOpId, UOpId) -> RegionId -> List UOpId -> Gen (List UOpId, UOpId)
op (x, s) r vs = do
  k <- rnd 20
  a <- val r vs
  b <- val r vs
  let bin = \s => do u <- ext r TBig s [a, b]; pure ([u], u)
      un  = \s => do u <- ext r TBig s [a]; pure ([u], u)
  case k of
    0 => bin "idris_rt_big_add"
    1 => bin "idris_rt_big_add"
    2 => bin "idris_rt_big_sub"
    3 => bin "idris_rt_big_sub"
    4 => do c <- con r; u <- ext r TBig "idris_rt_big_mul" [a, c]; pure ([u], u)
    5 => un "idris_rt_big_neg"
    6 => un "idris_rt_big_pred"
    7 => un "idris_rt_nat_from_big"
    8 => do u <- ext r i64 "idris_rt_big_to_int" [a]; v <- ext r TBig "idris_rt_big_from_int_s" [u]; pure ([u, v], v)
    9 => do
      t <- pick i64 [TInt W64 Unsigned, TInt W8 Signed, TInt W32 Unsigned, i64]
      u <- fresh; add (allocatedNode u t r [a] (InstCast CastNumNarrow))
      v <- fresh; add (allocatedNode v TBig r [u] (InstCast CastNumWiden))
      pure ([u, v], v)
    10 => do u <- ext r TBig "idris_rt_big_from_int_s" [x]; pure ([u], u)
    11 => un "idris_rt_nat_from_big"
    12 => bin "idris_rt_big_and"
    13 => bin "idris_rt_big_or"
    14 => bin "idris_rt_big_or"
    15 => bin "idris_rt_big_xor"
    16 => divideBy r a b "idris_rt_big_div"
    17 => divideBy r a b "idris_rt_big_mod"
    18 => do n <- fresh; add (allocatedNode n i64 r [s] (InstExtCall (BuiltinCall SymStrLength)))
             u <- ext r TBig "idris_rt_big_from_int_s" [n]; pure ([n, u], u)
    _ => do
      c <- fresh; add (allocatedNode c i32 r [a, b] (InstExtCall (BuiltinCall SymBigCmp)))
      z <- fresh; add (allocatedNode z i32 r [] (InstConst (CBits W32 Signed 0)))
      l <- fresh; add (allocatedNode l TBool r [c, z] (InstAlu AluSLt))
      w <- fresh; add (allocatedNode w TBig r [l, a, b] InstWhere)
      pure ([c, w], w)

ops : Nat -> (UOpId, UOpId) -> RegionId -> List UOpId -> Gen (List UOpId, List UOpId)
ops Z _ _ vs = pure ([], vs)
ops (S k) x r vs = do
  (ss, v) <- op x r vs
  (rest, vs') <- ops k x r (v :: v :: vs)
  pure (ss ++ rest, vs')

step : RegionId -> UOpId -> List UOpId -> Gen (List UOpId, UOpId)
step r p vs = do
  k <- rnd 8
  let withK = \s => do c <- con r; u <- ext r TBig s [p, c]; pure ([u], u)
  case k of
    0 => pure ([], p)
    1 => withK "idris_rt_big_sub"
    2 => withK "idris_rt_big_sub"
    3 => withK "idris_rt_big_add"
    4 => do v <- val r vs; pure ([], v)
    _ => do u <- ext r TBig "idris_rt_big_pred" [p]; pure ([u], u)

compareAt : RegionId -> List UOpId -> UOpId -> Gen (List UOpId, UOpId, List Integer)
compareAt r vs p = do
  b <- val r vs
  sw <- rnd 2
  c <- fresh
  add (allocatedNode c i32 r (if sw == 0 then [p, b] else [b, p]) (InstExtCall (BuiltinCall SymBigCmp)))
  f <- rnd 4
  case f of
    0 => do
      z <- fresh; add (allocatedNode z i32 r [] (InstConst (CBits W32 Signed 0)))
      t <- fresh; add (allocatedNode t TBool r [c, z] (InstAlu AluSLe)); pure ([c], t, [1])
    1 => do
      z <- fresh; add (allocatedNode z i32 r [] (InstConst (CBits W32 Signed 0)))
      t <- fresh; add (allocatedNode t TBool r [c, z] (InstAlu AluEq)); pure ([c], t, [1])
    2 => pure ([c], c, [-1])
    _ => pure ([c], c, [1])

function : (loop : Bool) -> Gen FnGraph
function loop = do
  p <- fresh; q <- fresh; x <- fresh; s <- fresh
  let args = [MkBlockArg p TBig Owned, MkBlockArg q TBig Owned, MkBlockArg x i64 Owned, MkBlockArg s TStr Borrow]
      body : RegionId
      body = if loop then 1 else 0
  (entry, lp, lq) <- if not loop then pure (the (List RegionNode) [], p, q) else do
    lp <- fresh; lq <- fresh
    (s1, e1) <- start p x s; (s2, e2) <- start q x s
    j <- fresh; add (mkTermNode j 0 [e1, e2] (InstJump 1)).node
    pure ([MkRegionNode 0 Nothing RgnFnBody args [(length (s1 ++ s2), 1)] (s1 ++ s2) j], lp, lq)
  n0 <- rnd 3
  (ss0, vs0) <- ops (cast n0) (x, s) body [lp, lp, lq]
  (ssc, scr, key) <- compareAt body vs0 lp
  sw <- fresh
  flip <- rnd 2
  let (hit, other) : (RegionId, RegionId) = if flip == 0 then (2, 3) else (3, 2)
  add (mkTermNode sw body [scr] (InstSwitch (map (\k => (k, hit)) key) other)).node
  n1 <- rnd 4
  (ss1, vs1) <- ops (cast n1) (x, s) 2 vs0
  res <- val 2 vs1
  rt <- fresh; add (mkTermNode rt 2 [res] InstReturn).node
  n2 <- rnd 3
  (ss2, vs2) <- ops (cast n2) (x, s) 3 vs0
  (t1, a1) <- step 3 lp vs2
  (t2, a2) <- step 3 lq vs2
  back <- fresh
  add (if loop then (mkTermNode back 3 [a1, a2] (InstJump 1)).node else (mkTermNode back 3 [a1, a2, x, s] (InstTailCall 0 Nothing)).node)
  g <- get
  let bodyR = MkRegionNode body (if loop then Just 0 else Nothing) (if loop then RgnLoop else RgnFnBody)
                (if loop then [MkBlockArg lp TBig Owned, MkBlockArg lq TBig Owned] else args) [] (ss0 ++ ssc) sw
  pure (MkFnGraph 0 "f" TBig 0 (reverse g.nodes)
         (entry ++ [bodyR, MkRegionNode 2 (Just body) RgnSwitchArm [] [] ss1 rt, MkRegionNode 3 (Just body) RgnSwitchArm [] [] (ss2 ++ t1 ++ t2) back]))
  where
    start : UOpId -> UOpId -> UOpId -> Gen (List UOpId, UOpId)
    start p x s = do
      k <- rnd 4
      case k of
        0 => pure ([], p)
        1 => do c <- con 0; pure ([], c)
        2 => do u <- ext 0 TBig "idris_rt_big_from_int_s" [x]; pure ([u], u)
        _ => do n <- fresh; add (allocatedNode n i64 0 [s] (InstExtCall (BuiltinCall SymStrLength)))
                u <- ext 0 TBig "idris_rt_big_from_int_s" [n]; pure ([n, u], u)

data Seen = Value Integer | Crash String | Other

Show Seen where
  show (Value n) = show n
  show (Crash l) = "crash " ++ l
  show Other = "no answer"

big : (t : Ty) -> Integer -> Heap -> Either EvalStop (Value t, Heap)
big TBig n h = Right (VBig n, h)
big _ _ h = Left (StopFault FaultNoTeam h)

host : HostOracle
host (OpqExt (RustCall f)) [(TBig ** VBig a), (TBig ** VBig b)] t h = case f of
  "idris_rt_big_and" => big t (a .&. b) h
  "idris_rt_big_or"  => big t (a .|. b) h
  "idris_rt_big_xor" => big t (xor a b) h
  "idris_rt_big_div" => big t (div a b) h
  "idris_rt_big_mod" => big t (mod a b) h
  _ => Left (StopFault FaultNoTeam h)
host op vs t h = noHostOracle op vs t h

run : Nat -> FnGraph -> List Val -> Seen
run fuel g vs = case runFnWith host fuel [g] g vs emptyHeap of
  OutReturned (TBig ** VBig n) _ => Value n
  OutCrashed _ l _ => Crash (show l)
  _ => Other

-- An answer that changed. A run that ended without one says nothing.
differs : Seen -> Seen -> Bool
differs Other _ = False
differs (Value a) (Value b) = a /= b
differs (Crash a) (Crash b) = a /= b
differs _ _ = True

-- Zero, words and their edges, and one past them.
inputs : List (String, List Val)
inputs = do
  p <- the (List Integer) [0, 1, 2, 3, 6, 9, -1, -5, 4611686018427387903, 4611686018427387904, 4611686018427387905
       , 9223372036854775807, 9223372036854775808, -9223372036854775808, 18446744073709551616]
  q <- [0, 2, 4611686018427387904]
  (x, s) <- the (List (Integer, String)) [(3, "abc"), (-9223372036854775808, ""), (9223372036854775807, "abcdef")]
  pure (joinBy ", " [show p, show q, show x, show s], [(TBig ** VBig p), (TBig ** VBig q), mkVBits W64 Signed x, (TStr ** VStr (unpack s))])

-- How many functions changed, and how many of their runs ended.
record Tally where
  constructor MkTally
  changed, ended : Nat

search : List Integer -> Tally -> Tested Tally
search [] t = Right t
search (seed :: seeds) t =
  let (g, fg) = runState (MkG (seed * 7919 + 13) 0 []) (function (seed `mod` 3 == 0))
      out = demoteSmallNats (MkUIRModule (0 ::: []) (boundAt 1) [] [] [fg])
  in if out.stats == zeroSmallNatStats then search seeds t else do
    [fg'] <- pure out.outFns | _ => Left (Broken ("seed " ++ show seed ++ ": not one function"))
    let runs = [(at, before, run 600 fg' vs) | (at, vs) <- inputs, before <- [run 60 fg vs], before `differs` Other]
    case find (\(_, before, after) => before `differs` after) runs of
      Just (at, before, after) => Left (Broken ("seed " ++ show seed ++ " at " ++ at ++ ": " ++ show before
                                    ++ " became " ++ show after ++ "\n" ++ printFn fg ++ printFn fg'))
      Nothing => search seeds ({ changed $= S, ended $= (+ length runs) } t)

export
checkSmallNats : Tested (List String)
checkSmallNats = do
  ranges <- checkRanges
  t <- search [0 .. 1499] (MkTally 0 0)
  _ <- expect "the search reached functions with small numbers" False (t.ended == 0)
  Right [ranges, "PASS: " ++ show t.changed ++ " random functions answer alike with small numbers, " ++ show t.ended ++ " runs"]
