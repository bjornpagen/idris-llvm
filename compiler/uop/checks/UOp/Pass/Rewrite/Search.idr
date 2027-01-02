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
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Pass.Rewrite.Engine
import UOp.Pass.Rewrite.Rules
import UOp.Run
import UOp.Types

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
  , ("or", BOOr), ("xor", BOXor), ("cmp", BOCmp), ("from_int_s", BOFromIntS), ("from_int_u", BOFromIntU)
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
  k <- rnd 21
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
    19 => do u <- ext r TBig "idris_rt_small_word" [x]; pure ([u], u)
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

data Seen = Value Integer | Crash CrashCause Loc | Other | Exhausted

Eq Seen where
  Value a == Value b = a == b
  Crash c a == Crash d b = c == d && a == b
  Other == Other = True
  Exhausted == Exhausted = True
  _ == _ = False

Show Seen where
  show (Value n) = show n
  show (Crash c l) = show c ++ " at " ++ show l
  show Other = "no answer"
  show Exhausted = "out of fuel"

answered : Seen -> Bool
answered x = x /= Other && x /= Exhausted

seen : Nat -> FnGraph -> List Val -> Seen
seen fuel g vs = case run fuel [g] g vs of
  Right (Scalar (CBig n)) => Value n
  Left (Crashed c l) => Crash c l
  Left OutOfFuel => Exhausted
  _ => Other

-- Zero, words and their edges, and one past them.
inputs : List (String, List Val)
inputs = do
  p <- the (List Integer) [0, 1, 2, 3, 6, 9, -1, -5, 4611686018427387903, 4611686018427387904, 4611686018427387905
       , 9223372036854775807, 9223372036854775808, -9223372036854775808, 18446744073709551616]
  q <- [0, 2, 4611686018427387904]
  (x, s) <- the (List (Integer, String)) [(3, "abc"), (-9223372036854775808, ""), (9223372036854775807, "abcdef")]
  pure (joinBy ", " [show p, show q, show x, show s], map Scalar [CBig p, CBig q, CBits W64 Signed x, CStr s])

-- How many functions changed, and how many of their runs ended.
record Tally where
  constructor MkTally
  changed, ended, unanswered, exhausted : Nat

search : List Integer -> Tally -> Tested Tally
search [] t = Right t
search (seed :: seeds) t =
  let (g, fg) = runState (MkG (seed * 7919 + 13) 0 []) (function (seed `mod` 3 == 0))
      out = demoteSmallNats (MkUIRModule (0 ::: []) (boundAt 1) [] [] [fg])
  in if out.stats == zeroSmallNatStats then search seeds t else do
    [fg'] <- pure out.outFns | _ => Left (Broken ("seed " ++ show seed ++ ": not one function"))
    let baseline = [(at, vs, seen 60 fg vs) | (at, vs) <- inputs]
        unsupported = length (filter (\(_,_,x) => x == Other) baseline)
        runs = [(at, before, seen 600 fg' vs) | (at, vs, before) <- baseline, answered before]
    case find (\(_, before, after) => before /= after) runs of
      Just (at, before, after) => Left (Broken ("seed " ++ show seed ++ " at " ++ at ++ ": " ++ show before
                                    ++ " became " ++ show after ++ "\n" ++ printFn fg ++ printFn fg'))
      Nothing => search seeds ({ changed $= S, ended $= (+ length runs)
                               , unanswered $= (+ unsupported)
                               , exhausted $= (+ minus (length inputs) (length runs + unsupported)) } t)

-- The two back edges can disagree about the stride and about saturation.
-- The logical and physical checks fail independently and have distinct blame.
paired : Bool -> Bool -> (Integer, Integer) -> Bool -> Bool -> Gen FnGraph
paired swapped reverseExit (stride, alternate) subtract mutable = do
  i <- fresh; left <- fresh; n <- fresh; buf <- fresh; sum <- fresh; sndBuf <- fresh
  let args = [MkBlockArg i TBig Owned, MkBlockArg left TBig Owned, MkBlockArg n TBig Owned,
              MkBlockArg buf (if mutable then TIORef i64 else TIOArray i64) Borrow,
              MkBlockArg sum TBig Owned, MkBlockArg sndBuf (TIOArray i64) Borrow]
      nat = \k => do u <- fresh; add (allocatedNode u TBig 0 [] (InstConst (CBig k))); pure u
      stmt : RegionId -> Ty -> (xs : List UOpId) -> (op : Instruction) -> {auto 0 fits : Fits op xs} -> Gen UOpId
      stmt r t xs op = do u <- fresh; add (allocatedNode u t r xs op); pure u
      cmp = InstExtCall (BuiltinCall SymBigCmp)
  zero <- nat 0; one <- nat 1; delta <- nat stride; step2 <- nat alternate
  step1 <- ext 0 TBig "idris_rt_nat_from_big" [delta]
  countdown <- stmt 0 i32 (if reverseExit then [zero,left] else [left,zero]) cmp
  gate <- fresh
  add (mkTermNode gate 0 [countdown] (InstSwitch [(if reverseExit then -1 else 1,2)] 1)).node
  done <- fresh; add (mkTermNode done 1 [sum] InstReturn).node
  logical <- stmt 2 i32 (if swapped then [n,i] else [i,n]) cmp
  branch <- fresh
  add (mkTermNode branch 2 [logical] (InstSwitch [(if swapped then 1 else -1,3)] 4)).node
  fail <- fresh; add (mkTermNode fail 4 [] (InstCrash CrashPremiseFalse (MkLoc "read" 1 1))).node
  ix <- stmt 3 i64 [i] (InstCast CastNumNarrow)
  len <- stmt 3 i64 [buf] InstLoad
  valid <- stmt 3 i64 [ix,len] (InstGuard GuardInBounds CrashIndexOutOfBounds (MkLoc "read" 2 1))
  x <- if mutable then pure valid else stmt 3 i64 [buf,valid] InstLoad
  upper <- stmt 3 i64 [sndBuf] InstLoad
  at2 <- stmt 3 i64 [ix,upper] (InstGuard GuardInBounds CrashIndexOutOfBounds (MkLoc "read" 3 1))
  y <- stmt 3 i64 [sndBuf,at2] InstLoad
  v <- stmt 3 i64 [x,y] (InstAlu AluSub)
  item <- ext 3 TBig "idris_rt_big_from_int_s" [v]
  acc <- ext 3 TBig "idris_rt_big_add" [sum,item]
  last <- stmt 3 i32 [left,one] cmp
  pick <- fresh; add (mkTermNode pick 3 [last] (InstSwitch [(0,5)] 6)).node
  let arm = \r, parent, ss, tr => MkRegionNode r (Just parent) RgnSwitchArm [] [] ss tr
      edge = \r, delta, sub => do
        next <- ext r TBig "idris_rt_big_add" (if swapped then [delta,i] else [i,delta])
        rest <- if sub then ext r TBig "idris_rt_big_sub" [left,one] else ext r TBig "idris_rt_big_pred" [left]
        back <- fresh
        add (mkTermNode back r [next,rest,n,buf,acc,sndBuf] (InstTailCall 0 Nothing)).node
        pure (arm r 3 [next,rest] back)
  a <- edge 5 step1 False
  b <- edge 6 step2 subtract
  g <- get
  pure (MkFnGraph 0 "walk" TBig 0 (reverse g.nodes)
        [MkRegionNode 0 Nothing RgnFnBody args [] [step1,countdown] gate, arm 1 0 [] done,
         arm 2 0 [logical] branch,
         arm 3 2 ([ix,len,valid] ++ (if mutable then [] else [x]) ++ [upper,at2,y,v,item,acc,last]) pick,
         arm 4 2 [] fail, a,b])

-- Stop at the first loop entry in a second evaluation. A call back to
-- the original function finishes this probe so a later entry never counts.
entersLoop : FnGraph -> List Val -> Bool
entersLoop g vs =
  let entry = MkLoc "entry" 1 1
      stop : UOpNode -> Loc -> UOpNode
      stop n loc = (mkTermNode n.nodeId n.home [] (InstCrash CrashPremiseFalse loc)).node
      watch : UOpNode -> UOpNode
      watch n = case n.instr of
        InstJump r => if maybe False (\rn => rn.kind == RgnLoop) (lookupRegion r g.regions)
                        then stop n entry else n
        InstTailCall _ _ => stop n (MkLoc "tail" 1 1)
        _ => n
  in seen 100 ({ nodes $= map watch } g) vs == Crash CrashPremiseFalse entry

data Route = WordPath | SlowPath | Unchanged

checkPairs : Tested String
checkPairs = do
  let shapes = [paired swap rev d sub False | swap <- [True,False], rev <- [True,False],
                d <- [(1,1),(1,2),(1,0),(1,-1),(2,2),(3,3),(4611686018427387903,4611686018427387903)],
                sub <- [False,True]]
  let guarded = \d,b => do
        let (_, g) = runState (MkG 0 0 []) (paired False False d False b)
            out = demoteSmallNats (MkUIRModule (0 ::: []) (boundAt 1) [] [] [g])
        [h] <- pure out.outFns | _ => Left (Broken "missing variable bound loop")
        _ <- expect "a countdown produced a word loop" True (any (\r => r.kind == RgnLoop) h.regions)
        Right (length (filter (\n => n.op == OpGuard) h.nodes))
  _ <- expect "the allocation extents need checks only in the fallback" 2 !(guarded (1,1) False)
  _ <- expect "a mutable bound needs a check on both paths" 3 !(guarded (1,1) True)
  _ <- expect "a common positive stride preserves both bounds" 2 !(guarded (2,2) False)
  _ <- expect "different strides keep both checks on each path" 4 !(guarded (1,2) False)
  counts <- traverse compareRuns shapes
  let evaluated = concat counts
      hits = filter (answered . snd) evaluated
      exhausted = minus (length evaluated) (length hits)
      successful = mapMaybe (\(path,result) => case result of Value _ => Just path; _ => Nothing) hits
      fast = countFast successful
      slow = countSlow successful
      paths = map fst hits
  _ <- expect "returning examples entered and bypassed the word path" True (fast > 0 && slow > 0)
  -- Zero stride and a huge countdown can make the same in-bounds
  -- access indefinitely within the evaluator's finite budget.
  _ <- expect "only the non-advancing long walks exhaust fuel" 32 exhausted
  Right ("PASS: paired index and countdown, " ++ show (countFast paths) ++ " loop entries, " ++
         show (countSlow paths) ++ " fallbacks, " ++ show (length (filter unversioned paths)) ++
         " unversioned, " ++ show (minus (length hits) (length successful)) ++ " matching traps, " ++
         show exhausted ++ " out of fuel")
  where
    countFast : List Route -> Nat
    countFast = length . filter (\case WordPath => True; _ => False)
    countSlow : List Route -> Nat
    countSlow = length . filter (\case SlowPath => True; _ => False)
    unversioned : Route -> Bool
    unversioned Unchanged = True
    unversioned _ = False
    samples : List (List Val)
    samples = do
      (i,left,n) <- the (List (Integer,Integer,Integer))
        [(0,0,0),(0,1,1),(0,3,3),(1,2,3),(1,3,2),(2,1,3),(3,1,3),(-1,1,2),
         (0,2,4611686018427387903),(0,2,4611686018427387904),(0,2,9223372036854775808),
         (0,2,4),(1,1,4),(0,4611686018427387903,4611686018427387903),
         (4611686018427387903,1,4611686018427387903),(4611686018427387904,0,0),
         (9223372036854775807,1,9223372036854775808)]
      (size, other) <- the (List (Nat, Nat)) [(0,3),(1,1),(3,0),(3,1),(3,3),(4,4)]
      pure [Scalar (CBig i),Scalar (CBig left),Scalar (CBig n),
            Slots (take size (map (CBits W64 Signed) [3,7,11,17])), Scalar (CBig 0),
            Slots (take other (map (CBits W64 Signed) [2,6,9,13]))]
    compareRuns : Gen FnGraph -> Tested (List (Route,Seen))
    compareRuns make = do
      let (_, g) = runState (MkG 0 0 []) make
          out = demoteSmallNats (MkUIRModule (0 ::: []) (boundAt 1) [] [] [g])
      [h] <- pure out.outFns | _ => Left (Broken "missing paired loop")
      let versioned = any (\r => r.kind == RgnLoop) h.regions
      traverse (\vs => do
        let want = seen 100 g vs
        _ <- expect "paired evaluator supports every operation" False (want == Other)
        _ <- expect "paired loop result and blame" want (seen 600 h vs)
        let path = if not versioned then Unchanged else if entersLoop h vs then WordPath else SlowPath
        Right (path,want)) samples

export
checkSmallNats : Tested (List String)
checkSmallNats = do
  _ <- expect "folded immediates keep 63 signed bits" [] [x | x <- (-4611686018427387905) :: consts,
    v <- toList (foldRuntimeExtCallWithTy "idris_rt_small_word" TBig [CBits W64 Signed x]), v /= CBig (toSigned W64 (2 * x) `div` 2)]
  ranges <- checkRanges
  pairs <- checkPairs
  t <- search [0 .. 1499] (MkTally 0 0 0 0)
  _ <- expect "the search reached functions with small numbers" False (t.ended == 0)
  Right [ranges, pairs, "PASS: " ++ show t.changed ++ " random functions answer alike with small numbers, " ++ show t.ended
         ++ " runs, " ++ show t.unanswered ++ " unsupported, " ++ show t.exhausted ++ " out of fuel"]
