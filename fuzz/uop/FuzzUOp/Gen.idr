-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Generated programs share the compiler's instruction and region allocator.
module FuzzUOp.Gen

import Control.Monad.State
import Data.Bits
import Data.Either
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import Test.Search
import UOp.Arena
import UOp.Bits
import UOp.Emit.Metal
import UOp.Emit.PTX
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Module
import UOp.Op
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.TargetProofs
import UOp.Typed
import UOp.Pass.FrameCycles
import UOp.Types
import FuzzUOp.Model

%default total

pickFromVect : {n : Nat} -> Vect (S n) a -> Gen a
pickFromVect xs = map (flip index xs) (genFin (S n))

pickFromList : a -> List a -> Gen a
pickFromList def [] = pure def
pickFromList _ (x :: xs) = pickFromVect (x :: fromList xs)

-- One byte per choice keeps shrinking independent of the magnitude of a word.
word : Nat -> Gen Integer
word Z = pure 0
word (S n) = do
  b <- pickRange (mkRange 0 255)
  pure (cast b + 256 * !(word n))

corners : Width -> Signedness -> List Integer
corners W8 Signed = [-1,-2,-7,15,-16,63,-64,127,-128,-127]
corners W8 Unsigned = [8,15,16,64,127,128,254,255]
corners W16 Signed = [-1,-2,-3,-8,127,-128,256,-256,32767,-32768,-32767]
corners W16 Unsigned = [8,10,255,256,32767,32768,65534,65535]
corners W32 Signed = [-1,-2,-3,-7,16,-16,1000,-1000,2147483647,-2147483648,-2147483647]
corners W32 Unsigned = [5,8,10,16,255,65535,2147483647,2147483648,4294967294,4294967295]
corners W64 Signed = [-1,-2,-3,-7,16,-16,42,-42,127,128,-128,255,256,-256,1000,-1000,
                       -2147483648,2147483647,-9223372036854775808,9223372036854775807,
                       -9223372036854775807,9223372036854775806]
corners W64 Unsigned = [4,8,15,16,31,32,63,64,127,128,255,256,65535,65536,4294967295,
                         4294967296,9223372036854775808,18446744073709551615]

corner : Width -> Signedness -> Gen Integer
corner w s = genFreq
  [(3, pickFromList 0 ([0,1,2,3,7] ++ corners w s)),
   (if w == W64 then 2 else 1, map (interpBits w s) (word (div (widthBits w) 8)))]

seed : Gen Integer
seed = corner W64 Signed

width : Gen Width
width = pickFromVect [W8, W16, W32, W64]

divisor : Width -> Signedness -> Gen (Integer, DivCorner)
divisor w s = do
  let extra = case s of
        Signed => [-1,-2,-4,-8,-3,-5,-7,-10,-13,negate (widthSignBit w)]
        Unsigned => [16,11,14,widthMod w - 1]
  d <- pickFromList 1 ([1,2,4,8,3,5,7,9,13,6,10,12] ++ extra)
  let tag = if d == negate (widthSignBit w) then DCIntMin else
            if d == -1 then DCNegOne else
            if d < 0 then if elem d (the (List Integer) [-2,-4,-8]) then DCNegPow2 else
                          if mod d 2 == 0 then DCNegEvenNonPow2 else DCNegOdd else
            if elem d (the (List Integer) [1,2,4,8,16]) then DCPosPow2 else
            if mod d 2 == 0 then DCPosEvenNonPow2 else DCPosOdd
  pure (d,tag)

-- Keep duplicate definitions until the pass under test gets a chance to
-- rewrite them. Only demanded recipes may float outside the statement spine.
record Draft where
  constructor MkDraft
  nextNode : Bound Definitions
  nextRgn : Bound Regions
  nodesRev : List UOpNode
  rgnsRev : List RegionNode

blank : Draft
blank = MkDraft emptyBound emptyBound [] []

Build : Type -> Type
Build = State Draft

node : RegionId -> Ty -> (xs : List UOpId) -> (i : Instruction) ->
       {auto 0 arity : Fits i xs} -> Build UOpId
node r t xs i {arity} = state $ \s => let (u,end) = allot s.nextNode in
  ({ nextNode := end, nodesRev $= (allocatedNode u t r xs i {arity} ::) } s, u)

argument : (Ty, OwnershipMode) -> Build BlockArg
argument (t,m) = state $ \s => let (u,end) = allot s.nextNode in
  ({ nextNode := end } s, MkBlockArg u t m)

region : {0 n : Nat} -> Maybe RegionId -> RegionKind -> Vect n (Ty, OwnershipMode) ->
         (RegionId -> Vect n UOpId -> Build UOpId) -> Build RegionId
region parent kind specs body = do
  r <- state $ \s => let (r,end) = allot s.nextRgn in ({ nextRgn := end } s, r)
  ps <- traverse argument specs
  end <- body r (map (.argId) ps)
  modify $ \s =>
    let stmts = reverse [u.nodeId | u <- s.nodesRev, u.home == r, u.nodeId /= end, not (floatingRecipe u)]
        labels = [(Z,k.rgnId) | k <- s.rgnsRev, k.parent == Just r, k.kind == RgnJoin]
    in { rgnsRev := MkRegionNode r parent kind (toList ps) labels stmts end :: s.rgnsRev } s
  pure r

fn : {0 n : Nat} -> FnId -> String -> Ty -> Vect n (Ty, OwnershipMode) -> (Vect n UOpId -> Build UOpId) -> FnGraph
fn fid name t ps body =
  let (s,r) = runState blank (region Nothing RgnFnBody ps (const body))
  in MkFnGraph fid name t r (reverse s.nodesRev) (reverse s.rgnsRev)

arm : RegionId -> (RegionId -> Build UOpId) -> Build RegionId
arm p body = region (Just p) RgnSwitchArm [] (\r,_ => body r)

ret : RegionId -> UOpId -> Build UOpId
ret r u = node r TUnit [u] InstReturn

branch : RegionId -> UOpId -> RegionId -> RegionId -> Build UOpId
branch r c yes no = node r TUnit [c] (InstSwitch [(1,yes)] no)

lit : RegionId -> ConstVal -> Build UOpId
lit r c = node r (constTy c) [] (InstConst c)

num : RegionId -> Integer -> Build UOpId
num r x = lit r (CBits W64 Signed (maskBits W64 x))

alu : RegionId -> Ty -> (op : AluOp) -> (xs : List UOpId) ->
      {auto 0 ok : aluArity op = length xs} -> Build UOpId
alu r t op xs {ok} = node r t xs (InstAlu op) {arity = ok}

int : RegionId -> (op : AluOp) -> UOpId -> UOpId -> {auto 0 ok : aluArity op = 2} -> Build UOpId
int r op x y {ok} = alu r i64Ty op [x,y] {ok}

choose : RegionId -> Ty -> UOpId -> UOpId -> UOpId -> Build UOpId
choose r t c x y = node r t [c,x,y] InstWhere

convert : Ty -> CastOp -> UOpId -> Build UOpId
convert t op u = node rootId t [u] (InstCast op)

narrow : Width -> Signedness -> UOpId -> Build UOpId
narrow W64 Signed = pure
narrow W64 Unsigned = convert u64Ty CastBitcast
narrow w s = convert (TInt w s) CastTrunc

wide : Width -> Signedness -> UOpId -> Build UOpId
wide W64 Signed = pure
wide W64 Unsigned = convert i64Ty CastBitcast
wide _ Signed = convert i64Ty CastSExt
wide _ Unsigned = convert i64Ty CastZExt

asInt : UOpId -> Build UOpId
asInt c = choose rootId i64Ty c !(num rootId 1) !(num rootId 0)

opPair : UOpId -> UOpId -> Gen (Build UOpId)
opPair x y = pickFromVect
  [int rootId AluAdd x y, int rootId AluSub x y, int rootId AluMul x y, int rootId AluAnd x y,
   int rootId AluOr x y, int rootId AluXor x y, int rootId AluMin x y, int rootId AluMax x y]

algebra : UOpId -> UOpId -> UOpId -> Gen (Build UOpId)
algebra x y z = do
  let r = rootId
  case !(genFin 8) of
    FZ => do
      c <- seed
      pure $ do
        k <- num r c
        a <- int r AluAdd x k
        b <- int r AluAdd x k
        int r AluXor !(int r AluSub a k) b
    FS FZ => pure $ do
      a <- int r AluMul x !(num r 2)
      b <- int r AluMul a !(num r 4)
      c <- int r AluMul x !(num r 3)
      d <- int r AluMul x !(num r 5)
      int r AluSub b !(int r AluAdd c d)
    FS (FS FZ) => pure $ do
      a <- int r AluAnd !(alu r i64Ty AluBitNot [x]) !(alu r i64Ty AluBitNot [y])
      b <- int r AluAnd x !(int r AluOr x y)
      c <- alu r i64Ty AluNeg [!(alu r i64Ty AluNeg [y])]
      int r AluAdd !(int r AluAdd a b) c
    FS (FS (FS FZ)) => pure $ do
      c <- alu r TBool AluSLt [x,y]
      a <- choose r i64Ty c x y
      b <- choose r i64Ty !(alu r TBool AluNot [c]) x y
      int r AluAdd a b
    FS (FS (FS (FS FZ))) => pure $ do
      c <- alu r TBool AluSLt [x,!(num r 0)]
      choose r i64Ty c !(alu r i64Ty AluNeg [x]) x
    FS (FS (FS (FS (FS FZ)))) => pure $ do
      u <- narrow W64 Unsigned x
      v <- narrow W64 Unsigned y
      c <- alu r TBool AluULt [u,v]
      d <- choose r u64Ty c !(lit r (CBits W64 Unsigned 0)) !(alu r u64Ty AluSub [u,v])
      a <- int r AluAnd x z
      b <- int r AluAnd y !(alu r i64Ty AluBitNot [z])
      int r AluXor !(wide W64 Unsigned d) !(int r AluOr a b)
    FS (FS (FS (FS (FS (FS FZ))))) => do
      let m = widthSignBit W64
      lo <- pickFromVect [0,-10,5,-128,100,-m,1-m,m-2,m-1]
      hi <- pickFromVect [10,0,255,1000,-5,-m,1-m,m-2,m-1]
      l <- genBool
      h <- genBool
      pure $ do
        a <- num r lo
        b <- num r hi
        c <- if l then alu r TBool AluSLt [a,x] else alu r TBool AluSLe [a,x]
        d <- if h then alu r TBool AluSLt [x,b] else alu r TBool AluSLe [x,b]
        bounded <- choose r TBool c d !(lit r (CBool False))
        bit <- alu r u8Ty AluAnd [!(narrow W8 Unsigned y),!(lit r (CBits W8 Unsigned 1))]
        set <- alu r TBool AluNe [bit,!(lit r (CBits W8 Unsigned 0))]
        int r AluAdd !(asInt bounded) !(asInt set)
    FS (FS (FS (FS (FS (FS (FS FZ)))))) => pure $ do
      u <- narrow W8 Unsigned x
      b <- convert u32Ty CastZExt u
      c <- wide W8 Unsigned !(narrow W8 Unsigned b)
      f <- alu r TF64 AluFNeg [!(convert TF64 CastBitcast y)]
      int r AluXor c !(convert i64Ty CastBitcast f)

division : UOpId -> UOpId -> Gen (List DivCorner, Build UOpId)
division x y = do
  w <- width
  s <- pickFromVect [Signed,Unsigned]
  (d,k) <- divisor w s
  let r = rootId
      t = TInt w s
      den = lit r (CBits w s (maskBits w d))
  case s of
    Signed => do
      test <- genBool
      dv <- corner w Signed
      rem <- genBool
      let tags = if test && dv == negate (widthSignBit w) then [k,DCIntMin] else [k]
      pure (tags, do
        u <- narrow w Signed x
        v <- if test then choose r t !(alu r TBool AluSLt [x,y]) !(lit r (CBits w Signed (maskBits w dv))) u else pure u
        divisorId <- den
        q <- if rem then alu r t AluEuclidMod [v,divisorId] else alu r t AluEuclidDiv [v,divisorId]
        wide w Signed q)
    Unsigned => do
      which <- genFin 3
      eq <- genBool
      pure ([k], do
        u <- narrow w Unsigned x
        v <- den
        case which of
          FZ => wide w Unsigned !(alu r t AluUDiv [u,v])
          FS FZ => wide w Unsigned !(alu r t AluURem [u,v])
          FS (FS FZ) => do
            rem <- alu r t AluURem [u,v]
            zero <- lit r (CBits w Unsigned 0)
            asInt !(if eq then alu r TBool AluEq [rem,zero] else alu r TBool AluNe [rem,zero]))

bitOps : UOpId -> UOpId -> UOpId -> Gen (Build UOpId)
bitOps x y z = do
  w <- width
  s <- pickFromVect [Signed,Unsigned]
  let r = rootId
      t = TInt w s
      a = narrow w s x
      b = narrow w s y
      out = wide w s
  case !(genFin 9) of
    FZ => do
      imm <- genFreq [(2,pickFromVect [0x00,0xFF,0xCA,0x96,0xE8,0xAC,0xF0,0xCC,0xAA,0x1E,0x78,0xB8]),
                      (1,map cast (word 1))]
      pure (do out !(alu r t (AluLop3 imm) [!a,!b,!(narrow w s z)]))
    FS FZ => do
      p <- genFreq [(2,pickFromVect [0x3210,0x7654,0x0123,0x4567,0x9810,0xBA32,0xFFFF,0,0x5410,0x89AB]),
                    (1,word 2)]
      pure $ do
        u <- narrow W32 s x
        v <- narrow W32 s y
        sel <- lit r (CBits W32 s p)
        wide W32 s !(alu r (TInt W32 s) AluPrmt [u,v,sel])
    FS (FS FZ) => pure (do out !(alu r t AluMulHi [!a,!b]))
    FS (FS (FS FZ)) => pure (do out !(alu r t AluPopcnt [!a]))
    FS (FS (FS (FS FZ))) => pure $ do
      u <- a
      out !(alu r t AluAdd [!(alu r t AluClz [u]),!(alu r t AluCtz [u])])
    FS (FS (FS (FS (FS FZ)))) => pure (do out !(alu r t AluBswap [!a]))
    FS (FS (FS (FS (FS (FS FZ))))) => pure (do out !(alu r t AluRotl [!a,!b]))
    FS (FS (FS (FS (FS (FS (FS FZ)))))) => do
      k <- pickFromVect [-64,-63,-7,-1,0,1,5,31,63,64,128,-9223372036854775808]
      left <- genBool
      pure $ do
        v <- num r k
        if left then int r AluShlS x v else int r AluShrS x v
    FS (FS (FS (FS (FS (FS (FS (FS FZ))))))) => do
      k <- pickFromVect [0,1,3,7,31,63,64,100,18446744073709551615]
      left <- genBool
      pure $ do
        u <- narrow W64 Unsigned x
        v <- lit r (CBits W64 Unsigned k)
        wide W64 Unsigned !(if left then alu r u64Ty AluShlU [u,v] else alu r u64Ty AluShrU [u,v])

borrowInt : (Ty,OwnershipMode)
borrowInt = (i64Ty,Borrow)

-- Generated choices carry their own typed operands. Keep every result live
-- in the checksum, even if no subsequent step chooses it again.
genScalarWorkFn : Swarm SwarmKnob -> Nat -> Gen (FnGraph, List DivCorner, Bool)
genScalarWorkFn sw count = withSpan (CustomSpan "scalar-work") $ do
  let (s,args) = runState blank (traverse argument (the (Vect 3 _) [borrowInt,borrowInt,borrowInt]))
      [x,y,z] = map (.argId) args
  (done,end,ds,bits) <- steps count s x [y,z] [] False
  let g = MkFnGraph 1 "scalar_work" i64Ty rootId (reverse done.nodesRev)
            [MkRegionNode rootId Nothing RgnFnBody (toList args) [] [] end]
  pure (g,ds,bits)
  where
    weight : SwarmKnob -> Nat
    weight = weightNat . weightOf sw

    step : UOpId -> UOpId -> UOpId -> Gen (List DivCorner, Bool, Build UOpId)
    step x y z = do
      k <- weigh [S (weight KArithCancel), S (2 * weight KDivConst), S (2 * weight KHwBitOps),1]
      case k of
        FZ => pure ([],False,!(algebra x y z))
        FS FZ => do (ds,op) <- division x y; pure (ds,False,op)
        FS (FS FZ) => pure ([],True,!(bitOps x y z))
        FS (FS (FS FZ)) => pure ([],False,!(opPair x y))

    steps : Nat -> Draft -> UOpId -> List UOpId -> List DivCorner -> Bool ->
            Gen (Draft, UOpId, List DivCorner, Bool)
    steps Z st x xs ds bits =
      let (done,end) = runState st (foldlM (\a,b => int rootId AluXor a b) x xs >>= ret rootId)
      in pure (done,end,ds,bits)
    steps (S k) st x xs ds bits = do
      let next = pickFromVect (x :: fromList xs)
      (more,used,action) <- withSpan ElementSpan (do step !next !next !next)
      let (st',u) = runState st action
      steps k st' u (x :: xs) (more ++ ds) (used || bits)

genZoneGuardFn : Gen FnGraph
genZoneGuardFn = withSpan (CustomSpan "zone-guard") $ do
  byte <- word 1
  lim <- pickFromVect [4,8,16,32]
  pure $ fn 2 "zone_checked" i64Ty [borrowInt,borrowInt] $ \[x,i] => do
    let r = rootId
    zero <- num r 0
    eq <- alu r TBool AluEq [x,zero]
    yes <- arm r (\p => do ret p !(num p byte))
    no <- arm r $ \p => do
      nz <- node p i64Ty [x] (InstGuard GuardNonZero CrashDivisionByZero locFuzz)
      u <- lit p (CBits W8 Unsigned byte)
      z <- node p i64Ty [u] (InstCast CastZExt)
      checked <- node p i64Ty [z] (InstGuard GuardFitsByte CrashExitStatusOutOfRange locFuzz)
      top <- num p lim
      low <- alu p TBool AluSLe [zero,i]
      high <- alu p TBool AluSLt [i,top]
      valid <- choose p TBool low high !(lit p (CBool False))
      hit <- arm p $ \q => do
        index <- node q i64Ty [i,top] (InstGuard GuardInBounds CrashIndexOutOfBounds locFuzz)
        ret q !(int q AluAdd nz index)
      miss <- arm p (\q => do ret q !(int q AluAdd nz checked))
      branch p valid hit miss
    branch r eq yes no

genFpFn : Gen FnGraph
genFpFn = withSpan (CustomSpan "fp-fma") $ do
  right <- genBool
  fused <- genBool
  let arg = (TF64,Borrow)
  pure $ fn 0 "fp_fma_test" TF64 [arg,arg,arg] $ \[x,y,c] => do
    let r = rootId
    m <- alu r TF64 AluFMul [x,y]
    a <- if right then alu r TF64 AluFAdd [c,m] else alu r TF64 AluFAdd [m,c]
    if fused then ret r !(alu r TF64 AluFAdd [!(alu r TF64 AluFma [x,y,c]),a]) else ret r a

-- Calls in these hand-written templates have fixed slots. Optional function
-- groups are omitted together with every caller that could name them.
call : RegionId -> FnId -> Ty -> List UOpId -> Build UOpId
call r f ty args = node r ty args (InstCall f)

con : RegionId -> Nat -> Nat -> List UOpId -> Build UOpId
con r s k xs = node r (TSum s) xs (InstCon s k FreshCell)

field : RegionId -> Ty -> UOpId -> Nat -> Nat -> Nat -> Build UOpId
field r t x s k i = node r t [x] (InstField s k i)

box : RegionId -> UOpId -> Build UOpId
box r x = con r 2 0 [x]

unbox : RegionId -> UOpId -> Build UOpId
unbox r x = field r i64Ty x 2 0 0

genAdtReuseFns : Bool -> Bool -> Gen (List FnGraph)
genAdtReuseFns useStatic useWhere = withSpan (CustomSpan "adt-reuse") $ do
  cross <- genBool
  replace <- genBool
  shared <- genBool
  op <- genFin 3
  let r = rootId
      transform = fn 3 "transform_opt" optTy [(optTy,Owned),borrowInt] $ \[o,d] => do
        tag <- node r u32Ty [o] InstTag
        nil <- arm r (\a => do ret a !(lit a (CAtom 5 0)))
        some <- arm r $ \a => do
          x <- field a i64Ty o 5 1 0
          b <- field a boxTy o 5 1 1
          v <- case op of
            FZ => int a AluAdd x d
            FS FZ => int a AluXor x d
            FS (FS FZ) => int a AluSub x d
          b' <- if replace then box a !(int a AluAdd !(unbox a b) d) else pure b
          ret a !(con a 5 (if cross then 2 else 1) [v,b'])
        other <- arm r $ \a => do
          x <- field a i64Ty o 5 2 0
          b <- field a boxTy o 5 2 1
          v <- int a AluAdd x !(unbox a b)
          ret a !(con a 5 1 [v,b])
        node r TUnit [tag] (InstSwitch [(0,nil),(1,some)] other)
      readOpt = fn 4 "read_opt" i64Ty [(optTy,Owned)] $ \[o] => do
        tag <- node r u32Ty [o] InstTag
        nil <- arm r (\a => do ret a !(num a 0))
        let readSome = \k => arm r $ \a => do
              x <- field a i64Ty o 5 k 0
              v <- unbox a !(field a boxTy o 5 k 1)
              ret a !(if k == 1 then int a AluAdd x v else int a AluXor x v)
        node r TUnit [tag] (InstSwitch [(0,nil),(1,!(readSome 1))] !(readSome 2))
      readBox = fn 5 "read_box_rec" i64Ty [borrowInt,(boxTy,Borrow)] $ \[n,b] => do
        stop <- alu r TBool AluSLe [n,!(num r 0)]
        base <- arm r (\a => do ret a !(unbox a b))
        rec <- arm r $ \a => do
          one <- num a 1
          x <- call a 5 i64Ty [!(int a AluSub n one),b]
          ret a !(int a AluAdd x one)
        branch r stop base rec
      driver = fn 6 "adt_driver" i64Ty [borrowInt,borrowInt] $ \[x,y] => do
        let observe = \p,b => do
              times <- int p AluAnd y !(num p 1)
              value <- call p 5 i64Ty [times,b]
              ret p !(int p AluAdd value x)
        if useStatic then do
          j <- region (Just r) RgnJoin [(listTy,Owned)] $ \p,[xs] => do
            ret p !(int p AluAdd x !(call p 25 i64Ty [xs]))
          let send = \k => arm r $ \p => do
                nil <- lit p (CAtom 1 0)
                xs <- foldlM (\xs,i => do con p 1 1 [!(num p i),xs]) nil [k .. k + 7]
                node p TUnit [xs] (InstJump j)
          branch r !(int r AluAnd x !(num r 1)) !(send 42) !(send 99)
         else if useWhere then do
          c <- alu r TBool AluSLt [x,!(num r 1)]
          observe r !(choose r boxTy c !(box r x) !(box r y))
         else do
          original <- con r 5 1 [x,!(box r y)]
          next <- call r 3 optTy [original,y]
          v <- call r 4 i64Ty [next]
          if shared then ret r !(int r AluAdd v !(call r 4 i64Ty [original])) else ret r v
      -- A box would be passed as its field, and a short list unrolled. The
      -- walk over a long constant list leaves cells to promote.
      readList = fn 25 "read_list_rec" i64Ty [(listTy,Borrow)] $ \[xs] => do
        tag <- node r u32Ty [xs] InstTag
        nil <- arm r (\p => do ret p !(num p 0))
        cons <- arm r $ \p => do
          v <- call p 25 i64Ty [!(field p listTy xs 1 1 1)]
          ret p !(int p AluXor !(int p AluMul v !(num p 3)) !(field p i64Ty xs 1 1 0))
        branch r tag cons nil
  pure ([transform,readOpt,readBox,driver] ++ (if useStatic then [readList] else []))

genClosureFn : Gen FnGraph
genClosureFn = withSpan (CustomSpan "closures") $ do
  op1 <- genFin 3
  op2 <- genFin 3
  k <- pickFromVect [1,3,7,13,-5]
  heap <- genBool
  twice <- genBool
  let r = rootId
      arg = (i64Ty,Owned)
      clos = TClosure 0
  pure $ fn 7 "clos_work" i64Ty [(TBool,Borrow),borrowInt,borrowInt,borrowInt] $ \[flag,a,b,x] => do
    j <- region (Just r) RgnJoin [(clos,Owned)] $ \p,[f] => do
      u <- node p i64Ty [f,x] InstApply
      v <- if twice then int p AluAdd u !(node p i64Ty [f,a] InstApply) else pure u
      ret p !(int p AluAdd v !(num p k))
    yes <- arm r $ \p => do
      body <- region (Just p) RgnLambda [arg] $ \q,[u] => do
        d <- num q k
        case op1 of
          FZ => ret q !(int q AluAdd u d)
          FS FZ => ret q !(int q AluSub u d)
          FS (FS FZ) => ret q !(int q AluXor u d)
      node p TUnit [!(node p clos [] (InstLambda 0 body))] (InstJump j)
    no <- arm r $ \p => do
      cap <- if heap then box p a else pure a
      body <- region (Just p) RgnLambda [arg,(if heap then boxTy else i64Ty,Owned),arg] $ \q,[u,c,d] => do
        x <- if heap then unbox q c else pure c
        v <- case op2 of
          FZ => int q AluMul u x
          FS FZ => int q AluAdd u x
          FS (FS FZ) => int q AluXor u x
        ret q !(int q AluAdd v d)
      node p TUnit [!(node p clos [cap,b] (InstLambda 0 body))] (InstJump j)
    branch r flag yes no

genTrmcLoopFns : Gen (List FnGraph, Integer)
genTrmcLoopFns = withSpan (CustomSpan "trmc-loops") $ do
  len <- pickFromVect [2,3,4,5,6]
  delta <- pickFromVect [1,3,5,-2,7]
  add <- genBool
  filter <- genBool
  let r = rootId
      build = fn 8 "build_list" listTy [borrowInt,(listTy,Owned)] $ \[n,xs] => do
        stop <- alu r TBool AluSLe [n,!(num r 0)]
        base <- arm r (\p => ret p xs)
        step <- arm r $ \p => do
          n' <- int p AluSub n !(num p 1)
          cons <- con p 1 1 [n,xs]
          node p TUnit [n',cons] (InstTailCall 8)
        branch r stop base step
      walk = fn 9 "map_list" listTy [(listTy,Borrow)] $ \[xs] => do
        tag <- node r u32Ty [xs] InstTag
        nil <- arm r (\p => do ret p !(lit p (CAtom 1 0)))
        cons <- arm r $ \p => do
          x <- field p i64Ty xs 1 1 0
          tail <- field p listTy xs 1 1 1
          y <- int p AluAdd x !(num p delta)
          let keep = \q => do
                rest <- call q 9 listTy [tail]
                ret q !(con q 1 1 [y,rest])
          if filter then do
            bit <- int p AluAnd x !(num p 1)
            skip <- arm p (\q => node q TUnit [tail] (InstTailCall 9))
            branch p bit !(arm p keep) skip
           else keep p
        branch r tag cons nil
      fold = fn 10 "fold_list" i64Ty [(listTy,Owned)] $ \[xs] => do
        tag <- node r u32Ty [xs] InstTag
        nil <- arm r (\p => do ret p !(num p 0))
        cons <- arm r $ \p => do
          x <- field p i64Ty xs 1 1 0
          tail <- field p listTy xs 1 1 1
          v <- call p 10 i64Ty [tail]
          ret p !(if add then int p AluAdd x v else int p AluXor x v)
        branch r tag cons nil
  pure ([build,walk,fold],len)

genTreeAndMutualFns : Gen (List FnGraph)
genTreeAndMutualFns = withSpan (CustomSpan "tree-trmc-mutual") $ do
  delta <- pickFromVect [1,3,-2,7]
  let r = rootId
      walk = fn 11 "tree_map" treeTy [(treeTy,Owned),borrowInt] $ \[tree,d] => do
        tag <- node r u32Ty [tree] InstTag
        leaf <- arm r $ \p => do
          x <- field p i64Ty tree 3 0 0
          ret p !(con p 3 0 [!(int p AluAdd x d)])
        fork <- arm r $ \p => do
          l <- field p treeTy tree 3 1 0
          b <- field p boxTy tree 3 1 1
          h <- field p treeTy tree 3 1 2
          left <- call p 11 treeTy [l,d]
          right <- call p 11 treeTy [h,d]
          ret p !(con p 3 1 [left,b,right])
        branch r tag fork leaf
      totalTree = fn 12 "tree_sum" i64Ty [(treeTy,Owned)] $ \[tree] => do
        tag <- node r u32Ty [tree] InstTag
        leaf <- arm r (\p => do ret p !(field p i64Ty tree 3 0 0))
        fork <- arm r $ \p => do
          l <- field p treeTy tree 3 1 0
          b <- field p boxTy tree 3 1 1
          h <- field p treeTy tree 3 1 2
          left <- call p 12 i64Ty [l]
          right <- call p 12 i64Ty [h]
          ret p !(int p AluAdd !(int p AluAdd left !(unbox p b)) right)
        branch r tag fork leaf
      driver = fn 13 "tree_driver" i64Ty [borrowInt] $ \[x] => do
        depth <- int r AluAnd x !(num r 3)
        tree <- call r 26 treeTy [!(int r AluAdd depth !(num r 1)),x]
        mapped <- call r 11 treeTy [tree,!(num r delta)]
        ret r !(call r 12 i64Ty [mapped])
      mutualStep = \f,name,other,value => fn f name i64Ty [borrowInt] $ \[n] => do
        stop <- alu r TBool AluSLe [n,!(num r 0)]
        base <- arm r (\p => do ret p !(num p value))
        step <- arm r (\p => do node p TUnit [!(int p AluSub n !(num p 1))] (InstTailCall other))
        branch r stop base step
      -- The compiler evaluates a tree of known shape, so build one it cannot see.
      make = fn 26 "tree_make" treeTy [borrowInt,borrowInt] $ \[n,x] => do
        stop <- alu r TBool AluSLe [n,!(num r 0)]
        leaf <- arm r (\p => do ret p !(con p 3 0 [x]))
        fork <- arm r $ \p => do
          n' <- int p AluSub n !(num p 1)
          left <- call p 26 treeTy [n',x]
          right <- call p 26 treeTy [n',!(int p AluAdd x n)]
          ret p !(con p 3 1 [left,!(box p n),right])
        branch r stop leaf fork
  pure [make,walk,totalTree,driver,mutualStep 14 "mut_even" 15 1,mutualStep 15 "mut_odd" 14 0]

genFrameCycleFn : Gen (List FnGraph,Integer,Integer)
genFrameCycleFn = withSpan (CustomSpan "frame-cycle") $ do
  input <- pickFromVect [3,4,5,6]
  add <- genBool
  bump <- pickFromVect [0,1,2]
  -- The hardware stack takes the first activations. Only a deeper call
  -- reaches the frame stack, so search on both sides of that bound.
  depth <- map (+ minus nativeFastBudget 2) (pickNatRange 0 10)
  let r = rootId
      fib = fn 16 "rec_fib" i64Ty [borrowInt] $ \[n] => do
        stop <- alu r TBool AluSLe [n,!(num r 1)]
        base <- arm r (\p => do ret p !(int p AluAdd n !(num p bump)))
        next <- arm r $ \p => do
          x <- call p 16 i64Ty [!(int p AluSub n !(num p 1))]
          y <- call p 16 i64Ty [!(int p AluSub n !(num p 2))]
          ret p !(if add then int p AluAdd x y else int p AluXor x y)
        branch r stop base next
      deep = fn 27 "rec_deep" i64Ty [borrowInt] $ \[n] => do
        stop <- alu r TBool AluSLe [n,!(num r 0)]
        base <- arm r (\p => do ret p !(num p bump))
        next <- arm r $ \p => do
          x <- call p 27 i64Ty [!(int p AluSub n !(num p 1))]
          ret p !(int p AluXor !(int p AluMul x !(num p 3)) n)
        branch r stop base next
  pure ([fib,deep],input,cast depth)

genArrayFuseFn : Bool -> Gen FnGraph
genArrayFuseFn view = withSpan (CustomSpan "array-fuse") $ do
  extent <- pickFromVect [0,1,2,3,4,5,6]
  scale <- pickFromVect [2,3,5,-1]
  bias <- pickFromVect [1,7,10,-3]
  op <- pickFromVect [AcAdd,AcMin,AcMax,AcXor,AcOr]
  let r = rootId
      array = TArray 1 i64Ty
  pure $ fn 17 "array_fuse_work" i64Ty [borrowInt] $ \[x] => do
    k <- num r extent
    zero <- num r 0
    producer <- region (Just r) RgnArrayBody [borrowInt] $ \p,[i] => do
      scaled <- int p AluMul i !(num p scale)
      ret p !(int p AluAdd scaled x)
    a <- node r array [k] (InstArrayBuild 1 producer)
    consumer <- region (Just r) RgnArrayBody [borrowInt] $ \p,[i] => do
      v <- node p i64Ty [a,i] InstArrayIndex
      ret p !(int p AluAdd v !(num p bias))
    b <- node r array [k] (InstArrayBuild 1 consumer)
    src <- if view then node r array [b,zero,k,!(num r 1)] (InstArrayView 1) else pure b
    body <- region (Just r) RgnReduceBody [borrowInt] $ \p,[i] => do
      ret p !(node p i64Ty [src,i] InstArrayIndex)
    red <- node r i64Ty [k,zero] (InstReduce (MkScalarStep op i64Ty ReduceInt) fpContractStrict body)
    if extent == 0 then ret r red else do
      first <- node r i64Ty [src,zero] InstArrayIndex
      last <- node r i64Ty [src,!(num r (extent-1))] InstArrayIndex
      ret r !(int r AluXor !(int r AluAdd first last) red)

genMutableMemBarrierFn : Gen FnGraph
genMutableMemBarrierFn = withSpan (CustomSpan "mutable-barrier") $ do
  delta <- pickFromVect [3,7,-5,11]
  let r = rootId
      owned = [(i64Ty,Owned)]
  pure $ fn 18 "mut_barrier_work" i64Ty [borrowInt,borrowInt] $ \[x,y] => do
    arr <- node r (TLArray 1 i64Ty) [!(num r 2)] (InstAlloc AllocHeapObject)
    zero <- num r 0
    one <- num r 1
    _ <- node r TUnit [arr,zero,x] InstStore
    l1 <- node r i64Ty [arr,zero] InstLoad
    l2 <- node r i64Ty [arr,zero] InstLoad
    _ <- node r TUnit [arr,zero,y] InstStore
    after <- node r i64Ty [arr,zero] InstLoad
    _ <- node r TUnit [arr,one,y] InstStore
    old <- node r i64Ty [arr,one,x] (InstExchange ScopeThread CacheDefault)
    update <- region (Just r) RgnUpdateBody owned $ \p,vs => do
      ret p !(int p AluAdd (head vs) !(num p delta))
    _ <- node r TUnit [arr,one] (InstArrayUpdate update)
    changed <- node r i64Ty [arr,one] InstLoad
    memo <- region (Just r) RgnMemo owned (\p,vs => ret p (head vs))
    cell <- node r (TMemo i64Ty) [after] (InstMemoDelay False memo)
    forced <- node r i64Ty [cell] (InstMemoForce locFuzz)
    sum <- int r AluAdd !(int r AluAdd l1 l2) forced
    ret r !(int r AluAdd !(int r AluXor sum old) changed)

genSoAUnboxFn : Gen FnGraph
genSoAUnboxFn = withSpan (CustomSpan "soa-unbox") $ do
  extent <- pickFromVect [2,3,4,5]
  scale <- pickFromVect [2,3,5]
  bias <- pickFromVect [7,11,-3]
  let r = rootId
  pure $ fn 19 "soa_unbox_work" i64Ty [borrowInt] $ \[x] => do
    size <- num r extent
    build <- region (Just r) RgnArrayBody [borrowInt] $ \p,[i] => do
      a <- int p AluAdd !(int p AluMul i !(num p scale)) x
      b <- int p AluAdd i !(num p bias)
      ret p !(con p 4 0 [a,b])
    arr <- node r (TArray 1 pairTy) [size] (InstArrayBuild 1 build)
    let readPair = \i => do
          pair <- node r pairTy [arr,!(num r i)] InstArrayIndex
          int r AluAdd !(field r i64Ty pair 4 0 0) !(field r i64Ty pair 4 0 1)
    ret r !(int r AluXor !(readPair 0) !(readPair (extent-1)))

builtin : RegionId -> BuiltinSym -> Ty -> List UOpId -> Build UOpId
builtin r sym t xs = node r t xs (InstExtCall (BuiltinCall sym))

genStrWriterFns : Gen (List FnGraph)
genStrWriterFns = withSpan (CustomSpan "str-writer") $ do
  reps <- pickFromVect [0,1,2,3,4]
  tok <- pickFromVect ["a","xy","012"]
  first <- pickFromVect ["","Z"]
  prepend <- genBool
  let r = rootId
      rep = fn 20 "rep_tail" TStr [borrowInt,(TStr,Borrow),(TStr,Owned)] $ \[n,s,acc] => do
        stop <- alu r TBool AluSLe [n,!(num r 0)]
        base <- arm r (\p => ret p acc)
        step <- arm r $ \p => do
          cat <- builtin p SymStrConcat TStr (if prepend then [s,acc] else [acc,s])
          n' <- int p AluSub n !(num p 1)
          node p TUnit [n',s,cat] (InstTailCall 20)
        branch r stop base step
      wrap = fn 21 "wrap_rec" TStr [borrowInt] $ \[n] => do
        stop <- alu r TBool AluSLe [n,!(num r 0)]
        base <- arm r (\p => do ret p !(lit p (CStr "*")))
        step <- arm r $ \p => do
          nested <- call p 21 TStr [!(int p AluSub n !(num p 1))]
          ret p !(builtin p SymStrConcat TStr [!(lit p (CStr "(")),nested,!(lit p (CStr ")"))])
        branch r stop base step
      driver = fn 22 "str_driver" i64Ty [] $ \[] => do
        n <- num r reps
        a <- call r 20 TStr [n,!(lit r (CStr tok)),!(lit r (CStr first))]
        b <- call r 21 TStr [n]
        len <- int r AluAdd !(builtin r SymStrLength i64Ty [a]) !(builtin r SymStrLength i64Ty [b])
        cmp <- convert i64Ty CastSExt !(builtin r SymStrCmp i32Ty [a,b])
        ret r !(int r AluXor len cmp)
  pure [rep,wrap,driver]

genPureCafFns : Gen (List FnGraph)
genPureCafFns = withSpan (CustomSpan "pure-caf") $ do
  value <- pickFromVect [17,21,42,-9]
  let r = rootId
      work = fn 23 "caf_work" i64Ty [borrowInt] $ \[x] => do
        v <- int r AluMul x !(num r 3)
        ret r !(int r AluAdd v !(num r 7))
      caf = fn 24 "pure_caf" i64Ty [] $ \[] => do
        ret r !(call r 23 i64Ty [!(num r value)])
  pure [work,caf]

-- A kernel returns nothing, so its caller owns the rows and prints what the
-- launch left in them. The evaluator knows no narrower float than a double.
-- One, minus two and a half, a tenth and two to the 53rd make sums that notice
-- another order or rounding. The second store reads back across the fence.
genKernel : Gen UIRModule
genKernel = withSpan (CustomSpan "kernel") $ do
  rows <- pickNatRange 1 3
  inner <- pickNatRange 1 4
  floats <- genBool
  mode <- pickFromVect [ShflXor,ShflDown,ShflUp,ShflIdx,ShflBroadcast]
  fence <- pickFromVect [FenceThread,FenceDevice,FenceSystem]
  let cell : Gen Integer
      cell = pickFromVect $ if floats
          then [0x3FF0000000000000,0xC004000000000000,0x3FB999999999999A,0x4340000000000000]
          else [1,-3,7,0x7FFFFFFFFFFFFFFF]
  xs <- traverse (const cell) [1..rows * inner]
  ws <- traverse (const cell) [1..inner]
  let r = rootId
      reducer = if floats then MkScalarStep AcAdd TF64 ReduceFAdd else MkScalarStep AcAdd i64Ty ReduceInt
      t = reducer.stateTy
      row = TLArray 1 t
      word = \bits => if floats then lit r (CF64 (cast bits)) else num r bits
      times = \p,x,y => if floats then alu p t AluFMul [x,y] else alu p t AluMul [x,y]
      plus = \p,x,y => if floats then alu p t AluFAdd [x,y] else alu p t AluAdd [x,y]
      filled : List Integer -> Build UOpId
      filled = \vs => do
        a <- node r row [!(num r (cast (List.length vs)))] (InstAlloc AllocHeapObject)
        a <$ for_ (zip [0..List.length vs] vs) (\(i,v) => node r TUnit [a,!(num r (cast i)),!(word v)] InstStore)
      kernel = fn 1 "kernel" TUnit [(row,Borrow),(row,Borrow),(row,Unique),(u32Ty,Borrow)] $ \[x,w,y,lane] => do
        zero <- word 0
        launch <- region (Just r) RgnRangeBody [borrowInt] $ \p,[i] => do
          term <- region (Just p) RgnReduceBody [borrowInt] $ \q,[k] => do
            a <- node q t [x,!(int q AluAdd !(int q AluMul i !(num q (cast inner))) k)] InstLoad
            ret q !(times q a !(node q t [w,k] InstLoad))
          sum <- node p t [!(num p (cast inner)),zero] (InstReduce reducer fpContractStrict term)
          _ <- node p TUnit [y,i,!(node p t [sum,lane] (InstShuffle mode))] InstStore
          _ <- node p TUnit [] (InstSync fence)
          _ <- node p TUnit [y,i,!(plus p !(node p t [y,i] InstLoad) sum)] InstStore
          ret p !(lit p CUnit)
        _ <- node r TUnit [!(num r (cast rows))] (InstRange AxisGlobal launch)
        ret r !(lit r CUnit)
      caller = fn 0 "idris_main" TUnit [] $ \[] => do
        y <- filled (List.replicate rows 0)
        _ <- call r 1 TUnit [!(filled xs),!(filled ws),y,!(lit r (CBits W32 Unsigned 1))]
        for_ [0..pred rows] $ \i => do
          left <- node r t [y,!(num r (cast i))] InstLoad
          _ <- builtin r SymIoPutS TUnit [!(if floats then convert i64Ty CastBitcast left else pure left)]
          builtin r SymIoPutChar TUnit [!(lit r (CChar '\n'))]
        ret r !(lit r CUnit)
  pure (MkUIRModule 0 (spanning (.fnId) emptyBound [caller,kernel]) [] [] [caller,kernel])

-- Matrix selection is a property of a verified product on its own profile.
-- Replaying that proof on a different profile or weakening the arithmetic
-- grant must fail before an emitter sees the graph.
genDevice : Gen (GpuProfileId, KernelSource, UIRModule)
genDevice = withSpan (CustomSpan "device-plan") $ do
  p <- pickFromVect (fromList allGpuProfiles)
  layout <- pickFromVect [RhsNormal,RhsTransposed]
  m <- pickFromVect [64,65,129]
  let fp = MkFpContract True True False False False
  pure (p,denseProduct "probe" (FixedRows m) 64 32 PrecF16F32 layout fp 0,!genKernel)

public export
ConstructedPlanIssuer : Type
ConstructedPlanIssuer = (o : KernelOrder) -> (c : KernelConstruction) -> ConstructedKernel c ->
  Either String (AuthorizedKernel o c)

fixedMatrixReq : (p : GpuProfileId) -> KernelSource -> Either String (PlanRequest p)
fixedMatrixReq p k = do
  Just (Right (d, _, _, _)) <- pure (productClaim k) | _ => Left "missing matrix descriptor"
  let tile = case p of
        ProfMetal _ => MkContractionSchedule 64 64 32 2 2 128 1 False False 0 1 False False 0 1 1 TileSimdgroupMma 0
        ProfPtx PtxSm86 => MkContractionSchedule 64 64 32 2 2 128 1 True True 0 2 True False 0 1 1 TileAmpereMma 0
        ProfPtx (PtxBlackwell _) => MkContractionSchedule 128 64 16 2 2 128 1 True True 0 1 False False 64 1 1 TileBlackwellTcgen05 0
  Right (ReqMatrixFixed (withExactSharedBytes p d tile))

export
checkDevicePlan : ConstructedPlanIssuer -> (GpuProfileId, KernelSource, UIRModule) -> Either String ()
checkDevicePlan issue (p,k,_) = do
  Right (c ** (Refl, Right ck)) <- pure (splitKernelSource k)
    | Left _ => Left "device plan requires a constructed kernel"
    | Right (_ ** (_, Left e)) => Left (show e)
  let fp = MkFpContract True True False False False
  req <- fixedMatrixReq p k
  let order = Grid p req fp
  Element src (boundS, permit) <- issue order c ck
  Element vk issued <- mapFst show (verifySource order (constructKernel c) src boundS permit)
  let other = if p == ProfPtx PtxSm86 then ProfMetal MetalM2 else ProfPtx PtxSm86
  when (gpuProfileTarget p == gpuProfileTarget other) (Left "wrong profile aliased")
  Element spec _ <- mapFst show (planGpuKernel p req vk fp (snd issued))
  unless spec.usesTensorMma (Left "tensor product was not selected")
  let strictOrder = Grid p req fpContractStrict
  Element sSrc (sBound, sPermit) <- issue strictOrder c ck
  Element sVk sIssued <- mapFst show (verifySource strictOrder (constructKernel c) sSrc sBound sPermit)
  Left (PlanLegalityError ErrFpContractRequired) <- pure (planGpuKernel p req sVk fpContractStrict (snd sIssued))
    | _ => Left "strict grant admitted matrix contraction"
  bound <- mapFst show (bindLaunch spec [])
  Element img _ <- mapFst show (authorizeLaunch bound)
  case p of
    ProfMetal _ => mapFst show (ignoreResult (emitMetal [img]))
    ProfPtx tier => mapFst show (ignoreResult (emitPTX tier [img]))
  where
    ignoreResult : Either e a -> Either e ()
    ignoreResult = map (const ())

public export
record GenProbes where
  constructor MkGenProbes
  probeArrayView : Bool
  probeStaticCell : Bool
  probeWhereHeap : Bool

public export
coreProbes : GenProbes
coreProbes = MkGenProbes False False False

-- Select entire groups. A root call and its callees are enabled by the
-- same decision, including every member of a recursive component.
entryGraph : Integer -> Integer -> Integer -> Bool -> Integer -> (Integer,Integer) -> List FnGraph -> FnGraph
entryGraph a b c flag len (fibN,depth) fs = fn 0 "idris_main" TUnit [] $ \[] => do
  let r = rootId
  x <- num r a
  y <- num r b
  z <- num r c
  acc <- call r 1 i64Ty [x,y,z]
  let add = \f,args => do call r f i64Ty args
      actions : List (FnId, Build UOpId)
      actions =
        [(2,do add 2 [x,!(num r 2)]), (6,add 6 [x,y]),
         (7,do add 7 [!(lit r (CBool flag)),x,y,z]),
         (8, do
           list <- call r 8 listTy [!(num r len),!(lit r (CAtom 1 0))]
           mapped <- call r 9 listTy [list]
           int r AluAdd !(add 10 [mapped]) !(add 10 [list])),
         (13,do int r AluAdd !(add 13 [x]) !(add 14 [!(num r 5)])),
         (16,do add 16 [!(num r fibN)]),(27,do add 27 [!(num r depth)]),
         (17,add 17 [x]),(18,add 18 [x,y]),(19,add 19 [y]),(22,add 22 []),
         (24,do int r AluAdd !(add 24 []) !(add 24 []))]
  final <- foldlM (\v,action => do int r AluAdd v !action) acc
                  [action | (f,action) <- actions, any (\g => g.fnId == f) fs]
  _ <- builtin r SymIoPutS TUnit [final]
  _ <- builtin r SymIoPutChar TUnit [!(lit r (CChar '\n'))]
  ret r !(lit r CUnit)

boost : (SwarmKnob -> Bool) -> Swarm SwarmKnob -> Swarm SwarmKnob
boost wanted sw = MkSwarm (map (\i => let k = fromFin i in if wanted k then Always else weightOf sw k) (allFins 12))

want : Pending PipeFeat -> SwarmKnob -> Bool
want p KArithCancel = p.names HitAegraphElim
want p KDivConst = p.names HitDivConstNeg || p.names HitDivConstPow2 || p.names HitDivConstOdd || p.names HitDivConstIntMin
want p KHwBitOps = p.names HitHwBitOps
want p KFpFma = p.names HitFpStrictFma
want p KAdtReuse = p.names HitReusePair || p.names HitDropSpec
want p KClosures = p.names HitDefuncLambda
want p KTrmcLoops = p.names HitTrmcLoop || p.names HitSelfOrAccumLoop
want p KFrameCycles = p.names HitFrameCycle
want p KArrayFuse = p.names HitArrayFuse
want p KSoAUnbox = p.names HitSoAUnbox
want p KZoneGuards = p.names HitZoneGuardElim
want p KDevicePlan = p.names HitDevicePlan

wantNative : Pending NativeFeat -> SwarmKnob -> Bool
wantNative p KDivConst = p.names NFDivConstScalar
wantNative p KHwBitOps = p.names NFHwBitOps
wantNative p KAdtReuse = p.names NFAdtReuseDrop
wantNative p KClosures = p.names NFClosureDefunc
wantNative p KTrmcLoops = p.names NFTrmcAndLoops
wantNative p KFrameCycles = p.names NFFrameCycle
wantNative p KArrayFuse = p.names NFArrayFuseRange
wantNative p KSoAUnbox = p.names NFSoAUnbox
wantNative _ _ = False

optional : Bool -> Gen a -> Gen (Maybe a)
optional True g = map Just g
optional False _ = pure Nothing

-- The native differential uses four real compilation units. Give it both
-- recursive shapes even when the random swarm leaves out all other groups.
program : Bool -> GenProbes -> Swarm SwarmKnob -> Gen (FuzzProgram,List NativeFeat)
program native probes sw = do
  a <- seed
  b <- seed
  c <- seed
  flag <- genBool
  steps <- if native then pickNatRange 4 8 else pickNatRange 3 10
  (scalar,divs,bits) <- genScalarWorkFn sw steps
  zone <- swarmKeep sw KZoneGuards
  adt <- if probes.probeStaticCell || probes.probeWhereHeap then pure True else swarmKeep sw KAdtReuse
  closure <- swarmKeep sw KClosures
  trmc <- if native then pure True else swarmKeep sw KTrmcLoops
  tree <- if native then pure True else if trmc then genBool else pure False
  frame <- if native then pure True else swarmKeep sw KFrameCycles
  array <- if probes.probeArrayView then pure True else swarmKeep sw KArrayFuse
  mutable <- if array then genBool else pure False
  soa <- swarmKeep sw KSoAUnbox
  strings <- genBool
  caf <- genBool
  guards <- optional zone genZoneGuardFn
  opts <- if adt then genAdtReuseFns probes.probeStaticCell probes.probeWhereHeap else pure []
  clos <- optional closure genClosureFn
  (loops,len) <- if trmc then genTrmcLoopFns else pure ([],0)
  trees <- if tree then genTreeAndMutualFns else pure []
  fib <- optional frame genFrameCycleFn
  fuse <- optional array (genArrayFuseFn probes.probeArrayView)
  barrier <- optional mutable genMutableMemBarrierFn
  pairs <- optional soa genSoAUnboxFn
  text <- if strings then genStrWriterFns else pure []
  pureFns <- if caf then genPureCafFns else pure []
  fp <- if native then pure Nothing else optional !(swarmKeep sw KFpFma) genFpFn
  gpu <- if native then pure Nothing else optional !(swarmKeep sw KDevicePlan) genDevice
  let functions = scalar :: catMaybes [guards,clos,fuse,barrier,pairs] ++ maybe [] fst fib ++ opts ++ loops ++ trees ++ text ++ pureFns
      main = entryGraph a b c flag len (maybe (0,0) snd fib) functions
      fs = main :: functions
      signatures = if closure then [MkClosSig [(i64Ty,Owned)] i64Ty] else []
      graph = MkUIRModule main.fnId (spanning (.fnId) emptyBound fs) fuzzSums signatures fs
      features : List NativeFeat
      features = [f | (f,enabled) <- the (List (NativeFeat,Bool))
                 [(NFDivConstScalar,not (null divs)),(NFHwBitOps,bits),(NFAdtReuseDrop,adt),
                  (NFClosureDefunc,closure),(NFTrmcAndLoops,trmc),(NFFrameCycle,frame),
                  (NFArrayFuseRange,array),(NFSoAUnbox,soa)], enabled]
      desc = "steps=" ++ show steps ++ " args=" ++ show (a,b,c) ++ " helpers=" ++ show (map (.fnName) functions)
  pure (MkFuzzProgram desc graph fp gpu divs bits (frame || tree) probes.probeStaticCell,features)

export
genFuzzProgramWith : GenProbes -> Maybe (Pending PipeFeat) -> Gen FuzzProgram
genFuzzProgramWith probes pending = do
  sw <- genSwarm
  map fst (program False probes (maybe sw (\p => boost (want p) sw) pending))

export
genFuzzProgram : Maybe (Pending PipeFeat) -> Gen FuzzProgram
genFuzzProgram = genFuzzProgramWith coreProbes

export
fuzzProgramCoreSpace, fuzzProgramArrayViewSpace, fuzzProgramStaticSpace, fuzzProgramWhereHeapSpace :
  Steered PipeFeat FuzzProgram
fuzzProgramCoreSpace = steered genFuzzProgram
fuzzProgramArrayViewSpace = steered (genFuzzProgramWith (MkGenProbes True False False))
fuzzProgramStaticSpace = steered (genFuzzProgramWith (MkGenProbes False True False))
fuzzProgramWhereHeapSpace = steered (genFuzzProgramWith (MkGenProbes False False True))

export
genNativeCase : Maybe (Pending NativeFeat) -> Gen NativeCase
genNativeCase pending = do
  sw <- genSwarm
  (p,features) <- program True coreProbes (maybe sw (\p => boost (wantNative p) sw) pending)
  pure (MkNativeCase p.summary p.mod features)
