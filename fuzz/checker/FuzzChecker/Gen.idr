-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Swarm-driven `%default total` choice-stream generators for:
||| 1. Well-scoped `TermArena` expressions & shared DAGs (`genArenaCase`).
||| 2. Strongly-normalizing closed & open dependent terms, Church numerals,
|||    shadowing, and beta/eta conversion pairs (`genNbECase`).
||| 3. Well-typed closed ground programs with recursion & ADTs (`genGroundProg`).
||| 4. Acyclic & error-contract module dependency DAGs (`genParallelCase`).
module FuzzChecker.Gen

import Core.FastKernel.TermArena
import Core.ParallelCheck
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import FuzzChecker.AST
import Test.Search

%default total

------------------------------------------------------------------------------
-- Edge-Case Literal & Primitive Pools
------------------------------------------------------------------------------

edgeLits : Vect 12 Bits64
edgeLits =
  [ 0, 1, 2, 7, 31, 63, 64, 65535
  , 65536, 0xFFFFFFFF, 0x100000000, 0xFFFFFFFFFFFFFFFF
  ]

genLit64 : Gen Bits64
genLit64 = genFreq
  [ (3, map (\i => index i edgeLits) (genFin 12))
  , (2, chooseRange (mkRange 0 1000))
  , (1, pickBits64)
  ]

genSmallLit : Gen Bits64
genSmallLit = chooseRange (mkRange 0 32)

genPrimOp : Gen PrimOp
genPrimOp = map toPrimOp (genFinite {a = PrimOpTag})

genRig : Gen Bits8
genRig = map (\i => index i [0, 1, 2]) (genFin 3)

------------------------------------------------------------------------------
-- 1. Well-Scoped `TermArena` Generator (`genArenaCase`)
------------------------------------------------------------------------------

genArenaExpr : Swarm ArenaFeat -> (ctx : Nat) -> (depth : Nat) -> Gen (Expr ctx)
genArenaExpr sw ctx Z = withSpan ChoiceSpan $ case ctx of
  Z => genFreq
    [ (2, map ELit genLit64)
    , (1, map (\i => EGlobal (cast (finToNat i))) (genFin 4))
    , (1, pure EType)
    , (1, [| ECon (map (cast . finToNat) (genFin 4)) (map (cast . finToNat) (genFin 4)) |])
    ]
  S k => genFreq
    [ (3, map EVar (genFin (S k)))
    , (2, map ELit genLit64)
    , (1, map (\i => EGlobal (cast (finToNat i))) (genFin 4))
    , (1, pure EType)
    ]
genArenaExpr sw ctx (S d) = withSpan ChoiceSpan $ do
  feat <- swarmChoice sw [AFLit, AFVar, AFApp, AFLam, AFPi, AFLet, AFPrim, AFCon, AFProj, AFIf, AFMatch]
  case feat of
    AFVar => case ctx of
      Z   => map ELit genLit64
      S k => map EVar (genFin (S k))
    AFLit   => map ELit genLit64
    AFApp   => [| EApp (genArenaExpr sw ctx d) (genArenaExpr sw ctx d) |]
    AFLam   => map ELam (genArenaExpr sw (S ctx) d)
    AFPi    => [| EPi genRig (genArenaExpr sw ctx d) (genArenaExpr sw (S ctx) d) |]
    AFLet   => [| ELet (genArenaExpr sw ctx d) (genArenaExpr sw ctx d) (genArenaExpr sw (S ctx) d) |]
    AFPrim  => [| EPrim genPrimOp (genArenaExpr sw ctx d) (genArenaExpr sw ctx d) |]
    AFCon   => do
      tg <- map (cast . finToNat) (genFin 4)
      ar <- map (cast . finToNat) (genFin 3)
      args <- genListRange 0 2 (genArenaExpr sw ctx d)
      pure (eApps (ECon tg ar) args)
    AFProj  => [| EProj (map (cast . finToNat) (genFin 3)) (genArenaExpr sw ctx d) |]
    AFIf    => [| EIf (genArenaExpr sw ctx d) (genArenaExpr sw ctx d) (genArenaExpr sw ctx d) |]
    AFMatch => [| EMatchTag (map (cast . finToNat) (genFin 3)) (genArenaExpr sw ctx d) (genArenaExpr sw ctx d) (genArenaExpr sw ctx d) |]
    _       => map ELit genLit64

genTermFC : Gen TermFC
genTermFC = [| MkTermFC (map cast (pickNatRange 1 9)) (map cast (pickNatRange 1 500)) (map cast (pickNatRange 1 80)) |]

public export
genArenaCase : Gen ArenaCase
genArenaCase = do
  sw <- genSwarm {f = ArenaFeat}
  ctx <- pickNatRange 0 4
  depth <- pickNatRange 1 4
  expr <- genArenaExpr sw ctx depth
  wantDag <- swarmKeep sw AFDagShare
  dupDepth <- if wantDag then pickNatRange 1 5 else pure 0
  wantRehash <- swarmKeep sw AFRehash
  initCap <- if wantRehash then pure 8 else pickNatRange 32 128
  fcA <- genTermFC
  fcB <- genTermFC
  -- Guarantee fcA /= fcB so cold-FC isolation is always testable
  let fcB' = if fcA == fcB then { line := fcB.line + 1 } fcB else fcB
  pure (MkArenaCase ctx expr dupDepth initCap fcA fcB')

------------------------------------------------------------------------------
-- 2. Strongly-Normalizing Closed & Open Dependent Term Generator (`genNbECase`)
------------------------------------------------------------------------------

data STy = STNum | STRec | STType | STFun1

Eq STy where
  STNum  == STNum  = True
  STRec  == STRec  = True
  STType == STType = True
  STFun1 == STFun1 = True
  _      == _      = False

varsOfTy : {n : Nat} -> STy -> Vect n STy -> List (Fin n)
varsOfTy _ [] = []
varsOfTy target (t :: ts) =
  let rest = map FS (varsOfTy target ts)
  in if t == target then FZ :: rest else rest

pickFromList : a -> List a -> Gen a
pickFromList fallback [] = pure fallback
pickFromList _ (x :: xs) =
  let v = fromList (x :: xs)
  in map (\i => index i v) (genFin (S (length xs)))

||| Church numeral `\f. \x. f (f ... (f x))` in De Bruijn indices (`v1 = f`, `v0 = x`).
public export
churchNum : Nat -> UExpr
churchNum n = ULam (ULam (iter n (UVar 0)))
  where
    iter : Nat -> UExpr -> UExpr
    iter Z     acc = acc
    iter (S k) acc = UApp (UVar 1) (iter k acc)

||| Church addition `\m. \n. \f. \x. m f (n f x)`.
public export
churchAdd : UExpr
churchAdd = ULam (ULam (ULam (ULam
  (UApp (UApp (UVar 3) (UVar 1)) (UApp (UApp (UVar 2) (UVar 1)) (UVar 0))))))

||| Church multiplication `\m. \n. \f. m (n f)`.
public export
churchMul : UExpr
churchMul = ULam (ULam (ULam
  (UApp (UVar 2) (UApp (UVar 1) (UVar 0)))))

-- Well-typed, well-scoped strongly normalizing term generator.
-- Every `STFun1` has type `STNum -> STNum` (order 1), guaranteeing strong
-- normalization by Tait's theorem for every generated term.
mutual
  genNumExpr : {n : Nat} -> Swarm NbEFeat -> Vect n STy -> Nat -> Gen (Expr n)
  genNumExpr sw env Z =
    let numVars = map EVar (varsOfTy STNum env)
    in genFreq
      [ (2, map ELit genLit64)
      , (2, pickFromList (EGlobal 0) numVars)
      , (1, pure (EGlobal 0))
      ]
  genNumExpr sw env (S d) = withSpan ChoiceSpan $ do
    feat <- swarmChoice sw [NFPrimFold, NFRedex, NFLetShadow, NFConProj, NFStuckIf, NFChurch]
    case feat of
      NFPrimFold =>
        [| EPrim genPrimOp (genNumExpr sw env d) (genNumExpr sw env d) |]
      NFRedex => do
        fn <- genFun1Expr sw env d
        arg <- genNumExpr sw env d
        pure (EApp fn arg)
      NFLetShadow => do
        val <- genNumExpr sw env d
        body <- genNumExpr sw (STNum :: env) d
        pure (ELet val EType body)
      NFConProj => do
        recE <- genRecExpr sw env d
        idx <- map (cast . finToNat) (genFin 2)
        pure (EProj idx recE)
      NFStuckIf => do
        cond <- genNumExpr sw env d
        tB <- genNumExpr sw env d
        eB <- genNumExpr sw env d
        pure (EIf cond tB eB)
      NFChurch => do
        -- Apply a Church numeral `0..3` to a concrete `STNum -> STNum` function
        k <- pickNatRange 0 3
        fn <- genFun1Expr sw env d
        base <- genNumExpr sw env d
        pure (applyChurch k fn base)
      _ => map ELit genLit64
    where
      applyChurch : Nat -> Expr n -> Expr n -> Expr n
      applyChurch Z     _  x = x
      applyChurch (S m) f  x = EApp f (applyChurch m f x)

  genRecExpr : {n : Nat} -> Swarm NbEFeat -> Vect n STy -> Nat -> Gen (Expr n)
  genRecExpr sw env Z =
    let recVars = map EVar (varsOfTy STRec env)
    in genFreq
      [ (2, pickFromList (EGlobal 2) recVars)
      , (1, pure (EGlobal 2))
      , (2, do tg <- map (\i => index i [0, 1, 7]) (genFin 3)
               a <- genNumExpr sw env 0
               b <- genNumExpr sw env 0
               pure (EApp (EApp (ECon tg 2) a) b))
      ]
  genRecExpr sw env (S d) = withSpan ChoiceSpan $ genFreq
    [ (3, do tg <- map (\i => index i [0, 1, 7]) (genFin 3)
             a <- genNumExpr sw env d
             b <- genNumExpr sw env d
             pure (EApp (EApp (ECon tg 2) a) b))
    , (1, do s <- genRecExpr sw env d
             h <- genRecExpr sw env d
             m <- genRecExpr sw env d
             pure (EMatchTag 0 s h m))
    , (1, do v <- genRecExpr sw env d
             b <- genRecExpr sw (STRec :: env) d
             pure (ELet v EType b))
    , (1, pure (EGlobal 2))
    ]

  genFun1Expr : {n : Nat} -> Swarm NbEFeat -> Vect n STy -> Nat -> Gen (Expr n)
  genFun1Expr sw env Z =
    let funVars = map EVar (varsOfTy STFun1 env)
    in genFreq
      [ (2, map ELam (genNumExpr sw (STNum :: env) 0))
      , (1, pickFromList (EGlobal 1) funVars)
      , (1, pure (EGlobal 1))
      ]
  genFun1Expr sw env (S d) = genFreq
    [ (3, map ELam (genNumExpr sw (STNum :: env) d))
    , (1, do v <- genNumExpr sw env d
             b <- genFun1Expr sw (STNum :: env) d
             pure (ELet v EType b))
    , (1, pure (EGlobal 1))
    ]

  genTypeExpr : {n : Nat} -> Swarm NbEFeat -> Vect n STy -> Nat -> Gen (Expr n)
  genTypeExpr _ _ Z = pure EType
  genTypeExpr sw env (S d) = genFreq
    [ (1, pure EType)
    , (3, do rig <- genRig
             dom <- genTypeExpr sw env d
             cod <- genTypeExpr sw (STNum :: env) d
             pure (EPi rig dom cod))
    , (1, do x <- genNumExpr sw env d
             pure (EApp (EGlobal 3) x))
    ]

genSTy : Gen STy
genSTy = genFreq [(3, pure STNum), (2, pure STRec), (2, pure STFun1), (1, pure STType)]

public export
genNbECase : Gen NbECase
genNbECase = do
  sw <- genSwarm {f = NbEFeat}
  wantOpen <- swarmKeep sw NFOpen
  ctx <- if wantOpen then pickNatRange 1 4 else pure 0
  env <- genVect ctx genSTy
  depth <- pickNatRange 1 3
  wrapDepth <- pickNatRange 0 3
  levelBase <- pickNatRange 0 4
  mode <- swarmChoice sw [NFRedex, NFChurch, NFPi, NFLetShadow, NFEtaLam, NFEtaRec, NFDistinct, NFConProj, NFStuckIf, NFPrimFold]
  case mode of
    NFChurch => do
      m <- pickNatRange 0 3
      n <- pickNatRange 0 3
      doMul <- genBool
      let lhs = if doMul then uApps churchMul [churchNum m, churchNum n]
                         else uApps churchAdd [churchNum m, churchNum n]
          rhs = if doMul then churchNum (m * n) else churchNum (m + n)
      pure (MkNbECase ctx (shiftUExpr 0 (cast ctx) lhs) (shiftUExpr 0 (cast ctx) rhs) PairChurchEq wrapDepth levelBase)
    NFPi => do
      dom <- map eraseExpr (genTypeExpr sw env depth)
      cod <- map eraseExpr (genTypeExpr sw (STNum :: env) depth)
      rig <- genRig
      let lhs = UPi rig dom cod
          idLam = ULam (UVar 0)
          rhs = UPi rig (UApp idLam dom) (UApp idLam cod)
      pure (MkNbECase ctx lhs rhs PairBetaRedex wrapDepth levelBase)
    NFEtaLam => do
      fn <- map eraseExpr (genFun1Expr sw env depth)
      let eta = ULam (UApp (shiftUExpr 0 1 fn) (UVar 0))
      flipSide <- genBool
      let (l, r) = if flipSide then (eta, fn) else (fn, eta)
      pure (MkNbECase ctx l r PairEtaLam wrapDepth levelBase)
    NFEtaRec => do
      -- Eta-record values of tag 7 are either a neutral (`EGlobal 2`, open `STRec` var)
      -- or a constructor already tagged with `7` (eta-record type), never a different tag.
      useNeutral <- genBool
      rc <- if useNeutral
              then let recVars = map EVar (varsOfTy STRec env)
                   in map eraseExpr (genFreq [(2, pickFromList (EGlobal 2) recVars), (1, pure (EGlobal 2))])
              else do a <- map eraseExpr (genNumExpr sw env depth)
                      b <- map eraseExpr (genNumExpr sw env depth)
                      pure (uApps (UCon 7 2) [a, b])
      let eta = uApps (UCon 7 2) [UProj 0 rc, UProj 1 rc]
      flipSide <- genBool
      let (l, r) = if flipSide then (eta, rc) else (rc, eta)
      pure (MkNbECase ctx l r PairEtaRec wrapDepth levelBase)
    NFLetShadow => do
      a <- map eraseExpr (genNumExpr sw env depth)
      b <- map eraseExpr (genNumExpr sw env depth)
      body <- map eraseExpr (genNumExpr sw (STNum :: STNum :: env) depth)
      let lhs = ULet a UType (ULet (shiftUExpr 0 1 b) UType body)
          rhs = UApp (ULam (UApp (ULam body) (shiftUExpr 0 1 b))) a
      pure (MkNbECase ctx lhs rhs PairShadowEquiv wrapDepth levelBase)
    NFDistinct => do
      e1 <- map eraseExpr (genNumExpr sw env depth)
      delta <- chooseRange (mkRange 1 7)
      let e2 = UPrim OpAdd e1 (ULit delta)
      pure (MkNbECase ctx e1 e2 PairDistinct wrapDepth levelBase)
    NFRedex => do
      fn <- map eraseExpr (genFun1Expr sw env depth)
      arg <- map eraseExpr (genNumExpr sw env depth)
      let lhs = UApp fn arg
          rhs = ULet arg UType (UApp (shiftUExpr 0 1 fn) (UVar 0))
      pure (MkNbECase ctx lhs rhs PairBetaRedex wrapDepth levelBase)
    _ => do
      t <- map eraseExpr (genNumExpr sw env depth)
      same <- genBool
      if same
        then pure (MkNbECase ctx t t PairSame wrapDepth levelBase)
        else pure (MkNbECase ctx t (UApp (ULam (UVar 0)) t) PairBetaRedex wrapDepth levelBase)

------------------------------------------------------------------------------
-- 3. Well-Typed Closed Ground Program Generator (`genGroundProg`)
------------------------------------------------------------------------------

-- Def layout for every generated `GroundProg`:
--   Def 0 (arity 1): helper1(x)       = (x * c1 + c2) ^ (x >> s)
--   Def 1 (arity 2): tailLoop(n, acc) = if n == 0 then acc else tailLoop(n - 1, (acc + n * m) ^ k)
--   Def 2 (arity 1): nonTail(n)       = if n == 0 then b else (n * p) + nonTail(n - 1)
--   Def 3 (arity 0): constDef         = (c1 * c2) + base (0-arity Def!)
--   Def 4 (arity 3): crossTail(a,b,c) = tailLoop(a & 7, b + c + constDef) (3->2 cross-arity opTailCall!)
-- Every def is structurally decreasing on its first argument and 100% total.

buildGroundDefs : Bits64 -> Bits64 -> Bits64 -> Bits64 -> Bits64 -> Bits64 -> List GroundDef
buildGroundDefs c1 c2 sh m k base =
  let d0Body = ULam (UPrim OpXor
                 (UPrim OpAdd (UPrim OpMul (UVar 0) (ULit c1)) (ULit c2))
                 (UPrim OpShr (UVar 0) (ULit sh)))
      -- Inside `tailLoop`: `\n. \acc. ...`, so `n = UVar 1`, `acc = UVar 0`
      stepAcc = UPrim OpXor (UPrim OpAdd (UVar 0) (UPrim OpMul (UVar 1) (ULit m))) (ULit k)
      d1Body  = ULam (ULam
                  (UIf (UPrim OpEq (UVar 1) (ULit 0))
                       (UVar 0)
                       (uApps (UGlobal 1) [UPrim OpSub (UVar 1) (ULit 1), stepAcc])))
      -- Inside `nonTail`: `\n. ...`, so `n = UVar 0`
      d2Body  = ULam
                  (UIf (UPrim OpEq (UVar 0) (ULit 0))
                       (ULit base)
                       (UPrim OpAdd (UPrim OpMul (UVar 0) (ULit (m + 1)))
                                    (UApp (UGlobal 2) (UPrim OpSub (UVar 0) (ULit 1)))))
      -- Arity 0 constant def (exercises TRef with 0 args in BytecodeEval)
      d3Body  = UPrim OpAdd (UPrim OpMul (ULit c1) (ULit c2)) (ULit base)
      -- Arity 3 def tail-calling arity-2 tailLoop (exercises cross-arity opTailCall + 0-arity call!)
      -- `\a. \b. \c.` -> a = UVar 2, b = UVar 1, c = UVar 0
      d4Body  = ULam (ULam (ULam
                  (uApps (UGlobal 1)
                    [ UPrim OpAnd (UVar 2) (ULit 7)
                    , UPrim OpAdd (UPrim OpAdd (UVar 1) (UVar 0)) (UGlobal 3)
                    ])))
  in [ MkGroundDef 1 d0Body
     , MkGroundDef 2 d1Body
     , MkGroundDef 1 d2Body
     , MkGroundDef 0 d3Body
     , MkGroundDef 3 d4Body
     ]

gVarsOf : GTy -> List GTy -> List Bits32
gVarsOf target = go 0
  where
    go : Bits32 -> List GTy -> List Bits32
    go _ [] = []
    go ix (t :: ts) = if t == target then ix :: go (ix + 1) ts else go (ix + 1) ts

mutual
  genGNum : Swarm VmFeat -> List GTy -> Nat -> Gen UExpr
  genGNum sw env Z =
    let vs = map UVar (gVarsOf GNum env)
    in genFreq
      [ (3, map ULit genLit64)
      , (2, pickFromList (ULit 1) vs)
      ]
  genGNum sw env (S d) = withSpan ChoiceSpan $ do
    feat <- swarmChoice sw [VFArith, VFDivMod, VFBitShift, VFCmp, VFBigLit64, VFLetRhs, VFBetaLam, VFIfBranch, VFConProj, VFMatchHit, VFMatchMiss, VFTailRec, VFNonTailRec]
    case feat of
      VFArith => do
        op <- map (\i => index i [OpAdd, OpSub, OpMul]) (genFin 3)
        [| UPrim (pure op) (genGNum sw env d) (genGNum sw env d) |]
      VFDivMod => do
        op <- map (\i => index i [OpDiv, OpMod]) (genFin 2)
        [| UPrim (pure op) (genGNum sw env d) (genGNum sw env d) |]
      VFBitShift => do
        op <- map (\i => index i [OpXor, OpAnd, OpOr, OpShl, OpShr]) (genFin 5)
        [| UPrim (pure op) (genGNum sw env d) (genGNum sw env d) |]
      VFCmp => do
        op <- map (\i => index i [OpEq, OpLt]) (genFin 2)
        [| UPrim (pure op) (genGNum sw env d) (genGNum sw env d) |]
      VFBigLit64 => do
        hi <- chooseRange (mkRange 0x100000000 0xFFFFFFFFFFFFFFFF)
        rhs <- genGNum sw env d
        pure (UPrim OpXor (ULit hi) rhs)
      VFLetRhs => do
        -- Let on RHS of binary op specifically tests `spOff` vs `envSlots`!
        lhs <- genGNum sw env d
        v <- genGNum sw env d
        body <- genGNum sw (GNum :: env) d
        pure (UPrim OpAdd lhs (ULet v UType body))
      VFBetaLam => do
        arg <- genGNum sw env d
        body <- genGNum sw (GNum :: env) d
        pure (UApp (ULam body) arg)
      VFIfBranch => do
        c <- genGNum sw env d
        t <- genGNum sw env d
        e <- genGNum sw env d
        pure (UIf c t e)
      VFConProj => do
        pr <- genGPair sw env d
        idx <- map (cast . finToNat) (genFin 2)
        pure (UProj idx pr)
      VFMatchHit => do
        a <- genGNum sw env d
        b <- genGNum sw env d
        let scrut = uApps (UCon 0 2) [a, b]
        hit <- genGNum sw (GPair :: env) d
        miss <- genGNum sw (GPair :: env) d
        pure (ULet scrut UType (UMatchTag 0 (UVar 0) hit miss))
      VFMatchMiss => do
        a <- genGNum sw env d
        b <- genGNum sw env d
        let scrut = uApps (UCon 1 2) [a, b]
        hit <- genGNum sw (GPair :: env) d
        miss <- genGNum sw (GPair :: env) d
        pure (ULet scrut UType (UMatchTag 0 (UVar 0) hit miss))
      VFTailRec => do
        useCross <- genBool
        if useCross
          then do
            a <- genGNum sw env d
            b <- genGNum sw env d
            c <- genGNum sw env d
            pure (uApps (UGlobal 4) [a, b, c])
          else do
            n <- chooseRange (mkRange 0 10)
            acc <- genGNum sw env d
            pure (uApps (UGlobal 1) [ULit n, acc])
      VFNonTailRec => do
        n <- chooseRange (mkRange 0 7)
        x <- genGNum sw env d
        useHelper <- genBool
        if useHelper
          then pure (UPrim OpAdd (UApp (UGlobal 0) x) (UApp (UGlobal 2) (ULit n)))
          else pure (UApp (UGlobal 2) (ULit n))

  genGPair : Swarm VmFeat -> List GTy -> Nat -> Gen UExpr
  genGPair sw env Z =
    let vs = map UVar (gVarsOf GPair env)
    in genFreq
      [ (2, do tg <- map (cast . finToNat) (genFin 2)
               a <- genGNum sw env 0
               b <- genGNum sw env 0
               pure (uApps (UCon tg 2) [a, b]))
      , (1, pickFromList (uApps (UCon 0 2) [ULit 3, ULit 5]) vs)
      ]
  genGPair sw env (S d) = genFreq
    [ (3, do tg <- map (cast . finToNat) (genFin 2)
             a <- genGNum sw env d
             b <- genGNum sw env d
             pure (uApps (UCon tg 2) [a, b]))
    , (1, do c <- genGNum sw env d
             t <- genGPair sw env d
             e <- genGPair sw env d
             pure (UIf c t e))
    , (1, do v <- genGPair sw env d
             b <- genGPair sw (GPair :: env) d
             pure (ULet v UType b))
    ]

public export
genGroundProg : Gen GroundProg
genGroundProg = do
  sw <- genSwarm {f = VmFeat}
  c1 <- chooseRange (mkRange 1 31)
  c2 <- chooseRange (mkRange 0 255)
  sh <- chooseRange (mkRange 0 7)
  m  <- chooseRange (mkRange 1 19)
  k  <- genLit64
  bs <- genSmallLit
  depth <- pickNatRange 1 3
  retKind <- genFin 3
  let defs = buildGroundDefs c1 c2 sh m k bs
  case retKind of
    0 => map (\r => MkGroundProg defs r GNum) (genGNum sw [] depth)
    1 => map (\r => MkGroundProg defs r GPair) (genGPair sw [] depth)
    _ => do
      -- Nested ADT constructor holding a pair + nullary constructor (tests recursive heap decodeCon + arity 0 Con!)
      pr <- genGPair sw [] depth
      x  <- genGNum sw [] depth
      let nest = uApps (UCon 3 3) [pr, UCon 2 0, x]
      pure (MkGroundProg defs nest GNest)

------------------------------------------------------------------------------
-- 4. Module Dependency DAG Generator (`genParallelCase`)
------------------------------------------------------------------------------

unitName : Nat -> String
unitName i = "Mod_" ++ (if i < 10 then "0" else "") ++ show i

genBudget : Swarm ParFeat -> Gen CoreBudget
genBudget sw = do
  single <- swarmKeep sw PFSingleCore
  many   <- swarmKeep sw PFManyCores
  if single && not many
    then pure (MkCoreBudget 0)
    else do k <- pickNatRange 1 15; pure (MkCoreBudget k)

genCost : Swarm ParFeat -> Gen Nat
genCost sw = do
  wantZero <- swarmKeep sw PFZeroCost
  wantTied <- swarmKeep sw PFTiedCosts
  if wantZero
    then pure 0
    else if wantTied
      then map (\i => index i [10, 50, 200]) (genFin 3)
      else pickNatRange 1 5000

pickSubset : List a -> Gen (List a)
pickSubset [] = pure []
pickSubset (x :: xs) = do
  keep <- genBool
  rest <- pickSubset xs
  pure (if keep then x :: rest else rest)

genAcyclicUnits : Swarm ParFeat -> (n : Nat) -> Gen (List RawUnit)
genAcyclicUnits _ Z = pure []
genAcyclicUnits sw n = do
  -- Shuffle names so hidden topological order does NOT correlate with alpha order!
  let rawNames = map (unitName . finToNat) (range {len = n})
  namesV <- genShuffle rawNames
  let names = toList namesV
  shape <- swarmChoice sw [PFChain, PFDiamond, PFWideLayer, PFDupDeps, PFExtDeps]
  addDups <- swarmKeep sw PFDupDeps
  addExt  <- swarmKeep sw PFExtDeps
  go 0 names [] shape addDups addExt
  where
    go : Nat -> List String -> List String -> ParFeat -> Bool -> Bool -> Gen (List RawUnit)
    go _ [] _ _ _ _ = pure []
    go idx (nm :: rest) prev shape addDups addExt = do
      c <- genCost sw
      kind <- map (\b => if b then ModuleUnit else DeclBodyUnit) genBool
      baseDeps <- case (shape, prev) of
        (_, []) => pure []
        (PFChain, p :: _) => pure [p]
        (PFWideLayer, _) => if idx < divNatNZ n 2 ItIsSucc then pure [] else pickSubset (take 2 prev)
        (PFDiamond, _) =>
          if idx == 0 then pure []
          else if idx + 1 == n then pure prev
          else pure (take 1 (reverse prev))
        _ => pickSubset prev
      let dupDeps = if addDups then baseDeps ++ take 1 baseDeps else baseDeps
          extDeps = if addExt then dupDeps ++ ["Prelude", "Data.List"] else dupDeps
      tl <- go (S idx) rest (nm :: prev) shape addDups addExt
      pure (MkRawUnit nm kind c extDeps :: tl)

public export
genParallelCase : Gen ParallelCase
genParallelCase = do
  sw <- genSwarm {f = ParFeat}
  budget <- genBudget sw
  wantEmpty <- swarmKeep sw PFEmpty
  wantCycle <- swarmKeep sw PFCycle
  wantSelf  <- swarmKeep sw PFSelfDep
  if wantCycle && not wantEmpty
    then do
      k <- pickNatRange 0 4
      let n = S (S k)
      costs <- genVect n (genCost sw)
      let cycUnits = zipWith (\i, c =>
            let nextIdx = modNatNZ (S i) (S (S k)) ItIsSucc
            in MkRawUnit (unitName i) ModuleUnit c [unitName nextIdx]) [0 .. S k] (toList costs)
      pure (MkParallelCase DagCycle budget cycUnits cycUnits [] [])
    else if wantSelf && not wantEmpty
      then do
        c <- genCost sw
        let u0 = MkRawUnit "Mod_self" ModuleUnit c ["Mod_self"]
        pure (MkParallelCase DagSelfDep budget [u0] [u0] [] [])
      else do
    n <- if wantEmpty then pure 0 else pickNatRange 1 14
    units <- genAcyclicUnits sw n
    let uVec = fromList units
    shufVec <- genShuffle uVec
    let idxs = map finToNat (range {len = n})
    arrPerm <- genShuffle idxs
    digests <- genVect n pickBits64
    pure (MkParallelCase DagAcyclic budget units (toList shufVec) (toList arrPerm) (toList digests))
