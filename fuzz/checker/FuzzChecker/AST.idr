-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Well-scoped dependent term ASTs, closed ground program ASTs, module DAG
||| cases, and closed `Finite` swarm vocabularies for `Core.FastKernel` and
||| `Core.ParallelCheck` fuzzing.
module FuzzChecker.AST

import Core.FastKernel.TermArena
import Core.ParallelCheck
import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import Test.Search.Finite

%default total

------------------------------------------------------------------------------
-- Well-Scoped Dependent Lambda-Calculus AST (`Fin ctx` Variables)
------------------------------------------------------------------------------

||| Well-scoped term in context of `ctx` bound variables (De Bruijn index `0`
||| is innermost). Out-of-scope variable references are unrepresentable.
public export
data Expr : (ctx : Nat) -> Type where
  EVar      : Fin ctx -> Expr ctx
  EGlobal   : Bits32 -> Expr ctx
  ELam      : Expr (S ctx) -> Expr ctx
  EPi       : Bits8 -> Expr ctx -> Expr (S ctx) -> Expr ctx
  EApp      : Expr ctx -> Expr ctx -> Expr ctx
  ELet      : Expr ctx -> Expr ctx -> Expr (S ctx) -> Expr ctx
  ELit      : Bits64 -> Expr ctx
  EPrim     : PrimOp -> Expr ctx -> Expr ctx -> Expr ctx
  ECon      : (tag : Bits32) -> (arity : Bits32) -> Expr ctx
  EProj     : Bits32 -> Expr ctx -> Expr ctx
  EIf       : Expr ctx -> Expr ctx -> Expr ctx -> Expr ctx
  EMatchTag : Bits32 -> Expr ctx -> Expr ctx -> Expr ctx -> Expr ctx
  EType     : Expr ctx

||| Unscoped structural mirror used for exact arena readback and reference
||| normal-form comparison without runtime `Fin` casts.
public export
data UExpr : Type where
  UVar      : Bits32 -> UExpr
  UGlobal   : Bits32 -> UExpr
  ULam      : UExpr -> UExpr
  UPi       : Bits8 -> UExpr -> UExpr -> UExpr
  UApp      : UExpr -> UExpr -> UExpr
  ULet      : UExpr -> UExpr -> UExpr -> UExpr
  ULit      : Bits64 -> UExpr
  UPrim     : PrimOp -> UExpr -> UExpr -> UExpr
  UCon      : Bits32 -> Bits32 -> UExpr
  UProj     : Bits32 -> UExpr -> UExpr
  UIf       : UExpr -> UExpr -> UExpr -> UExpr
  UMatchTag : Bits32 -> UExpr -> UExpr -> UExpr -> UExpr
  UType     : UExpr

public export
eraseExpr : Expr ctx -> UExpr
eraseExpr (EVar i)            = UVar (cast (finToNat i))
eraseExpr (EGlobal d)         = UGlobal d
eraseExpr (ELam b)            = ULam (eraseExpr b)
eraseExpr (EPi r d c)         = UPi r (eraseExpr d) (eraseExpr c)
eraseExpr (EApp f a)          = UApp (eraseExpr f) (eraseExpr a)
eraseExpr (ELet v t b)        = ULet (eraseExpr v) (eraseExpr t) (eraseExpr b)
eraseExpr (ELit n)            = ULit n
eraseExpr (EPrim op a b)      = UPrim op (eraseExpr a) (eraseExpr b)
eraseExpr (ECon tg ar)        = UCon tg ar
eraseExpr (EProj i a)         = UProj i (eraseExpr a)
eraseExpr (EIf c t e)         = UIf (eraseExpr c) (eraseExpr t) (eraseExpr e)
eraseExpr (EMatchTag g s h m) = UMatchTag g (eraseExpr s) (eraseExpr h) (eraseExpr m)
eraseExpr EType               = UType

public export
Eq UExpr where
  UVar a == UVar b = a == b
  UGlobal a == UGlobal b = a == b
  ULam a == ULam b = a == b
  UPi r1 d1 c1 == UPi r2 d2 c2 = r1 == r2 && d1 == d2 && c1 == c2
  UApp f1 a1 == UApp f2 a2 = f1 == f2 && a1 == a2
  ULet v1 t1 b1 == ULet v2 t2 b2 = v1 == v2 && t1 == t2 && b1 == b2
  ULit a == ULit b = a == b
  UPrim o1 a1 b1 == UPrim o2 a2 b2 = o1 == o2 && a1 == a2 && b1 == b2
  UCon g1 a1 == UCon g2 a2 = g1 == g2 && a1 == a2
  UProj i1 a1 == UProj i2 a2 = i1 == i2 && a1 == a2
  UIf c1 t1 e1 == UIf c2 t2 e2 = c1 == c2 && t1 == t2 && e1 == e2
  UMatchTag g1 s1 h1 m1 == UMatchTag g2 s2 h2 m2 = g1 == g2 && s1 == s2 && h1 == h2 && m1 == m2
  UType == UType = True
  _ == _ = False

public export
showPrimOp : PrimOp -> String
showPrimOp OpAdd = "+"
showPrimOp OpSub = "-"
showPrimOp OpMul = "*"
showPrimOp OpDiv = "/"
showPrimOp OpMod = "%"
showPrimOp OpXor = "^"
showPrimOp OpAnd = "&"
showPrimOp OpOr  = "|"
showPrimOp OpShl = "<<"
showPrimOp OpShr = ">>"
showPrimOp OpEq  = "=="
showPrimOp OpLt  = "<"

public export
Show UExpr where
  show (UVar i)            = "v" ++ show i
  show (UGlobal d)         = "@" ++ show d
  show (ULam b)            = "(\\. " ++ show b ++ ")"
  show (UPi r d c)         = "(Pi[" ++ show r ++ "] " ++ show d ++ " -> " ++ show c ++ ")"
  show (UApp f a)          = "(" ++ show f ++ " " ++ show a ++ ")"
  show (ULet v t b)        = "(let " ++ show v ++ " : " ++ show t ++ " in " ++ show b ++ ")"
  show (ULit n)            = show n
  show (UPrim op a b)      = "(" ++ show a ++ " " ++ showPrimOp op ++ " " ++ show b ++ ")"
  show (UCon g ar)         = "Con#" ++ show g ++ "/" ++ show ar
  show (UProj i a)         = show a ++ "." ++ show i
  show (UIf c t e)         = "(if " ++ show c ++ " then " ++ show t ++ " else " ++ show e ++ ")"
  show (UMatchTag g s h m) = "(match#" ++ show g ++ " " ++ show s ++ " ? " ++ show h ++ " : " ++ show m ++ ")"
  show UType               = "Type"

public export
Show (Expr ctx) where
  show = show . eraseExpr

||| Shift every free variable above cutoff `cut` up by `k` (pure weakening).
public export
shiftUExpr : (cut : Bits32) -> (k : Bits32) -> UExpr -> UExpr
shiftUExpr cut k (UVar i)            = UVar (if i >= cut then i + k else i)
shiftUExpr _   _ (UGlobal d)         = UGlobal d
shiftUExpr cut k (ULam b)            = ULam (shiftUExpr (cut + 1) k b)
shiftUExpr cut k (UPi r d c)         = UPi r (shiftUExpr cut k d) (shiftUExpr (cut + 1) k c)
shiftUExpr cut k (UApp f a)          = UApp (shiftUExpr cut k f) (shiftUExpr cut k a)
shiftUExpr cut k (ULet v t b)        = ULet (shiftUExpr cut k v) (shiftUExpr cut k t) (shiftUExpr (cut + 1) k b)
shiftUExpr _   _ (ULit n)            = ULit n
shiftUExpr cut k (UPrim op a b)      = UPrim op (shiftUExpr cut k a) (shiftUExpr cut k b)
shiftUExpr _   _ (UCon g ar)         = UCon g ar
shiftUExpr cut k (UProj i a)         = UProj i (shiftUExpr cut k a)
shiftUExpr cut k (UIf c t e)         = UIf (shiftUExpr cut k c) (shiftUExpr cut k t) (shiftUExpr cut k e)
shiftUExpr cut k (UMatchTag g s h m) = UMatchTag g (shiftUExpr cut k s) (shiftUExpr cut k h) (shiftUExpr cut k m)
shiftUExpr _   _ UType               = UType

||| Wrap `u` in `k` unused outer lambdas, lifting all free variables by `k`.
public export
wrapUnusedLams : Nat -> UExpr -> UExpr
wrapUnusedLams k u = go k (shiftUExpr 0 (cast k) u)
  where
    go : Nat -> UExpr -> UExpr
    go Z     acc = acc
    go (S m) acc = go m (ULam acc)

||| Apply a list of arguments left-associatively.
public export
uApps : UExpr -> List UExpr -> UExpr
uApps = foldl UApp

||| Apply a list of well-scoped arguments left-associatively.
public export
eApps : Expr ctx -> List (Expr ctx) -> Expr ctx
eApps = foldl EApp

------------------------------------------------------------------------------
-- Structured Cases for Each Property
------------------------------------------------------------------------------

||| Case for Property 1 (`TermArena` hash-consing & structural bijection).
public export
record ArenaCase where
  constructor MkArenaCase
  ctx       : Nat
  expr      : Expr ctx
  dupDepth  : Nat
  initCap   : Nat
  fcA, fcB  : TermFC

public export
Show ArenaCase where
  show c = "ArenaCase(ctx=" ++ show c.ctx ++ ", dup=" ++ show c.dupDepth
        ++ ", cap=" ++ show c.initCap ++ ", expr=" ++ show c.expr ++ ")"

||| Conversion relation variant generated for Property 2a (`LevelNbE` vs `PureRef`).
public export
data ConvPairKind
  = PairSame
  | PairBetaRedex
  | PairEtaLam
  | PairEtaRec
  | PairShadowEquiv
  | PairDistinct
  | PairChurchEq

public export
Eq ConvPairKind where
  PairSame        == PairSame        = True
  PairBetaRedex   == PairBetaRedex   = True
  PairEtaLam      == PairEtaLam      = True
  PairEtaRec      == PairEtaRec      = True
  PairShadowEquiv == PairShadowEquiv = True
  PairDistinct    == PairDistinct    = True
  PairChurchEq    == PairChurchEq    = True
  _               == _               = False

public export
Show ConvPairKind where
  show PairSame        = "same"
  show PairBetaRedex   = "beta-redex"
  show PairEtaLam      = "eta-lam"
  show PairEtaRec      = "eta-rec"
  show PairShadowEquiv = "shadow-equiv"
  show PairDistinct    = "distinct"
  show PairChurchEq    = "church-eq"

||| Case for Property 2a (`LevelNbE` vs `PureRef` reduction & conversion).
public export
record NbECase where
  constructor MkNbECase
  ctx       : Nat
  lhs       : UExpr
  rhs       : UExpr
  kind      : ConvPairKind
  wrapDepth : Nat
  levelBase : Nat

public export
Show NbECase where
  show c = "NbECase(ctx=" ++ show c.ctx ++ ", kind=" ++ show c.kind
        ++ ", wrap=" ++ show c.wrapDepth ++ ", lhs=" ++ show c.lhs
        ++ ", rhs=" ++ show c.rhs ++ ")"

||| Ground types for Property 2b (well-typed closed `BytecodeEval` programs).
public export
data GTy = GNum | GPair | GNest

public export
Eq GTy where
  GNum  == GNum  = True
  GPair == GPair = True
  GNest == GNest = True
  _     == _     = False

||| Well-typed closed ground program with acyclic & terminating recursive defs.
public export
record GroundDef where
  constructor MkGroundDef
  arity : Bits32
  body  : UExpr

public export
record GroundProg where
  constructor MkGroundProg
  defs  : List GroundDef
  root  : UExpr
  retTy : GTy

public export
Show GroundProg where
  show p = "GroundProg(defs=" ++ show (length p.defs) ++ ", root=" ++ show p.root ++ ")"

||| Kind of module dependency DAG case for Property 3 (`Core.ParallelCheck`).
public export
data DagCaseKind = DagAcyclic | DagSelfDep | DagDuplicate | DagCycle

public export
Eq DagCaseKind where
  DagAcyclic   == DagAcyclic   = True
  DagSelfDep   == DagSelfDep   = True
  DagDuplicate == DagDuplicate = True
  DagCycle     == DagCycle     = True
  _            == _            = False

public export
Show DagCaseKind where
  show DagAcyclic   = "acyclic"
  show DagSelfDep   = "self-dep"
  show DagDuplicate = "duplicate"
  show DagCycle     = "cycle"

||| Case for Property 3 (`Core.ParallelCheck` wave partition & `setSlotComm`).
public export
record ParallelCase where
  constructor MkParallelCase
  kind          : DagCaseKind
  budget        : CoreBudget
  units         : List RawUnit
  shuffledUnits : List RawUnit
  arrivalPerm   : List Nat
  digests       : List Bits64

public export
Show ParallelCase where
  show c = "ParallelCase(kind=" ++ show c.kind ++ ", cores=" ++ show (pCoreCount c.budget)
        ++ ", n=" ++ show (length c.units) ++ ")"

------------------------------------------------------------------------------
-- Closed `Finite` Vocabularies for Swarm Testing & Coverage Situations
------------------------------------------------------------------------------

public export
data PrimOpTag = PAdd | PSub | PMul | PDiv | PMod | PXor | PAnd | POr | PShl | PShr | PEq | PLt

public export
toPrimOp : PrimOpTag -> PrimOp
toPrimOp PAdd = OpAdd; toPrimOp PSub = OpSub; toPrimOp PMul = OpMul; toPrimOp PDiv = OpDiv
toPrimOp PMod = OpMod; toPrimOp PXor = OpXor; toPrimOp PAnd = OpAnd; toPrimOp POr  = OpOr
toPrimOp PShl = OpShl; toPrimOp PShr = OpShr; toPrimOp PEq  = OpEq;  toPrimOp PLt  = OpLt

public export
Finite PrimOpTag where
  count = 12
  toFin PAdd = 0; toFin PSub = 1; toFin PMul = 2; toFin PDiv = 3
  toFin PMod = 4; toFin PXor = 5; toFin PAnd = 6; toFin POr  = 7
  toFin PShl = 8; toFin PShr = 9; toFin PEq  = 10; toFin PLt = 11
  fromFin 0  = PAdd; fromFin 1  = PSub; fromFin 2  = PMul; fromFin 3  = PDiv
  fromFin 4  = PMod; fromFin 5  = PXor; fromFin 6  = PAnd; fromFin 7  = POr
  fromFin 8  = PShl; fromFin 9  = PShr; fromFin 10 = PEq;  fromFin 11 = PLt
  toFrom PAdd = Refl; toFrom PSub = Refl; toFrom PMul = Refl; toFrom PDiv = Refl
  toFrom PMod = Refl; toFrom PXor = Refl; toFrom PAnd = Refl; toFrom POr  = Refl
  toFrom PShl = Refl; toFrom PShr = Refl; toFrom PEq  = Refl; toFrom PLt  = Refl
  fromTo 0  = Refl; fromTo 1  = Refl; fromTo 2  = Refl; fromTo 3  = Refl
  fromTo 4  = Refl; fromTo 5  = Refl; fromTo 6  = Refl; fromTo 7  = Refl
  fromTo 8  = Refl; fromTo 9  = Refl; fromTo 10 = Refl; fromTo 11 = Refl

||| Property 1 (`TermArena`) swarm & coverage feature vocabulary.
public export
data ArenaFeat
  = AFVar | AFApp | AFLam | AFPi | AFLet | AFLit | AFPrim
  | AFCon | AFProj | AFIf | AFMatch | AFDagShare | AFRehash

public export
Eq ArenaFeat where
  a == b = toFin a == toFin b
    where
      toFin : ArenaFeat -> Nat
      toFin AFVar = 0; toFin AFApp = 1; toFin AFLam = 2; toFin AFPi = 3
      toFin AFLet = 4; toFin AFLit = 5; toFin AFPrim = 6; toFin AFCon = 7
      toFin AFProj = 8; toFin AFIf = 9; toFin AFMatch = 10; toFin AFDagShare = 11
      toFin AFRehash = 12

public export
Show ArenaFeat where
  show AFVar = "var"; show AFApp = "app"; show AFLam = "lam"; show AFPi = "pi"
  show AFLet = "let"; show AFLit = "lit"; show AFPrim = "prim"; show AFCon = "con"
  show AFProj = "proj"; show AFIf = "if"; show AFMatch = "match"
  show AFDagShare = "dag-share"; show AFRehash = "rehash"

public export
Finite ArenaFeat where
  count = 13
  toFin AFVar = 0; toFin AFApp = 1; toFin AFLam = 2; toFin AFPi = 3
  toFin AFLet = 4; toFin AFLit = 5; toFin AFPrim = 6; toFin AFCon = 7
  toFin AFProj = 8; toFin AFIf = 9; toFin AFMatch = 10; toFin AFDagShare = 11
  toFin AFRehash = 12
  fromFin 0  = AFVar; fromFin 1  = AFApp; fromFin 2  = AFLam; fromFin 3  = AFPi
  fromFin 4  = AFLet; fromFin 5  = AFLit; fromFin 6  = AFPrim; fromFin 7  = AFCon
  fromFin 8  = AFProj; fromFin 9  = AFIf; fromFin 10 = AFMatch; fromFin 11 = AFDagShare
  fromFin 12 = AFRehash
  toFrom AFVar = Refl; toFrom AFApp = Refl; toFrom AFLam = Refl; toFrom AFPi = Refl
  toFrom AFLet = Refl; toFrom AFLit = Refl; toFrom AFPrim = Refl; toFrom AFCon = Refl
  toFrom AFProj = Refl; toFrom AFIf = Refl; toFrom AFMatch = Refl; toFrom AFDagShare = Refl
  toFrom AFRehash = Refl
  fromTo 0  = Refl; fromTo 1  = Refl; fromTo 2  = Refl; fromTo 3  = Refl
  fromTo 4  = Refl; fromTo 5  = Refl; fromTo 6  = Refl; fromTo 7  = Refl
  fromTo 8  = Refl; fromTo 9  = Refl; fromTo 10 = Refl; fromTo 11 = Refl
  fromTo 12 = Refl

||| Property 2a (`LevelNbE` vs `PureRef`) swarm & coverage feature vocabulary.
public export
data NbEFeat
  = NFClosed | NFOpen | NFRedex | NFChurch | NFPi | NFLetShadow
  | NFEtaLam | NFEtaRec | NFConProj | NFPrimFold | NFStuckIf | NFDistinct

public export
Show NbEFeat where
  show NFClosed = "closed"; show NFOpen = "open"; show NFRedex = "redex"
  show NFChurch = "church"; show NFPi = "pi"; show NFLetShadow = "let-shadow"
  show NFEtaLam = "eta-lam"; show NFEtaRec = "eta-rec"; show NFConProj = "con-proj"
  show NFPrimFold = "prim-fold"; show NFStuckIf = "stuck-if"; show NFDistinct = "distinct"

public export
Finite NbEFeat where
  count = 12
  toFin NFClosed = 0; toFin NFOpen = 1; toFin NFRedex = 2; toFin NFChurch = 3
  toFin NFPi = 4; toFin NFLetShadow = 5; toFin NFEtaLam = 6; toFin NFEtaRec = 7
  toFin NFConProj = 8; toFin NFPrimFold = 9; toFin NFStuckIf = 10; toFin NFDistinct = 11
  fromFin 0  = NFClosed; fromFin 1  = NFOpen; fromFin 2  = NFRedex; fromFin 3  = NFChurch
  fromFin 4  = NFPi; fromFin 5  = NFLetShadow; fromFin 6  = NFEtaLam; fromFin 7  = NFEtaRec
  fromFin 8  = NFConProj; fromFin 9  = NFPrimFold; fromFin 10 = NFStuckIf; fromFin 11 = NFDistinct
  toFrom NFClosed = Refl; toFrom NFOpen = Refl; toFrom NFRedex = Refl; toFrom NFChurch = Refl
  toFrom NFPi = Refl; toFrom NFLetShadow = Refl; toFrom NFEtaLam = Refl; toFrom NFEtaRec = Refl
  toFrom NFConProj = Refl; toFrom NFPrimFold = Refl; toFrom NFStuckIf = Refl; toFrom NFDistinct = Refl
  fromTo 0  = Refl; fromTo 1  = Refl; fromTo 2  = Refl; fromTo 3  = Refl
  fromTo 4  = Refl; fromTo 5  = Refl; fromTo 6  = Refl; fromTo 7  = Refl
  fromTo 8  = Refl; fromTo 9  = Refl; fromTo 10 = Refl; fromTo 11 = Refl

public export
Eq NbEFeat where
  a == b = finiteEq a b

||| Property 2b (`BytecodeEval` vs `LevelNbE` vs `PureRef`) swarm vocabulary.
public export
data VmFeat
  = VFArith | VFDivMod | VFBitShift | VFCmp | VFBigLit64 | VFLetRhs
  | VFBetaLam | VFIfBranch | VFConProj | VFMatchHit | VFMatchMiss
  | VFTailRec | VFNonTailRec

public export
Show VmFeat where
  show VFArith = "arith"; show VFDivMod = "div-mod"; show VFBitShift = "bit-shift"
  show VFCmp = "cmp"; show VFBigLit64 = "big-lit64"; show VFLetRhs = "let-rhs"
  show VFBetaLam = "beta-lam"; show VFIfBranch = "if-branch"; show VFConProj = "con-proj"
  show VFMatchHit = "match-hit"; show VFMatchMiss = "match-miss"
  show VFTailRec = "tail-rec"; show VFNonTailRec = "nontail-rec"

public export
Finite VmFeat where
  count = 13
  toFin VFArith = 0; toFin VFDivMod = 1; toFin VFBitShift = 2; toFin VFCmp = 3
  toFin VFBigLit64 = 4; toFin VFLetRhs = 5; toFin VFBetaLam = 6; toFin VFIfBranch = 7
  toFin VFConProj = 8; toFin VFMatchHit = 9; toFin VFMatchMiss = 10
  toFin VFTailRec = 11; toFin VFNonTailRec = 12
  fromFin 0  = VFArith; fromFin 1  = VFDivMod; fromFin 2  = VFBitShift; fromFin 3  = VFCmp
  fromFin 4  = VFBigLit64; fromFin 5  = VFLetRhs; fromFin 6  = VFBetaLam; fromFin 7  = VFIfBranch
  fromFin 8  = VFConProj; fromFin 9  = VFMatchHit; fromFin 10 = VFMatchMiss
  fromFin 11 = VFTailRec; fromFin 12 = VFNonTailRec
  toFrom VFArith = Refl; toFrom VFDivMod = Refl; toFrom VFBitShift = Refl; toFrom VFCmp = Refl
  toFrom VFBigLit64 = Refl; toFrom VFLetRhs = Refl; toFrom VFBetaLam = Refl; toFrom VFIfBranch = Refl
  toFrom VFConProj = Refl; toFrom VFMatchHit = Refl; toFrom VFMatchMiss = Refl
  toFrom VFTailRec = Refl; toFrom VFNonTailRec = Refl
  fromTo 0  = Refl; fromTo 1  = Refl; fromTo 2  = Refl; fromTo 3  = Refl
  fromTo 4  = Refl; fromTo 5  = Refl; fromTo 6  = Refl; fromTo 7  = Refl
  fromTo 8  = Refl; fromTo 9  = Refl; fromTo 10 = Refl; fromTo 11 = Refl
  fromTo 12 = Refl

public export
Eq VmFeat where
  a == b = finiteEq a b

||| Property 3 (`Core.ParallelCheck`) swarm & coverage feature vocabulary.
public export
data ParFeat
  = PFEmpty | PFChain | PFDiamond | PFWideLayer | PFDupDeps | PFExtDeps
  | PFZeroCost | PFTiedCosts | PFSingleCore | PFManyCores | PFCycle | PFSelfDep

public export
Show ParFeat where
  show PFEmpty = "empty"; show PFChain = "chain"; show PFDiamond = "diamond"
  show PFWideLayer = "wide-layer"; show PFDupDeps = "dup-deps"; show PFExtDeps = "ext-deps"
  show PFZeroCost = "zero-cost"; show PFTiedCosts = "tied-costs"
  show PFSingleCore = "single-core"; show PFManyCores = "many-cores"
  show PFCycle = "cycle-err"; show PFSelfDep = "self-dep-err"

public export
Finite ParFeat where
  count = 12
  toFin PFEmpty = 0; toFin PFChain = 1; toFin PFDiamond = 2; toFin PFWideLayer = 3
  toFin PFDupDeps = 4; toFin PFExtDeps = 5; toFin PFZeroCost = 6; toFin PFTiedCosts = 7
  toFin PFSingleCore = 8; toFin PFManyCores = 9; toFin PFCycle = 10; toFin PFSelfDep = 11
  fromFin 0  = PFEmpty; fromFin 1  = PFChain; fromFin 2  = PFDiamond; fromFin 3  = PFWideLayer
  fromFin 4  = PFDupDeps; fromFin 5  = PFExtDeps; fromFin 6  = PFZeroCost; fromFin 7  = PFTiedCosts
  fromFin 8  = PFSingleCore; fromFin 9  = PFManyCores; fromFin 10 = PFCycle; fromFin 11 = PFSelfDep
  toFrom PFEmpty = Refl; toFrom PFChain = Refl; toFrom PFDiamond = Refl; toFrom PFWideLayer = Refl
  toFrom PFDupDeps = Refl; toFrom PFExtDeps = Refl; toFrom PFZeroCost = Refl; toFrom PFTiedCosts = Refl
  toFrom PFSingleCore = Refl; toFrom PFManyCores = Refl; toFrom PFCycle = Refl; toFrom PFSelfDep = Refl
  fromTo 0  = Refl; fromTo 1  = Refl; fromTo 2  = Refl; fromTo 3  = Refl
  fromTo 4  = Refl; fromTo 5  = Refl; fromTo 6  = Refl; fromTo 7  = Refl
  fromTo 8  = Refl; fromTo 9  = Refl; fromTo 10 = Refl; fromTo 11 = Refl

public export
Eq ParFeat where
  a == b = finiteEq a b
