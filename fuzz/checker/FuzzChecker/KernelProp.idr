-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Property 2:
||| - `checker-nbe-conv`: `LevelNbE` vs pure independent `RefEval` on closed &
|||   open dependent terms, Church numerals, shadowing, lambda/record eta,
|||   De Bruijn level invariance, reflexivity, symmetry, + planted kills.
||| - `checker-bytecode-diff`: 3-way `Oracle.agree` (`PureRef` == `LevelNbE` ==
|||   `BytecodeEval`) on closed ground programs with recursion, ADTs, & error
|||   contracts, + planted kill.
module FuzzChecker.KernelProp

import Core.FastKernel.BytecodeEval
import Core.FastKernel.LevelNbE
import Core.FastKernel.TermArena
import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import FuzzChecker.AST
import FuzzChecker.ArenaProp
import FuzzChecker.Gen
import FuzzChecker.RefEval
import Linear.ST
import Test.Search

%hide Linear.ST.(>>)
%default total

------------------------------------------------------------------------------
-- Property 2a: `LevelNbE` vs `PureRef` Reduction & Conversion
------------------------------------------------------------------------------

buildOpenNbEEnv : NbEState s -> Nat -> Nat -> ST s EnvSlice
buildOpenNbEEnv st base ctx = go 0 ctx emptyEnv
  where
    go : Nat -> Nat -> EnvSlice -> ST s EnvSlice
    go _ Z     env = pure env
    go i (S k) env = do
      v <- pushVal st (VVar (MkLevel (cast (base + i))))
      env1 <- extendEnv st env v
      go (S i) k env1

record NbERunOutcome where
  constructor MkNbERunOutcome
  nfL, nfR             : Maybe UExpr
  convLR, convRL       : ConvResult
  convLL, convRR       : ConvResult
  convBetaL            : ConvResult
  convWrapped          : ConvResult
  nfWrappedL           : Maybe UExpr

runLevelNbE : NbECase -> NbERunOutcome
runLevelNbE c = runST (\s => do
  a <- newTermArena 128
  -- Register 4 opaque global constants (0..3) and record-eta tag 7
  _ <- addDef a 0 !(mkType a) Opaque True
  _ <- addDef a 1 !(mkType a) Opaque True
  _ <- addDef a 0 !(mkType a) Opaque True
  _ <- addDef a 1 !(mkType a) Opaque True
  _ <- markEtaRecordTag a 7
  tL <- internUExprFC a emptyTermFC c.lhs
  tR <- internUExprFC a emptyTermFC c.rhs
  st <- newNbEState 256
  env <- buildOpenNbEEnv st c.levelBase c.ctx
  let topLvl = MkLevel (cast (c.levelBase + c.ctx))
  nfL <- evalQuote a st topLvl env tL
  nfR <- evalQuote a st topLvl env tR
  cLR <- convTerm a st topLvl env tL tR 8000
  cRL <- convTerm a st topLvl env tR tL 8000
  cLL <- convTerm a st topLvl env tL tL 8000
  cRR <- convTerm a st topLvl env tR tR 8000
  cBeta <- case nfL of
             Nothing => pure ConvExhausted
             Just uNf => do
               tNf <- internUExprFC a emptyTermFC uNf
               convTerm a st topLvl env tL tNf 8000
  -- Level / De Bruijn shift invariance: wrap under `wrapDepth` unused binders
  let wL = wrapUnusedLams c.wrapDepth c.lhs
      wR = wrapUnusedLams c.wrapDepth c.rhs
  twL <- internUExprFC a emptyTermFC wL
  twR <- internUExprFC a emptyTermFC wR
  cWrap <- convTerm a st topLvl env twL twR 8000
  nfWL  <- evalQuote a st topLvl env twL
  pure (MkNbERunOutcome nfL nfR cLR cRL cLL cRR cBeta cWrap nfWL))
  where
    evalQuote : TermArena s -> NbEState s -> Level -> EnvSlice -> TermId -> ST s (Maybe UExpr)
    evalQuote a st lvl env tid = case !(evalTerm a st env tid 8000) of
      EvalExhausted => pure Nothing
      EvalOk vid => case !(quoteVal a st lvl vid 8000) of
        EvalExhausted => pure Nothing
        EvalOk qTid   => readbackUExpr a qTid 2000

collectNbEFeats : NbECase -> List (Situation NbEFeat)
collectNbEFeats c =
  let openF = if c.ctx == 0 then Single NFClosed else Single NFOpen
      kindF = case c.kind of
        PairSame        => [Single NFPrimFold]
        PairBetaRedex   => [Single NFRedex]
        PairEtaLam      => [Single NFEtaLam]
        PairEtaRec      => [Single NFEtaRec]
        PairShadowEquiv => [Single NFLetShadow]
        PairDistinct    => [Single NFDistinct]
        PairChurchEq    => [Single NFChurch]
      astF = scanExpr c.lhs ++ scanExpr c.rhs
  in openF :: kindF ++ astF
  where
    scanExpr : UExpr -> List (Situation NbEFeat)
    scanExpr (UPi _ d cd)       = Single NFPi :: scanExpr d ++ scanExpr cd
    scanExpr (UProj _ x)        = Single NFConProj :: scanExpr x
    scanExpr (UIf cond t e)     = Single NFStuckIf :: scanExpr cond ++ scanExpr t ++ scanExpr e
    scanExpr (UPrim _ a b)      = Single NFPrimFold :: scanExpr a ++ scanExpr b
    scanExpr (ULet v t b)       = Single NFLetShadow :: scanExpr v ++ scanExpr t ++ scanExpr b
    scanExpr (UApp f x)         = scanExpr f ++ scanExpr x
    scanExpr (ULam b)           = scanExpr b
    scanExpr (UMatchTag _ s h m) = scanExpr s ++ scanExpr h ++ scanExpr m
    scanExpr _                  = []

checkNbECase : NbECase -> Either String (List (Situation NbEFeat))
checkNbECase c = do
  let refEnv = openRefEnv c.levelBase c.ctx
      topLvl : Bits32 = cast (c.levelBase + c.ctx)
  let Just rvL = refEval [] refEnv c.lhs 8000
        | Nothing => Left "PureRef eval exhausted on lhs"
      Just rvR = refEval [] refEnv c.rhs 8000
        | Nothing => Left "PureRef eval exhausted on rhs"
      Just refNfL = refQuote [] topLvl rvL 8000
        | Nothing => Left "PureRef quote exhausted on lhs"
      Just refNfR = refQuote [] topLvl rvR 8000
        | Nothing => Left "PureRef quote exhausted on rhs"
      Just refEq = refConvVal [7] [] topLvl rvL rvR 8000
        | Nothing => Left "PureRef conv exhausted"
      refConvRes = if refEq then ConvEq else ConvNeq
      nbe = runLevelNbE c
  -- 1. Normal form agreement: LevelNbE == PureRef on both lhs and rhs
  case agree (exactShow {a = Maybe UExpr}) (MkSides ("PureRef-L", Just refNfL) ("LevelNbE-L", nbe.nfL) []) of
    Left d  => Left ("lhs normal-form mismatch: " ++ show d)
    Right () => Right ()
  case agree (exactShow {a = Maybe UExpr}) (MkSides ("PureRef-R", Just refNfR) ("LevelNbE-R", nbe.nfR) []) of
    Left d  => Left ("rhs normal-form mismatch: " ++ show d)
    Right () => Right ()
  -- 2. Conversion agreement & symmetry: PureRef == conv(L, R) == conv(R, L)
  case agree (exactShow {a = ConvResult}) (MkSides ("PureRef-conv", refConvRes) ("LevelNbE-LR", nbe.convLR) [("LevelNbE-RL", nbe.convRL)]) of
    Left d  => Left ("conversion verdict / symmetry mismatch: " ++ show d)
    Right () => Right ()
  -- 3. Reflexivity & beta soundness
  unless (nbe.convLL == ConvEq && nbe.convRR == ConvEq) $
    Left ("conv reflexivity violated: L=" ++ show nbe.convLL ++ ", R=" ++ show nbe.convRR)
  unless (nbe.convBetaL == ConvEq) $
    Left ("conv(t, nf(t)) /= ConvEq: got " ++ show nbe.convBetaL)
  -- 4. De Bruijn level / binder-wrap invariance (0 shift bugs)
  unless (nbe.convWrapped == refConvRes) $
    Left ("wrapped binder conv changed verdict: unwrapped=" ++ show refConvRes ++ ", wrapped=" ++ show nbe.convWrapped)
  let expectedWrappedNf = Just (wrapUnusedLams c.wrapDepth refNfL)
  case agree (exactShow {a = Maybe UExpr}) (MkSides ("ExpectedWrappedNF", expectedWrappedNf) ("LevelNbEWrappedNF", nbe.nfWrappedL) []) of
    Left d  => Left ("De Bruijn shift/wrap invariance failed: " ++ show d)
    Right () => Right ()
  -- 5. Expected relation checks for structured equivalence kinds
  case c.kind of
    PairDistinct => unless (nbe.convLR == ConvNeq) $ Left "PairDistinct unexpectedly returned ConvEq"
    _            => unless (nbe.convLR == ConvEq)  $ Left ("expected ConvEq for " ++ show c.kind ++ ", got " ++ show nbe.convLR)
  Right (collectNbEFeats c)

-- Planted Kill 1: broken De Bruijn level lookup (indexes from oldest instead of newest!)
brokenLevelEval : List RVal -> UExpr -> Nat -> Maybe RVal
brokenLevelEval _ _ Z = Nothing
brokenLevelEval env (UVar ix) (S _) =
  -- Bug: reverses env before lookup, confusing De Bruijn level with De Bruijn index
  let rev = reverse env
  in Just (fromMaybe (RVVar ix) (go ix rev))
  where
    go : Bits32 -> List RVal -> Maybe RVal
    go _ [] = Nothing
    go 0 (x :: _) = Just x
    go n (_ :: xs) = go (n - 1) xs
brokenLevelEval env (ULam b) (S _) = Just (RVLam env b)
brokenLevelEval env (ULet v _ b) (S k) = do
  vv <- brokenLevelEval env v k
  brokenLevelEval (vv :: env) b k
brokenLevelEval env (UApp f a) (S k) = do
  fv <- brokenLevelEval env f k
  av <- brokenLevelEval env a k
  case fv of
    RVLam cenv body => brokenLevelEval (av :: cenv) body k
    _ => refApp [] fv av k
brokenLevelEval env (UPi r d c) (S k) = map (\dv => RVPi r dv env c) (brokenLevelEval env d k)
brokenLevelEval env (UPrim op a b) (S k) = do
  av <- brokenLevelEval env a k; bv <- brokenLevelEval env b k
  case (av, bv) of
    (RVLit x, RVLit y) => Just (RVLit (refEvalPrimOp op x y))
    _ => Just (RVPrim op av bv)
brokenLevelEval env (UProj i a) (S k) = map (refProj i) (brokenLevelEval env a k)
brokenLevelEval env (UIf c t e) (S k) = do
  cv <- brokenLevelEval env c k
  case cv of
    RVLit x => if x /= 0 then brokenLevelEval env t k else brokenLevelEval env e k
    _ => Just (RVIf cv env t e)
brokenLevelEval env (UMatchTag g s h m) (S k) = do
  sv <- brokenLevelEval env s k
  case sv of
    RVCon cg _ _ => if cg == g then brokenLevelEval env h k else brokenLevelEval env m k
    _ => Just (RVMatch g sv env h m)
brokenLevelEval _ UType (S _) = Just RVType
brokenLevelEval _ (ULit n) (S _) = Just (RVLit n)
brokenLevelEval _ (UGlobal d) (S _) = Just (RVRef d)
brokenLevelEval _ (UCon tg ar) (S _) = Just (RVCon tg ar [])

killBrokenLevelLookup : Kill NbECase
killBrokenLevelLookup = MkKill
  "broken-level-lookup"
  "confusing De Bruijn index with De Bruijn level on open/nested terms must be caught"
  (\c =>
    let refEnv = openRefEnv c.levelBase c.ctx
        topLvl : Bits32 = cast (c.levelBase + c.ctx)
        nbe = runLevelNbE c
        badNf = brokenLevelEval refEnv c.lhs 8000 >>= (\v => refQuote [] topLvl v 8000)
    in case agree (exactShow {a = Maybe UExpr}) (MkSides ("BrokenLevel", badNf) ("LevelNbE", nbe.nfL) []) of
         Left d  => Left (show d)
         Right () => Right ())

-- Planted Kill 2: broken alpha/beta conversion (compares raw syntax only, failing beta/alpha/eta!)
killBrokenAlphaEquiv : Kill NbECase
killBrokenAlphaEquiv = MkKill
  "broken-alpha-equiv"
  "raw syntactic equality instead of alpha/beta/eta conversion must be caught"
  (\c =>
    let nbe = runLevelNbE c
        naiveConv = if c.lhs == c.rhs then ConvEq else ConvNeq
    in case agree (exactShow {a = ConvResult}) (MkSides ("NaiveSyntaxConv", naiveConv) ("LevelNbEConv", nbe.convLR) []) of
         Left d  => Left (show d)
         Right () => Right ())

requiredNbESituations : List (Situation NbEFeat)
requiredNbESituations =
  [ Single NFClosed, Single NFOpen, Single NFRedex, Single NFChurch
  , Single NFPi, Single NFLetShadow, Single NFEtaLam, Single NFEtaRec
  , Single NFConProj, Single NFPrimFold, Single NFStuckIf, Single NFDistinct
  ]

public export
nbeConvProperty : NamedProperty
nbeConvProperty = named "checker-nbe-conv" $ explore $ MkExploreSpec
  (Plain genNbECase)
  requiredNbESituations
  checkNbECase
  show
  []
  [killBrokenLevelLookup, killBrokenAlphaEquiv]
  (MkBudget 80 100 Nothing (Bounded 400))

------------------------------------------------------------------------------
-- Property 2b: 3-Way `PureRef` == `LevelNbE` == `BytecodeEval` Differential
------------------------------------------------------------------------------

valToVMVal : NbEState s -> ValId -> Nat -> ST s (Maybe VMVal)
valToVMVal _ _ Z = pure Nothing
valToVMVal st vid (S k) = case !(readVal st vid) of
  VLit n => pure (Just (VMNum n))
  VCon tg ar args =>
    ifST (args.len /= ar) (pure Nothing) (do
      fields <- foldRangeST 0 (cast args.len) (Just (the (SnocList VMVal) [<])) (\acc, i =>
        case acc of
          Nothing => pure Nothing
          Just sn => do
            mv <- readSTVec st.envSlab (cast args.offset + i)
            case mv of
              Nothing => pure Nothing
              Just fv => do
                mVal <- valToVMVal st fv k
                pure (map (sn :<) mVal))
      pure (map (\sn => VMCon tg (sn <>> [])) fields))
  _ => pure Nothing

record VmDiffOutcome where
  constructor MkVmDiffOutcome
  nbeVal : Either String VMVal
  vmVal  : Either String VMVal
  errContractsOk : Bool

runVmDiff : GroundProg -> VmDiffOutcome
runVmDiff prog = runST (\s => do
  a <- newTermArena 256
  -- Reserve all def slots first so recursive calls resolve to exact DefId `0, 1, 2`
  dids <- reserveAll a prog.defs [<]
  _ <- defineAll a dids prog.defs
  rootTid <- internUExprFC a emptyTermFC prog.root
  -- Side 1: LevelNbE
  st <- newNbEState 512
  nbeRes <- case !(evalTerm a st emptyEnv rootTid 200000) of
    EvalExhausted => pure (Left "LevelNbE EvalExhausted")
    EvalOk vid => case !(valToVMVal st vid 64) of
      Nothing => pure (Left "LevelNbE returned non-ground value")
      Just v  => pure (Right v)
  -- Side 2: BytecodeEval
  vmRes <- case !(compileBytecode a dids rootTid) of
    Left err => pure (Left ("BytecodeEval compile error: " ++ show err))
    Right bc => case !(runBytecode bc 200000) of
      VMOk v      => pure (Right v)
      VMTrap err  => pure (Left ("BytecodeEval VMTrap: " ++ show err))
      VMExhausted => pure (Left "BytecodeEval VMExhausted")
  -- Also verify BytecodeEval error contracts (NonTotalDef + ArityMismatch)
  badDef <- addDef a 1 !(mkLam a !(mkLocal a 0)) Transparent False
  rNonTot <- compileBytecode a [badDef] !(mkApp a !(mkRef a badDef) !(mkLit a 1))
  goodDef <- addDef a 2 !(mkLam a !(mkLam a !(mkLocal a 0))) Transparent True
  rArity  <- compileBytecode a [goodDef] !(mkApp a !(mkRef a goodDef) !(mkLit a 1))
  let errOk = case (rNonTot, rArity) of
        (Left (NonTotalDef _), Left (ArityMismatch _ 2 1)) => True
        _ => False
  pure (MkVmDiffOutcome nbeRes vmRes errOk))
  where
    reserveAll : TermArena s -> List GroundDef -> SnocList DefId -> ST s (List DefId)
    reserveAll _ [] acc = pure (acc <>> [])
    reserveAll a (d :: ds) acc = do
      did <- reserveDef a d.arity True
      reserveAll a ds (acc :< did)

    defineAll : TermArena s -> List DefId -> List GroundDef -> ST s ()
    defineAll _ [] _ = pure ()
    defineAll _ _ [] = pure ()
    defineAll a (did :: dids) (d :: ds) = do
      bt <- internUExprFC a emptyTermFC d.body
      _ <- defineDef a did d.arity bt Transparent True
      defineAll a dids ds

-- Refine match hit vs miss accurately by inspecting whether scrutinised Con tag matches
collectVmFeatsPrecise : UExpr -> List (Situation VmFeat)
collectVmFeatsPrecise u = case u of
  ULet (UApp (UApp (UCon tg _) a) b) _ (UMatchTag mtg _ h m) =>
    let tagFeat = if tg == mtg then Single VFMatchHit else Single VFMatchMiss
    in tagFeat :: collectVmFeatsPrecise a ++ collectVmFeatsPrecise b ++ collectVmFeatsPrecise h ++ collectVmFeatsPrecise m
  ULit n => if n > 0xFFFFFFFF then [Single VFBigLit64] else []
  UPrim op a b =>
    let f = case op of
          OpAdd => VFArith; OpSub => VFArith; OpMul => VFArith
          OpDiv => VFDivMod; OpMod => VFDivMod
          OpXor => VFBitShift; OpAnd => VFBitShift; OpOr => VFBitShift
          OpShl => VFBitShift; OpShr => VFBitShift
          OpEq  => VFCmp; OpLt => VFCmp
        letRhs = case b of ULet _ _ _ => [Single VFLetRhs]; _ => []
    in Single f :: letRhs ++ collectVmFeatsPrecise a ++ collectVmFeatsPrecise b
  UApp (ULam b) arg => Single VFBetaLam :: collectVmFeatsPrecise b ++ collectVmFeatsPrecise arg
  UApp f a =>
    let recF = case f of
          UApp (UGlobal 1) _          => [Single VFTailRec]
          UApp (UApp (UGlobal 4) _) _ => [Single VFTailRec]
          UGlobal 2                   => [Single VFNonTailRec]
          _                           => []
    in recF ++ collectVmFeatsPrecise f ++ collectVmFeatsPrecise a
  ULet v _ b => collectVmFeatsPrecise v ++ collectVmFeatsPrecise b
  UIf c t e => Single VFIfBranch :: collectVmFeatsPrecise c ++ collectVmFeatsPrecise t ++ collectVmFeatsPrecise e
  UProj _ x => Single VFConProj :: collectVmFeatsPrecise x
  UMatchTag _ s h m => collectVmFeatsPrecise s ++ collectVmFeatsPrecise h ++ collectVmFeatsPrecise m
  _ => []

checkGroundProg : GroundProg -> Either String (List (Situation VmFeat))
checkGroundProg prog = do
  let defBodies = map (.body) prog.defs
      refSide : Either String VMVal
      refSide = case refEval defBodies [] prog.root 200000 of
        Nothing => Left "PureRef exhausted"
        Just rv => case rvalToVMVal rv of
          Nothing => Left "PureRef non-ground value"
          Just v  => Right v
      out = runVmDiff prog
  unless out.errContractsOk $ Left "BytecodeEval compile error contracts failed"
  case agree (exactShow {a = Either String VMVal})
         (MkSides ("PureRef", refSide) ("LevelNbE", out.nbeVal) [("BytecodeEval", out.vmVal)]) of
    Left d  => Left ("3-way kernel eval mismatch: " ++ show d)
    Right () => case refSide of
      Left e  => Left ("all sides failed: " ++ e)
      Right _ => Right (collectVmFeatsPrecise prog.root)

-- Planted Kill: corrupt OpSub in root/defs before running BytecodeEval
corruptSub : UExpr -> UExpr
corruptSub (UPrim OpSub a b)   = UPrim OpAdd (corruptSub a) (corruptSub b)
corruptSub (UPrim op a b)      = UPrim op (corruptSub a) (corruptSub b)
corruptSub (ULam b)            = ULam (corruptSub b)
corruptSub (UPi r d c)         = UPi r (corruptSub d) (corruptSub c)
corruptSub (UApp f a)          = UApp (corruptSub f) (corruptSub a)
corruptSub (ULet v t b)        = ULet (corruptSub v) (corruptSub t) (corruptSub b)
corruptSub (UProj i a)         = UProj i (corruptSub a)
corruptSub (UIf c t e)         = UIf (corruptSub c) (corruptSub t) (corruptSub e)
corruptSub (UMatchTag g s h m) = UMatchTag g (corruptSub s) (corruptSub h) (corruptSub m)
corruptSub x                   = x

killBrokenBytecodeArith : Kill GroundProg
killBrokenBytecodeArith = MkKill
  "broken-bytecode-arith"
  "corrupting OpSub -> OpAdd in BytecodeEval must be caught by 3-way Oracle.agree"
  (\prog =>
    let defBodies = map (.body) prog.defs
        refSide = maybe (Left "ref") (maybe (Left "ng") Right . rvalToVMVal) (refEval defBodies [] prog.root 200000)
        badProg = { root := corruptSub prog.root } prog
        badOut = runVmDiff badProg
    in case agree (exactShow {a = Either String VMVal})
              (MkSides ("PureRef", refSide) ("MutatedBytecode", badOut.vmVal) []) of
         Left d  => Left (show d)
         Right () => Right ())

requiredVmSituations : List (Situation VmFeat)
requiredVmSituations =
  [ Single VFArith, Single VFDivMod, Single VFBitShift, Single VFCmp
  , Single VFBigLit64, Single VFLetRhs, Single VFBetaLam, Single VFIfBranch
  , Single VFConProj, Single VFMatchHit, Single VFMatchMiss
  , Single VFTailRec, Single VFNonTailRec
  ]

public export
bytecodeDiffProperty : NamedProperty
bytecodeDiffProperty = named "checker-bytecode-diff" $ explore $ MkExploreSpec
  (Plain genGroundProg)
  requiredVmSituations
  checkGroundProg
  show
  []
  [killBrokenBytecodeArith]
  (MkBudget 80 100 Nothing (Bounded 400))
