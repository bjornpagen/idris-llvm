-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract witnesses for `Front.Lower.CheckedRewrite` against live `main`
||| `Core.Context.Defs`, `Front.Lower.Audit.isProofTermTrusted`, `Front.Builder`,
||| and `UOp.Arena` (zero parallel model, independent expected outcomes).
module Main

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Data.Buffer
import Data.List
import Data.Maybe
import Data.SortedMap
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.CheckedRewrite
import Front.Lower.Env
import Front.Lower.State
import Front.Lower.Unify
import Front.Prims.Types
import Idris.Syntax
import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.StringMap
import Libraries.Data.WithDefault
import System
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

------------------------------------------------------------------------
-- Helpers for building real Core.Context.Defs & LowerState fixtures
------------------------------------------------------------------------

fc0 : FC
fc0 = EmptyFC

mkN : {auto c : Ref Ctxt Defs} -> String -> Core Name
mkN s = pure (NS mainNS (UN (Basic !(intern s))))

eqTyCon : Name
eqTyCon = NS builtinNS (knownUN KEqual)

hetTyCon : Name
hetTyCon = NS builtinNS (knownUN KHeteroEq)

addDefAt : {auto c : Ref Ctxt Defs} -> FC -> Name -> ClosedTerm -> Def -> List Name -> Bool -> Totality -> Core ()
addDefAt fc nm ty def refs esc tot =
  let refMap = foldl (\m, r => NameMap.insert r False m) NameMap.empty refs
      gd = MkGlobalDef fc nm ty NatSet.empty NatSet.empty NatSet.empty NatSet.empty
             top [] (specified Export) tot esc [] (Just refMap) False False True def [] OwnDefinition
  in ignore (addDef nm gd)

addRealDef : {auto c : Ref Ctxt Defs} -> Name -> ClosedTerm -> Def -> List Name -> Bool -> Totality -> Core ()
addRealDef = addDefAt (MkFC (PhysicalIdrSrc (nsAsModuleIdent mainNS)) (1, 0) (1, 1))

totOK : Totality
totOK = MkTotality IsTerminating IsCovering

totPartial : Totality
totPartial = MkTotality (NotTerminating (RecPath [])) IsCovering

totNonCov : Totality
totNonCov = MkTotality IsTerminating (MissingCases [])

dummyPM : Scope -> Def
dummyPM sc = PMDef defaultPI sc
               (LiveBody (STerm 0 (Erased fc0 Placeholder)) [] [])

piB : RigCount -> Term vs -> Term (MN (known Kx) 0 :: vs) -> Term vs
piB rig dom sc = Bind fc0 (MN (known Kx) 0) (Pi fc0 rig Explicit dom) sc

app2 : Term vs -> Term vs -> Term vs -> Term vs
app2 f a b = App fc0 (App fc0 f a) b

app3 : Term vs -> Term vs -> Term vs -> Term vs -> Term vs
app3 f a b c = App fc0 (app2 f a b) c

app4 : Term vs -> Term vs -> Term vs -> Term vs -> Term vs -> Term vs
app4 f a b c d = App fc0 (app3 f a b c) d

eqTm : Term vs -> Term vs -> Term vs -> Term vs
eqTm ty l r = app4 (Ref fc0 (TyCon 4) eqTyCon) ty ty l r

tType : Term vs
tType = TType fc0 (MN (known Kx) 0)

tInt : Term vs
tInt = PrimVal fc0 (PrT IntType)

loc0 : Term (a :: vs)
loc0 = Local fc0 Nothing 0 First

loc1 : Term (a :: b :: vs)
loc1 = Local fc0 Nothing 1 (Later First)

loc2 : Term (a :: b :: c :: vs)
loc2 = Local fc0 Nothing 2 (Later (Later First))

loc3 : Term (a :: b :: c :: d :: vs)
loc3 = Local fc0 Nothing 3 (Later (Later (Later First)))

checkCase : String -> Bool -> IO (Nat, Nat) -> IO (Nat, Nat)
checkCase label ok acc = do
  (p, f) <- acc
  if ok
    then do putStrLn ("PASS: " ++ label); pure (S p, f)
    else do putStrLn ("FAIL: " ++ label); pure (p, S f)

isRejectKind : RejectKind -> Either RewriteReject a -> Bool
isRejectKind k (Left r) = r.rejectKind == k
isRejectKind _ (Right _) = False

isReachIncomplete : Either RewriteReject a -> Bool
isReachIncomplete (Left r) = case r.rejectKind of
  RjReachabilityIncomplete _ => True
  _ => False
isReachIncomplete (Right _) = False

isPrecCycle : Either RewriteReject a -> Bool
isPrecCycle (Left r) = case r.rejectKind of
  RjPrecedenceCycle _ => True
  _ => False
isPrecCycle (Right _) = False

isUnjoinable : Either RewriteReject a -> Bool
isUnjoinable (Left r) = case r.rejectKind of
  RjUnjoinableOverlap _ => True
  _ => False
isUnjoinable (Right _) = False

isOverlapUnknown : Either RewriteReject a -> Bool
isOverlapUnknown (Left r) = case r.rejectKind of
  RjOverlapUnknown _ => True
  _ => False
isOverlapUnknown (Right _) = False

isImportedAuth : Either RewriteReject a -> Bool
isImportedAuth (Left r) = case r.rejectKind of
  RjImportedAuthority _ => True
  _ => False
isImportedAuth (Right _) = False

isUnified : FOUnifyResult -> Bool
isUnified (FOUnifyUnified _) = True
isUnified _ = False

nestSPat : Name -> Nat -> FOPat -> FOPat
nestSPat _ Z p = p
nestSPat sNm (S k) p = pCon sNm [] [nestSPat sNm k p]

nestSTerm : Name -> Nat -> Term vs -> Term vs
nestSTerm _ Z t = t
nestSTerm sNm (S k) t = App fc0 (Ref fc0 (DataCon 1 1) sNm) (nestSTerm sNm k t)

isRightE : Either e a -> Bool
isRightE (Right _) = True
isRightE (Left _) = False

------------------------------------------------------------------------
-- 1. Pure Graph Completeness (RECEIPT.md:52 Dense-DAG K12 Falsifier)
------------------------------------------------------------------------

runPureWitnesses : {auto c : Ref Ctxt Defs} -> IO (Nat, Nat) -> Core (IO (Nat, Nat))
runPureWitnesses acc0 = do
  -- Build dense K12 DAG (66 edges): v0 -> v1..v11, ..., v10 -> v11, v11 -> ruleHead
  ruleH <- mkN "k12_ruleHead"
  vs <- traverse (\i => mkN ("k12_v" ++ show i)) [0..11]
  let mkEdges : List Name -> List (Name, List Name)
      mkEdges [] = []
      mkEdges [lastV] = [(lastV, [ruleH])]
      mkEdges (x :: rest) = (x, rest) :: mkEdges rest
      adjMap = foldl (\m, (u, ns) => NameMap.insert u ns m) NameMap.empty (mkEdges vs)
      step : Name -> List Name
      step n = fromMaybe [] (NameMap.lookup n adjMap)
      rNm = fromMaybe ruleH (head' vs)
      -- Budget 14 is < 66 edges (and < old 4*12=48 naive pops!), yet complete for 13 vertices!
      k12Catch = checkReentryGraph step 14 [ruleH] [(rNm, [rNm])]
      k12FailClosed = checkReentryGraph step 5 [ruleH] [(rNm, [rNm])]
      -- PrimFn exhaustive purity checks
      primBad = not (primIsPureTotal (Div IntType) || primIsPureTotal (Mod IntType)
                  || primIsPureTotal StrHead || primIsPureTotal StrTail || primIsPureTotal StrIndex
                  || primIsPureTotal BelieveMe || primIsPureTotal Crash
                  || primIsPureTotal (Cast StringType IntType) || primIsPureTotal (Cast DoubleType IntType)
                  || primIsPureTotal (Cast IntType WorldType))
      primGood = primIsPureTotal (Add IntType) && primIsPureTotal (Sub IntType)
              && primIsPureTotal (Mul IntType) && primIsPureTotal (EQ IntType)
              && primIsPureTotal StrAppend && primIsPureTotal (Cast IntType IntegerType)
      -- Recursive post-specialization UOp first-order checks
      cNil = MkCtorInfo 0 ruleH 0 0 [] [] False
      cCons = MkCtorInfo 0 ruleH 1 2 [False, False] [TBig, TSum 0] False
      cWrapClos = MkCtorInfo 1 ruleH 0 1 [False] [TClosure 0] False
      cWrapNested = MkCtorInfo 2 ruleH 0 1 [False] [TSum 1] False
      sums = IntMap.insert 0 (MkSumInfo 0 ruleH [cNil, cCons] False)
           $ IntMap.insert 1 (MkSumInfo 1 ruleH [cWrapClos] False)
           $ IntMap.insert 2 (MkSumInfo 2 ruleH [cWrapNested] False) IntMap.empty
      foOk = isFirstOrderUOpTy sums (TInt W64 Signed) && isFirstOrderUOpTy sums TBig
          && isFirstOrderUOpTy sums (TSum 0)
      foBad = not (isFirstOrderUOpTy sums (TClosure 0) || isFirstOrderUOpTy sums (TMemo TBig)
                || isFirstOrderUOpTy sums (TIORef TBig) || isFirstOrderUOpTy sums (TIOArray TBig)
                || isFirstOrderUOpTy sums TBuffer || isFirstOrderUOpTy sums TBuilder
                || isFirstOrderUOpTy sums (THolePtr TBig) || isFirstOrderUOpTy sums TReuseTok
                || isFirstOrderUOpTy sums (TSum 1) || isFirstOrderUOpTy sums (TSum 2)
                || isFirstOrderUOpTy sums (TSum 999))
  -- Deep 65-equation three-state unification & fail-closed unknown witnesses
  pF <- mkN "p_f"; pS <- mkN "p_S"; pZ <- mkN "p_Z"; pA <- mkN "p_a"; pB <- mkN "p_b"
  pR1 <- mkN "p_r_deep1"; pR2 <- mkN "p_r_deep2"; pD1 <- mkN "p_r_disj1"; pD2 <- mkN "p_r_disj2"
  let deepFx = pFun pF [] [nestSPat pS 63 (PVar 0)]
      deepFy = pFun pF [] [nestSPat pS 63 (PVar 2)]
      deepFZ = pFun pF [] [nestSPat pS 63 (pCon pZ [] [])]
      deepFSy = pFun pF [] [nestSPat pS 63 (pCon pS [] [PVar 2])]
      uOv64 = unifyFO 64 [(deepFx, deepFy)]
      uOv65 = unifyFO 65 [(deepFx, deepFy)]
      uDj64 = unifyFO 64 [(deepFZ, deepFSy)]
      uDj65 = unifyFO 65 [(deepFZ, deepFSy)]
      prOv1 = MkPatternRule pR1 deepFx (pFun pA [] [PVar 0]) 1
      prOv2 = MkPatternRule pR2 (pFun pF [] [nestSPat pS 63 (PVar 0)]) (pFun pB [] [PVar 0]) 1
      prDj1 = MkPatternRule pD1 deepFZ (pFun pA [] [pCon pZ [] []]) 0
      prDj2 = MkPatternRule pD2 (pFun pF [] [nestSPat pS 63 (pCon pS [] [PVar 0])]) (pFun pB [] [PVar 0]) 1
      ovUnknown64 = checkPatternOverlaps (\_, _ => 64) normBudgetFor [prOv1, prOv2]
      djUnknown64 = checkPatternOverlaps (\_, _ => 64) normBudgetFor [prDj1, prDj2]
      normUnknown0 = checkPatternOverlaps unifyBudgetFor (\_, _ => 0) [prOv1, prOv2]
      ovUnjoinAuto = checkPatternOverlaps unifyBudgetFor normBudgetFor [prOv1, prOv2]
      djAcceptAuto = checkPatternOverlaps unifyBudgetFor normBudgetFor [prDj1, prDj2]
  pure $ checkCase "W1a dense K12 DAG (66 edges) re-entry cycle caught in <=14 pops" (isRejectKind (RjReentryCycle ruleH) k12Catch)
       $ checkCase "W1b insufficient reachability budget fails closed (never partial)" (isReachIncomplete k12FailClosed)
       $ checkCase "W1c unifyFO f(S^63 x) vs f(S^63 y): budget 64 is Unknown, 65 is Unified" (uOv64 == FOUnifyUnknown && isUnified uOv65)
       $ checkCase "W1d unifyFO f(S^63 Z) vs f(S^63 (S y)): budget 64 is Unknown, 65 is Disjoint" (uDj64 == FOUnifyUnknown && uDj65 == FOUnifyDisjoint)
       $ checkCase "W1e checkPatternOverlaps rejects unify & norm Unknown fail-closed" (isOverlapUnknown ovUnknown64 && isOverlapUnknown djUnknown64 && isOverlapUnknown normUnknown0)
       $ checkCase "W1f size-derived unifyBudgetFor catches deep overlap & proves deep disjointness" (isUnjoinable ovUnjoinAuto && isRightE djAcceptAuto)
       $ checkCase "W3a exhaustive PrimFn impure/crashing rejection" primBad
       $ checkCase "W3b exhaustive PrimFn pure-total acceptance" primGood
       $ checkCase "W4a post-spec first-order UOp scalar & recursive ADT accepted" foOk
       $ checkCase "W4b post-spec closure/memo/IORef/nested-sum/unknown-sum rejected" foBad acc0

------------------------------------------------------------------------
-- 2. Live Core.Context.Defs Admission & FnBuilder Callback Witnesses
------------------------------------------------------------------------

record SiteChecks where
  constructor MkSiteChecks
  okE, okT, okB, okAlt, okRep, okHO, okOrd, session, extras, zeroCon : Bool

allFalseSites : SiteChecks
allFalseSites = MkSiteChecks False False False False False False False False False False

runCompilerNativeWitnesses : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                             {auto ls : Ref LSt LowerState} -> IO (Nat, Nat) -> Core (IO (Nat, Nat))
runCompilerNativeWitnesses acc0 = do
  update LSt ({ userMods := [nsAsModuleIdent mainNS] })
  let fcBuiltin = MkFC (PhysicalIdrSrc (nsAsModuleIdent builtinNS)) (1, 0) (1, 1)
      reflCon = NS builtinNS (knownUN KRefl)
  addDefAt fcBuiltin eqTyCon (piB erased tType (piB erased tType (piB top loc1 (piB top loc1 tType))))
    (TCon 4 NatSet.empty NatSet.empty defaultFlags [] (Just [reflCon]) Nothing) [] False totOK
  addDefAt fcBuiltin reflCon (piB erased tType (piB erased loc0 (eqTm loc1 loc0 loc0)))
    (DCon 0 2 Nothing) [eqTyCon] False totOK
  -- Core types & constructors
  natTy <- mkN "NatT"; listTy <- mkN "ListT"; boolTy <- mkN "BoolT"; pairTy <- mkN "PairT"
  zCon <- mkN "ZT"; sCon <- mkN "ST"; pairCon <- mkN "MkPairT"
  addRealDef natTy tType (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just [zCon, sCon]) Nothing) [] False totOK
  addRealDef boolTy tType (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just []) Nothing) [] False totOK
  addRealDef listTy (piB top tType tType) (TCon 1 NatSet.empty NatSet.empty defaultFlags [] (Just []) Nothing) [] False totOK
  addRealDef pairTy (piB top tType (piB top tType tType)) (TCon 2 NatSet.empty NatSet.empty defaultFlags [] (Just [pairCon]) Nothing) [] False totOK
  addRealDef zCon (Ref fc0 (TyCon 0) natTy) (DCon 0 0 Nothing) [natTy] False totOK
  addRealDef sCon (piB top (Ref fc0 (TyCon 0) natTy) (Ref fc0 (TyCon 0) natTy)) (DCon 1 1 Nothing) [natTy] False totOK
  addRealDef pairCon (piB erased tType (piB erased tType (piB top loc1 (piB top loc1 (app2 (Ref fc0 (TyCon 2) pairTy) loc3 loc2)))))
    (DCon 0 4 Nothing) [pairTy] False totOK
  let tNat : {0 vs : Scope} -> Term vs
      tNat = Ref fc0 (TyCon 0) natTy
      tBool : {0 vs : Scope} -> Term vs
      tBool = Ref fc0 (TyCon 0) boolTy
      tList : {0 vs : Scope} -> Term vs -> Term vs
      tList a = App fc0 (Ref fc0 (TyCon 1) listTy) a
      tPair : {0 vs : Scope} -> Term vs -> Term vs -> Term vs
      tPair a b = app2 (Ref fc0 (TyCon 2) pairTy) a b
      x0 = MN (known Kx) 0; x1 = MN (known Kx) 1; x2 = MN (known Kx) 2; x3 = MN (known Kx) 3
  -- Pure functions
  revFn <- mkN "rev"; idFn <- mkN "polyId"; flipFn <- mkN "flipB"; keepFn <- mkN "keepFirst"
  dupFn <- mkN "dupWrap"; dropFn <- mkN "dropWrap"; hoFn <- mkN "hoWrap"
  fFn <- mkN "fnF"; gFn <- mkN "fnG"; hFn <- mkN "fnH"; aFn <- mkN "fnA"; bFn <- mkN "fnB"
  natPairCon <- mkN "MkNatPair"
  addRealDef natPairCon (piB top tNat (piB top tNat (tPair tNat tNat))) (DCon 1 2 Nothing) [pairTy, natTy] False totOK
  addRealDef revFn (piB erased tType (piB top (tList loc0) (tList loc1))) (dummyPM [x0, x1]) [listTy] False totOK
  addRealDef idFn (piB erased tType (piB top loc0 loc1)) (dummyPM [x0, x1]) [] False totOK
  addRealDef flipFn (piB top tBool tBool) (dummyPM [x0]) [boolTy] False totOK
  addRealDef keepFn (piB erased tType (piB erased tType (piB top loc1 (piB top loc1 loc3)))) (dummyPM [x0, x1, x2, x3]) [] False totOK
  addRealDef dupFn (piB top tNat (tPair tNat tNat)) (dummyPM [x0]) [natTy, pairTy] False totOK
  addRealDef dropFn (piB top tNat tNat) (dummyPM [x0]) [natTy] False totOK
  addRealDef hoFn (piB top (piB top tNat tNat) (piB top tNat tNat)) (dummyPM [x0]) [natTy] False totOK
  addRealDef fFn (piB top tNat tNat) (dummyPM [x0]) [natTy] False totOK
  addRealDef gFn (piB top tNat tNat) (dummyPM [x0]) [natTy] False totOK
  addRealDef hFn (piB top tNat tNat) (dummyPM [x0]) [natTy] False totOK
  addRealDef aFn (piB top tNat tNat) (dummyPM [x0]) [natTy] False totOK
  addRealDef bFn (piB top tNat tNat) (dummyPM [x0]) [natTy] False totOK
  -- Impure/crashing/foreign heads
  divPrim <- mkN "primDiv"; badDivFn <- mkN "usesDiv"; forFn <- mkN "usesForeign"
  addRealDef divPrim (piB top tInt (piB top tInt tInt)) (Builtin (Div IntType)) [] False totOK
  addRealDef badDivFn (piB top tNat tNat) (dummyPM [x0]) [natTy, divPrim] False totOK
  addRealDef forFn (piB top tNat tNat) (ForeignDef 1 ["C:evil"]) [] False totOK
  -- Authenticated renamed wrapper carrier vs Forged reflexive carrier
  goodCar <- mkN "RenamedLawCarrier"; goodCarC <- mkN "MkRenamedLaw"
  badCar <- mkN "ForgedReflCarrier"; badCarC <- mkN "MkForgedRefl"
  addRealDef goodCar (piB top tType (piB top loc0 (piB top loc1 tType)))
    (TCon 3 NatSet.empty NatSet.empty defaultFlags [] (Just [goodCarC]) Nothing) [] False totOK
  addRealDef goodCarC
    (piB erased tType (piB erased loc0 (piB erased loc1 (piB erased (eqTm loc2 loc1 loc0)
      (app3 (Ref fc0 (TyCon 3) goodCar) loc3 loc2 loc1)))))
    (DCon 0 4 Nothing) [goodCar] False totOK
  addRealDef badCar (piB top tType (piB top loc0 (piB top loc1 tType)))
    (TCon 3 NatSet.empty NatSet.empty defaultFlags [] (Just [badCarC]) Nothing) [] False totOK
  addRealDef badCarC
    (piB erased tType (piB erased loc0 (piB erased loc1 (piB erased (eqTm loc2 loc1 loc1)
      (app3 (Ref fc0 (TyCon 3) badCar) loc3 loc2 loc1)))))
    (DCon 0 4 Nothing) [badCar] False totOK
  -- Rules: Positive
  rRevRev <- mkN "r_rev_rev"
  addRealDef rRevRev (piB erased tType (piB top (tList loc0)
    (eqTm (tList loc1) (app2 (Ref fc0 Func revFn) loc1 (app2 (Ref fc0 Func revFn) loc1 loc0)) loc0)))
    (dummyPM [x0, x1]) [revFn, listTy] False totOK
  rRenamedCar <- mkN "r_renamed_carrier"
  addRealDef rRenamedCar (piB erased tType (piB top loc0
    (app3 (Ref fc0 (TyCon 3) goodCar) loc1 (app2 (Ref fc0 Func idFn) loc1 loc0) loc0)))
    (dummyPM [x0, x1]) [idFn, goodCar] False totOK
  rLinRev <- mkN "r_lin_rev"
  addRealDef rLinRev (piB erased tType (piB linear (tList loc0)
    (eqTm (tList loc1) (app2 (Ref fc0 Func revFn) loc1 (app2 (Ref fc0 Func revFn) loc1 loc0)) loc0)))
    (dummyPM [x0, x1]) [revFn, listTy] False totOK
  rKeepFirst <- mkN "r_keep_first"
  addRealDef rKeepFirst (piB erased tType (piB erased tType (piB top loc1 (piB top loc1
    (eqTm loc3 (app4 (Ref fc0 Func keepFn) loc3 loc2 loc1 loc0) loc1)))))
    (dummyPM [x0, x1, x2, x3]) [keepFn] False totOK
  -- Joinable overlap pair: f (f x) = f x, f Z = Z
  rJoin1 <- mkN "r_join_idem"; rJoin2 <- mkN "r_join_zero"
  addRealDef rJoin1 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) (App fc0 (Ref fc0 Func fFn) loc0)) (App fc0 (Ref fc0 Func fFn) loc0)))
    (dummyPM [x0]) [fFn, natTy] False totOK
  addRealDef rJoin2 (eqTm tNat (App fc0 (Ref fc0 Func fFn) (Ref fc0 (DataCon 0 0) zCon)) (Ref fc0 (DataCon 0 0) zCon))
    (dummyPM []) [fFn, zCon, natTy] False totOK
  -- Rules: Negative
  rCond <- mkN "r_conditional"
  addRealDef rCond (piB top tBool (piB erased (eqTm tBool (App fc0 (Ref fc0 Func flipFn) loc0) loc0)
    (eqTm tBool (App fc0 (Ref fc0 Func flipFn) loc1) loc1)))
    (dummyPM [x0, x1]) [flipFn, boolTy] False totOK
  rAbsentEr <- mkN "r_absent_erased"
  addRealDef rAbsentEr (piB erased tNat (piB top tBool
    (eqTm tBool (App fc0 (Ref fc0 Func flipFn) (App fc0 (Ref fc0 Func flipFn) loc0)) loc0)))
    (dummyPM [x0, x1]) [flipFn, boolTy, natTy] False totOK
  rBadCar <- mkN "r_forged_carrier"
  addRealDef rBadCar (piB erased tType (piB top loc0
    (app3 (Ref fc0 (TyCon 3) badCar) loc1 (app2 (Ref fc0 Func idFn) loc1 loc0) loc0)))
    (dummyPM [x0, x1]) [idFn, badCar] False totOK
  rHet <- mkN "r_hetero"
  addRealDef rHet (piB top tNat (app4 (Ref fc0 (TyCon 4) hetTyCon) tNat tNat (App fc0 (Ref fc0 Func fFn) loc0) loc0))
    (dummyPM [x0]) [fFn, natTy] False totOK
  rTySpec <- mkN "r_type_specialized"
  addRealDef rTySpec (piB top tNat (eqTm tNat (app2 (Ref fc0 Func idFn) tNat loc0) loc0))
    (dummyPM [x0]) [idFn, natTy] False totOK
  rLinDup <- mkN "r_lin_dup"
  addRealDef rLinDup (piB linear tNat (eqTm (tPair tNat tNat) (App fc0 (Ref fc0 Func dupFn) loc0)
    (app2 (Ref fc0 (DataCon 1 2) natPairCon) loc0 loc0)))
    (dummyPM [x0]) [dupFn, natPairCon, pairTy, natTy] False totOK
  rLinDrop <- mkN "r_lin_drop"
  addRealDef rLinDrop (piB linear tNat (eqTm tNat (App fc0 (Ref fc0 Func dropFn) loc0) (Ref fc0 (DataCon 0 0) zCon)))
    (dummyPM [x0]) [dropFn, zCon, natTy] False totOK
  rAffDup <- mkN "r_affine_dup"
  addRealDef rAffDup (piB top tNat (eqTm (tPair tNat tNat) (App fc0 (Ref fc0 Func dupFn) loc0)
    (app2 (Ref fc0 (DataCon 1 2) natPairCon) loc0 loc0)))
    (dummyPM [x0]) [dupFn, natPairCon, pairTy, natTy] False totOK
  rUntrusted <- mkN "r_escape_proof"
  addRealDef rUntrusted (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) loc0) loc0))
    (dummyPM [x0]) [fFn, natTy] True totOK
  rPartial <- mkN "r_partial_proof"
  addRealDef rPartial (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) loc0) loc0))
    (dummyPM [x0]) [fFn, natTy] False totPartial
  rImpureDiv <- mkN "r_impure_div"
  addRealDef rImpureDiv (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func badDivFn) loc0) loc0))
    (dummyPM [x0]) [badDivFn, natTy] False totOK
  rImpureFor <- mkN "r_impure_foreign"
  addRealDef rImpureFor (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func forFn) loc0) loc0))
    (dummyPM [x0]) [forFn, natTy] False totOK
  rHO <- mkN "r_higher_order"
  addRealDef rHO (piB top (piB top tNat tNat) (eqTm (piB top tNat tNat) (App fc0 (Ref fc0 Func hoFn) loc0) loc0))
    (dummyPM [x0]) [hoFn, natTy] False totOK
  rExpand <- mkN "r_expand"
  addRealDef rExpand (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) loc0) (App fc0 (Ref fc0 Func gFn) (App fc0 (Ref fc0 Func gFn) loc0))))
    (dummyPM [x0]) [fFn, gFn, natTy] False totOK
  rPrec1 <- mkN "r_prec_fg"; rPrec2 <- mkN "r_prec_gf"
  addRealDef rPrec1 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) loc0) (App fc0 (Ref fc0 Func gFn) loc0)))
    (dummyPM [x0]) [fFn, gFn, natTy] False totOK
  addRealDef rPrec2 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func gFn) loc0) (App fc0 (Ref fc0 Func fFn) loc0)))
    (dummyPM [x0]) [fFn, gFn, natTy] False totOK
  rOv1 <- mkN "r_ov_fg"; rOv2 <- mkN "r_ov_gh"
  addRealDef rOv1 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) (App fc0 (Ref fc0 Func gFn) loc0)) (App fc0 (Ref fc0 Func aFn) loc0)))
    (dummyPM [x0]) [fFn, gFn, aFn, natTy] False totOK
  addRealDef rOv2 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func gFn) (App fc0 (Ref fc0 Func hFn) loc0)) (App fc0 (Ref fc0 Func bFn) loc0)))
    (dummyPM [x0]) [gFn, hFn, bFn, natTy] False totOK
  -- Live Defs dense K12 re-entry cycle: reHead -> v0 -> K12 -> reHead
  reHead <- mkN "re_lhs_head"
  kNodes <- traverse (\i => mkN ("re_k" ++ show i)) [0..11]
  addRealDef reHead (piB top tNat tNat) (dummyPM [x0]) [natTy] False totOK
  let addChain : List Name -> Core ()
      addChain [] = pure ()
      addChain [lastN] = addRealDef lastN (piB top tNat tNat) (dummyPM [x0]) [natTy, reHead] False totOK
      addChain (x :: rest) = addRealDef x (piB top tNat tNat) (dummyPM [x0]) (natTy :: rest) False totOK >> addChain rest
  addChain kNodes
  rDefsK12 <- mkN "r_defs_k12_reentry"
  let v0N = fromMaybe reHead (head' kNodes)
  addRealDef rDefsK12 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func reHead) loc0) (App fc0 (Ref fc0 Func v0N) loc0)))
    (dummyPM [x0]) [reHead, v0N, natTy] False totOK
  -- Live Defs 65-equation deep overlap, nested-subterm overlap, deep joinable, & deep disjoint rules
  rDeepOv1 <- mkN "r_deep63_ov1"; rDeepOv2 <- mkN "r_deep63_ov2"
  addRealDef rDeepOv1 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) (nestSTerm sCon 63 loc0)) (App fc0 (Ref fc0 Func aFn) loc0)))
    (dummyPM [x0]) [fFn, aFn, sCon, natTy] False totOK
  addRealDef rDeepOv2 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) (nestSTerm sCon 63 loc0)) (App fc0 (Ref fc0 Func bFn) loc0)))
    (dummyPM [x0]) [fFn, bFn, sCon, natTy] False totOK
  rDeepSub1 <- mkN "r_deep63_sub1"; rDeepSub2 <- mkN "r_deep63_sub2"
  addRealDef rDeepSub1 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) (App fc0 (Ref fc0 Func gFn) (nestSTerm sCon 63 loc0))) (App fc0 (Ref fc0 Func aFn) loc0)))
    (dummyPM [x0]) [fFn, gFn, aFn, sCon, natTy] False totOK
  addRealDef rDeepSub2 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func gFn) (nestSTerm sCon 63 loc0)) (App fc0 (Ref fc0 Func bFn) loc0)))
    (dummyPM [x0]) [gFn, bFn, sCon, natTy] False totOK
  rDeepJ1 <- mkN "r_deep63_join_step"; rDeepJ2 <- mkN "r_deep63_join_zero63"; rDeepJ3 <- mkN "r_deep63_join_zero"
  addRealDef rDeepJ1 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) (nestSTerm sCon 63 loc0)) (App fc0 (Ref fc0 Func fFn) loc0)))
    (dummyPM [x0]) [fFn, sCon, natTy] False totOK
  addRealDef rDeepJ2 (eqTm tNat (App fc0 (Ref fc0 Func fFn) (nestSTerm sCon 63 (Ref fc0 (DataCon 0 0) zCon))) (Ref fc0 (DataCon 0 0) zCon))
    (dummyPM []) [fFn, sCon, zCon, natTy] False totOK
  addRealDef rDeepJ3 (eqTm tNat (App fc0 (Ref fc0 Func fFn) (Ref fc0 (DataCon 0 0) zCon)) (Ref fc0 (DataCon 0 0) zCon))
    (dummyPM []) [fFn, zCon, natTy] False totOK
  rDeepDj1 <- mkN "r_deep63_disj_z"; rDeepDj2 <- mkN "r_deep63_disj_sy"
  addRealDef rDeepDj1 (eqTm tNat (App fc0 (Ref fc0 Func fFn) (nestSTerm sCon 63 (Ref fc0 (DataCon 0 0) zCon))) (App fc0 (Ref fc0 Func aFn) (Ref fc0 (DataCon 0 0) zCon)))
    (dummyPM []) [fFn, aFn, sCon, zCon, natTy] False totOK
  addRealDef rDeepDj2 (piB top tNat (eqTm tNat (App fc0 (Ref fc0 Func fFn) (nestSTerm sCon 64 loc0)) (App fc0 (Ref fc0 Func bFn) loc0)))
    (dummyPM [x0]) [fFn, bFn, sCon, natTy] False totOK
  -- Run all admission checks
  resRev   <- admitRuleSet [rRevRev]
  resRen   <- admitRuleSet [rRenamedCar]
  resLin   <- admitRuleSet [rLinRev]
  resKeep  <- admitRuleSet [rKeepFirst]
  resJ12   <- admitRuleSet [rJoin1, rJoin2]
  resJ21   <- admitRuleSet [rJoin2, rJoin1]
  resCond  <- admitRuleSet [rCond]
  resAbs   <- admitRuleSet [rAbsentEr]
  resBadC  <- admitRuleSet [rBadCar]
  resHet   <- admitRuleSet [rHet]
  resSpec  <- admitRuleSet [rTySpec]
  resLDup  <- admitRuleSet [rLinDup]
  resLDrp  <- admitRuleSet [rLinDrop]
  resADup  <- admitRuleSet [rAffDup]
  resEsc   <- admitRuleSet [rUntrusted]
  resPart  <- admitRuleSet [rPartial]
  resDiv   <- admitRuleSet [rImpureDiv]
  resFor   <- admitRuleSet [rImpureFor]
  resHO    <- admitRuleSet [rHO]
  resExp   <- admitRuleSet [rExpand]
  resCyc   <- admitRuleSet [rPrec1, rPrec2]
  resOv    <- admitRuleSet [rOv1, rOv2]
  resK12D  <- admitRuleSet [rDefsK12]
  resDeepOv  <- admitRuleSet [rDeepOv1, rDeepOv2]
  resDeepSub <- admitRuleSet [rDeepSub1, rDeepSub2]
  resDeepJ1  <- admitRuleSet [rDeepJ1, rDeepJ2, rDeepJ3]
  resDeepJ2  <- admitRuleSet [rDeepJ3, rDeepJ2, rDeepJ1]
  resDeepDj  <- admitRuleSet [rDeepDj1, rDeepDj2]
  -- Imported-authority refusal witnesses (effort2.TrzgkpAF B4/A5 reproducer + local positive control)
  modLocalId <- intern "LocalMod"; modLawsId <- intern "Laws"; modActId <- intern "Actions"
  let modLocal = unsafeFoldModuleIdent [modLocalId]
      modLaws  = unsafeFoldModuleIdent [modLawsId]
      modAct   = unsafeFoldModuleIdent [modActId]
      fcLocal  = MkFC (PhysicalIdrSrc modLocal) (1, 0) (1, 10)
      fcLaws   = MkFC (PhysicalIdrSrc modLaws) (1, 0) (1, 10)
      fcAct    = MkFC (PhysicalIdrSrc modAct) (1, 0) (1, 10)
  actPass  <- (\i => NS (miAsNamespace modAct) (UN (Basic i))) <$> intern "passthrough"
  lawsRule <- (\i => NS (miAsNamespace modLaws) (UN (Basic i))) <$> intern "rule"
  locCross <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "crossRule"
  locWrap  <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "wrapPass"
  locTrans <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "transRule"
  locPure  <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "localIdem"
  locOkR   <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "localOkRule"
  subNS    <- mkNS ["Actions", "Sub"]
  actSubFn <- (\i => NS subNS (UN (Basic i))) <$> intern "nestedPass"
  locWrapS <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "wrapNested"
  locNestR <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "nestedImpRule"
  addDefAt fcAct actPass (piB top tInt (piB top tInt tInt)) (dummyPM [x0, x1]) [] False totOK
  addDefAt fc0 actSubFn (piB top tInt (piB top tInt tInt)) (dummyPM [x0, x1]) [] False totOK
  addDefAt fcLaws lawsRule (piB top tInt (piB top tInt (eqTm tInt (app2 (Ref fcLaws Func actPass) loc1 loc0) loc1)))
    (dummyPM [x0, x1]) [actPass] False totOK
  addDefAt fcLocal locCross (piB top tInt (piB top tInt (eqTm tInt (app2 (Ref fcLocal Func actPass) loc1 loc0) loc1)))
    (dummyPM [x0, x1]) [actPass] False totOK
  addDefAt fcLocal locWrap (piB top tInt (piB top tInt tInt)) (dummyPM [x0, x1]) [actPass] False totOK
  addDefAt fcLocal locTrans (piB top tInt (piB top tInt (eqTm tInt (app2 (Ref fcLocal Func locWrap) loc1 loc0) loc1)))
    (dummyPM [x0, x1]) [locWrap, lawsRule] False totOK
  addDefAt fcLocal locWrapS (piB top tInt (piB top tInt tInt)) (dummyPM [x0, x1]) [actSubFn] False totOK
  addDefAt fcLocal locNestR (piB top tInt (piB top tInt (eqTm tInt (app2 (Ref fcLocal Func locWrapS) loc1 loc0) loc1)))
    (dummyPM [x0, x1]) [locWrapS] False totOK
  addDefAt fcLocal locPure (piB top tInt tInt) (dummyPM [x0]) [] False totOK
  addDefAt fcLocal locOkR (piB top tInt (eqTm tInt (App fcLocal (Ref fcLocal Func locPure) (App fcLocal (Ref fcLocal Func locPure) loc0)) (App fcLocal (Ref fcLocal Func locPure) loc0)))
    (dummyPM [x0]) [locPure] False totOK
  update Ctxt ({ allImported $= ([MkLoaded modLaws False (miAsNamespace modLaws) Nothing, MkLoaded modAct False (miAsNamespace modAct) Nothing] ++) })
  update LSt ({ userMods := [modLocal] })
  resImpStale <- admitRuleSet [lawsRule]
  resImpCross <- admitRuleSet [locCross]
  resImpTrans <- admitRuleSet [locTrans]
  resImpNest  <- admitRuleSet [locNestR]
  resLocOk    <- admitRuleSet [locOkR]
  absent <- mkN "absentDependency"
  missing <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "viaAbsent"
  addDefAt fcLocal missing (piB top tInt (eqTm tInt (App fcLocal (Ref fcLocal Func locPure) loc0) loc0))
    (dummyPM [x0]) [locPure, absent] False totOK
  rejectsMissing <- admitRuleSet [missing]
  let foreignRule : String -> Def -> Core Bool
      foreignRule root def = do
        ns <- mkNS [root, "External"]
        let mi = nsAsModuleIdent ns
        dep <- (\i => NS ns (UN (Basic i))) <$> intern "Pulse"
        rule <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern ("via" ++ root)
        addDefAt (MkFC (PhysicalIdrSrc mi) (1, 0) (1, 1)) dep tType def [] False totOK
        update Ctxt ({ allImported $= (MkLoaded mi False ns Nothing ::) })
        addDefAt fcLocal rule (piB top tInt (eqTm tInt (App fcLocal (Ref fcLocal Func locPure) loc0) loc0))
          (dummyPM [x0]) [locPure, dep] False totOK
        isImportedAuth <$> admitRuleSet [rule]
  badPrelude <- foreignRule "Prelude" (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just []) Nothing)
  badBuiltin <- foreignRule "Builtin" (dummyPM [])
  -- Type-only external binder & local wrapper datatype smuggling external type (refersToM is empty on both)
  extTyNS <- mkNS ["Other", "Opaque"]
  let extTyMI = nsAsModuleIdent extTyNS
      fcExtTy = MkFC (PhysicalIdrSrc extTyMI) (1, 0) (1, 1)
  extOpaque <- (\i => NS extTyNS (UN (Basic i))) <$> intern "Opaque"
  addDefAt fcExtTy extOpaque tType (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just []) Nothing) [] False totOK
  update Ctxt ({ allImported $= (MkLoaded extTyMI False extTyNS Nothing ::) })
  let tExtOp : {0 vs : Scope} -> Term vs
      tExtOp = Ref fcExtTy (TyCon 0) extOpaque
  locIdOp <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "idOpaque"
  locTyOnlyR <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "tyOnlyExtRule"
  addDefAt fcLocal locIdOp (piB top tExtOp tExtOp) (dummyPM [x0]) [] False totOK
  addDefAt fcLocal locTyOnlyR (piB top tExtOp (eqTm tExtOp (App fcLocal (Ref fcLocal Func locIdOp) loc0) loc0))
    (dummyPM [x0]) [locIdOp] False totOK
  badTyOnly <- isImportedAuth <$> admitRuleSet [locTyOnlyR]
  locWrapT <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "LocalWrap"
  locWrapC <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "MkLocalWrap"
  locIdW   <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "idWrap"
  locWrapR <- (\i => NS (miAsNamespace modLocal) (UN (Basic i))) <$> intern "wrapExtRule"
  addDefAt fcLocal locWrapT tType (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just [locWrapC]) Nothing) [] False totOK
  addDefAt fcLocal locWrapC (piB top tExtOp (Ref fcLocal (TyCon 0) locWrapT)) (DCon 0 1 Nothing) [] False totOK
  addDefAt fcLocal locIdW (piB top (Ref fcLocal (TyCon 0) locWrapT) (Ref fcLocal (TyCon 0) locWrapT)) (dummyPM [x0]) [] False totOK
  addDefAt fcLocal locWrapR (piB top (Ref fcLocal (TyCon 0) locWrapT)
    (eqTm (Ref fcLocal (TyCon 0) locWrapT) (App fcLocal (Ref fcLocal Func locIdW) loc0) loc0))
    (dummyPM [x0]) [locIdW] False totOK
  badWrapExt <- isImportedAuth <$> admitRuleSet [locWrapR]
  let permSame = case (resJ12, resJ21) of
        (Right s1, Right s2) => admittedRuleNames s1 == admittedRuleNames s2 && length (admittedRuleNames s1) == 2
        _ => False
      deepJoinSame = case (resDeepJ1, resDeepJ2) of
        (Right s1, Right s2) => admittedRuleNames s1 == admittedRuleNames s2 && length (admittedRuleNames s1) == 3
        _ => False
  -- Runtime FnBuilder single-callback witnesses (ExprPos, TailPos, Boundaries, Eval Order, Types)
  let dummyHooks = MkRewriteHooks (\_, _, _ => ok (Just (MkFnInfo 99 "unused" [] TUnit))) (\_, _, _ => ok Nothing)
      listSumInfo = MkSumInfo 0 listTy [MkCtorInfo 0 zCon 0 0 [] [] False] False
      closSumInfo = MkSumInfo 1 pairTy [MkCtorInfo 1 pairCon 0 1 [False] [TClosure 0] False] False
  update LSt ({ sumInfos := IntMap.insert 0 listSumInfo (IntMap.insert 1 closSumInfo IntMap.empty) })
  let revInfo = MkFnInfo 1 "idr_rev" [(TSum 0, Owned)] (TSum 0)
      crashInfo = MkFnInfo 2 "idr_crash_first" [] (TSum 0)
      exitInfo = MkFnInfo 3 "idr_exit_second" [] (TSum 0)
  sc <- do
      Right rsRev  <- pure resRev  | Left _ => pure allFalseSites
      Right rsKeep <- pure resKeep | Left _ => pure allFalseSites
      Right rsRen  <- pure resRen  | Left _ => pure allFalseSites
      Right rsJoin <- pure resJ12  | Left _ => pure allFalseSites
      ([xsUid], bInit) <- pure (initFnBuilder "test_rev" [(TSum 0, Owned)] (TSum 0))
        | _ => pure allFalseSites
      Right (uInner, bMid) <- pure (emitCall (MkLoc "test" 1 1) revInfo [xsUid] bInit)
        | Left _ => pure allFalseSites
      let act0 = recordPureCall uInner revFn [tInt] [SAStatic tInt] [xsUid] (TSum 0) emptyActive
          siteOk = MkRewriteSite fc0 revFn [tInt] [SAStatic tInt] [uInner] (TSum 0)
          siteBadTy = MkRewriteSite fc0 revFn [tBool] [SAStatic tBool] [uInner] (TSum 0)
          siteRepChg = MkRewriteSite fc0 revFn [tInt] [SAStatic tInt] [uInner] TBig
      Right rE <- tryCheckedRewrite ExprPos rsRev dummyHooks act0 siteOk bMid | Left _ => pure allFalseSites
      Right rT <- tryCheckedRewrite TailPos rsRev dummyHooks act0 siteOk bMid | Left _ => pure allFalseSites
      let okE = case rE of Just ((u, _), _) => u == xsUid; Nothing => False
          okT = case rT of
            Just ((YieldValue u, bEnd), _) => u == xsUid && isRightE (finishRoot (YieldValue u, bEnd))
            _ => False
      bChecks <- traverse (\bk => tryCheckedRewrite ExprPos rsRev dummyHooks (crossBoundary bk act0) siteOk bMid)
                   [BRegion, BGuard, BReset, BSuspension, BBorrow, BEffect]
      let okB = all (\case Right Nothing => True; _ => False) bChecks
      Right rAlt <- tryCheckedRewrite ExprPos rsRev dummyHooks act0 siteBadTy bMid | Left _ => pure allFalseSites
      Right rRep <- tryCheckedRewrite ExprPos rsRev dummyHooks act0 siteRepChg bMid | Left _ => pure allFalseSites
      -- Post-specialization higher-order closure rejection on polymorphic id rule
      okHO <- case initFnBuilder "test_clos" [(TSum 1, Owned)] (TSum 1) of
        ([clUid], bClos) => do
          let siteClos = MkRewriteSite fc0 idFn [tInt] [SAStatic tInt] [clUid] (TSum 1)
          Right rHO <- tryCheckedRewrite ExprPos rsRen dummyHooks emptyActive siteClos bClos | Left _ => pure False
          pure (isNothing rHO)
        _ => pure False
      -- Strict CBV order: crash before exit & unused divergent arg remain emitted in exact order before YieldValue
      let (_, bOrd0) = initFnBuilder "test_order" [] (TSum 0)
      Right (uCrash, bOrd1) <- pure (emitCall (MkLoc "test" 2 1) crashInfo [] bOrd0) | Left _ => pure allFalseSites
      Right (uExit, bOrd2)  <- pure (emitCall (MkLoc "test" 3 1) exitInfo [] bOrd1)  | Left _ => pure allFalseSites
      let siteKeep = MkRewriteSite fc0 keepFn [tInt, tInt] [SAStatic tInt, SAStatic tInt] [uCrash, uExit] (TSum 0)
      Right rOrdT <- tryCheckedRewrite TailPos rsKeep dummyHooks emptyActive siteKeep bOrd2 | Left _ => pure allFalseSites
      let okOrd = case rOrdT of
            Just ((YieldValue u, bFin), _) => case finishRoot (YieldValue u, bFin) of
              Right fg => case fg.regions of
                [rgn] => u == uCrash && rgn.stmts == [uCrash, uExit]
                _ => False
              Left _ => False
            _ => False
      rw <- newRef RW (initRewriteSession rsRev)
      let ts = [tInt, Erased fc0 Placeholder]
          sas = [SAStatic tInt]
      Right () <- recordSessionCall rw uInner revFn ts sas LNil [xsUid] (TSum 0) bMid | Left _ => pure allFalseSites
      Right expr <- runSessionRewrite ExprPos rw dummyHooks fc0 revFn ts sas LNil [uInner] (TSum 0) bMid | Left _ => pure allFalseSites
      Right extra <- runSessionRewrite TailPos rw dummyHooks fc0 revFn ts (sas ++ [SARuntime Nothing]) LNil [uInner] (TSum 0) bMid | Left _ => pure allFalseSites
      Right tail <- runSessionRewrite TailPos rw dummyHooks fc0 revFn ts sas LNil [uInner] (TSum 0) bMid | Left _ => pure allFalseSites
      let session = case (expr, tail) of
            (Just (x, _), Just (YieldValue y, _)) => x == xsUid && y == xsUid
            _ => False
      -- 0-field constructor (emitted via emitConst/CAtom without pushing to stepsRev) preserves an earlier active call
      let zCtor = MkCtorInfo 0 zCon 0 0 [] [] False
          fInfo = MkFnInfo 4 "idr_f" [(TSum 0, Owned)] (TSum 0)
          zHooks = MkRewriteHooks (\_, fn, _ => ok (if fn == fFn then Just fInfo else Nothing))
                                  (\_, cn, _ => ok (if cn == zCon then Just zCtor else Nothing))
      rwZ <- newRef RW (initRewriteSession rsJoin)
      ([nUid], bZ0) <- pure (initFnBuilder "test_zcon" [(TSum 0, Owned)] (TSum 0))
        | _ => pure allFalseSites
      Right (uCall, bZ1) <- pure (emitCall (MkLoc "test" 4 1) fInfo [nUid] bZ0) | Left _ => pure allFalseSites
      Right () <- recordSessionCall rwZ uCall fFn [Erased fc0 Placeholder] [] LNil [nUid] (TSum 0) bZ1 | Left _ => pure allFalseSites
      Right (uZ, bZ2) <- pure (emitCon (MkLoc "test" 5 1) zCtor [] bZ1) | Left _ => pure allFalseSites
      Right () <- recordSessionCon rwZ uZ zCon [] LNil [] (TSum 0) bZ2 | Left _ => pure allFalseSites
      Right rZ <- runSessionRewrite ExprPos rwZ zHooks fc0 fFn [Ref fc0 (DataCon 0 0) zCon] [] LNil [uZ] (TSum 0) bZ2
        | Left _ => pure allFalseSites
      Right rPrev <- runSessionRewrite ExprPos rwZ zHooks fc0 fFn [Erased fc0 Placeholder] [] LNil [uCall] (TSum 0) bZ2
        | Left _ => pure allFalseSites
      let zeroConOk = isJust rZ && isJust rPrev
      pure (MkSiteChecks okE okT okB (isNothing rAlt) (isNothing rRep) okHO okOrd session (isNothing extra) zeroConOk)
  pure $ checkCase "W2-pos1 direct Builtin.Equal rev(rev(xs))=xs admitted" (isRightE resRev)
       $ checkCase "W2-pos2 renamed authenticated wrapper carrier admitted" (isRightE resRen)
       $ checkCase "W2-pos3 Rig1 linear conservation admitted" (isRightE resLin)
       $ checkCase "W2-pos4 affine drop rule keepFirst admitted" (isRightE resKeep)
       $ checkCase "W2-pos5 joinable overlap + rule permutation invariance" permSame
       $ checkCase "W2-pos6 live Defs 65-eq deep joinable overlap + permutation invariance" deepJoinSame
       $ checkCase "W2-pos7 live Defs 65-eq deep disjointness f(S^63 Z) vs f(S^63 (S y)) admitted" (isRightE resDeepDj)
       $ checkCase "W2-pos8 freshly elaborated local module rule admitted with external imports present" (isRightE resLocOk)
       $ checkCase "W2-neg1 P0.1 conditional equality premise rejected" (isRejectKind (RjConditionalPremise 1) resCond)
       $ checkCase "W2-neg2 absent erased premise rejected" (isRejectKind (RjAbsentPremise 0) resAbs)
       $ checkCase "W2-neg3 P0.2 forged reflexive carrier rejected" (isRejectKind RjInvalidCarrier resBadC)
       $ checkCase "W2-neg4 heterogeneous (~=~) carrier rejected" (isRejectKind RjInvalidCarrier resHet)
       $ checkCase "W2-neg5 type-specialized id {a=Nat} rejected" (isRejectKind (RjTypeSpecialized 0) resSpec)
       $ checkCase "W2-neg6a Rig1 linear duplication rejected" (isRejectKind (RjLinearViolation 0 2) resLDup)
       $ checkCase "W2-neg6b Rig1 linear drop rejected" (isRejectKind (RjLinearViolation 0 0) resLDrp)
       $ checkCase "W2-neg7 RigW non-affine duplication rejected" (isRejectKind (RjNonAffineRHS 0 2) resADup)
       $ checkCase "W2-neg8a escape-hatch proof rejected by Audit" (isRejectKind RjUntrustedProof resEsc)
       $ checkCase "W2-neg8b partial/non-terminating proof rejected by Audit" (isRejectKind RjUntrustedProof resPart)
       $ checkCase "W2-neg9a crashing primitive Div head rejected" (isRejectKind (RjImpureHead divPrim) resDiv)
       $ checkCase "W2-neg9b foreign head rejected by Audit" (isRejectKind RjUntrustedProof resFor)
       $ checkCase "W2-neg10 higher-order binder rejected" (isRejectKind (RjHigherOrderVar 0) resHO)
       $ checkCase "W2-neg11 expanding rule weight rejected" (isRejectKind (RjWorkExpansion 2 3) resExp)
       $ checkCase "W2-neg12 precedence cycle rejected" (isPrecCycle resCyc)
       $ checkCase "W2-neg13 unjoinable critical-pair overlap rejected" (isUnjoinable resOv)
       $ checkCase "W2-neg14 live Defs dense K12 re-entry cycle rejected" (isRejectKind (RjReentryCycle reHead) resK12D)
       $ checkCase "W2-neg15 live Defs 65-eq deep overlap f(S^63 x) vs f(S^63 y) rejected" (isUnjoinable resDeepOv)
       $ checkCase "W2-neg16 live Defs 65-eq nested-subterm deep overlap f(g(S^63 x)) vs g(S^63 y) rejected" (isUnjoinable resDeepSub)
       $ checkCase "W2-neg17 imported B4/A5 .ttc rule rejected (no imported rewrite authority)" (isImportedAuth resImpStale)
       $ checkCase "W2-neg18 cross-module/orphan local rule over imported head rejected" (isImportedAuth resImpCross)
       $ checkCase "W2-neg19 local rule transitively referencing imported proof/callee rejected" (isImportedAuth resImpTrans)
       $ checkCase "W2-neg21 external Prelude datatype confers no authority" badPrelude
       $ checkCase "W2-neg23 missing proof dependency rejected" (not (isRightE rejectsMissing))
       $ checkCase "W2-neg22 external Builtin function confers no authority" badBuiltin
       $ checkCase "W2-neg24 type-only external datatype binder rejected" badTyOnly
       $ checkCase "W2-neg25 local wrapper datatype over external type rejected" badWrapExt
       $ checkCase "W2-neg20 local rule reaching nested imported sub-namespace with EmptyFC rejected" (isImportedAuth resImpNest)
       $ checkCase "W5a FnBuilder ExprPos callback rewrites rev(rev(xs))->xs" sc.okE
       $ checkCase "W5b FnBuilder TailPos callback yields xs & passes finishRoot" sc.okT
       $ checkCase "W5c all 6 semantic boundaries block nested matching" sc.okB
       $ checkCase "W5d altered erased type arg {Int}/={Bool} refused" sc.okAlt
       $ checkCase "W5e representation mismatch TSum/TBig refused" sc.okRep
       $ checkCase "W5f post-spec nested closure type refused on poly id" sc.okHO
       $ checkCase "W5g strict CBV order preserved (crash before exit & drop kept in stmts)" sc.okOrd
       $ checkCase "W5h live expression and tail sessions skip ordinary runtime slots" sc.session
       $ checkCase "W5i excess specialization input refuses the rewrite" sc.extras
       $ checkCase "W5j 0-field constructor atom preserves active session and rewrites f Z -> Z" sc.zeroCon acc0

main : IO ()
main = do
  act <- coreRun runAll (\_ => pure (putStrLn "CORE_ERR" >> exitFailure)) pure
  (passed, failed) <- act
  putStrLn ("SUMMARY: passed=" ++ show passed ++ " failed=" ++ show failed)
  if failed == 0 then exitSuccess else exitFailure
  where
    runAll : Core (IO (Nat, Nat))
    runAll = do
      defs <- initDefs
      c <- newRef Ctxt defs
      s <- newRef Syn initSyntax
      Just buf <- coreLift (newBuffer 8) | Nothing => pure (pure (0, 1))
      let st0 = MkLowerState buf 0 empty NameMap.empty empty emptyClosTable 0 empty NameMap.empty empty empty NameMap.empty [] (MkFnScope True False Nothing Nothing False Nothing 0) empty NameMap.empty NameMap.empty empty NameMap.empty False empty empty empty empty noImports NameMap.empty NameMap.empty NameMap.empty NameMap.empty NameMap.empty NameMap.empty NameMap.empty
      ls <- newRef LSt st0
      r1 <- runPureWitnesses (pure (0, 0))
      runCompilerNativeWitnesses r1
