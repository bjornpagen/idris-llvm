-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract witnesses for `Front.Lower.CheckedRewrite` against live `main`
||| `Core.Context.Defs`, `Front.Lower.Audit.isProofTermTrusted`, `Front.Lower.FnSig`,
||| `Front.Builder`, `UOp.Arena`, and `UOp.Effects`.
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
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

------------------------------------------------------------------------
-- Fixture Builders for Real Core.Context.Defs & FnBuilder Witnesses
------------------------------------------------------------------------

fc0, fcMain : FC
fc0    = EmptyFC
fcMain = MkFC (PhysicalIdrSrc (nsAsModuleIdent mainNS)) (1, 0) (1, 1)
mkNSName : {auto c : Ref Ctxt Defs} -> Namespace -> String -> Core Name
mkNSName ns s = pure (NS ns (UN (Basic !(intern s))))
mkN : {auto c : Ref Ctxt Defs} -> String -> Core Name
mkN = mkNSName mainNS
eqTyCon, hetTyCon, reflCon : Name
eqTyCon  = NS builtinNS (knownUN KEqual)
hetTyCon = NS builtinNS (knownUN KHeteroEq)
reflCon  = NS builtinNS (knownUN KRefl)

addDefAt : {auto c : Ref Ctxt Defs} -> FC -> Name -> ClosedTerm -> Def -> List Name -> Bool -> Totality -> Core ()
addDefAt fc nm ty def refs esc tot =
  let refMap = foldl (\m, r => NameMap.insert r False m) NameMap.empty refs
      gd = MkGlobalDef fc nm ty NatSet.empty NatSet.empty NatSet.empty NatSet.empty
             top [] (specified Export) tot esc [] (Just refMap) False False True def [] OwnDefinition
  in ignore (addDef nm gd)
addRealDef : {auto c : Ref Ctxt Defs} -> Name -> ClosedTerm -> Def -> List Name -> Bool -> Totality -> Core ()
addRealDef = addDefAt fcMain
totOK, totPartial, totNonCov : Totality
totOK      = MkTotality IsTerminating IsCovering
totPartial = MkTotality (NotTerminating (RecPath [])) IsCovering
totNonCov  = MkTotality IsTerminating (MissingCases [])
x0, x1, x2, x3 : Name
x0 = MN (known Kx) 0; x1 = MN (known Kx) 1; x2 = MN (known Kx) 2; x3 = MN (known Kx) 3
dummyPM : Scope -> Def
dummyPM sc = PMDef defaultPI sc (LiveBody (STerm 0 (Erased fc0 Placeholder)) [] [])
addPM : {auto c : Ref Ctxt Defs} -> Name -> ClosedTerm -> Scope -> List Name -> Core ()
addPM nm ty sc refs = addRealDef nm ty (dummyPM sc) refs False totOK

piB : RigCount -> Term vs -> Term (MN (known Kx) 0 :: vs) -> Term vs
piB rig dom sc = Bind fc0 (MN (known Kx) 0) (Pi fc0 rig Explicit dom) sc
ap1 : Name -> Term vs -> Term vs
ap1 fn a = App fc0 (Ref fc0 Func fn) a
app2 : Term vs -> Term vs -> Term vs -> Term vs
app2 f a b = App fc0 (App fc0 f a) b
app3 : Term vs -> Term vs -> Term vs -> Term vs -> Term vs
app3 f a b c = App fc0 (app2 f a b) c
app4 : Term vs -> Term vs -> Term vs -> Term vs -> Term vs -> Term vs
app4 f a b c d = App fc0 (app3 f a b c) d
eqTm : Term vs -> Term vs -> Term vs -> Term vs
eqTm ty l r = app4 (Ref fc0 (TyCon 4) eqTyCon) ty ty l r
tType, tInt : Term vs
tType = TType fc0 (MN (known Kx) 0)
tInt  = PrimVal fc0 (PrT IntType)
loc0 : Term (a :: vs); loc0 = Local fc0 Nothing 0 First
loc1 : Term (a :: b :: vs); loc1 = Local fc0 Nothing 1 (Later First)
loc2 : Term (a :: b :: c :: vs); loc2 = Local fc0 Nothing 2 (Later (Later First))
loc3 : Term (a :: b :: c :: d :: vs); loc3 = Local fc0 Nothing 3 (Later (Later (Later First)))

checkCases : List (String, Bool) -> IO (Nat, Nat) -> IO (Nat, Nat)
checkCases [] acc = acc
checkCases ((label, ok) :: rest) acc = do
  (p, f) <- acc
  putStrLn ((if ok then "PASS: " else "FAIL: ") ++ label)
  checkCases rest (pure (if ok then (S p, f) else (p, S f)))
hasReject : (RejectKind -> Bool) -> Either RewriteReject a -> Bool
hasReject p (Left r)  = p r.rejectKind
hasReject _ (Right _) = False
isRejectKind : RejectKind -> Either RewriteReject a -> Bool
isRejectKind k = hasReject (== k)
isRightE : Either e a -> Bool
isRightE (Right _) = True
isRightE (Left _)  = False
nestSPat : Name -> Nat -> FOPat -> FOPat
nestSPat _ Z p = p
nestSPat sNm (S k) p = pCon sNm [] [nestSPat sNm k p]
nestSTerm : Name -> Nat -> Term vs -> Term vs
nestSTerm _ Z t = t
nestSTerm sNm (S k) t = App fc0 (Ref fc0 (DataCon 1 1) sNm) (nestSTerm sNm k t)

------------------------------------------------------------------------
-- 1. Pure Graph, Unification, Purity, First-Order & Boundary Witnesses
------------------------------------------------------------------------

expectedPureCount, expectedAdmCount, expectedW5Count, expectedTotalCount : Nat
expectedPureCount = 11; expectedAdmCount = 40; expectedW5Count = 16; expectedTotalCount = 67

w5Labels : List String
w5Labels =
  [ "W5a FnBuilder ExprPos callback rewrites rev(rev(xs))->xs"
  , "W5b FnBuilder TailPos callback yields xs & passes finishRoot"
  , "W5c all explicit semantic boundaries block nested matching"
  , "W5d altered erased type arg {Int}/={Bool} refused"
  , "W5e representation mismatch TSum/TBig refused"
  , "W5h live expression and tail sessions skip ordinary runtime slots"
  , "W5i excess specialization input refuses the rewrite"
  , "W5m live IO/wait/exit/guard/region & borrow/reset/suspension boundaries refused by kernel"
  , "W5p semantic Name identity refuses same-leaf cross-namespace match"
  , "W5f post-spec nested closure type refused on poly id"
  , "W5g strict CBV order preserved (keepFirst retains [crash, exit] in order)"
  , "W5l first-observable-event producer preserved before second event under keepSecond drop"
  , "W5n borrow-mode RHS callee rejected without evidence"
  , "W5o real RHS substitution peel->mirror in ExprPos & TailPos with exact RewriteStats"
  , "W5k three-rule critical pair normalizes f(f Z)->Z identically across order & rule-name priority"
  , "W5j 0-field constructor atom preserves active session and rewrites f Z -> Z"
  ]

failW5 : String -> Core (List (String, Bool))
failW5 reason = coreLift (putStrLn ("SETUP_FAIL(W5): " ++ reason)) >> pure (map (\l => (l, False)) w5Labels)
packW5 : List Bool -> List (String, Bool)
packW5 bs = if length bs == expectedW5Count then zip w5Labels bs else map (\l => (l, False)) w5Labels
dummyHooks : RewriteHooks
dummyHooks = MkRewriteHooks (\_, _, _ => ok (Just (MkFnInfo 99 "unused" [] TUnit))) (\_, _, _ => ok Nothing)
eaInt : ErasedArg
eaInt = MkErasedArg tInt (SAStatic tInt)

runPureWitnesses : {auto c : Ref Ctxt Defs} -> Core (List (String, Bool))
runPureWitnesses = do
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
      k12Catch = checkReentryGraph step 14 [ruleH] [(rNm, [rNm])]
      k12FailClosed = checkReentryGraph step 5 [ruleH] [(rNm, [rNm])]
      primBad = not (any id [primIsPureTotal (Div IntType), primIsPureTotal (Mod IntType),
                  primIsPureTotal StrHead, primIsPureTotal StrTail, primIsPureTotal StrIndex,
                  primIsPureTotal BelieveMe, primIsPureTotal Crash,
                  primIsPureTotal (Cast StringType IntType), primIsPureTotal (Cast DoubleType IntType),
                  primIsPureTotal (Cast IntType WorldType)])
      primGood = all id [primIsPureTotal (Add IntType), primIsPureTotal (Sub IntType),
                   primIsPureTotal (Mul IntType), primIsPureTotal (EQ IntType),
                   primIsPureTotal StrAppend, primIsPureTotal (Cast IntType IntegerType)]
      sums = IntMap.insert 0 (MkSumInfo 0 ruleH [MkCtorInfo 0 ruleH 0 0 [] [] False, MkCtorInfo 0 ruleH 1 2 [False, False] [TBig, TSum 0] False] False)
           $ IntMap.insert 1 (MkSumInfo 1 ruleH [MkCtorInfo 1 ruleH 0 1 [False] [TClosure 0] False] False)
           $ IntMap.insert 2 (MkSumInfo 2 ruleH [MkCtorInfo 2 ruleH 0 1 [False] [TSum 1] False] False) IntMap.empty
      foOk = all (isFirstOrderUOpTy sums) [TInt W64 Signed, TBig, TSum 0]
      foBad = not (any (isFirstOrderUOpTy sums) [TClosure 0, TMemo TBig, TIORef TBig, TIOArray TBig,
                TBuffer, TBuilder, THolePtr TBig, TReuseTok, TSum 1, TSum 2, TSum 999])
      loc1 = MkLoc "b" 1 1
      bInstrOk = boundaryOfInstr (InstExtCall (BuiltinCall SymIoPutStr)) == Just (BEffect effIO)
              && boundaryOfInstr (InstExtCall (BuiltinCall SymIoFileClose)) == Just (BEffect (joinEff effIO effWait))
              && boundaryOfInstr (InstExtCall (BuiltinCall SymExit)) == Just (BEffect effExit)
              && boundaryOfInstr InstDup == Just BBorrow
              && boundaryOfInstr (InstDrop DropFull) == Just BBorrow
              && boundaryOfInstr InstIsUnique == Just BBorrow
              && boundaryOfInstr (InstReset ReleaseFields) == Just BReset
              && boundaryOfInstr (InstReuse 0 0 RetagCell) == Just BReset
              && boundaryOfInstr (InstGuard GuardNonZero CrashDivisionByZero loc1) == Just BGuard
              && boundaryOfInstr (InstMemoDelay True 1) == Just BSuspension
              && boundaryOfInstr (InstMemoForce loc1) == Just BSuspension
              && isNothing (boundaryOfInstr (InstConst (CBits W64 Signed 0)))
  pF <- mkN "p_f"; pS <- mkN "p_S"; pZ <- mkN "p_Z"; pA <- mkN "p_a"; pB <- mkN "p_b"
  pR1 <- mkN "p_r_deep1"; pR2 <- mkN "p_r_deep2"; pD1 <- mkN "p_r_disj1"; pD2 <- mkN "p_r_disj2"
  let deepFx = pFun pF [] [nestSPat pS 63 (PVar 0)]
      deepFy = pFun pF [] [nestSPat pS 63 (PVar 2)]
      deepFZ = pFun pF [] [nestSPat pS 63 (pCon pZ [] [])]
      deepFSy = pFun pF [] [nestSPat pS 63 (pCon pS [] [PVar 2])]
      prOv1 = MkPatternRule pR1 deepFx (pFun pA [] [PVar 0]) 1
      prOv2 = MkPatternRule pR2 (pFun pF [] [nestSPat pS 63 (PVar 0)]) (pFun pB [] [PVar 0]) 1
      prDj1 = MkPatternRule pD1 deepFZ (pFun pA [] [pCon pZ [] []]) 0
      prDj2 = MkPatternRule pD2 (pFun pF [] [nestSPat pS 63 (pCon pS [] [PVar 0])]) (pFun pB [] [PVar 0]) 1
      isUnif : FOUnifyResult -> Bool
      isUnif (FOUnifyUnified _) = True; isUnif _ = False
      isUnk = hasReject (\case RjOverlapUnknown _ => True; _ => False)
      isUnj = hasReject (\case RjUnjoinableOverlap _ => True; _ => False)
  pure
    [ ("W1a dense K12 DAG (66 edges) re-entry cycle caught in <=14 pops", isRejectKind (RjReentryCycle ruleH) k12Catch)
    , ("W1b insufficient reachability budget fails closed (never partial)", hasReject (\case RjReachabilityIncomplete _ => True; _ => False) k12FailClosed)
    , ("W1c unifyFO f(S^63 x) vs f(S^63 y): budget 64 is Unknown, 65 is Unified", unifyFO 64 [(deepFx, deepFy)] == FOUnifyUnknown && isUnif (unifyFO 65 [(deepFx, deepFy)]))
    , ("W1d unifyFO f(S^63 Z) vs f(S^63 (S y)): budget 64 is Unknown, 65 is Disjoint", unifyFO 64 [(deepFZ, deepFSy)] == FOUnifyUnknown && unifyFO 65 [(deepFZ, deepFSy)] == FOUnifyDisjoint)
    , ("W1e checkPatternOverlaps rejects unify & norm Unknown fail-closed", isUnk (checkPatternOverlaps (\_, _ => 64) normBudgetFor [prOv1, prOv2]) && isUnk (checkPatternOverlaps (\_, _ => 64) normBudgetFor [prDj1, prDj2]) && isUnk (checkPatternOverlaps unifyBudgetFor (\_, _ => 0) [prOv1, prOv2]))
    , ("W1f size-derived unifyBudgetFor catches deep overlap & proves deep disjointness", isUnj (checkPatternOverlaps unifyBudgetFor normBudgetFor [prOv1, prOv2]) && isRightE (checkPatternOverlaps unifyBudgetFor normBudgetFor [prDj1, prDj2]))
    , ("W3a exhaustive PrimFn impure/crashing rejection", primBad)
    , ("W3b exhaustive PrimFn pure-total acceptance", primGood)
    , ("W4a post-spec first-order UOp scalar & recursive ADT accepted", foOk)
    , ("W4b post-spec closure/memo/IORef/nested-sum/unknown-sum rejected", foBad)
    , ("W4c boundaryOfInstr classifies IO/wait/exit/borrow/reset/guard/suspension from UOp.Effects", bInstrOk)
    ]

------------------------------------------------------------------------
-- 2. Live Core.Context.Defs Admission & Single-Kernel Witnesses
------------------------------------------------------------------------

runImportWitnesses : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                     {auto ls : Ref LSt LowerState} -> Core (List (String, Bool))
runImportWitnesses = do
  modLocalId <- intern "LocalMod"; modLawsId <- intern "Laws"; modActId <- intern "Actions"
  let modLocal = unsafeFoldModuleIdent [modLocalId]; nsLoc = miAsNamespace modLocal
      modLaws  = unsafeFoldModuleIdent [modLawsId];  modAct = unsafeFoldModuleIdent [modActId]
      fcLocal  = MkFC (PhysicalIdrSrc modLocal) (1, 0) (1, 10)
      fcLaws   = MkFC (PhysicalIdrSrc modLaws) (1, 0) (1, 10)
      fcAct    = MkFC (PhysicalIdrSrc modAct) (1, 0) (1, 10)
      isImp    = hasReject (\case RjImportedAuthority _ => True; _ => False)
  actPass  <- mkNSName (miAsNamespace modAct) "passthrough"; lawsRule <- mkNSName (miAsNamespace modLaws) "rule"
  locCross <- mkNSName nsLoc "crossRule"; locWrap <- mkNSName nsLoc "wrapPass"; locTrans <- mkNSName nsLoc "transRule"
  locPure  <- mkNSName nsLoc "localIdem"; locOkR <- mkNSName nsLoc "localOkRule"
  subNS    <- mkNS ["Actions", "Sub"]; actSubFn <- mkNSName subNS "nestedPass"
  locWrapS <- mkNSName nsLoc "wrapNested"; locNestR <- mkNSName nsLoc "nestedImpRule"
  let i2i : ClosedTerm; i2i = piB top tInt (piB top tInt tInt)
      eqPass : FC -> Name -> ClosedTerm
      eqPass fc fn = piB top tInt (piB top tInt (eqTm tInt (app2 (Ref fc Func fn) loc1 loc0) loc1))
  addDefAt fcAct actPass i2i (dummyPM [x0, x1]) [] False totOK
  addDefAt fc0 actSubFn i2i (dummyPM [x0, x1]) [] False totOK
  addDefAt fcLaws lawsRule (eqPass fcLaws actPass) (dummyPM [x0, x1]) [actPass] False totOK
  addDefAt fcLocal locCross (eqPass fcLocal actPass) (dummyPM [x0, x1]) [actPass] False totOK
  addDefAt fcLocal locWrap i2i (dummyPM [x0, x1]) [actPass] False totOK
  addDefAt fcLocal locTrans (eqPass fcLocal locWrap) (dummyPM [x0, x1]) [locWrap, lawsRule] False totOK
  addDefAt fcLocal locWrapS i2i (dummyPM [x0, x1]) [actSubFn] False totOK
  addDefAt fcLocal locNestR (eqPass fcLocal locWrapS) (dummyPM [x0, x1]) [locWrapS] False totOK
  addDefAt fcLocal locPure (piB top tInt tInt) (dummyPM [x0]) [] False totOK
  addDefAt fcLocal locOkR (piB top tInt (eqTm tInt (ap1 locPure (ap1 locPure loc0)) (ap1 locPure loc0))) (dummyPM [x0]) [locPure] False totOK
  update Ctxt ({ allImported $= ([MkLoaded modLaws False (miAsNamespace modLaws) Nothing, MkLoaded modAct False (miAsNamespace modAct) Nothing] ++) })
  update LSt ({ userMods := [modLocal] })
  resImpStale <- admitRuleSet [lawsRule]; resImpCross <- admitRuleSet [locCross]
  resImpTrans <- admitRuleSet [locTrans]; resImpNest  <- admitRuleSet [locNestR]; resLocOk <- admitRuleSet [locOkR]
  absent <- mkN "absentDependency"; missing <- mkNSName nsLoc "viaAbsent"
  addDefAt fcLocal missing (piB top tInt (eqTm tInt (ap1 locPure loc0) loc0)) (dummyPM [x0]) [locPure, absent] False totOK
  rejectsMissing <- admitRuleSet [missing]
  let foreignRule : String -> Def -> Core Bool
      foreignRule root def = do
        ns <- mkNS [root, "External"]; let mi = nsAsModuleIdent ns
        dep <- mkNSName ns "Pulse"; rule <- mkNSName nsLoc ("via" ++ root)
        addDefAt (MkFC (PhysicalIdrSrc mi) (1, 0) (1, 1)) dep tType def [] False totOK
        update Ctxt ({ allImported $= (MkLoaded mi False ns Nothing ::) })
        addDefAt fcLocal rule (piB top tInt (eqTm tInt (ap1 locPure loc0) loc0)) (dummyPM [x0]) [locPure, dep] False totOK
        isImp <$> admitRuleSet [rule]
  badPrelude <- foreignRule "Prelude" (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just []) Nothing)
  badBuiltin <- foreignRule "Builtin" (dummyPM [])
  extTyNS <- mkNS ["Other", "Opaque"]; let extTyMI = nsAsModuleIdent extTyNS; fcExtTy = MkFC (PhysicalIdrSrc extTyMI) (1, 0) (1, 1)
  extOpaque <- mkNSName extTyNS "Opaque"
  addDefAt fcExtTy extOpaque tType (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just []) Nothing) [] False totOK
  update Ctxt ({ allImported $= (MkLoaded extTyMI False extTyNS Nothing ::) })
  let tExtOp : {0 vs : Scope} -> Term vs; tExtOp = Ref fcExtTy (TyCon 0) extOpaque
  locIdOp <- mkNSName nsLoc "idOpaque"; locTyOnlyR <- mkNSName nsLoc "tyOnlyExtRule"
  addDefAt fcLocal locIdOp (piB top tExtOp tExtOp) (dummyPM [x0]) [] False totOK
  addDefAt fcLocal locTyOnlyR (piB top tExtOp (eqTm tExtOp (ap1 locIdOp loc0) loc0)) (dummyPM [x0]) [locIdOp] False totOK
  badTyOnly <- isImp <$> admitRuleSet [locTyOnlyR]
  locWrapT <- mkNSName nsLoc "LocalWrap"; locWrapC <- mkNSName nsLoc "MkLocalWrap"
  locIdW <- mkNSName nsLoc "idWrap"; locWrapR <- mkNSName nsLoc "wrapExtRule"
  let tWrap : {0 vs : Scope} -> Term vs; tWrap = Ref fcLocal (TyCon 0) locWrapT
  addDefAt fcLocal locWrapT tType (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just [locWrapC]) Nothing) [] False totOK
  addDefAt fcLocal locWrapC (piB top tExtOp tWrap) (DCon 0 1 Nothing) [] False totOK
  addDefAt fcLocal locIdW (piB top tWrap tWrap) (dummyPM [x0]) [] False totOK
  addDefAt fcLocal locWrapR (piB top tWrap (eqTm tWrap (ap1 locIdW loc0) loc0)) (dummyPM [x0]) [locIdW] False totOK
  badWrapExt <- isImp <$> admitRuleSet [locWrapR]
  pure
    [ ("W2-pos8 freshly elaborated local module rule admitted with external imports present", isRightE resLocOk)
    , ("W2-neg17 imported B4/A5 .ttc rule rejected (no imported rewrite authority)", isImp resImpStale)
    , ("W2-neg18 cross-module/orphan local rule over imported head rejected", isImp resImpCross)
    , ("W2-neg19 local rule transitively referencing imported proof/callee rejected", isImp resImpTrans)
    , ("W2-neg20 local rule reaching nested imported sub-namespace with EmptyFC rejected", isImp resImpNest)
    , ("W2-neg21 external Prelude datatype confers no authority", badPrelude)
    , ("W2-neg22 external Builtin function confers no authority", badBuiltin)
    , ("W2-neg23 missing proof dependency rejected", not (isRightE rejectsMissing))
    , ("W2-neg24 type-only external datatype binder rejected", badTyOnly)
    , ("W2-neg25 local wrapper datatype over external type rejected", badWrapExt) ]

runW5Rev : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto ls : Ref LSt LowerState} ->
           Name -> Name -> Either RewriteReject CheckedRuleSet -> Core (Either String (List Bool))
runW5Rev revFn boolTy resRev = do
  Right rsRev <- pure resRev | Left _ => pure (Left "admit_rev")
  fakeRev <- mkNSName (miAsNamespace (unsafeFoldModuleIdent [!(intern "LocalMod")])) "rev"
  let revInfo = MkFnInfo 1 "idr_rev" [(TSum 0, Owned)] (TSum 0)
      eaBool = MkErasedArg (Ref fc0 (TyCon 0) boolTy) (SAStatic (Ref fc0 (TyCon 0) boolTy))
  ([xsUid], bInit) <- pure (initFnBuilder "test_rev" [(TSum 0, Owned)] (TSum 0)) | _ => pure (Left "init_rev")
  Right (uInner, bMid) <- pure (emitCall (MkLoc "test" 1 1) revInfo [xsUid] bInit) | Left _ => pure (Left "emit_rev")
  let act0 = recordPureCall bMid uInner revFn [eaInt] [xsUid] (TSum 0) emptyActive
      siteOk = MkRewriteSite fc0 revFn [eaInt] [uInner] (TSum 0)
  Right rE <- tryCheckedRewrite ExprPos rsRev dummyHooks act0 siteOk bMid | Left _ => pure (Left "try_expr")
  Right rT <- tryCheckedRewrite TailPos rsRev dummyHooks act0 siteOk bMid | Left _ => pure (Left "try_tail")
  bChecks <- traverse (\bk => tryCheckedRewrite ExprPos rsRev dummyHooks (crossBoundary bk act0) siteOk bMid)
               [BRegion, BGuard, BReset, BSuspension, BBorrow, BEffect effIO, BEffect effWait, BEffect effExit, BEffect effCrash]
  let (uStr, bIO0) = emitConst (CStr "hi") bMid; (uI64, bWait0) = emitConst (CBits W64 Signed 1) bMid
      (uU8, bExit0) = emitConst (CBits W8 Unsigned 7) bMid; (uNz, bGrd0) = emitConst (CBits W64 Signed 0) bMid
  Right (_, bIO1)   <- pure (emitBuiltin (MkLoc "t" 2 1) SymIoPutStr [uStr] bIO0) | Left _ => pure (Left "emit_io")
  Right (_, bWait1) <- pure (emitBuiltin (MkLoc "t" 2 2) SymIoFileClose [uI64] bWait0) | Left _ => pure (Left "emit_wait")
  Right (_, bExit1) <- pure (emitBuiltin (MkLoc "t" 2 3) SymExit [uU8] bExit0) | Left _ => pure (Left "emit_exit")
  Right (_, bGrd1)  <- pure (emitGuardVal GuardNonZero CrashDivisionByZero (MkLoc "t" 2 4) uNz [] bGrd0) | Left _ => pure (Left "emit_guard")
  let bRgn1 = enterArm bMid; grdEmitted = builderStepsRev bGrd1 /= builderStepsRev bMid
  liveB <- traverse (\bx => applyRewriteKernel ExprPos rsRev dummyHooks act0 siteOk bx emptyRewriteStats) [bIO1, bWait1, bExit1, bGrd1, bRgn1]
  stepB <- traverse (\ins => tryCheckedRewrite ExprPos rsRev dummyHooks (applyStepBoundary ins act0) siteOk bMid)
             [InstDup, InstDrop DropFull, InstReset ReleaseFields, InstReuse 0 0 RetagCell, InstMemoDelay True 1, InstMemoForce (MkLoc "t" 2 5)]
  Right rAlt <- tryCheckedRewrite ExprPos rsRev dummyHooks act0 (MkRewriteSite fc0 revFn [eaBool] [uInner] (TSum 0)) bMid | Left _ => pure (Left "try_alt")
  Right rRep <- tryCheckedRewrite ExprPos rsRev dummyHooks act0 (MkRewriteSite fc0 revFn [eaInt] [uInner] TBig) bMid | Left _ => pure (Left "try_rep")
  Right rFake <- tryCheckedRewrite ExprPos rsRev dummyHooks act0 (MkRewriteSite fc0 fakeRev [eaInt] [uInner] (TSum 0)) bMid | Left _ => pure (Left "try_fake")
  rw <- newRef RW (initRewriteSession rsRev)
  let ts = [tInt, Erased fc0 Placeholder]; sas = [SAStatic tInt]
  Right () <- recordSessionCall rw uInner revFn ts sas LNil [xsUid] (TSum 0) bMid | Left _ => pure (Left "sess_rec")
  Right expr <- runSessionRewrite ExprPos rw dummyHooks fc0 revFn ts sas LNil [uInner] (TSum 0) bMid | Left _ => pure (Left "sess_expr")
  Right extra <- runSessionRewrite TailPos rw dummyHooks fc0 revFn ts (sas ++ [SARuntime Nothing]) LNil [uInner] (TSum 0) bMid | Left _ => pure (Left "sess_extra")
  Right tail <- runSessionRewrite TailPos rw dummyHooks fc0 revFn ts sas LNil [uInner] (TSum 0) bMid | Left _ => pure (Left "sess_tail")
  pure $ Right
    [ case rE of Just ((u, _), _) => u == xsUid; _ => False
    , case rT of Just ((YieldValue u, bEnd), _) => u == xsUid && isRightE (finishRoot (YieldValue u, bEnd)); _ => False
    , all (\case Right Nothing => True; _ => False) bChecks, isNothing rAlt, isNothing rRep
    , case (expr, tail) of (Just (x, _), Just (YieldValue y, _)) => x == xsUid && y == xsUid; _ => False
    , isNothing extra
    , grdEmitted && all (\case Right (st, Nothing) => st.rwBoundaryResets == 1; _ => False) liveB && all (\case Right Nothing => True; _ => False) stepB
    , isNothing rFake ]

runW5OrdPeel : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto ls : Ref LSt LowerState} ->
               Name -> Name -> Name -> Name -> Name ->
               Either RewriteReject CheckedRuleSet -> Either RewriteReject CheckedRuleSet ->
               Either RewriteReject CheckedRuleSet -> Either RewriteReject CheckedRuleSet ->
               Core (Either String (List Bool))
runW5OrdPeel idFn keepFn keep2Fn peelFn mirFn resRen resKeep resKeep2 resPeel = do
  Right rsRen <- pure resRen | Left _ => pure (Left "admit_ren")
  Right rsKeep <- pure resKeep | Left _ => pure (Left "admit_keep")
  Right rsKeep2 <- pure resKeep2 | Left _ => pure (Left "admit_keep2")
  Right rsPeel <- pure resPeel | Left _ => pure (Left "admit_peel")
  let crashInfo = MkFnInfo 2 "idr_crash_first" [] (TSum 0); exitInfo = MkFnInfo 3 "idr_exit_second" [] (TSum 0)
      mirInfo = MkFnInfo 5 "idr_mirror" [(TSum 0, Owned)] (TSum 0); borMirInfo = MkFnInfo 6 "idr_borrow_mirror" [(TSum 0, Borrow)] (TSum 0)
      mHooks = MkRewriteHooks (\_, fn, _ => ok (if fn == mirFn then Just mirInfo else Nothing)) (\_, _, _ => ok Nothing)
      borHooks = MkRewriteHooks (\_, fn, _ => ok (if fn == mirFn then Just borMirInfo else Nothing)) (\_, _, _ => ok Nothing)
  okHO <- case initFnBuilder "test_clos" [(TSum 1, Owned)] (TSum 1) of
    ([clUid], bClos) => either (const False) isNothing <$> tryCheckedRewrite ExprPos rsRen dummyHooks emptyActive (MkRewriteSite fc0 idFn [eaInt] [clUid] (TSum 1)) bClos
    _ => pure False
  let (_, bOrd0) = initFnBuilder "test_order" [] (TSum 0)
  Right (uCrash, bOrd1) <- pure (emitCall (MkLoc "test" 2 1) crashInfo [] bOrd0) | Left _ => pure (Left "emit_crash")
  Right (uExit, bOrd2)  <- pure (emitCall (MkLoc "test" 3 1) exitInfo [] bOrd1)  | Left _ => pure (Left "emit_exit_ord")
  Right rOrd1 <- tryCheckedRewrite TailPos rsKeep dummyHooks emptyActive (MkRewriteSite fc0 keepFn [eaInt, eaInt] [uCrash, uExit] (TSum 0)) bOrd2 | Left _ => pure (Left "try_keep1")
  Right rOrd2 <- tryCheckedRewrite TailPos rsKeep2 dummyHooks emptyActive (MkRewriteSite fc0 keep2Fn [eaInt, eaInt] [uCrash, uExit] (TSum 0)) bOrd2 | Left _ => pure (Left "try_keep2")
  let chkOrder : UOpId -> Maybe (RegionEnd, ActiveValues) -> Bool
      chkOrder wantU (Just ((YieldValue u, bFin), _)) = case finishRoot (YieldValue u, bFin) of
        Right fg => case fg.regions of [rgn] => u == wantU && rgn.stmts == [uCrash, uExit]; _ => False
        Left _ => False
      chkOrder _ _ = False
  ([xsUid], bInit) <- pure (initFnBuilder "test_peel" [(TSum 0, Owned)] (TSum 0)) | _ => pure (Left "init_peel")
  Right (stPE, rPeelE) <- applyRewriteKernel ExprPos rsPeel mHooks emptyActive (MkRewriteSite fc0 peelFn [] [xsUid] (TSum 0)) bInit emptyRewriteStats | Left _ => pure (Left "kernel_peelE")
  Right (stPT, rPeelT) <- applyRewriteKernel TailPos rsPeel mHooks emptyActive (MkRewriteSite fc0 peelFn [] [xsUid] (TSum 0)) bInit stPE | Left _ => pure (Left "kernel_peelT")
  Right rPeelBor <- tryCheckedRewrite TailPos rsPeel borHooks emptyActive (MkRewriteSite fc0 peelFn [] [xsUid] (TSum 0)) bInit | Left _ => pure (Left "try_peelBor")
  let rhsSubstOk = (case rPeelE of Just ((uM, bM), _) => either (const False) (\fg => any (\nd => nd.instr == InstCall "idr_mirror" && nd.src == [xsUid]) fg.nodes) (finishRoot (YieldValue uM, bM)); Nothing => False)
        && (case rPeelT of Just ((TailTo fi us, bM), _) => fi.mangledName == "idr_mirror" && us == [xsUid] && isRightE (finishRoot (TailTo fi us, bM)); _ => False)
        && stPT.rwAttempts == 2 && stPT.rwMatches == 2 && stPT.rwExprRewrites == 1 && stPT.rwTailRewrites == 1
  pure $ Right [okHO, chkOrder uCrash rOrd1, chkOrder uExit rOrd2, isNothing rPeelBor, rhsSubstOk]

runW5TriZ : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto ls : Ref LSt LowerState} ->
            Name -> Name -> Either RewriteReject CheckedRuleSet ->
            Either RewriteReject CheckedRuleSet -> Either RewriteReject CheckedRuleSet ->
            Core (Either String (List Bool))
runW5TriZ zCon fFn resJ12 resTriA resTriB = do
  Right rsJoin <- pure resJ12 | Left _ => pure (Left "admit_join")
  Right rsTriA <- pure resTriA | Left _ => pure (Left "admit_triA")
  Right rsTriB <- pure resTriB | Left _ => pure (Left "admit_triB")
  let zCtor = MkCtorInfo 0 zCon 0 0 [] [] False; fInfo = MkFnInfo 4 "idr_f" [(TSum 0, Owned)] (TSum 0)
      zHooks = MkRewriteHooks (\_, fn, _ => ok (if fn == fFn then Just fInfo else Nothing)) (\_, cn, _ => ok (if cn == zCon then Just zCtor else Nothing))
      zTm : ClosedTerm; zTm = Ref fc0 (DataCon 0 0) zCon
      bTri0 = snd (initFnBuilder "test_tri" [] (TSum 0))
  Right (uZ0, bTri1) <- pure (emitCon (MkLoc "t" 4 1) zCtor [] bTri0) | Left _ => pure (Left "emit_triZ")
  let actTri1 = recordPureCon bTri1 uZ0 zCon [] [] (TSum 0) emptyActive
  Right (uFZ, bTri2) <- pure (emitCall (MkLoc "t" 4 2) fInfo [uZ0] bTri1) | Left _ => pure (Left "emit_triF")
  let actTri2 = recordPureCall bTri2 uFZ fFn [] [uZ0] (TSum 0) actTri1
      siteTri = MkRewriteSite fc0 fFn [] [uFZ] (TSum 0)
  Right (stTA, rTriAE) <- applyRewriteKernel ExprPos rsTriA zHooks actTri2 siteTri bTri2 emptyRewriteStats | Left _ => pure (Left "kernel_triAE")
  Right (_,    rTriBE) <- applyRewriteKernel ExprPos rsTriB zHooks actTri2 siteTri bTri2 emptyRewriteStats | Left _ => pure (Left "kernel_triBE")
  Right (_,    rTriAT) <- applyRewriteKernel TailPos rsTriA zHooks actTri2 siteTri bTri2 emptyRewriteStats | Left _ => pure (Left "kernel_triAT")
  Right (_,    rTriBT) <- applyRewriteKernel TailPos rsTriB zHooks actTri2 siteTri bTri2 emptyRewriteStats | Left _ => pure (Left "kernel_triBT")
  let triSame = case (rTriAE, rTriBE, rTriAT, rTriBT) of
        (Just ((u1, _), _), Just ((u2, _), _), Just ((YieldValue u3, b3), _), Just ((YieldValue u4, b4), _)) =>
          u1 == uZ0 && u2 == uZ0 && u3 == uZ0 && u4 == uZ0 && stTA.rwStepsNormalized == 2 && isRightE (finishRoot (YieldValue u3, b3)) && isRightE (finishRoot (YieldValue u4, b4))
        _ => False
  rwZ <- newRef RW (initRewriteSession rsJoin)
  ([nUid], bZ0) <- pure (initFnBuilder "test_zcon" [(TSum 0, Owned)] (TSum 0)) | _ => pure (Left "init_zcon")
  Right (uCall, bZ1) <- pure (emitCall (MkLoc "test" 4 1) fInfo [nUid] bZ0) | Left _ => pure (Left "emit_zcall")
  Right () <- recordSessionCall rwZ uCall fFn [Erased fc0 Placeholder] [] LNil [nUid] (TSum 0) bZ1 | Left _ => pure (Left "sess_zcall")
  Right (uZ, bZ2) <- pure (emitCon (MkLoc "test" 5 1) zCtor [] bZ1) | Left _ => pure (Left "emit_zcon")
  Right () <- recordSessionCon rwZ uZ zCon [] LNil [] (TSum 0) bZ2 | Left _ => pure (Left "sess_zcon")
  Right rZ <- runSessionRewrite ExprPos rwZ zHooks fc0 fFn [zTm] [] LNil [uZ] (TSum 0) bZ2 | Left _ => pure (Left "sess_rZ")
  Right rPrev <- runSessionRewrite ExprPos rwZ zHooks fc0 fFn [Erased fc0 Placeholder] [] LNil [uCall] (TSum 0) bZ2 | Left _ => pure (Left "sess_rPrev")
  pure $ Right [triSame, isJust rZ && isJust rPrev]

runCompilerNativeWitnesses : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                             {auto ls : Ref LSt LowerState} -> Core (List (String, Bool), List (String, Bool))
runCompilerNativeWitnesses = do
  update LSt ({ userMods := [nsAsModuleIdent mainNS] })
  let fcBuiltin = MkFC (PhysicalIdrSrc (nsAsModuleIdent builtinNS)) (1, 0) (1, 1)
  addDefAt fcBuiltin eqTyCon (piB erased tType (piB erased tType (piB top loc1 (piB top loc1 tType))))
    (TCon 4 NatSet.empty NatSet.empty defaultFlags [] (Just [reflCon]) Nothing) [] False totOK
  addDefAt fcBuiltin reflCon (piB erased tType (piB erased loc0 (eqTm loc1 loc0 loc0)))
    (DCon 0 2 Nothing) [eqTyCon] False totOK
  natTy <- mkN "NatT"; listTy <- mkN "ListT"; boolTy <- mkN "BoolT"; pairTy <- mkN "PairT"
  zCon <- mkN "ZT"; sCon <- mkN "ST"; pairCon <- mkN "MkPairT"; natPairCon <- mkN "MkNatPair"
  addRealDef natTy tType (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just [zCon, sCon]) Nothing) [] False totOK
  addRealDef boolTy tType (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just []) Nothing) [] False totOK
  addRealDef listTy (piB top tType tType) (TCon 1 NatSet.empty NatSet.empty defaultFlags [] (Just []) Nothing) [] False totOK
  addRealDef pairTy (piB top tType (piB top tType tType)) (TCon 2 NatSet.empty NatSet.empty defaultFlags [] (Just [pairCon]) Nothing) [] False totOK
  addRealDef zCon (Ref fc0 (TyCon 0) natTy) (DCon 0 0 Nothing) [natTy] False totOK
  addRealDef sCon (piB top (Ref fc0 (TyCon 0) natTy) (Ref fc0 (TyCon 0) natTy)) (DCon 1 1 Nothing) [natTy] False totOK
  addRealDef pairCon (piB erased tType (piB erased tType (piB top loc1 (piB top loc1 (app2 (Ref fc0 (TyCon 2) pairTy) loc3 loc2))))) (DCon 0 4 Nothing) [pairTy] False totOK
  addRealDef natPairCon (piB top (Ref fc0 (TyCon 0) natTy) (piB top (Ref fc0 (TyCon 0) natTy) (app2 (Ref fc0 (TyCon 2) pairTy) (Ref fc0 (TyCon 0) natTy) (Ref fc0 (TyCon 0) natTy)))) (DCon 1 2 Nothing) [pairTy, natTy] False totOK
  let tNat : {0 vs : Scope} -> Term vs; tNat = Ref fc0 (TyCon 0) natTy
      tBool : {0 vs : Scope} -> Term vs; tBool = Ref fc0 (TyCon 0) boolTy
      tList : {0 vs : Scope} -> Term vs -> Term vs; tList a = App fc0 (Ref fc0 (TyCon 1) listTy) a
      tPair : {0 vs : Scope} -> Term vs -> Term vs -> Term vs; tPair a b = app2 (Ref fc0 (TyCon 2) pairTy) a b
      zTm : {0 vs : Scope} -> Term vs; zTm = Ref fc0 (DataCon 0 0) zCon
  revFn <- mkN "rev"; idFn <- mkN "polyId"; flipFn <- mkN "flipB"; keepFn <- mkN "keepFirst"; keep2Fn <- mkN "keepSecond"
  dupFn <- mkN "dupWrap"; dropFn <- mkN "dropWrap"; hoFn <- mkN "hoWrap"
  fFn <- mkN "fnF"; gFn <- mkN "fnG"; hFn <- mkN "fnH"; aFn <- mkN "fnA"; bFn <- mkN "fnB"
  peelFn <- mkN "peelN"; mirFn <- mkN "mirrorN"
  addPM revFn (piB erased tType (piB top (tList loc0) (tList loc1))) [x0, x1] [listTy]
  addPM idFn (piB erased tType (piB top loc0 loc1)) [x0, x1] []
  addPM flipFn (piB top tBool tBool) [x0] [boolTy]
  addPM keepFn (piB erased tType (piB erased tType (piB top loc1 (piB top loc1 loc3)))) [x0, x1, x2, x3] []
  addPM keep2Fn (piB erased tType (piB erased tType (piB top loc1 (piB top loc1 loc2)))) [x0, x1, x2, x3] []
  addPM dupFn (piB top tNat (tPair tNat tNat)) [x0] [natTy, pairTy]
  addPM dropFn (piB top tNat tNat) [x0] [natTy]
  addPM hoFn (piB top (piB top tNat tNat) (piB top tNat tNat)) [x0] [natTy]
  traverse_ (\fn => addPM fn (piB top tNat tNat) [x0] [natTy]) [fFn, gFn, hFn, aFn, bFn, peelFn, mirFn]
  divPrim <- mkN "primDiv"; badDivFn <- mkN "usesDiv"; forFn <- mkN "usesForeign"
  addRealDef divPrim (piB top tInt (piB top tInt tInt)) (Builtin (Div IntType)) [] False totOK
  addPM badDivFn (piB top tNat tNat) [x0] [natTy, divPrim]
  addRealDef forFn (piB top tNat tNat) (ForeignDef 1 ["C:evil"]) [] False totOK
  -- Authenticated renamed carrier vs forged reflexive carrier
  goodCar <- mkN "RenamedLawCarrier"; goodCarC <- mkN "MkRenamedLaw"
  badCar <- mkN "ForgedReflCarrier"; badCarC <- mkN "MkForgedRefl"
  let carTy : ClosedTerm; carTy = piB top tType (piB top loc0 (piB top loc1 tType))
  addRealDef goodCar carTy (TCon 3 NatSet.empty NatSet.empty defaultFlags [] (Just [goodCarC]) Nothing) [] False totOK
  addRealDef goodCarC (piB erased tType (piB erased loc0 (piB erased loc1 (piB erased (eqTm loc2 loc1 loc0) (app3 (Ref fc0 (TyCon 3) goodCar) loc3 loc2 loc1))))) (DCon 0 4 Nothing) [goodCar] False totOK
  addRealDef badCar carTy (TCon 3 NatSet.empty NatSet.empty defaultFlags [] (Just [badCarC]) Nothing) [] False totOK
  addRealDef badCarC (piB erased tType (piB erased loc0 (piB erased loc1 (piB erased (eqTm loc2 loc1 loc1) (app3 (Ref fc0 (TyCon 3) badCar) loc3 loc2 loc1))))) (DCon 0 4 Nothing) [badCar] False totOK
  -- Positive & negative rules
  rRevRev <- mkN "r_rev_rev"; rRenamedCar <- mkN "r_renamed_carrier"; rLinRev <- mkN "r_lin_rev"
  rKeepFirst <- mkN "r_keep_first"; rKeepSecond <- mkN "r_keep_second"; rPeelMir <- mkN "r_peel_mirror"
  rJoin1 <- mkN "r_join_idem"; rJoin2 <- mkN "r_join_zero"
  rTriIdemA <- mkN "a_tri_idem"; rTriFFzZ <- mkN "z_tri_ffz"; rTriFFzA <- mkN "a_tri_ffz"; rTriIdemZ <- mkN "z_tri_idem"
  addPM rRevRev (piB erased tType (piB top (tList loc0) (eqTm (tList loc1) (app2 (Ref fc0 Func revFn) loc1 (app2 (Ref fc0 Func revFn) loc1 loc0)) loc0))) [x0, x1] [revFn, listTy]
  addPM rRenamedCar (piB erased tType (piB top loc0 (app3 (Ref fc0 (TyCon 3) goodCar) loc1 (app2 (Ref fc0 Func idFn) loc1 loc0) loc0))) [x0, x1] [idFn, goodCar]
  addPM rLinRev (piB erased tType (piB linear (tList loc0) (eqTm (tList loc1) (app2 (Ref fc0 Func revFn) loc1 (app2 (Ref fc0 Func revFn) loc1 loc0)) loc0))) [x0, x1] [revFn, listTy]
  addPM rKeepFirst (piB erased tType (piB erased tType (piB top loc1 (piB top loc1 (eqTm loc3 (app4 (Ref fc0 Func keepFn) loc3 loc2 loc1 loc0) loc1))))) [x0, x1, x2, x3] [keepFn]
  addPM rKeepSecond (piB erased tType (piB erased tType (piB top loc1 (piB top loc1 (eqTm loc2 (app4 (Ref fc0 Func keep2Fn) loc3 loc2 loc1 loc0) loc0))))) [x0, x1, x2, x3] [keep2Fn]
  addPM rPeelMir (piB top tNat (eqTm tNat (ap1 peelFn loc0) (ap1 mirFn loc0))) [x0] [peelFn, mirFn, natTy]
  let idemTy : ClosedTerm; idemTy = piB top tNat (eqTm tNat (ap1 fFn (ap1 fFn loc0)) (ap1 fFn loc0))
      ffzTy : ClosedTerm; ffzTy = eqTm tNat (ap1 fFn (ap1 fFn zTm)) zTm
  addPM rJoin1 idemTy [x0] [fFn, natTy]
  addPM rJoin2 (eqTm tNat (ap1 fFn zTm) zTm) [] [fFn, zCon, natTy]
  addPM rTriIdemA idemTy [x0] [fFn, natTy]; addPM rTriIdemZ idemTy [x0] [fFn, natTy]
  addPM rTriFFzZ ffzTy [] [fFn, zCon, natTy]; addPM rTriFFzA ffzTy [] [fFn, zCon, natTy]
  rCond <- mkN "r_conditional"; rAbsentEr <- mkN "r_absent_erased"; rBadCar <- mkN "r_forged_carrier"
  rHet <- mkN "r_hetero"; rTySpec <- mkN "r_type_specialized"; rLinDup <- mkN "r_lin_dup"
  rLinDrop <- mkN "r_lin_drop"; rAffDup <- mkN "r_affine_dup"; rUntrusted <- mkN "r_escape_proof"
  rPartial <- mkN "r_partial_proof"; rNonCov <- mkN "r_noncov_proof"; rImpureDiv <- mkN "r_impure_div"
  rImpureFor <- mkN "r_impure_foreign"; rHO <- mkN "r_higher_order"; rExpand <- mkN "r_expand"
  rPrec1 <- mkN "r_prec_fg"; rPrec2 <- mkN "r_prec_gf"; rOv1 <- mkN "r_ov_fg"; rOv2 <- mkN "r_ov_gh"
  addPM rCond (piB top tBool (piB erased (eqTm tBool (ap1 flipFn loc0) loc0) (eqTm tBool (ap1 flipFn loc1) loc1))) [x0, x1] [flipFn, boolTy]
  addPM rAbsentEr (piB erased tNat (piB top tBool (eqTm tBool (ap1 flipFn (ap1 flipFn loc0)) loc0))) [x0, x1] [flipFn, boolTy, natTy]
  absentTy <- mkN "absentTy"
  addPM absentTy (piB erased tType (piB top tBool (eqTm tBool (ap1 flipFn (ap1 flipFn loc0)) loc0))) [x0, x1] [flipFn, boolTy]
  emptyFn <- mkN "emptyFn"; emptyLaw <- mkN "emptyLaw"
  familyFn <- mkN "familyFn"; familyLaw <- mkN "familyLaw"
  addPM emptyFn (piB top tNat (piB erased tBool tNat)) [x0,x1] [natTy,boolTy]
  addPM emptyLaw (piB top tNat (piB erased tBool (eqTm tNat (app2 (Ref fc0 Func emptyFn) loc1 loc0) loc1))) [x0,x1] [emptyFn]
  let cond : {0 vs : Scope} -> Term vs -> Term vs; cond x = app3 (Ref fc0 (TyCon 3) goodCar) tNat x zTm
  addPM familyFn (piB top tNat (piB erased (cond loc0) tNat)) [x0,x1] [natTy,goodCar]
  addPM familyLaw (piB top tNat (piB erased (cond loc0) (eqTm tNat (app2 (Ref fc0 Func familyFn) loc1 loc0) loc1))) [x0,x1] [familyFn]
  addPM rBadCar (piB erased tType (piB top loc0 (app3 (Ref fc0 (TyCon 3) badCar) loc1 (app2 (Ref fc0 Func idFn) loc1 loc0) loc0))) [x0, x1] [idFn, badCar]
  addPM rHet (piB top tNat (app4 (Ref fc0 (TyCon 4) hetTyCon) tNat tNat (ap1 fFn loc0) loc0)) [x0] [fFn, natTy]
  addPM rTySpec (piB top tNat (eqTm tNat (app2 (Ref fc0 Func idFn) tNat loc0) loc0)) [x0] [idFn, natTy]
  addPM rLinDup (piB linear tNat (eqTm (tPair tNat tNat) (ap1 dupFn loc0) (app2 (Ref fc0 (DataCon 1 2) natPairCon) loc0 loc0))) [x0] [dupFn, natPairCon, pairTy, natTy]
  addPM rLinDrop (piB linear tNat (eqTm tNat (ap1 dropFn loc0) zTm)) [x0] [dropFn, zCon, natTy]
  addPM rAffDup (piB top tNat (eqTm (tPair tNat tNat) (ap1 dupFn loc0) (app2 (Ref fc0 (DataCon 1 2) natPairCon) loc0 loc0))) [x0] [dupFn, natPairCon, pairTy, natTy]
  let fIdTy : ClosedTerm; fIdTy = piB top tNat (eqTm tNat (ap1 fFn loc0) loc0)
  addRealDef rUntrusted fIdTy (dummyPM [x0]) [fFn, natTy] True totOK
  addRealDef rPartial   fIdTy (dummyPM [x0]) [fFn, natTy] False totPartial
  addRealDef rNonCov    fIdTy (dummyPM [x0]) [fFn, natTy] False totNonCov
  addPM rImpureDiv (piB top tNat (eqTm tNat (ap1 badDivFn loc0) loc0)) [x0] [badDivFn, natTy]
  addPM rImpureFor (piB top tNat (eqTm tNat (ap1 forFn loc0) loc0)) [x0] [forFn, natTy]
  addPM rHO (piB top (piB top tNat tNat) (eqTm (piB top tNat tNat) (ap1 hoFn loc0) loc0)) [x0] [hoFn, natTy]
  addPM rExpand (piB top tNat (eqTm tNat (ap1 fFn loc0) (ap1 gFn (ap1 gFn loc0)))) [x0] [fFn, gFn, natTy]
  addPM rPrec1 (piB top tNat (eqTm tNat (ap1 fFn loc0) (ap1 gFn loc0))) [x0] [fFn, gFn, natTy]
  addPM rPrec2 (piB top tNat (eqTm tNat (ap1 gFn loc0) (ap1 fFn loc0))) [x0] [fFn, gFn, natTy]
  addPM rOv1 (piB top tNat (eqTm tNat (ap1 fFn (ap1 gFn loc0)) (ap1 aFn loc0))) [x0] [fFn, gFn, aFn, natTy]
  addPM rOv2 (piB top tNat (eqTm tNat (ap1 gFn (ap1 hFn loc0)) (ap1 bFn loc0))) [x0] [gFn, hFn, bFn, natTy]
  -- Live Defs K12 re-entry cycle & 65-equation deep overlap/disjoint/joinable sets
  reHead <- mkN "re_lhs_head"; kNodes <- traverse (\i => mkN ("re_k" ++ show i)) [0..11]
  addPM reHead (piB top tNat tNat) [x0] [natTy]
  let addChain : List Name -> Core ()
      addChain [] = pure ()
      addChain [lastN] = addPM lastN (piB top tNat tNat) [x0] [natTy, reHead]
      addChain (x :: rest) = addPM x (piB top tNat tNat) [x0] (natTy :: rest) >> addChain rest
  addChain kNodes
  rDefsK12 <- mkN "r_defs_k12_reentry"
  let v0N = fromMaybe reHead (head' kNodes)
  addPM rDefsK12 (piB top tNat (eqTm tNat (ap1 reHead loc0) (ap1 v0N loc0))) [x0] [reHead, v0N, natTy]
  rDeepOv1 <- mkN "r_deep63_ov1"; rDeepOv2 <- mkN "r_deep63_ov2"
  rDeepSub1 <- mkN "r_deep63_sub1"; rDeepSub2 <- mkN "r_deep63_sub2"
  rDeepJ1 <- mkN "r_deep63_join_step"; rDeepJ2 <- mkN "r_deep63_join_zero63"; rDeepJ3 <- mkN "r_deep63_join_zero"
  rDeepDj1 <- mkN "r_deep63_disj_z"; rDeepDj2 <- mkN "r_deep63_disj_sy"
  addPM rDeepOv1 (piB top tNat (eqTm tNat (ap1 fFn (nestSTerm sCon 63 loc0)) (ap1 aFn loc0))) [x0] [fFn, aFn, sCon, natTy]
  addPM rDeepOv2 (piB top tNat (eqTm tNat (ap1 fFn (nestSTerm sCon 63 loc0)) (ap1 bFn loc0))) [x0] [fFn, bFn, sCon, natTy]
  addPM rDeepSub1 (piB top tNat (eqTm tNat (ap1 fFn (ap1 gFn (nestSTerm sCon 63 loc0))) (ap1 aFn loc0))) [x0] [fFn, gFn, aFn, sCon, natTy]
  addPM rDeepSub2 (piB top tNat (eqTm tNat (ap1 gFn (nestSTerm sCon 63 loc0)) (ap1 bFn loc0))) [x0] [gFn, bFn, sCon, natTy]
  addPM rDeepJ1 (piB top tNat (eqTm tNat (ap1 fFn (nestSTerm sCon 63 loc0)) (ap1 fFn loc0))) [x0] [fFn, sCon, natTy]
  addPM rDeepJ2 (eqTm tNat (ap1 fFn (nestSTerm sCon 63 zTm)) zTm) [] [fFn, sCon, zCon, natTy]
  addPM rDeepJ3 (eqTm tNat (ap1 fFn zTm) zTm) [] [fFn, zCon, natTy]
  addPM rDeepDj1 (eqTm tNat (ap1 fFn (nestSTerm sCon 63 zTm)) (ap1 aFn zTm)) [] [fFn, aFn, sCon, zCon, natTy]
  addPM rDeepDj2 (piB top tNat (eqTm tNat (ap1 fFn (nestSTerm sCon 64 loc0)) (ap1 bFn loc0))) [x0] [fFn, bFn, sCon, natTy]
  resRev <- admitRuleSet [rRevRev]; resRen <- admitRuleSet [rRenamedCar]; resLin <- admitRuleSet [rLinRev]
  resKeep <- admitRuleSet [rKeepFirst]; resKeep2 <- admitRuleSet [rKeepSecond]; resPeel <- admitRuleSet [rPeelMir]
  resJ12 <- admitRuleSet [rJoin1, rJoin2]; resJ21 <- admitRuleSet [rJoin2, rJoin1]
  resTriA <- admitRuleSet [rTriIdemA, rTriFFzZ, rJoin2]; resTriB <- admitRuleSet [rJoin2, rTriFFzA, rTriIdemZ]
  resCond <- admitRuleSet [rCond]; resAbs <- admitRuleSet [rAbsentEr]; resBadC <- admitRuleSet [rBadCar]
  resTy <- admitRuleSet [absentTy]; resEmpty <- admitRuleSet [emptyLaw]; resFamily <- admitRuleSet [familyLaw]
  resHet <- admitRuleSet [rHet]; resSpec <- admitRuleSet [rTySpec]; resLDup <- admitRuleSet [rLinDup]
  resLDrp <- admitRuleSet [rLinDrop]; resADup <- admitRuleSet [rAffDup]; resEsc <- admitRuleSet [rUntrusted]
  resPart <- admitRuleSet [rPartial]; resNCov <- admitRuleSet [rNonCov]; resDiv <- admitRuleSet [rImpureDiv]
  resFor <- admitRuleSet [rImpureFor]; resHO <- admitRuleSet [rHO]; resExp <- admitRuleSet [rExpand]
  resCyc <- admitRuleSet [rPrec1, rPrec2]; resOv <- admitRuleSet [rOv1, rOv2]; resK12D <- admitRuleSet [rDefsK12]
  resDeepOv <- admitRuleSet [rDeepOv1, rDeepOv2]; resDeepSub <- admitRuleSet [rDeepSub1, rDeepSub2]
  resDeepJ1 <- admitRuleSet [rDeepJ1, rDeepJ2, rDeepJ3]; resDeepJ2 <- admitRuleSet [rDeepJ3, rDeepJ2, rDeepJ1]
  resDeepDj <- admitRuleSet [rDeepDj1, rDeepDj2]
  impCases <- runImportWitnesses
  let zCtor = MkCtorInfo 0 zCon 0 0 [] [] False
      listSumInfo = MkSumInfo 0 listTy [zCtor] False
      closSumInfo = MkSumInfo 1 pairTy [MkCtorInfo 1 pairCon 0 1 [False] [TClosure 0] False] False
  update LSt ({ sumInfos := IntMap.insert 0 listSumInfo (IntMap.insert 1 closSumInfo IntMap.empty) })
  rtResults <- case !(runW5Rev revFn boolTy resRev) of
    Left r => failW5 r
    Right b1 => case !(runW5OrdPeel idFn keepFn keep2Fn peelFn mirFn resRen resKeep resKeep2 resPeel) of
      Left r => failW5 r
      Right b2 => case !(runW5TriZ zCon fFn resJ12 resTriA resTriB) of
        Left r => failW5 r
        Right b3 => pure (packW5 (b1 ++ b2 ++ b3))
  let permSame : Either RewriteReject CheckedRuleSet -> Either RewriteReject CheckedRuleSet -> Nat -> Bool
      permSame (Right s1) (Right s2) n = admittedRuleNames s1 == admittedRuleNames s2 && length (admittedRuleNames s1) == n
      permSame _ _ _ = False
      isUnj = hasReject (\case RjUnjoinableOverlap _ => True; _ => False)
  pure
    ( [ ("W2-pos1 direct Builtin.Equal rev(rev(xs))=xs admitted", isRightE resRev)
     , ("W2-pos2 renamed authenticated wrapper carrier admitted", isRightE resRen)
     , ("W2-pos3 Rig1 linear conservation admitted", isRightE resLin)
     , ("W2-pos4 affine drop rule keepFirst admitted", isRightE resKeep)
     , ("W2-pos5 joinable overlap + rule permutation invariance", permSame resJ12 resJ21 2)
     , ("W2-pos6 live Defs 65-eq deep joinable overlap + permutation invariance", permSame resDeepJ1 resDeepJ2 3)
     , ("W2-pos7 live Defs 65-eq deep disjointness f(S^63 Z) vs f(S^63 (S y)) admitted", isRightE resDeepDj)
     , ("W2-neg1 P0.1 conditional equality premise rejected", isRejectKind (RjConditionalPremise 1) resCond)
     , ("W2-neg2 unused erased value premise rejected at its binder", isRejectKind (RjConditionalPremise 0) resAbs)
     , ("W2-neg2a absent erased type parameter rejected", isRejectKind (RjAbsentPremise 0) resTy)
     , ("W2-neg2b erased empty argument present on LHS", isRejectKind (RjConditionalPremise 1) resEmpty)
     , ("W2-neg2c erased indexed premise present on LHS", isRejectKind (RjConditionalPremise 1) resFamily)
     , ("W2-neg3 P0.2 forged reflexive carrier rejected", isRejectKind RjInvalidCarrier resBadC)
     , ("W2-neg4 heterogeneous (~=~) carrier rejected", isRejectKind RjInvalidCarrier resHet)
     , ("W2-neg5 type-specialized id {a=Nat} rejected", isRejectKind (RjTypeSpecialized 0) resSpec)
     , ("W2-neg6a Rig1 linear duplication rejected", isRejectKind (RjLinearViolation 0 2) resLDup)
     , ("W2-neg6b Rig1 linear drop rejected", isRejectKind (RjLinearViolation 0 0) resLDrp)
     , ("W2-neg7 RigW non-affine duplication rejected", isRejectKind (RjNonAffineRHS 0 2) resADup)
     , ("W2-neg8a escape-hatch proof rejected by Audit", isRejectKind RjUntrustedProof resEsc)
     , ("W2-neg8b partial/non-terminating proof rejected by Audit", isRejectKind RjUntrustedProof resPart)
     , ("W2-neg8c non-covering proof rejected by Audit", isRejectKind RjUntrustedProof resNCov)
     , ("W2-neg9a crashing primitive Div head rejected", isRejectKind (RjImpureHead divPrim) resDiv)
     , ("W2-neg9b foreign head rejected by Audit", isRejectKind RjUntrustedProof resFor)
     , ("W2-neg10 higher-order binder rejected", isRejectKind (RjHigherOrderVar 0) resHO)
     , ("W2-neg11 expanding rule weight rejected", isRejectKind (RjWorkExpansion 2 3) resExp)
     , ("W2-neg12 precedence cycle rejected", hasReject (\case RjPrecedenceCycle _ => True; _ => False) resCyc)
     , ("W2-neg13 unjoinable critical-pair overlap rejected", isUnj resOv)
     , ("W2-neg14 live Defs dense K12 re-entry cycle rejected", isRejectKind (RjReentryCycle reHead) resK12D)
     , ("W2-neg15 live Defs 65-eq deep overlap f(S^63 x) vs f(S^63 y) rejected", isUnj resDeepOv)
     , ("W2-neg16 live Defs 65-eq nested-subterm deep overlap f(g(S^63 x)) vs g(S^63 y) rejected", isUnj resDeepSub)
     ] ++ impCases
    , rtResults)

main : IO ()
main = do
  (pureCases, admCases, w5Cases) <- coreRun runAll (\_ => putStrLn "CORE_ERR" >> exitFailure) pure
  (pPure, fPure) <- checkCases pureCases (pure (0, 0))
  (pAdm, fAdm) <- checkCases admCases (pure (0, 0))
  (pW5, fW5) <- checkCases w5Cases (pure (0, 0))
  let passed = pPure + pAdm + pW5; failed = fPure + fAdm + fW5
      okAll = failed == 0 && fW5 == 0 && pPure + fPure == expectedPureCount && pPure == expectedPureCount && pAdm + fAdm == expectedAdmCount && pAdm == expectedAdmCount && pW5 + fW5 == expectedW5Count && pW5 == expectedW5Count && passed + failed == expectedTotalCount && passed == expectedTotalCount
  putStrLn ("SUMMARY: passed=" ++ show passed ++ " failed=" ++ show failed ++ " pure=" ++ show pPure ++ "/" ++ show expectedPureCount ++ " adm=" ++ show pAdm ++ "/" ++ show expectedAdmCount ++ " w5=" ++ show pW5 ++ "/" ++ show expectedW5Count ++ " total=" ++ show (passed + failed) ++ "/" ++ show expectedTotalCount)
  if okAll then exitSuccess else exitFailure
  where
    runAll : Core (List (String, Bool), List (String, Bool), List (String, Bool))
    runAll = do
      defs <- initDefs
      c <- newRef Ctxt defs
      s <- newRef Syn initSyntax
      Just buf <- coreLift (newBuffer 8) | Nothing => coreLift (putStrLn "SETUP_FAIL: newBuffer" >> exitFailure)
      let st0 = initialLowerState buf [] False noImports
      ls <- newRef LSt st0
      pureCases <- runPureWitnesses
      (admCases, w5Cases) <- runCompilerNativeWitnesses
      pure (pureCases, admCases, w5Cases)
