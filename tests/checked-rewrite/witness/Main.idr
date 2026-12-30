-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Directory
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Options
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Data.Buffer
import Data.Either
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.Stream
import Data.String
import Decidable.Decidable
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Case
import Front.Lower.CheckedRewrite
import Front.Lower.Env
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Hooks
import Front.Prims.Types
import Front.Worker
import Hash.KT128
import Idris.Error
import Idris.Package.Types
import Idris.REPL.Opts
import Idris.SetOptions
import Idris.Snapshot
import Idris.Syntax
import Libraries.Data.NameMap
import System
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

-- Even at identical ABI a worker cannot change owner, calling convention or body.
sameWorker : {d : Declaration w gd} -> {0 runsIO : Bool} -> Specialized d runsIO b -> Specialized d runsIO b
sameWorker p = p

failing "between"
  changeMode : {d : Declaration w gd} -> Specialized d True b -> Specialized d False b
  changeMode p = sameWorker p

failing "between"
  changeBody : {d : Declaration w gd} -> Specialized d runsIO b -> Specialized d runsIO other
  changeBody p = sameWorker p

failing "between"
  changeOwner : {d, d' : Declaration w gd} -> Specialized d runsIO b -> Specialized d' runsIO b
  changeOwner p = sameWorker p

sameTreeBody : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
               {0 tree : CaseTree vs} -> {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} ->
               {0 b : BuiltBody} -> TreeBody w env tree tgt b0 b -> TreeBody w env tree tgt b0 b
sameTreeBody p = p

failing "between"
  swapTreeLiteral : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                    {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} -> {0 b : BuiltBody} ->
                    TreeBody w env (STerm 0 (PrimVal EmptyFC (Str "right"))) tgt b0 b
                 -> TreeBody w env (STerm 0 (PrimVal EmptyFC (Str "left"))) tgt b0 b
  swapTreeLiteral p = sameTreeBody p

failing "between"
  swapTreeEnv : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env, env' : LocalEnv vs} ->
                {0 tree : CaseTree vs} -> {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} ->
                {0 b : BuiltBody} -> TreeBody w env' tree tgt b0 b -> TreeBody w env tree tgt b0 b
  swapTreeEnv p = sameTreeBody p

failing "between"
  swapTreeBuilder : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                    {0 tree : CaseTree vs} -> {0 tgt : LowerTarget} -> {0 b0, b0' : FnBuilder} ->
                    {0 b : BuiltBody} -> TreeBody w env tree tgt b0' b -> TreeBody w env tree tgt b0 b
  swapTreeBuilder p = sameTreeBody p

failing "between"
  swapTreeTarget : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                   {0 tree : CaseTree vs} -> {0 b0 : FnBuilder} -> {0 b : BuiltBody} ->
                   TreeBody w env tree (TargetReturn TStr) b0 b
                -> TreeBody w env tree (TargetIOReturn TStr) b0 b
  swapTreeTarget p = sameTreeBody p

failing "between"
  wrongConstStr : ConstLowering (Str "left") (CStr "right")
  wrongConstStr = LowerPrimConst Refl

failing "between"
  wrongConstSigned : ConstLowering (I8 (-1)) (CBits W8 Signed 1)
  wrongConstSigned = LowerPrimConst Refl

failing "between"
  wrongConstSignKind : ConstLowering (I8 (-1)) (CBits W8 Unsigned 255)
  wrongConstSignKind = LowerPrimConst Refl

failing "between"
  swapBoolBranches : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                     {0 nm, cnF, cnT : Name} -> {0 p : IsVar nm 0 vs} ->
                     {0 scTy : Term vs} -> {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} -> {0 b : BuiltBody} ->
                     TreeBody w env (Case {name = nm} 0 p scTy
                       [ ConCase cnF 0 [] (STerm 0 (PrimVal EmptyFC (Str "right")))
                       , ConCase cnT 1 [] (STerm 1 (PrimVal EmptyFC (Str "left")))
                       ]) tgt b0 b
                  -> TreeBody w env (Case {name = nm} 0 p scTy
                       [ ConCase cnF 0 [] (STerm 0 (PrimVal EmptyFC (Str "left")))
                       , ConCase cnT 1 [] (STerm 1 (PrimVal EmptyFC (Str "right")))
                       ]) tgt b0 b
  swapBoolBranches p = sameTreeBody p

failing "between"
  swapIntDefault : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                   {0 nm : Name} -> {0 p : IsVar nm 0 vs} ->
                   {0 scTy : Term vs} -> {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} -> {0 b : BuiltBody} ->
                   TreeBody w env (Case {name = nm} 0 p scTy
                     [ ConstCase (I 0) (STerm 0 (PrimVal EmptyFC (Str "right")))
                     , DefaultCase (STerm 1 (PrimVal EmptyFC (Str "left")))
                     ]) tgt b0 b
                -> TreeBody w env (Case {name = nm} 0 p scTy
                     [ ConstCase (I 0) (STerm 0 (PrimVal EmptyFC (Str "left")))
                     , DefaultCase (STerm 1 (PrimVal EmptyFC (Str "right")))
                     ]) tgt b0 b
  swapIntDefault p = sameTreeBody p

failing "between"
  swapCaseVsTerm : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                   {0 nm : Name} -> {0 p : IsVar nm 0 vs} ->
                   {0 scTy : Term vs} -> {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} -> {0 b : BuiltBody} ->
                   TreeBody w env (STerm 0 (PrimVal EmptyFC (Str "left"))) tgt b0 b
                -> TreeBody w env (Case {name = nm} 0 p scTy
                     [ DefaultCase (STerm 0 (PrimVal EmptyFC (Str "left"))) ]) tgt b0 b
  swapCaseVsTerm p = sameTreeBody p

failing "between"
  swapLetLeaf : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                {0 nm : Name} -> {0 rig : RigCount} -> {0 scTy : Term vs} ->
                {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} -> {0 b : BuiltBody} ->
                TreeBody w env (STerm 0 (Bind EmptyFC nm (Let EmptyFC rig (PrimVal EmptyFC (Str "right")) scTy)
                                             (Local EmptyFC Nothing 0 First))) tgt b0 b
             -> TreeBody w env (STerm 0 (Bind EmptyFC nm (Let EmptyFC rig (PrimVal EmptyFC (Str "left")) scTy)
                                             (Local EmptyFC Nothing 0 First))) tgt b0 b
  swapLetLeaf p = sameTreeBody p

failing "between"
  wrongConstBig : ConstLowering (BI 42) (CBig 43)
  wrongConstBig = LowerPrimConst Refl

failing "between"
  wrongConstChar : ConstLowering (Ch 'a') (CChar 'b')
  wrongConstChar = LowerPrimConst Refl

sameSupportBody : {0 w : CheckedWorld} -> {0 b : BuiltBody} -> SupportBody w b -> SupportBody w b
sameSupportBody p = p

failing "between"
  swapSupportBody : {0 w : CheckedWorld} -> {0 b, other : BuiltBody} -> SupportBody w b -> SupportBody w other
  swapSupportBody p = sameSupportBody p

failing "SealedTree is private"
  forgeTreeBody : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                  {0 tree : CaseTree vs} -> {0 tgt : LowerTarget} -> {0 b0 : FnBuilder} -> {0 b : BuiltBody} ->
                  TreeBody w env tree tgt b0 b
  forgeTreeBody = SealedTree

failing "DerivedSynth is private"
  forgeSupportBody : {0 w : CheckedWorld} -> {0 b : BuiltBody} -> SupportBody w b
  forgeSupportBody = DerivedSynth

passableUniqueOk : passableParamMode Unique = True
passableUniqueOk = Refl

failing "between"
  passableBorrowBad : passableParamMode Borrow = True
  passableBorrowBad = Refl

failing "between"
  swapSumArmKey : {0 w : CheckedWorld} -> {0 t : Scoped} -> {0 vs : Scope} ->
                  {0 mode : LeafMode w t} -> {0 sinfo : SumInfo} ->
                  {0 cn : Name} -> {0 tag : Int} -> {0 cargs : Scope} ->
                  {0 sc : CaseTree' t (Scope.addInner vs cargs)} ->
                  {0 rs : List (CaseAlt' t vs)} -> {0 tgt : LowerTarget} ->
                  {0 b0, b1, b2 : FnBuilder} -> {0 fullC : Name} -> {0 ci : CtorInfo} ->
                  {0 armEnd : RegionEnd} -> {0 armR : RegionId} -> {0 rest : List (Integer, RegionId)} ->
                  (0 placed : PlacedCtor sinfo fullC ci) ->
                  (0 armOk : CtorArmEnd w mode ci cargs sc tgt (enterArm b0) armEnd) ->
                  (0 closed : finishSubRegion armEnd = Right (armR, b1)) ->
                  (0 restOk : SumArms w mode sinfo rs tgt b1 (rest, b2)) ->
                  SumArms w mode sinfo (ConCase cn tag cargs sc :: rs) tgt b0
                          ((cast {to = Integer} (S ci.ctorId), armR) :: rest, b2)
  swapSumArmKey placed armOk closed restOk = SumArmsCon placed armOk closed restOk

failing "between"
  crashSubPrimSaturated : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                          {0 fc : FC} -> {0 loc : Loc} -> {0 args : List (Term vs)} ->
                          {0 aUids : List UOpId} -> {0 u, outU : UOpId} -> {0 ty : Ty} ->
                          {0 b0, b1, b2, b3 : FnBuilder} ->
                          (0 argsOk : ExprListEnd w env (zip args (primArgTys (Add IntType))) b0 (aUids, b1)) ->
                          (0 primOk : lowerPrimValue fc (Add IntType) aUids b1 = Right (u, b2)) ->
                          (0 tyOk : operandTy (fcToLoc fc) b2 u = Right ty) ->
                          (0 coerced : CoercedEnd w u ty ti64 b2 (outU, b3)) ->
                          PrimTailEnd w env (Add IntType) args ti64 b0 (CrashAt CrashPremiseFalse loc, b3)
  crashSubPrimSaturated argsOk primOk tyOk coerced = PrimSaturated argsOk primOk tyOk coerced

failing "between"
  crashSubPrimCrash : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                      {0 loc : Loc} -> {0 b0 : FnBuilder} ->
                      (0 revEmpty : reverse (the (List (Term vs)) []) = []) ->
                      PrimTailEnd w env (Add IntType) [] ti64 b0 (CrashAt CrashUserMessage loc, b0)
  crashSubPrimCrash revEmpty = PrimCrashBare revEmpty

failing "between"
  crashSubTailDirect : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                       {0 gd : GlobalDef} -> {0 decl : Declaration w gd} ->
                       {0 args : List (Term vs)} -> {0 actuals : List RtArg} -> {0 argTys : List Ty} ->
                       {0 fnInfo : FnInfo} -> {0 aUids : List UOpId} ->
                       {0 b0, b1 : FnBuilder} -> {0 loc : Loc} ->
                       (0 argsOk : RtArgListEnd w actuals argTys b0 (aUids, b1)) ->
                       (0 retOk : fnInfo.retTy = ti64) ->
                       (0 inFn : returnsFromFn b1 = True) ->
                       FuncTailEnd w env decl args (TargetReturn ti64) b0 (CrashAt CrashPremiseFalse loc, b1)
  crashSubTailDirect argsOk retOk inFn = FuncTailDirect argsOk retOk inFn Refl

failing "between"
  crashSubTailCallYield : {0 w : CheckedWorld} -> {0 vs : Scope} -> {0 env : LocalEnv vs} ->
                          {0 gd : GlobalDef} -> {0 decl : Declaration w gd} ->
                          {0 args : List (Term vs)} -> {0 actuals : List RtArg} -> {0 argTys : List Ty} ->
                          {0 fnInfo : FnInfo} -> {0 aUids : List UOpId} ->
                          {0 rUid, appU, outU : UOpId} -> {0 appTy : Ty} ->
                          {0 b0, b1, b2, b3, bEnd : FnBuilder} -> {0 loc : Loc} ->
                          (0 argsOk : RtArgListEnd w actuals argTys b0 (aUids, b1)) ->
                          (0 callOk : emitCall loc fnInfo aUids b1 = Right (rUid, b2)) ->
                          (0 coerced : CoercedEnd w appU appTy ti64 b3 (outU, bEnd)) ->
                          FuncTailEnd w env decl args (TargetReturn ti64) b0 (CrashAt CrashPremiseFalse loc, bEnd)
  crashSubTailCallYield argsOk callOk coerced = FuncTailCallYield argsOk callOk coerced Refl

fc0 : FC
fc0 = EmptyFC
mkNSName : {auto c : Ref Ctxt Defs} -> Namespace -> String -> Core Name
mkNSName ns s = pure (NS ns (UN (Basic !(intern s))))
mkN : {auto c : Ref Ctxt Defs} -> String -> Core Name
mkN = mkNSName mainNS

tInt : ClosedTerm
tInt = PrimVal fc0 (PrT IntType)

-- An invalid RHS is a hard refusal. An ordinary non-match still returns Right Nothing.
invalidRhs : String -> Either FrontErr a -> Bool
invalidRhs expected (Left (ErrDiag (MkDiag (MkRefusal RefUnsupported why _) _))) = why == expected
invalidRhs _ _ = False

checkCases : List (String, Bool) -> IO (Nat, Nat)
checkCases cases = do
  for_ cases $ \(label, ok) => putStrLn ((if ok then "PASS: " else "FAIL: ") ++ label)
  pure (count snd cases, count (not . snd) cases)
hasReject : (RejectKind -> Bool) -> Either RewriteReject a -> Bool
hasReject p = either (p . rejectKind) (const False)
isRejectKind : RejectKind -> Either RewriteReject a -> Bool
isRejectKind k = hasReject (== k)
nestSPat : Name -> Nat -> FOPat -> FOPat
nestSPat n k p = index k (iterate (\x => pCon n [] [x]) p)
expectedPureCount, expectedAdmCount, expectedW5Count, expectedTotalCount : Nat
expectedPureCount = 23; expectedAdmCount = 46; expectedW5Count = 16; expectedTotalCount = 85

w5Labels : List String
w5Labels =
  [ "W5a FnBuilder DestExpr callback rewrites rev(rev(xs))->xs"
  , "W5b FnBuilder DestTail callback yields xs & passes finishRoot"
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
  , "W5o real RHS substitution peel->mirror in DestExpr & DestTail with exact step counts"
  , "W5k three-rule critical pair normalizes f(f Z)->Z identically across order & rule-name priority"
  , "W5j 0-field constructor atom preserves active session and rewrites f Z -> Z"
  ]

failW5 : String -> Core (List (String, Bool))
failW5 reason = coreLift (putStrLn ("SETUP_FAIL(W5): " ++ reason)) >> pure (map (\l => (l, False)) w5Labels)
packW5 : List Bool -> List (String, Bool)
packW5 bs = if length bs == expectedW5Count then zip w5Labels bs else map (\l => (l, False)) w5Labels
fn : Nat -> String -> List (Ty, OwnershipMode) -> Ty -> FnInfo
fn n = MkFnInfo (fst (allot (index n (iterate (snd . allot) emptyBound))))
dummyHooks : {0 w : CheckedWorld} -> RewriteHooks w
dummyHooks = MkRewriteHooks (\_, _, _ => ok (Just (fn 7 "unused" [] TUnit))) (\_, _, _ => ok Nothing)
eaInt : ErasedArg
eaInt = MkErasedArg tInt (SAStatic tInt)

-- Captures occupy physical slots but become a single lexical value.
argumentPlan : Bool
argumentPlan =
  let formal : List ParamClass
      formal = [PErased, PStatic tInt, PRuntime TStr Borrow Nothing,
                PStaticCap tInt [TBig, TStr], PRuntime TBig Owned (Just tInt), PErased]
      abi : List (Ty, OwnershipMode)
      abi = [(TStr, Borrow), (TBig, Owned), (TStr, Owned), (TBig, Owned)]
      ids = fst (initFnBuilder (fn 0 "binding" abi TUnit))
  in isYes (decEqParamList (runtimeParams formal) abi) && case (ids, bindFormals formal ids) of
       ([a,b,c,d], Just [VErased, VStatic _, VRuntime i TStr, VStaticCap _ [(j,TBig),(k,TStr)], VRefined l TBig _, VErased]) =>
         [i,j,k,l] == ids && isNothing (bindFormals formal [a,b]) &&
         isNothing (bindFormals formal (a :: ids)) && isNothing (bindFormals [PUnbound] [])
       _ => False

denseEdges : Name -> List Name -> List (Name, List Name)
denseEdges _ [] = []
denseEdges h (x :: xs) = (x, if isNil xs then [h] else xs) :: denseEdges h xs

runPureWitnesses : {auto c : Ref Ctxt Defs} -> SumRegistry world -> Core (List (String, Bool))
runPureWitnesses reg = do
  ruleH <- mkN "k12_ruleHead"
  vs <- traverse (\i => mkN ("k12_v" ++ show i)) [the Nat 0..11]
  let adjMap = NameMap.fromList (denseEdges ruleH vs)
      step : Name -> List Name
      step n = fromMaybe [] (NameMap.lookup n adjMap)
      rNm = fromMaybe ruleH (head' vs)
      primBad = not (any id [primIsPureTotal (Div IntType), primIsPureTotal (Mod IntType),
                  primIsPureTotal StrHead, primIsPureTotal StrTail, primIsPureTotal StrIndex,
                  primIsPureTotal BelieveMe, primIsPureTotal Crash,
                  primIsPureTotal (Cast StringType IntType), primIsPureTotal (Cast DoubleType IntType),
                  primIsPureTotal (Cast IntType WorldType)])
      primGood = all id [primIsPureTotal (Add IntType), primIsPureTotal (Sub IntType),
                   primIsPureTotal (Mul IntType), primIsPureTotal (EQ IntType),
                   primIsPureTotal StrAppend, primIsPureTotal (Cast IntType IntegerType)]
      sums = sumInfosMap reg
      foOk = all (isFirstOrderUOpTy sums) [TInt W64 Signed, TBig, TSum 0]
      foBad = not (any (isFirstOrderUOpTy sums) [TClosure 0, TMemo TBig, TIORef TBig, TIOArray TBig,
                TBuffer, TBuilder, THolePtr TBig, TReuseTok, TSum 1, TSum 2, TSum 999])
      loc1 = MkLoc "b" 1 1
      bNodeOk = boundaryOfNodeAt (InstExtCall (BuiltinCall SymIoPutStr)) TUnit == Just (BEffect effIO)
             && boundaryOfNodeAt (InstExtCall (BuiltinCall SymIoFileClose)) TUnit == Just (BEffect (joinEff effIO effWait))
             && boundaryOfNodeAt (InstExtCall (BuiltinCall SymExit)) TUnit == Just (BEffect effExit)
             && boundaryOfNodeAt InstDup TUnit == Just BBorrow
             && boundaryOfNodeAt (InstDrop DropFull) TUnit == Just BBorrow
             && boundaryOfNodeAt InstIsUnique TUnit == Just BBorrow
             && boundaryOfNodeAt (InstReset ReleaseFields) TUnit == Just BReset
             && boundaryOfNodeAt (InstReuse 0 0 RetagCell) TUnit == Just BReset
             && boundaryOfNodeAt (InstGuard GuardNonZero CrashDivisionByZero loc1) TUnit == Just BGuard
             && boundaryOfNodeAt (InstMemoDelay True rootId) TUnit == Just BSuspension
             && boundaryOfNodeAt (InstMemoForce loc1) TUnit == Just BSuspension
             && isNothing (boundaryOfNodeAt (InstConst (CBits W64 Signed 0)) (TInt W64 Signed))
      bFinCastOk = boundaryOfNodeAt (InstCast CastBitcast) (TFin 4) == Just (BEffect effCrash)
                && isNothing (boundaryOfNodeAt (InstCast CastBitcast) (TInt W64 Unsigned))
  pF <- mkN "p_f"; pS <- mkN "p_S"; pZ <- mkN "p_Z"; pA <- mkN "p_a"; pB <- mkN "p_b"
  pR1 <- mkN "p_r_deep1"; pR2 <- mkN "p_r_deep2"; pD1 <- mkN "p_r_disj1"; pD2 <- mkN "p_r_disj2"
  let deepFx = pFun pF [] [nestSPat pS 63 (PVar 0)]
      deepFy = pFun pF [] [nestSPat pS 63 (PVar 2)]
      deepFZ = pFun pF [] [nestSPat pS 63 (pCon pZ [] [])]
      deepFSy = pFun pF [] [nestSPat pS 63 (pCon pS [] [PVar 2])]
      prOv1 = MkPatternRule pR1 deepFx (pFun pA [] [PVar 0]) 1
      prOv2 = MkPatternRule pR2 deepFx (pFun pB [] [PVar 0]) 1
      -- The two reducts are already normal until the joining rule is present.
      pending = [prOv1, prOv2, MkPatternRule pA prOv1.prRhs prOv2.prRhs 1]
      pendingOrd = buildPrecOrder (NameMap.fromList [(pF, NameMap.fromList [(pA, ()), (pB, ())]), (pA, NameMap.fromList [(pB, ())])])
      prDj1 = MkPatternRule pD1 deepFZ (pFun pA [] [pCon pZ [] []]) 0
      prDj2 = MkPatternRule pD2 (pFun pF [] [nestSPat pS 63 (pCon pS [] [PVar 0])]) (pFun pB [] [PVar 0]) 1
      isUnif : Maybe FOUnifyResult -> Bool
      isUnif (Just (FOUnifyUnified _)) = True; isUnif _ = False
      isUnj = hasReject (\case RjUnjoinableOverlap _ => True; _ => False)
      -- W6: OccurrenceOrigin validation, distinct-origin sharing, and disjoint UseFate transport
      fid0 = the FnId (idAt 0)
      rid0 = the RegionId (idAt 0)
      u0 = the UOpId (idAt 0)
      u1 = the UOpId (idAt 1)
      u2 = the UOpId (idAt 2)
      u3 = the UOpId (idAt 3)
      u4 = the UOpId (idAt 4)
      u5 = the UOpId (idAt 5)
      u6 = the UOpId (idAt 6)
      nF0 = (mkStmtNode u1 TBig rid0 [u0] (InstField 0 0 0)).node
      nF1 = (mkStmtNode u2 TBig rid0 [u0] (InstField 0 0 1)).node
      nRetB = (mkTermNode u3 rid0 [u1] InstReturn).node
      rBefore = MkRegionNode rid0 Nothing RgnFnBody [MkBlockArg u0 TBig Owned] [] [u1, u2] u3
      fgBefore = MkFnGraph fid0 "w6_fn" TBig rid0 [nF0, nF1, nRetB] [rBefore]
      nF0' = (mkStmtNode u1 TBig rid0 [u0] (InstField 0 0 0)).node
      nF1' = (mkStmtNode u2 TBig rid0 [u0] (InstField 0 0 1)).node
      nF0c = (mkStmtNode u4 TBig rid0 [u0] (InstField 0 0 0)).node
      nRetA = (mkTermNode u5 rid0 [u4] InstReturn).node
      rAfter = MkRegionNode rid0 Nothing RgnFnBody [MkBlockArg u0 TBig Owned] [] [u1, u2, u4] u5
      fgAfter = MkFnGraph fid0 "w6_fn" TBig rid0 [nF0', nF1', nF0c, nRetA] [rAfter]
      nF0Mod = (mkStmtNode u1 TBig rid0 [u0] (InstField 0 0 1)).node
      fgMod = MkFnGraph fid0 "w6_fn" TBig rid0 [nF0Mod, nF1', nF0c, nRetA] [rAfter]
      nRefDead = (mkStmtNode u5 TBig rid0 [u3] (InstField 0 0 0)).node
      nRetRef = (mkTermNode u6 rid0 [u5] InstReturn).node
      rRefAfter = MkRegionNode rid0 Nothing RgnFnBody [MkBlockArg u0 TBig Owned] [] [u1, u2, u5] u6
      fgRefAfter = MkFnGraph fid0 "w6_fn" TBig rid0 [nF0', nF1', nRefDead, nRetRef] [rRefAfter]
      dA = fromWordsLE 1 0 0 0; dB = fromWordsLE 2 0 0 0; dC = fromWordsLE 3 0 0 0; dAlt = fromWordsLE 9 0 0 0
      subj = MkCarrierSubject dA dB dC BeforeHead ToCarrier TBig
      subjAlt = MkCarrierSubject dA dAlt dC BeforeHead ToCarrier TBig
      oFormal = MkOccurrenceOrigin fid0 rid0 0 0 loc1 subj DestExpr (OccFormal rid0 u0)
      oField0 = MkOccurrenceOrigin fid0 rid0 1 0 loc1 subj DestExpr (OccNode rid0 u1 (Just 0))
      oField1 = MkOccurrenceOrigin fid0 rid0 1 0 loc1 subj DestExpr (OccNode rid0 u2 (Just 1))
      oTail   = MkOccurrenceOrigin fid0 rid0 2 0 loc1 subj DestTail (OccTailExit rid0 u3)
      oBadSub = MkOccurrenceOrigin fid0 rid0 0 0 loc1 subjAlt DestExpr (OccFormal rid0 u0)
      oShare0 = MkOccurrenceOrigin fid0 rid0 0 0 loc1 subj DestExpr (OccNode rid0 u1 (Just 0))
      oShare1 = MkOccurrenceOrigin fid0 rid0 1 0 loc1 subj DestExpr (OccNode rid0 u1 (Just 0))
      fatesSurvive = [(oFormal, UseSurvived), (oField0, UseSurvived)]
      resSurvive = transportBodyUses fgBefore fgAfter [oFormal, oField0] fatesSurvive
      resSurvMod = transportBodyUses fgBefore fgMod [oField0] [(oField0, UseSurvived)]
      resRepNoop = transportBodyUses fgBefore fgAfter [oField0] [(oField0, UseReplaced (OccNode rid0 u1 (Just 0)))]
      resShareSub = transportBodyUses fgBefore fgAfter [oShare0, oShare1]
                      (substituteFates id (OccNode rid0 u1 (Just 0)) (OccFormal rid0 u0) [oShare0, oShare1])
      resReplace = transportBodyUses fgBefore fgAfter [oField0] [(oField0, UseReplaced (OccNode rid0 u4 (Just 0)))]
      resClone = transportBodyUses fgBefore fgAfter [oField0] [(oField0, UseCloned (OccNode rid0 u1 (Just 0)) (OccNode rid0 u4 (Just 0)) [])]
      resShareClone = transportBodyUses fgBefore fgAfter [oShare0, oShare1]
                        (cloneFates id (OccNode rid0 u1 (Just 0)) (OccNode rid0 u1 (Just 0)) (OccNode rid0 u4 (Just 0)) [] [oShare0, oShare1])
      resElim = transportBodyUses fgBefore fgAfter [oTail] [(oTail, UseEliminated)]
      resElimRef = transportBodyUses fgBefore fgRefAfter [oTail] [(oTail, UseEliminated)]
      resSwapField = transportBodyUses fgBefore fgAfter [oField0] [(oField0, UseReplaced (OccNode rid0 u2 (Just 0)))]
      resBadDest = transportBodyUses fgBefore fgAfter [oField0] [(oField0, UseReplaced (OccTailExit rid0 u5))]
      resBadSubj2 = transportBodyUses fgBefore fgAfter [oFormal] [(oBadSub, UseSurvived)]
      resLiveElim = transportBodyUses fgBefore fgAfter [oField0] [(oField0, UseEliminated)]
      resDupClone = transportBodyUses fgBefore fgAfter [oField0] [(oField0, UseCloned (OccNode rid0 u1 (Just 0)) (OccNode rid0 u1 (Just 0)) [])]
      resDupIn = transportBodyUses fgBefore fgAfter [oField0, oField0] [(oField0, UseSurvived), (oField0, UseSurvived)]
      resMiss = transportBodyUses fgBefore fgAfter [oFormal, oField0] [(oFormal, UseSurvived)]
      resExtra = transportBodyUses fgBefore fgAfter [oFormal] [(oFormal, UseSurvived), (oField0, UseSurvived)]
      resFirstFail = transportBodyUses fgBefore fgAfter [oFormal, oField0]
                       [(oFormal, UseEliminated), (oField0, UseReplaced (OccNode rid0 u2 (Just 0)))]
      0 checkCarried : (out : List OccurrenceOrigin) ->
                       (0 eq : transportBodyUses fgBefore fgAfter [oFormal, oField0] fatesSurvive = Right out) ->
                       all (validOccurrence fgAfter) out = True
      checkCarried out eq = transportBodyUsesValid fgBefore fgAfter [oFormal, oField0] fatesSurvive out eq
      w6aOk = case resSurvive of
                Right [a, b] => a == oFormal && b == oField0 && all (validOccurrence fgAfter) [a, b]
                _ => False
      w6bOk = resSurvMod == Left (ErrNotSurvived oField0)
           && resRepNoop == Left (ErrNotReplaced oField0 (OccNode rid0 u1 (Just 0)))
      w6cOk = case resShareSub of
                Right [a, b] => a.occOrdinal == 0 && b.occOrdinal == 1
                             && a.occKind == OccFormal rid0 u0 && b.occKind == OccFormal rid0 u0
                             && all (validOccurrence fgAfter) [a, b]
                _ => False
      w6dOk = case resReplace of
                Right [a] => a.occKind == OccNode rid0 u4 (Just 0) && a.occSubject == subj && a.occOrdinal == 1 && validOccurrence fgAfter a
                _ => False
      w6eOk = case (resClone, resShareClone) of
                (Right [a, b], Right [s1, s2, s3, s4]) =>
                  a.occKind == OccNode rid0 u1 (Just 0) && b.occKind == OccNode rid0 u4 (Just 0)
                  && map (\o => (o.occOrdinal, o.occKind)) [s1, s2, s3, s4] ==
                     [(0, OccNode rid0 u1 (Just 0)), (0, OccNode rid0 u4 (Just 0)),
                      (1, OccNode rid0 u1 (Just 0)), (1, OccNode rid0 u4 (Just 0))]
                  && all (validOccurrence fgAfter) [a, b, s1, s2, s3, s4]
                _ => False
      w6fOk = resElim == Right [] && resElimRef == Left (ErrLiveEliminated oTail)
      w6gOk = resSwapField == Left (ErrInvalidAfter ({ occKind := OccNode rid0 u2 (Just 0) } oField0))
      w6hOk = resBadDest == Left (ErrInvalidAfter ({ occKind := OccTailExit rid0 u5 } oField0))
      w6iOk = resBadSubj2 == Left (ErrOriginMismatch oFormal oBadSub)
      w6jOk = resLiveElim == Left (ErrLiveEliminated oField0)
           && resDupClone == Left (ErrDuplicateClone oField0 (OccNode rid0 u1 (Just 0)))
           && resDupIn == Left (ErrDuplicateOrigin oField0)
           && resMiss == Left (ErrMissingOrigin fid0 rid0 1)
           && resExtra == Left (ErrUnexpectedOrigin fid0 rid0 1)
      w6kOk = resFirstFail == Left (ErrLiveEliminated oFormal)
           && oField0 /= oField1 && occField oField0 == Just 0 && occField oField1 == Just 1
  pure
    [ ("W1a dense K12 DAG (66 edges) reaches the rule head within its finite node universe", either (const False) (isJust . NameMap.lookup ruleH) (reachGraph step (ruleH :: vs) [rNm]))
    , ("W1b reachGraph fails closed when an edge leaves the finite universe", isLeft (reachGraph step vs [rNm]))
    , ("W1c unifyFOTotal f(S^63 x) vs f(S^63 y) unifies cleanly via shared TermDAG", isUnif (unifyFOTotal [(deepFx, deepFy)]))
    , ("W1d unifyFOTotal f(S^63 Z) vs f(S^63 (S y)) is Disjoint", unifyFOTotal [(deepFZ, deepFSy)] == Just FOUnifyDisjoint)
    , ("W1e checkAdmittedOverlaps rejects unjoinable and accepts joinable critical pairs",
       isUnj (checkAdmittedOverlaps emptyPrecOrder [prOv1, prOv2]) &&
       maybe False (\ord => isRight (checkAdmittedOverlaps ord pending)) pendingOrd)
    , ("W1f checkAdmittedOverlaps proves deep disjointness", isRight (checkAdmittedOverlaps emptyPrecOrder [prDj1, prDj2]))
    , ("W3a exhaustive PrimFn impure/crashing rejection", primBad)
    , ("W3b exhaustive PrimFn pure-total acceptance", primGood)
    , ("W4a post-spec first-order UOp scalar & recursive ADT accepted", foOk)
    , ("W4b post-spec closure/memo/IORef/nested-sum/unknown-sum rejected", foBad)
    , ("W4c boundaryOfNode classifies IO/wait/exit/borrow/reset/guard/suspension from UOp.Props.nodeProps", bNodeOk)
    , ("W4d boundaryOfNode catches CastBitcast into TFin 4 via nodeProps", bFinCastOk)
    , ("W6a shared operand carried through formal + field-0 survives unchanged", w6aOk)
    , ("W6b UseSurvived rejects modified site and UseReplaced rejects no-op", w6bOk)
    , ("W6c distinct source origins sharing one operand both survive substitution", w6cOk)
    , ("W6d UseReplaced updates operand preserving licensed subject/field/ordinal", w6dOk)
    , ("W6e UseCloned (>=2 sites) keeps distinct origins separate across cloning", w6eOk)
    , ("W6f UseEliminated accepts unreferenced dead tail and rejects still-referenced operand", w6fOk)
    , ("W6g swapped InstField slot (Just 0 vs Just 1) rejected", w6gOk)
    , ("W6h wrong destination (DestExpr vs DestTail) rejected", w6hOk)
    , ("W6i wrong licensed subject family rejected", w6iOk)
    , ("W6j live elim, dup clone, dup input origin, missing/unexpected fate rejected", w6jOk)
    , ("W6k first-failure order and distinct field origins preserved", w6kOk)
    ]

-- Build the proof ledger from the same checked images as the live terms.
-- Every reachable edge goes through the real resolver, including omitted
-- arguments, imported constructors and the densely shared dependency graph.
fixtures : String
fixtures = unlines $
  [ "module Main", "import Builtin", "import Actions", "import Laws", "import Actions.Sub"
  , "import Prelude.External", "import Builtin.External", "import Other.Opaque"
  , "data NatT = ZT | ST NatT", "data BoolT = BT | BF", "data One = Only"
  , "data ListT a = NilT | ConsT a (ListT a)", "data PairT = MkPairT One One"
  , "rev : (0 a : Type) -> ListT a -> ListT a", "rev a xs = xs"
  , "polyId : (0 a : Type) -> a -> a", "polyId a x = x"
  , "data Law : (a : Type) -> a -> a -> Type where"
  , "  MkLaw : (0 a : Type) -> (0 x, y : a) -> (0 p : x = y) -> Law a x y"
  , "data Forged : (a : Type) -> a -> a -> Type where"
  , "  MkForged : (0 a : Type) -> (0 x, y : a) -> (0 p : x = x) -> Forged a x y"
  , "keepFirst : (0 a, b : Type) -> a -> b -> a", "keepFirst a b x y = x"
  , "keepSecond : (0 a, b : Type) -> a -> b -> b", "keepSecond a b x y = y"
  , "peelN : NatT -> NatT", "peelN x = x", "mirrorN : NatT -> NatT", "mirrorN x = x"
  , "revLaw : (0 a : Type) -> (xs : ListT a) -> rev a (rev a xs) = xs", "revLaw a xs = Refl"
  , "carrier : (0 a : Type) -> (x : a) -> Law a (polyId a x) x"
  , "carrier a x = MkLaw a x x Refl"
  , "unitId : One -> One", "unitId x = x"
  , "linearLaw : (1 x : One) -> unitId (unitId x) = x", "linearLaw Only = Refl"
  , "firstLaw : (0 a, b : Type) -> (x : a) -> (y : b) -> keepFirst a b x y = x"
  , "firstLaw a b x y = Refl"
  , "secondLaw : (0 a, b : Type) -> (x : a) -> (y : b) -> keepSecond a b x y = y"
  , "secondLaw a b x y = Refl"
  , "peelLaw : (x : NatT) -> peelN x = mirrorN x", "peelLaw x = Refl"
  , "interface DictT a where", "  constructor MkDictT", "  slotT : a", "  invokeT : DictT a -> a"
  , "total", "readT : DictT NatT => NatT", "readT = slotT"
  , "covering", "applyT : DictT NatT -> NatT", "applyT (MkDictT x f) = f (MkDictT x f)"
  , "covering", "probeT : NatT"
  , "probeT = invokeT @{MkDictT ZT (\\d => invokeT @{d} d)} (MkDictT (ST ZT) (\\_ => ST ZT))"
  , "interface DictP a where", "  constructor MkDictP", "  slotP : NatT", "  invokeP : a -> NatT"
  , "total", "probeP : NatT"
  , "probeP = invokeP @{MkDictP ZT (\\d => invokeP @{d} ZT)} (MkDictP (ST ZT) (\\_ => ST ZT))"
  , "mixedLaw : (x : NatT) -> peelN x = mirrorN x"
  , "mixedLaw ZT = peelLaw ZT", "mixedLaw (ST n) = assert_total (peelLaw (ST n))"
  , "flipB : BoolT -> BoolT", "flipB BT = BF", "flipB BF = BT"
  , "cond : (x : BoolT) -> (0 p : flipB x = x) -> flipB (flipB x) = x"
  , "cond BT p = Refl", "cond BF p = Refl"
  , "absentEr : (0 k : NatT) -> (x : BoolT) -> flipB (flipB x) = x"
  , "absentEr k BT = Refl", "absentEr k BF = Refl"
  , "absentTy : (0 a : Type) -> (x : BoolT) -> flipB (flipB x) = x"
  , "absentTy a BT = Refl", "absentTy a BF = Refl"
  , "emptyFn : NatT -> (0 p : BoolT) -> NatT", "emptyFn n p = n"
  , "emptyLaw : (n : NatT) -> (0 p : BoolT) -> emptyFn n p = n", "emptyLaw n p = Refl"
  , "familyFn : (n : NatT) -> (0 p : Law NatT n ZT) -> NatT", "familyFn n p = n"
  , "familyLaw : (n : NatT) -> (0 p : Law NatT n ZT) -> familyFn n p = n", "familyLaw n p = Refl"
  , "fake : (0 a : Type) -> (x : a) -> Forged a (polyId a x) x", "fake a x = MkForged a x x Refl"
  , "het : (x : NatT) -> peelN x ~=~ x", "het x = Refl"
  , "spec : (x : NatT) -> polyId NatT x = x", "spec x = Refl"
  , "dupWrap : One -> PairT", "dupWrap x = MkPairT x x"
  , "dropWrap : One -> One", "dropWrap _ = Only"
  , "dupOnce : (1 x : One) -> dupWrap x = MkPairT x x", "dupOnce Only = Refl"
  , "dropOnce : (1 x : One) -> dropWrap x = Only", "dropOnce Only = Refl"
  , "dupMany : (x : One) -> dupWrap x = MkPairT x x", "dupMany x = Refl"
  , "escapeLaw : (x : NatT) -> peelN x = x", "escapeLaw x = assert_total (escapeLaw x)"
  , "partial", "loopLaw : (x : NatT) -> peelN x = x", "loopLaw x = loopLaw x"
  , "partial", "missingLaw : (x : NatT) -> peelN x = x", "missingLaw ZT = Refl"
  , "localIdem : Int -> Int", "localIdem x = x"
  , "partial", "divLaw : (x, y : Int) -> localIdem (prim__div_Int x y) = prim__div_Int x y"
  , "divLaw x y = Refl"
  , "%foreign \"C:evil\"", "usesForeign : Int -> Int"
  , "foreignLaw : (x : Int) -> localIdem (usesForeign x) = usesForeign x", "foreignLaw x = Refl"
  , "hoWrap : (NatT -> NatT) -> NatT -> NatT", "hoWrap fn = fn"
  , "higher : (fn : NatT -> NatT) -> hoWrap fn = fn", "higher fn = Refl"
  , "localOk : (x : Int) -> localIdem (localIdem x) = localIdem x", "localOk x = Refl"
  , "cross : (x : Int) -> Actions.passthrough x = x", "cross x = Refl"
  , "wrapPass : Int -> Int", "wrapPass x = Actions.passthrough x"
  , "viaWrap : (x : Int) -> wrapPass x = x", "viaWrap x = Laws.rule x"
  , "wrapSub : Int -> Int", "wrapSub x = Actions.Sub.nestedPass x"
  , "viaNested : (x : Int) -> wrapSub x = x", "viaNested x = Refl"
  , "pulseId : Pulse -> Pulse", "pulseId x = x"
  , "viaPrelude : (x : Pulse) -> pulseId x = x", "viaPrelude x = Refl"
  , "viaBuiltin : (x : Int) -> localIdem (externalId x) = externalId x", "viaBuiltin x = Refl"
  , "idOpaque : Opaque -> Opaque", "idOpaque x = x"
  , "tyOnly : (x : Opaque) -> idOpaque x = x", "tyOnly x = Refl"
  , "data Wrap = Wrapped Opaque", "idWrap : Wrap -> Wrap", "idWrap x = x"
  , "wrapExt : (x : Wrap) -> idWrap x = x", "wrapExt x = Refl"
  ] ++ concatMap (\n => [n ++ " : NatT -> NatT", n ++ " x = ZT"]) ["fnF","fnG","fnH","fnA","fnB"] ++
  [ "failing \"between\"", "  falseId : (x : NatT) -> fnF x = x", "  falseId x = Refl"
  , "reHead : NatT -> NatT", "reHead x = x"
  ] ++ concatMap vertex (reverse [0..11]) ++
  [ "reentry : (x : NatT) -> reHead x = k0 x", "reentry x = Refl"
  , law "aIdem" "fnF (fnF x)" "fnF x", law "zIdem" "fnF (fnF x)" "fnF x"
  , zero "aZero" "fnF (fnF ZT)" "ZT", zero "zZero" "fnF (fnF ZT)" "ZT"
  , zero "joinZero" "fnF ZT" "ZT"
  , law "expand" "fnF x" "fnG (fnG x)", law "fg" "fnF x" "fnG x", law "gf" "fnG x" "fnF x"
  , law "ov1" "fnF (fnG x)" "fnA x", law "ov2" "fnG (fnH x)" "fnB x"
  , law "ovA" (deep "fnF " "x") "fnA x", law "ovB" (deep "fnF " "x") "fnB x"
  , law "subA" ("fnF (" ++ deep "fnG " "x" ++ ")") "fnA x", law "subB" (deep "fnG " "x") "fnB x"
  , law "step63" (deep "fnF " "x") "fnF x", zero "zero63" (deep "fnF " "ZT") "ZT"
  , zero "disjZ" (deep "fnF " "ZT") "fnA ZT", law "disjS" (deep "fnF " "(ST x)") "fnB x"
  ]
  where
    law, zero : String -> String -> String -> String
    law n l r = n ++ " : (x : NatT) -> " ++ l ++ " = " ++ r ++ "\n" ++ n ++ " x = Refl"
    zero n l r = n ++ " : " ++ l ++ " = " ++ r ++ "\n" ++ n ++ " = Refl"
    deep : String -> String -> String
    deep f x = f ++ index 63 (iterate (\t => "(ST " ++ t ++ ")") x)
    vertex : Nat -> List String
    vertex i =
      let n = "k" ++ show i
          body = if i == 11 then "reHead x" else
                   foldr (\j, acc => "k" ++ show j ++ " (" ++ acc ++ ")") "x" [S i..11]
      in [n ++ " : NatT -> NatT", n ++ " x = " ++ body]

fixtureWorld : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> Core CheckedWorld
fixtureWorld = do
  Just hosted <- coreLift (getEnv "IDRIS_LLVM_HOSTED") | Nothing => throw (InternalError "missing hosted prefix")
  setPrefix (hosted ++ "/prefix")
  pkgGlobalDirectory >>= addPackageSearchPath
  addPkgDir "prelude" anyBounds
  updateSession { noprelude := True }
  o <- newRef ROpts (Idris.REPL.Opts.defaultOpts NoneLvl)
  let root = nsAsModuleIdent mainNS
      text : List (List String, String)
      text = [ (["Main"], fixtures)
             , (["Actions"], plain "Actions" "passthrough")
             , (["Actions","Sub"], plain "Actions.Sub" "nestedPass")
             , (["Builtin","External"], plain "Builtin.External" "externalId")
             , (["Prelude","External"], "module Prelude.External\npublic export\ndata Pulse = Echo\n")
             , (["Other","Opaque"], "module Other.Opaque\npublic export\ndata Opaque = Box\n")
             , (["Laws"], "module Laws\nimport Builtin\nimport Actions\npublic export\nrule : (x : Int) -> passthrough x = x\nrule x = Refl\n") ]
  buffers <- for text $ \(name, src) => do
    ns <- mkNS name
    buf <- coreLift (sourceFromString src)
    pure (nsAsModuleIdent ns, (joinBy "/" name ++ ".idr", buf))
  let snap = { overlays := SortedMap.fromList buffers } (emptySnapshot Nothing)
  checked <- checkSnapshot snap PublishSessionOnly noExtraObservables noMemoryCache (Just root) [(root, Nothing)]
  checked.reload
  where
    plain : String -> String -> String
    plain m n = unlines ["module " ++ m, "public export", n ++ " : Int -> Int", n ++ " x = x"]

admit : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
        {auto ls : Ref LSt (LowerState world)} -> List String -> Core (Either RewriteReject CheckedRuleSet)
admit ns = traverse mkN ns >>= admitRuleSet

-- Inspect the actual reloaded dependency and termination verdict. Rejection
-- alone would miss a dropped call edge masked by the assert_total reference.
dependency : {auto c : Ref Ctxt Defs} -> String -> String -> Core (List RefUse, Bool, Terminating)
dependency owner target = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact !(mkN owner) defs.gamma | Nothing => throw (InternalError owner)
  n <- mkN target
  refs <- for (refersTo gd) $ \(r, use) => pure (!(getFullName r), use)
  calls <- traverse getFullName (unasserted gd)
  pure (map snd (filter ((== n) . fst) refs), elem n calls, gd.totality.isTerminating)

-- Normalize the checked RHS itself. Testing a reference to its enclosing
-- function would let the wrapper's termination verdict hide a bad projection.
projection : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
             String -> String -> Core (Bool, ClosedTerm)
projection probe selector = do
  defs <- get Ctxt
  Just (PMDef _ [] body) <- lookupDefExact !(mkN probe) defs.gamma | _ => throw (InternalError probe)
  STerm _ raw <- treeOf body | _ => throw (InternalError probe)
  Ref _ Func hd <- pure (getFn raw) | _ => throw (InternalError probe)
  sel <- mkN selector
  True <- pure (!(getFullName hd) == sel) | _ => throw (InternalError selector)
  Just gd <- lookupCtxtExact sel defs.gamma | Nothing => throw (InternalError selector)
  MkTotality IsTerminating IsCovering <- pure gd.totality | _ => throw (InternalError selector)
  out <- normaliseHead raw
  trusted <- isProofTermTrusted (Ref fc0 Func sel)
  pure (trusted, out)

runImportWitnesses : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                     {auto ls : Ref LSt (LowerState world)} -> Core (List (String, Bool))
runImportWitnesses = do
  let isImp = hasReject (\case RjImportedAuthority _ => True; _ => False)
  laws <- mkNS ["Laws"]
  imported <- mkNSName laws "rule"
  resImpStale <- admitRuleSet [imported]
  resImpCross <- admit ["cross"]
  resImpTrans <- admit ["viaWrap"]
  resImpNest <- admit ["viaNested"]
  resLocOk <- admit ["localOk"]
  badPrelude <- isImp <$> admit ["viaPrelude"]
  badBuiltin <- isImp <$> admit ["viaBuiltin"]
  badTyOnly <- isImp <$> admit ["tyOnly"]
  badWrapExt <- isImp <$> admit ["wrapExt"]
  localFn <- mkN "localIdem"
  absent <- mkN "absentDependency"
  rejectsMissing <- not <$> isProofTermTrusted (App fc0 (Ref fc0 Func localFn) (Ref fc0 Func absent))
  pure
    [ ("W2-pos8 freshly elaborated local module rule admitted with external imports present", isRight resLocOk)
    , ("W2-neg17 imported .ttc rule rejected (no imported rewrite authority)", isImp resImpStale)
    , ("W2-neg18 cross-module/orphan local rule over imported head rejected", isImp resImpCross)
    , ("W2-neg19 local rule transitively referencing imported proof/callee rejected", isImp resImpTrans)
    , ("W2-neg20 local rule reaching nested imported sub-namespace rejected", isImp resImpNest)
    , ("W2-neg21 external Prelude datatype confers no authority", badPrelude)
    , ("W2-neg22 external Builtin function confers no authority", badBuiltin)
    , ("W2-neg23 missing proof dependency rejected", rejectsMissing)
    , ("W2-neg24 type-only external datatype binder rejected", badTyOnly)
    , ("W2-neg25 local wrapper datatype over external type rejected", badWrapExt) ]

runW5Rev : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto ls : Ref LSt (LowerState world)} ->
           Name -> Name -> Either RewriteReject CheckedRuleSet -> Core (Either String (List Bool))
runW5Rev revFn boolTy resRev = do
  Right rsRev <- pure resRev | Left _ => pure (Left "admit_rev")
  fakeRev <- mkNSName (miAsNamespace (unsafeFoldModuleIdent [!(intern "LocalMod")])) "rev"
  let revInfo = fn 1 "idr_rev" [(TSum 0, Owned)] (TSum 0)
      eaBool = MkErasedArg (Ref fc0 (TyCon 0) boolTy) (SAStatic (Ref fc0 (TyCon 0) boolTy))
  ([xsUid], bInit) <- pure (initFnBuilder (fn 0 "test_rev" [(TSum 0, Owned)] (TSum 0))) | _ => pure (Left "init_rev")
  Right (uInner, bMid) <- pure (emitCall (MkLoc "test" 1 1) revInfo [xsUid] bInit) | Left _ => pure (Left "emit_rev")
  let act0 = recordPureCall bMid uInner revFn [eaInt] [xsUid] (TSum 0) emptyActive
      siteOk = MkRewriteSite fc0 revFn [eaInt] [uInner] (TSum 0)
  Right rE <- tryCheckedRewrite DestExpr rsRev dummyHooks act0 siteOk bMid | Left _ => pure (Left "try_expr")
  Right rT <- tryCheckedRewrite DestTail rsRev dummyHooks act0 siteOk bMid | Left _ => pure (Left "try_tail")
  bChecks <- traverse (\bk => tryCheckedRewrite DestExpr rsRev dummyHooks (crossBoundary bk act0) siteOk bMid)
               [BRegion, BGuard, BReset, BSuspension, BBorrow, BMemOrder, BEffect effIO, BEffect effWait, BEffect effExit, BEffect effCrash]
  let (uStr, bIO0) = emitConst (CStr "hi") bMid; (uI64, bWait0) = emitConst (CBits W64 Signed 1) bMid
      (uU8, bExit0) = emitConst (CBits W8 Unsigned 7) bMid; (uNz, bGrd0) = emitConst (CBits W64 Signed 0) bMid
  Right (_, bIO1)   <- pure (emitBuiltin (MkLoc "t" 2 1) SymIoPutStr [uStr] bIO0) | Left _ => pure (Left "emit_io")
  Right (_, bWait1) <- pure (emitBuiltin (MkLoc "t" 2 2) SymIoFileClose [uI64] bWait0) | Left _ => pure (Left "emit_wait")
  Right (_, bExit1) <- pure (emitBuiltin (MkLoc "t" 2 3) SymExit [uU8] bExit0) | Left _ => pure (Left "emit_exit")
  Right (_, bGrd1)  <- pure (emitGuardVal GuardNonZero CrashDivisionByZero (MkLoc "t" 2 4) uNz [] bGrd0) | Left _ => pure (Left "emit_guard")
  let bRgn1 = enterArm bMid; grdEmitted = builderFrontier bGrd1 /= builderFrontier bMid
  liveB <- traverse (\bx => applyRewriteKernel DestExpr rsRev dummyHooks act0 siteOk bx) [bIO1, bWait1, bExit1, bGrd1, bRgn1]
  stepB <- traverse (\ins => tryCheckedRewrite DestExpr rsRev dummyHooks (applyNodeBoundaryAt ins TUnit act0) siteOk bMid)
             [InstDup, InstDrop DropFull, InstReset ReleaseFields, InstReuse 0 0 RetagCell, InstMemoDelay True rootId, InstMemoForce (MkLoc "t" 2 5)]
  Right rAlt <- tryCheckedRewrite DestExpr rsRev dummyHooks act0 (MkRewriteSite fc0 revFn [eaBool] [uInner] (TSum 0)) bMid | Left _ => pure (Left "try_alt")
  rRep <- tryCheckedRewrite DestExpr rsRev dummyHooks act0 (MkRewriteSite fc0 revFn [eaInt] [uInner] TBig) bMid
  Right rFake <- tryCheckedRewrite DestExpr rsRev dummyHooks act0 (MkRewriteSite fc0 fakeRev [eaInt] [uInner] (TSum 0)) bMid | Left _ => pure (Left "try_fake")
  rw <- newRef RW (initRewriteSession rsRev)
  let ts = [tInt, Erased fc0 Placeholder]; sas = [SAStatic tInt]
  Right () <- recordSessionCall rw uInner revFn ts sas LNil [xsUid] (TSum 0) bMid | Left _ => pure (Left "sess_rec")
  Right expr <- runSessionRewrite DestExpr rw dummyHooks fc0 revFn ts sas LNil [uInner] (TSum 0) bMid | Left _ => pure (Left "sess_expr")
  Right extra <- runSessionRewrite DestTail rw dummyHooks fc0 revFn ts (sas ++ [SARuntime Nothing]) LNil [uInner] (TSum 0) bMid | Left _ => pure (Left "sess_extra")
  Right tail <- runSessionRewrite DestTail rw dummyHooks fc0 revFn ts sas LNil [uInner] (TSum 0) bMid | Left _ => pure (Left "sess_tail")
  pure $ Right
    [ case rE of Just ((u, _), _) => u == xsUid; _ => False
    , case rT of Just ((YieldValue u, bEnd), _) => u == xsUid && isRight (finishRoot (YieldValue u, bEnd)); _ => False
    , all (\case Right Nothing => True; _ => False) bChecks, isNothing rAlt, invalidRhs "rewrite variable binding type mismatch" rRep
    , case (expr, tail) of (Just (x, _), Just (YieldValue y, _)) => x == xsUid && y == xsUid; _ => False
    , isNothing extra && argumentPlan
    , grdEmitted && all (\case Right (True, _, Nothing) => True; _ => False) liveB && all (\case Right Nothing => True; _ => False) stepB
    , isNothing rFake ]

runW5OrdPeel : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto ls : Ref LSt (LowerState world)} ->
               Name -> Name -> Name -> Name -> Name ->
               Either RewriteReject CheckedRuleSet -> Either RewriteReject CheckedRuleSet ->
               Either RewriteReject CheckedRuleSet -> Either RewriteReject CheckedRuleSet ->
               Core (Either String (List Bool))
runW5OrdPeel idFn keepFn keep2Fn peelFn mirFn resRen resKeep resKeep2 resPeel = do
  Right rsRen <- pure resRen | Left _ => pure (Left "admit_ren")
  Right rsKeep <- pure resKeep | Left _ => pure (Left "admit_keep")
  Right rsKeep2 <- pure resKeep2 | Left _ => pure (Left "admit_keep2")
  Right rsPeel <- pure resPeel | Left _ => pure (Left "admit_peel")
  let crashInfo = fn 2 "idr_crash_first" [] (TSum 0); exitInfo = fn 3 "idr_exit_second" [] (TSum 0)
      mirInfo = fn 5 "idr_mirror" [(TSum 0, Owned)] (TSum 0); borMirInfo = fn 6 "idr_borrow_mirror" [(TSum 0, Borrow)] (TSum 0)
      mHooks = MkRewriteHooks (\_, fn, _ => ok (if fn == mirFn then Just mirInfo else Nothing)) (\_, _, _ => ok Nothing)
      borHooks = MkRewriteHooks (\_, fn, _ => ok (if fn == mirFn then Just borMirInfo else Nothing)) (\_, _, _ => ok Nothing)
  ([clUid], bClos) <- pure (initFnBuilder (fn 0 "test_clos" [(TSum 1, Owned)] (TSum 1))) | _ => pure (Left "init_clos")
  okHO <- either (const False) isNothing <$> tryCheckedRewrite DestExpr rsRen dummyHooks emptyActive (MkRewriteSite fc0 idFn [eaInt] [clUid] (TSum 1)) bClos
  let (_, bOrd0) = initFnBuilder (fn 0 "test_order" [] (TSum 0))
  Right (uCrash, bOrd1) <- pure (emitCall (MkLoc "test" 2 1) crashInfo [] bOrd0) | Left _ => pure (Left "emit_crash")
  Right (uExit, bOrd2)  <- pure (emitCall (MkLoc "test" 3 1) exitInfo [] bOrd1)  | Left _ => pure (Left "emit_exit_ord")
  Right rOrd1 <- tryCheckedRewrite DestTail rsKeep dummyHooks emptyActive (MkRewriteSite fc0 keepFn [eaInt, eaInt] [uCrash, uExit] (TSum 0)) bOrd2 | Left _ => pure (Left "try_keep1")
  Right rOrd2 <- tryCheckedRewrite DestTail rsKeep2 dummyHooks emptyActive (MkRewriteSite fc0 keep2Fn [eaInt, eaInt] [uCrash, uExit] (TSum 0)) bOrd2 | Left _ => pure (Left "try_keep2")
  let chkOrder : UOpId -> Maybe (RegionEnd, ActiveValues) -> Bool
      chkOrder wantU (Just ((YieldValue u, bFin), _)) = case finishRoot (YieldValue u, bFin) of
        Right fg => case (bodyGraph fg).regions of [rgn] => u == wantU && rgn.stmts == [uCrash, uExit]; _ => False
        Left _ => False
      chkOrder _ _ = False
  ([xsUid], bInit) <- pure (initFnBuilder (fn 0 "test_peel" [(TSum 0, Owned)] (TSum 0))) | _ => pure (Left "init_peel")
  Right (_, sPE, rPeelE) <- applyRewriteKernel DestExpr rsPeel mHooks emptyActive (MkRewriteSite fc0 peelFn [] [xsUid] (TSum 0)) bInit | Left _ => pure (Left "kernel_peelE")
  Right (_, sPT, rPeelT) <- applyRewriteKernel DestTail rsPeel mHooks emptyActive (MkRewriteSite fc0 peelFn [] [xsUid] (TSum 0)) bInit | Left _ => pure (Left "kernel_peelT")
  rPeelBor <- tryCheckedRewrite DestTail rsPeel borHooks emptyActive (MkRewriteSite fc0 peelFn [] [xsUid] (TSum 0)) bInit
  let rhsSubstOk = (case rPeelE of Just ((uM, bM), _) => either (const False) (\fg => any (\nd => nd.instr == InstCall mirInfo.fnId && nd.src == [xsUid]) (bodyGraph fg).nodes) (finishRoot (YieldValue uM, bM)); Nothing => False)
        && (case rPeelT of Just ((TailTo fi us, bM), _) => fi.fnId == mirInfo.fnId && fi.mangledName == mirInfo.mangledName && us == [xsUid] && isRight (finishRoot (TailTo fi us, bM)); _ => False)
        && sPE == 1 && sPT == 1
  pure $ Right [okHO, chkOrder uCrash rOrd1, chkOrder uExit rOrd2, invalidRhs ("rewrite callee " ++ show mirFn ++ " ABI mismatch") rPeelBor, rhsSubstOk]

runW5TriZ : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto ls : Ref LSt (LowerState world)} ->
            CtorInfo -> Name -> Name -> Either RewriteReject CheckedRuleSet ->
            Either RewriteReject CheckedRuleSet -> Either RewriteReject CheckedRuleSet ->
            Core (Either String (List Bool))
runW5TriZ zCtor zCon fFn resJ12 resTriA resTriB = do
  Right rsJoin <- pure resJ12 | Left _ => pure (Left "admit_join")
  Right rsTriA <- pure resTriA | Left _ => pure (Left "admit_triA")
  Right rsTriB <- pure resTriB | Left _ => pure (Left "admit_triB")
  let fInfo = fn 4 "idr_f" [(TSum 0, Owned)] (TSum 0)
      zHooks = MkRewriteHooks (\_, fn, _ => ok (if fn == fFn then Just fInfo else Nothing)) (\_, cn, _ => ok (if cn == zCon then Just zCtor else Nothing))
      zTm : ClosedTerm; zTm = Ref fc0 (DataCon 0 0) zCon
      bTri0 = snd (initFnBuilder (fn 0 "test_tri" [] (TSum 0)))
  Right (uZ0, bTri1) <- pure (emitCon (MkLoc "t" 4 1) zCtor [] bTri0) | Left _ => pure (Left "emit_triZ")
  let actTri1 = recordPureCon bTri1 uZ0 zCon [] [] (TSum 0) emptyActive
  Right (uFZ, bTri2) <- pure (emitCall (MkLoc "t" 4 2) fInfo [uZ0] bTri1) | Left _ => pure (Left "emit_triF")
  let actTri2 = recordPureCall bTri2 uFZ fFn [] [uZ0] (TSum 0) actTri1
      siteTri = MkRewriteSite fc0 fFn [] [uFZ] (TSum 0)
  Right (_, sTA, rTriAE) <- applyRewriteKernel DestExpr rsTriA zHooks actTri2 siteTri bTri2 | Left _ => pure (Left "kernel_triAE")
  Right (_, _,   rTriBE) <- applyRewriteKernel DestExpr rsTriB zHooks actTri2 siteTri bTri2 | Left _ => pure (Left "kernel_triBE")
  Right (_, _,   rTriAT) <- applyRewriteKernel DestTail rsTriA zHooks actTri2 siteTri bTri2 | Left _ => pure (Left "kernel_triAT")
  Right (_, _,   rTriBT) <- applyRewriteKernel DestTail rsTriB zHooks actTri2 siteTri bTri2 | Left _ => pure (Left "kernel_triBT")
  let triSame = case (rTriAE, rTriBE, rTriAT, rTriBT) of
        (Just ((u1, _), _), Just ((u2, _), _), Just ((YieldValue u3, b3), _), Just ((YieldValue u4, b4), _)) =>
          u1 == uZ0 && u2 == uZ0 && u3 == uZ0 && u4 == uZ0 && sTA == 2 && isRight (finishRoot (YieldValue u3, b3)) && isRight (finishRoot (YieldValue u4, b4))
        _ => False
  rwZ <- newRef RW (initRewriteSession rsJoin)
  ([nUid], bZ0) <- pure (initFnBuilder (fn 0 "test_zcon" [(TSum 0, Owned)] (TSum 0))) | _ => pure (Left "init_zcon")
  Right (uCall, bZ1) <- pure (emitCall (MkLoc "test" 4 1) fInfo [nUid] bZ0) | Left _ => pure (Left "emit_zcall")
  Right () <- recordSessionCall rwZ uCall fFn [Erased fc0 Placeholder] [] LNil [nUid] (TSum 0) bZ1 | Left _ => pure (Left "sess_zcall")
  Right (uZ, bZ2) <- pure (emitCon (MkLoc "test" 5 1) zCtor [] bZ1) | Left _ => pure (Left "emit_zcon")
  Right () <- recordSessionCon rwZ uZ zCon [] LNil [] (TSum 0) bZ2 | Left _ => pure (Left "sess_zcon")
  Right rZ <- runSessionRewrite DestExpr rwZ zHooks fc0 fFn [zTm] [] LNil [uZ] (TSum 0) bZ2 | Left _ => pure (Left "sess_rZ")
  Right rPrev <- runSessionRewrite DestExpr rwZ zHooks fc0 fFn [Erased fc0 Placeholder] [] LNil [uCall] (TSum 0) bZ2 | Left _ => pure (Left "sess_rPrev")
  pure $ Right [triSame, isJust rZ && isJust rPrev]

runCompilerNativeWitnesses : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                             {auto ls : Ref LSt (LowerState world)} -> CtorInfo -> Core (List (String, Bool), List (String, Bool))
runCompilerNativeWitnesses zCtor = do
  revFn <- mkN "rev"; boolTy <- mkN "BoolT"; idFn <- mkN "polyId"
  keepFn <- mkN "keepFirst"; keep2Fn <- mkN "keepSecond"
  peelFn <- mkN "peelN"; mirFn <- mkN "mirrorN"
  fFn <- mkN "fnF"; reHead <- mkN "reHead"
  let zCon = zCtor.ctorName
  resFalse <- admit ["falseId"]
  resRev <- admit ["revLaw"]; resRen <- admit ["carrier"]; resLin <- admit ["linearLaw"]
  resKeep <- admit ["firstLaw"]; resKeep2 <- admit ["secondLaw"]; resPeel <- admit ["peelLaw"]
  resJ12 <- admit ["aIdem", "joinZero"]; resJ21 <- admit ["joinZero", "aIdem"]
  resTriA <- admit ["aIdem", "zZero", "joinZero"]; resTriB <- admit ["joinZero", "aZero", "zIdem"]
  resCond <- admit ["cond"]; resAbs <- admit ["absentEr"]; resBadC <- admit ["fake"]
  resTy <- admit ["absentTy"]; resEmpty <- admit ["emptyLaw"]; resFamily <- admit ["familyLaw"]
  resHet <- admit ["het"]; resSpec <- admit ["spec"]; resLDup <- admit ["dupOnce"]
  resLDrp <- admit ["dropOnce"]; resADup <- admit ["dupMany"]; resEsc <- admit ["escapeLaw"]
  field <- dependency "slotT" "MkDictT"
  (unsafeTrust, withheld) <- projection "probeT" "invokeT"
  (safeTrust, reduced) <- projection "probeP" "invokeP"
  invoke <- mkN "invokeT"; dict <- mkN "MkDictT"; zt <- mkN "ZT"; st <- mkN "ST"
  payload <- dependency "applyT" "MkDictT"
  trustedPayload <- isProofTermTrusted (Ref fc0 Func !(mkN "applyT"))
  mixed <- dependency "mixedLaw" "peelLaw"
  resMixed <- admit ["mixedLaw"]
  resPart <- admit ["loopLaw"]; resNCov <- admit ["missingLaw"]; resDiv <- admit ["divLaw"]
  -- Admission checks the proof before its endpoints. Check the checker's
  -- actual refusal cause so an unrelated untrusted rule cannot pass here.
  defs <- get Ctxt
  Just divRule <- lookupCtxtExact !(mkN "divLaw") defs.gamma | Nothing => throw (InternalError "divLaw")
  divCalls <- case divRule.totality.isCovering of
    NonCoveringCall ns => traverse getFullName ns
    _ => pure []
  resFor <- admit ["foreignLaw"]; resHO <- admit ["higher"]; resExp <- admit ["expand"]
  resCyc <- admit ["fg", "gf"]; resOv <- admit ["ov1", "ov2"]; resK12D <- admit ["reentry"]
  resDeepOv <- admit ["ovA", "ovB"]; resDeepSub <- admit ["subA", "subB"]
  resDeepJ1 <- admit ["step63", "zero63", "joinZero"]; resDeepJ2 <- admit ["joinZero", "zero63", "step63"]
  resDeepDj <- admit ["disjZ", "disjS"]
  impCases <- runImportWitnesses
  trials <- sequence [runW5Rev revFn boolTy resRev,
                      runW5OrdPeel idFn keepFn keep2Fn peelFn mirFn resRen resKeep resKeep2 resPeel,
                      runW5TriZ zCtor zCon fFn resJ12 resTriA resTriB]
  rtResults <- either failW5 (pure . packW5 . concat) (sequence trials)
  let permSame : Either RewriteReject CheckedRuleSet -> Either RewriteReject CheckedRuleSet -> Nat -> Bool
      permSame (Right s1) (Right s2) n = admittedRuleNames s1 == admittedRuleNames s2 && length (admittedRuleNames s1) == n
      permSame _ _ _ = False
      isUnj = hasReject (\case RjUnjoinableOverlap _ => True; _ => False)
  pure
    ( [ ("W2-pos1 direct Builtin.Equal rev(rev(xs))=xs admitted", isRight resRev)
     , ("W2-pos2 renamed authenticated wrapper carrier admitted", isRight resRen)
     , ("W2-pos3 Rig1 linear conservation admitted", isRight resLin)
     , ("W2-pos4 affine drop rule keepFirst admitted", isRight resKeep)
     , ("W2-pos5 joinable overlap + rule permutation invariance", permSame resJ12 resJ21 2)
     , ("W2-pos6 live Defs 65-eq deep joinable overlap + permutation invariance", permSame resDeepJ1 resDeepJ2 3)
     , ("W2-pos7 live Defs 65-eq deep disjointness f(S^63 Z) vs f(S^63 (S y)) admitted", isRight resDeepDj)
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
     , ("W2-neg8d a total declaration cannot turn constant zero into identity", isRejectKind RjUnknownDecl resFalse)
     , ("W2-pos9 nonpositive dictionary field read is total, with its pattern retained",
        case field of ([PatternOnly], False, IsTerminating) => True; _ => False)
     , ("W2-neg8g a total selector cannot enter a nonpositive dictionary while normalizing indices",
        case getFnArgs withheld of
          (Ref _ Func f, [_, first, _]) => case getFnArgs first of
            (Ref _ _ d, [_, Ref _ _ z, _]) => not unsafeTrust && f == invoke && d == dict && z == zt
            _ => False
          _ => False)
     , ("W2-pos10 positive dictionary projections reduce through both selected fields",
        case reduced of App _ (Ref _ _ s) (Ref _ _ z) => safeTrust && s == st && z == zt; _ => False)
     , ("W2-neg8e rebuilding the dictionary for self-application cannot prove termination",
        case payload of ([LeafUse], True, NotTerminating _) => not trustedPayload; _ => False)
     , ("W2-neg8f mixed calls retain both the call obligation and the assertion refusal",
        case mixed of
          ([BothUses], True, IsTerminating) => usesAssertion BothUses && isRejectKind RjUntrustedProof resMixed
          _ => False)
     , ("W2-neg9a crashing primitive Div head rejected", isRejectKind RjUntrustedProof resDiv &&
        not (null divCalls) && all (\n => show n == "prim__div_Int") divCalls && not (primIsPureTotal (Div IntType)))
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
  (pureCases, admCases, w5Cases) <- coreRun runAll (\e => die ("CORE_ERR " ++ show (getErrorLoc e))) pure
  (pPure, fPure) <- checkCases pureCases
  (pAdm, fAdm) <- checkCases admCases
  (pW5, fW5) <- checkCases w5Cases
  let passed = pPure + pAdm + pW5; failed = fPure + fAdm + fW5
      okAll = failed == 0 && (pPure,pAdm,pW5,passed) == (expectedPureCount,expectedAdmCount,expectedW5Count,expectedTotalCount)
  putStrLn ("SUMMARY: passed=" ++ show passed ++ " failed=" ++ show failed ++ " pure=" ++ show pPure ++ "/" ++ show expectedPureCount ++ " adm=" ++ show pAdm ++ "/" ++ show expectedAdmCount ++ " w5=" ++ show pW5 ++ "/" ++ show expectedW5Count ++ " total=" ++ show (passed + failed) ++ "/" ++ show expectedTotalCount)
  if okAll then exitSuccess else exitFailure
  where
    runAll : Core (List (String, Bool), List (String, Bool), List (String, Bool))
    runAll = do
      c <- newRef Ctxt !initDefs
      s <- newRef Syn initSyntax
      world <- catch fixtureWorld (\err => do
        text <- Idris.Error.errorText err
        coreLift (putStrLn text)
        throw err)
      Just buf <- coreLift (newBuffer 8) | Nothing => throw (InternalError "out of memory")
      let mods = [worldRoot world]
      Right providers <- sealProviders {hook = KnownFn} world noImports [] mods []
        | Left err => throw (InternalError (formatFrontErr err))
      let st0 = initialLowerState world buf mods False noImports providers
                  (\_, _ => throw (InternalError "unexpected support worker in rewrite"))
      z <- mkN "ZT"
      (0, zCtor :: _, _, reg0) <- pure (registerUnionSum st0.sumReg z [TUnit, TBig, TSum 0] [])
        | _ => throw (InternalError "missing recursive sum")
      (1, _, _, reg1) <- pure (registerUnionSum reg0 z [TClosure 0] [])
        | _ => throw (InternalError "missing closure sum")
      (2, _, _, reg2) <- pure (registerUnionSum reg1 z [TSum 1] [])
        | _ => throw (InternalError "missing nested sum")
      ls <- newRef LSt ({ sumReg := reg2 } st0)
      pureCases <- runPureWitnesses reg2
      (admCases, w5Cases) <- runCompilerNativeWitnesses zCtor
      pure (pureCases, admCases, w5Cases)
