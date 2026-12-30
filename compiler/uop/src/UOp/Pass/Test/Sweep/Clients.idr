-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Test.Sweep.Clients

import Data.DPair
import Data.List
import Data.Maybe
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.Pass
import UOp.Pass.Pipeline.Steps
import UOp.Proofs.Eval
import UOp.Typed
import UOp.Types
import UOp.Pass.Test.Sweep.Clients.Contracts
import UOp.Pass.Test.Sweep.Clients.Occurrences

%hide UOp.Arena.before
%default total

promoAllowed : SumTree ()
promoAllowed = stInsert 0 () STLeaf

promoSums : List (Nat, List (List Ty))
promoSums = [(0, [[clientI64], [clientI64, TSum 0]])]

promoC1, promoC2, promoInF, promoInS, promoOutF, promoOutS, promoRet : UOpNode
promoC1   = clientConst64 u7Id rTargetId 10
promoC2   = clientConst64 u20Id rTargetId 20
promoInF  = (mkStmtNode u9Id (TSum 0) rTargetId [u7Id] (InstCon 0 0 FreshCell)).node
promoInS  = (mkStmtNode u9Id (TSum 0) rTargetId [u7Id] (InstCon 0 0 StaticCell)).node
promoOutF = (mkStmtNode u10Id (TSum 0) rTargetId [u20Id, u9Id] (InstCon 0 1 FreshCell)).node
promoOutS = (mkStmtNode u10Id (TSum 0) rTargetId [u20Id, u9Id] (InstCon 0 1 StaticCell)).node
promoRet  = (mkTermNode u21Id rTargetId [u10Id] InstReturn).node

promoRgn : RegionNode
promoRgn = MkRegionNode rTargetId Nothing RgnFnBody [] [] [u7Id, u20Id, u9Id, u10Id] u21Id

promoNestedFn, promoNestedAfter : FnGraph
promoNestedFn    = MkFnGraph splitFnId "promo_nested" (TSum 0) rTargetId [promoC1, promoC2, promoInF, promoOutF, promoRet] [promoRgn]
promoNestedAfter = MkFnGraph splitFnId "promo_nested" (TSum 0) rTargetId [promoC1, promoC2, promoInS, promoOutS, promoRet] [promoRgn]

promoModule : FnGraph -> UIRModule
promoModule fn = MkUIRModule (splitFnId ::: []) (widen emptyBound splitFnId) promoSums [] [fn]

0 promoNestedOrderOk : ClosedPromoOrder Sweep.Clients.promoAllowed Sweep.Clients.promoNestedFn [] [Sweep.Clients.Contracts.u9Id, Sweep.Clients.Contracts.u10Id]
promoNestedOrderOk =
  PromoOrderCons (\el => absurd el) promoInF (There (There Here)) Refl 0 0 Refl Refl
    [DepImmortal promoC1 Here Refl Refl]
    (PromoOrderCons (\case Here impossible) promoOutF (There (There (There Here))) Refl 0 1 Refl Refl
      [DepImmortal promoC2 (There Here) Refl Refl, DepEarlier Here]
      PromoOrderNil)

0 promoNestedNodesRel :
  All2 (NodePromoRel Sweep.Clients.promoAllowed (promotedMapOf [Sweep.Clients.Contracts.u9Id, Sweep.Clients.Contracts.u10Id]))
       Sweep.Clients.promoNestedFn.nodes Sweep.Clients.promoNestedAfter.nodes
promoNestedNodesRel =
  Cons2 (PromoUnchanged Refl)
    (Cons2 (PromoUnchanged Refl)
      (Cons2 (PromoFreshToStatic 0 0 Refl Refl Refl Refl)
        (Cons2 (PromoFreshToStatic 0 1 Refl Refl Refl Refl)
          (Cons2 (PromoUnchanged Refl) Nil2))))

-- wrong order (`u10Id` before its dependency `u9Id`) rejected
0 promoWrongOrderRejected :
  ClosedPromoOrder Sweep.Clients.promoAllowed Sweep.Clients.promoNestedFn [] [Sweep.Clients.Contracts.u10Id, Sweep.Clients.Contracts.u9Id] -> Void
promoWrongOrderRejected (PromoOrderCons _ _ Here idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There Here) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepEarlier el] _) = absurd el
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ Here idEq _] _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ (There Here) idEq _] _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ (There (There Here)) _ imm] _) = absurd imm
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ (There (There (There Here))) _ imm] _) = absurd imm
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ (There (There (There (There Here)))) _ imm] _) = absurd imm
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ (There (There (There (There (There p))))) _ _] _) = absurd p
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There (There Here)))) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There (There (There p))))) _ _ _ _ _ _ _) = absurd p

-- Low-12-bit bucket-collision controls (IDs 0 and 4096 in the same function)
promoId0, promoIdLit, promoIdRet, promoId4096 : UOpId
promoId0    = idAt 0
promoIdLit  = idAt 1
promoIdRet  = idAt 2
promoId4096 = idAt 4096

promoCollideLit, promoCollideInF, promoCollideInS, promoCollideOutF, promoCollideOutS, promoCollideRet : UOpNode
promoCollideLit  = clientConst64 promoIdLit rTargetId 10
promoCollideInF  = (mkStmtNode promoId0 (TSum 0) rTargetId [promoIdLit] (InstCon 0 0 FreshCell)).node
promoCollideInS  = (mkStmtNode promoId0 (TSum 0) rTargetId [promoIdLit] (InstCon 0 0 StaticCell)).node
promoCollideOutF = (mkStmtNode promoId4096 (TSum 0) rTargetId [promoIdLit, promoId0] (InstCon 0 1 FreshCell)).node
promoCollideOutS = (mkStmtNode promoId4096 (TSum 0) rTargetId [promoIdLit, promoId0] (InstCon 0 1 StaticCell)).node
promoCollideRet  = (mkTermNode promoIdRet rTargetId [promoId4096] InstReturn).node

promoCollideRgn : RegionNode
promoCollideRgn = MkRegionNode rTargetId Nothing RgnFnBody [] [] [promoIdLit, promoId0, promoId4096] promoIdRet

promoCollideFn, promoCollideAfter : FnGraph
promoCollideFn    = MkFnGraph splitFnId "promo_collide" (TSum 0) rTargetId [promoCollideLit, promoCollideInF, promoCollideOutF, promoCollideRet] [promoCollideRgn]
promoCollideAfter = MkFnGraph splitFnId "promo_collide" (TSum 0) rTargetId [promoCollideLit, promoCollideInS, promoCollideOutS, promoCollideRet] [promoCollideRgn]

0 promoCollideOrderOk : ClosedPromoOrder Sweep.Clients.promoAllowed Sweep.Clients.promoCollideFn [] [Sweep.Clients.promoId0, Sweep.Clients.promoId4096]
promoCollideOrderOk =
  PromoOrderCons (\el => absurd el) promoCollideInF (There Here) Refl 0 0 Refl Refl
    [DepImmortal promoCollideLit Here Refl Refl]
    (PromoOrderCons (\case Here impossible) promoCollideOutF (There (There Here)) Refl 0 1 Refl Refl
      [DepImmortal promoCollideLit Here Refl Refl, DepEarlier Here]
      PromoOrderNil)

0 promoCollideNodesRel :
  All2 (NodePromoRel Sweep.Clients.promoAllowed (promotedMapOf [Sweep.Clients.promoId0, Sweep.Clients.promoId4096]))
       Sweep.Clients.promoCollideFn.nodes Sweep.Clients.promoCollideAfter.nodes
promoCollideNodesRel =
  Cons2 (PromoUnchanged Refl)
    (Cons2 (PromoFreshToStatic 0 0 Refl Refl Refl Refl)
      (Cons2 (PromoFreshToStatic 0 1 Refl Refl Refl Refl)
        (Cons2 (PromoUnchanged Refl) Nil2)))

0 promoCollideWrongOrderRejected :
  ClosedPromoOrder Sweep.Clients.promoAllowed Sweep.Clients.promoCollideFn [] [Sweep.Clients.promoId4096, Sweep.Clients.promoId0] -> Void
promoCollideWrongOrderRejected (PromoOrderCons _ _ Here idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There Here) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepEarlier el] _) = absurd el
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepImmortal _ Here idEq _] _) = absurd (cong (.ordinal) idEq)
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepImmortal _ (There Here) _ imm] _) = absurd imm
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepImmortal _ (There (There Here)) _ imm] _) = absurd imm
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepImmortal _ (There (There (There Here))) _ imm] _) = absurd imm
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepImmortal _ (There (There (There (There p)))) _ _] _) = absurd p
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There (There (There p)))) _ _ _ _ _ _ _) = absurd p

0 promoCollideDup4096Rejected :
  ClosedPromoOrder Sweep.Clients.promoAllowed Sweep.Clients.promoCollideFn [] [Sweep.Clients.promoId0, Sweep.Clients.promoId4096, Sweep.Clients.promoId4096] -> Void
promoCollideDup4096Rejected (PromoOrderCons _ _ _ _ _ _ _ _ _ (PromoOrderCons _ _ _ _ _ _ _ _ _ (PromoOrderCons notSeen _ _ _ _ _ _ _ _ _))) =
  notSeen Here

-- Check linkage on the actual output, so the revision cannot be supplied by a caller.
promotion : (fn, expected : FnGraph) -> List UOpId -> Tested String
promotion fn expected order = do
  src <- fixture ProgramImage fn.fnName (promoModule fn)
  entered <- assertOk fn.fnName (checkLinked PhPostArrays noImports (promoModule fn))
  Just (Element () closed) <- pure (checkClosedPromoSums (promoModule fn) promoAllowed)
    | Nothing => Left (Broken (fn.fnName ++ " rejected closed sums"))
  PromotedFunctionBy out witness _ <- assertOk fn.fnName (promoteFnFromOrder promoAllowed fn order)
  finished <- assertOk fn.fnName (checkLinked PhPostArrays noImports (promoModule out))
  let 0 step : Revision src Nothing Nothing PhPostArrays PhPostArrays (promoModule fn) (promoModule out)
      step = promoteStaticRevision entered finished Refl Refl Refl Refl closed (Cons2 witness Nil2)
  assertEq (fn.fnName ++ " exact promotion") True (out == expected)

pull2x2Result : Either PullLookupError (Bool, Nat, Nat)
pull2x2Result =
  let i64Ty = TInt W64 Signed
      uX = idAt 0; uE0 = idAt 1; uE1 = idAt 2; uC0 = idAt 3; uC1 = idAt 4
      uPI = idAt 5; uPJ = idAt 6; uB = idAt 7; uBT = idAt 8; uA = idAt 9
      uS = idAt 10; uRes = idAt 11; uRet = idAt 12
      rRoot = idAt 0; rBody = idAt 1
      lit : UOpId -> Integer -> UOpNode
      lit u v = allocatedNode u i64Ty rRoot [] (InstConst (CBits W64 Signed v))
      bNd  = allocatedNode uB (TArray 2 i64Ty) rRoot [uE0, uE1] (InstArrayBuild 2 rBody)
      btNd = allocatedNode uBT i64Ty rBody [uPJ] InstReturn
      aNd  = allocatedNode uA i64Ty rRoot [uB, uC0, uC1] InstArrayIndex
      sNd  = allocatedNode uS i64Ty rRoot [uX, uC0] (InstAlu AluAdd)
      rNd  = allocatedNode uRes (TSum 0) rRoot [uX, uA, uS] (InstCon 0 0 FreshCell)
      tNd  = allocatedNode uRet (TSum 0) rRoot [uRes] InstReturn
      rootR = MkRegionNode rRoot Nothing RgnFnBody [MkBlockArg uX i64Ty Borrow] [] [uE0, uE1, uC0, uC1, uB, uA, uS, uRes] uRet
      bodyR = MkRegionNode rBody (Just rRoot) RgnArrayBody [MkBlockArg uPI i64Ty Borrow, MkBlockArg uPJ i64Ty Borrow] [] [] uBT
      f = MkFnGraph (idAt 0) "pull2x2" (TSum 0) rRoot
            [lit uE0 2, lit uE1 2, lit uC0 0, lit uC1 1, bNd, btNd, aNd, sNd, rNd, tNd] [rootR, bodyR]
      kept = take 4 f.nodes ++ [sNd, allocatedNode uRes (TSum 0) rRoot [uX, uC1, uS] (InstCon 0 0 FreshCell)]
      expected = MkFnGraph f.fnId f.fnName f.retTy f.root (kept ++ [tNd])
                   [MkRegionNode rRoot Nothing RgnFnBody rootR.args [] (map (.nodeId) kept) uRet]
  in case runST (\scope => fusePullRoundST {s=scope} {plain=[]} f (countBuilds f) Refl) of
       NoPullCandidates _ => Right (False, 0, countBuilds f)
       FuseStepFailed err => Left err
       FusedPullStep out _ _ n left _ _ => Right (out == expected, n, left)

pullRound : Tested String
pullRound = case pull2x2Result of
  Left err => Left (Refused "2x2 pull" err)
  Right observed => assertEq "2x2 exact pull" (True, 1, 0) observed

export
promotionChecks : Tested (List String)
promotionChecks = sequence
  [ promotion promoNestedFn promoNestedAfter [u9Id, u10Id]
  , promotion promoCollideFn promoCollideAfter [promoId0, promoId4096]
  , pullRound
  , "PASS: stale permission check" <$ assertEq "stale permission check" True stalePermissionCheck
  , "PASS: section 4 controls" <$ assertEq "section 4 controls" True section4Controls
  , "PASS: strict rewrite and effect controls" <$ strictRewriteControls ]

failing "MkFnPromoProof is private"
  forgedMkFnPromoProof : let _ = MkFnPromoProof in ()

-- untouched node claimed in promotion order rejected
0 promoUntouchedInOrderRejected :
  NodePromoRel Sweep.Clients.promoAllowed (promotedMapOf [Sweep.Clients.Contracts.u9Id])
    Sweep.Clients.promoInF Sweep.Clients.promoInF -> Void
promoUntouchedInOrderRejected (PromoUnchanged notProm) = absurd notProm
promoUntouchedInOrderRejected (PromoFreshToStatic _ _ Refl _ _ eq) = case eq of {}

-- dynamic BlockArg field rejected
promoDynArgCon, promoDynArgRet : UOpNode
promoDynArgCon = (mkStmtNode u9Id (TSum 0) rTargetId [u11Id] (InstCon 0 0 FreshCell)).node
promoDynArgRet = (mkTermNode u21Id rTargetId [u9Id] InstReturn).node

promoDynArgFn : FnGraph
promoDynArgFn =
  MkFnGraph splitFnId "promo_dyn_arg" (TSum 0) rTargetId
    [promoDynArgCon, promoDynArgRet]
    [MkRegionNode rTargetId Nothing RgnFnBody [MkBlockArg u11Id clientI64 Borrow] [] [u9Id] u21Id]

0 promoDynArgRejected :
  ClosedPromoOrder Sweep.Clients.promoAllowed Sweep.Clients.promoDynArgFn [] [Sweep.Clients.Contracts.u9Id] -> Void
promoDynArgRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepEarlier el] _) = absurd el
promoDynArgRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ Here idEq _] _) = absurd (cong (.ordinal) idEq)
promoDynArgRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ (There Here) idEq _] _) = absurd (cong (.ordinal) idEq)
promoDynArgRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ (There (There p)) _ _] _) = absurd p
promoDynArgRejected (PromoOrderCons _ _ (There Here) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoDynArgRejected (PromoOrderCons _ _ (There (There p)) _ _ _ _ _ _ _) = absurd p

-- dynamic InstAlu field rejected
promoDynAlu, promoDynAluCon, promoDynAluRet : UOpNode
promoDynAlu    = (mkPureNode u9Id clientI64 rTargetId [u7Id, u7Id] (InstAlu AluAdd)).node
promoDynAluCon = (mkStmtNode u10Id (TSum 0) rTargetId [u9Id] (InstCon 0 0 FreshCell)).node
promoDynAluRet = (mkTermNode u21Id rTargetId [u10Id] InstReturn).node

promoDynAluFn : FnGraph
promoDynAluFn =
  MkFnGraph splitFnId "promo_dyn_alu" (TSum 0) rTargetId
    [promoC1, promoDynAlu, promoDynAluCon, promoDynAluRet]
    [MkRegionNode rTargetId Nothing RgnFnBody [] [] [u7Id, u9Id, u10Id] u21Id]

0 promoDynAluRejected :
  ClosedPromoOrder Sweep.Clients.promoAllowed Sweep.Clients.promoDynAluFn [] [Sweep.Clients.Contracts.u10Id] -> Void
promoDynAluRejected (PromoOrderCons _ _ Here idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There Here) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepEarlier el] _) = absurd el
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepImmortal _ Here idEq _] _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepImmortal _ (There Here) _ imm] _) = absurd imm
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepImmortal _ (There (There Here)) idEq _] _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepImmortal _ (There (There (There Here))) idEq _] _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepImmortal _ (There (There (There (There p)))) _ _] _) = absurd p
promoDynAluRejected (PromoOrderCons _ _ (There (There (There Here))) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There (There (There (There p)))) _ _ _ _ _ _ _) = absurd p

-- changed constructor tag rejected (`cid 0 -> cid 1`)
0 promoChangedTagRejected :
  NodePromoRel Sweep.Clients.promoAllowed (promotedMapOf [Sweep.Clients.Contracts.u9Id])
    Sweep.Clients.promoInF
    (mkStmtNode Sweep.Clients.Contracts.u9Id (TSum 0) Sweep.Clients.Contracts.rTargetId [Sweep.Clients.Contracts.u7Id] (InstCon 0 1 StaticCell)).node ->
  Void
promoChangedTagRejected (PromoFreshToStatic _ _ Refl _ _ eq) = case eq of {}

-- self-cycle rejected (`u9Id` depends on `u9Id`)
promoSelfCycleCon : UOpNode
promoSelfCycleCon = (mkStmtNode u9Id (TSum 0) rTargetId [u9Id] (InstCon 0 0 FreshCell)).node

promoSelfCycleFn : FnGraph
promoSelfCycleFn =
  MkFnGraph splitFnId "promo_self_cycle" (TSum 0) rTargetId
    [promoSelfCycleCon, promoDynArgRet]
    [MkRegionNode rTargetId Nothing RgnFnBody [] [] [u9Id] u21Id]

0 promoSelfCycleRejected :
  ClosedPromoOrder Sweep.Clients.promoAllowed Sweep.Clients.promoSelfCycleFn [] [Sweep.Clients.Contracts.u9Id] -> Void
promoSelfCycleRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepEarlier el] _) = absurd el
promoSelfCycleRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ Here Refl imm] _) = absurd imm
promoSelfCycleRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ (There Here) idEq _] _) = absurd (cong (.ordinal) idEq)
promoSelfCycleRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ (There (There p)) _ _] _) = absurd p
promoSelfCycleRejected (PromoOrderCons _ _ (There Here) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoSelfCycleRejected (PromoOrderCons _ _ (There (There p)) _ _ _ _ _ _ _) = absurd p

-- duplicate ID in promotion order rejected (A6 `notSeen` obligation)
0 promoDuplicateOrderRejected :
  ClosedPromoOrder Sweep.Clients.promoAllowed Sweep.Clients.promoNestedFn [] [Sweep.Clients.Contracts.u9Id, Sweep.Clients.Contracts.u9Id] -> Void
promoDuplicateOrderRejected (PromoOrderCons _ _ _ _ _ _ _ _ _ (PromoOrderCons notSeen _ _ _ _ _ _ _ _ _)) = notSeen Here

-- unique caller (non-identity) rejected
promoUniqueField, promoUniqueRet : UOpNode
promoUniqueField = (mkStmtNode u9Id clientI64 rTargetId [u11Id] (InstField 0 0 0)).node
promoUniqueRet   = (mkTermNode u21Id rTargetId [u9Id] InstReturn).node

promoUniqueFn : FnGraph
promoUniqueFn =
  MkFnGraph splitFnId "promo_unique_caller" clientI64 rTargetId
    [promoUniqueField, promoUniqueRet]
    [MkRegionNode rTargetId Nothing RgnFnBody [MkBlockArg u11Id (TSum 0) Unique] [] [u9Id] u21Id]

promoUniqueCallerMod : UIRModule
promoUniqueCallerMod =
  MkUIRModule (splitFnId ::: []) (widen emptyBound splitFnId) promoSums [] [promoNestedFn, promoUniqueFn]

0 promoUniqueCallerRejected :
  ClosedPromoSums Sweep.Clients.promoUniqueCallerMod Sweep.Clients.promoAllowed -> Void
promoUniqueCallerRejected closed =
  let _ :: noU :: [] = closed.noUnique
      [argOk] = noU Refl
      [bad] = argOk
  in absurd (bad Refl 0 Refl)

-- `Sweep.unchanged` remains strictly `m -> m`
failing "Mismatch between"
  0 promoUnchangedRejectsDifferentOutput :
    {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : PassInput hw imports) ->
    (0 lAfter : LinkedProof PhPostArrays imports (promoModule Sweep.Clients.promoNestedAfter)) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays (promoModule Sweep.Clients.promoNestedFn) (promoModule Sweep.Clients.promoNestedAfter)
  promoUnchangedRejectsDifferentOutput src lAfter = unchanged lAfter
