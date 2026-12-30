-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Core.AutoSearch
import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.LinearCheck
import Core.Normalise
import Core.Normalise.Convert
import Core.Normalise.Eval
import Core.Termination
import Core.TTC
import Core.Unify
import Core.Value
import Data.List
import Data.Maybe
import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.VarSet
import Libraries.Data.WithDefault
import System
import TTImp.Elab.Check
import TTImp.Elab.Delayed

%default total

intTy : Term vs
intTy = PrimVal EmptyFC (PrT IntType)

closed : ClosedTerm -> ClosedClosure
closed = MkClosure Leaf defaultOpts EmptyL Env.empty

slots : ClosedClosure -> ClosedClosure -> LocalEnv [] [UN Underscore, UN Underscore]
slots a b = ConsL a (ConsL b EmptyL)

-- Each step holds its predecessor twice but only reads the second slot.
-- The let body reads its binder, not the first slot.
fan : Nat -> ClosedClosure -> ClosedClosure
fan Z cl = cl
fan (S n) cl =
  let x = fan n cl in
  MkClosure Leaf defaultOpts (slots x x) Env.empty
    (Bind EmptyFC (UN Underscore) (Let EmptyFC top (Local EmptyFC Nothing 1 (Later First)) intTy)
      (Local EmptyFC Nothing 0 First))

call : Name -> ClosedClosure -> ClosedClosure
call f x = MkClosure Leaf withHoles (ConsL {x = UN Underscore} x EmptyL) Env.empty
  (App EmptyFC (Ref EmptyFC Func f) (Local EmptyFC Nothing 0 First))

require : String -> Bool -> Core ()
require label True = pure ()
require label False = throw (InternalError label)

record SolverSnap where
  constructor MkSolverSnap
  holeIds     : List Int
  guessIds    : List Int
  constrIds   : List Int
  noSolveIds  : List Int
  solvedCnt   : Int
  epochNum    : Int
  frontierIds : List Int
  entries     : List (Int, Maybe (String, String, List Nat))

Eq SolverSnap where
  a == b = a.holeIds == b.holeIds
        && a.guessIds == b.guessIds
        && a.constrIds == b.constrIds
        && a.noSolveIds == b.noSolveIds
        && a.solvedCnt == b.solvedCnt
        && a.epochNum == b.epochNum
        && a.frontierIds == b.frontierIds
        && a.entries == b.entries

covering
snapshotSolver : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                 List Int -> Core SolverSnap
snapshotSolver ids = do
  ust <- get UST
  defs <- get Ctxt
  ents <- traverse (snapEntry defs) ids
  pure (MkSolverSnap
          (sort (IntMap.keys ust.holes))
          (sort (IntMap.keys (allGuesses ust.guesses)))
          (sort (IntMap.keys ust.constraints))
          (sort (noSolveKeys ust))
          ust.solvedCount
          ust.epoch
          (sort (IntMap.keys defs.frontiers))
          ents)
  where
    snapEntry : Defs -> Int -> Core (Int, Maybe (String, String, List Nat))
    snapEntry defs i = do
      mg <- lookupCtxtExact (Resolved i) (gamma defs)
      pure (i, map (\g => (show g.type, show g.definition, NatSet.toList g.eraseArgs)) mg)

covering
assertRefusedUnchanged : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                         String -> List Int -> Core Bool -> Core ()
assertRefusedUnchanged label ids act = do
  before <- snapshotSolver ids
  ok <- act
  after <- snapshotSolver ids
  require (label ++ ": unexpectedly accepted") (not ok)
  require (label ++ ": solver state mutated on refusal") (before == after)

covering
assertLeftUnchanged : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                      String -> List Int -> Core (Either String ()) -> Core ()
assertLeftUnchanged label ids act = do
  before <- snapshotSolver ids
  Left _ <- act
    | Right () => throw (InternalError (label ++ ": unexpectedly accepted"))
  after <- snapshotSolver ids
  require (label ++ ": solver state mutated on refusal") (before == after)

covering
assertThrowsUnchanged : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                        String -> List Int -> Core a -> Core ()
assertThrowsUnchanged label ids act = do
  before <- snapshotSolver ids
  threw <- catch (ignore act *> pure False) (\_ => pure True)
  after <- snapshotSolver ids
  require (label ++ ": unexpectedly succeeded") threw
  require (label ++ ": solver state mutated on throw") (before == after)

covering
assertRollback : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                        String -> List Int -> Core a -> Core ()
assertRollback label ids act = do
  before <- snapshotSolver ids
  threw <- catch (ignore act *> pure False) (\_ => pure True)
  after <- snapshotSolver ids
  require (label ++ ": unexpectedly succeeded") threw
  require (label ++ ": rollback must restore values and advance epoch once")
    (({ epochNum := before.epochNum + 1 } before) == after)

covering
inFreshWorld : ({auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Core a) -> Core a
inFreshWorld act = do
  defs0 <- initDefs
  c <- newRef Ctxt defs0
  u <- newRef UST initUState
  act {c = c} {u = u}

covering
inFreshUST : {auto c : Ref Ctxt Defs} -> ({auto u : Ref UST UState} -> Core a) -> Core a
inFreshUST act = do
  u <- newRef UST initUState
  act {u = u}

namespace QttOracle
  -- Standalone reference QTT oracle outside trusted Core/TTImp/Idris namespaces.
  -- Checks Pi arity (<= piCount), domains (even at Rig0), lazy reasons,
  -- TDelayed rig propagation, exact-1 linearity, affine ambient prefix,
  -- and strict Rig0 usage without calling Core.LinearCheck or Core.Unify.
  data OTy = OTPrim PrimType | OTMetaRef Name | OTType | OTDelay LazyReason OTy | OTPi RigCount OTy OTy

  eqTy : OTy -> OTy -> Bool
  eqTy (OTPrim a) (OTPrim b) = a == b
  eqTy (OTMetaRef a) (OTMetaRef b) = a == b
  eqTy OTType OTType = True
  eqTy (OTDelay r a) (OTDelay r' b) = compatible r r' && eqTy a b
  eqTy (OTPi q a b) (OTPi q' a' b') = q == q' && eqTy a a' && eqTy b b'
  eqTy _ _ = False

  toOTy : {0 vs : Scope} -> Term vs -> Maybe OTy
  toOTy (PrimVal _ (PrT p)) = Just (OTPrim p)
  toOTy (Ref _ _ n) = Just (OTMetaRef n)
  toOTy (TType {}) = Just OTType
  toOTy (TDelayed _ r t) = OTDelay r <$> toOTy t
  toOTy (Bind _ _ (Pi _ q _ dom) sc) = [| OTPi (pure q) (toOTy dom) (toOTy sc) |]
  toOTy (Bind _ _ (Let {}) sc) = toOTy sc
  toOTy _ = Nothing

  constTy : Constant -> Maybe OTy
  constTy c = OTPrim <$> primType c

  addUse : RigCount -> RigCount -> RigCount
  addUse = (|+|)

  zipUses : List RigCount -> List RigCount -> List RigCount
  zipUses [] ys = ys
  zipUses xs [] = xs
  zipUses (x :: xs) (y :: ys) = addUse x y :: zipUses xs ys

  zeroUses : Nat -> List RigCount
  zeroUses Z = []
  zeroUses (S k) = erased :: zeroUses k

  useAt : Nat -> RigCount -> Nat -> List RigCount
  useAt Z r (S k) = r :: zeroUses k
  useAt (S i) r (S k) = erased :: useAt i r k
  useAt _ _ Z = []

  lookupIdx : Nat -> List (RigCount, OTy) -> Maybe (RigCount, OTy)
  lookupIdx Z (x :: _) = Just x
  lookupIdx (S i) (_ :: xs) = lookupIdx i xs
  lookupIdx _ [] = Nothing

  isTop : RigCount -> Bool
  isTop RigW = True
  isTop _ = False

  mutual
    synth : {0 vs : Scope} -> List (Name, OTy) -> RigCount -> List (RigCount, OTy) ->
            Term vs -> Maybe (OTy, List RigCount)
    synth _ rig env (Local _ _ idx _) = do
      (avail, ty) <- lookupIdx idx env
      if avail < rig then Nothing else Just (ty, useAt idx rig (length env))
    synth ctx _ env (Ref _ _ n) = do
      ty <- lookup n ctx
      Just (ty, zeroUses (length env))
    synth _ _ env (PrimVal _ c) = do
      ty <- constTy c
      Just (ty, zeroUses (length env))
    synth _ _ env (TType {}) = Just (OTType, zeroUses (length env))
    synth ctx rig env (TDelayed _ _ ty) = do
      u <- check ctx rig env ty OTType
      Just (OTType, u)
    synth ctx rig env (TDelay _ d ty val) = do
      oty <- toOTy ty
      u <- check ctx rig env val oty
      Just (OTDelay d.reason oty, u)
    synth ctx rig env (TForce _ r val) = do
      (vty, u) <- synth ctx rig env val
      case vty of
           OTDelay r' inner => if compatible r r' then Just (inner, u) else Nothing
           _ => Nothing
    synth ctx rig env (App _ fn a) = do
      (OTPi q dom res, hu) <- synth ctx rig env fn | _ => Nothing
      au <- check ctx (rig |*| q) env a dom
      Just (res, zipUses hu au)
    synth _ _ _ _ = Nothing

    check : {0 vs : Scope} -> List (Name, OTy) -> RigCount -> List (RigCount, OTy) ->
            Term vs -> OTy -> Maybe (List RigCount)
    check ctx rig env (Bind _ _ (Lam _ q _ _) sc) (OTPi pq pdom pcod) =
      if q /= pq then Nothing else do
        let bodyRig = if isErased rig then erased else linear
        let env0 = if rig == top
                      then map (\(r, t) => (if isLinear r then erased else r, t)) env
                      else env
        su <- check ctx bodyRig ((q, pdom) :: env0) sc pcod
        case su of
             used :: rest =>
               if isErased bodyRig || not (isLinear pq) || isLinear used
                  then Just rest
                  else Nothing
             [] => Nothing
    check ctx rig env (Bind _ _ (Let _ q val ty) sc) exp = do
      oty <- toOTy ty
      let valRig = if isErased rig then erased else (if isErased q then erased else linear)
      vu <- check ctx valRig env val oty
      let letQ = if not (isErased q) && any (\(u, (avail, _)) => not (isErased u) && isLinear avail) (zip vu env)
                    then linear else q
      su <- check ctx rig ((letQ, oty) :: env) sc exp
      case su of
           used :: rest =>
             if isErased rig || not (isLinear letQ) || isLinear used
                then Just (zipUses vu rest)
                else Nothing
           [] => Nothing
    check ctx rig env (TDelay _ d ty val) (OTDelay r inner) = do
      oty <- toOTy ty
      if compatible d.reason r && eqTy oty inner
         then check ctx rig env val inner
         else Nothing
    check _ rig env (Erased _ Placeholder) _ =
      if isErased rig then Just (zeroUses (length env)) else Nothing
    check ctx rig env tm exp = do
      (got, u) <- synth ctx rig env tm
      if eqTy got exp then Just u else Nothing

  checkAmbient : {0 vs : Scope} -> List (Name, OTy) -> RigCount -> Nat ->
                 List (RigCount, OTy) -> Term vs -> OTy -> Maybe (List RigCount)
  checkAmbient ctx rig (S k) env (Bind _ _ (Lam _ q _ _) sc) (OTPi pq pdom pcod) =
    if q /= pq then Nothing else do
      let bodyRig = if isErased rig then erased else linear
      let env0 = if rig == top
                    then map (\(r, t) => (if isLinear r then erased else r, t)) env
                    else env
      su <- checkAmbient ctx bodyRig k ((q, pdom) :: env0) sc pcod
      case su of
           used :: rest =>
             if isErased bodyRig || not (isLinear pq) || not (isTop used)
                then Just rest
                else Nothing
           [] => Nothing
  checkAmbient ctx rig (S k) env (Bind _ _ (Let _ q val ty) sc) exp = do
    oty <- toOTy ty
    let valRig = if isErased rig then erased else (if isErased q then erased else linear)
    vu <- check ctx valRig env val oty
    let letQ = if not (isErased q) && any (\(u, (avail, _)) => not (isErased u) && isLinear avail) (zip vu env)
                  then linear else q
    su <- checkAmbient ctx rig k ((letQ, oty) :: env) sc exp
    case su of
         used :: rest =>
           if isErased rig || not (isLinear letQ) || not (isTop used)
              then Just (zipUses vu rest)
              else Nothing
         [] => Nothing
  checkAmbient ctx rig Z env tm exp = check ctx rig env tm exp
  checkAmbient _ _ _ _ _ _ = Nothing

  export
  checkClosed : List (Name, ClosedTerm) -> RigCount -> Nat -> ClosedTerm -> ClosedTerm -> Bool
  checkClosed ctx rig amb rhs ty = isJust $ do
    octx <- traverse (\(n, t) => (n,) <$> toOTy t) ctx
    oty <- toOTy ty
    checkAmbient octx rig amb [] rhs oty

covering
witnessTy : Name -> Term vs
witnessTy = Ref EmptyFC (TyCon 0)

covering
worlds : Core ()
worlds = do
  -- 20. Two-world cross-world ticket replay (same numeric ID, same epoch, same Hole 0 Inference).
  let strTy : ClosedTerm = PrimVal EmptyFC (PrT StringType)
  (idW1, epW1, tW1) <- inFreshWorld $ do
    nm1 <- intern "worldHole"
    (hid1, htm1) <- newMeta EmptyFC top Env.empty (MN nm1 0) intTy (Hole 0 Inference) True
    ep1 <- currentEpoch
    Admitted t1 <- admitSolution Env.empty htm1 (PrimVal EmptyFC (I 3))
      | Rejected msg => throw (InternalError ("world1 admit failed: " ++ msg))
    pure (hid1, ep1, t1)
  -- 20a. World 2: String vs Int at identical numeric ID and epoch.
  inFreshWorld $ do
    nm2 <- intern "worldHole"
    (hid2, _) <- newMeta EmptyFC top Env.empty (MN nm2 0) strTy (Hole 0 Inference) True
    ep2 <- currentEpoch
    require "world2 numeric ID/epoch did not match world1" (hid2 == idW1 && ep2 == epW1)
    assertLeftUnchanged "cross-world Int->String validateTicketGroup" [hid2] (validateTicketGroup Nothing [tW1])
    assertLeftUnchanged "cross-world Int->String commitTicketGroup" [hid2] (commitTicketGroup Nothing [tW1])
    assertRefusedUnchanged "cross-world Int->String commitTicket" [hid2] (commitTicket tW1)
  -- 20b. World 2b: equal type Int vs Int (with its own initialized solverWorld).
  inFreshWorld $ do
    nm2b <- intern "worldHole"
    (hid2b, htm2b) <- newMeta EmptyFC top Env.empty (MN nm2b 0) intTy (Hole 0 Inference) True
    ep2b <- currentEpoch
    require "world2b numeric ID/epoch did not match world1" (hid2b == idW1 && ep2b == epW1)
    Admitted tLocal <- admitSolution Env.empty htm2b (PrimVal EmptyFC (I 7))
      | Rejected msg => throw (InternalError ("world2b local admit failed: " ++ msg))
    discardTicket tLocal
    assertLeftUnchanged "cross-world Int->Int commitTicketGroup" [hid2b] (commitTicketGroup Nothing [tW1])
  -- 20d. Cross-world ticket carrying deferred obligation (?A : Type, ?h : ?A, admit ?h := 3).
  (aW1, hW1, epPolyW1, tPolyW1) <- inFreshWorld $ do
    nmA <- intern "worldPolyA"
    nmH <- intern "worldPolyH"
    (aid, atm) <- newMeta EmptyFC top Env.empty (MN nmA 0) (TType EmptyFC (MN nmA 1)) (Hole 0 Inference) True
    (hid, htm) <- newMeta EmptyFC top Env.empty (MN nmH 0) atm (Hole 0 Inference) True
    ep <- currentEpoch
    Admitted t <- admitSolution Env.empty htm (PrimVal EmptyFC (I 3))
      | Rejected msg => throw (InternalError ("world1p poly admit failed: " ++ msg))
    pure (aid, hid, ep, t)
  inFreshWorld $ do
    nmA <- intern "worldPolyA"
    nmH <- intern "worldPolyH"
    (aid3, atm3) <- newMeta EmptyFC top Env.empty (MN nmA 0) (TType EmptyFC (MN nmA 1)) (Hole 0 Inference) True
    (hid3, _) <- newMeta EmptyFC top Env.empty (MN nmH 0) atm3 (Hole 0 Inference) True
    ep3 <- currentEpoch
    require "world3 poly IDs/epoch did not match world1p" (aid3 == aW1 && hid3 == hW1 && ep3 == epPolyW1)
    assertLeftUnchanged "cross-world deferred-obligation commitTicketGroup" [aid3, hid3]
      (commitTicketGroup Nothing [tPolyW1])
    require "world3 ?A closed on cross-world refusal" !(isCurrentHole aid3)
    require "world3 ?h closed on cross-world refusal" !(isCurrentHole hid3)

covering
otherSolver : {auto c : Ref Ctxt Defs} -> Int -> SolutionTicket -> Core ()
otherSolver sameCtxtId sameCtxtTicket =
  inFreshUST $
    assertRefusedUnchanged "same-Ctxt different-UST commitTicket" [sameCtxtId] (commitTicket sameCtxtTicket)

covering
checkGrid : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> List (Name, ClosedTerm) -> (String, RigCount, Nat, ClosedTerm, ClosedTerm, Bool) -> Core ()
checkGrid oracleCtx (lbl, rig, amb, rhs, ty, expected) = do
        let oracleOk = QttOracle.checkClosed oracleCtx rig amb rhs ty
        require (lbl ++ ": oracle mismatch") (oracleOk == expected)
        actual <- catch (ignore (checkSolutionQTT EmptyFC rig amb rhs ty) *> pure True) (\_ => pure False)
        require (lbl ++ ": checker disagreed with oracle") (actual == oracleOk)

constIntDef : Name -> ClosedTerm -> GlobalDef
constIntDef n rhs = newDef EmptyFC n top [] intTy (specified Public)
                      (PMDef defaultPI [] (LiveBody (STerm 0 rhs) []))

covering
witnessTelescopeAndStrat : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                           Ident -> Ident -> Ident -> Name -> ClosedTerm -> Core ()
witnessTelescopeAndStrat stem boolNm gName bx linBoolToInt = do
  -- 15. Frozen CheckedTelescope with erased reasons for A3.
  let telTy : ClosedTerm =
        Bind EmptyFC (MN stem 42) (Pi EmptyFC erased Explicit intTy)
          (Bind EmptyFC (MN stem 43) (Pi EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
            (Bind EmptyFC (MN stem 44) (Pi EmptyFC top Explicit (TType EmptyFC (MN stem 45)))
              (Bind EmptyFC (MN stem 46) (Pi EmptyFC top Explicit intTy) intTy)))
      telDef : GlobalDef = { eraseArgs := NatSet.insert 1 NatSet.empty }
                             (newDef EmptyFC (MN stem 47) top [] telTy (specified Public) None)
  tel <- checkedTelescope !(get Ctxt) telDef
  case tel of
       CheckedBind _ _ _ _ _ _ r0
         (CheckedBind _ _ _ _ _ _ r1
           (CheckedBind _ _ _ _ _ _ r2
             (CheckedBind _ _ _ _ _ _ r3
               (CheckedReturn _)))) =>
         require "checkedTelescope erase reasons wrong"
           (r0 == DeclaredZero && r1 == UnusedLinear && r2 == ErasedByType && r3 == KeptRuntime)
       _ => throw (InternalError "checkedTelescope shape mismatch")

  -- 16. Fail-closed universe stratification check for proof authority.
  stratOkNm <- intern "witnessStratOk"
  let natIdTy : ClosedTerm = Bind EmptyFC (MN stem 48) (Pi EmptyFC top Explicit intTy) intTy
      natIdBody : Body [MN stem 48] = LiveBody (STerm 0 (Local EmptyFC Nothing 0 First)) []
  stratOkId <- addDef (UN (Basic stratOkNm))
    (newDef EmptyFC (UN (Basic stratOkNm)) top [] natIdTy (specified Public) (PMDef defaultPI [MN stem 48] natIdBody))
  require "stratified Nat -> Nat proof rejected"
    (!(checkProofStratified [Resolved stratOkId]) == Stratified)

  badUNm <- intern "WitnessBadU"
  mkBadUNm <- intern "MkWitnessBadU"
  let u0 = MN stem 49
      badUTy : ClosedTerm = TType EmptyFC u0
      mkBadUTy : ClosedTerm = Bind EmptyFC (MN stem 50) (Pi EmptyFC top Explicit (TType EmptyFC u0))
                                (Ref EmptyFC (TyCon 0) (UN (Basic badUNm)))
  badUId <- addDef (UN (Basic badUNm))
    (newDef EmptyFC (UN (Basic badUNm)) top [] badUTy (specified Public)
      (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just [UN (Basic mkBadUNm)]) Nothing))
  ignore $ addDef (UN (Basic mkBadUNm))
    (newDef EmptyFC (UN (Basic mkBadUNm)) top [] mkBadUTy (specified Public) (DCon 0 1 Nothing))
  case !(checkProofStratified [Resolved badUId]) of
       Unstratified _ => pure ()
       Stratified => throw (InternalError "impredicative BadU : Type_u passed stratification")

  idUNm <- intern "witnessIdU"
  badCallNm <- intern "witnessSelfType"
  let idUTy : ClosedTerm = Bind EmptyFC (MN stem 51) (Pi EmptyFC top Explicit (TType EmptyFC u0))
                             (TType EmptyFC u0)
      idUBody : Body [MN stem 51] = LiveBody (STerm 0 (Local EmptyFC Nothing 0 First)) []
      selfCall : ClosedTerm = App EmptyFC (Ref EmptyFC Func (UN (Basic idUNm))) (TType EmptyFC u0)
  ignore $ addDef (UN (Basic idUNm))
    (newDef EmptyFC (UN (Basic idUNm)) top [] idUTy (specified Public) (PMDef defaultPI [MN stem 51] idUBody))
  badCallId <- addDef (UN (Basic badCallNm))
    (newDef EmptyFC (UN (Basic badCallNm)) top [] (TType EmptyFC u0) (specified Public)
      (PMDef defaultPI [] (LiveBody (STerm 0 selfCall) [])))
  case !(checkProofStratified [Resolved badCallId]) of
       Unstratified _ => pure ()
       Stratified => throw (InternalError "self-applied Type_u : Type_u passed stratification")

  -- 17. Polymorphic obligation discard & all-or-none group commit (A : Type, h : A, admit h := 3).
  (aTyId, aTyTm) <- newMeta EmptyFC top Env.empty (MN stem 60) (TType EmptyFC (MN stem 61)) (Hole 0 Inference) True
  (hPolyId, hPolyTm) <- newMeta EmptyFC top Env.empty (MN stem 62) aTyTm (Hole 0 Inference) True
  snapPolyBefore <- snapshotSolver [aTyId, hPolyId]
  Admitted tPoly <- admitSolution Env.empty hPolyTm (PrimVal EmptyFC (I 3))
    | Rejected msg => throw (InternalError ("admit h := 3 on h : ?A should succeed: " ++ msg))
  discardTicket tPoly
  snapPolyAfterDiscard <- snapshotSolver [aTyId, hPolyId]
  require "admit+discard mutated solver state" (snapPolyBefore == snapPolyAfterDiscard)
  require "aTyId not open after discard" !(isCurrentHole aTyId)
  require "hPolyId not open after discard" !(isCurrentHole hPolyId)
  Admitted tPoly2 <- admitSolution Env.empty hPolyTm (PrimVal EmptyFC (I 3))
    | Rejected msg => throw (InternalError ("re-admit h := 3 on h : ?A failed: " ++ msg))
  Admitted tAStr <- admitSolution Env.empty aTyTm (PrimVal EmptyFC (PrT StringType))
    | Rejected msg => throw (InternalError ("admit A := String failed: " ++ msg))
  snapConflict <- snapshotSolver [aTyId, hPolyId]
  case !(commitTicketGroup Nothing [tPoly2, tAStr]) of
       Left _ => pure ()
       Right () => throw (InternalError "conflicting group (h := 3, A := String) was accepted")
  require "conflicting group rollback mutated solver state" (snapConflict == !(snapshotSolver [aTyId, hPolyId]))
  require "atomic commitTicket tPoly2 failed" !(commitTicket tPoly2)
  require "aTyId still open after tPoly2 commit" (not !(isCurrentHole aTyId))
  require "hPolyId still open after tPoly2 commit" (not !(isCurrentHole hPolyId))

  -- 18. Erased placeholders refused at live types and permitted at Rig0.
  assertThrowsUnchanged "Erased Placeholder at Rig1 Int" []
    (checkSolutionQTT EmptyFC linear 0 (Erased EmptyFC Placeholder) intTy)
  assertThrowsUnchanged "Erased Placeholder at RigW Int" []
    (checkSolutionQTT EmptyFC top 0 (Erased EmptyFC Placeholder) intTy)
  assertThrowsUnchanged "Erased Impossible at Rig1 Int" []
    (checkSolutionQTT EmptyFC linear 0 (Erased EmptyFC Impossible) intTy)
  ignore $ checkSolutionQTT EmptyFC erased 0 (Erased EmptyFC Placeholder) intTy

  -- 19. Mentions through quantity-zero formals never excuse dropped linear vars.
  let erBoolToInt : ClosedTerm = Bind EmptyFC (MN stem 63) (Pi EmptyFC erased Explicit (witnessTy (UN (Basic boolNm)))) intTy
      linBoolToInt2 : ClosedTerm = Bind EmptyFC (MN stem 64) (Pi EmptyFC linear Explicit (witnessTy (UN (Basic boolNm)))) intTy
  (hZeroId, _) <- newMeta EmptyFC linear Env.empty (MN stem 65) erBoolToInt (Hole 1 Inference) True
  (hLiveId, _) <- newMeta EmptyFC linear Env.empty (MN stem 66) linBoolToInt2 (Hole 1 Inference) True
  let appZeroHole : ClosedTerm =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
          (Meta EmptyFC (MN stem 65) hZeroId [Local EmptyFC Nothing 0 First])
      appLiveHole : ClosedTerm =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
          (Meta EmptyFC (MN stem 66) hLiveId [Local EmptyFC Nothing 0 First])
      appErasedCallHole : ClosedTerm =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
          (App EmptyFC (Ref EmptyFC Func (UN (Basic gName)))
            (Meta EmptyFC (MN stem 66) hLiveId [Local EmptyFC Nothing 0 First]))
      appErasedLetHole : ClosedTerm =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
          (Bind EmptyFC (MN stem 67)
            (Let EmptyFC erased (Meta EmptyFC (MN stem 66) hLiveId [Local EmptyFC Nothing 0 First]) intTy)
            (PrimVal EmptyFC (I 0)))
  assertThrowsUnchanged "checkSolutionQTT mention via Rig0 hole formal" [hZeroId]
    (checkSolutionQTT EmptyFC linear 0 appZeroHole linBoolToInt)
  assertThrowsUnchanged "linearCheck mention via Rig0 hole formal" [hZeroId]
    (linearCheck EmptyFC linear Env.empty appZeroHole)
  assertThrowsUnchanged "mention inside Rig0 call argument" [hLiveId]
    (checkSolutionQTT EmptyFC linear 0 appErasedCallHole linBoolToInt)
  assertThrowsUnchanged "mention inside Rig0 let binding" [hLiveId]
    (checkSolutionQTT EmptyFC linear 0 appErasedLetHole linBoolToInt)
  ignore $ checkSolutionQTT EmptyFC linear 0 appLiveHole linBoolToInt

covering
witnessWorldAndMut : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Ident -> Core ()
witnessWorldAndMut stem = do
  worlds
  let strTy : ClosedTerm = PrimVal EmptyFC (PrT StringType)
  -- 20c. Same Ctxt, fresh UST (SolverWorld isolation).
  (sameCtxtId, sameCtxtTicket) <- do
    nmU <- intern "ustIsoHole"
    (hUId, hUTm) <- newMeta EmptyFC top Env.empty (MN nmU 0) intTy (Hole 0 Inference) True
    Admitted tU <- admitSolution Env.empty hUTm (PrimVal EmptyFC (I 8))
      | Rejected msg => throw (InternalError ("same-ctxt admit failed: " ++ msg))
    pure (hUId, tU)
  otherSolver sameCtxtId sameCtxtTicket
  -- 21. Same-world ad hoc Context.addDef without bumping UST.epoch (caller passing Nothing).
  -- 21a. Mutate target type and multiplicity in place without bumping epoch.
  (tgtId, tgtTm) <- newMeta EmptyFC top Env.empty (MN stem 70) intTy (Hole 0 Inference) True
  Admitted tTgt <- admitSolution Env.empty tgtTm (PrimVal EmptyFC (I 13))
    | Rejected msg => throw (InternalError ("21a admit failed: " ++ msg))
  Just tgtOrig <- lookupCtxtExact (Resolved tgtId) (gamma !(get Ctxt))
    | Nothing => throw (InternalError "21a missing target def")
  ep21a <- currentEpoch
  ignore $ addDef (Resolved tgtId) ({ type := strTy } tgtOrig)
  require "21a addDef unexpectedly bumped epoch" (ep21a == !(currentEpoch))
  assertLeftUnchanged "21a mutated target type" [tgtId] (commitTicketGroup Nothing [tTgt])
  ignore $ addDef (Resolved tgtId) ({ multiplicity := erased } tgtOrig)
  require "21a rig addDef unexpectedly bumped epoch" (ep21a == !(currentEpoch))
  assertLeftUnchanged "21a mutated target multiplicity" [tgtId] (commitTicketGroup Nothing [tTgt])
  -- 21b. Equal target h : Int, dependency dep : Int -> String without epoch bump.
  depNm <- intern "witnessMutDep"
  let depRef : Name = UN (Basic depNm)
      depIntDef : GlobalDef = newDef EmptyFC depRef top [] intTy (specified Public) None
      depStrDef : GlobalDef = newDef EmptyFC depRef top [] strTy (specified Public) None
  depIdx <- addDef depRef depIntDef
  (hdId, hdTm) <- newMeta EmptyFC top Env.empty (MN stem 71) intTy (Hole 0 Inference) True
  Admitted tDep <- admitSolution Env.empty hdTm (Ref EmptyFC Func depRef)
    | Rejected msg => throw (InternalError ("21b admit h := dep failed: " ++ msg))
  ep21b <- currentEpoch
  ignore $ addDef depRef depStrDef
  require "21b addDef unexpectedly bumped epoch" (ep21b == !(currentEpoch))
  assertLeftUnchanged "21b mutated dep Int->String" [hdId, depIdx] (commitTicketGroup Nothing [tDep])
  -- 21c. Type alias aliasTy = Int -> String without epoch bump (equal target h : aliasTy).
  aliasNm <- intern "witnessMutAlias"
  let aliasRef : Name = UN (Basic aliasNm)
      mkAliasDef : ClosedTerm -> GlobalDef
      mkAliasDef rhsTy = newDef EmptyFC aliasRef top [] (TType EmptyFC (MN stem 72)) (specified Public)
                           (PMDef (MkPMDefInfo NotHole True) [] (LiveBody (STerm 0 rhsTy) []))
  aliasIdx <- addDef aliasRef (mkAliasDef intTy)
  (haId, haTm) <- newMeta EmptyFC top Env.empty (MN stem 73) (Ref EmptyFC Func aliasRef) (Hole 0 Inference) True
  Admitted tAlias <- admitSolution Env.empty haTm (PrimVal EmptyFC (I 4))
    | Rejected msg => throw (InternalError ("21c admit h := 4 on aliasTy failed: " ++ msg))
  ep21c <- currentEpoch
  ignore $ addDef aliasRef (mkAliasDef strTy)
  require "21c addDef unexpectedly bumped epoch" (ep21c == !(currentEpoch))
  assertLeftUnchanged "21c mutated aliasTy Int->String" [haId, aliasIdx] (commitTicketGroup Nothing [tAlias])
  -- 21d. Deferred obligation (?A : Type, ?h : ?A, admit ?h := dep) with dep mutated Int->String.
  ignore $ addDef depRef depIntDef
  (aDepId, aDepTm) <- newMeta EmptyFC top Env.empty (MN stem 74) (TType EmptyFC (MN stem 75)) (Hole 0 Inference) True
  (hDepId, hDepTm) <- newMeta EmptyFC top Env.empty (MN stem 76) aDepTm (Hole 0 Inference) True
  Admitted tOblDep <- admitSolution Env.empty hDepTm (Ref EmptyFC Func depRef)
    | Rejected msg => throw (InternalError ("21d admit h := dep with obligation failed: " ++ msg))
  ep21d <- currentEpoch
  ignore $ addDef depRef depStrDef
  require "21d addDef unexpectedly bumped epoch" (ep21d == !(currentEpoch))
  assertLeftUnchanged "21d mutated dep under deferred obligation" [aDepId, hDepId, depIdx]
    (commitTicketGroup Nothing [tOblDep])
  require "21d ?A closed on refusal" !(isCurrentHole aDepId)
  require "21d ?h closed on refusal" !(isCurrentHole hDepId)
  -- 21e. Positive control: restore dep : Int, admit with ReadCertificate, commit atomically.
  ignore $ addDef depRef depIntDef
  (tOk, certOk) <- withReadCert $ \defsE => do
    ignore $ lookupCtxtExact depRef defsE.gamma
    admitSolution Env.empty hDepTm (Ref EmptyFC Func depRef)
  Admitted tOblOk <- pure tOk
    | Rejected msg => throw (InternalError ("21e re-admit failed: " ++ msg))
  case !(commitTicketGroup (Just certOk) [tOblOk]) of
       Right () => pure ()
       Left err => throw (InternalError ("21e positive ReadCertificate+obligation commit failed: " ++ err))
  require "21e ?A still open after commit" (not !(isCurrentHole aDepId))
  require "21e ?h still open after commit" (not !(isCurrentHole hDepId))

  -- 22. Universe constraints thread across a non-universe binder (matchSpine):
  --     tri : (A : Type uA) -> (n : Int) -> (B : Type uB) -> Int
  triNm <- intern "witnessTri"
  triOkNm <- intern "witnessTriOk"
  triBadNm <- intern "witnessTriBad"
  triBadFirstNm <- intern "witnessTriBadFirst"
  let uA = MN stem 80
      uB = MN stem 81
      triA = MN stem 82
      triN = MN stem 83
      triB = MN stem 84
      triRef : ClosedTerm = Ref EmptyFC Func (UN (Basic triNm))
      triTy : ClosedTerm =
        Bind EmptyFC triA (Pi EmptyFC top Explicit (TType EmptyFC uA))
          (Bind EmptyFC triN (Pi EmptyFC top Explicit intTy)
            (Bind EmptyFC triB (Pi EmptyFC top Explicit (TType EmptyFC uB)) intTy))
      triBody : Body [triB, triN, triA] = LiveBody (STerm 0 (PrimVal EmptyFC (I 0))) []
      triCall : ClosedTerm -> ClosedTerm -> ClosedTerm
      triCall x y = App EmptyFC (App EmptyFC (App EmptyFC triRef x) (PrimVal EmptyFC (I 3))) y
  ignore $ addDef (UN (Basic triNm))
    (newDef EmptyFC (UN (Basic triNm)) top [] triTy (specified Public) (PMDef defaultPI [triB, triN, triA] triBody))
  triOkId <- addDef (UN (Basic triOkNm)) (constIntDef (UN (Basic triOkNm)) (triCall intTy intTy))
  require "22 tri with no universe arguments rejected"
    (!(checkProofStratified [Resolved triOkId]) == Stratified)
  triBadId <- addDef (UN (Basic triBadNm)) (constIntDef (UN (Basic triBadNm)) (triCall intTy (TType EmptyFC uB)))
  case !(checkProofStratified [Resolved triBadId]) of
       Unstratified _ => pure ()
       Stratified => throw (InternalError "22 universe argument after non-universe binder escaped matchSpine")
  triBadFirstId <- addDef (UN (Basic triBadFirstNm))
                     (constIntDef (UN (Basic triBadFirstNm)) (triCall (TType EmptyFC uA) intTy))
  case !(checkProofStratified [Resolved triBadFirstId]) of
       Unstratified _ => pure ()
       Stratified => throw (InternalError "22 universe argument before non-universe binder escaped matchSpine")

covering
witnessMetaPoly : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Ident -> Core ()
witnessMetaPoly stem = do
  -- 24. checkProofStratified catches impredicative Type_u passed to a solved
  --     polymorphic Meta (both direct Meta args and App over Meta).
  metaPolyOkNm <- intern "witnessMetaPolyOk"
  metaPolyBadNm <- intern "witnessMetaPolyBad"
  metaPolyBadAppNm <- intern "witnessMetaPolyBadApp"
  let mUniv = MN stem 94
      mArg = MN stem 95
      metaPolyTy : ClosedTerm = Bind EmptyFC mArg (Pi EmptyFC top Explicit (TType EmptyFC mUniv)) intTy
      metaPolySol : ClosedTerm = Bind EmptyFC mArg (Lam EmptyFC top Explicit (TType EmptyFC mUniv)) (PrimVal EmptyFC (I 0))
  (mPolyId, mPolyTm) <- newMeta EmptyFC top Env.empty (MN stem 96) metaPolyTy (Hole 0 Inference) True
  require "24 polymorphic meta solve failed" !(solveIfUndefined Env.empty mPolyTm metaPolySol)
  metaPolyOkId <- addDef (UN (Basic metaPolyOkNm))
                    (constIntDef (UN (Basic metaPolyOkNm)) (Meta EmptyFC (MN stem 96) mPolyId [intTy]))
  metaPolyBadId <- addDef (UN (Basic metaPolyBadNm))
                     (constIntDef (UN (Basic metaPolyBadNm)) (Meta EmptyFC (MN stem 96) mPolyId [TType EmptyFC mUniv]))
  metaPolyBadAppId <- addDef (UN (Basic metaPolyBadAppNm))
                        (constIntDef (UN (Basic metaPolyBadAppNm))
                          (App EmptyFC (Meta EmptyFC (MN stem 96) mPolyId []) (TType EmptyFC mUniv)))
  require "24 solved meta with Int arg rejected"
    (!(checkProofStratified [Resolved metaPolyOkId]) == Stratified)
  case !(checkProofStratified [Resolved metaPolyBadId]) of
       Unstratified _ => pure ()
       Stratified => throw (InternalError "24 universe arg in Meta escaped matchSpine")
  case !(checkProofStratified [Resolved metaPolyBadAppId]) of
       Unstratified _ => pure ()
       Stratified => throw (InternalError "24 universe arg in App (Meta ...) escaped matchSpine")

covering
witnessAliasStrat : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Ident -> Core ()
witnessAliasStrat stem = do
  -- 27. checkProofStratified catches universe alias U = Type in matchSpine.
  uAliasNm <- intern "witnessUAlias"
  viaAliasNm <- intern "witnessViaAlias"
  aliasOkNm <- intern "witnessAliasOk"
  aliasBadNm <- intern "witnessAliasBad"
  let uAliasTy = MN stem 99
      uAliasVal = MN stem 100
      uAliasRef : ClosedTerm = Ref EmptyFC Func (UN (Basic uAliasNm))
      viaAliasTy : ClosedTerm = Bind EmptyFC (MN stem 101) (Pi EmptyFC top Explicit uAliasRef) intTy
      viaAliasRef : ClosedTerm = Ref EmptyFC Func (UN (Basic viaAliasNm))
  ignore $ addDef (UN (Basic uAliasNm))
    (newDef EmptyFC (UN (Basic uAliasNm)) top [] (TType EmptyFC uAliasTy) (specified Public)
      (PMDef defaultPI [] (LiveBody (STerm 0 (TType EmptyFC uAliasVal)) [])))
  ignore $ addDef (UN (Basic viaAliasNm))
    (newDef EmptyFC (UN (Basic viaAliasNm)) top [] viaAliasTy (specified Public)
      (PMDef defaultPI [MN stem 101] (LiveBody (STerm 0 (PrimVal EmptyFC (I 0))) [])))
  aliasOkId <- addDef (UN (Basic aliasOkNm))
                 (constIntDef (UN (Basic aliasOkNm)) (App EmptyFC viaAliasRef intTy))
  aliasBadId <- addDef (UN (Basic aliasBadNm))
                  (constIntDef (UN (Basic aliasBadNm)) (App EmptyFC viaAliasRef (TType EmptyFC uAliasVal)))
  require "27 universe alias with Int arg rejected"
    (!(checkProofStratified [Resolved aliasOkId]) == Stratified)
  case !(checkProofStratified [Resolved aliasBadId]) of
       Unstratified _ => pure ()
       Stratified => throw (InternalError "27 universe alias U = Type escaped matchSpine")

covering
witnessAppLinear : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                   Ident -> Ident -> Ident -> Ident -> Ident -> Name ->
                   ClosedTerm -> List (Name, ClosedTerm) -> Core ()
witnessAppLinear stem boolNm pairNm mkPairNm trueNm bx linBoolToPair oracleCtx = do
  -- A captured world is affine. A lambda or let past the capture is linear.
  let wBoolTy : {0 vs : Scope} -> Term vs
      wBoolTy = witnessTy (UN (Basic boolNm))
      wPairTy : {0 vs : Scope} -> Term vs
      wPairTy = witnessTy (UN (Basic pairNm))
      wTrue : {0 vs : Scope} -> Term vs
      wTrue = Ref EmptyFC (DataCon 0 0) (UN (Basic trueNm))
      wMkPair : {0 vs : Scope} -> Term vs -> Term vs -> Term vs
      wMkPair a b = App EmptyFC (App EmptyFC (Ref EmptyFC (DataCon 0 2) (UN (Basic mkPairNm))) a) b
  let uA = MN stem 80
      eName = MN stem 90
      wName = MN stem 91
      vName = MN stem 92
      uName = MN stem 93
  let worldType : Term [wName, eName] -> ClosedTerm
      worldType result =
        Bind EmptyFC eName (Pi EmptyFC erased Explicit (TType EmptyFC uA))
          (Bind EmptyFC wName (Pi EmptyFC linear Explicit wBoolTy) result)
      world : Term [wName, eName] -> ClosedTerm
      world body =
        Bind EmptyFC eName (Lam EmptyFC erased Explicit (TType EmptyFC uA))
          (Bind EmptyFC wName (Lam EmptyFC linear Explicit wBoolTy) body)
      explicitType : ClosedTerm
      explicitType = worldType (Bind EmptyFC bx (Pi EmptyFC linear Explicit wBoolTy) wPairTy)
      explicitArg : Term [bx, wName, eName] -> ClosedTerm
      explicitArg body = world (Bind EmptyFC bx (Lam EmptyFC linear Explicit wBoolTy) body)
      captured : Term [vName, wName] -> ClosedTerm
      captured body =
        Bind EmptyFC wName (Lam EmptyFC linear Explicit wBoolTy)
          (Bind EmptyFC vName (Let EmptyFC linear (Local EmptyFC Nothing 0 First) wBoolTy) body)
      here : {0 x : Name} -> {0 xs : Scope} -> Term (x :: xs)
      here = Local EmptyFC Nothing 0 First
  let appGrid : List (String, RigCount, Nat, ClosedTerm, ClosedTerm, Bool) =
        [ ("23a unused ambient world with erased e'", linear, 2,
           world (PrimVal EmptyFC (I 42)), worldType intTy, True)
        , ("23b duplicate ambient world with erased e'", linear, 2,
           world (wMkPair here here), worldType wPairTy, False)
        , ("23c omitted ambient world and consumed explicit arg", linear, 2,
           explicitArg (wMkPair here wTrue), explicitType, True)
        , ("23c omitted ambient world and dropped explicit arg", linear, 2,
           explicitArg (wMkPair wTrue wTrue), explicitType, False)
        , ("23d captured let used once", linear, 2,
           captured (wMkPair here wTrue), linBoolToPair, True)
        , ("23d captured ambient let unused", linear, 2,
           captured (wMkPair wTrue wTrue), linBoolToPair, True)
        , ("23d captured let used twice", linear, 2,
           captured (wMkPair here here), linBoolToPair, False)
        , ("23d captured let and original world both used", linear, 2,
           captured (wMkPair here (Local EmptyFC Nothing 1 (Later First))), linBoolToPair, False)
        , ("23d dropped inner explicit linear let past ambient", linear, 2,
           captured (Bind EmptyFC uName (Let EmptyFC linear here wBoolTy) (wMkPair wTrue wTrue)),
           linBoolToPair, False)
        ]
  traverse_ (checkGrid oracleCtx) appGrid

  witnessMetaPoly stem

  -- 25. Omitted `let` before an explicit linear lambda (HQ 14:39 UTC).
  let letAmbEnv : Env Term [uName, wName] =
        Let EmptyFC top (PrimVal EmptyFC (I 0)) intTy :: Lam EmptyFC linear Explicit wBoolTy :: Env.empty
      expLinLamTy : Term [uName, wName] = Bind EmptyFC bx (Pi EmptyFC linear Explicit wBoolTy) wPairTy
      letDropExp : Term [uName, wName] = Bind EmptyFC bx (Lam EmptyFC linear Explicit wBoolTy) (wMkPair wTrue wTrue)
      letDupAmb : Term [uName, wName] =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit wBoolTy)
          (wMkPair (Local EmptyFC Nothing 2 (Later (Later First))) (Local EmptyFC Nothing 2 (Later (Later First))))
      letGoodExp : Term [uName, wName] =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit wBoolTy)
          (wMkPair (Local EmptyFC Nothing 0 First) wTrue)
  (hLetId, hLetTm) <- newMeta EmptyFC linear letAmbEnv (MN stem 97) expLinLamTy (Hole (Core.Env.length letAmbEnv) Inference) True
  assertRefusedUnchanged "25 omitted let before dropped explicit linear lambda" [hLetId]
    (solveIfUndefined letAmbEnv hLetTm letDropExp)
  assertRefusedUnchanged "25 omitted let with duplicated ambient world" [hLetId]
    (solveIfUndefined letAmbEnv hLetTm letDupAmb)
  require "25 omitted let before consumed explicit linear lambda rejected"
    !(solveIfUndefined letAmbEnv hLetTm letGoodExp)

  -- 26. Solved-hole revisions preserve creation capture count and reject drops/duplicates (HQ 14:39 UTC).
  let revEnv : Env Term [wName] = Lam EmptyFC linear Explicit wBoolTy :: Env.empty
      expRevTy : Term [wName] = Bind EmptyFC bx (Pi EmptyFC linear Explicit wBoolTy) wPairTy
      revGood1 : Term [wName] =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit wBoolTy)
          (wMkPair (Local EmptyFC Nothing 0 First) wTrue)
      revGood2 : Term [wName] =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit wBoolTy)
          (wMkPair wTrue (Local EmptyFC Nothing 0 First))
      revDrop : Term [wName] =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit wBoolTy)
          (wMkPair wTrue wTrue)
      revDup : Term [wName] =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit wBoolTy)
          (wMkPair (Local EmptyFC Nothing 1 (Later First)) (Local EmptyFC Nothing 1 (Later First)))
  (hRevId, hRevTm) <- newMeta EmptyFC linear revEnv (MN stem 98) expRevTy (Hole 1 Inference) True
  require "26 initial solve failed" !(solveIfUndefined revEnv hRevTm revGood1)
  assertRefusedUnchanged "26 revision drops explicit linear arg" [hRevId]
    (updateSolution revEnv hRevTm revDrop)
  assertRefusedUnchanged "26 revision duplicates ambient world" [hRevId]
    (updateSolution revEnv hRevTm revDup)
  require "26 valid revision rejected" !(updateSolution revEnv hRevTm revGood2)
  Just (PMDef (MkPMDefInfo (SolvedHole 1) _) _ _) <- lookupDefExact (Resolved hRevId) (gamma !(get Ctxt))
    | _ => throw (InternalError "26 revision did not preserve creation capture count 1")

  witnessAliasStrat stem

covering
assertGuarded : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                String -> Int -> Nat -> ClosedTerm -> Core ()
assertGuarded label i depth tm = do
  ust <- get UST
  require (label ++ ": missing from noSolve") (isNoSolve i ust)
  require (label ++ ": unexpected noSolve depth") (noSolveDepth i ust == depth)
  before <- snapshotSolver [i]
  Rejected _ <- admitSolution Env.empty tm (PrimVal EmptyFC (I 7))
    | Admitted t => discardTicket t *> throw (InternalError (label ++ ": admitSolution bypassed noSolve"))
  after <- snapshotSolver [i]
  require (label ++ ": rejected admitSolution mutated solver state") (before == after)
  assertRefusedUnchanged (label ++ ": solveIfUndefined") [i]
    (solveIfUndefined Env.empty tm (PrimVal EmptyFC (I 7)))

covering
parkGuessOn : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              String -> Name -> Int -> Core Int
parkGuessOn label nm targetId = do
  cid <- addConstraint (MkConstraint EmptyFC False Env.empty
           (NApp EmptyFC (NMeta nm targetId []) []) (NPrimVal EmptyFC (I 0)))
  Meta _ _ gid _ <- newConstant EmptyFC top Env.empty (PrimVal EmptyFC (I 1)) intTy (One cid)
    | _ => throw (InternalError (label ++ ": missing guess"))
  waitOn gid (IntMap.insert targetId () IntMap.empty)
  require (label ++ ": guess started ready instead of waiting")
    (isNothing (nextReady Nothing (guesses !(get UST))))
  pure gid

-- 28a-b. Nested success, nested failure, disjoint guard, ghost id, and outer throw.
covering
witnessNoSolveNesting : Ident -> Core ()
witnessNoSolveNesting stem = inFreshWorld $ do
  (iId, iTm) <- newMeta EmptyFC top Env.empty (MN stem 100) intTy (Hole 0 Inference) True
  (jId, jTm) <- newMeta EmptyFC top Env.empty (MN stem 101) intTy (Hole 0 Inference) True
  gId <- parkGuessOn "28a" (MN stem 100) iId
  scBeforeOuter <- withNoSolve iId $ do
    assertGuarded "28a outer entry" iId 1 iTm
    scIn <- solvedCount <$> get UST
    res <- withNoSolve iId $ do
      assertGuarded "28a inner body" iId 2 iTm
      pure (the Int 42)
    require "28a inner wrong return" (res == 42)
    assertGuarded "28a after inner ok" iId 1 iTm
    require "28a inner ok bumped solvedCount" (!(solvedCount <$> get UST) == scIn)
    require "28a inner ok woke waiting guess" (isNothing (nextReady Nothing (guesses !(get UST))))
    withNoSolve jId $ do
      assertGuarded "28a disjoint j" jId 1 jTm
      assertGuarded "28a disjoint keeps i" iId 1 iTm
    require "28a disjoint j leaked" (not (isNoSolve jId !(get UST)))
    assertGuarded "28a disjoint released i" iId 1 iTm
    solvedCount <$> get UST
  require "28a outer ok leaked" (not (isNoSolve iId !(get UST)) && noSolveDepth iId !(get UST) == 0)
  require "28a outer ok did not bump solvedCount" (!(solvedCount <$> get UST) == scBeforeOuter + 1)
  require "28a outer ok did not wake waiting guess"
    (map fst (nextReady Nothing (guesses !(get UST))) == Just gId)
  require "28a i unsolvable after outer ok"
    !(solveIfUndefined Env.empty iTm (PrimVal EmptyFC (I 7)))
  removeGuess gId

  (kId, kTm) <- newMeta EmptyFC top Env.empty (MN stem 102) intTy (Hole 0 Inference) True
  g2Id <- parkGuessOn "28b" (MN stem 102) kId
  withNoSolve kId $ do
    assertGuarded "28b outer entry" kId 1 kTm
    scIn <- solvedCount <$> get UST
    threwIn <- catch
      (withNoSolve kId (throw {a = ()} (GenericMsg EmptyFC "inner-fail")) *> pure False)
      (\_ => pure True)
    require "28b inner throw not observed" threwIn
    assertGuarded "28b after inner throw" kId 1 kTm
    require "28b inner throw bumped solvedCount" (!(solvedCount <$> get UST) == scIn)
    require "28b inner throw woke waiting guess" (isNothing (nextReady Nothing (guesses !(get UST))))
    withNoSolve jId (assertGuarded "28b disjoint j keeps k" kId 1 kTm)
    assertGuarded "28b disjoint j released k" kId 1 kTm
    let ghostId : Int = 999999
    withNoSolve ghostId (assertGuarded "28b ghost keeps k" kId 1 kTm)
    require "28b ghost leaked" (not (isNoSolve ghostId !(get UST)))
    assertGuarded "28b ghost released k" kId 1 kTm
  require "28b clean outer exit leaked" (null (noSolveKeys !(get UST)))
  waitOn g2Id (IntMap.insert kId () IntMap.empty)
  require "28b re-parked guess still ready" (isNothing (nextReady Nothing (guesses !(get UST))))
  scOut <- solvedCount <$> get UST
  threwOut <- catch
    (withNoSolve kId (do assertGuarded "28b before outer throw" kId 1 kTm
                         throw {a = ()} (GenericMsg EmptyFC "outer-fail")) *> pure False)
    (\_ => pure True)
  require "28b outer throw not observed" threwOut
  require "28b outer throw leaked" (null (noSolveKeys !(get UST)) && noSolveDepth kId !(get UST) == 0)
  require "28b outer throw did not bump solvedCount" (!(solvedCount <$> get UST) == scOut + 1)
  require "28b outer throw did not wake waiting guess"
    (map fst (nextReady Nothing (guesses !(get UST))) == Just g2Id)
  require "28b k unsolvable after outer throw"
    !(solveIfUndefined Env.empty kTm (PrimVal EmptyFC (I 8)))

-- 28c. Delayed-retry failures (elab throw + publishDelayedSolution rejection) restore EST.linearUsed.
covering
witnessNoSolveDelayedFailures : Ident -> Core ()
witnessNoSolveDelayedFailures stem = inFreshWorld $ do
  (mId, mTm) <- newMeta EmptyFC top Env.empty (MN stem 110) intTy (Hole 0 Inference) True
  let linName = MN stem 111
      linEnv : Env Term [linName] = Lam EmptyFC linear Explicit intTy :: Env.empty
      linVar : Var [linName] = MkVar First
  dl <- newRef DLY (the DelayedElabs [])
  e <- newRef EST (initEStateSub 0 linEnv Refl)
  -- Failure A1: elab throws inside delayed retry after nested guards and EST mutation.
  withNoSolve mId $ withNoSolve mId $
    ignore $ delayElab EmptyFC linear linEnv (Just (gnf linEnv intTy)) Ambiguity $ \_, _ => do
      assertGuarded "28c1 captured m" mId 1 mTm
      withNoSolve mId (assertGuarded "28c1 nested ok m" mId 2 mTm)
      assertGuarded "28c1 after nested ok m" mId 1 mTm
      threwIn <- catch
        (withNoSolve mId (throw {a = ()} (GenericMsg EmptyFC "nested-in-retry")) *> pure False)
        (\_ => pure True)
      require "28c1 nested throw not observed" threwIn
      assertGuarded "28c1 after nested throw m" mId 1 mTm
      update EST { linearUsed $= VarSet.insert linVar }
      throw (UndefinedName EmptyFC (MN stem 112))
  require "28c1 m leaked after delayElab" (null (noSolveKeys !(get UST)))
  ds1 <- get DLY
  put DLY (the DelayedElabs [])
  threwA1 <- catch (retryDelayed inTerm ds1 *> pure False) (\_ => pure True)
  require "28c1 failing retryDelayed succeeded" threwA1
  require "28c1 leaked EST.linearUsed" (VarSet.isEmpty (linearUsed !(get EST)))
  require "28c1 leaked noSolve" (null (noSolveKeys !(get UST)))
  -- Failure A2: elab succeeds mutating EST.linearUsed, then publishDelayedSolution rejects.
  withNoSolve mId $
    ignore $ delayElab EmptyFC linear linEnv (Just (gnf linEnv intTy)) Ambiguity $ \_, _ => do
      assertGuarded "28c2 captured m" mId 1 mTm
      update EST { linearUsed $= VarSet.insert linVar }
      pure (App EmptyFC (PrimVal EmptyFC (I 1)) (PrimVal EmptyFC (I 2)), gnf linEnv intTy)
  require "28c2 m leaked after delayElab" (null (noSolveKeys !(get UST)))
  ds2 <- get DLY
  put DLY (the DelayedElabs [])
  threwA2 <- catch (retryDelayed inTerm ds2 *> pure False) (\_ => pure True)
  require "28c2 rejected publish retryDelayed succeeded" threwA2
  require "28c2 leaked EST.linearUsed on publish rejection" (VarSet.isEmpty (linearUsed !(get EST)))
  require "28c2 leaked noSolve" (null (noSolveKeys !(get UST)))

-- 28d-e. Delayed retry under outer guard (retryDelayed + runDelays) and LIFO multi-item EST undo.
covering
witnessNoSolveDelayedSuccessAndUndo : Ident -> Core ()
witnessNoSolveDelayedSuccessAndUndo stem = inFreshWorld $ do
  (mId, mTm) <- newMeta EmptyFC top Env.empty (MN stem 120) intTy (Hole 0 Inference) True
  (nId, nTm) <- newMeta EmptyFC top Env.empty (MN stem 121) intTy (Hole 0 Inference) True
  g3Id <- parkGuessOn "28d" (MN stem 121) nId
  let linName = MN stem 122
      linEnv : Env Term [linName] = Lam EmptyFC linear Explicit intTy :: Env.empty
      linVar : Var [linName] = MkVar First
  dl <- newRef DLY (the DelayedElabs [])
  e <- newRef EST (initEStateSub 0 linEnv Refl)
  dId <- withNoSolve mId $ do
    (Meta _ _ hid _, _) <- delayElab EmptyFC linear linEnv (Just (gnf linEnv intTy)) Ambiguity $ \_, _ => do
      assertGuarded "28d retry captured m" mId 1 mTm
      assertGuarded "28d retry outer n" nId 1 nTm
      withNoSolve mId $ do
        assertGuarded "28d retry nested m" mId 2 mTm
        assertGuarded "28d retry nested keeps n" nId 1 nTm
      assertGuarded "28d retry after nested m" mId 1 mTm
      assertGuarded "28d retry after nested n" nId 1 nTm
      update EST { linearUsed $= VarSet.insert linVar }
      pure (Local EmptyFC Nothing 0 First, gnf linEnv intTy)
      | _ => throw (InternalError "28d delayElab did not return Meta")
    pure hid
  require "28d m leaked after delayElab" (not (isNoSolve mId !(get UST)))
  ds <- get DLY
  put DLY (the DelayedElabs [])
  withNoSolve nId $ do
    retryDelayed inTerm ds
    require "28d delayed hole still open" (not !(isCurrentHole dId))
    require "28d lost EST.linearUsed" (VarSet.elem linVar (linearUsed !(get EST)))
    require "28d captured m leaked" (not (isNoSolve mId !(get UST)))
    assertGuarded "28d outer n preserved after retryDelayed" nId 1 nTm
    require "28d outer n guess woken prematurely" (isNothing (nextReady Nothing (guesses !(get UST))))
    eEmpty <- newRef EST (initEStateSub 0 Env.empty Refl)
    runDelays (const True) $
      ignore $ delayElab {e = eEmpty} EmptyFC top Env.empty (Just (gnf Env.empty intTy)) CaseBlock $ \_, _ => do
        assertGuarded "28d runDelays keeps n" nId 1 nTm
        pure (PrimVal EmptyFC (I 5), gnf Env.empty intTy)
    assertGuarded "28d outer n preserved after runDelays" nId 1 nTm
    require "28d runDelays woke n guess prematurely" (isNothing (nextReady Nothing (guesses !(get UST))))
  require "28d outer n leaked" (null (noSolveKeys !(get UST)))
  require "28d outer n guess not woken on exit"
    (map fst (nextReady Nothing (guesses !(get UST))) == Just g3Id)

  -- 28e. Multi-item rollback: d1 succeeds mutating EST, d2 throws fatally -> d1's EST undone.
  put EST (initEStateSub 0 linEnv Refl)
  put DLY (the DelayedElabs [])
  -- delayElab conses onto DLY, so register d2 first and d1 second (retryDelayed runs d1 first).
  ignore $ delayElab EmptyFC linear linEnv (Just (gnf linEnv intTy)) Ambiguity $ \_, _ =>
    throw (UndefinedName EmptyFC (MN stem 123))
  ignore $ delayElab EmptyFC linear linEnv (Just (gnf linEnv intTy)) Ambiguity $ \_, _ => do
    update EST { linearUsed $= VarSet.insert linVar }
    pure (Local EmptyFC Nothing 0 First, gnf linEnv intTy)
  dsMulti <- get DLY
  put DLY (the DelayedElabs [])
  threwMulti <- catch (retryDelayed inTerm dsMulti *> pure False) (\_ => pure True)
  require "28e multi-item failing retryDelayed succeeded" threwMulti
  require "28e failed d2 leaked d1 EST.linearUsed" (VarSet.isEmpty (linearUsed !(get EST)))

-- 28f. `dischargeObs` refuses solving `?h : ?x` while `?x` is guarded in `noSolve`,
-- and `unifyBothAppsB` prefers unguarded `?z` over guarded `?y`.
covering
witnessNoSolveDischargeSoundness : Ident -> Core ()
witnessNoSolveDischargeSoundness stem = inFreshWorld $ do
  let tySort : ClosedTerm = TType EmptyFC (MN stem 131)
  (xId, xTm) <- newMeta EmptyFC top Env.empty (MN stem 132) tySort (Hole 0 Inference) True
  (hId, hTm) <- newMeta EmptyFC top Env.empty (MN stem 133) xTm (Hole 0 Inference) True
  withNoSolve xId $ do
    before <- snapshotSolver [xId, hId]
    Rejected _ <- admitSolution Env.empty hTm (PrimVal EmptyFC (I 42))
      | Admitted t => discardTicket t *> throw (InternalError "28f1 admitSolution bypassed noSolve during dischargeObs")
    after <- snapshotSolver [xId, hId]
    require "28f1 rejected admitSolution mutated solver state" (before == after)
    assertRefusedUnchanged "28f1 solveIfUndefined h while x guarded" [xId, hId]
      (solveIfUndefined Env.empty hTm (PrimVal EmptyFC (I 42)))
    require "28f1 x or h closed while x guarded" (!(isCurrentHole xId) && !(isCurrentHole hId))
  require "28f1 solveIfUndefined h failed after x guard exited"
    !(solveIfUndefined Env.empty hTm (PrimVal EmptyFC (I 42)))
  require "28f1 h or x still open after legal solve"
    (not !(isCurrentHole hId) && not !(isCurrentHole xId))

  (yId, yTm) <- newMeta EmptyFC top Env.empty (MN stem 134) tySort (Hole 0 Inference) True
  (zId, zTm) <- newMeta EmptyFC top Env.empty (MN stem 135) tySort (Hole 0 Inference) True
  withNoSolve yId $ do
    ures <- unify inTerm EmptyFC Env.empty yTm zTm
    require "28f2 unify y z postponed despite unguarded z" (isNothing (constraints ures))
    require "28f2 guarded y lost guard" (isNoSolve yId !(get UST))
    require "28f2 guarded y was solved instead of z" !(isCurrentHole yId)
    require "28f2 unguarded z remained open" (not !(isCurrentHole zId))

covering
witnessNoSolveScoped : Ident -> Core ()
witnessNoSolveScoped stem = do
  witnessNoSolveNesting stem
  witnessNoSolveDelayedFailures stem
  witnessNoSolveDelayedSuccessAndUndo stem
  witnessNoSolveDischargeSoundness stem

covering
exercise : Core ()
exercise = do
  c <- newRef Ctxt !initDefs
  u <- newRef UST initUState
  stem <- intern "slot"
  (dead, d) <- newMeta EmptyFC top Env.empty (MN stem 0) intTy (Hole 0 Inference) True
  (live, l) <- newMeta EmptyFC top Env.empty (MN stem 1) intTy (Hole 0 Inference) True
  let f = CaseBlock (UN (Basic stem)) 0
      g = UN (Basic stem)
      ty = Bind EmptyFC (UN Underscore) (Pi EmptyFC top Explicit intTy) intTy
      body = PMDef defaultPI [UN Underscore] (LiveBody (STerm 0 (PrimVal EmptyFC (I 0))) [])
  ignore $ addDef f (newDef EmptyFC f top [] ty (specified Public) body)
  headId <- addDef g (newDef EmptyFC g top [] ty (specified Public) None)
  defs <- get Ctxt
  let unused = closed d
      locs = slots unused (fan 24 (closed l))
      read = MkClosure Leaf defaultOpts locs Env.empty (Local EmptyFC Nothing 1 (Later First))
      skip = MkClosure Leaf defaultOpts locs Env.empty (PrimVal EmptyFC (I 1))
      zero = closed (PrimVal EmptyFC (I 0))
      binder = Lam EmptyFC top (DefImplicit (Local EmptyFC Nothing 1 (Later First))) intTy
      fn = MkClosure Leaf defaultOpts locs Env.empty
             (Bind EmptyFC (UN Underscore) binder (Local EmptyFC Nothing 0 First))
      scope = Evaluating {x = UN Underscore} Leaf defaultOpts Env.empty locs
                (Local EmptyFC Nothing 2 (Later (Later First))) []
      lam = NBind EmptyFC (UN Underscore) (Lam EmptyFC top Explicit (closed intTy)) scope
  require "default or bound variable misclassified" (IntMap.keys (closureMetas Nothing IntMap.empty fn) == [live])
  require "scope binder shifted the wrong slot" (IntMap.keys (nfMetas Nothing IntMap.empty lam) == [live])

  -- A local function ignores its argument. Its body can settle unequal
  -- arguments only when they hold no unknown the arguments could solve.
  z <- evalClosure defs (call f zero)
  a <- evalClosure defs (call f skip)
  b <- evalClosure defs (call f read)
  require "unused capture blocked conversion" !(convert defs Env.empty a z)
  require "conversion hid a live hole" (not !(convert defs Env.empty b z))

  -- A declared function without a body stays blocked. Only unification
  -- needs its head as a retry dependency. A read keeps both views.
  stuck <- evalClosure defs (call g read)
  let held = MkReadClosure unused defaultOpts Env.empty stuck
  require "read lost a side" (sort (IntMap.keys (closureMetas Nothing IntMap.empty held)) == sort [dead, live])
  require "wrong wait set" (sort (IntMap.keys (nfMetas (Just defs.gamma) IntMap.empty stuck)) == sort [headId, live])
  cid <- addConstraint (MkConstraint EmptyFC False Env.empty stuck (NPrimVal EmptyFC (I 0)))
  Meta _ _ guess _ <- newConstant EmptyFC top Env.empty (PrimVal EmptyFC (I 1)) intTy (One cid)
    | _ => throw (InternalError "missing guess")
  solveConstraints inTerm Normal
  setInvertible EmptyFC (Resolved dead)
  require "unused hole woke the guess" (isNothing (nextReady Nothing (guesses !(get UST))))
  setInvertible EmptyFC (Resolved live)
  require "live hole failed to wake the guess" (map fst (nextReady Nothing (guesses !(get UST))) == Just guess)

  require "self-assignment discharged a hole" (not !(solveIfUndefined Env.empty d d) && !(isCurrentHole dead))
  require "acyclic dependency rejected" !(solveIfUndefined Env.empty d l)
  require "cycle through another solution" (not !(solveIfUndefined Env.empty l d) && !(isCurrentHole live))
  let ztm : ClosedTerm = PrimVal EmptyFC (I 0)
  require "hole could not be solved after refusal" !(solveIfUndefined Env.empty l ztm)
  require "fill replaced a solution" (not !(solveIfUndefined Env.empty d ztm))
  -- d reaches l but has no open dependencies. A replacement must see both solved entries.
  update Ctxt { frontiers $= IntMap.insert dead [] }
  require "cached frontier hid a cycle" (not !(updateSolution Env.empty l d))
  Just (PMDef _ _ (LiveBody (STerm _ (PrimVal _ (I 0))) _)) <- lookupDefExact (Resolved live) (gamma !(get Ctxt))
    | _ => throw (InternalError "refusal changed the prior solution")
  require "independent replacement rejected" !(updateSolution Env.empty d ztm)

  -- 1. Fresh Int hole assigned App (I 3) (I 4): refused, state unchanged, then legal I 7 succeeds.
  let app34 : ClosedTerm = App EmptyFC (PrimVal EmptyFC (I 3)) (PrimVal EmptyFC (I 4))
  (hBad, hBadTm) <- newMeta EmptyFC top Env.empty (MN stem 2) intTy (Hole 0 Inference) True
  assertRefusedUnchanged "App (I 3) (I 4) into Int hole" [hBad] (solveIfUndefined Env.empty hBadTm app34)
  require "legal fill failed after App (I 3) (I 4) refusal" !(solveIfUndefined Env.empty hBadTm (PrimVal EmptyFC (I 7)))

  -- 2. Erased wrong domain & erased variable used linearly.
  let xName = MN stem 3
      intToInt : ClosedTerm = Bind EmptyFC xName (Pi EmptyFC top Explicit intTy) intTy
      erasedIntToInt : ClosedTerm = Bind EmptyFC xName (Pi EmptyFC erased Explicit intTy) intTy
  fName <- intern "witnessIntFn"
  gName <- intern "witnessErasedFn"
  ignore $ addDef (UN (Basic fName)) (newDef EmptyFC (UN (Basic fName)) top [] intToInt (specified Public) None)
  ignore $ addDef (UN (Basic gName)) (newDef EmptyFC (UN (Basic gName)) top [] erasedIntToInt (specified Public) None)
  (hEr, hErTm) <- newMeta EmptyFC top Env.empty (MN stem 4) erasedIntToInt (Hole 0 Inference) True
  let badDomBody : ClosedTerm = Bind EmptyFC xName (Lam EmptyFC erased Explicit intTy)
                                  (App EmptyFC (Ref EmptyFC Func (UN (Basic fName))) (PrimVal EmptyFC (Str "bad")))
      badUseBody : ClosedTerm = Bind EmptyFC xName (Lam EmptyFC erased Explicit intTy)
                                  (Local EmptyFC Nothing 0 First)
      goodErBody : ClosedTerm = Bind EmptyFC xName (Lam EmptyFC erased Explicit intTy)
                                  (PrimVal EmptyFC (I 9))
  assertRefusedUnchanged "erased wrong domain in lambda" [hEr] (solveIfUndefined Env.empty hErTm badDomBody)
  assertRefusedUnchanged "erased variable used in body" [hEr] (solveIfUndefined Env.empty hErTm badUseBody)
  (hErCall, hErCallTm) <- newMeta EmptyFC top Env.empty (MN stem 5) intTy (Hole 0 Inference) True
  let badErCall : ClosedTerm = App EmptyFC (Ref EmptyFC Func (UN (Basic gName))) app34
  assertRefusedUnchanged "erased call argument App (I 3) (I 4)" [hErCall] (solveIfUndefined Env.empty hErCallTm badErCall)
  require "legal erased lambda rejected" !(solveIfUndefined Env.empty hErTm goodErBody)

  -- 3. m := m on argVar-style hole (noCycles = False) MUST still be refused.
  (mSelf, mSelfTm) <- newMetaLets EmptyFC top Env.empty (MN stem 6) intTy (Hole 0 Inference) False True
  assertRefusedUnchanged "self-cycle on argVar hole" [mSelf] (solveIfUndefined Env.empty mSelfTm mSelfTm)
  require "mSelf hole missing after refusal" !(isCurrentHole mSelf)
  require "legal fill failed after m := m refusal" !(solveIfUndefined Env.empty mSelfTm (PrimVal EmptyFC (I 5)))

  -- 4. a := b, b := 0, replace b with a (including argVar noCycles = False) refused; valid replacement succeeds.
  (aId, aTm) <- newMetaLets EmptyFC top Env.empty (MN stem 7) intTy (Hole 0 Inference) False True
  (bId, bTm) <- newMetaLets EmptyFC top Env.empty (MN stem 8) intTy (Hole 0 Inference) False True
  require "a := b rejected" !(solveIfUndefined Env.empty aTm bTm)
  require "b := 0 rejected" !(solveIfUndefined Env.empty bTm (PrimVal EmptyFC (I 0)))
  assertRefusedUnchanged "replace b with a mutual cycle" [aId, bId] (updateSolution Env.empty bTm aTm)
  require "valid replacement b := 1 rejected" !(updateSolution Env.empty bTm (PrimVal EmptyFC (I 1)))

  -- 5. Two individually acyclic edits whose union cycles (p := q and q := p).
  (pId, pTm) <- newMeta EmptyFC top Env.empty (MN stem 9) intTy (Hole 0 Inference) True
  (qId, qTm) <- newMeta EmptyFC top Env.empty (MN stem 10) intTy (Hole 0 Inference) True
  Admitted tP <- admitSolution Env.empty pTm qTm
    | Rejected msg => throw (InternalError ("p := q should admit individually: " ++ msg))
  Admitted tQ <- admitSolution Env.empty qTm pTm
    | Rejected msg => throw (InternalError ("q := p should admit individually: " ++ msg))
  case !(validateTicketGroup Nothing [tP, tQ]) of
       Left _ => pure ()
       Right () => throw (InternalError "union cycle (p := q, q := p) passed validateTicketGroup")
  assertLeftUnchanged "union cycle (p := q, q := p) commitTicketGroup" [pId, qId]
    (commitTicketGroup Nothing [tP, tQ])
  discardTicket tP
  discardTicket tQ
  -- Stale ticket rejected after epoch change.
  Admitted tStale <- admitSolution Env.empty pTm (PrimVal EmptyFC (I 2))
    | Rejected msg => throw (InternalError ("legal p := 2 should admit: " ++ msg))
  withNoSolve pId (pure ())
  assertRefusedUnchanged "stale ticket commit" [pId] (commitTicket tStale)
  -- Duplicate targetId in ticket group MUST be refused unchanged.
  Admitted tDup1 <- admitSolution Env.empty pTm (PrimVal EmptyFC (I 21))
    | Rejected msg => throw (InternalError ("legal dup1 admit failed: " ++ msg))
  Admitted tDup2 <- admitSolution Env.empty pTm (PrimVal EmptyFC (I 22))
    | Rejected msg => throw (InternalError ("legal dup2 admit failed: " ++ msg))
  snapDup <- snapshotSolver [pId, qId]
  case !(validateTicketGroup Nothing [tDup1, tDup2]) of
       Left _ => pure ()
       Right () => throw (InternalError "duplicate targetId passed validateTicketGroup")
  case !(commitTicketGroup Nothing [tDup1, tDup2]) of
       Left _ => pure ()
       Right () => throw (InternalError "duplicate targetId passed commitTicketGroup")
  require "duplicate targetId refusal mutated solver state" (snapDup == !(snapshotSolver [pId, qId]))
  -- Acyclic group accepted and committed atomically against one base epoch.
  Admitted tP2 <- admitSolution Env.empty pTm qTm
    | Rejected msg => throw (InternalError ("p := q should admit: " ++ msg))
  Admitted tQ2 <- admitSolution Env.empty qTm (PrimVal EmptyFC (I 3))
    | Rejected msg => throw (InternalError ("q := 3 should admit: " ++ msg))
  case !(validateTicketGroup Nothing [tP2, tQ2]) of
       Right () => pure ()
       Left err => throw (InternalError ("acyclic validateTicketGroup rejected: " ++ err))
  case !(commitTicketGroup Nothing [tP2, tQ2]) of
       Right () => pure ()
       Left err => throw (InternalError ("acyclic commitTicketGroup failed: " ++ err))
  require "pId still open after atomic group commit" (not !(isCurrentHole pId))
  require "qId still open after atomic group commit" (not !(isCurrentHole qId))

  -- 6. Incompatible branch usage in PendingCase rejected even at RigW.
  let cName = MN stem 11
      pEnv : Env Term [xName] = Pi EmptyFC linear Explicit intTy :: Env.empty
      cTy : ClosedTerm = Bind EmptyFC xName (Pi EmptyFC linear Explicit intTy) intTy
      cl1 : Clause = MkClause pEnv (App EmptyFC (Ref EmptyFC Func cName) (Local EmptyFC Nothing 0 First))
                              (Local EmptyFC Nothing 0 First) noneUnified
      cl2 : Clause = MkClause pEnv (App EmptyFC (Ref EmptyFC Func cName) (Local EmptyFC Nothing 0 First))
                              (PrimVal EmptyFC (I 0)) noneUnified
      pBody : Body [xName] = PendingCase (STerm 0 (Local EmptyFC Nothing 0 First)) [cl1, cl2]
  cIdx <- addDef cName (newDef EmptyFC cName top [] cTy (specified Public) (PMDef defaultPI [xName] pBody))
  assertRollback "PendingCase incompatible branch usage at RigW" [cIdx]
    (linearCheck EmptyFC top Env.empty (Ref EmptyFC Func (Resolved cIdx)))
  assertRollback "PendingCase incompatible branch usage at Rig1" [cIdx]
    (linearCheck EmptyFC linear Env.empty (Ref EmptyFC Func (Resolved cIdx)))

  -- 7. Delayed crash checked without executing crash; incompatible force rejected.
  crashNm <- intern "witnessCrash"
  ignore $ addDef (UN (Basic crashNm)) (newDef EmptyFC (UN (Basic crashNm)) top [] intTy (specified Public) None)
  let delayedInt : ClosedTerm = TDelayed EmptyFC LLazy intTy
      delayedCrash : ClosedTerm = TDelay EmptyFC (MkDelaying LLazy InSource) intTy (Ref EmptyFC Func (UN (Basic crashNm)))
  ignore $ checkSolutionQTT EmptyFC linear 0 delayedCrash delayedInt
  assertThrowsUnchanged "TForce LInf on LLazy" []
    (checkSolutionQTT EmptyFC linear 0 (TForce EmptyFC LInf delayedCrash) intTy)
  assertThrowsUnchanged "TForce LLazy on Int" []
    (checkSolutionQTT EmptyFC linear 0 (TForce EmptyFC LLazy (PrimVal EmptyFC (I 1))) intTy)

  -- 8. Width 4 vs 5 on a 4-Pi metavariable.
  let mkPi4 : Nat -> ClosedTerm -> ClosedTerm
      mkPi4 Z acc = acc
      mkPi4 (S k) acc = mkPi4 k (Bind EmptyFC (MN stem (cast (20 + k))) (Pi EmptyFC top Explicit intTy) (weaken acc))
  let ty4 : ClosedTerm = mkPi4 4 intTy
  (w4Id, _) <- newMeta EmptyFC top Env.empty (MN stem 25) ty4 (Hole 0 Inference) True
  let argI : Int -> ClosedTerm = \k => PrimVal EmptyFC (I k)
      app4 : ClosedTerm = Meta EmptyFC (MN stem 25) w4Id [argI 1, argI 2, argI 3, argI 4]
      app5 : ClosedTerm = Meta EmptyFC (MN stem 25) w4Id [argI 1, argI 2, argI 3, argI 4, argI 5]
  ignore $ checkSolutionQTT EmptyFC linear 0 app4 intTy
  assertThrowsUnchanged "width 5 on 4-Pi meta" [w4Id]
    (checkSolutionQTT EmptyFC linear 0 app5 intTy)

  -- 9. Genuine Boolean swap: linear swap accepted; linear duplication refused.
  boolNm <- intern "WitnessBool"
  pairNm <- intern "WitnessPair"
  mkPairNm <- intern "MkWitnessPair"
  let mkPairTy : ClosedTerm = Bind EmptyFC (MN stem 30) (Pi EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
                                (Bind EmptyFC (MN stem 31) (Pi EmptyFC linear Explicit (witnessTy (UN (Basic boolNm)))) (witnessTy (UN (Basic pairNm))))
      swapTy : ClosedTerm = mkPairTy
      bx = MN stem 32
      by = MN stem 33
      swapGood : ClosedTerm =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
          (Bind EmptyFC by (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
            (App EmptyFC
              (App EmptyFC (Ref EmptyFC (DataCon 0 2) (UN (Basic mkPairNm))) (Local EmptyFC Nothing 0 First))
              (Local EmptyFC Nothing 1 (Later First))))
      swapDup : ClosedTerm =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
          (Bind EmptyFC by (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
            (App EmptyFC
              (App EmptyFC (Ref EmptyFC (DataCon 0 2) (UN (Basic mkPairNm))) (Local EmptyFC Nothing 1 (Later First)))
              (Local EmptyFC Nothing 1 (Later First))))
  ignore $ addDef (UN (Basic boolNm)) (newDef EmptyFC (UN (Basic boolNm)) top [] (TType EmptyFC (MN stem 34)) (specified Public) (TCon 0 NatSet.empty NatSet.empty defaultFlags [] Nothing Nothing))
  ignore $ addDef (UN (Basic pairNm)) (newDef EmptyFC (UN (Basic pairNm)) top [] (TType EmptyFC (MN stem 35)) (specified Public) (TCon 0 NatSet.empty NatSet.empty defaultFlags [] Nothing Nothing))
  ignore $ addDef (UN (Basic mkPairNm)) (newDef EmptyFC (UN (Basic mkPairNm)) top [] mkPairTy (specified Public) (DCon 0 2 Nothing))
  (swId, swTm) <- newMeta EmptyFC linear Env.empty (MN stem 36) swapTy (Hole 0 Inference) True
  assertRefusedUnchanged "linear Boolean duplicate rejected" [swId] (solveIfUndefined Env.empty swTm swapDup)
  require "genuine linear Boolean swap rejected" !(solveIfUndefined Env.empty swTm swapGood)
  -- Permuted SubSpine swap: ?swp y x = MkPair x y
  (swpId, _) <- newMeta EmptyFC linear Env.empty (MN stem 37) swapTy (Hole 0 Inference) True
  let permEnv : Env Term [by, bx] = Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))) :: Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))) :: Env.empty
      swpApp : Term [by, bx] = Meta EmptyFC (MN stem 37) swpId [Local EmptyFC Nothing 0 First, Local EmptyFC Nothing 1 (Later First)]
      swpRhs : Term [by, bx] = App EmptyFC
                                 (App EmptyFC (Ref EmptyFC (DataCon 0 2) (UN (Basic mkPairNm))) (Local EmptyFC Nothing 1 (Later First)))
                                 (Local EmptyFC Nothing 0 First)
  require "permuted SubSpine Boolean swap rejected" !(solveIfUndefined permEnv swpApp swpRhs)

  -- 10. ABA ticket refusal across aborted `speculate` branch (A2 counterexample #1).
  (abaId, abaTm) <- newMeta EmptyFC top Env.empty (MN stem 38) intTy (Hole 0 Inference) True
  trial <- speculate [] $ do
    Admitted tBranch1 <- admitSolution Env.empty abaTm (PrimVal EmptyFC (I 11))
      | Rejected msg => throw (InternalError ("branch1 ticket rejected: " ++ msg))
    withNoSolve abaId (pure ())
    pure tBranch1
  Gave tAborted _ <- pure trial
    | Threw err => throw err
  -- Repeat identical epoch-bumping ops in the live branch; epoch MUST stay strictly past tAborted.
  withNoSolve abaId (pure ())
  assertRefusedUnchanged "ABA ticket from aborted speculate branch" [abaId] (commitTicket tAborted)
  require "legal fill failed after ABA ticket refusal" !(solveIfUndefined Env.empty abaTm (PrimVal EmptyFC (I 12)))

  -- 11. Sibling-hole TakesUse downgrade (A2 counterexample #3).
  let sibEnv : Env Term [bx] = Pi EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))) :: Env.empty
      boolToBool : ClosedTerm = Bind EmptyFC (MN stem 39) (Pi EmptyFC linear Explicit (witnessTy (UN (Basic boolNm)))) (witnessTy (UN (Basic boolNm)))
  (h1Id, h1Tm) <- newMeta EmptyFC linear sibEnv (MN stem 40) (witnessTy (UN (Basic boolNm))) (Hole 1 Inference) True
  (h2Id, h2Tm) <- newMeta EmptyFC linear sibEnv (MN stem 41) (witnessTy (UN (Basic boolNm))) (Hole 1 Inference) True
  let pairSib : Term [bx] = App EmptyFC
                              (App EmptyFC (Ref EmptyFC (DataCon 0 2) (UN (Basic mkPairNm))) h1Tm)
                              h2Tm
  ignore $ linearCheck EmptyFC linear sibEnv pairSib
  Just gH1 <- lookupCtxtExact (Resolved h1Id) (gamma !(get Ctxt))
    | Nothing => throw (InternalError "missing h1")
  Just gH2 <- lookupCtxtExact (Resolved h2Id) (gamma !(get Ctxt))
    | Nothing => throw (InternalError "missing h2")
  case (gH1.type, gH2.type) of
       (Bind _ _ (Pi _ q1 _ _) _, Bind _ _ (Pi _ q2 _ _) _) =>
         require "sibling holes both claimed TakesUse on one linear var"
           (isLinear q1 && isErased q2)
       _ => throw (InternalError "unexpected sibling hole types")

  -- 12. Ambient linear env binder (`Hole 1 Inference`): affine OK, double-use & erased-use refused.
  let linBoolToInt : ClosedTerm = Bind EmptyFC bx (Pi EmptyFC linear Explicit (witnessTy (UN (Basic boolNm)))) intTy
      erIntToInt : ClosedTerm = Bind EmptyFC xName (Pi EmptyFC erased Explicit intTy) intTy
      linBoolToPair : ClosedTerm = Bind EmptyFC bx (Pi EmptyFC linear Explicit (witnessTy (UN (Basic boolNm)))) (witnessTy (UN (Basic pairNm)))
      ambUnused : ClosedTerm = Bind EmptyFC bx (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm)))) (PrimVal EmptyFC (I 42))
      ambDup : ClosedTerm = Bind EmptyFC bx (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
                              (App EmptyFC
                                (App EmptyFC (Ref EmptyFC (DataCon 0 2) (UN (Basic mkPairNm))) (Local EmptyFC Nothing 0 First))
                                (Local EmptyFC Nothing 0 First))
      ambErUse : ClosedTerm = Bind EmptyFC xName (Lam EmptyFC erased Explicit intTy) (Local EmptyFC Nothing 0 First)
  ignore $ checkSolutionQTT EmptyFC linear 1 ambUnused linBoolToInt
  assertThrowsUnchanged "ambient linear double-use rejected" []
    (checkSolutionQTT EmptyFC linear 1 ambDup linBoolToPair)
  assertThrowsUnchanged "ambient erased variable used at runtime rejected" []
    (checkSolutionQTT EmptyFC linear 1 ambErUse erIntToInt)

  -- 13. Linear swapDrop rejected at ambient = 0.
  trueNm <- intern "WitnessTrue"
  ignore $ addDef (UN (Basic trueNm)) (newDef EmptyFC (UN (Basic trueNm)) top [] (witnessTy (UN (Basic boolNm))) (specified Public) (DCon 0 0 Nothing))
  let swapDrop : ClosedTerm =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
          (Bind EmptyFC by (Lam EmptyFC linear Explicit (witnessTy (UN (Basic boolNm))))
            (App EmptyFC
              (App EmptyFC (Ref EmptyFC (DataCon 0 2) (UN (Basic mkPairNm))) (Local EmptyFC Nothing 1 (Later First)))
              (Ref EmptyFC (DataCon 0 0) (UN (Basic trueNm)))))
  assertThrowsUnchanged "linear swapDrop rejected at ambient = 0" []
    (checkSolutionQTT EmptyFC linear 0 swapDrop swapTy)

  -- 14. Independent QTT usage oracle cross-check on 2-variable Boolean grid.
  let oracleCtx : List (Name, ClosedTerm) =
        [ (UN (Basic fName), intToInt)
        , (UN (Basic gName), erasedIntToInt)
        , (UN (Basic mkPairNm), mkPairTy)
        , (UN (Basic trueNm), (witnessTy (UN (Basic boolNm))))
        , (UN (Basic crashNm), intTy)
        ]
      gridCases : List (String, RigCount, Nat, ClosedTerm, ClosedTerm, Bool) =
        [ ("grid swapGood", linear, 0, swapGood, swapTy, True)
        , ("grid swapDup", linear, 0, swapDup, swapTy, False)
        , ("grid swapDrop", linear, 0, swapDrop, swapTy, False)
        , ("grid ambUnused", linear, 1, ambUnused, linBoolToInt, True)
        , ("grid ambDup", linear, 1, ambDup, linBoolToPair, False)
        , ("grid ambErUse", linear, 1, ambErUse, erIntToInt, False)
        , ("grid badDom", linear, 0, badDomBody, erasedIntToInt, False)
        , ("grid app34", linear, 0, app34, intTy, False)
        , ("grid goodEr", linear, 0, goodErBody, erasedIntToInt, True)
        , ("grid delayedOk", linear, 0, delayedCrash, delayedInt, True)
        , ("grid forceBad", linear, 0, TForce EmptyFC LInf delayedCrash, intTy, False)
        , ("grid placeholderLive", linear, 0, Erased EmptyFC Placeholder, intTy, False)
        , ("grid placeholderErased", erased, 0, Erased EmptyFC Placeholder, intTy, True)
        ]
  traverse_ (checkGrid oracleCtx) gridCases
  witnessTelescopeAndStrat stem boolNm gName bx linBoolToInt
  witnessWorldAndMut stem
  witnessAppLinear stem boolNm pairNm mkPairNm trueNm bx linBoolToPair oracleCtx
  witnessNoSolveScoped stem

covering
main : IO ()
main = coreRun exercise failed (\_ => putStrLn "closure support passed")
  where
    failed : Error -> IO ()
    failed (InternalError why) = die why
    failed err = die ("checker error at " ++ show (getErrorLoc err))
