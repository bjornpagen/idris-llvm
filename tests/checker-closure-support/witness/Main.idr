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
import Core.TTC
import Core.Unify
import Core.Value
import Data.List
import Data.Maybe
import Libraries.Data.IntMap
import Libraries.Data.NatSet
import Libraries.Data.WithDefault
import System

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
          (sort (IntMap.keys ust.noSolve))
          ust.solvedCount
          ust.epoch
          (sort (IntMap.keys defs.frontiers))
          ents)
  where
    snapEntry : Defs -> Int -> Core (Int, Maybe (String, String, List Nat))
    snapEntry defs i = do
      mg <- lookupCtxtExact (Resolved i) (gamma defs)
      pure (i, map (\g => (showTerm g.type, show g.definition, NatSet.toList g.eraseArgs)) mg)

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
assertThrowsUnchanged : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                        String -> List Int -> Core a -> Core ()
assertThrowsUnchanged label ids act = do
  before <- snapshotSolver ids
  threw <- catch (ignore act *> pure False) (\_ => pure True)
  after <- snapshotSolver ids
  require (label ++ ": unexpectedly succeeded") threw
  require (label ++ ": solver state mutated on throw") (before == after)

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
      strTy : Term vs = PrimVal EmptyFC (PrT StringType)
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
  epNow <- currentEpoch
  unionRes <- validateGroupDelta (MkGroupDelta epNow [ticketDelta tP, ticketDelta tQ])
  case unionRes of
       Left _ => pure ()
       Right () => throw (InternalError "union cycle (p := q, q := p) was accepted")
  discardTicket tP
  discardTicket tQ
  -- Stale ticket rejected after epoch change.
  Admitted tStale <- admitSolution Env.empty pTm (PrimVal EmptyFC (I 2))
    | Rejected msg => throw (InternalError ("legal p := 2 should admit: " ++ msg))
  addNoSolve pId
  removeNoSolve pId
  assertRefusedUnchanged "stale ticket commit" [pId] (commitTicket tStale)
  -- Acyclic group accepted.
  Admitted tP2 <- admitSolution Env.empty pTm qTm
    | Rejected msg => throw (InternalError ("p := q should admit: " ++ msg))
  Admitted tQ2 <- admitSolution Env.empty qTm (PrimVal EmptyFC (I 3))
    | Rejected msg => throw (InternalError ("q := 3 should admit: " ++ msg))
  epOk <- currentEpoch
  acycRes <- validateGroupDelta (MkGroupDelta epOk [ticketDelta tP2, ticketDelta tQ2])
  case acycRes of
       Right () => pure ()
       Left err => throw (InternalError ("acyclic group rejected: " ++ err))
  require "acyclic tP2 commit failed" !(commitTicket tP2)
  require "acyclic tQ2 commit failed" !(commitTicket tQ2)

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
  assertThrowsUnchanged "PendingCase incompatible branch usage at RigW" [cIdx]
    (linearCheck EmptyFC top Env.empty (Ref EmptyFC Func (Resolved cIdx)))
  assertThrowsUnchanged "PendingCase incompatible branch usage at Rig1" [cIdx]
    (linearCheck EmptyFC linear Env.empty (Ref EmptyFC Func (Resolved cIdx)))

  -- 7. Delayed crash checked without executing crash; incompatible force rejected.
  crashNm <- intern "witnessCrash"
  ignore $ addDef (UN (Basic crashNm)) (newDef EmptyFC (UN (Basic crashNm)) top [] intTy (specified Public) None)
  let delayedInt : ClosedTerm = TDelayed EmptyFC LLazy intTy
      delayedCrash : ClosedTerm = TDelay EmptyFC (MkDelaying LLazy InSource) intTy (Ref EmptyFC Func (UN (Basic crashNm)))
  ignore $ checkSolutionQTT EmptyFC linear delayedCrash delayedInt
  assertThrowsUnchanged "TForce LInf on LLazy" []
    (checkSolutionQTT EmptyFC linear (TForce EmptyFC LInf delayedCrash) intTy)
  assertThrowsUnchanged "TForce LLazy on Int" []
    (checkSolutionQTT EmptyFC linear (TForce EmptyFC LLazy (PrimVal EmptyFC (I 1))) intTy)

  -- 8. Width 4 vs 5 on a 4-Pi metavariable.
  let mkPi4 : Nat -> ClosedTerm -> ClosedTerm
      mkPi4 Z acc = acc
      mkPi4 (S k) acc = mkPi4 k (Bind EmptyFC (MN stem (cast (20 + k))) (Pi EmptyFC top Explicit intTy) acc)
      ty4 : ClosedTerm = mkPi4 4 intTy
  (w4Id, _) <- newMeta EmptyFC top Env.empty (MN stem 25) ty4 (Hole 0 Inference) True
  let argI : Int -> ClosedTerm = \k => PrimVal EmptyFC (I k)
      app4 : ClosedTerm = Meta EmptyFC (MN stem 25) w4Id [argI 1, argI 2, argI 3, argI 4]
      app5 : ClosedTerm = Meta EmptyFC (MN stem 25) w4Id [argI 1, argI 2, argI 3, argI 4, argI 5]
  ignore $ checkSolutionQTT EmptyFC linear app4 intTy
  assertThrowsUnchanged "width 5 on 4-Pi meta" [w4Id]
    (checkSolutionQTT EmptyFC linear app5 intTy)

  -- 9. Genuine Boolean swap: linear swap accepted; linear duplication refused.
  boolNm <- intern "WitnessBool"
  pairNm <- intern "WitnessPair"
  mkPairNm <- intern "MkWitnessPair"
  let boolTy : Term vs = Ref EmptyFC (TyCon 0) (UN (Basic boolNm))
      pairTy : Term vs = Ref EmptyFC (TyCon 0) (UN (Basic pairNm))
      mkPairTy : ClosedTerm = Bind EmptyFC (MN stem 30) (Pi EmptyFC linear Explicit boolTy)
                                (Bind EmptyFC (MN stem 31) (Pi EmptyFC linear Explicit boolTy) pairTy)
      swapTy : ClosedTerm = mkPairTy
      bx = MN stem 32
      by = MN stem 33
      swapGood : ClosedTerm =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit boolTy)
          (Bind EmptyFC by (Lam EmptyFC linear Explicit boolTy)
            (App EmptyFC
              (App EmptyFC (Ref EmptyFC (DataCon 0 2) (UN (Basic mkPairNm))) (Local EmptyFC Nothing 0 First))
              (Local EmptyFC Nothing 1 (Later First))))
      swapDup : ClosedTerm =
        Bind EmptyFC bx (Lam EmptyFC linear Explicit boolTy)
          (Bind EmptyFC by (Lam EmptyFC linear Explicit boolTy)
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
  let permEnv : Env Term [by, bx] = Lam EmptyFC linear Explicit boolTy :: Lam EmptyFC linear Explicit boolTy :: Env.empty
      swpApp : Term [by, bx] = Meta EmptyFC (MN stem 37) swpId [Local EmptyFC Nothing 0 First, Local EmptyFC Nothing 1 (Later First)]
      swpRhs : Term [by, bx] = App EmptyFC
                                 (App EmptyFC (Ref EmptyFC (DataCon 0 2) (UN (Basic mkPairNm))) (Local EmptyFC Nothing 1 (Later First)))
                                 (Local EmptyFC Nothing 0 First)
  require "permuted SubSpine Boolean swap rejected" !(solveIfUndefined permEnv swpApp swpRhs)

covering
main : IO ()
main = coreRun exercise failed (\_ => putStrLn "closure support passed")
  where
    failed : Error -> IO ()
    failed (InternalError why) = die why
    failed err = die ("checker error at " ++ show (getErrorLoc err))
