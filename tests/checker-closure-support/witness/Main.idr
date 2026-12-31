-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Core.AutoSearch
import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.LinearCheck
import Core.Meta.Frontier
import Core.Meta.Store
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
import Libraries.Data.WithDefault
import System
import TTImp.Elab.Check
import TTImp.Elab.Delayed

%default total

------------------------------------------------------------------------------
-- Local term & solver DSL helpers
------------------------------------------------------------------------------

nm : Ident -> Name
nm = UN . Basic

intTy : {0 vs : Scope} -> Term vs
intTy = PrimVal EmptyFC (PrT IntType)

strTy : {0 vs : Scope} -> Term vs
strTy = PrimVal EmptyFC (PrT StringType)

iLit : {0 vs : Scope} -> Int -> Term vs
iLit = PrimVal EmptyFC . I

v0 : {0 x : Name} -> {0 vs : Scope} -> Term (x :: vs)
v0 = Local EmptyFC Nothing (MkIx 0)

v1 : {0 x, y : Name} -> {0 vs : Scope} -> Term (x :: y :: vs)
v1 = Local EmptyFC Nothing (MkIx 1)

v2 : {0 x, y, z : Name} -> {0 vs : Scope} -> Term (x :: y :: z :: vs)
v2 = Local EmptyFC Nothing (MkIx 2)

piT : {0 vs : Scope} -> (x : Name) -> RigCount -> Term vs -> Term (x :: vs) -> Term vs
piT x q dom sc = Bind EmptyFC x (Pi EmptyFC q Explicit dom) sc

lamT : {0 vs : Scope} -> (x : Name) -> RigCount -> Term vs -> Term (x :: vs) -> Term vs
lamT x q dom sc = Bind EmptyFC x (Lam EmptyFC q Explicit dom) sc

letT : {0 vs : Scope} -> (x : Name) -> RigCount -> Term vs -> Term vs -> Term (x :: vs) -> Term vs
letT x q val ty sc = Bind EmptyFC x (Let EmptyFC q val ty) sc

app : {0 vs : Scope} -> Term vs -> Term vs -> Term vs
app = App EmptyFC

app2 : {0 vs : Scope} -> Term vs -> Term vs -> Term vs -> Term vs
app2 f a b = app (app f a) b

fnRef : {0 vs : Scope} -> Name -> Term vs
fnRef = Ref EmptyFC Func

tyRef : {0 vs : Scope} -> Ident -> Term vs
tyRef = Ref EmptyFC (TyCon 0) . nm

dcRef : {0 vs : Scope} -> Nat -> Ident -> Term vs
dcRef ar = Ref EmptyFC (DataCon 0 ar) . nm

mkDef : Name -> ClosedTerm -> Def -> GlobalDef
mkDef n ty = newDef EmptyFC n top [] ty (specified Public)

constIntDef : Name -> ClosedTerm -> GlobalDef
constIntDef n rhs = mkDef n intTy (PMDef defaultPI [] (LiveBody (STerm 0 rhs) []))

covering
meta0 : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
        Name -> ClosedTerm -> Core (MetaId, ClosedTerm)
meta0 n ty = newMeta EmptyFC top Env.empty n ty MetaInfer

covering
metaE : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
        RigCount -> Env Term vars -> Name -> Term vars -> Core (MetaId, Term vars)
metaE r env n ty = newMeta EmptyFC r env n ty MetaInfer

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
    (letT (UN Underscore) top v1 intTy v0)

call : Name -> ClosedClosure -> ClosedClosure
call f x = MkClosure Leaf withHoles (ConsL {x = UN Underscore} x EmptyL) Env.empty
  (app (fnRef f) v0)

require : String -> Bool -> Core ()
require label True = pure ()
require label False = throw (InternalError label)

||| What a refusal must leave alone: an unknown of the store, or a definition.
||| The two are numbered apart.
data Watched = Unknown MetaId | Defined Int

record SolverSnap where
  constructor MkSolverSnap
  holeIds     : List MetaId
  guessIds    : List MetaId
  constrIds   : List Int
  noSolveIds  : List MetaId
  solvedCnt   : Int
  frontierIds : List MetaId
  pendingIds  : List MetaId
  entries     : List (Maybe (List String))

Eq SolverSnap where
  a == b = a.holeIds == b.holeIds
        && a.guessIds == b.guessIds
        && a.constrIds == b.constrIds
        && a.noSolveIds == b.noSolveIds
        && a.solvedCnt == b.solvedCnt
        && a.frontierIds == b.frontierIds
        && a.pendingIds == b.pendingIds
        && a.entries == b.entries

covering
snapshotSolver : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                 List Watched -> Core SolverSnap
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
          (sort (IntMap.keys defs.frontiers.cached))
          (map (.metaId) ust.pendingQtt)
          ents)
  where
    kindOf : MetaKind -> String
    kindOf MetaInfer = "infer"
    kindOf MetaImplicit = "implicit"
    kindOf MetaGoal = "goal"
    kindOf MetaImpBind = "bound"
    kindOf (MetaSearch rig def) = "search " ++ show rig ++ " " ++ show def
    kindOf (MetaGuess tm cs deps) = "guess " ++ show tm ++ " " ++ show cs ++ " " ++ show deps
    kindOf MetaDelayed = "delayed"

    stateOf : MetaState -> String
    stateOf Unsolved = "unsolved"
    stateOf (Solved rhs deps) = "solved " ++ show rhs ++ " " ++ show deps

    -- Every definition watched here is a function, so anything else is a change.
    functionOf : Def -> String
    functionOf (PMDef _ args (PendingCase tree _)) = show args ++ show tree
    functionOf (PMDef _ args (LiveBody tree _)) = show args ++ show tree
    functionOf _ = "no function read from source"

    snapEntry : Defs -> Watched -> Core (Maybe (List String))
    snapEntry defs (Unknown i) =
      map (\e => [ show e.rig, show e.type, show e.ambient, show e.invertible
                 , show e.transparent, kindOf e.kind, stateOf e.state ]) <$> lookupMeta i
    snapEntry defs (Defined i) =
      map (\g => [show g.type, functionOf g.definition, show (NatSet.toList g.eraseArgs)])
        <$> lookupCtxtExact (Resolved i) defs.gamma

covering
assertUnchanged : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                  String -> List Watched -> (Core a -> Core Bool) -> Core a -> Core ()
assertUnchanged label ids check act = do
  before <- snapshotSolver ids
  ok <- check act
  after <- snapshotSolver ids
  require (label ++ ": unexpectedly accepted") ok
  require (label ++ ": solver state mutated on refusal") (before == after)

covering
refused : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
          String -> List Watched -> Core Bool -> Core ()
refused label ids = assertUnchanged label ids (map not)

covering
throws : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
         String -> List Watched -> Core a -> Core ()
throws label ids = assertUnchanged label ids (\act => catch (ignore act *> pure False) (\_ => pure True))

covering
expectStratified : {auto c : Ref Ctxt Defs} -> String -> Bool -> Int -> Core ()
expectStratified label wantOk idx = case !(checkProofStratified [Resolved idx]) of
  Stratified => require (label ++ ": unexpectedly passed stratification") wantOk
  Unstratified msg => require (label ++ ": rejected (" ++ msg ++ ")") (not wantOk)

covering
inFreshWorld : ({auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Core a) -> Core a
inFreshWorld act = do
  defs0 <- initDefs
  c <- newRef Ctxt defs0
  u <- newRef UST initUState
  act {c = c} {u = u}

covering
withWorldMeta : String -> ClosedTerm ->
                ({auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> MetaId -> ClosedTerm -> Core a) ->
                Core a
withWorldMeta tag ty k = inFreshWorld $ do
  n <- intern tag
  (hid, htm) <- meta0 (MN n 0) ty
  k hid htm

covering
checkGrid : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            (String, RigCount, Nat, ClosedTerm, ClosedTerm, Bool) -> Core ()
checkGrid (lbl, rig, amb, rhs, ty, expected) = do
  actual <- catch (ignore (checkSolutionQTT EmptyFC rig amb rhs ty) *> pure True) (\_ => pure False)
  require (lbl ++ ": checker disagreed with expected " ++ show expected) (actual == expected)

------------------------------------------------------------------------------
-- World isolation & live-context mutation checks (items 20, 21, 22)
------------------------------------------------------------------------------

covering
worlds : Core ()
worlds = do
  -- 20. Two-world ID isolation: identical numeric IDs across fresh worlds
  -- cannot affect each other's holes when solved via single-writer admitAndCommit.
  idW1 <- withWorldMeta "worldHole" intTy $ \hid1, htm1 => do
    require "world1 solve failed" !(solveIfUndefined Env.empty htm1 (iLit 3))
    require "world1 hole still open" (not !(isCurrentHole hid1))
    pure hid1
  -- 20a. World 2: String vs Int at identical numeric ID.
  withWorldMeta "worldHole" strTy $ \hid2, htm2 => do
    require "world2 numeric ID did not match world1" (hid2 == idW1)
    require "world2 String hole not open" !(isCurrentHole hid2)
    refused "20a Int into world2 String hole" [Unknown hid2] (solveIfUndefined Env.empty htm2 (iLit 3))
    require "world2 String hole closed on refusal" !(isCurrentHole hid2)
  -- 20b. World 2b: equal type Int vs Int stays open until solved locally.
  withWorldMeta "worldHole" intTy $ \hid2b, htm2b => do
    require "world2b numeric ID did not match world1" (hid2b == idW1)
    require "world2b Int hole not open" !(isCurrentHole hid2b)
    require "world2b local Int solve failed" !(solveIfUndefined Env.empty htm2b (iLit 7))
    require "world2b Int hole still open" (not !(isCurrentHole hid2b))
  -- 20d. Polymorphic world isolation (?A : Type, ?h : ?A, solve ?h := 3).
  (aW1, hW1) <- inFreshWorld $ do
    nmA <- intern "worldPolyA"
    nmH <- intern "worldPolyH"
    (aid, atm) <- meta0 (MN nmA 0) (TType EmptyFC (MN nmA 1))
    (hid, htm) <- meta0 (MN nmH 0) atm
    require "world1p poly solve failed" !(solveIfUndefined Env.empty htm (iLit 3))
    require "world1p ?A still open" (not !(isCurrentHole aid))
    require "world1p ?h still open" (not !(isCurrentHole hid))
    pure (aid, hid)
  inFreshWorld $ do
    nmA <- intern "worldPolyA"
    nmH <- intern "worldPolyH"
    (aid3, atm3) <- meta0 (MN nmA 0) (TType EmptyFC (MN nmA 1))
    (hid3, _) <- meta0 (MN nmH 0) atm3
    require "world3 poly IDs did not match world1p" (aid3 == aW1 && hid3 == hW1)
    require "world3 ?A closed" !(isCurrentHole aid3)
    require "world3 ?h closed" !(isCurrentHole hid3)

covering
witnessWorldAndMut : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Ident -> Core ()
witnessWorldAndMut stem = do
  worlds
  -- 21. Single-writer admitAndCommit reads live Ctxt on every write, so
  -- in-place type and definition changes are caught immediately without epoch tokens.
  -- 21a. Mutate target type Int -> String in place.
  (tgtId, tgtTm) <- meta0 (MN stem 70) intTy
  reviseMetaTyCtxt tgtId strTy
  refused "21a mutated target type" [Unknown tgtId] (solveIfUndefined Env.empty tgtTm (iLit 13))
  -- 21b. Equal target h : Int, dependency dep : Int -> String.
  depNm <- intern "witnessMutDep"
  let depRef : Name = nm depNm
      depIntDef : GlobalDef = mkDef depRef intTy None
      depStrDef : GlobalDef = mkDef depRef strTy None
  depIdx <- addDef depRef depIntDef
  (hdId, hdTm) <- meta0 (MN stem 71) intTy
  ignore $ addDef depRef depStrDef
  refused "21b mutated dep Int->String" [Unknown hdId, Defined depIdx] (solveIfUndefined Env.empty hdTm (fnRef depRef))
  -- 21c. Type alias aliasTy = Int -> String.
  aliasNm <- intern "witnessMutAlias"
  let aliasRef : Name = nm aliasNm
      mkAliasDef : ClosedTerm -> GlobalDef
      mkAliasDef rhsTy = mkDef aliasRef (TType EmptyFC (MN stem 72))
                           (PMDef (MkPMDefInfo True False) [] (LiveBody (STerm 0 rhsTy) []))
  aliasIdx <- addDef aliasRef (mkAliasDef intTy)
  (haId, haTm) <- meta0 (MN stem 73) (fnRef aliasRef)
  ignore $ addDef aliasRef (mkAliasDef strTy)
  refused "21c mutated aliasTy Int->String" [Unknown haId, Defined aliasIdx] (solveIfUndefined Env.empty haTm (iLit 4))
  -- 21d. Deferred obligation (?A : Type, ?h : ?A): fixing ?A := Int and mutating dep Int->String refuses ?h := dep.
  ignore $ addDef depRef depIntDef
  (aDepId, aDepTm) <- meta0 (MN stem 74) (TType EmptyFC (MN stem 75))
  (hDepId, hDepTm) <- meta0 (MN stem 76) aDepTm
  require "21d ?A := Int failed" !(solveIfUndefined Env.empty aDepTm intTy)
  ignore $ addDef depRef depStrDef
  refused "21d mutated dep under ?A := Int" [Unknown aDepId, Unknown hDepId, Defined depIdx]
    (solveIfUndefined Env.empty hDepTm (fnRef depRef))
  require "21d ?h closed on refusal" !(isCurrentHole hDepId)
  -- 21e. Positive control: restore dep : Int and discharge fresh polymorphic obligation atomically.
  ignore $ addDef depRef depIntDef
  (aOkId, aOkTm) <- meta0 (MN stem 77) (TType EmptyFC (MN stem 78))
  (hOkId, hOkTm) <- meta0 (MN stem 79) aOkTm
  require "21e atomic polymorphic solve failed" !(solveIfUndefined Env.empty hOkTm (fnRef depRef))
  require "21e ?A still open after solve" (not !(isCurrentHole aOkId))
  require "21e ?h still open after solve" (not !(isCurrentHole hOkId))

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
      triTy : ClosedTerm = piT triA top (TType EmptyFC uA) (piT triN top intTy (piT triB top (TType EmptyFC uB) intTy))
      triBody : Body [triB, triN, triA] = LiveBody (STerm 0 (iLit 0)) []
      triCall : ClosedTerm -> ClosedTerm -> ClosedTerm
      triCall x y = app (app2 (fnRef (nm triNm)) x (iLit 3)) y
  ignore $ addDef (nm triNm) (mkDef (nm triNm) triTy (PMDef defaultPI [triB, triN, triA] triBody))
  triOkId <- addDef (nm triOkNm) (constIntDef (nm triOkNm) (triCall intTy intTy))
  triBadId <- addDef (nm triBadNm) (constIntDef (nm triBadNm) (triCall intTy (TType EmptyFC uB)))
  triBadFirstId <- addDef (nm triBadFirstNm) (constIntDef (nm triBadFirstNm) (triCall (TType EmptyFC uA) intTy))
  expectStratified "22 tri with no universe arguments" True triOkId
  expectStratified "22 universe arg after non-universe binder" False triBadId
  expectStratified "22 universe arg before non-universe binder" False triBadFirstId

------------------------------------------------------------------------------
-- Stratification, polymorphic obligation, placeholder & Rig0 checks (16–19)
------------------------------------------------------------------------------

covering
witnessStratAndQtt : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                     Ident -> Ident -> Ident -> Name -> ClosedTerm -> Core ()
witnessStratAndQtt stem boolNm gName bx linBoolToInt = do
  -- 16. Fail-closed universe stratification check for proof authority.
  stratOkNm <- intern "witnessStratOk"
  let natIdTy : ClosedTerm = piT (MN stem 48) top intTy intTy
      natIdBody : Body [MN stem 48] = LiveBody (STerm 0 v0) []
  stratOkId <- addDef (nm stratOkNm) (mkDef (nm stratOkNm) natIdTy (PMDef defaultPI [MN stem 48] natIdBody))
  expectStratified "16 stratified Nat -> Nat proof" True stratOkId

  badUNm <- intern "WitnessBadU"
  mkBadUNm <- intern "MkWitnessBadU"
  let u0 = MN stem 49
      mkBadUTy : ClosedTerm = piT (MN stem 50) top (TType EmptyFC u0) (tyRef badUNm)
  badUId <- addDef (nm badUNm)
    (mkDef (nm badUNm) (TType EmptyFC u0)
      (TCon 0 NatSet.empty NatSet.empty defaultFlags [] (Just [nm mkBadUNm]) Nothing))
  ignore $ addDef (nm mkBadUNm) (mkDef (nm mkBadUNm) mkBadUTy (DCon 0 1 Nothing))
  expectStratified "16 impredicative BadU : Type_u" False badUId

  idUNm <- intern "witnessIdU"
  badCallNm <- intern "witnessSelfType"
  let idUTy : ClosedTerm = piT (MN stem 51) top (TType EmptyFC u0) (TType EmptyFC u0)
      idUBody : Body [MN stem 51] = LiveBody (STerm 0 v0) []
  ignore $ addDef (nm idUNm) (mkDef (nm idUNm) idUTy (PMDef defaultPI [MN stem 51] idUBody))
  badCallId <- addDef (nm badCallNm)
    (mkDef (nm badCallNm) (TType EmptyFC u0)
      (PMDef defaultPI [] (LiveBody (STerm 0 (app (fnRef (nm idUNm)) (TType EmptyFC u0))) [])))
  expectStratified "16 self-applied Type_u : Type_u" False badCallId

  -- 17. Polymorphic obligation rollback & conflict refusal (?A : Type, ?h : ?A).
  (aTyId, aTyTm) <- meta0 (MN stem 60) (TType EmptyFC (MN stem 61))
  (hPolyId, hPolyTm) <- meta0 (MN stem 62) aTyTm
  snapPolyBefore <- snapshotSolver [Unknown aTyId, Unknown hPolyId]
  trialPoly <- speculate [] $ do
    require "17 h := 3 on h : ?A should succeed" !(solveIfUndefined Env.empty hPolyTm (iLit 3))
    require "17 ?A still open inside trial" (not !(isCurrentHole aTyId))
    require "17 ?h still open inside trial" (not !(isCurrentHole hPolyId))
  Gave () _ <- pure trialPoly
    | Threw err => throw err
  require "17 speculate rollback mutated solver state" (snapPolyBefore == !(snapshotSolver [Unknown aTyId, Unknown hPolyId]))
  require "17 aTyId not open after rollback" !(isCurrentHole aTyId)
  require "17 hPolyId not open after rollback" !(isCurrentHole hPolyId)
  require "17 A := String failed" !(solveIfUndefined Env.empty aTyTm strTy)
  refused "17 conflicting h := 3 under A := String" [Unknown aTyId, Unknown hPolyId]
    (solveIfUndefined Env.empty hPolyTm (iLit 3))
  require "17 hPolyId closed on conflict refusal" !(isCurrentHole hPolyId)

  -- 18. Erased placeholders refused at live types and permitted at Rig0.
  throws "18 Erased Placeholder at Rig1 Int" [] (checkSolutionQTT EmptyFC linear 0 (Erased EmptyFC Placeholder) intTy)
  throws "18 Erased Placeholder at RigW Int" [] (checkSolutionQTT EmptyFC top 0 (Erased EmptyFC Placeholder) intTy)
  throws "18 Erased Impossible at Rig1 Int" [] (checkSolutionQTT EmptyFC linear 0 (Erased EmptyFC Impossible) intTy)
  ignore $ checkSolutionQTT EmptyFC erased 0 (Erased EmptyFC Placeholder) intTy

  -- 19. Mentions through quantity-zero formals never excuse dropped linear vars.
  let erBoolToInt : ClosedTerm = piT (MN stem 63) erased (tyRef boolNm) intTy
      linBoolToInt2 : ClosedTerm = piT (MN stem 64) linear (tyRef boolNm) intTy
  (hZeroId, _) <- metaE linear Env.empty (MN stem 65) erBoolToInt
  (hLiveId, _) <- metaE linear Env.empty (MN stem 66) linBoolToInt2
  let appZeroHole : ClosedTerm = lamT bx linear (tyRef boolNm) (Meta EmptyFC (MN stem 65) hZeroId [v0])
      appLiveHole : ClosedTerm = lamT bx linear (tyRef boolNm) (Meta EmptyFC (MN stem 66) hLiveId [v0])
      appErasedCallHole : ClosedTerm =
        lamT bx linear (tyRef boolNm) (app (fnRef (nm gName)) (Meta EmptyFC (MN stem 66) hLiveId [v0]))
      appErasedLetHole : ClosedTerm =
        lamT bx linear (tyRef boolNm) (letT (MN stem 67) erased (Meta EmptyFC (MN stem 66) hLiveId [v0]) intTy (iLit 0))
  throws "19 checkSolutionQTT mention via Rig0 hole formal" [Unknown hZeroId]
    (checkSolutionQTT EmptyFC linear 0 appZeroHole linBoolToInt)
  throws "19 linearCheck mention via Rig0 hole formal" [Unknown hZeroId]
    (linearCheck EmptyFC linear Env.empty appZeroHole)
  throws "19 mention inside Rig0 call argument" [Unknown hLiveId]
    (checkSolutionQTT EmptyFC linear 0 appErasedCallHole linBoolToInt)
  throws "19 mention inside Rig0 let binding" [Unknown hLiveId]
    (checkSolutionQTT EmptyFC linear 0 appErasedLetHole linBoolToInt)
  ignore $ checkSolutionQTT EmptyFC linear 0 appLiveHole linBoolToInt

------------------------------------------------------------------------------
-- Meta/alias stratification & ambient linearity checks (23–27)
------------------------------------------------------------------------------

covering
witnessMetaPoly : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Ident -> Core ()
witnessMetaPoly stem = do
  -- 24. checkProofStratified catches impredicative Type_u passed to a solved polymorphic Meta.
  metaPolyOkNm <- intern "witnessMetaPolyOk"
  metaPolyBadNm <- intern "witnessMetaPolyBad"
  metaPolyBadAppNm <- intern "witnessMetaPolyBadApp"
  let mUniv = MN stem 94
      mArg = MN stem 95
      metaPolyTy : ClosedTerm = piT mArg top (TType EmptyFC mUniv) intTy
      metaPolySol : ClosedTerm = lamT mArg top (TType EmptyFC mUniv) (iLit 0)
  (mPolyId, mPolyTm) <- meta0 (MN stem 96) metaPolyTy
  require "24 polymorphic meta solve failed" !(solveIfUndefined Env.empty mPolyTm metaPolySol)
  metaPolyOkId <- addDef (nm metaPolyOkNm) (constIntDef (nm metaPolyOkNm) (Meta EmptyFC (MN stem 96) mPolyId [intTy]))
  metaPolyBadId <- addDef (nm metaPolyBadNm) (constIntDef (nm metaPolyBadNm) (Meta EmptyFC (MN stem 96) mPolyId [TType EmptyFC mUniv]))
  metaPolyBadAppId <- addDef (nm metaPolyBadAppNm) (constIntDef (nm metaPolyBadAppNm) (app (Meta EmptyFC (MN stem 96) mPolyId []) (TType EmptyFC mUniv)))
  expectStratified "24 solved meta with Int arg" True metaPolyOkId
  expectStratified "24 universe arg in Meta" False metaPolyBadId
  expectStratified "24 universe arg in App (Meta ...)" False metaPolyBadAppId

covering
witnessAliasStrat : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Ident -> Core ()
witnessAliasStrat stem = do
  -- 27. checkProofStratified catches universe alias U = Type in matchSpine.
  uAliasNm <- intern "witnessUAlias"
  viaAliasNm <- intern "witnessViaAlias"
  aliasOkNm <- intern "witnessAliasOk"
  aliasBadNm <- intern "witnessAliasBad"
  let uAliasVal = MN stem 100
      viaAliasTy : ClosedTerm = piT (MN stem 101) top (fnRef (nm uAliasNm)) intTy
  ignore $ addDef (nm uAliasNm)
    (mkDef (nm uAliasNm) (TType EmptyFC (MN stem 99))
      (PMDef defaultPI [] (LiveBody (STerm 0 (TType EmptyFC uAliasVal)) [])))
  ignore $ addDef (nm viaAliasNm)
    (mkDef (nm viaAliasNm) viaAliasTy
      (PMDef defaultPI [MN stem 101] (LiveBody (STerm 0 (iLit 0)) [])))
  aliasOkId <- addDef (nm aliasOkNm) (constIntDef (nm aliasOkNm) (app (fnRef (nm viaAliasNm)) intTy))
  aliasBadId <- addDef (nm aliasBadNm) (constIntDef (nm aliasBadNm) (app (fnRef (nm viaAliasNm)) (TType EmptyFC uAliasVal)))
  expectStratified "27 universe alias with Int arg" True aliasOkId
  expectStratified "27 universe alias U = Type" False aliasBadId

covering
witnessAppLinear : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                   Ident -> Ident -> Ident -> Ident -> Ident -> Name ->
                   ClosedTerm -> Core ()
witnessAppLinear stem boolNm pairNm mkPairNm trueNm bx linBoolToPair = do
  -- A captured world is affine. A lambda or let past the capture is linear.
  let uA = MN stem 80
      eName = MN stem 90
      wName = MN stem 91
      vName = MN stem 92
      uName = MN stem 93
  let wBoolTy : {0 vs : Scope} -> Term vs
      wBoolTy = tyRef boolNm
      wPairTy : {0 vs : Scope} -> Term vs
      wPairTy = tyRef pairNm
      wTrue : {0 vs : Scope} -> Term vs
      wTrue = dcRef 0 trueNm
      wMkPair : {0 vs : Scope} -> Term vs -> Term vs -> Term vs
      wMkPair = app2 (dcRef 2 mkPairNm)
      worldType : Term [wName, eName] -> ClosedTerm
      worldType res = piT eName erased (TType EmptyFC uA) (piT wName linear wBoolTy res)
      world : Term [wName, eName] -> ClosedTerm
      world body = lamT eName erased (TType EmptyFC uA) (lamT wName linear wBoolTy body)
      explicitType : ClosedTerm
      explicitType = worldType (piT bx linear wBoolTy wPairTy)
      explicitArg : Term [bx, wName, eName] -> ClosedTerm
      explicitArg body = world (lamT bx linear wBoolTy body)
      captured : Term [vName, wName] -> ClosedTerm
      captured body = lamT wName linear wBoolTy (letT vName linear v0 wBoolTy body)
      appGrid : List (String, RigCount, Nat, ClosedTerm, ClosedTerm, Bool)
      appGrid =
        [ ("23a unused ambient world with erased e'", linear, 2, world (iLit 42), worldType intTy, True)
        , ("23b duplicate ambient world with erased e'", linear, 2, world (wMkPair v0 v0), worldType wPairTy, False)
        , ("23c omitted ambient world and consumed explicit arg", linear, 2, explicitArg (wMkPair v0 wTrue), explicitType, True)
        , ("23c omitted ambient world and dropped explicit arg", linear, 2, explicitArg (wMkPair wTrue wTrue), explicitType, False)
        , ("23d captured let used once", linear, 2, captured (wMkPair v0 wTrue), linBoolToPair, True)
        , ("23d captured ambient let unused", linear, 2, captured (wMkPair wTrue wTrue), linBoolToPair, True)
        , ("23d captured let used twice", linear, 2, captured (wMkPair v0 v0), linBoolToPair, False)
        , ("23d captured let and original world both used", linear, 2, captured (wMkPair v0 v1), linBoolToPair, False)
        , ("23d dropped inner explicit linear let past ambient", linear, 2,
           captured (letT uName linear v0 wBoolTy (wMkPair wTrue wTrue)), linBoolToPair, False)
        ]
  traverse_ checkGrid appGrid

  witnessMetaPoly stem

  -- 25. Omitted `let` before an explicit linear lambda.
  let letAmbEnv : Env Term [uName, wName] =
        Let EmptyFC top (iLit 0) intTy :: Lam EmptyFC linear Explicit wBoolTy :: Env.empty
      expLinLamTy : Term [uName, wName] = piT bx linear wBoolTy wPairTy
      letDropExp : Term [uName, wName] = lamT bx linear wBoolTy (wMkPair wTrue wTrue)
      letDupAmb : Term [uName, wName] = lamT bx linear wBoolTy (wMkPair v2 v2)
      letGoodExp : Term [uName, wName] = lamT bx linear wBoolTy (wMkPair v0 wTrue)
  (hLetId, hLetTm) <- metaE linear letAmbEnv (MN stem 97) expLinLamTy
  refused "25 omitted let before dropped explicit linear lambda" [Unknown hLetId] (solveIfUndefined letAmbEnv hLetTm letDropExp)
  refused "25 omitted let with duplicated ambient world" [Unknown hLetId] (solveIfUndefined letAmbEnv hLetTm letDupAmb)
  require "25 omitted let before consumed explicit linear lambda rejected" !(solveIfUndefined letAmbEnv hLetTm letGoodExp)

  -- 26. Solved-hole revisions preserve creation capture count and reject drops/duplicates.
  let revEnv : Env Term [wName] = Lam EmptyFC linear Explicit wBoolTy :: Env.empty
      expRevTy : Term [wName] = piT bx linear wBoolTy wPairTy
      revGood1 : Term [wName] = lamT bx linear wBoolTy (wMkPair v0 wTrue)
      revGood2 : Term [wName] = lamT bx linear wBoolTy (wMkPair wTrue v0)
      revDrop : Term [wName] = lamT bx linear wBoolTy (wMkPair wTrue wTrue)
      revDup : Term [wName] = lamT bx linear wBoolTy (wMkPair v1 v1)
  (hRevId, hRevTm) <- metaE linear revEnv (MN stem 98) expRevTy
  require "26 initial solve failed" !(solveIfUndefined revEnv hRevTm revGood1)
  refused "26 revision drops explicit linear arg" [Unknown hRevId] (updateSolution revEnv hRevTm revDrop)
  refused "26 revision duplicates ambient world" [Unknown hRevId] (updateSolution revEnv hRevTm revDup)
  require "26 valid revision rejected" !(updateSolution revEnv hRevTm revGood2)
  Just rev <- lookupMeta hRevId
    | Nothing => throw (InternalError "26 missing revised unknown")
  require "26 revision left the unknown open" (not (isUnsolvedMeta rev))
  require "26 revision did not preserve creation capture count 1" (rev.ambient == 1)

  witnessAliasStrat stem

------------------------------------------------------------------------------
-- Scoped noSolve guards, delayed-retry EST undo & discharge soundness (28)
------------------------------------------------------------------------------

covering
assertGuarded : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                String -> MetaId -> Nat -> ClosedTerm -> Core ()
assertGuarded label i depth tm = do
  ust <- get UST
  require (label ++ ": missing from noSolve") (isNoSolve i ust)
  require (label ++ ": unexpected noSolve depth") (noSolveDepth i ust == depth)
  refused (label ++ ": solveIfUndefined") [Unknown i] (solveIfUndefined Env.empty tm (iLit 7))

covering
parkGuessOn : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              String -> Name -> MetaId -> Core MetaId
parkGuessOn label nm targetId = do
  cid <- addConstraint (MkConstraint EmptyFC False Nothing Env.empty
           (NApp EmptyFC (NMeta nm targetId []) []) (NPrimVal EmptyFC (I 0)))
  Meta _ _ gid _ <- newConstant EmptyFC top Env.empty (iLit 1) intTy (One cid)
    | _ => throw (InternalError (label ++ ": missing guess"))
  waitOn gid (IntMap.insert targetId () IntMap.empty)
  require (label ++ ": guess started ready instead of waiting")
    (isNothing (nextReady firstMetaId (guesses !(get UST))))
  pure gid

covering
withLinDelay : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
               (linName : Name) ->
               ({auto dl : Ref DLY DelayedElabs} -> {auto e : Ref EST EState} ->
                Env Term [linName] -> Var [linName] -> Core a) ->
               Core a
withLinDelay linName k = do
  let linEnv : Env Term [linName] = Lam EmptyFC linear Explicit intTy :: Env.empty
      linVar : Var [linName] = Var.first
  dl <- newRef DLY (the DelayedElabs [])
  e <- newRef EST (initEStateSub 0 linEnv linEnv Refl)
  k {dl = dl} {e = e} linEnv linVar

covering
takeDelays : {auto dl : Ref DLY DelayedElabs} -> Core DelayedElabs
takeDelays = do
  ds <- get DLY
  put DLY (the DelayedElabs [])
  pure ds

covering
expectRetryFails : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                   {auto dl : Ref DLY DelayedElabs} -> {auto e : Ref EST EState} ->
                   String -> Core ()
expectRetryFails label = do
  ds <- takeDelays
  threw <- catch (retryDelayed inTerm ds *> pure False) (\_ => pure True)
  require (label ++ ": failing retryDelayed succeeded") threw
  require (label ++ ": leaked EST.linearUsed") (not (any id (usedBinders !(get EST))))
  require (label ++ ": leaked noSolve") (null (noSolveKeys !(get UST)))

-- 28a-b. Nested success, nested failure, disjoint guard, ghost id, and outer throw.
covering
witnessNoSolveNesting : Ident -> Core ()
witnessNoSolveNesting stem = inFreshWorld $ do
  (iId, iTm) <- meta0 (MN stem 100) intTy
  (jId, jTm) <- meta0 (MN stem 101) intTy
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
    require "28a inner ok woke waiting guess" (isNothing (nextReady firstMetaId (guesses !(get UST))))
    withNoSolve jId $ do
      assertGuarded "28a disjoint j" jId 1 jTm
      assertGuarded "28a disjoint keeps i" iId 1 iTm
    require "28a disjoint j leaked" (not (isNoSolve jId !(get UST)))
    assertGuarded "28a disjoint released i" iId 1 iTm
    solvedCount <$> get UST
  require "28a outer ok leaked" (not (isNoSolve iId !(get UST)) && noSolveDepth iId !(get UST) == 0)
  require "28a outer ok did not bump solvedCount" (!(solvedCount <$> get UST) == scBeforeOuter + 1)
  require "28a outer ok did not wake waiting guess" (map fst (nextReady firstMetaId (guesses !(get UST))) == Just gId)
  require "28a i unsolvable after outer ok" !(solveIfUndefined Env.empty iTm (iLit 7))
  removeGuess gId

  (kId, kTm) <- meta0 (MN stem 102) intTy
  g2Id <- parkGuessOn "28b" (MN stem 102) kId
  withNoSolve kId $ do
    assertGuarded "28b outer entry" kId 1 kTm
    scIn <- solvedCount <$> get UST
    threwIn <- catch (withNoSolve kId (throw {a = ()} (GenericMsg EmptyFC "inner-fail")) *> pure False) (\_ => pure True)
    require "28b inner throw not observed" threwIn
    assertGuarded "28b after inner throw" kId 1 kTm
    require "28b inner throw bumped solvedCount" (!(solvedCount <$> get UST) == scIn)
    require "28b inner throw woke waiting guess" (isNothing (nextReady firstMetaId (guesses !(get UST))))
    withNoSolve jId (assertGuarded "28b disjoint j keeps k" kId 1 kTm)
    assertGuarded "28b disjoint j released k" kId 1 kTm
    ghostId <- getNextMetaCtxt
    withNoSolve ghostId (assertGuarded "28b ghost keeps k" kId 1 kTm)
    require "28b ghost leaked" (not (isNoSolve ghostId !(get UST)))
    assertGuarded "28b ghost released k" kId 1 kTm
  require "28b clean outer exit leaked" (null (noSolveKeys !(get UST)))
  waitOn g2Id (IntMap.insert kId () IntMap.empty)
  require "28b re-parked guess still ready" (isNothing (nextReady firstMetaId (guesses !(get UST))))
  scOut <- solvedCount <$> get UST
  threwOut <- catch
    (withNoSolve kId (do assertGuarded "28b before outer throw" kId 1 kTm
                         throw {a = ()} (GenericMsg EmptyFC "outer-fail")) *> pure False)
    (\_ => pure True)
  require "28b outer throw not observed" threwOut
  require "28b outer throw leaked" (null (noSolveKeys !(get UST)) && noSolveDepth kId !(get UST) == 0)
  require "28b outer throw did not bump solvedCount" (!(solvedCount <$> get UST) == scOut + 1)
  require "28b outer throw did not wake waiting guess" (map fst (nextReady firstMetaId (guesses !(get UST))) == Just g2Id)
  require "28b k unsolvable after outer throw" !(solveIfUndefined Env.empty kTm (iLit 8))

-- 28c-e. Delayed-retry failures, success under outer guard, and LIFO multi-item EST undo.
covering
witnessNoSolveDelayed : Ident -> Core ()
witnessNoSolveDelayed stem = do
  inFreshWorld $ do
    (mId, mTm) <- meta0 (MN stem 110) intTy
    withLinDelay (MN stem 111) $ \linEnv, linVar => do
      -- 28c1: elab throws inside delayed retry after nested guards and EST mutation.
      withNoSolve mId $ withNoSolve mId $
        ignore $ delayElab EmptyFC linear linEnv (Just (gnf linEnv intTy)) Ambiguity $ \_, _ => do
          assertGuarded "28c1 captured m" mId 1 mTm
          withNoSolve mId (assertGuarded "28c1 nested ok m" mId 2 mTm)
          assertGuarded "28c1 after nested ok m" mId 1 mTm
          threwIn <- catch (withNoSolve mId (throw {a = ()} (GenericMsg EmptyFC "nested-in-retry")) *> pure False) (\_ => pure True)
          require "28c1 nested throw not observed" threwIn
          assertGuarded "28c1 after nested throw m" mId 1 mTm
          update EST (markUsed linVar)
          throw (UndefinedName EmptyFC (MN stem 112))
      require "28c1 m leaked after delayElab" (null (noSolveKeys !(get UST)))
      expectRetryFails "28c1"
      -- 28c2: elab succeeds mutating EST.linearUsed, then publishDelayedSolution rejects.
      withNoSolve mId $
        ignore $ delayElab EmptyFC linear linEnv (Just (gnf linEnv intTy)) Ambiguity $ \_, _ => do
          assertGuarded "28c2 captured m" mId 1 mTm
          update EST (markUsed linVar)
          pure (app (iLit 1) (iLit 2), gnf linEnv intTy)
      require "28c2 m leaked after delayElab" (null (noSolveKeys !(get UST)))
      expectRetryFails "28c2"

  inFreshWorld $ do
    (mId, mTm) <- meta0 (MN stem 120) intTy
    (nId, nTm) <- meta0 (MN stem 121) intTy
    g3Id <- parkGuessOn "28d" (MN stem 121) nId
    withLinDelay (MN stem 122) $ \linEnv, linVar => do
      -- 28d: delayed retry under outer guard (retryDelayed + runDelays).
      dId <- withNoSolve mId $ do
        (Meta _ _ hid _, _) <- delayElab EmptyFC linear linEnv (Just (gnf linEnv intTy)) Ambiguity $ \_, _ => do
          assertGuarded "28d retry captured m" mId 1 mTm
          assertGuarded "28d retry outer n" nId 1 nTm
          withNoSolve mId $ do
            assertGuarded "28d retry nested m" mId 2 mTm
            assertGuarded "28d retry nested keeps n" nId 1 nTm
          assertGuarded "28d retry after nested m" mId 1 mTm
          assertGuarded "28d retry after nested n" nId 1 nTm
          update EST (markUsed linVar)
          pure (v0, gnf linEnv intTy)
        | _ => throw (InternalError "28d delayElab did not return Meta")
        pure hid
      require "28d m leaked after delayElab" (not (isNoSolve mId !(get UST)))
      ds <- takeDelays
      withNoSolve nId $ do
        retryDelayed inTerm ds
        require "28d delayed hole still open" (not !(isCurrentHole dId))
        require "28d lost EST.linearUsed" (usedBinders !(get EST) == [True])
        require "28d captured m leaked" (not (isNoSolve mId !(get UST)))
        assertGuarded "28d outer n preserved after retryDelayed" nId 1 nTm
        require "28d outer n guess woken prematurely" (isNothing (nextReady firstMetaId (guesses !(get UST))))
        eEmpty <- newRef EST (initEStateSub 0 Env.empty Env.empty Refl)
        runDelays (const True) $
          ignore $ delayElab {e = eEmpty} EmptyFC top Env.empty (Just (gnf Env.empty intTy)) CaseBlock $ \_, _ => do
            assertGuarded "28d runDelays keeps n" nId 1 nTm
            pure (iLit 5, gnf Env.empty intTy)
        assertGuarded "28d outer n preserved after runDelays" nId 1 nTm
        require "28d runDelays woke n guess prematurely" (isNothing (nextReady firstMetaId (guesses !(get UST))))
      require "28d outer n leaked" (null (noSolveKeys !(get UST)))
      require "28d outer n guess not woken on exit" (map fst (nextReady firstMetaId (guesses !(get UST))) == Just g3Id)

      -- 28e. Multi-item rollback: d1 succeeds mutating EST, d2 throws fatally -> d1's EST undone.
      put EST (initEStateSub 0 linEnv linEnv Refl)
      put DLY (the DelayedElabs [])
      ignore $ delayElab EmptyFC linear linEnv (Just (gnf linEnv intTy)) Ambiguity $ \_, _ =>
        throw (UndefinedName EmptyFC (MN stem 123))
      ignore $ delayElab EmptyFC linear linEnv (Just (gnf linEnv intTy)) Ambiguity $ \_, _ => do
        update EST (markUsed linVar)
        pure (v0, gnf linEnv intTy)
      expectRetryFails "28e"

-- 28f. `dischargeObs` refuses solving `?h : ?x` while `?x` is guarded in `noSolve`,
-- and `unifyBothAppsB` prefers unguarded `?z` over guarded `?y`.
covering
witnessNoSolveDischargeSoundness : Ident -> Core ()
witnessNoSolveDischargeSoundness stem = inFreshWorld $ do
  let tySort : ClosedTerm = TType EmptyFC (MN stem 131)
  (xId, xTm) <- meta0 (MN stem 132) tySort
  (hId, hTm) <- meta0 (MN stem 133) xTm
  withNoSolve xId $ do
    refused "28f1 solveIfUndefined h while x guarded" [Unknown xId, Unknown hId] (solveIfUndefined Env.empty hTm (iLit 42))
    require "28f1 x or h closed while x guarded" (!(isCurrentHole xId) && !(isCurrentHole hId))
  require "28f1 solveIfUndefined h failed after x guard exited" !(solveIfUndefined Env.empty hTm (iLit 42))
  require "28f1 h or x still open after legal solve" (not !(isCurrentHole hId) && not !(isCurrentHole xId))

  (yId, yTm) <- meta0 (MN stem 134) tySort
  (zId, zTm) <- meta0 (MN stem 135) tySort
  withNoSolve yId $ do
    ures <- unify inTerm EmptyFC Env.empty yTm zTm
    require "28f2 unify y z postponed despite unguarded z" (isNothing (constraints ures))
    require "28f2 guarded y lost guard" (isNoSolve yId !(get UST))
    require "28f2 guarded y was solved instead of z" !(isCurrentHole yId)
    require "28f2 unguarded z remained open" (not !(isCurrentHole zId))

------------------------------------------------------------------------------
-- Main exercise (items 1–14, then 16–28)
------------------------------------------------------------------------------

covering
exercise : Core ()
exercise = do
  c <- newRef Ctxt !initDefs
  u <- newRef UST initUState
  stem <- intern "slot"
  (dead, d) <- meta0 (MN stem 0) intTy
  (live, l) <- meta0 (MN stem 1) intTy
  let f = CaseBlock (nm stem) 0
      g = nm stem
      ty = piT (UN Underscore) top intTy intTy
      body = PMDef defaultPI [UN Underscore] (LiveBody (STerm 0 (iLit 0)) [])
  ignore $ addDef f (mkDef f ty body)
  headId <- addDef g (mkDef g ty None)
  defs <- get Ctxt
  let unused = closed d
      locs = slots unused (fan 24 (closed l))
      read = MkClosure Leaf defaultOpts locs Env.empty v1
      skip = MkClosure Leaf defaultOpts locs Env.empty (iLit 1)
      zero = closed (iLit 0)
      binder = Lam EmptyFC top (DefImplicit (Local EmptyFC Nothing (MkIx 1))) intTy
      fn = MkClosure Leaf defaultOpts locs Env.empty (Bind EmptyFC (UN Underscore) binder (Local EmptyFC Nothing (MkIx 0)))
      scope = Evaluating {x = UN Underscore} Leaf defaultOpts Env.empty locs v2 []
      lam = NBind EmptyFC (UN Underscore) (Lam EmptyFC top Explicit (closed intTy)) scope
  require "default or bound variable misclassified" (IntMap.keys (closureMetas IntMap.empty fn) == [live])
  require "scope binder shifted the wrong slot" (IntMap.keys (nfSeeds Nothing emptyNfSeeds lam).metaIds == [live])

  z <- evalClosure defs (call f zero)
  a <- evalClosure defs (call f skip)
  b <- evalClosure defs (call f read)
  require "unused capture blocked conversion" !(convert defs Env.empty a z)
  require "conversion hid a live hole" (not !(convert defs Env.empty b z))

  stuck <- evalClosure defs (call g read)
  let held = MkReadClosure unused defaultOpts Env.empty stuck
  require "read lost a side" (sort (IntMap.keys (closureMetas IntMap.empty held)) == sort [dead, live])
  let waits = nfSeeds (Just (\n => getNameID n defs.gamma)) emptyNfSeeds stuck
  require "wrong wait set" (IntMap.keys waits.metaIds == [live] && IntMap.keys waits.defIds == [headId])
  cid <- addConstraint (MkConstraint EmptyFC False Nothing Env.empty stuck (NPrimVal EmptyFC (I 0)))
  Meta _ _ guess _ <- newConstant EmptyFC top Env.empty (iLit 1) intTy (One cid)
    | _ => throw (InternalError "missing guess")
  solveConstraints inTerm Normal
  setInvertible EmptyFC dead
  require "unused hole woke the guess" (isNothing (nextReady firstMetaId (guesses !(get UST))))
  setInvertible EmptyFC live
  require "live hole failed to wake the guess" (map fst (nextReady firstMetaId (guesses !(get UST))) == Just guess)

  require "self-assignment discharged a hole" (not !(solveIfUndefined Env.empty d d) && !(isCurrentHole dead))
  require "acyclic dependency rejected" !(solveIfUndefined Env.empty d l)
  require "cycle through another solution" (not !(solveIfUndefined Env.empty l d) && !(isCurrentHole live))
  require "hole could not be solved after refusal" !(solveIfUndefined Env.empty l (iLit 0))
  require "fill replaced a solution" (not !(solveIfUndefined Env.empty d (iLit 0)))
  update Ctxt { frontiers $= cacheFrontier dead IntMap.empty }
  require "cached frontier hid a cycle" (not !(updateSolution Env.empty l d))
  Just (PrimVal _ (I 0)) <- (metaSolutionTerm =<<) <$> lookupMeta live
    | _ => throw (InternalError "refusal changed the prior solution")
  require "independent replacement rejected" !(updateSolution Env.empty d (iLit 0))

  -- 1. Fresh Int hole assigned App (I 3) (I 4): refused unchanged, then legal I 7 succeeds.
  let app34 : ClosedTerm = app (iLit 3) (iLit 4)
  (hBad, hBadTm) <- meta0 (MN stem 2) intTy
  refused "App (I 3) (I 4) into Int hole" [Unknown hBad] (solveIfUndefined Env.empty hBadTm app34)
  require "legal fill failed after App (I 3) (I 4) refusal" !(solveIfUndefined Env.empty hBadTm (iLit 7))

  -- 2. Erased wrong domain & erased variable used linearly.
  let xName = MN stem 3
      intToInt : ClosedTerm = piT xName top intTy intTy
      erasedIntToInt : ClosedTerm = piT xName erased intTy intTy
  fName <- intern "witnessIntFn"
  gName <- intern "witnessErasedFn"
  ignore $ addDef (nm fName) (mkDef (nm fName) intToInt None)
  ignore $ addDef (nm gName) (mkDef (nm gName) erasedIntToInt None)
  (hEr, hErTm) <- meta0 (MN stem 4) erasedIntToInt
  let badDomBody : ClosedTerm = lamT xName erased intTy (app (fnRef (nm fName)) (PrimVal EmptyFC (Str "bad")))
      badUseBody : ClosedTerm = lamT xName erased intTy v0
      goodErBody : ClosedTerm = lamT xName erased intTy (iLit 9)
  refused "erased wrong domain in lambda" [Unknown hEr] (solveIfUndefined Env.empty hErTm badDomBody)
  refused "erased variable used in body" [Unknown hEr] (solveIfUndefined Env.empty hErTm badUseBody)
  (hErCall, hErCallTm) <- meta0 (MN stem 5) intTy
  refused "erased call argument App (I 3) (I 4)" [Unknown hErCall] (solveIfUndefined Env.empty hErCallTm (app (fnRef (nm gName)) app34))
  require "legal erased lambda rejected" !(solveIfUndefined Env.empty hErTm goodErBody)

  -- 3. m := m on a hole MUST still be refused.
  (mSelf, mSelfTm) <- newMeta EmptyFC top Env.empty (MN stem 6) intTy MetaInfer
  refused "self-cycle on argVar hole" [Unknown mSelf] (solveIfUndefined Env.empty mSelfTm mSelfTm)
  require "mSelf hole missing after refusal" !(isCurrentHole mSelf)
  require "legal fill failed after m := m refusal" !(solveIfUndefined Env.empty mSelfTm (iLit 5))

  -- 4. a := b, b := 0, replace b with a refused; valid replacement succeeds.
  (aId, aTm) <- newMeta EmptyFC top Env.empty (MN stem 7) intTy MetaInfer
  (bId, bTm) <- newMeta EmptyFC top Env.empty (MN stem 8) intTy MetaInfer
  require "a := b rejected" !(solveIfUndefined Env.empty aTm bTm)
  require "b := 0 rejected" !(solveIfUndefined Env.empty bTm (iLit 0))
  refused "replace b with a mutual cycle" [Unknown aId, Unknown bId] (updateSolution Env.empty bTm aTm)
  require "valid replacement b := 1 rejected" !(updateSolution Env.empty bTm (iLit 1))

  -- 5. Mutual cycle (p := q, q := p), guarded refusal, and acyclic commit.
  (pId, pTm) <- meta0 (MN stem 9) intTy
  (qId, qTm) <- meta0 (MN stem 10) intTy
  withNoSolve pId $ refused "5 guarded p commit" [Unknown pId] (solveIfUndefined Env.empty pTm (iLit 2))
  require "5 p := q rejected" !(solveIfUndefined Env.empty pTm qTm)
  refused "5 mutual cycle q := p" [Unknown pId, Unknown qId] (solveIfUndefined Env.empty qTm pTm)
  require "5 q := 3 failed" !(solveIfUndefined Env.empty qTm (iLit 3))
  require "5 pId still open after solve" (not !(isCurrentHole pId))
  require "5 qId still open after solve" (not !(isCurrentHole qId))

  -- 6. Incompatible branch usage in PendingCase rejected even at RigW.
  let cName = MN stem 11
      pEnv : Env Term [xName] = Pi EmptyFC linear Explicit intTy :: Env.empty
      cTy : ClosedTerm = piT xName linear intTy intTy
      cl1 : Clause = MkClause pEnv (app (fnRef cName) v0) v0 noneUnified
      cl2 : Clause = MkClause pEnv (app (fnRef cName) v0) (iLit 0) noneUnified
      pBody : Body [xName] = PendingCase (STerm 0 v0) [cl1, cl2]
  cIdx <- addDef cName (mkDef cName cTy (PMDef defaultPI [xName] pBody))
  throws "PendingCase incompatible branch usage at RigW" [Defined cIdx] (linearCheck EmptyFC top Env.empty (fnRef (Resolved cIdx)))
  throws "PendingCase incompatible branch usage at Rig1" [Defined cIdx] (linearCheck EmptyFC linear Env.empty (fnRef (Resolved cIdx)))

  -- 7. Delayed crash checked without executing crash; incompatible force rejected.
  crashNm <- intern "witnessCrash"
  ignore $ addDef (nm crashNm) (mkDef (nm crashNm) intTy None)
  let delayedInt : ClosedTerm = TDelayed EmptyFC LLazy intTy
      delayedCrash : ClosedTerm = TDelay EmptyFC (MkDelaying LLazy InSource) intTy (fnRef (nm crashNm))
  ignore $ checkSolutionQTT EmptyFC linear 0 delayedCrash delayedInt
  throws "TForce LInf on LLazy" [] (checkSolutionQTT EmptyFC linear 0 (TForce EmptyFC LInf delayedCrash) intTy)
  throws "TForce LLazy on Int" [] (checkSolutionQTT EmptyFC linear 0 (TForce EmptyFC LLazy (iLit 1)) intTy)

  -- 8. Width 4 vs 5 on a 4-Pi metavariable.
  let mkPi4 : Nat -> ClosedTerm -> ClosedTerm
      mkPi4 Z acc = acc
      mkPi4 (S k) acc = mkPi4 k (piT (MN stem (cast (20 + k))) top intTy (weaken acc))
  (w4Id, _) <- meta0 (MN stem 25) (mkPi4 4 intTy)
  ignore $ checkSolutionQTT EmptyFC linear 0 (Meta EmptyFC (MN stem 25) w4Id [iLit 1, iLit 2, iLit 3, iLit 4]) intTy
  throws "width 5 on 4-Pi meta" [Unknown w4Id] (checkSolutionQTT EmptyFC linear 0 (Meta EmptyFC (MN stem 25) w4Id [iLit 1, iLit 2, iLit 3, iLit 4, iLit 5]) intTy)

  -- 9. Genuine Boolean swap: linear swap accepted; linear duplication refused.
  boolNm <- intern "WitnessBool"
  pairNm <- intern "WitnessPair"
  mkPairNm <- intern "MkWitnessPair"
  let swapTy : ClosedTerm = piT (MN stem 30) linear (tyRef boolNm) (piT (MN stem 31) linear (tyRef boolNm) (tyRef pairNm))
      bx = MN stem 32
      by = MN stem 33
      mkPairFn : {0 vs : Scope} -> Term vs
      mkPairFn = dcRef 2 mkPairNm
      swapGood : ClosedTerm
      swapGood = lamT bx linear (tyRef boolNm) (lamT by linear (tyRef boolNm) (app2 mkPairFn v0 v1))
      swapDup : ClosedTerm
      swapDup = lamT bx linear (tyRef boolNm) (lamT by linear (tyRef boolNm) (app2 mkPairFn v1 v1))
  ignore $ addDef (nm boolNm) (mkDef (nm boolNm) (TType EmptyFC (MN stem 34)) (TCon 0 NatSet.empty NatSet.empty defaultFlags [] Nothing Nothing))
  ignore $ addDef (nm pairNm) (mkDef (nm pairNm) (TType EmptyFC (MN stem 35)) (TCon 0 NatSet.empty NatSet.empty defaultFlags [] Nothing Nothing))
  ignore $ addDef (nm mkPairNm) (mkDef (nm mkPairNm) swapTy (DCon 0 2 Nothing))
  (swId, swTm) <- metaE linear Env.empty (MN stem 36) swapTy
  refused "linear Boolean duplicate rejected" [Unknown swId] (solveIfUndefined Env.empty swTm swapDup)
  require "genuine linear Boolean swap rejected" !(solveIfUndefined Env.empty swTm swapGood)
  (swpId, _) <- metaE linear Env.empty (MN stem 37) swapTy
  let permEnv : Env Term [by, bx] = Lam EmptyFC linear Explicit (tyRef boolNm) :: Lam EmptyFC linear Explicit (tyRef boolNm) :: Env.empty
      swpApp : Term [by, bx] = Meta EmptyFC (MN stem 37) swpId [v0, v1]
      swpRhs : Term [by, bx] = app2 mkPairFn v1 v0
  require "permuted SubSpine Boolean swap rejected" !(solveIfUndefined permEnv swpApp swpRhs)

  -- 10. Aborted `speculate` branch does not leak solution or noSolve into live branch.
  (abaId, abaTm) <- meta0 (MN stem 38) intTy
  trial <- speculate [] $ do
    require "10 branch1 solve rejected" !(solveIfUndefined Env.empty abaTm (iLit 11))
    withNoSolve abaId (pure ())
  Gave () _ <- pure trial
    | Threw err => throw err
  require "10 aborted branch closed abaId" !(isCurrentHole abaId)
  withNoSolve abaId (pure ())
  require "10 legal fill failed after aborted speculate" !(solveIfUndefined Env.empty abaTm (iLit 12))

  -- 11. Sibling-hole TakesUse downgrade.
  let sibEnv : Env Term [bx] = Pi EmptyFC linear Explicit (tyRef boolNm) :: Env.empty
  (h1Id, h1Tm) <- metaE linear sibEnv (MN stem 40) (tyRef boolNm)
  (h2Id, h2Tm) <- metaE linear sibEnv (MN stem 41) (tyRef boolNm)
  ignore $ linearCheck EmptyFC linear sibEnv (app2 mkPairFn h1Tm h2Tm)
  Just gH1 <- lookupMeta h1Id
    | Nothing => throw (InternalError "missing h1")
  Just gH2 <- lookupMeta h2Id
    | Nothing => throw (InternalError "missing h2")
  case (gH1.type, gH2.type) of
       (Bind _ _ (Pi _ q1 _ _) _, Bind _ _ (Pi _ q2 _ _) _) =>
         require "sibling holes both claimed TakesUse on one linear var" (isLinear q1 && isErased q2)
       _ => throw (InternalError "unexpected sibling hole types")

  -- 12. Ambient linear env binder (one captured variable): affine OK, double-use & erased-use refused.
  let linBoolToInt : ClosedTerm = piT bx linear (tyRef boolNm) intTy
      linBoolToPair : ClosedTerm = piT bx linear (tyRef boolNm) (tyRef pairNm)
      ambUnused : ClosedTerm = lamT bx linear (tyRef boolNm) (iLit 42)
      ambDup : ClosedTerm = lamT bx linear (tyRef boolNm) (app2 mkPairFn v0 v0)
      ambErUse : ClosedTerm = lamT xName erased intTy v0
  ignore $ checkSolutionQTT EmptyFC linear 1 ambUnused linBoolToInt
  throws "ambient linear double-use rejected" [] (checkSolutionQTT EmptyFC linear 1 ambDup linBoolToPair)
  throws "ambient erased variable used at runtime rejected" [] (checkSolutionQTT EmptyFC linear 1 ambErUse erasedIntToInt)

  -- 13. Linear swapDrop rejected at ambient = 0.
  trueNm <- intern "WitnessTrue"
  ignore $ addDef (nm trueNm) (mkDef (nm trueNm) (tyRef boolNm) (DCon 0 0 Nothing))
  let swapDrop : ClosedTerm = lamT bx linear (tyRef boolNm) (lamT by linear (tyRef boolNm) (app2 mkPairFn v1 (dcRef 0 trueNm)))
  throws "linear swapDrop rejected at ambient = 0" [] (checkSolutionQTT EmptyFC linear 0 swapDrop swapTy)

  -- 14. Remaining unique QTT grid cases (8 duplicates covered by items 7, 12, 13, 18 removed).
  traverse_ checkGrid
    [ ("grid swapGood", linear, 0, swapGood, swapTy, True)
    , ("grid swapDup", linear, 0, swapDup, swapTy, False)
    , ("grid badDom", linear, 0, badDomBody, erasedIntToInt, False)
    , ("grid app34", linear, 0, app34, intTy, False)
    , ("grid goodEr", linear, 0, goodErBody, erasedIntToInt, True)
    ]

  witnessStratAndQtt stem boolNm gName bx linBoolToInt
  witnessWorldAndMut stem
  witnessAppLinear stem boolNm pairNm mkPairNm trueNm bx linBoolToPair
  witnessNoSolveNesting stem
  witnessNoSolveDelayed stem
  witnessNoSolveDischargeSoundness stem

covering
main : IO ()
main = coreRun exercise failed (\_ => putStrLn "closure support passed")
  where
    failed : Error -> IO ()
    failed (InternalError why) = die why
    failed err = die ("checker error at " ++ show (getErrorLoc err))
