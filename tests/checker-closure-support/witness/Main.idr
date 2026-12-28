-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Core.AutoSearch
import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Normalise.Convert
import Core.Normalise.Eval
import Core.TTC
import Core.Unify
import Core.Value
import Data.List
import Data.Maybe
import Libraries.Data.IntMap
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

covering
main : IO ()
main = coreRun exercise failed (\_ => putStrLn "closure support passed")
  where
    failed : Error -> IO ()
    failed (InternalError why) = die why
    failed err = die ("checker error at " ++ show (getErrorLoc err))
