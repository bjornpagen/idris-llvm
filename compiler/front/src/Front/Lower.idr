-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Top-level function specialization, entry wrapper assembly, and whole-module
||| lowering into canonical `UOp.Arena.Graph.UIRModule`.
module Front.Lower

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Context.Log
import Core.Core
import Core.Env
import Core.Evaluation
import Core.FC
import Core.Name
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Normalise
import Core.Options
import Core.TT
import Core.TT.Binder
import Core.TT.Stored
import Core.TT.Term
import Core.TT.Term.Subst
import Core.TT.Var
import Data.Buffer
import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet as Seen
import Data.String
import Decidable.Equality
import Front
import Front.Builder
import Front.Contract
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Case
import Front.Lower.Env
import Front.Lower.Expr
import Front.Lower.FnSig
import Front.Lower.Refine
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Tail
import Front.Lower.Types
import Front.Prims.Hooks
import Front.Prims.Types
import Idris.Snapshot
import Idris.Syntax
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import System.File
import UOp.Arena
import UOp.Emit.Driver
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Rust
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default covering

assembled : List BuiltBody -> List FnGraph
assembled bodies = attribute (concatMap bodySites bodies) (map bodyGraph bodies)

data Adapters : ImageKind -> Type where
  RunAction : Adapters ProgramImage
  Operations : (List ClosHandle, Ty) -> List (FnInfo, List ClosHandle, Ty) -> Adapters (LibraryImage contract)

executes : ImageKind -> Bool
executes ProgramImage = True
executes (LibraryImage _) = False

attached : List BuiltBody -> Adapters img -> Type
attached workers RunAction = ()
attached workers (Operations _ more) = All (\op => Any (\w => bodyInfo w = fst op) workers) more

finishAdapter : FC -> List ClosHandle -> UOpId -> List UOpId -> FnBuilder -> Either FrontErr BuiltBody
finishAdapter _ [] value [] b = mapFst (ErrInternal (builderFnName b) . Misbuilt . show) (finishRoot (YieldValue value, b))
finishAdapter _ [] _ _ b = Left (ErrInternal (builderFnName b) Misfit)
finishAdapter fc (h :: rest) value args b = do
  let (xs, more) = splitAt (length h.argParams) args
  (next, b1) <- mapFst (\err => refuse RefType fc (show err)
                     "ensure closure application supplies the exact parameter arity") (emitApplyHandle h value xs b)
  finishAdapter fc rest next more b1

-- The first call takes its signature from the completed root itself.
-- A library also applies any remaining closure groups inside the ABI.
wrap : FC -> BuiltBody -> Adapters img -> Bound Functions -> Either FrontErr (List1 BuiltBody, Bound Functions)
wrap fc worker RunAction start = do
  let (self, end) = allot start
      (_, b) = initFnBuilder (MkFnInfo self ("entry_" ++ show self) [] TUnit)
      info = bodyInfo worker
  (value, b1) <- emitCall (fcToLoc fc) info [] b
  let (result, b2) = case info.retTy of TUnit => (value, b1); _ => emitConst CUnit b1
  pure (!(finishAdapter fc [] result [] b2) ::: [], end)
wrap fc worker (Operations first more) start = go start (bodyInfo worker, first) more
  where
    go : Bound Functions -> (FnInfo, List ClosHandle, Ty) -> List (FnInfo, List ClosHandle, Ty) ->
         Either FrontErr (List1 BuiltBody, Bound Functions)
    go bound (info, groups, ret) rest = do
      let (self, end) = allot bound
          params = map (\(t, _) => (t, Owned)) (info.paramTys ++ concatMap (.argParams) groups)
          (args, b) = initFnBuilder (MkFnInfo self ("entry_" ++ show self) params ret)
          (direct, trailing) = splitAt (length info.paramTys) args
      (value, b1) <- emitCall (fcToLoc fc) info direct b
      top <- finishAdapter fc groups value trailing b1
      case rest of
        [] => Right (top ::: [], end)
        x :: xs => mapFst (List1.cons top) <$> go end x xs

workerEnv : (args : Scope) -> List LocalVal -> Maybe (LocalEnv args)
workerEnv args vals = map (\e => Builtin.replace {p = LocalEnv} (appendNilRightNeutral args) e)
                          (prependLocalsExact args vals LNil)

-- Non-termination is divergence, never a missing-clause crash. Only library
-- definitions that are non-covering, escape-hatched, or in stdlib modules
-- whose bodies emit runtime guards, exits, memo forces, or premise crashes
-- need per-callsite specialization for caller location attribution.
isCoveringDef : GlobalDef -> Bool
isCoveringDef gdef = case gdef.totality.isCovering of
  IsCovering => not gdef.isEscapeHatch
  _          => False

isCrashCapableLib : Name -> GlobalDef -> Bool
isCrashCapableLib fullN gdef =
  not (isCoveringDef gdef) || case (reverse (nameNS fullN), splitLeaf fullN) of
    ([a], Just (_, leaf)) =>
      (a == known KBuiltin && leaf.text == "force")
      || (a.text == "System" && (leaf.text == "exitWith" || leaf.text == "exitFailure" || leaf.text == "die"))
    (a :: b :: rest, _) => case (a.text, b.text, rest) of
      ("Prelude", "Num", _) => True
      ("Prelude", "Uninhabited", _) => True
      ("Data", "Buffer", _) => True
      ("Data", "Vect", _) => True
      ("Array", "Core", _) => True
      ("Array", "LArray", _) => True
      ("Control", "Monad", c :: _) => c.text == "Identity"
      _ => False
    _ => False

isPrimEqTy : Ty -> Bool
isPrimEqTy (TInt _ _) = True; isPrimEqTy (TFin _) = True; isPrimEqTy TF64 = True
isPrimEqTy TChar = True;      isPrimEqTy TStr = True;     isPrimEqTy TBig = True
isPrimEqTy TBool = True
isPrimEqTy _ = False

rejectSpec : {0 world : CheckedWorld} -> SpecKey -> FrontErr -> LowerM {world} a
rejectSpec key err = do
  update LSt { instances $= putSpec key (SpecRejected err) }
  failE err

data GrowthFlag : Type where

-- The key contains closed, normalized data. Report the call before
-- substitution so the recursive change remains visible to the caller.
describeGrowth : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> {auto s : Ref Syn SyntaxInfo} ->
                 Name -> List (Name, ParamStep) -> LocalEnv vs -> List (Term vs) ->
                 Nat -> (StaticArg, Nat) -> (StaticArg, Nat) -> Core String
describeGrowth nm steps env args slot (prev, oldSize) (next, newSize) = do
  st <- get LSt
  let params = st.activeFn.curFnNames
      inner = minus (envSize env).size st.activeFn.curFnArity
      localName : Nat -> LocalVal -> ClosedTerm
      localName i _ =
        let name = if i < inner then Nothing else getAt (minus i inner) params
        in Ref EmptyFC Bound (fromMaybe (UN Underscore) name)
      start = "repeated specialization growth in " ++ show nm ++ ", slot " ++ show (Prelude.S slot)
           ++ " grew from " ++ show oldSize ++ " to " ++ show newSize ++ " key nodes"
  let Just (param, arg) = specializationArg slot steps args | _ => pure start
  term <- reveal 8 True !(get Ctxt) (closeUnderEnv localName env arg)
  pure (start ++ ". The call passes " ++ show param ++ " as " ++ show term ++ rankChange prev next)
  where
    expose : {0 ws : Scope} -> {auto hit : Ref GrowthFlag (Bool, Bool)} -> Defs -> Term ws -> Core (Term ws)
    expose defs t@(App {}) =
      let (h, xs) = unwindApp t in
      case h of
        Ref rfc Func fn => do
          xs' <- traverse (expose defs) xs
          case !(lookupCtxtExactI fn defs.gamma) of
            Just (idx, d) => case d.definition of
              PMDef info ps _ =>
                if length xs' >= length ps
                  then if isSolution info.holeInfo
                         then do update GrowthFlag (mapFst (const True)); pure (Meta rfc fn idx xs')
                         else if info.alwaysReduce
                           then do update GrowthFlag (mapFst (const True)); pure (foldl (App rfc) h xs')
                           else pure (foldl (App rfc) h xs')
                  else pure (foldl (App rfc) h xs')
              _ => pure (foldl (App rfc) h xs')
            Nothing => pure (foldl (App rfc) h xs')
        _ => do
          h' <- expose defs h
          xs' <- traverse (expose defs) xs
          pure (foldl (App (getLoc t)) h' xs')
    expose defs t@(Ref rfc Func fn) =
      case !(lookupCtxtExactI fn defs.gamma) of
        Just (idx, d) => case d.definition of
          PMDef info [] _ =>
            if isSolution info.holeInfo
              then do update GrowthFlag (mapFst (const True)); pure (Meta rfc fn idx [])
              else if info.alwaysReduce
                then do update GrowthFlag (mapFst (const True)); pure t
                else pure t
          _ => pure t
        Nothing => pure t
    expose defs (Meta fc n idx xs) = do
      update GrowthFlag (mapSnd (const True))
      Meta fc n idx <$> traverse (expose defs) xs
    expose defs (As fc u a p) = As fc u <$> expose defs a <*> expose defs p
    expose defs (TDelayed fc r t) = TDelayed fc r <$> expose defs t
    expose defs (TDelay fc r ty tm) = TDelay fc r <$> expose defs ty <*> expose defs tm
    expose defs (TForce fc r t) = TForce fc r <$> expose defs t
    expose defs (Bind fc x b sc) = Bind fc x <$> traverse (expose defs) b <*> expose defs sc
    expose _ t = pure t

    reveal : Nat -> Bool -> Defs -> ClosedTerm -> Core ClosedTerm
    reveal Z _ _ t = toFullNames t
    reveal (S fuel) checkMetas defs t = do
      flag <- newRef GrowthFlag (False, False)
      exposed <- expose @{flag} defs t
      (foundSol, foundMeta) <- get GrowthFlag @{flag}
      if not foundSol && not (checkMetas && foundMeta)
        then toFullNames t
        else do
          next <- normaliseOpts (MkEvaluation Unrestricted ReducesOnlyEveryHole RemovesAs) defs Env.empty exposed
          reveal fuel False defs next

    rankChange : StaticArg -> StaticArg -> String
    rankChange (SAStatic x) (SAStatic y) = case (shapeRank x, shapeRank y) of
      (Just a, Just b) => ", growing it by " ++ show (minus b a) ++ " each round"
      _ => ""
    rankChange _ _ = ""

-- Recursive calls can use the reserved signature. The entry must finish
-- its own body and keeps it out of the replaceable dispatcher table.
data Bds : Type where

data Specialization : Type -> Type where
  Signature : Specialization FnInfo
  RootBody  : Specialization BuiltBody

-- A thunk worker runs only a registered, owned unit action. Ordinary
-- closures retain their normal worker and cannot acquire an IO receipt.
workerTarget : FC -> (io : Bool) -> Ty -> LowerM (Maybe LowerTarget)
workerTarget _ False raw = ok (Just (TargetReturn raw))
workerTarget fc True (TClosure cid) =
  bindL (requireClosHandle fc cid) $ \h =>
    case decEqClosBinder h.closBinder (RuntimeBinder TUnit Owned) of
      No _ => ok Nothing
      Yes _ => ok (Just (TargetIOReturn h.retTy))
workerTarget _ True _ = ok Nothing

buildWorker : {0 world : CheckedWorld} ->
              LowerCallbacks world -> FC -> LowerTarget ->
              ProjectedBody -> FnInfo -> LowerM {world} BuiltBody
buildWorker cb fc tgt (MkProjectedBody args proj _ ps) info = do
  let (paramIds, b0) = initFnBuilder info
  Just vals <- pure (bindFormals ps paramIds)
    | Nothing => failE (refuse RefType fc "runtime arguments do not match the specialized parameters"
                          "check the number and types of captured arguments")
  Just env <- pure (workerEnv args vals)
    | Nothing => failE (refuse RefType fc "pattern arguments do not match the specialized signature"
                          "check the function's declared arity")
  bindL (runTree cb fc env proj tgt b0) $ \fg =>
    case decEqFnInfo (bodyInfo fg) info of
      No _ => failE (ErrInternal info.mangledName Misfit)
      Yes _ => ok fg

||| Emit a helper function for a non-tail `ifThenElse`, `either` or `maybe`
||| action, so it lowers by `OpSwitch` with no closure and one continuation.
buildBranch : {0 world : CheckedWorld} -> Ref Bds (SortedMap FnId BuiltBody) ->
              LowerCallbacks world -> FC -> LocalEnv vars -> UOpId -> BranchShape -> Ty ->
              Term vars -> Term vars -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
buildBranch bds cb fc lenv u shape innerTy a b b1 = do
  sa <- prepareStatic lenv a
  sb <- prepareStatic lenv b
  let scrutTy = case shape of BooleanChoice => TBool; TaggedChoice sid _ _ _ => TSum sid
      freeSet = NatSet.union (freeIndicesSet 0 sa) (freeIndicesSet 0 sb)
      (captured, install) = prepareCaptures freeSet lenv
  fnInfo <- newFn "__io_br" ((scrutTy, Owned) :: map (\(_, ty) => (ty, Owned)) captured) innerTy
  case initFnBuilder fnInfo of
    (scrutP :: capParams, hb0) =>
      bindL (openCaptures hb0 (install capParams)) $ \hEnv =>
        let sealCall : RegionEnd -> Core (Either FrontErr (UOpId, FnBuilder))
            sealCall end = bindL (pure (finishRootE end)) $ \body => do
              update Bds (SortedMap.insert body.bodyGraph.fnId body)
              pure (emitCall (fcToLoc fc) fnInfo (u :: map fst captured) b1)
        in case shape of
          TaggedChoice _ left ci ty =>
            bindL (emitTwoCtorSwitch cb fc left ci ty sa sb scrutP hEnv (TargetIOReturn innerTy) hb0) $ \(tagUid, r0, r1, bEnd) =>
              sealCall (BranchOn tagUid [(0, r0)] r1, bEnd)
          BooleanChoice =>
            bindL (Front.Lower.Tail.lowerTail cb fc hEnv sa (TargetIOReturn innerTy) (enterArm hb0)) $ \tEnd =>
            bindL (pure (finishSubE tEnd)) $ \(tArm, hb1) =>
            bindL (Front.Lower.Tail.lowerTail cb fc hEnv sb (TargetIOReturn innerTy) (enterArm hb1)) $ \fEnd =>
            bindL (pure (finishSubE fEnd)) $ \(fArm, hb2) =>
              sealCall (BranchOn scrutP [(1, tArm)] fArm, hb2)
    _ => failE (ErrInternal fnInfo.mangledName Misfit)

mutual
  cbs : (world : CheckedWorld) -> Ref Bds (SortedMap FnId BuiltBody) -> LowerCallbacks world
  -- Partial applications evaluate their supplied arguments eagerly. Request
  -- the recursive callbacks only when a lowering operation actually runs.
  cbs world bds = MkCallbacks
    (\fc, f => specialize world bds False f.callee f.origin Signature fc . Just)
    (\fc, f => specialize world bds True f.callee f.origin Signature fc . Just)
    (\fc, env, tm, ty, b => Front.Lower.Expr.lowerExpr (cbs world bds) fc env tm ty b)
    (\fc, env, tm, tgt, b => Front.Lower.Tail.lowerTail (cbs world bds) fc env tm tgt b)
    (\fc, env, tm, ty, b => lowerExecIO (cbs world bds) fc env tm ty b)
    (\fc, env, u, shape, ty, a, b, start => buildBranch bds (cbs world bds) fc env u shape ty a b start)
    (\fc, env, fn, args, cid, b => lowerInlineIOValue (cbs world bds) fc env fn args cid b)

  specialize : {0 vs : Scope} -> (world : CheckedWorld) ->
               Ref Bds (SortedMap FnId BuiltBody) ->
               (execIO : Bool) -> (gdef : GlobalDef) ->
               (owner : Declaration world gdef) -> Specialization result ->
               FC -> Maybe Params -> LocalEnv vs -> List (Term vs) -> LowerM {world} result
  specialize world bds execIO gdef owner need fc params lenv args = do
    let staticArgs = maybe [] (mapMaybe (stepKey . snd) . (.steps)) params
        inputs = map (\a => (a, operand a)) staticArgs
    (origin, key, mHit, curStack) <- do
      st <- get LSt
      let raw = sourceAt st fc gdef
          siteFc = if isCrashCapableLib fullN gdef then raw.crashFc else Nothing
          site = map (\u => let MkLoc file line col = fcToLoc u in (file, line, col)) siteFc
          effOrigin = { crashFc := siteFc } raw
          k = (fullN, execIO, site, map snd inputs)
      pure (effOrigin, k, lookupSpec k st.instances, st.specStack)
    case (need, mHit) of
      (Signature, Just (SpecResolved info)) => ok info
      (Signature, Just (SpecPending info)) => ok info
      (_, Just (SpecRejected err)) => failE err
      (RootBody, Just _) => failE (ErrInternal (show fullN) Misfit)
      (_, Nothing) => pastWritten (bimap fst (map (map growthDepth) . (>>= head') . NameMap.lookup fullN)) fullN (\most => enterSpecialization most fullN inputs curStack) >>= \case
        Left (slot, prev, next) => do
          msg <- describeGrowth fullN (maybe [] (.steps) params) lenv args slot prev next
          rejectSpec key (refuse RefPolymorphism (fromMaybe fc origin.diagFc) msg
                            "keep recursive type arguments stable and pass changing state as runtime data")
        Right active => lowerDef active origin key curStack gdef.definition
    where
      fullN : Name
      fullN = declarationName owner

      lowerDef : SpecStack -> CallOrigin -> SpecKey -> SpecStack -> Def -> Core (Either FrontErr result)
      lowerDef active origin key curStack (PMDef _ original source) =
            bindL (maybe (toFullNames gdef.type >>= \ty => entryClasses fc (length original) (begin ty)) (\p => map (map (, p.result)) (paramClasses fc p.steps)) params) $ \(ps, retTyTerm) =>
              bindL (projectBody fc original gdef.type source ps) $ \body =>
              bindL (lowerTypeTerm fc retTyTerm) $ \rawRetTy =>
              bindL (workerTarget fc execIO rawRetTy) $ \selection => do
              Just tgt <- pure selection
                | Nothing => case need of
                    RootBody => failE (ErrInternal (show (declarationName owner)) Misfit)
                    Signature => specialize world bds False gdef owner Signature fc params lenv args
              let rtParams = runtimeParams body.pClasses
                  badFromEq = isFromEqEscape fullN
                              && case rtParams of ((t0, _) :: _) => not (isPrimEqTy t0); [] => False
              if badFromEq
                then rejectSpec key (refuse RefEscapeHatch (fromMaybe fc origin.diagFc)
                       "Decidable.Equality.FromEq reaches Builtin.believe_me on a non-primitive type"
                       "define DecEq by pattern matching instead of FromEq")
                else do
                  let current = functionScope fullN gdef origin body.fnTy (length body.pmArgs)
                  st1 <- get LSt
                  let (key, seen) = sharedKey key st1.operandMap
                  info <- reserveWorkerM owner execIO body.pClasses (targetTy tgt)
                  when (st1.traceLower && mod (cast {to = Int} info.fnId.raw) 1000 == 0) $
                    coreLift (ignore $ fPutStrLn stderr ("[trace] fn#" ++ show info.fnId ++ " sums=" ++ show (registryNextSum st1.sumReg) ++ " " ++ show fullN))
                  update LSt { operandMap := seen, instances $= putSpec key (SpecPending info)
                             , specStack := active, activeFn := current }
                  let bodyFc = if gdef.location == EmptyFC then fc else gdef.location
                  res <- buildWorker (cbs world bds) bodyFc tgt body info
                  st2 <- get LSt
                  put LSt ({ specStack := curStack, activeFn := st1.activeFn } st2)
                  case res of
                    Left err => do
                      when st2.traceLower $
                        coreLift (ignore $ fPutStrLn stderr ("[trace] while lowering " ++ info.mangledName ++
                          " parameters=" ++ show body.pmArgs ++ " runtime=" ++ show rtParams ++ " at " ++ show fc))
                      rejectSpec key err
                    Right fg => do
                      let keep = st2.actionFlows
                          add = \step => SortedMap.insert info.fnId step keep
                      flows <- case inspectAction keep st2.closTable fg.bodyGraph of
                                 Nothing => pure keep
                                 Just RunThen => pure (if !(sequenceInputs gdef.type ps) then add RunThen else keep)
                                 Just step => pure (add step)
                      update LSt { instances $= putSpec key (SpecResolved info), actionFlows := flows }
                      case need of
                        Signature => do
                          update Bds (SortedMap.insert fg.bodyGraph.fnId fg)
                          ok info
                        RootBody => ok fg
      lowerDef _ _ key _ (ForeignDef _ _) = rejectSpec key (refuse RefForeign fc ("foreign declaration " ++ show fullN ++ " is forbidden")
                              "foreign C/Scheme declarations are not supported; use pure Idris or supported runtime primitives")
      lowerDef _ _ key _ (ExternDef _) = rejectSpec key (refuse RefForeign fc ("extern declaration " ++ show fullN ++ " is forbidden")
                              "external host declarations are not supported")
      lowerDef _ _ key _ (Hole {}) = rejectSpec key (refuse RefElaboration fc ("unsolved hole " ++ show fullN)
                              "fill all program holes before compilation")
      lowerDef _ _ key _ _ = rejectSpec key (refuse RefUnsupported fc ("cannot compile non-function definition " ++ show fullN)
                              "ensure called definitions have executable pattern-matching bodies")

  lowerPolySite : (world : CheckedWorld) -> Ref Bds (SortedMap FnId BuiltBody) ->
                  ApplyKey -> PolyApplySite -> List PolyMember -> LowerM {world} ()
  lowerPolySite world bds key site mems =
    let info = site.function
        polySid = site.paPolySid
        paArg = site.paArgument
        paFc = site.paFc
    in case initFnBuilder info of
      (polyUid :: rtUids, b0) => do
        stLoc <- get LSt
        let paLoc = crashLoc stLoc paFc
        bindL (pure (emitTag paLoc polyUid b0)) $ \(tagUid, b1) => do
          st0 <- get LSt
          put LSt ({ polySites $= insert key ({ paState := SiteBuiltAt (length mems) info } site) } st0)
          bindL (buildArms info polySid paArg polyUid rtUids mems b1) $ \(arms, b2) =>
            bindL (pure (finishSubE (CrashAt CrashPremiseFalse paLoc, enterArm b2))) $ \(defArm, b3) =>
            bindL (pure (finishRootE (BranchOn tagUid arms defArm, b3))) $ \fg => do
              update Bds (SortedMap.insert fg.bodyGraph.fnId fg)
              ok ()
      _ => failE (ErrInternal info.mangledName Misfit)
    where
      invokeArg : {0 ws : Scope} -> PolyMember -> FnInfo -> FnBuilder ->
                  LocalEnv ws -> Term ws ->
                  Either ClosedTerm (Ty, OwnershipMode) -> List UOpId ->
                  Core (Either FrontErr RegionEnd)
      invokeArg m info ba1 capEnv bodyTm (Left arg) [] =
        Front.Lower.Tail.lowerTail (cbs world bds) m.pmFc capEnv (App m.pmFc bodyTm (weakenClosed capEnv arg)) (TargetReturn info.retTy) ba1
      invokeArg m info ba1 capEnv bodyTm (Right (ty, _)) [u] =
        Front.Lower.Tail.lowerTail (cbs world bds) m.pmFc (LCons {x = MN (known Kx) 0} (VRuntime u ty) capEnv)
          (App m.pmFc (weaken bodyTm) (Local m.pmFc Nothing 0 First)) (TargetReturn info.retTy) ba1
      invokeArg m _ _ _ _ _ _ =
        failE (refuse RefType m.pmFc "polymorphic call does not match its specialized signature"
                 "supply one operand for a runtime parameter")

      buildArms : FnInfo -> Nat -> Either ClosedTerm (Ty, OwnershipMode) ->
                  UOpId -> List UOpId -> List PolyMember -> FnBuilder ->
                  Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      buildArms _ _ _ _ _ [] b = ok ([], b)
      buildArms info polySid paArg pUid rtUids (m :: ms) b =
        if m.pmCtor.ctorSum /= polySid || m.pmCtor.isImpossible
          then failE (ErrInternal info.mangledName Misfit)
          else bindL (pure (emitFields (fcToLoc m.pmFc) m.pmCtor pUid (enterArm b))) $ \(capVals, ba1) =>
            peelCapLams LNil m.pmCapTm capVals [] $ \capEnv, bodyTm, remArgs =>
              case remArgs of
                [] =>
                  bindL (invokeArg m info ba1 capEnv bodyTm paArg rtUids) $ \armEnd =>
                  bindL (pure (finishSubE armEnd)) $ \(armR, ba3) =>
                  bindL (buildArms info polySid paArg pUid rtUids ms ba3) $ \(rest, bFin) =>
                    ok ((cast m.pmCtor.ctorId, armR) :: rest, bFin)
                _ => failE (ErrInternal info.mangledName Misfit)

  sealAllPolySums : {0 world : CheckedWorld} -> {auto ls : Ref LSt (LowerState world)} -> Core ()
  sealAllPolySums = do
    st <- get LSt
    let sealedReg = foldl (\r, sid => fromMaybe r (sealPolySum r (cast sid))) st.sumReg (IntMap.keys st.polySitesBySid)
        sealedSites = map (\s => { paState := SiteSealed s.function } s) st.polySites
    put LSt ({ sumReg := sealedReg, polySites := sealedSites } st)

  lowerPendingPolySites : (world : CheckedWorld) -> Ref Bds (SortedMap FnId BuiltBody) -> LowerM {world} ()
  lowerPendingPolySites world bds = do
    st <- get LSt
    case popPolyKey (st.pendingPolyQueue, st.pendingPolySet) of
      Nothing => sealAllPolySums >> ok ()
      Just (key, (q', s')) => do
        put LSt ({ pendingPolyQueue := q', pendingPolySet := s' } st)
        recorded <- get Bds
        case SortedMap.lookup key st.polySites of
          Nothing => lowerPendingPolySites world bds
          Just site =>
            let (cnt, mems) = polyMemberList site.paPolySid st.polyMems
                alreadyBuilt = case (site.paState, lookup site.function.fnId recorded) of
                  (SiteBuiltAt d _, Just _) => d == cnt
                  (SiteSealed _, Just _)    => True
                  _                         => False
            in if alreadyBuilt
                 then lowerPendingPolySites world bds
                 else do
                   update LSt { polySites $= insert key ({ paState := SiteBuiltAt cnt site.function } site) }
                   bindL (lowerPolySite world bds key site mems) $ \() =>
                     lowerPendingPolySites world bds

export
issueProviders : {auto c : Ref Ctxt Defs} ->
                 (inputs : BuildInputs) -> (world : CheckedWorld) ->
                 Core (Either FrontErr (Providers KnownFn world inputs.leaves))
issueProviders inputs world = do
  defs <- get Ctxt
  let userMods = worldRoot world :: map Builtin.fst (worldLocalSources world)
      hooks = foldlNames (\acc, n, _ => maybe acc (\k => (n, k, hookPolicy k) :: acc) (classifyKnownFn n)) [] defs.gamma.resolvedAs
      rustLeaves = concatMap (.leaves) inputs.imports
  sealProviders normaliseHead world inputs.leaves rustLeaves userMods hooks

-- Resolve every export, but do not allocate the path to its worker.
findBody : (ws : List BuiltBody) -> (info : FnInfo) -> Maybe (Proven (Any (\w => bodyInfo w = info) ws))
findBody [] _ = Nothing
findBody (w :: ws) info = case decEqFnInfo (bodyInfo w) info of
  Yes eq => Just (Because (Here eq))
  No _   => do Because later <- findBody ws info
               pure (Because (There later))

findAttached : {0 image : ImageKind} -> (ws : List BuiltBody) -> (plan : Adapters image) -> Maybe (Proven (attached ws plan))
findAttached _ RunAction = Just (Because ())
findAttached ws (Operations _ more) = go more
  where
    go : (ops : List (FnInfo, List ClosHandle, Ty)) -> Maybe (Proven (All (\op => Any (\w => bodyInfo w = fst op) ws) ops))
    go [] = Just (Because [])
    go ((info, _, _) :: rest) = do
      Because here <- findBody ws info
      Because later <- go rest
      pure (Because (here :: later))

||| Only executable programs acquire the zero-argument IO wrapper. A library
||| keeps the concrete parameters and return of its checked operation.
public export
data Entry : (0 w : CheckedWorld) -> Type where
  Program : Entry w
  Library : Contract w -> Entry w

-- A suspended memo owns its environment until it owns its result.
-- Both states are possible at a store, even when the result is scalar.
record Captures where
  constructor MkCaptures
  held : SortedMap Ty (SortedSet Ty)
  -- A constructor loses its closure edges only if every occurrence stores
  -- literal, empty environments. A parameter or a projection loses that
  -- evidence, even if another allocation stores a lambda of the same type.
  closed : Maybe (SortedMap (Nat, Nat) Bool)

closureField : Ty -> Bool
closureField (TClosure _) = True
closureField _ = False

-- Only scalar values and the runtime's leaf objects cannot supply new
-- functional data. Unknown external products open the constructor set.
leafResult : Ty -> Bool
leafResult TBig = True
leafResult TStr = True
leafResult TBuilder = True
leafResult TBuffer = True
leafResult t = not (isManagedTy t)

||| Reject any reference cycle crossing a mutable cell (`IORef` / `IOArray`).
checkMutableCycles : {0 w : CheckedWorld} -> Entry w -> FC -> IntMap SumInfo -> List FnGraph -> Either FrontErr ()
checkMutableCycles entry fc sumInfos fns = do
  let origin = case entry of Program => Just SortedMap.empty; Library {} => Nothing
  caps <- foldlM collectFn (MkCaptures empty origin) fns
  -- No type is a part of itself, so every cycle passes a sum or an environment.
  let starts = map (TSum . (.sumId)) (values sumInfos) ++ SortedMap.keys caps.held
  () <$ foldlM (visit caps) (Seen.empty, Seen.empty) starts
  where
    hold : Ty -> List Ty -> Captures -> Captures
    hold owner tys acc =
      let known = fromMaybe Seen.empty (SortedMap.lookup owner acc.held)
      in { held $= SortedMap.insert owner (foldl (flip Seen.insert) known tys) } acc

    collectFn : Captures -> FnGraph -> Either FrontErr Captures
    collectFn acc fg = case filter hasEnv fg.nodes of
      [] => Right acc
      envs =>
        let tys = foldDefinitions (\m, u, t => SortedMap.insert u t m) SortedMap.empty fg
            closed = foldl recordLambda Seen.empty envs
        in foldlM (collect tys closed) acc envs
      where
        recordLambda : SortedSet UOpId -> UOpNode -> SortedSet UOpId
        recordLambda us nd = case nd.instr of
          InstLambda {} => if isNil nd.src then Seen.insert nd.nodeId us else us
          _ => us

        hasEnv : UOpNode -> Bool
        hasEnv nd = case nd.instr of
          InstLambda {} => True
          InstMemoDelay {} => True
          InstCon sid _ _ => isJust acc.closed && maybe False (any (any closureField . (.fieldTys)) . (.ctors)) (lookup (cast sid) sumInfos)
          InstExtCall {} => not (leafResult nd.ty)
          InstReuse {} => True
          _ => False

        collect : SortedMap UOpId Ty -> SortedSet UOpId -> Captures -> UOpNode -> Either FrontErr Captures
        collect tys closed acc nd = do
          Just fields <- pure (traverse (\u => SortedMap.lookup u tys) nd.src)
            | Nothing => Left (ErrInternal fg.fnName Misfit)
          case (nd.instr, nd.ty) of
            (InstCon s k FreshCell, TSum _) =>
              let direct = all (\(u,t) => not (closureField t) || Seen.contains u closed) (zip nd.src fields)
                  add = \m => SortedMap.insert (s,k) (direct && SortedMap.lookup (s,k) m /= Just False) m
              in Right ({ closed $= map add } acc)
            (InstExtCall {}, _) => Right ({ closed := Nothing } acc)
            (InstReuse {}, _) => Right ({ closed := Nothing } acc)
            (InstLambda cid _, TClosure sig) =>
              if cid /= sig then Left (ErrInternal fg.fnName Misfit)
              else Right (hold nd.ty fields acc)
            (InstMemoDelay _ _, TMemo _) => Right (hold nd.ty fields acc)
            _ => Left (ErrInternal fg.fnName Misfit)

    parts : Ty -> List Ty
    parts (TIORef e) = [e]
    parts (TIOArray e) = [e]
    parts (TArray _ e) = [e]
    parts (TLArray _ e) = [e]
    parts (TVec _ e) = [e]
    parts (TMemo e) = [e]
    parts (TProd fields) = fields
    parts _ = []

    isCell : Ty -> Bool
    isCell (TIORef _) = True
    isCell (TIOArray _) = True
    isCell _ = False

    kept : Captures -> CtorInfo -> List Ty
    kept cc ci = case cc.closed >>= SortedMap.lookup (ci.ctorSum, ci.ctorId) of
      Just True => filter (not . closureField) ci.fieldTys
      _ => ci.fieldTys

    tyChildren : Captures -> Ty -> List Ty
    tyChildren cc (TSum sid) = maybe [] (concatMap (kept cc) . (.ctors)) (lookup (cast sid) sumInfos)
    tyChildren cc t = parts t ++ maybe [] Prelude.toList (SortedMap.lookup t cc.held)

    findPath : Captures -> Ty -> SortedSet Ty -> Ty -> List Ty -> Either (SortedSet Ty) (List Ty)
    findPath cc target vis here path = go (tyChildren cc here) vis
      where
        go : List Ty -> SortedSet Ty -> Either (SortedSet Ty) (List Ty)
        go [] seen = Left seen
        go (c :: cs) seen =
          if c == target then Right (reverse (c :: here :: path))
          else if Seen.contains c seen then go cs seen
          else case findPath cc target (Seen.insert c seen) c (here :: path) of
            Left visited => go cs visited
            Right cyclePath => Right cyclePath

    describe : Ty -> String
    describe t@(TSum sid) = case lookup (cast sid) sumInfos of
      Just si => show si.tyName ++ " (" ++ show t ++ ")"
      Nothing => show t
    describe t = show t

    -- A cell is searched after the types below it, so what an earlier search
    -- left clear reaches no later cell that is on a cycle: each is searched once.
    visit : Captures -> (SortedSet Ty, SortedSet Ty) -> Ty -> Either FrontErr (SortedSet Ty, SortedSet Ty)
    visit cc (seen, clear) t =
      if Seen.contains t seen then Right (seen, clear) else do
        (seen, clear) <- foldlM (visit cc) (Seen.insert t seen, clear) (tyChildren cc t)
        if not (isCell t) then Right (seen, clear) else
          case findPath cc t (Seen.insert t clear) t [] of
            Left clear => Right (seen, clear)
            Right path => Left (refuse RefCycle fc
              ("reference cycle through mutable cell involving " ++ joinBy " -> " (map describe path))
              "break the mutable reference cycle so counted memory can reclaim all cells")

-- A definition may bind fewer arguments on its left side than its
-- signature declares. Apply the remaining argument groups inside the
-- wrapper so no closure ever crosses the wire.
resultGroups : {0 world : CheckedWorld} -> FC -> Ty -> LowerM {world} (List ClosHandle, Ty)
resultGroups fc (TClosure cid) =
  bindL (requireClosHandle fc cid) $ \h =>
  bindL (resultGroups fc h.retTy) $ \(rest, ret) => ok (h :: rest, ret)
resultGroups _ ty = ok ([], ty)

entryImage : {0 w : CheckedWorld} -> Entry w -> ImageKind
entryImage Program = ProgramImage
entryImage (Library api) = LibraryImage (renderContract Release api)

adapters : (world : CheckedWorld) -> Ref Bds (SortedMap FnId BuiltBody) ->
           FC -> (entry : Entry world) -> BuiltBody -> LowerM {world} (Adapters (entryImage entry))
adapters _ _ _ Program _ = ok RunAction
adapters world bds fc (Library api) worker =
  let (_ ::: restOps) = rootDecls api
  in bindL (resultGroups fc (bodyInfo worker).retTy) $ \first =>
       map (map (Operations first)) (more restOps)
  where
    more : List (o : Operation world ** Declaration world (opDef o)) ->
           Core (Either FrontErr (List (FnInfo, List ClosHandle, Ty)))
    more [] = ok []
    more ((op ** owner) :: rest) =
      bindL (specialize world bds False (opDef op) owner Signature fc Nothing LNil []) $ \info =>
      bindL (resultGroups fc info.retTy) $ \args =>
        map (map ((info, args) ::)) (more rest)

export
lowerModule : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
              (inputs : BuildInputs) -> (world : CheckedWorld) ->
              (entry : Entry world) -> String ->
              Providers KnownFn world inputs.leaves -> Core (Either FrontErr (Translation inputs world))
lowerModule inputs world entry path providers = do
  let mainMod = worldRoot world
      doTrace = inputs.options.traceLower
  defs <- get Ctxt
  Just buf <- coreLift (newBuffer 8)
    | Nothing => failE (ErrInternal (show mainMod) (NoSpace 8))
  resolved <- case entry of
    Library api =>
      let (firstOp ** firstOwner) ::: _ = rootDecls api
      in pure (Just (opDef firstOp ** firstOwner))
    Program => do
      mainName <- pure (NS (miAsNamespace mainMod) (UN (Basic !(intern "main"))))
      resolveDeclaration world mainName
  case resolved of
    Nothing => failE (refuse RefUnsupported EmptyFC ("no entry point `main` found in module " ++ show mainMod)
                        "define `main : IO ()` in the main module")
    Just (mainDef ** owner) => do
      Yes localRoot <- pure (decEq (producerModule owner == worldRoot world) True)
        | No _ => failE (refuse RefUnsupported mainDef.location "entry belongs to a dependency" "define it in the root module")
      Right () <- traceCore "front.audit_source" "front" [] (bindL (auditSource world mainDef) $ \() => case entry of
        Library {} => ok ()
        Program => auditMain mainMod (declarationName owner) mainDef)
        | Left err => failE err
      let buildMods = map Builtin.fst (worldLocalSources world)
      bds <- newRef Bds (the (SortedMap FnId BuiltBody) SortedMap.empty)
      let addSupport : BuiltBody -> Core ()
          addSupport body = update Bds (SortedMap.insert body.bodyGraph.fnId body)
      ls <- newRef LSt (initialLowerState world buf (mainMod :: buildMods) doTrace inputs.leaves providers addSupport)
      bindL (traceCore "front.specialize" "front" [] $
             specialize world bds (executes (entryImage entry)) mainDef owner RootBody mainDef.location Nothing LNil []) $ \worker =>
        bindL (traceCore "front.adapters" "front" [] (adapters world bds mainDef.location entry worker)) $ \plan =>
        bindL (traceCore "front.poly_sites" "front" [] (lowerPendingPolySites world bds)) $ \() =>
        bindL (traceCore "front.audit_lowered" "front" [] (pure (auditAfterLowerWorld world mainDef))) $ \() =>
        traceCore "front.admit" "front" [] $ do
          stFin <- get LSt
          recorded <- get Bds
          let support = values recorded
          when doTrace $ coreLift (ignore $ fPutStrLn stderr ("[trace] lowered " ++ show stFin.nextFn.limit ++ " fns, " ++ show (registryNextSum stFin.sumReg) ++ " sums"))
          Right (wrappers, end) <- pure (wrap mainDef.location worker plan stFin.nextFn)
            | Left err => failE err
          Just signatures <- pure (closureSignatures stFin.closTable)
            | Nothing => failE (ErrInternal (head wrappers).bodyGraph.fnName Misfit)
          Just (Because _) <- pure (findAttached (worker :: support) plan)
            | Nothing => failE (ErrInternal path Misfit)
          let finSums = sumInfosMap stFin.sumReg
              allSums = map (\si => (si.sumId, map (.fieldTys) si.ctors)) (values finSums)
          let bodies = worker :: (support ++ forget wrappers)
              allFns = assembled bodies
          when doTrace $ coreLift (ignore $ fPutStrLn stderr "[trace] checking mutable cycles")
          case checkMutableCycles entry mainDef.location finSums allFns of
            Left err => failE err
            Right () =>
              pure (admitTranslation inputs.leaves world (execution inputs) (entryImage entry) path owner localRoot
                                        (MkUIRModule (map (\w => w.bodyGraph.fnId) wrappers) end allSums signatures allFns))
