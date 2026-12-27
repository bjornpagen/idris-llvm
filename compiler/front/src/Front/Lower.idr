-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Top-level function specialization, entry wrapper assembly, and whole-module
||| lowering into canonical `UOp.Arena.UIRModule`.
module Front.Lower

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Options
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Data.Buffer
import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet as Seen
import Data.String
import Front
import Front.Builder
import Front.Contract
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Case
import Front.Lower.CheckedRewrite
import Front.Lower.Env
import Front.Lower.Expr
import Front.Lower.FnSig
import Front.Lower.Refine
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Tail
import Front.Lower.Types
import Front.Prims.Types
import Idris.Snapshot
import Idris.Syntax
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import System.File
import UOp.Arena
import UOp.Contract
import UOp.Emit.Driver
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default covering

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

rejectSpec : SpecKey -> FrontErr -> LowerM FnInfo
rejectSpec key err = do
  update LSt { instances $= putSpec key (SpecRejected err) }
  failE err

-- The key contains closed, normalized data. Report the call before
-- substitution so the recursive change remains visible to the caller.
describeGrowth : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> {auto s : Ref Syn SyntaxInfo} ->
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
      start = "repeated specialization growth in " ++ show nm ++ ", slot " ++ show (S slot)
           ++ " grew from " ++ show oldSize ++ " to " ++ show newSize ++ " key nodes"
  let Just (param, arg) = specializationArg slot steps args | _ => pure start
  term <- case closeUnderEnv localName env arg of
    t@(Meta {}) => normaliseHead t
    t => toFullNames t
  pure (start ++ ". The call passes " ++ show param ++ " as " ++ show term ++ rankChange prev next)
  where
    rankChange : StaticArg -> StaticArg -> String
    rankChange (SAStatic x) (SAStatic y) = case (shapeRank x, shapeRank y) of
      (Just a, Just b) => ", growing it by " ++ show (minus b a) ++ " each round"
      _ => ""
    rankChange _ _ = ""

mutual
  rwHooks : Ref RW RewriteSession -> RewriteHooks
  rwHooks rw = MkRewriteHooks
    (\fc, fn, erasedSArgs => do
      Just params <- expandErasedStaticArgs fn erasedSArgs
        | Nothing => ok Nothing
      map Just <$> ensureFnMode rw False fc fn (Just params) LNil [])
    (\fc, cn, wantTy => case wantTy of
      TSum sid => do
        st <- get LSt
        case lookup (cast sid) st.sumInfos of
          Nothing => ok Nothing
          Just sinfo => bindL (resolveSumCtor fc sinfo cn) $ \case
            Just (ci, _, _) => ok (if ci.isImpossible then Nothing else Just ci)
            Nothing => ok Nothing
      _ => ok Nothing)

  cbs : Ref RW RewriteSession -> LowerCallbacks
  -- Partial applications evaluate their supplied arguments eagerly. Request
  -- the recursive callbacks only when a lowering operation actually runs.
  cbs rw = MkCallbacks (\fc, fn => ensureFnMode rw False fc fn . Just) (\fc, fn => ensureFnMode rw True fc fn . Just)
             (\fc, env, tm, ty, b => lowerExpr (cbs rw) fc env tm ty b)
             (\fc, env, tm, tgt, b => lowerTail (cbs rw) fc env tm tgt b)
             (\fc, env, tm, ty, b => lowerExecIO (cbs rw) fc env tm ty b)
             (\fc, env, fn, args, cid, b => lowerInlineIOValue (cbs rw) fc env fn args cid b)
             (\fc, fn, callArgs, sArgs, lenv, rtUids, expTy, b =>
                runSessionRewrite ExprPos rw (rwHooks rw) fc fn callArgs sArgs lenv rtUids expTy b)
             (\fc, fn, callArgs, sArgs, lenv, rtUids, expTy, b =>
                runSessionRewrite TailPos rw (rwHooks rw) fc fn callArgs sArgs lenv rtUids expTy b)
             (\u, fn, callArgs, sArgs, lenv, rtUids, retTy, b =>
                recordSessionCall rw u fn callArgs sArgs lenv rtUids retTy b)
             (\u, cn, args, lenv, rtUids, retTy, b =>
                recordSessionCon rw u cn args lenv rtUids retTy b)
             (\u, c, ty, b => recordSessionConst rw u c ty b)

  ensureFnMode : {0 vs : Scope} -> Ref RW RewriteSession -> Bool -> FC -> Name -> Maybe Params -> LocalEnv vs -> List (Term vs) -> LowerM FnInfo
  ensureFnMode rw execIO fc fullN params lenv args = do
    Just (gdef ** _) <- resolveDeclaration (!(get LSt)).world fullN
      | Nothing => failE (refuse RefUnsupported fc ("undefined function " ++ show fullN)
                            "ensure all referenced definitions are imported")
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
    case mHit of
      Just (SpecResolved info) => ok info
      Just (SpecPending info)  => ok info
      Just (SpecRejected err)  => failE err
      Nothing => pastWritten (bimap fst (map (map growthDepth) . (>>= head') . NameMap.lookup fullN)) fullN (\most => enterSpecialization most fullN inputs curStack) >>= \case
        Left (slot, prev, next) => do
          msg <- describeGrowth fullN (maybe [] (.steps) params) lenv args slot prev next
          rejectSpec key (refuse RefPolymorphism (fromMaybe fc origin.diagFc) msg
                            "keep recursive type arguments stable and pass changing state as runtime data")
        Right active => case gdef.definition of
          PMDef _ original source =>
            bindL (maybe (toFullNames gdef.type >>= \ty => entryClasses fc (length original) (begin ty)) (\p => map (map (, p.result)) (paramClasses fc p.steps)) params) $ \(ps, retTyTerm) =>
              bindL (projectBody fc original gdef.type source ps) $ \(pmArgs ** (fnTy, pClasses, body)) =>
              bindL (lowerTypeTerm fc retTyTerm) $ \rawRetTy =>
              bindL (case (execIO, rawRetTy) of
                       (True, TClosure cid) =>
                         bindL (requireClosHandle fc cid) $ \h =>
                           case h.closBinder of
                             RuntimeBinder TUnit Owned => ok (True, h.retTy)
                             _ => ok (False, rawRetTy)
                       _ => ok (False, rawRetTy)) $ \(isIOFn, retTy) =>
              if execIO && not isIOFn then ensureFnMode rw False fc fullN params lenv args else do
              let rtParams = runtimeParams pClasses
                  badFromEq = isFromEqEscape fullN
                              && case rtParams of ((t0, _) :: _) => not (isPrimEqTy t0); [] => False
              if badFromEq
                then rejectSpec key (refuse RefEscapeHatch (fromMaybe fc origin.diagFc)
                       "Decidable.Equality.FromEq reaches Builtin.believe_me on a non-primitive type"
                       "define DecEq by pattern matching instead of FromEq")
                else do
                  let current = functionScope fullN gdef origin fnTy (length pmArgs)
                  (info, saved, key) <- do
                    st1 <- get LSt
                    let (key, seen) = sharedKey key st1.operandMap
                    info <- newFn ("idr_" ++ mangleIdent (show fullN) ++ (if isIOFn then "__io" else "")) rtParams retTy
                    when (st1.traceLower && mod (cast {to = Int} info.fnId.ordinal) 1000 == 0) $
                      coreLift (ignore $ fPutStrLn stderr ("[trace] fn#" ++ show info.fnId ++ " sums=" ++ show st1.nextSum ++ " " ++ show fullN))
                    update LSt { operandMap := seen, instances $= putSpec key (SpecPending info)
                               , specStack := active, activeFn := current }
                    pure (info, st1.activeFn, key)
                  let (paramUids, b0) = initFnBuilder info
                      bodyFc = if gdef.location == EmptyFC then fc else gdef.location
                      bodyTgt = if isIOFn then TargetIOReturn retTy else TargetReturn retTy
                  res <- bindL (bindPmArgs bodyFc pmArgs pClasses paramUids) $ \env =>
                    walkProjected body (\leaf, tree =>
                      lowerTree (cbs rw) bodyFc leaf env tree bodyTgt b0)
                  st2 <- get LSt
                  put LSt ({ specStack := curStack, activeFn := saved } st2)
                  case res of
                    Left err => do
                      when st2.traceLower $
                        coreLift (ignore $ fPutStrLn stderr ("[trace] while lowering " ++ info.mangledName ++
                          " parameters=" ++ show pmArgs ++ " runtime=" ++ show rtParams ++ " at " ++ show fc))
                      rejectSpec key err
                    Right term@(_, builder) => do
                      case finishRootE term of
                        Left err => rejectSpec key err
                        Right fg  => do
                          st3 <- get LSt
                          let keep = st3.actionFlows
                              add = \step => SortedMap.insert info.fnId step keep
                          flows <- case inspectAction keep st3.closTable fg of
                                     Nothing => pure keep
                                     Just RunThen => pure (if !(sequenceInputs gdef.type ps) then add RunThen else keep)
                                     Just step => pure (add step)
                          update LSt (installBody builder fg .
                            { instances $= putSpec key (SpecResolved info), actionFlows := flows })
                          ok info
          ForeignDef _ _ => rejectSpec key (refuse RefForeign fc ("foreign declaration " ++ show fullN ++ " is forbidden")
                              "foreign C/Scheme declarations are not supported; use pure Idris or supported runtime primitives")
          ExternDef _    => rejectSpec key (refuse RefForeign fc ("extern declaration " ++ show fullN ++ " is forbidden")
                              "external host declarations are not supported")
          Hole {}        => rejectSpec key (refuse RefElaboration fc ("unsolved hole " ++ show fullN)
                              "fill all program holes before compilation")
          _              => rejectSpec key (refuse RefUnsupported fc ("cannot compile non-function definition " ++ show fullN)
                              "ensure called definitions have executable pattern-matching bodies")

  lowerPolySite : Ref RW RewriteSession -> ApplyKey -> PolyApplySite -> List PolyMember -> LowerM ()
  lowerPolySite rw key site mems = do
    let info = site.function
    let (polyUid :: rtUids, b0) = initFnBuilder info
      | _ => failE (ErrInternal info.mangledName Misfit)
    Right (tagUid, b1) <- pure (emitTag (fcToLoc site.paFc) polyUid b0) | Left err => failE err
    st0 <- get LSt
    put LSt ({ polySites $= insert key ({ paDoneCnt := length mems } site) } st0)
    bindL (buildArms polyUid rtUids mems b1) $ \(arms, b2) =>
      bindL (finishSubRegionM (CrashAt CrashPremiseFalse (fcToLoc site.paFc), enterArm b2)) $ \(defArm, b3) =>
      bindL (finishRootM (BranchOn tagUid arms defArm, b3)) $ \fg => do
        update LSt (installBody b3 fg)
        ok ()
    where
      buildArms : UOpId -> List UOpId -> List PolyMember -> FnBuilder ->
                  Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      buildArms _ _ [] b = ok ([], b)
      buildArms pUid rtUids (m :: ms) b =
        bindL (pure (emitFields (fcToLoc m.pmFc) m.pmCtor pUid (enterArm b))) $ \(capVals, ba1) =>
        peelCapLams LNil m.pmCapTm capVals [] $ \capEnv, bodyTm, _ =>
          let target = TargetReturn site.function.retTy
              invoke = case (site.paArgument, rtUids) of
                (Left arg, []) =>
                  lowerTail (cbs rw) m.pmFc capEnv (App m.pmFc bodyTm (weakenClosed capEnv arg)) target ba1
                (Right ty, [u]) =>
                  let nm = MN (known Kx) 0
                      env = LCons {x = nm} (VRuntime u ty) capEnv
                  in lowerTail (cbs rw) m.pmFc env (App m.pmFc (weaken bodyTm) (Local m.pmFc Nothing 0 First)) target ba1
                _ => failE (refuse RefType m.pmFc "polymorphic call does not match its specialized signature"
                              "supply one operand for a runtime parameter")
          in bindL invoke $ \term =>
            bindL (finishSubRegionM term) $ \(armR, ba3) =>
            bindL (buildArms pUid rtUids ms ba3) $ \(rest, bFin) => ok ((cast m.pmCtor.ctorId, armR) :: rest, bFin)

  lowerPendingPolySites : Ref RW RewriteSession -> LowerM ()
  lowerPendingPolySites rw = do
    st <- get LSt
    let pending = filter (\(k, s) =>
          let cnt = length (fromMaybe [] (lookup (cast s.paPolySid) st.polyMems))
          in s.paDoneCnt /= cnt || isNothing (lookup s.function.fnId st.fnGraphs)) (SortedMap.toList st.polySites)
    case pending of
      [] => ok ()
      ((k, s) :: _) =>
        let mems = fromMaybe [] (lookup (cast s.paPolySid) st.polyMems) in
        bindL (lowerPolySite rw k s mems) $ \() => lowerPendingPolySites rw

-- The audit admits only a main of type IO t, so this call runs the action.
-- Its result is dropped, even if it is another action.
buildEntryWrapper : FC -> FnInfo -> LowerM FnGraph
buildEntryWrapper fc mainInfo = do
  self <- newFn "" [] TUnit
  let (_, b0) = initFnBuilder ({ mangledName := "idris_main" } self)
  Right (mUid, b1) <- pure (emitCall (fcToLoc fc) mainInfo [] b0) | Left err => failE err
  case mainInfo.retTy of
    TUnit => finishRootM (YieldValue mUid, b1)
    _ => let (uUnit, b2) = emitConst CUnit b1 in finishRootM (YieldValue uUnit, b2)

||| Only executable programs acquire the zero-argument IO wrapper. A library
||| keeps the concrete parameters and return of its checked operation.
public export
data Entry = Program | Library Contract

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
checkMutableCycles : Entry -> FC -> IntMap SumInfo -> List FnGraph -> Either FrontErr ()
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

-- The fallback namespace Main can also belong to a dependency.
findMain : CheckedWorld -> List Name -> Core (Maybe (Name, GlobalDef))
findMain _ [] = pure Nothing
findMain w (cand :: rest) = do
  Just (gd ** owner) <- resolveDeclaration w cand | Nothing => findMain w rest
  if producerModule owner == worldRoot w then pure (Just (cand, gd)) else findMain w rest

-- A definition may bind fewer arguments on its left side than its
-- signature declares. Apply the remaining argument groups inside the
-- wrapper so no closure ever crosses the wire.
resultGroups : FC -> Ty -> LowerM (List ClosHandle, Ty)
resultGroups fc (TClosure cid) =
  bindL (requireClosHandle fc cid) $ \h =>
  bindL (resultGroups fc h.retTy) $ \(rest, ret) => ok (h :: rest, ret)
resultGroups _ ty = ok ([], ty)

finishExport : FC -> List ClosHandle -> UOpId -> List UOpId -> FnBuilder -> LowerM FnGraph
finishExport _ [] value [] b = finishRootM (YieldValue value, b)
finishExport _ [] _ _ b = failE (ErrInternal (builderFnName b) Misfit)
finishExport fc (h :: rest) value args b =
  let (xs, more) = splitAt (length h.argParams) args in
  bindL (emitApplyHandleM fc h value xs b) $ \(next, b1) =>
  finishExport fc rest next more b1

exportWrapper : FC -> Nat -> FnInfo -> LowerM FnGraph
exportWrapper fc i info =
  bindL (resultGroups fc info.retTy) $ \(groups, ret) => do
    self <- newFn "" (map (\(t, _) => (t, Owned)) (info.paramTys ++ concatMap (.argParams) groups)) ret
    let (args, b0) = initFnBuilder ({ mangledName := libraryRoot i } self)
        (direct, trailing) = splitAt (length info.paramTys) args
    bindL (pure (emitCall (fcToLoc fc) info direct b0)) $ \(value, b1) =>
      finishExport fc groups value trailing b1

exportWrappers : FC -> Nat -> List FnInfo -> LowerM (List FnGraph)
exportWrappers _ _ [] = ok []
exportWrappers fc i (info :: infos) =
  bindL (exportWrapper fc i info) $ \first => map (map (first ::)) (exportWrappers fc (S i) infos)

otherExports : Ref RW RewriteSession -> FC -> List Name -> LowerM (List FnInfo)
otherExports _ _ [] = ok []
otherExports rw fc (name :: names) =
  bindL (ensureFnMode rw False fc name Nothing LNil []) $ \callee => map (map (callee ::)) (otherExports rw fc names)

-- The same relocation that numbered calls assigns each elision its home.
placements : (place : FnId -> Either WireError FnId) -> List CarrierOutcome ->
             Either WireError (Subset (List Discharge) (All (PlacedAt place)))
placements _ [] = Right (Element [] [])
placements place (u :: us) with (place (fst (carrierSite u))) proof located
  _ | Left err = Left err
  _ | Right home = do
    Element rest sites <- placements place us
    Right (Element (Forwarded (carrierSite u) home (carrierBytes u) :: rest) (located :: sites))

export
lowerModule : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
              (inputs : BuildInputs) -> Entry -> (world : CheckedWorld) -> String -> Core (Either FrontErr (Translation inputs world))
lowerModule inputs entry world path = do
  let mainMod = worldRoot world
      doTrace = inputs.options.traceLower
      intent = execution inputs
  defs <- get Ctxt
  Just buf <- coreLift (newBuffer 8)
    | Nothing => failE (ErrInternal (show mainMod) (NoSpace 8))
  foundMain <- case entry of
    Library api => findMain world [fst (head (roots api))]
    Program => do
      mainIdent <- intern "main"
      findMain world [NS (miAsNamespace mainMod) (UN (Basic mainIdent)), NS mainNS (UN (Basic mainIdent))]
  case foundMain of
    Nothing => failE (refuse RefUnsupported EmptyFC ("no entry point `main` found in module " ++ show mainMod)
                        "define `main : IO ()` in the main module")
    Just (mainName, mainDef) => do
      Right () <- auditSource mainMod mainDef | Left err => failE err
      Right execIO <- (case entry of
        Library {} => pure (Right False)
        Program => map (map (const True)) (auditMain mainMod mainName mainDef))
          | Left err => failE err
      let buildMods = mapMaybe (\l => map (const l.ident) l.localSource) defs.allImported
      ls <- newRef LSt (initialLowerState world buf (mainMod :: buildMods) doTrace inputs.leaves)
      Right rwRules <- resolveAndAdmitRules intent.rules
        | Left rej => failE (refuse RefUnsupported mainDef.location
                               ("checked rewrite rule rejected: " ++ show rej)
                               "fix or remove the invalid --rewrite-rule declaration")
      rw <- newRef RW (initRewriteSession (if intent.improve then rwRules else emptyRuleSet))
      bindL (ensureFnMode rw execIO mainDef.location mainName Nothing LNil []) $ \mainInfo =>
        bindL (otherExports rw mainDef.location (case entry of Program => []; Library api => map fst (tail (roots api)))) $ \others =>
        bindL (lowerPendingPolySites rw) $ \() => do
        when doTrace $ do
          stD <- get LSt
          coreLift (ignore $ fPutStrLn stderr ("[trace] lowered " ++ show stD.nextFn.size ++ " fns, " ++ show stD.nextSum ++ " sums"))
        Right () <- auditAfterLower mainMod mainDef | Left err => failE err
        -- The wrappers come last, so the names of the functions do not depend on them.
        let wrapFirst = case entry of Program => buildEntryWrapper; Library {} => \fc => exportWrapper fc 0
        bindL (wrapFirst mainDef.location mainInfo) $ \first => bindL (exportWrappers mainDef.location 1 others) $ \rest => do
          stFin <- get LSt
          Just signatures <- pure (closureSignatures stFin.closTable)
            | Nothing => failE (ErrInternal first.fnName Misfit)
          let allSums = map (\si => (si.sumId, map (.fieldTys) si.ctors)) (values stFin.sumInfos)
              allFns  = attribute (concat (values stFin.premiseSites)) (values stFin.fnGraphs ++ first :: rest)
              image = case entry of Program => ProgramImage; Library api => LibraryImage (renderContract Release api)
          when doTrace $ coreLift (ignore $ fPutStrLn stderr "[trace] checking mutable cycles")
          case checkMutableCycles entry mainDef.location stFin.sumInfos allFns of
            Left err => failE err
            Right () => pure (finishSource image stFin (MkUIRModule first.fnId stFin.nextFn allSums signatures allFns))
  where
    finishSource : ImageKind -> LowerState -> UIRModule -> Either FrontErr (Translation inputs world)
    finishSource image st raw with (numbered raw) proof numbering
      _ | Left err = Left (ErrInternal path (Misbuilt (show err)))
      _ | Right (m, place) with (checkLinked PhPreDefunc inputs.leaves m)
        _ | Left err = Left (ErrInternal path (Unadmitted (ErrAdmitVerify err)))
        _ | Right linked with (distinctLabels m.fns) proof labels
          _ | Left err = Left (ErrInternal path (Unadmitted err))
          _ | Right () with (imageEntry image m.entry id (find (\f => f.fnId == m.entry) m.fns)) proof opened
            _ | Left err = Left (ErrInternal path (Unadmitted err))
            _ | Right root = do
              Element uses sites <- mapFst (ErrInternal path . Misbuilt . show) (placements place (concat (values st.useSites)))
              Right (Element (Translated (execution inputs) image path (MkVerifiedModule m linked) (Interpreted (producerKeys world) uses)
                           (Issued world Refl raw place numbering labels root opened sites)) (Refl, Refl))
