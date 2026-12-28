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
import Core.TT.Stored
import Data.Buffer
import Data.DPair
import Data.List
import Data.List.HasLength
import Data.List.Quantifiers
import Decidable.Equality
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
import Front.Prims.Hooks
import Front.Prims.Types
import Idris.Snapshot
import Idris.Syntax
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import System.File
import UOp.Arena
import UOp.Emit.Driver
import UOp.Module
import UOp.Op
import UOp.Rust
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

rejectSpec : {0 world : CheckedWorld} -> SpecKey -> FrontErr -> LowerM {world} a
rejectSpec key err = do
  update LSt { instances $= putSpec key (SpecRejected err) }
  failE err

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

-- Recursive calls can use the reserved signature. The entry must finish
-- its own body and keeps it out of the replaceable dispatcher table.
data Bds : Type where

data Specialization : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
                      (0 owner : Declaration world gd) -> (0 execIO : Bool) -> Type -> Type where
  Signature : Specialization owner execIO FnInfo
  RootBody  : Specialization owner execIO (Subset BuiltBody (Specialized owner execIO))

export
issueProviders : {auto c : Ref Ctxt Defs} ->
                 (inputs : BuildInputs) -> (world : CheckedWorld) ->
                 Core (Either FrontErr (Providers KnownFn world inputs.leaves))
issueProviders inputs world = do
  defs <- get Ctxt
  let userMods = worldRoot world :: mapMaybe (\l => map (const l.ident) l.localSource) defs.allImported
      hooks = foldlNames (\acc, n, _ => maybe acc (\k => (n, k, hookPolicy k) :: acc) (classifyKnownFn n)) [] defs.gamma.resolvedAs
      rustLeaves = concatMap (.leaves) (maybe [] (.providers) inputs.bindings)
  sealProviders world inputs.leaves rustLeaves userMods hooks

findBody : (ws : List BuiltBody) -> (info : FnInfo) -> Maybe (Any (\w => bodyInfo w = info) ws)
findBody [] _ = Nothing
findBody (w :: ws) info = case decEqFnInfo (bodyInfo w) info of
  Yes eq => Just (Here eq)
  No _   => There <$> findBody ws info

findAttached : (ws : List BuiltBody) -> (plan : Adapters image) -> Maybe (attached ws plan)
findAttached _ RunAction = Just ()
findAttached ws (Operations _ more) = go more
  where
    go : (ops : List (FnInfo, List ClosHandle, Ty)) -> Maybe (All (\op => Any (\w => bodyInfo w = fst op) ws) ops)
    go [] = Just []
    go ((info, _, _) :: rest) = [| findBody ws info :: go rest |]

unzipAll : {0 p : a -> Type} -> (xs : List (Subset a p)) -> Subset (List a) (All p)
unzipAll [] = Element [] []
unzipAll (Element x px :: rest) = let Element ys pys = unzipAll rest in Element (x :: ys) (px :: pys)

-- A thunk worker runs only a registered, owned unit action. Ordinary
-- closures retain their normal worker and cannot acquire an IO receipt.
workerTarget : FC -> (io : Bool) -> (raw : Ty) ->
               LowerM (Maybe (Subset LowerTarget (ActionMode io raw)))
workerTarget _ False raw = ok (Just (Element (TargetReturn raw) ValueMode))
workerTarget fc True (TClosure cid) =
  bindL (requireClosHandle fc cid) $ \h =>
    case decEq h.closId cid of
      No _ => failE (ErrInternal (show fc) Misfit)
      Yes same => case decEqClosBinder h.closBinder (RuntimeBinder TUnit Owned) of
        No _ => ok Nothing
        Yes unit => ok (Just (Element (TargetIOReturn h.retTy)
          (replace {p = \i => ActionMode True (TClosure i) (TargetIOReturn h.retTy)} same (ExecIOMode h unit))))
workerTarget _ True _ = ok Nothing

present : (x : Maybe a) -> Maybe (Subset a (\v => x = Just v))
present Nothing = Nothing
present (Just v) = Just (Element v Refl)

-- The reservation, lexical scope, projected definition and closed body
-- belong to this one worker. No second pass reconstructs its signature.
buildWorker : {0 world : CheckedWorld} -> {0 gd : GlobalDef} -> {0 io : Bool} ->
              {0 original : Scope} -> {0 source : Body original} -> {0 meta : PMDefInfo} ->
              {0 raw : Ty} -> (owner : Declaration world gd) ->
              (0 exact : gd.definition = PMDef meta original source) ->
              LowerCallbacks world -> FC -> (tgt : LowerTarget) -> (0 mode : ActionMode io raw tgt) ->
              (body : ProjectedBody source) -> ReservedWorker owner io body.pClasses (targetTy tgt) ->
              LowerM {world} (Subset BuiltBody (Specialized owner io))
buildWorker owner exact cb fc tgt mode (MkProjectedBody args th tree proj _ ps rawOk projOk) (Element info reserved) = do
  let init = initFnBuilder info
  Just (Element vals valuesOk) <- pure (present (bindFormals ps (Builtin.fst init)))
    | Nothing => failE (refuse RefType fc "runtime arguments do not match the specialized parameters"
                          "check the number and types of captured arguments")
  Just (Element rawEnv bound) <- pure (present (prependLocalsExact args vals LNil))
    | Nothing => failE (refuse RefType fc "pattern arguments do not match the specialized signature"
                          "check the function's declared arity")
  let env = replace {p = LocalEnv} (appendNilRightNeutral args) rawEnv
  bindL (lowerProjected cb fc env proj tgt (Builtin.snd init)) $ \(Element end treeOk) =>
    bindL (finishRootProofM end) $ \(Element fg sealed) =>
      case decEqFnInfo (bodyInfo fg) info of
        No _ => failE (ErrInternal info.mangledName Misfit)
        Yes infoEq => ok (Element fg
          (SpecializedWorker {binds = ps} {rawEnv} {end} {vals} {b = fg} {bodyTgt = tgt}
            (rewrite infoEq in Builtin.fst reserved) exact rawOk projOk mode
            (rewrite infoEq in sym (Builtin.fst (Builtin.snd reserved)))
            (rewrite infoEq in sym (Builtin.snd (Builtin.snd reserved)))
            (rewrite infoEq in valuesOk) bound (rewrite infoEq in treeOk) sealed))

mutual
  rwHooks : (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
            Ref RW RewriteSession -> RewriteHooks world
  rwHooks world bds rw = MkRewriteHooks
    (\fc, fn, erasedSArgs => do
      Just params <- expandErasedStaticArgs fn erasedSArgs
        | Nothing => ok Nothing
      map Just <$> ensureFnMode world bds rw False fc fn (Just params) LNil [])
    (\fc, cn, wantTy => case wantTy of
      TSum sid => do
        st <- get LSt
        case lookupSumInfoReg sid st.sumReg of
          Nothing => ok Nothing
          Just sinfo => bindL (resolveSumCtor fc sinfo cn) $ \case
            Just (ci, _, _) => ok (if ci.isImpossible then Nothing else Just ci)
            Nothing => ok Nothing
      _ => ok Nothing)

  cbs : (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
        Ref RW RewriteSession -> LowerCallbacks world
  -- Partial applications evaluate their supplied arguments eagerly. Request
  -- the recursive callbacks only when a lowering operation actually runs.
  cbs world bds rw = MkCallbacks
    (\fc, f => ensureFnMode world bds rw False fc (declarationName f.origin) . Just)
    (\fc, f => ensureFnMode world bds rw True fc (declarationName f.origin) . Just)
    (\fc, env, tm, ty, b => lowerExpr (cbs world bds rw) fc env tm ty b)
    (\fc, env, tm, tgt, b => lowerTail (cbs world bds rw) fc env tm tgt b)
    (\fc, env, tm, ty, b => lowerExecIO (cbs world bds rw) fc env tm ty b)
    (\fc, env, fn, args, cid, b => lowerInlineIOValue (cbs world bds rw) fc env fn args cid b)
    (\fc, fn, callArgs, sArgs, lenv, rtUids, expTy, b =>
       runSessionRewrite ExprPos rw (rwHooks world bds rw) fc fn callArgs sArgs lenv rtUids expTy b)
    (\fc, fn, callArgs, sArgs, lenv, rtUids, expTy, b =>
       runSessionRewrite TailPos rw (rwHooks world bds rw) fc fn callArgs sArgs lenv rtUids expTy b)
    (\u, fn, callArgs, sArgs, lenv, rtUids, retTy, b =>
       recordSessionCall rw u fn callArgs sArgs lenv rtUids retTy b)
    (\u, cn, args, lenv, rtUids, retTy, b =>
       recordSessionCon rw u cn args lenv rtUids retTy b)
    (\u, c, ty, b => recordSessionConst rw u c ty b)

  ensureFnMode : {0 vs : Scope} -> (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
                 Ref RW RewriteSession -> Bool -> FC -> Name -> Maybe Params -> LocalEnv vs -> List (Term vs) -> LowerM {world} FnInfo
  ensureFnMode world bds rw execIO fc fullN params lenv args = do
    Just (gdef ** owner) <- resolveDeclaration world fullN
      | Nothing => failE (refuse RefUnsupported fc ("undefined function " ++ show fullN)
                            "ensure all referenced definitions are imported")
    specialize world bds rw execIO gdef owner Signature fc params lenv args

  specialize : {0 vs : Scope} -> (world : CheckedWorld) ->
               Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
               Ref RW RewriteSession -> (execIO : Bool) -> (gdef : GlobalDef) ->
               (owner : Declaration world gdef) -> Specialization owner execIO result ->
               FC -> Maybe Params -> LocalEnv vs -> List (Term vs) -> LowerM {world} result
  specialize world bds rw execIO gdef owner need fc params lenv args = do
    let fullN = declarationName owner
        staticArgs = maybe [] (mapMaybe (stepKey . snd) . (.steps)) params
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
        Right active => lowerDef active origin key curStack gdef.definition Refl
    where
      lowerDef : SpecStack -> CallOrigin -> SpecKey -> SpecStack -> (def : Def) -> (0 exactDef : gdef.definition = def) ->
                 Core (Either FrontErr result)
      lowerDef active origin key curStack (PMDef meta original source) exactDef =
            bindL (maybe (toFullNames gdef.type >>= \ty => entryClasses fc (length original) (begin ty)) (\p => map (map (, p.result)) (paramClasses fc p.steps)) params) $ \(ps, retTyTerm) =>
              bindL (projectBody fc original gdef.type source ps) $ \body =>
              bindL (lowerTypeTerm fc retTyTerm) $ \rawRetTy =>
              bindL (workerTarget fc execIO rawRetTy) $ \selection => do
              Just (Element tgt mode) <- pure selection
                | Nothing => case need of
                    RootBody => failE (ErrInternal (show (declarationName owner)) Misfit)
                    Signature => specialize world bds rw False gdef owner Signature fc params lenv args
              let fullN = declarationName owner
                  rtParams = runtimeParams body.pClasses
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
                  reserved <- reserveWorkerM owner execIO body.pClasses (targetTy tgt)
                  let info = reserved.fst
                  when (st1.traceLower && mod (cast {to = Int} info.fnId.ordinal) 1000 == 0) $
                    coreLift (ignore $ fPutStrLn stderr ("[trace] fn#" ++ show info.fnId ++ " sums=" ++ show (registryNextSum st1.sumReg) ++ " " ++ show fullN))
                  update LSt { operandMap := seen, instances $= putSpec key (SpecPending info)
                             , specStack := active, activeFn := current }
                  let bodyFc = if gdef.location == EmptyFC then fc else gdef.location
                  res <- buildWorker owner exactDef (cbs world bds rw) bodyFc tgt mode body reserved
                  st2 <- get LSt
                  put LSt ({ specStack := curStack, activeFn := st1.activeFn } st2)
                  case res of
                    Left err => do
                      when st2.traceLower $
                        coreLift (ignore $ fPutStrLn stderr ("[trace] while lowering " ++ info.mangledName ++
                          " parameters=" ++ show body.pmArgs ++ " runtime=" ++ show rtParams ++ " at " ++ show fc))
                      rejectSpec key err
                    Right (Element fg sourceOk) => do
                      let keep = st2.actionFlows
                          add = \step => SortedMap.insert info.fnId step keep
                      flows <- case inspectAction keep st2.closTable (bodyGraph fg) of
                                 Nothing => pure keep
                                 Just RunThen => pure (if !(sequenceInputs gdef.type ps) then add RunThen else keep)
                                 Just step => pure (add step)
                      update LSt { instances $= putSpec key (SpecResolved info), actionFlows := flows }
                      case need of
                        Signature => do
                          update Bds (SortedMap.insert (bodyGraph fg).fnId (Element fg (Worker sourceOk)))
                          ok info
                        RootBody => ok (Element fg sourceOk)
      lowerDef _ _ key _ (ForeignDef _ _) _ = rejectSpec key (refuse RefForeign fc ("foreign declaration " ++ show fullN ++ " is forbidden")
                              "foreign C/Scheme declarations are not supported; use pure Idris or supported runtime primitives")
      lowerDef _ _ key _ (ExternDef _) _ = rejectSpec key (refuse RefForeign fc ("extern declaration " ++ show fullN ++ " is forbidden")
                              "external host declarations are not supported")
      lowerDef _ _ key _ (Hole {}) _ = rejectSpec key (refuse RefElaboration fc ("unsolved hole " ++ show fullN)
                              "fill all program holes before compilation")
      lowerDef _ _ key _ _ _ = rejectSpec key (refuse RefUnsupported fc ("cannot compile non-function definition " ++ show fullN)
                              "ensure called definitions have executable pattern-matching bodies")

  lowerPolySite : (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
                  Ref RW RewriteSession -> ApplyKey -> PolyApplySite -> List PolyMember -> LowerM {world} ()
  lowerPolySite world bds rw key site mems =
    let info = site.function
        polySid = site.paPolySid
        paArg = site.paArgument
        paFc = site.paFc
    in case decEqParams info.paramTys (polyParamTys polySid paArg) of
      No _ => failE (ErrInternal info.mangledName Misfit)
      Yes paramOk => initPoly info polySid paArg paFc paramOk (initFnBuilder info) Refl
    where
      invokeArg : {0 ws : Scope} -> (m : PolyMember) -> (info : FnInfo) -> (b, ba1 : FnBuilder) ->
                  (capEnv : LocalEnv ws) -> (bodyTm : Term ws) ->
                  (0 sameFn : builderFnId ba1 = builderFnId b) ->
                  (paArg : Either ClosedTerm (Ty, OwnershipMode)) -> (rtUids : List UOpId) ->
                  Core (Either FrontErr (armEnd : RegionEnd ** PolyApplied world capEnv bodyTm info.retTy paArg rtUids (builderFnId b) ba1 armEnd))
      invokeArg m info b ba1 capEnv bodyTm sameFn (Left arg) [] =
        bindL ((cbs world bds rw).cbLowerTail m.pmFc capEnv (App m.pmFc bodyTm (weakenClosed capEnv arg)) (TargetReturn info.retTy) ba1) $ \(armEnd ** bodyOk) =>
          ok (armEnd ** PolyAppStatic bodyOk sameFn)
      invokeArg m info b ba1 capEnv bodyTm sameFn (Right (ty, _)) [u] =
        case checkTyEq ba1 u ty of
          Nothing => failE (refuse RefType m.pmFc "polymorphic argument operand does not match its declared type"
                              "supply one operand matching the specialized parameter type")
          Just argTy =>
            bindL ((cbs world bds rw).cbLowerTail m.pmFc (LCons {x = MN (known Kx) 0} (VRuntime u ty) capEnv)
                     (App m.pmFc (weaken bodyTm) (Local m.pmFc Nothing 0 First)) (TargetReturn info.retTy) ba1) $ \(armEnd ** bodyOk) =>
              ok (armEnd ** PolyAppRt bodyOk argTy sameFn)
      invokeArg m _ _ _ _ _ _ _ _ =
        failE (refuse RefType m.pmFc "polymorphic call does not match its specialized signature"
                 "supply one operand for a runtime parameter")

      buildArms : (info : FnInfo) -> (polySid : Nat) -> (paArg : Either ClosedTerm (Ty, OwnershipMode)) ->
                  (polyUid : UOpId) -> (rtUids : List UOpId) ->
                  (ms : List PolyMember) -> (b : FnBuilder) ->
                  Core (Either FrontErr (res : (List (Integer, RegionId), FnBuilder) **
                    ArmSpine (PolyArm world polySid paArg info.retTy polyUid rtUids) ms b (Builtin.snd res) (Builtin.fst res)))
      buildArms _ _ _ _ _ [] b = ok (([], b) ** ArmsNil)
      buildArms info polySid paArg pUid rtUids (m :: ms) b =
        case decEq m.pmCtor.ctorSum polySid of
          No _ => failE (ErrInternal info.mangledName Misfit)
          Yes inPoly => case decEq m.pmCtor.isImpossible False of
            No _ => failE (ErrInternal info.mangledName Misfit)
            Yes live => case emitFieldsInArm (fcToLoc m.pmFc) m.pmCtor pUid b of
              Left err => failE err
              Right (Element (capVals, ba1) armPrf) =>
                let 0 fieldsEq = fst armPrf
                    0 sameFn   = fst (snd armPrf)
                    0 sameRgn  = snd (snd armPrf)
                in case peelCapLamsProof LNil m.pmCapTm capVals [] of
                  Nothing => failE (refuse RefType m.pmFc "polymorphic capture template does not match captured values"
                                      "preserve the lambda binders of the captured closure")
                  Just (MkPeeled _ capEnv bodyTm [] ** peeled) =>
                    bindL (invokeArg m info b ba1 capEnv bodyTm sameFn paArg rtUids) $ \(armEnd ** applied) =>
                      case checkE (finishSubRegion armEnd) of
                        Left err => failE (ErrInternal (builderFnName (snd armEnd)) (Misbuilt (show err)))
                        Right (Element (armR, ba3) closed) =>
                          bindL (buildArms info polySid paArg pUid rtUids ms ba3) $ \((rest, bFin) ** restOk) =>
                            ok (((cast m.pmCtor.ctorId, armR) :: rest, bFin) **
                                  ArmsCons (PolyArmDerived inPoly live Refl fieldsEq peeled sameFn sameRgn applied closed) restOk)
                  Just (_ ** _) => failE (ErrInternal info.mangledName Misfit)

      initPoly : (info : FnInfo) -> (polySid : Nat) -> (paArg : Either ClosedTerm (Ty, OwnershipMode)) -> (paFc : FC) ->
                 (0 paramOk : info.paramTys = polyParamTys polySid paArg) ->
                 (init : (List UOpId, FnBuilder)) -> (0 initEq : initFnBuilder info = init) ->
                 Core (Either FrontErr ())
      initPoly info polySid paArg paFc paramOk (polyUid :: rtUids, b0) initEq =
        case checkE (emitTag (fcToLoc paFc) polyUid b0) of
          Left err => failE err
          Right (Element (tagUid, b1) tagged) => do
            st0 <- get LSt
            put LSt ({ polySites $= insert key ({ paDischarged := length mems, paBuilt := True } site) } st0)
            bindL (buildArms info polySid paArg polyUid rtUids mems b1) $ \((arms, b2) ** armsOk) =>
              case checkE (finishSubRegion (CrashAt CrashPremiseFalse (fcToLoc paFc), enterArm b2)) of
                Left err => failE (ErrInternal (builderFnName b2) (Misbuilt (show err)))
                Right (Element (defArm, b3) defOk) =>
                  bindL (finishRootProofM (BranchOn tagUid arms defArm, b3)) $ \(Element fg sealed) =>
                    case decEqFnInfo (bodyInfo fg) info of
                      No _ => failE (ErrInternal info.mangledName Misfit)
                      Yes infoEq => do
                        let 0 acc = Builtin.snd (sealPolyDispatch polySid paArg
                                                   (rewrite infoEq in paramOk) (rewrite infoEq in initEq)
                                                   tagged (rewrite infoEq in armsOk) defOk sealed)
                        stFin <- get LSt
                        stFin.installSupport fg acc
                        ok ()
      initPoly info _ _ _ _ _ _ = failE (ErrInternal info.mangledName Misfit)

  lowerPendingPolySites : (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
                          Ref RW RewriteSession -> LowerM {world} ()
  lowerPendingPolySites world bds rw = do
    st <- get LSt
    case popPolyKey (st.pendingPolyQueue, st.pendingPolySet) of
      Nothing => ok ()
      Just (key, (q', s')) => do
        put LSt ({ pendingPolyQueue := q', pendingPolySet := s', polyVisits $= S } st)
        recorded <- get Bds
        case SortedMap.lookup key st.polySites of
          Nothing => lowerPendingPolySites world bds rw
          Just site =>
            let (cnt, mems) = polyMemberList site.paPolySid st.polyMems
            in if site.paDischarged == cnt && site.paBuilt && isJust (lookup site.function.fnId recorded)
                 then lowerPendingPolySites world bds rw
                 else do
                   update LSt { polySites $= insert key ({ paDischarged := cnt, paBuilt := True } site) }
                   bindL (lowerPolySite world bds rw key site mems) $ \() =>
                     lowerPendingPolySites world bds rw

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

adapters : (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
           Ref RW RewriteSession -> FC -> (entry : Entry world) -> BuiltBody -> LowerM {world} (Adapters (entryImage entry))
adapters _ _ _ _ Program _ = ok RunAction
adapters world bds rw fc (Library api) worker =
  let (_ ::: restOps) = rootDecls api
  in bindL (resultGroups fc (bodyInfo worker).retTy) $ \first =>
       map (map (Operations first)) (more restOps)
  where
    more : List (o : Operation world ** Declaration world (opDef o)) ->
           LowerM {world} (List (FnInfo, List ClosHandle, Ty))
    more [] = ok []
    more ((op ** owner) :: rest) =
      bindL (specialize world bds rw False (opDef op) owner Signature fc Nothing LNil []) $ \info =>
      bindL (resultGroups fc info.retTy) $ \args =>
        map (map ((info, args) ::)) (more rest)

wrapped : (r : Either FrontErr a) -> Either FrontErr (Subset a (\out => r = Right out))
wrapped (Left err) = Left err
wrapped (Right out) = Right (Element out Refl)

export
lowerModule : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
              (inputs : BuildInputs) -> (world : CheckedWorld) ->
              (entry : Entry world) -> String ->
              Providers KnownFn world inputs.leaves -> Core (Either FrontErr (Translation inputs world))
lowerModule inputs world entry path providers = do
  let mainMod = worldRoot world
      doTrace = inputs.options.traceLower
      intent = execution inputs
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
      Yes localRoot <- pure (decEq (producerModule owner == mainMod) True)
        | No _ => failE (refuse RefUnsupported mainDef.location "entry belongs to a dependency" "define it in the root module")
      Right () <- auditSource mainMod mainDef | Left err => failE err
      Right () <- (case entry of Library {} => ok (); Program => auditMain mainMod (declarationName owner) mainDef)
        | Left err => failE err
      let buildMods = mapMaybe (\l => map (const l.ident) l.localSource) defs.allImported
          image = entryImage entry
      bds <- newRef Bds (the (SortedMap FnId (Subset BuiltBody (Accounted world))) SortedMap.empty)
      let addSupport : (b : BuiltBody) -> (0 acc : Accounted world b) -> Core ()
          addSupport body acc = update Bds (SortedMap.insert (bodyGraph body).fnId (Element body acc))
      ls <- newRef LSt (initialLowerState world buf (mainMod :: buildMods) doTrace inputs.leaves providers addSupport)
      Right rwRules <- resolveAndAdmitRules intent.rules
        | Left rej => failE (refuse RefUnsupported mainDef.location
                               ("checked rewrite rule rejected: " ++ show rej)
                               "fix or remove the invalid --rewrite-rule declaration")
      rw <- newRef RW (initRewriteSession (if intent.improve then rwRules else emptyRuleSet))
      bindL (specialize world bds rw (executes image) mainDef owner RootBody mainDef.location Nothing LNil []) $ \(Element worker source) =>
        bindL (adapters world bds rw mainDef.location entry worker) $ \plan =>
        bindL (lowerPendingPolySites world bds rw) $ \() => do
          Right () <- auditAfterLower mainMod mainDef | Left err => failE err
          stFin <- get LSt
          recorded <- get Bds
          let Element support workers = unzipAll (values recorded)
          when doTrace $ coreLift (ignore $ fPutStrLn stderr ("[trace] lowered " ++ show stFin.nextFn.size ++ " fns, " ++ show (registryNextSum stFin.sumReg) ++ " sums"))
          Right (Element (wrappers, end) made) <- pure (wrapped (wrap mainDef.location worker plan stFin.nextFn))
            | Left err => failE err
          Just signatures <- pure (closureSignatures stFin.closTable)
            | Nothing => failE (ErrInternal (bodyGraph (head wrappers)).fnName Misfit)
          Just targets <- pure (findAttached (worker :: support) plan)
            | Nothing => failE (ErrInternal path Misfit)
          let finSums = sumInfosMap stFin.sumReg
              allSums = map (\si => (si.sumId, map (.fieldTys) si.ctors)) (values finSums)
              bodies = worker :: (support ++ forget wrappers)
              allFns = assembled bodies
          when doTrace $ coreLift (ignore $ fPutStrLn stderr "[trace] checking mutable cycles")
          case checkMutableCycles entry mainDef.location finSums allFns of
            Left err => failE err
            Right () =>
              let raw = MkUIRModule (map (\w => (bodyGraph w).fnId) wrappers) end allSums signatures allFns
              in pure (admitTranslation inputs.leaves world intent image path owner localRoot
                                        worker source support (Worker source :: workers) plan targets
                                        stFin.nextFn wrappers bodies raw made Refl Refl Refl)
