-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked source workers consume the results sealed by the term and
||| case-tree lowerers before graph admission.
module Front.Worker

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Evaluation
import Core.FC
import Core.Env
import Core.Name
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Normalise
import Core.Options
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Core.TT.Stored
import Core.TT.Var
import Core.TT.Term.Subst
import Data.DPair
import Data.List
import Data.List.HasLength
import Data.List.Quantifiers
import Decidable.Equality
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import Front.Builder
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
import Libraries.Data.NatSet
import System.File
import UOp.Arena
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

workerEnv : (args : Scope) -> List LocalVal -> Maybe (LocalEnv args)
workerEnv args vals = map (\e => Builtin.replace {p = LocalEnv} (appendNilRightNeutral args) e)
                          (prependLocalsExact args vals LNil)

-- Single unified worker derivation tying declaration, `SpecializedRef`,
-- `TreeOf`, `ProjectedTree`, `ActionMode`, `bindFormals`,
-- `prependLocalsExact`, and `TreeBody` (binding `env`, `projTree`, `bodyTgt`,
-- live initial builder, and finished `BuiltBody`) to `b`.
export
data Specialized : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> Declaration w gd -> Bool -> BuiltBody -> Type where
  SpecializedWorker : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> {0 decl : Declaration w gd} ->
                      {0 b : BuiltBody} -> {0 execIO : Bool} -> {0 meta : PMDefInfo} ->
                      {0 rawRet : Ty} -> {0 original, pmArgs : Scope} -> {0 source : Body original} ->
                      {0 rawTree : CaseTree original} -> {0 projTree : CaseTree pmArgs} ->
                      {0 th : Thin pmArgs original} -> {0 bodyTgt : LowerTarget} ->
                      {0 binds : List ParamClass} -> {0 vals : List LocalVal} ->
                      {0 env : LocalEnv pmArgs} ->
                      (0 specRef : SpecializedRef w decl execIO binds (bodyInfo b)) ->
                      (0 pm : gd.definition = PMDef meta original source) ->
                      (0 raw : TreeOf source rawTree) ->
                      (0 proj : ProjectedTree th rawTree projTree) ->
                      (0 modeOk : ActionMode execIO rawRet bodyTgt) ->
                      (0 retMatch : targetTy bodyTgt = (bodyInfo b).retTy) ->
                      (0 paramMatch : runtimeParams binds = (bodyInfo b).paramTys) ->
                      (0 boundVals : bindFormals binds (Builtin.fst (initFnBuilder (bodyInfo b))) = Just vals) ->
                      (0 bound : Front.Worker.workerEnv pmArgs vals = Just env) ->
                      (0 lowered : TreeBody w env projTree bodyTgt (Builtin.snd (initFnBuilder (bodyInfo b))) b) ->
                      Specialized decl execIO b

export
data Accounted : (0 w : CheckedWorld) -> (b : BuiltBody) -> Type where
  Worker        : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> {0 execIO : Bool} -> {0 b : BuiltBody} ->
                  {0 decl : Declaration w gd} -> (0 source : Specialized decl execIO b) -> Accounted w b
  Support       : (0 source : SupportBody w b) -> Accounted w b
  DerivedHelper : {0 w : CheckedWorld} -> {0 b : BuiltBody} -> {0 end : RegionEnd} ->
                  (0 sealed : finishRoot end = Right b) -> Accounted w b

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
export
data Bds : Type where

public export
data Specialization : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
                      (0 owner : Declaration world gd) -> (0 execIO : Bool) -> Type -> Type where
  Signature : Specialization owner execIO FnInfo
  RootBody  : Specialization owner execIO (Subset BuiltBody (Specialized owner execIO))

export
0 workerReceipt : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> {0 decl : Declaration w gd} ->
                  (0 source : Specialized decl io b) -> Accounted w b
workerReceipt = Worker

export
0 supportReceipt : (0 source : SupportBody w b) -> Accounted w b
supportReceipt = Support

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

initial : (info : FnInfo) -> Subset (List UOpId, FnBuilder) (\p => initFnBuilder info = p)
initial info = Element (initFnBuilder info) Refl

-- The reservation, lexical scope, projected definition and closed body
-- belong to this one worker. No second pass reconstructs its signature.
buildWorker : {0 world : CheckedWorld} -> {0 gd : GlobalDef} -> {0 io : Bool} ->
              {0 original : Scope} -> {0 source : Body original} -> {0 meta : PMDefInfo} ->
              {0 raw : Ty} -> (owner : Declaration world gd) ->
              (0 exact : gd.definition = PMDef meta original source) ->
              LowerCallbacks world -> FC -> (tgt : LowerTarget) -> (0 mode : ActionMode io raw tgt) ->
              (body : ProjectedBody source) -> ReservedWorker owner io body.pClasses (targetTy tgt) ->
              LowerM {world} (Subset BuiltBody (Specialized owner io))
buildWorker owner exact cb fc tgt mode (MkProjectedBody args th tree proj _ ps rawOk projOk) (Element info reserved) {c} {s} {ls} = do
  let Element init ready = initial info
  Just (Element vals valuesOk) <- pure (present (bindFormals ps (Builtin.fst init)))
    | Nothing => failE (refuse RefType fc "runtime arguments do not match the specialized parameters"
                          "check the number and types of captured arguments")
  Just (Element env bound) <- pure (present (workerEnv args vals))
    | Nothing => failE (refuse RefType fc "pattern arguments do not match the specialized signature"
                          "check the function's declared arity")
  bindL (runTree cb fc env proj tgt (Builtin.snd init)) $ \(Element fg lowered) =>
    case decEqFnInfo (bodyInfo fg) info of
      No _ => failE (ErrInternal info.mangledName Misfit)
      Yes infoEq => ok (Element fg
        (SpecializedWorker {binds = ps} {env} {vals} {b = fg} {bodyTgt = tgt}
          (rewrite infoEq in Builtin.fst reserved) exact rawOk projOk mode
          (rewrite infoEq in sym (Builtin.fst (Builtin.snd reserved)))
          (rewrite infoEq in sym (Builtin.snd (Builtin.snd reserved)))
          (rewrite infoEq in rewrite ready in valuesOk) bound
          (rewrite infoEq in rewrite ready in lowered)))

||| Emit a certified helper function for a non-tail `ifThenElse`, `either` or `maybe`
||| action, so it lowers by `OpSwitch` with no closure and one continuation.
buildBranch : {0 world : CheckedWorld} -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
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
            sealCall end = bindL (pure (finishRootProofE end)) $ \(Element body sealed) => do
              update Bds (SortedMap.insert (bodyGraph body).fnId (Element body (DerivedHelper sealed)))
              pure (emitCall (fcToLoc fc) fnInfo (u :: map fst captured) b1)
        in case shape of
          TaggedChoice _ left ci ty =>
            bindL (emitTwoCtorSwitch cb fc left ci ty sa sb scrutP hEnv (TargetIOReturn innerTy) hb0) $ \(Element (tagUid, r0, r1, bEnd) _) =>
              sealCall (BranchOn tagUid [(0, r0)] r1, bEnd)
          BooleanChoice =>
            bindL (lowerTailProof cb fc hEnv sa (TargetIOReturn innerTy) (enterArm hb0)) $ \(Element tEnd _) =>
            bindL (pure (finishSubProofB tEnd)) $ \(Element (tArm, hb1) _) =>
            bindL (lowerTailProof cb fc hEnv sb (TargetIOReturn innerTy) (enterArm hb1)) $ \(Element fEnd _) =>
            bindL (pure (finishSubProofB fEnd)) $ \(Element (fArm, hb2) _) =>
              sealCall (BranchOn scrutP [(1, tArm)] fArm, hb2)
    _ => failE (ErrInternal fnInfo.mangledName Misfit)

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
    (\fc, f => specialize world bds rw False f.callee f.origin Signature fc . Just)
    (\fc, f => specialize world bds rw True f.callee f.origin Signature fc . Just)
    (\fc, env, tm, ty, b => lowerExprProof (cbs world bds rw) fc env tm ty b)
    (\fc, env, tm, tgt, b => lowerTailProof (cbs world bds rw) fc env tm tgt b)
    (\fc, env, tm, ty, b => lowerExecIO (cbs world bds rw) fc env tm ty b)
    (\fc, env, u, shape, ty, a, b, start => buildBranch bds (cbs world bds rw) fc env u shape ty a b start)
    (\fc, env, fn, args, cid, b => lowerInlineIOValue (cbs world bds rw) fc env fn args cid b)
    (\m, fc, fn, callArgs, sArgs, lenv, rtUids, expTy, b =>
       runSessionRewrite m rw (rwHooks world bds rw) fc fn callArgs sArgs lenv rtUids expTy b)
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

  export
  specialize : {0 vs : Scope} -> (world : CheckedWorld) ->
               Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
               Ref RW RewriteSession -> (execIO : Bool) -> (gdef : GlobalDef) ->
               (owner : Declaration world gdef) -> Specialization owner execIO result ->
               FC -> Maybe Params -> LocalEnv vs -> List (Term vs) -> LowerM {world} result
  specialize world bds rw execIO gdef owner need fc params lenv args = do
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
        Right active => lowerDef active origin key curStack gdef.definition Refl
    where
      fullN : Name
      fullN = declarationName owner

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
    in case initFnBuilder info of
      (polyUid :: rtUids, b0) => do
        stLoc <- get LSt
        let paLoc = crashLoc stLoc paFc
        bindL (pure (emitTag paLoc polyUid b0)) $ \(tagUid, b1) => do
          st0 <- get LSt
          put LSt ({ polySites $= insert key ({ paState := SiteBuiltAt (length mems) info } site) } st0)
          bindL (buildArms info polySid paArg polyUid rtUids mems b1) $ \(arms, b2) =>
            bindL (pure (finishSubProofB (CrashAt CrashPremiseFalse paLoc, enterArm b2))) $ \(Element (defArm, b3) _) =>
            bindL (pure (finishRootProofE (BranchOn tagUid arms defArm, b3))) $ \(Element fg sealed) => do
              update Bds (SortedMap.insert (bodyGraph fg).fnId (Element fg (DerivedHelper sealed)))
              ok ()
      _ => failE (ErrInternal info.mangledName Misfit)
    where
      invokeArg : {0 ws : Scope} -> (m : PolyMember) -> (info : FnInfo) -> (ba1 : FnBuilder) ->
                  (capEnv : LocalEnv ws) -> (bodyTm : Term ws) ->
                  (paArg : Either ClosedTerm (Ty, OwnershipMode)) -> (rtUids : List UOpId) ->
                  Core (Either FrontErr RegionEnd)
      invokeArg m info ba1 capEnv bodyTm (Left arg) [] =
        map (map (\(Element end _) => end)) $
          lowerTailProof (cbs world bds rw) m.pmFc capEnv (App m.pmFc bodyTm (weakenClosed capEnv arg)) (TargetReturn info.retTy) ba1
      invokeArg m info ba1 capEnv bodyTm (Right (ty, _)) [u] =
        map (map (\(Element end _) => end)) $
          lowerTailProof (cbs world bds rw) m.pmFc (LCons {x = MN (known Kx) 0} (VRuntime u ty) capEnv)
            (App m.pmFc (weaken bodyTm) (Local m.pmFc Nothing 0 First)) (TargetReturn info.retTy) ba1
      invokeArg m _ _ _ _ _ _ =
        failE (refuse RefType m.pmFc "polymorphic call does not match its specialized signature"
                 "supply one operand for a runtime parameter")

      buildArms : (info : FnInfo) -> (polySid : Nat) -> (paArg : Either ClosedTerm (Ty, OwnershipMode)) ->
                  (pUid : UOpId) -> (rtUids : List UOpId) ->
                  (ms : List PolyMember) -> (b : FnBuilder) ->
                  Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      buildArms _ _ _ _ _ [] b = ok ([], b)
      buildArms info polySid paArg pUid rtUids (m :: ms) b =
        if m.pmCtor.ctorSum /= polySid || m.pmCtor.isImpossible
          then failE (ErrInternal info.mangledName Misfit)
          else bindL (pure (emitFields (fcToLoc m.pmFc) m.pmCtor pUid (enterArm b))) $ \(capVals, ba1) =>
            case peelCapLamsProof LNil m.pmCapTm capVals [] of
              Nothing => failE (refuse RefType m.pmFc "polymorphic capture template does not match captured values"
                                  "preserve the lambda binders of the captured closure")
              Just (MkPeeled _ capEnv bodyTm [] ** _) =>
                bindL (invokeArg m info ba1 capEnv bodyTm paArg rtUids) $ \armEnd =>
                bindL (pure (finishSubProofB armEnd)) $ \(Element (armR, ba3) _) =>
                bindL (buildArms info polySid paArg pUid rtUids ms ba3) $ \(rest, bFin) =>
                  ok ((cast m.pmCtor.ctorId, armR) :: rest, bFin)
              Just (_ ** _) => failE (ErrInternal info.mangledName Misfit)

  sealAllPolySums : {0 world : CheckedWorld} -> {auto ls : Ref LSt (LowerState world)} -> Core ()
  sealAllPolySums = do
    st <- get LSt
    let sealedReg = foldl (\r, sid => fromMaybe r (sealPolySum r (cast sid))) st.sumReg (IntMap.keys st.polySitesBySid)
        sealedSites = map (\s => { paState := SiteSealed s.function } s) st.polySites
    put LSt ({ sumReg := sealedReg, polySites := sealedSites } st)

  export
  lowerPendingPolySites : (world : CheckedWorld) -> Ref Bds (SortedMap FnId (Subset BuiltBody (Accounted world))) ->
                          Ref RW RewriteSession -> LowerM {world} ()
  lowerPendingPolySites world bds rw = do
    st <- get LSt
    case popPolyKey (st.pendingPolyQueue, st.pendingPolySet) of
      Nothing => sealAllPolySums >> ok ()
      Just (key, (q', s')) => do
        put LSt ({ pendingPolyQueue := q', pendingPolySet := s' } st)
        recorded <- get Bds
        case SortedMap.lookup key st.polySites of
          Nothing => lowerPendingPolySites world bds rw
          Just site =>
            let (cnt, mems) = polyMemberList site.paPolySid st.polyMems
                alreadyBuilt = case (site.paState, lookup site.function.fnId recorded) of
                  (SiteBuiltAt d _, Just _) => d == cnt
                  (SiteSealed _, Just _)    => True
                  _                         => False
            in if alreadyBuilt
                 then lowerPendingPolySites world bds rw
                 else do
                   update LSt { polySites $= insert key ({ paState := SiteBuiltAt cnt site.function } site) }
                   bindL (lowerPolySite world bds rw key site mems) $ \() =>
                     lowerPendingPolySites world bds rw
