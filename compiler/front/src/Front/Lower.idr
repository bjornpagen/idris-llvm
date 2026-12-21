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
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet as Seen
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Case
import Front.Lower.CheckedRewrite
import Front.Lower.Env
import Front.Lower.Expr
import Front.Lower.FnSig
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Tail
import Front.Lower.Types
import Front.Prims.Types
import Front.Representation.Sequence
import Idris.Syntax
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.StringMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import System.File
import UOp.Arena
import UOp.Contract
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types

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

record FnLookupRes where
  constructor MkFnLookupRes
  lOrigin : CallOrigin
  lKey    : SpecKey
  lHit    : Maybe SpecStatus
  lStack  : SpecStack

rejectSpec : SpecKey -> FrontErr -> LowerM FnInfo
rejectSpec key err = do
  st <- get LSt
  put LSt ({ instances $= putSpec key (SpecRejected err) } st)
  failE err

-- The key contains closed, normalized data. Report the call before
-- substitution so the recursive change remains visible to the caller.
describeGrowth : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> {auto s : Ref Syn SyntaxInfo} ->
                 Name -> ClosedTerm -> List StaticArg -> LocalEnv vs -> List (Term vs) ->
                 Nat -> StaticArg -> StaticArg -> Core String
describeGrowth nm ty sas env args slot prev next = do
  st <- get LSt
  let params = maybe [] names st.activeFn.curFnTy
      inner = minus (envSize env).size st.activeFn.curFnArity
      localName : Nat -> LocalVal -> ClosedTerm
      localName i _ =
        let name = if i < inner then Nothing else getAt (minus i inner) params
        in Ref EmptyFC Bound (fromMaybe (UN Underscore) name)
      start = "repeated specialization growth in " ++ show nm ++ ", slot " ++ show (S slot)
           ++ " grew from " ++ show (staticArgSize prev) ++ " to " ++ show (staticArgSize next) ++ " term nodes"
  Right (Just (param, arg)) <- specializationArg ty sas slot args | _ => pure start
  term <- case closeUnderEnv localName env arg of
    t@(Meta {}) => toResolvedNames t >>= normaliseTypeTerm
    t => toFullNames t
  pure (start ++ ". The call passes " ++ show param ++ " as " ++ show term ++ rankChange prev next)
  where
    names : Term vars -> List Name
    names (Bind _ x (Pi {}) sc) = x :: names sc
    names _ = []

    rankChange : StaticArg -> StaticArg -> String
    rankChange (SAStatic x) (SAStatic y) = case (shapeRank x, shapeRank y) of
      (Just a, Just b) => ", growing it by " ++ show (minus b a) ++ " each round"
      _ => ""
    rankChange _ _ = ""

-- An expanded dispatcher can reuse an old node number for a different
-- application. Publish the finished graph and replace its origins together.
installBody : FnInfo -> FnBuilder -> FnGraph -> LowerState -> LowerState
installBody info builder graph st =
  let key : Int = cast info.fnIdx
      recordSites : IntMap Sites -> IntMap Sites
      recordSites = case sitesFor builder of
        [] => IntMap.delete key
        sites => IntMap.insert key sites
   in { fnGraphs $= IntMap.insert key graph, premiseSites $= recordSites } st

mutual
  rwHooks : Ref RW RewriteSession -> RewriteHooks
  rwHooks rw = MkRewriteHooks
    (\fc, fn, erasedSArgs => do
      Just fullSArgs <- expandErasedStaticArgs fn erasedSArgs
        | Nothing => ok Nothing
      map Just <$> ensureFnMode rw False fc fn fullSArgs LNil [])
    (\_, cn, wantTy => case wantTy of
      TSum sid => do
        st <- get LSt
        case lookup (cast sid) st.sumInfos of
          Nothing => ok Nothing
          Just sinfo => case find (\ci => ci.ctorName == cn && not ci.isImpossible) sinfo.ctors of
            Just ci => ok (Just ci)
            Nothing => case !(lookupSequenceCtor cn) of
              Right (Just (rep, role)) =>
                let (cName, _, _) = sequenceCtorSpec rep role in
                ok (find (\ci => ci.ctorName == cName && not ci.isImpossible) sinfo.ctors)
              _ => ok Nothing
      _ => ok Nothing)

  cbs : Ref RW RewriteSession -> LowerCallbacks
  -- Partial applications evaluate their supplied arguments eagerly. Request
  -- the recursive callbacks only when a lowering operation actually runs.
  cbs rw = MkCallbacks (ensureFnMode rw False) (ensureFnMode rw True)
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

  ensureFnMode : {0 vs : Scope} -> Ref RW RewriteSession -> Bool -> FC -> Name -> List StaticArg -> LocalEnv vs -> List (Term vs) -> LowerM FnInfo
  ensureFnMode rw execIO fc fullN staticArgs lenv args = do
    defs <- get Ctxt
    Just gdef <- lookupCtxtExact fullN defs.gamma
      | Nothing => failE (refuse RefUnsupported fc ("undefined function " ++ show fullN)
                            "ensure all referenced definitions are imported")
    let inputs = map (\a => (a, operand a)) staticArgs
    MkFnLookupRes origin key mHit curStack <- do
      st <- get LSt
      let raw = sourceAt st fc gdef
          siteFc = do u <- raw.crashFc
                      guard (isCrashCapableLib fullN gdef)
                      pure u
          site = map (\u => let MkLoc file line col = fcToLoc u in (file, line, col)) siteFc
          effOrigin = { crashFc := siteFc } raw
          k = (fullN, execIO, site, map snd inputs)
      pure (MkFnLookupRes effOrigin k (lookupSpec k st.instances) st.specStack)
    case mHit of
      Just (SpecResolved info) => ok info
      Just (SpecPending info)  => ok info
      Just (SpecRejected err)  => failE err
      Nothing => case enterSpecialization fullN inputs curStack of
        Left (slot, prev, next) => do
          msg <- describeGrowth fullN gdef.type staticArgs lenv args slot prev next
          rejectSpec key (refuse RefPolymorphism (fromMaybe fc origin.diagFc) msg
                            "keep recursive type arguments stable and pass changing state as runtime data")
        Right active => case gdef.definition of
          PMDef _ original source =>
            bindL (classifyFnParams fc (length original) gdef.type staticArgs) $ \(ps, retTyTerm) =>
              bindL (projectBody fc original gdef.type source ps) $ \(pmArgs ** (fnTy, pClasses, body)) =>
              bindL (lowerTypeTerm fc retTyTerm) $ \rawRetTy =>
              bindL (case (execIO, rawRetTy) of
                       (True, TClosure cid) =>
                         bindL (requireClosHandle fc cid) $ \h =>
                           case h.closBinder of
                             RuntimeBinder TUnit Owned => ok (True, h.retTy)
                             _ => ok (False, rawRetTy)
                       _ => ok (False, rawRetTy)) $ \(isIOFn, retTy) =>
              if execIO && not isIOFn then ensureFnMode rw False fc fullN staticArgs lenv args else do
              let rtParams = concatMap (\case PRuntime t m _ => [(t, m)]
                                              PStaticCap _ ts => map (\t => (t, Owned)) ts
                                              _ => []) pClasses
                  badFromEq = isFromEqEscape fullN
                              && case rtParams of ((t0, _) :: _) => not (isPrimEqTy t0); [] => False
              if badFromEq
                then rejectSpec key (refuse RefEscapeHatch (fromMaybe fc origin.diagFc)
                       "Decidable.Equality.FromEq reaches Builtin.believe_me on a non-primitive type"
                       "define DecEq by pattern matching instead of FromEq")
                else do
                  let current = functionScope fullN gdef origin fnTy (length pmArgs)
                  (info, saved) <- do
                    st1 <- get LSt
                    let fnIdx   = st1.nextFn
                        mangled = "idr_" ++ mangleIdent (show fullN) ++ (if isIOFn then "__io__f" else "__f") ++ show fnIdx
                        fnInfo  = MkFnInfo fnIdx mangled rtParams retTy
                    when (st1.traceLower && mod (cast {to = Int} fnIdx) 1000 == 0) $
                      coreLift (ignore $ fPutStrLn stderr ("[trace] fn#" ++ show fnIdx ++ " sums=" ++ show st1.nextSum ++ " " ++ show fullN))
                    put LSt ({ nextFn := S fnIdx, instances $= putSpec key (SpecPending fnInfo)
                             , specStack := active, activeFn := current
                             } st1)
                    pure (fnInfo, st1.activeFn)
                  let (paramUids, b0) = initFnBuilder info.mangledName rtParams retTy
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
                      case finishRoot term of
                        Left berr => rejectSpec key (ErrIO ("internal builder error in " ++ info.mangledName ++ ": " ++ show berr))
                        Right fg  => do
                          st3 <- get LSt
                          let keep = st3.actionFlows
                              add = \step => StringMap.insert info.mangledName step keep
                          flows <- case inspectAction keep st3.closTable fg of
                                     Nothing => pure keep
                                     Just RunThen => pure (if !(sequenceInputs gdef.type ps) then add RunThen else keep)
                                     Just step => pure (add step)
                          put LSt (installBody info builder fg
                            ({ instances $= putSpec key (SpecResolved info), actionFlows := flows } st3))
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
    let (polyUid :: rtUids, b0) = initFnBuilder info.mangledName info.paramTys info.retTy
      | _ => failE (ErrIO ("missing closure argument for " ++ info.mangledName))
    Right (tagUid, b1) <- pure (emitTag (fcToLoc site.paFc) polyUid b0) | Left err => failE err
    st0 <- get LSt
    put LSt ({ polySites $= insert key ({ paDoneCnt := length mems } site) } st0)
    bindL (buildArms polyUid rtUids mems b1) $ \(arms, b2) =>
      bindL (finishSubRegionM (CrashAt CrashPremiseFalse (fcToLoc site.paFc), enterArm b2)) $ \(defArm, b3) =>
      bindL (finishRootM (BranchOn tagUid arms defArm, b3)) $ \fg => do
        st1 <- get LSt
        put LSt (installBody info b3 fg st1)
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
          in s.paDoneCnt /= cnt || isNothing (lookup (cast s.function.fnIdx) st.fnGraphs)) (SortedMap.toList st.polySites)
    case pending of
      [] => ok ()
      ((k, s) :: _) =>
        let mems = fromMaybe [] (lookup (cast s.paPolySid) st.polyMems) in
        bindL (lowerPolySite rw k s mems) $ \() => lowerPendingPolySites rw

buildEntryWrapper : FC -> FnInfo -> LowerM FnGraph
buildEntryWrapper fc mainInfo = do
  let [] = mainInfo.paramTys
    | _ => failE (refuse RefProgram fc "entry point main requires runtime arguments"
                     "define main as an IO action with no parameters")
  let (_, b0) = initFnBuilder "idris_main" [] TUnit
  Right (mUid, b1) <- pure (emitCall (fcToLoc fc) mainInfo [] b0) | Left err => failE err
  case mainInfo.retTy of
    TUnit => finishRootM (YieldValue mUid, b1)
    TClosure cid =>
      bindL (requireClosHandle fc cid) $ \h =>
        case h.closBinder of
          RuntimeBinder TUnit Owned =>
            let (wUid, b2) = emitConst CUnit b1 in
            bindL (emitApplyHandleM fc h mUid [wUid] b2) $ \(_, b3) =>
              finishRootM (YieldValue wUid, b3)
          _ => failE (refuse RefProgram fc
                        ("entry point main returned closure with non-IO parameter signature " ++ show h.argParams)
                        "give main the type IO ()")
    _ => let (uUnit, b2) = emitConst CUnit b1 in finishRootM (YieldValue uUnit, b2)

||| Only executable programs acquire the zero-argument IO wrapper. A library
||| keeps the concrete parameters and return of its checked operation.
public export
data Entry = Program | Library Name (List Name)

-- A suspended memo owns its environment until it owns its result.
-- Both states are possible at a store, even when the result is scalar.
record Captures where
  constructor MkCaptures
  closures : IntMap (List Ty)
  delays : SortedMap Ty (List Ty)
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
checkMutableCycles : Entry -> Bool -> FC -> IntMap SumInfo -> List FnGraph -> Either FrontErr ()
checkMutableCycles entry trace fc sumInfos fns = do
  let origin = case entry of Program => Just SortedMap.empty; Library {} => Nothing
  caps <- foldlM collectFn (MkCaptures empty empty origin) fns
  let fromFns = foldl (foldDefinitions (\a, _, t => mutParts a t)) (Seen.empty, []) fns
      (_, roots) = foldl (\acc, si => foldl (\a, c => foldl mutParts a c.fieldTys) acc si.ctors)
                         fromFns (values sumInfos)
  checkRoots caps (reverse roots)
  where
    collectFn : Captures -> FnGraph -> Either FrontErr Captures
    collectFn acc fg = case filter hasEnv fg.nodes of
      [] => Right acc
      envs =>
        let tys = foldDefinitions (\m, u, t => insert (cast u) t m) empty fg
            closed = foldl recordLambda IntMap.empty envs
        in foldlM (collect tys closed) acc envs
      where
        recordLambda : IntMap UOpId -> UOpNode -> IntMap UOpId
        recordLambda m nd = case nd.instr of
          InstLambda {} => if isNil nd.src then insert (cast nd.nodeId) nd.nodeId m else m
          _ => m

        hasEnv : UOpNode -> Bool
        hasEnv nd = case nd.instr of
          InstLambda {} => True
          InstMemoDelay {} => True
          InstCon sid _ _ => isJust acc.closed && maybe False (any (any closureField . (.fieldTys)) . (.ctors)) (lookup (cast sid) sumInfos)
          InstExtCall {} => not (leafResult nd.ty)
          InstReuse {} => True
          _ => False

        collect : IntMap Ty -> IntMap UOpId -> Captures -> UOpNode -> Either FrontErr Captures
        collect tys closed acc nd = do
          Just fields <- pure (traverse (\u => lookup (cast u) tys) nd.src)
            | Nothing => Left (ErrIO ("unknown capture in " ++ fg.fnName))
          case (nd.instr, nd.ty) of
            (InstCon s k FreshCell, TSum _) =>
              let direct = all (\(u,t) => not (closureField t) || lookup (cast u) closed == Just u) (zip nd.src fields)
                  add = \m => SortedMap.insert (s,k) (direct && SortedMap.lookup (s,k) m /= Just False) m
              in Right ({ closed $= map add } acc)
            (InstExtCall {}, _) => Right ({ closed := Nothing } acc)
            (InstReuse {}, _) => Right ({ closed := Nothing } acc)
            (InstLambda cid _, TClosure sig) =>
              if cid /= sig then Left (ErrIO ("wrong closure signature in " ++ fg.fnName))
              else Right ({ closures $= IntMap.insertWith (++) (cast cid) fields } acc)
            (InstMemoDelay _ _, TMemo ty) =>
              if isNil fields then Right acc
              else Right ({ delays $= SortedMap.insertWith (++) ty fields } acc)
            _ => Left (ErrIO ("invalid environment type in " ++ fg.fnName))

    parts : Ty -> List Ty
    parts (TIORef e) = [e]
    parts (TIOArray e) = [e]
    parts (TArray _ e) = [e]
    parts (TLArray _ e) = [e]
    parts (TVec _ e) = [e]
    parts (TMemo e) = [e]
    parts (TProd fields) = fields
    parts _ = []

    -- Preserve first occurrence for diagnostics. A repeated cell's nested
    -- cells were all collected during its first visit.
    mutParts : (SortedSet Ty, List Ty) -> Ty -> (SortedSet Ty, List Ty)
    addCell : (SortedSet Ty, List Ty) -> Ty -> Ty -> (SortedSet Ty, List Ty)
    mutParts acc t@(TIORef e) = addCell acc t e
    mutParts acc t@(TIOArray e) = addCell acc t e
    mutParts acc t = foldl mutParts acc (parts t)

    addCell acc@(seen, roots) t e =
      if Seen.contains t seen then acc else mutParts (Seen.insert t seen, t :: roots) e

    kept : Captures -> CtorInfo -> List Ty
    kept cc ci = case cc.closed >>= SortedMap.lookup (ci.ctorSum, ci.ctorId) of
      Just True => filter (not . closureField) ci.fieldTys
      _ => ci.fieldTys

    tyChildren : Captures -> Ty -> List Ty
    tyChildren cc (TSum sid)     = maybe [] (concatMap (kept cc) . (.ctors)) (lookup (cast sid) sumInfos)
    tyChildren cc (TClosure cid) = fromMaybe [] (lookup (cast cid) cc.closures)
    tyChildren cc (TMemo e) = e :: fromMaybe [] (lookup e cc.delays)
    tyChildren _ t = parts t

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

    cycle : Captures -> Ty -> Maybe String
    cycle cc m = case findPath cc m (Seen.insert m Seen.empty) m [] of
      Left _ => Nothing
      Right path => Just (joinBy " -> " (map describe path))

    checkRoots : Captures -> List Ty -> Either FrontErr ()
    checkRoots _ [] = Right ()
    checkRoots cc (m :: ms) = case cycle cc m of
      Nothing => checkRoots cc ms
      Just path =>
        let paths = if trace then path :: mapMaybe (cycle cc) ms else [path]
        in Left (refuse RefCycle fc ("reference cycle through mutable cell involving " ++ joinBy "\n" paths)
                   "break the mutable reference cycle so counted memory can reclaim all cells")

findMain : Defs -> List Name -> Core (Maybe (Name, GlobalDef))
findMain _ [] = pure Nothing
findMain defs (cand :: rest) =
  maybe (findMain defs rest) (\gd => pure (Just (cand, gd))) !(lookupCtxtExact cand defs.gamma)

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
finishExport _ [] _ _ _ = failE (ErrIO "unused library parameters")
finishExport fc (h :: rest) value args b =
  let (xs, more) = splitAt (length h.argParams) args in
  bindL (emitApplyHandleM fc h value xs b) $ \(next, b1) =>
  finishExport fc rest next more b1

exportWrapper : FC -> Nat -> FnInfo -> LowerM FnGraph
exportWrapper fc i info =
  bindL (resultGroups fc info.retTy) $ \(groups, ret) =>
    let params = map (\(t, _) => (t, Owned)) (info.paramTys ++ concatMap (.argParams) groups)
        (args, b0) = initFnBuilder (libraryRoot i) params ret
        (direct, trailing) = splitAt (length info.paramTys) args
    in bindL (pure (emitCall (fcToLoc fc) info direct b0)) $ \(value, b1) =>
       finishExport fc groups value trailing b1

otherExports : Ref RW RewriteSession -> FC -> Nat -> List Name -> List FnGraph -> LowerM (List FnGraph)
otherExports _ _ _ [] acc = ok (reverse acc)
otherExports rw fc i (name :: names) acc =
  bindL (ensureFnMode rw False fc name [] LNil []) $ \callee =>
  bindL (exportWrapper fc i callee) $ \wrapper =>
  otherExports rw fc (S i) names (wrapper :: acc)

entryFunction : Ref RW RewriteSession -> Entry -> FC -> FnInfo -> LowerM (String, List FnGraph)
entryFunction _ Program fc info =
  bindL (buildEntryWrapper fc info) $ \wrapper => ok (wrapper.fnName, [wrapper])
entryFunction rw (Library _ rest) fc info =
  bindL (exportWrapper fc 0 info) $ \first =>
  bindL (otherExports rw fc 1 rest [first]) $ \wrappers => ok (first.fnName, wrappers)

export
lowerModule : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
              Entry -> ModuleIdent -> Bool -> List String -> RustRegistry -> Core (Either FrontErr UIRModule)
lowerModule entry mainMod doTrace rewriteRules imports = do
  defs <- get Ctxt
  Just buf <- coreLift (newBuffer 8)
    | Nothing => failE (ErrIO "failed to allocate 8-byte float conversion buffer")
  foundMain <- case entry of
    Library name _ => findMain defs [name]
    Program => do
      mainIdent <- intern "main"
      findMain defs [NS (miAsNamespace mainMod) (UN (Basic mainIdent)), NS mainNS (UN (Basic mainIdent))]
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
          st0 = MkLowerState buf 0 empty NameMap.empty empty emptyClosTable 0 empty NameMap.empty empty empty NameMap.empty (mainMod :: buildMods) (MkFnScope True False Nothing Nothing False Nothing 0) empty NameMap.empty NameMap.empty empty NameMap.empty doTrace empty empty empty empty imports NameMap.empty NameMap.empty NameMap.empty NameMap.empty NameMap.empty NameMap.empty NameMap.empty emptySeqCache
      ls <- newRef LSt st0
      Right rwRules <- (if isNil rewriteRules
                          then pure (Right emptyRuleSet)
                          else resolveAndAdmitRules rewriteRules)
        | Left rej => failE (refuse RefUnsupported mainDef.location
                               ("checked rewrite rule rejected: " ++ show rej)
                               "fix or remove the invalid --rewrite-rule declaration")
      rw <- newRef RW (initRewriteSession rwRules)
      bindL (ensureFnMode rw execIO mainDef.location mainName [] LNil []) $ \mainInfo =>
        bindL (entryFunction rw entry mainDef.location mainInfo) $ \(root, wrappers) =>
        bindL (lowerPendingPolySites rw) $ \() => do
        when doTrace $ do
          stD <- get LSt
          coreLift (ignore $ fPutStrLn stderr ("[trace] lowered " ++ show stD.nextFn ++ " fns, " ++ show stD.nextSum ++ " sums"))
        Right () <- auditAfterLower mainMod mainDef | Left err => failE err
        do
          stFin <- get LSt
          Just signatures <- pure (closureSignatures stFin.closTable)
            | Nothing => failE (ErrIO "closure registry lost its declaration order")
          let allSums = map (\si => (si.sumId, map (.fieldTys) si.ctors)) (values stFin.sumInfos)
              allFns  = attribute (concat (values stFin.premiseSites)) (values stFin.fnGraphs ++ wrappers)
          when doTrace $ coreLift (ignore $ fPutStrLn stderr "[trace] checking mutable cycles")
          case checkMutableCycles entry doTrace mainDef.location stFin.sumInfos allFns of
            Left err => failE err
            Right () => ok (MkUIRModule root allSums signatures allFns)
