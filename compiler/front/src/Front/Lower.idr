-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Top-level function specialization, entry wrapper assembly, and whole-module
||| lowering into canonical 45-op `UOp.Wire.UIRModule`.
module Front.Lower

import Algebra
import Core.Case.CaseTree
import Core.Context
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
import Core.TT.Term
import Core.TT.Term.Subst
import Core.Value
import Front.Lower.RelParam
import Data.Buffer
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Case
import Front.Lower.Env
import Front.Lower.Expr
import Front.Lower.FnSig
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Tail
import Front.Lower.Types
import Front.Prims.Types
import Idris.Syntax
import Libraries.Data.IntMap
import Libraries.Data.NatSet
import System.File
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire

%default covering

bindPmArgs : (args : Scope) -> List ParamClass -> List UOpId -> LocalEnv args
bindPmArgs [] _ _ = LNil
bindPmArgs (_ :: ns) (PStatic s :: ps) rts = LCons (VStatic s) (bindPmArgs ns ps rts)
bindPmArgs (_ :: ns) (PStaticCap cTm cTys :: ps) rts =
  let (taken, rest) = splitAt (length cTys) rts
  in LCons (VStaticCap cTm (zip taken cTys)) (bindPmArgs ns ps rest)
bindPmArgs (_ :: ns) (PErased :: ps) rts = LCons VErased (bindPmArgs ns ps rts)
bindPmArgs (_ :: ns) (PRuntime t _ _ (Just sh) :: ps) (u :: us) = LCons (VRefined u t sh) (bindPmArgs ns ps us)
bindPmArgs (_ :: ns) (PRuntime t _ m Nothing :: ps) (u :: us) = LCons (VRuntime u t m) (bindPmArgs ns ps us)
bindPmArgs (_ :: ns) _ us = LCons VErased (bindPmArgs ns [] us)

isCrashCapableLib : Name -> GlobalDef -> Bool
isCrashCapableLib fullN gdef =
  not (isTrustedTotal gdef) || case (nameNS fullN, splitLeaf fullN) of
    ([a], Just (_, leaf)) => a == known KBuiltin && leaf.text == "force"
    ([b, a], _) => case (a.text, b.text) of
      ("Prelude", "Num") => True; ("Prelude", "Uninhabited") => True; ("Data", "Buffer") => True
      ("Data", "Vect") => True;   ("Array", "Core") => True;          ("Array", "LArray") => True
      _ => False
    ([c, b, a], _) => a.text == "Control" && b.text == "Monad" && c.text == "Identity"
    _ => False

isDecEqCoreNS : Name -> Bool
isDecEqCoreNS n = case nameNS n of [c, b, a] => a.text == "Decidable" && b.text == "Equality" && c.text == "Core"; _ => False

isFromEqEscape : Name -> Bool
isFromEqEscape fullN = case nameNS fullN of [b, a] => a.text == "Decidable" && b.text == "Equality" && go fullN; _ => False
  where
    go : Name -> Bool
    go (NS _ n) = go n; go (Nested _ n) = go n
    go (UN (Basic i)) = i.text == "primitiveEq" || i.text == "primitiveNotEq"; go _ = False

isPrimScalarTy : Ty -> Bool
isPrimScalarTy (TInt _ _) = True; isPrimScalarTy TF64 = True; isPrimScalarTy TChar = True
isPrimScalarTy TStr = True;       isPrimScalarTy TBig = True; isPrimScalarTy TBool = True
isPrimScalarTy _ = False

rewritePremiseFns : Maybe FC -> Bool -> Bool -> List FnGraph -> List FnGraph
rewritePremiseFns Nothing _ _ fns = fns
rewritePremiseFns (Just pFc) isRw finClosed fns = map (patchFn (fcToLoc pFc)) fns
  where
    patchNode : Bool -> Loc -> UOpNode -> UOpNode
    patchNode isArr pLoc nd = case (nd.op, nd.arg) of
      (OpCrash, ArgCrash CrashPremiseFalse _) => { arg := ArgCrash CrashPremiseFalse pLoc } nd
      (OpGuard, ArgGuard GuardInBounds CrashIndexOutOfBounds _) =>
        if isArr && (isRw || finClosed)
          then { arg := ArgGuard GuardInBounds (if isRw then CrashPremiseFalse else CrashIndexOutOfBounds) pLoc } nd
          else nd
      _ => nd

    patchFn : Loc -> FnGraph -> FnGraph
    patchFn pLoc fg = { nodes $= map (patchNode (isInfixOf "Array_" fg.fnName) pLoc) } fg

enrichGrowthError : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto ls : Ref LSt LowerState} ->
                    Name -> List (Name, List (Nat, String)) -> FrontErr -> Core FrontErr
enrichGrowthError fullN stack origErr = do
  st <- get LSt
  let cyc = nubBy (==) (fullN :: takeWhile (/= fullN) (map fst stack))
  mHit <- findCycleGrowth cyc cyc
  pure $ case mHit of
    Nothing => origErr
    Just (loc, fnN, pNm, argStr) => case origErr of
      ErrDiag d =>
        let effLoc = if isUserFC st.userMods loc then fcToLoc loc else d.whereLoc in
        ErrDiag ({ whereLoc := effLoc, what := d.what ++ "; " ++ show fnN ++ " passes " ++ show pNm ++ " as " ++ argStr } d)
      _ => origErr
  where
    peelPiMeta : ClosedTerm -> Core (List (Name, Bool))
    peelPiMeta (Bind _ x (Pi _ rig _ dom) sc) = do
      isStat <- if isErased rig then pure True
                  else do
                    Right sd <- isStaticDomain dom | Left _ => pure False
                    if sd then pure True else isRelevantInType 0 sc
      ((x, isStat) ::) <$> peelPiMeta (subst (Erased EmptyFC Placeholder) sc)
    peelPiMeta _ = pure []

    pushDummy : (cargs : Scope) -> Env Term vs -> Env Term (Scope.addInner vs cargs)
    pushDummy []        env = env
    pushDummy (_ :: rs) env = PVar EmptyFC top Explicit (Erased EmptyFC Placeholder) :: pushDummy rs env

    normInScope : {vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
    normInScope env tm@(Meta _ _ _ _) = do
      defs <- get Ctxt; tmR <- toResolvedNames tm
      nfOpts (evaluationOf OfNormaliseTypes) defs env tmR >>= quote (clearDefs defs) env >>= toFullNames
    normInScope _ tm = toFullNames tm

    renderSym : List Name -> Term vs -> String
    renderSym nms (Local _ _ idx _)     = maybe "_" show (getAt idx nms)
    renderSym _   (Ref _ _ n)           = show n
    renderSym _   (PrimVal _ c)         = show c
    renderSym nms (As _ _ _ p)          = renderSym nms p
    renderSym nms (Erased _ (Dotted t)) = renderSym nms t
    renderSym nms tm@(App {})           = let (h, as) = unwindApp tm in "(" ++ joinBy " " (map (renderSym nms) (h :: as)) ++ ")"
    renderSym _   _                     = "_"

    scanTerm : {vs : Scope} -> List Name -> List (Name, Bool) -> Nat -> List Name -> Env Term vs -> Term vs -> Core (Maybe (Name, String))
    scanTerm cyc pMeta depth scNms env tm = case unwindApp tm of
      (Ref _ Func callee, cArgs@(_ :: _)) => do
        cFull <- toFullNames callee
        maybe (scanList cArgs) (\x => pure (Just x)) !(if elem cFull cyc then checkArgs 0 pMeta cArgs else pure Nothing)
      (Bind _ x b sc, _) => do
        r1 <- case b of Let _ _ v _ => scanTerm cyc pMeta depth scNms env v; PLet _ _ v _ => scanTerm cyc pMeta depth scNms env v; _ => pure Nothing
        maybe (scanTerm cyc pMeta (S depth) (x :: scNms) (b :: env) sc) (\x => pure (Just x)) r1
      (TDelay _ _ _ a, _) => scanTerm cyc pMeta depth scNms env a
      (TForce _ _ a, _)   => scanTerm cyc pMeta depth scNms env a
      (h, as@(_ :: _))    => scanList (h :: as)
      _                   => pure Nothing
      where
        checkArgs : Nat -> List (Name, Bool) -> List (Term vs) -> Core (Maybe (Name, String))
        checkArgs i ((pn, isStat) :: pns) (a :: as) =
          if not isStat then checkArgs (S i) pns as
            else do aFull <- normInScope env a; let fvs = freeIndicesTerm 0 aFull
                    if termSize aFull > 1 && (elem (depth + i) fvs || not (isNil fvs))
                      then pure (Just (pn, renderSym scNms aFull)) else checkArgs (S i) pns as
        checkArgs _ _ _ = pure Nothing

        scanList : List (Term vs) -> Core (Maybe (Name, String))
        scanList []        = pure Nothing
        scanList (x :: xs) = scanTerm cyc pMeta depth scNms env x >>= maybe (scanList xs) (pure . Just)

    scanTree : {0 t : Scoped} -> {vs : Scope} -> List Name -> List (Name, Bool) -> Leaves t ->
               Nat -> List Name -> Env Term vs -> CaseTree' t vs -> Core (Maybe (Name, String))
    scanTree cyc pMeta leaf d scNms env (STerm _ rhs) =
      leafTerm leaf rhs >>= \tm => scanTerm cyc pMeta d scNms env (replace {p = Term} (appendNilRightNeutral vs) tm)
    scanTree cyc pMeta leaf d scNms env (Case _ _ _ alts) = goAlts alts
      where
        goAlts : List (CaseAlt' t vs) -> Core (Maybe (Name, String))
        goAlts [] = pure Nothing
        goAlts (alt :: rs) =
          (case alt of
             ConCase _ _ cargs sc => scanTree cyc pMeta leaf (d + length cargs) (cargs ++ scNms) (pushDummy cargs env) sc
             DelayCase ty a sc    => scanTree cyc pMeta leaf (S (S d)) (ty :: a :: scNms) (pushDummy [ty, a] env) sc
             ConstCase _ sc       => scanTree cyc pMeta leaf d scNms env sc
             DefaultCase sc       => scanTree cyc pMeta leaf d scNms env sc) >>= maybe (goAlts rs) (pure . Just)
    scanTree _ _ _ _ _ _ _ = pure Nothing

    findCycleGrowth : List Name -> List Name -> Core (Maybe (FC, Name, Name, String))
    findCycleGrowth _ [] = pure Nothing
    findCycleGrowth cyc (fnN :: rs) = do
      defs <- get Ctxt
      Just gd <- lookupCtxtExact fnN defs.gamma | Nothing => findCycleGrowth cyc rs
      case gd.definition of
        PMDef _ pmArgs body => do
          pMeta0 <- unfoldPiSpine Env.empty gd.type >>= toFullNames >>= peelPiMeta
          let pMeta = take (length pmArgs) (pMeta0 ++ map (\n => (n, False)) pmArgs)
              initEnv : Env Term pmArgs = replace {p = Env Term} (appendNilRightNeutral pmArgs) (pushDummy pmArgs Env.empty)
          walkTree body (\leaf, tree => scanTree cyc pMeta leaf 0 (map fst pMeta) initEnv tree)
            >>= maybe (findCycleGrowth cyc rs) (\(pn, argStr) => pure (Just (gd.location, fnN, pn, argStr)))
        _ => findCycleGrowth cyc rs

record FnScopeSave where
  constructor MkFnScopeSave
  sInUser : Bool
  sDecEqC : Bool
  sCallFc : Maybe FC
  sCov    : Bool
  sFnTy   : Maybe ClosedTerm
  sFnAr   : Nat

record FnLookupRes where
  constructor MkFnLookupRes
  lInUser : Bool
  lCallFc : Maybe FC
  lKey    : String
  lHit    : Maybe FnInfo
  lStack  : List (Name, List (Nat, String))

mutual
  cbs : LowerCallbacks
  cbs = MkCallbacks (ensureFnMode False) (ensureFnMode True) (lowerExpr cbs) (lowerTail cbs) (lowerExecIO cbs)

  ensureFnMode : Bool -> FC -> Name -> List StaticArg -> LowerM FnInfo
  ensureFnMode execIO fc fullN staticArgs = do
    normStatics <- traverse (\case SAStatic True tm => SAStatic True <$> maskIndicesClosed False tm; other => pure other) staticArgs
    defs <- get Ctxt
    Just gdef <- lookupCtxtExact fullN defs.gamma
      | Nothing => failE (refuse RefUnsupported fc ("undefined function " ++ show fullN)
                            "ensure all referenced definitions are imported")
    MkFnLookupRes fnInUser effUserFc key mHit curStack <- do
      st <- get LSt
      let inU = isUserFC st.userMods gdef.location
          uFc = if inU then Nothing else if isUserFC st.userMods fc then Just fc else st.userCallFc
          lK  = case (not inU && isCrashCapableLib fullN gdef, uFc) of
                  (True, Just u) => "@" ++ show (fcToLoc u)
                  _              => ""
          k   = canonicalNameKey fullN ++ "[" ++ joinBy ";" (map showStaticArgKey normStatics) ++ "]" ++ lK ++ (if execIO then "#io" else "")
      pure (MkFnLookupRes inU uFc k (SortedMap.lookup k st.fnMap) st.specStack)
    case mHit of
      Just info => ok info
      Nothing => case checkPolymorphicGrowth fc fullN normStatics curStack of
        Left err => enrichGrowthError fullN curStack err >>= failE
        Right () => case gdef.definition of
          PMDef _ pmArgs body =>
            bindL (classifyFnParams fc (length pmArgs) gdef.type normStatics) $ \(pClasses, retTyTerm) =>
              bindL (lowerTypeTerm fc retTyTerm) $ \rawRetTy =>
              bindL (case (execIO, rawRetTy) of
                       (True, TClosure cid) => bindL (lookupClosSig cid) $ \case
                                                 Just ([TUnit], inner) => ok (True, inner)
                                                 _                     => ok (False, rawRetTy)
                       _ => ok (False, rawRetTy)) $ \(isIOFn, retTy) =>
              if execIO && not isIOFn then ensureFnMode False fc fullN staticArgs else do
              let rtParams = concatMap (\case PRuntime t m _ _ => [(t, m)]
                                              PStaticCap _ ts => map (\t => (t, Owned)) ts
                                              _ => []) pClasses
                  badFromEq = isFromEqEscape fullN
                              && case rtParams of ((t0, _) :: _) => not (isPrimScalarTy t0); [] => False
              if badFromEq
                then failE (refuse RefEscapeHatch (fromMaybe fc effUserFc)
                       "Decidable.Equality.FromEq reaches Builtin.believe_me on a non-primitive type"
                       "define DecEq by pattern matching instead of FromEq")
                else do
                  let curInfo = map (\a => (staticArgSize a, staticArgSubKey a)) normStatics
                      isCov   = case gdef.totality.isCovering of IsCovering => True; _ => False
                  (info, saved) <- do
                    st1 <- get LSt
                    let fnIdx   = st1.nextFn
                        mangled = "idr_" ++ mangleIdent (show fullN) ++ (if isIOFn then "__io__f" else "__f") ++ show fnIdx
                        fnInfo  = MkFnInfo fnIdx mangled rtParams retTy
                        prev    = MkFnScopeSave st1.inUserCode st1.inDecEqCore st1.userCallFc st1.inCovering st1.curFnTy st1.curFnArity
                    when (st1.traceLower && mod (cast {to = Int} fnIdx) 1000 == 0) $
                      coreLift (ignore $ fPutStrLn stderr ("[trace] fn#" ++ show fnIdx ++ " sums=" ++ show st1.nextSum ++ " " ++ show fullN))
                    put LSt ({ nextFn := S fnIdx, fnMap $= insert key fnInfo
                             , specStack $= ((fullN, curInfo) ::), inUserCode := fnInUser
                             , inDecEqCore := isDecEqCoreNS fullN, userCallFc := effUserFc, inCovering := isCov
                             , curFnTy := Just gdef.type, curFnArity := length pmArgs
                             } st1)
                    pure (fnInfo, prev)
                  let (paramUids, b0) = initFnBuilder info.mangledName rtParams retTy
                      bodyFc = if gdef.location == EmptyFC then fc else gdef.location
                      bodyTgt = if isIOFn then TargetIOReturn retTy else TargetReturn retTy
                  res <- walkTree body (\leaf, tree =>
                    lowerTree cbs bodyFc (isTrustedTotal gdef) leaf (bindPmArgs pmArgs pClasses paramUids) tree bodyTgt b0)
                  st2 <- get LSt
                  put LSt ({ specStack := drop 1 st2.specStack, inUserCode := saved.sInUser
                           , inDecEqCore := saved.sDecEqC, userCallFc := saved.sCallFc, inCovering := saved.sCov
                           , curFnTy := saved.sFnTy, curFnArity := saved.sFnAr
                           } st2)
                  case res of
                    Left err => failE err
                    Right (termOp, termSrcs, termArg, bFin) => do
                      st3 <- get LSt
                      put LSt ({ fnGraphs $= insert (cast info.fnIdx) (finishRoot termOp termSrcs termArg bFin) } st3)
                      ok info
          ForeignDef _ _ => failE (refuse RefForeign fc ("foreign declaration " ++ show fullN ++ " is forbidden")
                              "foreign C/Scheme declarations are not supported; use pure Idris or supported runtime primitives")
          ExternDef _    => failE (refuse RefForeign fc ("extern declaration " ++ show fullN ++ " is forbidden")
                              "external host declarations are not supported")
          Hole {}        => failE (refuse RefElaboration fc ("unsolved hole " ++ show fullN)
                              "fill all program holes before compilation")
          _              => failE (refuse RefUnsupported fc ("cannot compile non-function definition " ++ show fullN)
                              "ensure called definitions have executable pattern-matching bodies")

  feedPolyArgs : {0 vs : Scope} -> FC -> LocalEnv vs -> Term vs ->
                 List (Either ClosedTerm Ty) -> List UOpId -> List (Term vs) ->
                 ({0 ws : Scope} -> LocalEnv ws -> Term ws -> List (Term ws) -> Core (Either FrontErr r)) ->
                 Core (Either FrontErr r)
  feedPolyArgs _ env body [] _ acc k = k env body (reverse acc)
  feedPolyArgs fc env body (Left sArg :: sp) rts acc k =
    feedPolyArgs fc env body sp rts (weakenClosed env sArg :: acc) k
  feedPolyArgs fc env body (Right rtTy :: sp) (u :: rts) acc k =
    let nm = MN (known Kx) 0 in
    feedPolyArgs {vs = nm :: vs} fc (LCons {x = nm} (vRt u rtTy) env) (weaken body) sp rts
      (Local fc Nothing 0 First :: map weaken acc) k
  feedPolyArgs fc env body (Right _ :: sp) [] acc k = feedPolyArgs fc env body sp [] acc k

  lowerPolySite : String -> PolyApplySite -> List PolyMember -> LowerM ()
  lowerPolySite key site mems = do
    let rtTys = mapMaybe (\case Right t => Just t; Left _ => Nothing) site.paArgSpecs
        params = (TSum site.paPolySid, Owned) :: map (\t => (t, Owned)) rtTys
        (pIds, b0) = initFnBuilder site.paName params site.paRetTy
        polyUid = fromMaybe 0 (getAt 0 pIds)
        rtUids  = drop 1 pIds
        (tagUid, b1) = emitTag polyUid b0
    st0 <- get LSt
    put LSt ({ polySites $= insert key ({ paDoneCnt := length mems } site) } st0)
    bindL (buildArms polyUid rtUids mems b1) $ \(arms, b2) => do
      let (_, _, bd0) = enterSubRegion RgnSwitchArm [] b2
          (defArm, b3) = finishSubRegion OpCrash [] (ArgCrash CrashPremiseFalse (fcToLoc site.paFc)) bd0
          fg = finishRoot OpSwitch [tagUid] (ArgSwitch arms defArm) b3
      st1 <- get LSt
      put LSt ({ fnGraphs $= insert (cast site.paFnIdx) fg } st1)
      ok ()
    where
      projCaps : UOpId -> Nat -> Nat -> List Ty -> FnBuilder -> (List (UOpId, Ty), FnBuilder)
      projCaps _ _ _ [] b = ([], b)
      projCaps pUid cid idx (t :: ts) b =
        let (u, b1) = emitField site.paPolySid cid idx t pUid b
            (rs, b2) = projCaps pUid cid (S idx) ts b1
        in ((u, t) :: rs, b2)

      buildArms : UOpId -> List UOpId -> List PolyMember -> FnBuilder ->
                  Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      buildArms _ _ [] b = ok ([], b)
      buildArms pUid rtUids (m :: ms) b =
        let (_, _, ba0) = enterSubRegion RgnSwitchArm [] b
            (capVals, ba1) = projCaps pUid m.pmCtorId 0 m.pmCapTys ba0 in
        peelCapLams LNil m.pmCapTm capVals [] $ \capEnv, bodyTm, _ =>
          feedPolyArgs m.pmFc capEnv bodyTm site.paArgSpecs rtUids [] $ \armEnv, armBody, argTms =>
            bindL (lowerTail cbs m.pmFc False armEnv (foldl (\f, a => App m.pmFc f a) armBody argTms)
                             (TargetReturn site.paRetTy) ba1) $ \(op, srcs, arg, ba2) =>
              let (armR, ba3) = finishSubRegion op srcs arg ba2 in
              bindL (buildArms pUid rtUids ms ba3) $ \(rest, bFin) => ok ((cast m.pmCtorId, armR) :: rest, bFin)

  lowerPendingPolySites : LowerM ()
  lowerPendingPolySites = do
    st <- get LSt
    let pending = filter (\(k, s) =>
          let cnt = length (fromMaybe [] (lookup (cast s.paPolySid) st.polyMems))
          in s.paDoneCnt /= cnt || isNothing (lookup (cast s.paFnIdx) st.fnGraphs)) (SortedMap.toList st.polySites)
    case pending of
      [] => ok ()
      ((k, s) :: _) =>
        let mems = fromMaybe [] (lookup (cast s.paPolySid) st.polyMems) in
        bindL (lowerPolySite k s mems) $ \() => lowerPendingPolySites

buildEntryWrapper : FnInfo -> LowerM FnGraph
buildEntryWrapper mainInfo =
  let (_, b0) = initFnBuilder "idris_main" [] TUnit
      (callArgs, b0a) : (List UOpId, FnBuilder) = case mainInfo.paramTys of
        [] => ([], b0)
        _  => let (u, ba) = emitConst CUnit b0 in (replicate (length mainInfo.paramTys) u, ba)
      (mUid, b1) = emitCall mainInfo.fnIdx mainInfo.mangledName mainInfo.retTy callArgs b0a
  in case mainInfo.retTy of
    TUnit => ok (finishRoot OpReturn [mUid] ArgNone b1)
    TClosure cid =>
      bindL (lookupClosSig cid) $ \mSig =>
        let (wUid, b2) = emitConst CUnit b1
            (_, b3)    = emitApplyStmt mUid [wUid] (maybe TUnit snd mSig) b2
        in ok (finishRoot OpReturn [wUid] ArgNone b3)
    _ => let (uUnit, b2) = emitConst CUnit b1 in ok (finishRoot OpReturn [uUnit] ArgNone b2)

verifyAllFns : TypeEnv -> List FnSig -> List FnGraph -> Either FrontErr ()
verifyAllFns tenv sigs allFns =
  case mapMaybe (\fg => either (\e => Just ("@" ++ fg.fnName ++ ": " ++ show e)) (const Nothing) (verifyFn PhPreDefunc tenv sigs fg)) allFns of
    []   => Right ()
    errs => Left (ErrIO ("internal verifier failed on " ++ show (length errs) ++ " fns:\n" ++ joinBy "\n" (take 10 errs)))

||| Reject any reference cycle crossing a mutable cell (`IORef` / `IOArray`).
checkMutableCycles : FC -> IntMap SumInfo -> List FnGraph -> Either FrontErr ()
checkMutableCycles fc sumInfos fns =
  let closCaps = foldl collectFn empty fns
      mutRoots = nubBy (==) (concatMap (\fg => concatMap (mutParts . (.ty)) fg.nodes) fns
                             ++ concatMap (\si => concatMap (concatMap mutParts . (.fieldTys)) si.ctors) (values sumInfos))
  in checkRoots closCaps mutRoots
  where
    collectFn : IntMap (List Ty) -> FnGraph -> IntMap (List Ty)
    collectFn acc fg =
      let tyMap = foldl (\m, n => insert (cast n.nodeId) n.ty m) empty fg.nodes in
      foldl (\m, nd => case (nd.op, nd.arg) of
        (OpLambda, ArgLambda cid _) =>
          let ctys = mapMaybe (\u => lookup (cast u) tyMap) nd.src
          in insert (cast cid) (ctys ++ fromMaybe [] (lookup (cast cid) m)) m
        _ => m) acc fg.nodes

    mutParts : Ty -> List Ty
    mutParts t@(TIORef e) = t :: mutParts e; mutParts t@(TIOArray e) = t :: mutParts e
    mutParts (TArray _ e) = mutParts e;      mutParts (TMemo e) = mutParts e; mutParts _ = []

    tyChildren : IntMap (List Ty) -> Ty -> List Ty
    tyChildren _  (TSum sid)     = maybe [] (concatMap (.fieldTys) . (.ctors)) (lookup (cast sid) sumInfos)
    tyChildren cc (TClosure cid) = fromMaybe [] (lookup (cast cid) cc)
    tyChildren _  (TIORef e)     = [e]; tyChildren _ (TIOArray e) = [e]
    tyChildren _  (TArray _ e)   = [e]; tyChildren _ (TMemo e)    = [e]; tyChildren _ _ = []

    findPath : IntMap (List Ty) -> Ty -> List Ty -> List Ty -> Either (List Ty) (List Ty)
    findPath cc target vis curPath = go (tyChildren cc (fromMaybe target (head' curPath))) vis
      where
        go : List Ty -> List Ty -> Either (List Ty) (List Ty)
        go [] seen = Left seen
        go (c :: cs) seen =
          if c == target then Right (c :: curPath)
          else if elem c seen then go cs seen
          else either (go cs) Right (findPath cc target (c :: seen) (c :: curPath))

    checkRoots : IntMap (List Ty) -> List Ty -> Either FrontErr ()
    checkRoots _ [] = Right ()
    checkRoots cc (m :: ms) =
      let elemTy = case m of TIORef e => e; TIOArray e => e; other => other in
      case findPath cc m [elemTy] [elemTy] of
        Right cycPath =>
          let names = nubBy (==) (mapMaybe (\case TSum sid => map (show . (.tyName)) (lookup (cast sid) sumInfos); _ => Nothing) cycPath)
          in Left (refuse RefCycle fc ("reference cycle through mutable cell involving " ++ (if isNil names then show m else joinBy ", " names))
                     "break the mutable reference cycle so counted memory can reclaim all cells")
        Left _ => checkRoots cc ms

findMain : Defs -> List Name -> Core (Maybe (Name, GlobalDef))
findMain _ [] = pure Nothing
findMain defs (cand :: rest) =
  maybe (findMain defs rest) (\gd => pure (Just (cand, gd))) !(lookupCtxtExact cand defs.gamma)

||| Lower a type-checked `Main.main` (or `<mod>.main`) in `Defs` into a
||| verified canonical `UOp.Wire.UIRModule`.
export
lowerModule : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
              ModuleIdent -> Bool -> Bool -> Core (Either FrontErr UIRModule)
lowerModule mainMod doVerify doTrace = do
  defs <- get Ctxt
  Just buf <- coreLift (newBuffer 8)
    | Nothing => failE (ErrIO "failed to allocate 8-byte float conversion buffer")
  mainIdent <- intern "main"
  foundMain <- findMain defs [NS (miAsNamespace mainMod) (UN (Basic mainIdent)), NS mainNS (UN (Basic mainIdent))]
  case foundMain of
    Nothing => failE (refuse RefUnsupported EmptyFC ("no entry point `main` found in module " ++ show mainMod)
                        "define `main : IO ()` in the main module")
    Just (mainName, mainDef) => do
      Right () <- auditBeforeLower mainMod mainName mainDef | Left err => failE err
      let buildMods = mapMaybe (\l => case l.foundIn of InBuild => Just l.ident; _ => Nothing) defs.allImported
          st0 = MkLowerState buf 0 empty empty 0 empty empty 0 empty empty [] (mainMod :: buildMods) True False Nothing empty empty Nothing False Nothing False False doTrace Nothing 0 empty empty empty
      ls <- newRef LSt st0
      bindL (ensureFnMode True mainDef.location mainName []) $ \mainInfo =>
        bindL lowerPendingPolySites $ \() => do
        when doTrace $ do
          stD <- get LSt
          coreLift (ignore $ fPutStrLn stderr ("[trace] lowered " ++ show stD.nextFn ++ " fns, " ++ show stD.nextSum ++ " sums"))
        Right () <- auditAfterLower mainMod mainDef | Left err => failE err
        bindL (buildEntryWrapper mainInfo) $ \entryFn => do
          stFin <- get LSt
          let allSums = map (\si => (si.sumId, map (.fieldTys) si.ctors)) (values stFin.sumInfos)
              allFns  = rewritePremiseFns stFin.premiseFc stFin.premiseIsRw stFin.premiseFinClosed (values stFin.fnGraphs ++ [entryFn])
          when doTrace $ coreLift (ignore $ fPutStrLn stderr "[trace] checking mutable cycles")
          case checkMutableCycles mainDef.location stFin.sumInfos allFns of
            Left err => failE err
            Right () => do
              let mod = MkUIRModule "idris_main" allSums allFns
              if not doVerify
                then ok mod
                else do
                when doTrace $ coreLift (ignore $ fPutStrLn stderr "[trace] verifying module")
                let tenv = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) allSums) []
                    sigs = map (\fg => MkFnSig fg.fnName fg.params fg.retTy) allFns
                case verifyAllFns tenv sigs allFns of Left err => failE err; Right () => ok mod
