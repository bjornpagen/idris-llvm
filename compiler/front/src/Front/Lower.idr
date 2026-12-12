-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Top-level function specialization, entry wrapper assembly, and whole-module
||| lowering into canonical 45-op `UOp.Wire.UIRModule`.
module Front.Lower

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Namespace
import Core.Name.Scoped
import Core.TT
import Core.TT.Binder
import Core.TT.Term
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
import UOp.Codec
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire

%default covering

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
  lStack  : SpecStack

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
          lK  = case uFc of
                  Nothing => ""
                  Just u => if isCrashCapableLib fullN gdef then "@" ++ show (fcToLoc u) else ""
          k   = canonicalNameKey fullN ++ "[" ++ joinBy ";" (map showStaticArgKey normStatics) ++ "]" ++ lK ++ (if execIO then "#io" else "")
      pure (MkFnLookupRes inU uFc k (SortedMap.lookup k st.fnMap) st.specStack)
    case mHit of
      Just info => ok info
      Nothing => case checkPolymorphicGrowth (fromMaybe fc effUserFc) fullN normStatics curStack of
        Left err => failE err
        Right curInfo => case gdef.definition of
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
                  let isCov = case gdef.totality.isCovering of IsCovering => True; _ => False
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
                  res <- bindL (bindPmArgs bodyFc pmArgs pClasses paramUids) $ \env =>
                    walkTree body (\leaf, tree =>
                      lowerTree cbs bodyFc leaf env tree bodyTgt b0)
                  st2 <- get LSt
                  put LSt ({ specStack := drop 1 st2.specStack, inUserCode := saved.sInUser
                           , inDecEqCore := saved.sDecEqC, userCallFc := saved.sCallFc, inCovering := saved.sCov
                           , curFnTy := saved.sFnTy, curFnArity := saved.sFnAr
                           } st2)
                  case res of
                    Left err => do
                      when st2.traceLower $
                        coreLift (ignore $ fPutStrLn stderr ("[trace] while lowering " ++ key ++
                          " parameters=" ++ show pmArgs ++ " runtime=" ++ show rtParams ++ " at " ++ show fc))
                      failE err
                    Right term => do
                      st3 <- get LSt
                      put LSt ({ fnGraphs $= insert (cast info.fnIdx) (finishRoot term) } st3)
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
          (defArm, b3) = finishSubRegion (InstCrash CrashPremiseFalse (fcToLoc site.paFc), [], bd0)
          fg = finishRoot (InstSwitch arms defArm, [tagUid], b3)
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
            bindL (lowerTail cbs m.pmFc armEnv (foldl (\f, a => App m.pmFc f a) armBody argTms)
                             (TargetReturn site.paRetTy) ba1) $ \term =>
              let (armR, ba3) = finishSubRegion term in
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
    TUnit => ok (finishRoot (InstReturn, [mUid], b1))
    TClosure cid =>
      bindL (lookupClosSig cid) $ \mSig =>
        let (wUid, b2) = emitConst CUnit b1
            (_, b3)    = emitApplyStmt mUid [wUid] (maybe TUnit snd mSig) b2
        in ok (finishRoot (InstReturn, [wUid], b3))
    _ => let (uUnit, b2) = emitConst CUnit b1 in ok (finishRoot (InstReturn, [uUnit], b2))

-- Frontend calls still carry the index assigned during specialization.
-- Resolve that index and its name together before the independent verifier
-- checks the graph against the signatures and sums its instructions use.
verifyAllFns : Bool -> IntMap SumInfo -> IntMap FnGraph -> List FnGraph -> Either FrontErr ()
verifyAllFns trace sumInfos fnGraphs allFns =
  case foldl check (0, []) allFns of
    (Z, _) => Right ()
    (n, errs) => Left (ErrIO ("internal verifier failed on " ++ show n ++ " fns:\n" ++ joinBy "\n" (reverse errs)))
  where
    verify : FnGraph -> Either VerifyError VerifiedFn
    verify fg = gather fg.nodes empty empty
      where
        gather : List UOpNode -> IntMap FnSig -> IntMap SumMeta -> Either VerifyError VerifiedFn
        gather [] calls sums = verifyFn PhPreDefunc (MkTypeEnv (values sums) []) (values calls) fg
        gather (nd :: rest) calls sums = case nd.instr of
          InstCall fid nm => callee fid nm
          InstTailCall fid nm => callee fid nm
          InstCon sid _ _ => ctor sid
          InstField sid _ _ => ctor sid
          InstReuse sid _ _ => ctor sid
          _ => gather rest calls sums
          where
            callee : Nat -> String -> Either VerifyError VerifiedFn
            callee fid nm =
              let key = cast {to = Int} fid in
              case lookup key fnGraphs of
                Just g => if cast key == fid && g.fnName == nm
                  then gather rest (insert key (MkFnSig nm g.params g.retTy) calls) sums
                  else Left (ErrTypeMismatch nd.nodeId ("callee #" ++ show fid ++ " does not match @" ++ nm))
                Nothing => Left (ErrTypeMismatch nd.nodeId ("unknown callee #" ++ show fid ++ " @" ++ nm))

            ctor : Nat -> Either VerifyError VerifiedFn
            ctor sid =
              let key = cast {to = Int} sid in
              case lookup key sums of
                Just sm => if sm.sumId == sid then gather rest calls sums
                           else Left (ErrTypeMismatch nd.nodeId ("invalid sum #" ++ show sid))
                Nothing => case lookup key sumInfos of
                  Just si => if si.sumId == sid
                    then let sm = MkSumMeta sid (map (.fieldTys) si.ctors) False
                         in gather rest calls (insert key sm sums)
                    else Left (ErrTypeMismatch nd.nodeId ("invalid sum #" ++ show sid))
                  Nothing => Left (ErrTypeMismatch nd.nodeId ("unknown sum #" ++ show sid))

    check : (Nat, List String) -> FnGraph -> (Nat, List String)
    check acc@(n, errs) fg = case verify fg of
      Right _ => acc
      Left e => if n < 10
        then (S n, ("@" ++ fg.fnName ++ ": " ++ show e ++ if trace then "\n" ++ show fg else "") :: errs)
        else (S n, errs)

-- A suspended memo owns its environment until it owns its result.
-- Both states are possible at a store, even when the result is scalar.
record Captures where
  constructor MkCaptures
  closures : IntMap (List Ty)
  delays : List (Ty, List Ty)

||| Reject any reference cycle crossing a mutable cell (`IORef` / `IOArray`).
checkMutableCycles : Bool -> FC -> IntMap SumInfo -> List FnGraph -> Either FrontErr ()
checkMutableCycles trace fc sumInfos fns = do
  caps <- foldlM collectFn (MkCaptures empty []) fns
  let mutRoots = nubBy (==) (concatMap (\fg => concatMap (mutParts . (.ty)) fg.nodes) fns
                             ++ concatMap (\si => concatMap (concatMap mutParts . (.fieldTys)) si.ctors) (values sumInfos))
  checkRoots caps mutRoots
  where
    collectFn : Captures -> FnGraph -> Either FrontErr Captures
    collectFn acc fg = case filter hasEnv fg.nodes of
      [] => Right acc
      envs =>
        let tys = foldl (\m, n => insert (cast n.nodeId) n.ty m) empty fg.nodes
        in foldlM (collect tys) acc envs
      where
        hasEnv : UOpNode -> Bool
        hasEnv nd = case nd.instr of
          InstLambda {} => True
          InstMemoDelay {} => True
          _ => False

        collect : IntMap Ty -> Captures -> UOpNode -> Either FrontErr Captures
        collect tys acc nd = do
          Just fields <- pure (traverse (\u => lookup (cast u) tys) nd.src)
            | Nothing => Left (ErrIO ("unknown capture in " ++ fg.fnName))
          case (nd.instr, nd.ty) of
            (InstLambda cid _, TClosure sig) =>
              if cid /= sig then Left (ErrIO ("wrong closure signature in " ++ fg.fnName))
              else let key = cast cid
                       prev = fromMaybe [] (lookup key acc.closures)
                   in Right ({ closures $= insert key (fields ++ prev) } acc)
            (InstMemoDelay _ _, TMemo ty) =>
              if isNil fields then Right acc else Right ({ delays $= ((ty, fields) ::) } acc)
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

    mutParts : Ty -> List Ty
    mutParts t@(TIORef e) = t :: mutParts e
    mutParts t@(TIOArray e) = t :: mutParts e
    mutParts t = concatMap mutParts (parts t)

    tyChildren : Captures -> Ty -> List Ty
    tyChildren _  (TSum sid)     = maybe [] (concatMap (.fieldTys) . (.ctors)) (lookup (cast sid) sumInfos)
    tyChildren cc (TClosure cid) = fromMaybe [] (lookup (cast cid) cc.closures)
    tyChildren cc (TMemo e) = e :: concatMap (\(t, fields) => if e == t then fields else []) cc.delays
    tyChildren _ t = parts t

    findPath : Captures -> Ty -> List Ty -> Ty -> List Ty -> Either (List Ty) (List Ty)
    findPath cc target vis here path = go (tyChildren cc here) vis
      where
        go : List Ty -> List Ty -> Either (List Ty) (List Ty)
        go [] seen = Left seen
        go (c :: cs) seen =
          if c == target then Right (reverse (c :: here :: path))
          else if elem c seen then go cs seen
          else either (go cs) Right (findPath cc target (c :: seen) c (here :: path))

    describe : Ty -> String
    describe t@(TSum sid) = case lookup (cast sid) sumInfos of
      Just si => show si.tyName ++ " (" ++ show t ++ ")"
      Nothing => show t
    describe t = show t

    cycle : Captures -> Ty -> Maybe String
    cycle cc m = case findPath cc m [m] m [] of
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
          st0 = MkLowerState buf 0 empty empty 0 empty empty 0 empty empty [] (mainMod :: buildMods) True False Nothing empty empty Nothing False doTrace Nothing 0 empty empty empty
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
              allFns  = values stFin.fnGraphs ++ [entryFn]
          when doTrace $ coreLift (ignore $ fPutStrLn stderr "[trace] checking mutable cycles")
          case checkMutableCycles doTrace mainDef.location stFin.sumInfos allFns of
            Left err => failE err
            Right () => do
              let mod = MkUIRModule "idris_main" allSums allFns
              if not doVerify
                then ok mod
                else do
                when doTrace $ coreLift (ignore $ fPutStrLn stderr "[trace] verifying module")
                case verifyAllFns doTrace stFin.sumInfos stFin.fnGraphs allFns of
                  Left err => failE err
                  Right () => ok mod
