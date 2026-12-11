-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Top-level function specialization, entry wrapper assembly, and whole-module
||| lowering into canonical 45-op `UOp.Wire.UIRModule`.
module Front.Lower

import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Options
import Core.TT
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

isCrashCapableLib : String -> GlobalDef -> Bool
isCrashCapableLib modStr gdef =
  not (isTrustedTotal gdef)
  || elem modStr ["Prelude.Num", "Data.Buffer", "Array.Core", "Array.LArray",
                  "Data.Vect", "Control.Monad.Identity", "Prelude.Uninhabited"]

isPrimScalarTy : Ty -> Bool
isPrimScalarTy (TInt _ _) = True
isPrimScalarTy TF64       = True
isPrimScalarTy TChar      = True
isPrimScalarTy TStr       = True
isPrimScalarTy TBig       = True
isPrimScalarTy TBool      = True
isPrimScalarTy _          = False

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

mutual
  cbs : LowerCallbacks
  cbs = MkCallbacks ensureFn (lowerExpr cbs) (lowerTail cbs)

  ensureFn : FC -> Name -> List StaticArg -> LowerM FnInfo
  ensureFn fc fullN staticArgs = do
    normStatics <- traverse (\case SAStatic True tm => SAStatic True <$> maskIndicesClosed False tm; other => pure other) staticArgs
    defs <- get Ctxt
    Just gdef <- lookupCtxtExact fullN defs.gamma
      | Nothing => failE (refuse RefUnsupported fc ("undefined function " ++ show fullN)
                            "ensure all referenced definitions are imported")
    st <- get LSt
    let fnInUser  = isUserFC st.userMods gdef.location
        modStr    = nameModuleString fullN
        effUserFc = if fnInUser then Nothing else if isUserFC st.userMods fc then Just fc else st.userCallFc
        locKey    = case (not fnInUser && isCrashCapableLib modStr gdef, effUserFc) of
                      (True, Just ufc) => "@" ++ show (fcToLoc ufc)
                      _                => ""
        key       = canonicalNameKey fullN ++ "[" ++ joinBy ";" (map showStaticArgKey normStatics) ++ "]" ++ locKey
    case lookup key st.fnMap of
      Just info => ok info
      Nothing => case checkPolymorphicGrowth fc fullN normStatics st.specStack of
        Left err => failE err
        Right () => case gdef.definition of
          PMDef _ pmArgs body =>
            bindL (classifyFnParams fc (length pmArgs) gdef.type normStatics) $ \(pClasses, retTyTerm) =>
              bindL (lowerTypeTerm fc retTyTerm) $ \retTy => do
              let rtParams = concatMap (\case PRuntime t m _ _ => [(t, m)]
                                              PStaticCap _ ts => map (\t => (t, Owned)) ts
                                              _ => []) pClasses
                  rootN = nameRoot fullN
                  badFromEq = modStr == "Decidable.Equality"
                              && (rootN == "primitiveEq" || rootN == "primitiveNotEq")
                              && case rtParams of ((t0, _) :: _) => not (isPrimScalarTy t0); [] => False
              if badFromEq
                then failE (refuse RefEscapeHatch (fromMaybe fc effUserFc)
                       "Decidable.Equality.FromEq reaches Builtin.believe_me on a non-primitive type"
                       "define DecEq by pattern matching instead of FromEq")
                else do
                  st1 <- get LSt
                  let fnIdx   = st1.nextFn
                      mangled = "idr_" ++ mangleIdent (show fullN) ++ "__f" ++ show fnIdx
                      info    = MkFnInfo fnIdx mangled rtParams retTy
                      curInfo = map (\a => (staticArgSize a, staticArgSubKey a)) normStatics
                      isCov   = case gdef.totality.isCovering of IsCovering => True; _ => False
                  when (st1.traceLower && mod (cast {to = Int} fnIdx) 1000 == 0) $
                    coreLift (ignore $ fPutStrLn stderr ("[trace] fn#" ++ show fnIdx ++ " sums=" ++ show st1.nextSum ++ " " ++ show fullN))
                  put LSt ({ nextFn := S fnIdx, fnMap $= insert key info
                           , specStack $= ((fullN, curInfo) ::), inUserCode := fnInUser
                           , curModName := modStr, userCallFc := effUserFc, inCovering := isCov
                           , curFnTy := Just gdef.type, curFnArity := length pmArgs
                           } st1)
                  let (paramUids, b0) = initFnBuilder mangled rtParams retTy
                      bodyFc = if gdef.location == EmptyFC then fc else gdef.location
                  res <- walkTree body (\leaf, tree =>
                    lowerTree cbs bodyFc (isTrustedTotal gdef) leaf (bindPmArgs pmArgs pClasses paramUids) tree (TargetReturn retTy) b0)
                  st2 <- get LSt
                  put LSt ({ specStack := drop 1 st2.specStack, inUserCode := st1.inUserCode
                           , curModName := st1.curModName, userCallFc := st1.userCallFc, inCovering := st1.inCovering
                           , curFnTy := st1.curFnTy, curFnArity := st1.curFnArity
                           } st2)
                  case res of
                    Left err => failE err
                    Right (termOp, termSrcs, termArg, bFin) => do
                      st3 <- get LSt
                      put LSt ({ fnGraphs $= insert (cast fnIdx) (finishRoot termOp termSrcs termArg bFin) } st3)
                      ok info
          ForeignDef _ _ => failE (refuse RefForeign fc ("foreign declaration " ++ show fullN ++ " is forbidden")
                              "foreign C/Scheme declarations are not supported; use pure Idris or supported runtime primitives")
          ExternDef _    => failE (refuse RefForeign fc ("extern declaration " ++ show fullN ++ " is forbidden")
                              "external host declarations are not supported")
          Hole {}        => failE (refuse RefElaboration fc ("unsolved hole " ++ show fullN)
                              "fill all program holes before compilation")
          _              => failE (refuse RefUnsupported fc ("cannot compile non-function definition " ++ show fullN)
                              "ensure called definitions have executable pattern-matching bodies")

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
    mutParts t@(TIORef e)   = t :: mutParts e
    mutParts t@(TIOArray e) = t :: mutParts e
    mutParts (TArray _ e)   = mutParts e
    mutParts (TMemo e)      = mutParts e
    mutParts _              = []

    tyChildren : IntMap (List Ty) -> Ty -> List Ty
    tyChildren _  (TSum sid)     = maybe [] (concatMap (.fieldTys) . (.ctors)) (lookup (cast sid) sumInfos)
    tyChildren cc (TClosure cid) = fromMaybe [] (lookup (cast cid) cc)
    tyChildren _  (TIORef e)     = [e]
    tyChildren _  (TIOArray e)   = [e]
    tyChildren _  (TArray _ e)   = [e]
    tyChildren _  (TMemo e)      = [e]
    tyChildren _  _              = []

    findPath : IntMap (List Ty) -> Ty -> List Ty -> List Ty -> Either (List Ty) (List Ty)
    findPath cc target vis curPath = go (tyChildren cc (fromMaybe target (head' curPath))) vis
      where
        go : List Ty -> List Ty -> Either (List Ty) (List Ty)
        go [] seen = Left seen
        go (c :: cs) seen =
          if c == target then Right (c :: curPath)
          else if elem c seen then go cs seen
          else case findPath cc target (c :: seen) (c :: curPath) of
                 Right p    => Right p
                 Left seen' => go cs seen'

    checkRoots : IntMap (List Ty) -> List Ty -> Either FrontErr ()
    checkRoots _ [] = Right ()
    checkRoots cc (m :: ms) =
      let elemTy = case m of TIORef e => e; TIOArray e => e; other => other in
      case findPath cc m [elemTy] [elemTy] of
        Right cycPath =>
          let names = nubBy (==) (mapMaybe (\case TSum sid => map (show . (.tyName)) (lookup (cast sid) sumInfos); _ => Nothing) cycPath)
              label = if isNil names then show m else joinBy ", " names
          in Left (refuse RefCycle fc ("reference cycle through mutable cell involving " ++ label)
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
          st0 = MkLowerState buf 0 empty empty 0 empty empty 0 empty empty [] (mainMod :: buildMods) True "" Nothing empty empty Nothing False Nothing False False doTrace Nothing 0
      ls <- newRef LSt st0
      bindL (ensureFn mainDef.location mainName []) $ \mainInfo => do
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
