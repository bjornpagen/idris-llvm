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
import Front.Worker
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

export
issueProviders : {auto c : Ref Ctxt Defs} ->
                 (inputs : BuildInputs) -> (world : CheckedWorld) ->
                 Core (Either FrontErr (Providers KnownFn world inputs.leaves))
issueProviders inputs world = do
  defs <- get Ctxt
  let userMods = worldRoot world :: map Builtin.fst (worldLocalSources world)
      hooks = foldlNames (\acc, n, _ => maybe acc (\k => (n, k, hookPolicy k) :: acc) (classifyKnownFn n)) [] defs.gamma.resolvedAs
      rustLeaves = concatMap (.leaves) (maybe [] (.providers) inputs.bindings)
  sealProviders world inputs.leaves rustLeaves userMods hooks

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

unzipAll : {0 p : a -> Type} -> (xs : List (Subset a p)) -> Subset (List a) (All p)
unzipAll [] = Element [] []
unzipAll (Element x px :: rest) = let Element ys pys = unzipAll rest in Element (x :: ys) (px :: pys)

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
           Core (Either FrontErr (List (FnInfo, List ClosHandle, Ty)))
    more [] = ok []
    more ((op ** owner) :: rest) =
      bindL (specialize world bds rw False (opDef op) owner Signature fc Nothing LNil []) $ \info =>
      bindL (resultGroups fc info.retTy) $ \args =>
        map (map ((info, args) ::)) (more rest)

-- Share the exact spine between the cycle check and graph admission.
share : (x : a) -> Subset a (\v => v = x)
share x = Element x Refl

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
      Yes localRoot <- pure (decEq (producerModule owner == worldRoot world) True)
        | No _ => failE (refuse RefUnsupported mainDef.location "entry belongs to a dependency" "define it in the root module")
      Right () <- traceCore "front.audit_source" "front" [] (bindL (auditSource world mainDef) $ \() => case entry of
        Library {} => ok ()
        Program => auditMain mainMod (declarationName owner) mainDef)
        | Left err => failE err
      let buildMods = map Builtin.fst (worldLocalSources world)
      bds <- newRef Bds (the (SortedMap FnId (Subset BuiltBody (Accounted world))) SortedMap.empty)
      let addSupport : (b : BuiltBody) -> (0 acc : SupportBody world b) -> Core ()
          addSupport body acc = update Bds (SortedMap.insert (bodyGraph body).fnId (Element body (supportReceipt acc)))
      ls <- newRef LSt (initialLowerState world buf (mainMod :: buildMods) doTrace inputs.leaves providers addSupport)
      Right rwRules <- resolveAndAdmitRules intent.rules
        | Left rej => failE (refuse RefUnsupported mainDef.location
                               ("checked rewrite rule rejected: " ++ show rej)
                               "fix or remove the invalid --rewrite-rule declaration")
      rw <- newRef RW (initRewriteSession (if intent.improve then rwRules else emptyRuleSet))
      bindL (traceCore "front.specialize" "front" [] $
             specialize world bds rw (executes (entryImage entry)) mainDef owner RootBody mainDef.location Nothing LNil []) $ \(Element worker source) =>
        bindL (traceCore "front.adapters" "front" [] (adapters world bds rw mainDef.location entry worker)) $ \plan =>
        bindL (traceCore "front.poly_sites" "front" [] (lowerPendingPolySites world bds rw)) $ \() =>
        bindL (traceCore "front.audit_lowered" "front" [] (pure (auditAfterLowerWorld world mainDef))) $ \() =>
        traceCore "front.admit" "front" [] $ do
          stFin <- get LSt
          recorded <- get Bds
          let Element support workers = unzipAll (values recorded)
          when doTrace $ coreLift (ignore $ fPutStrLn stderr ("[trace] lowered " ++ show stFin.nextFn.size ++ " fns, " ++ show (registryNextSum stFin.sumReg) ++ " sums"))
          Right (Element (wrappers, end) made) <- pure (checkE (wrap mainDef.location worker plan stFin.nextFn))
            | Left err => failE err
          Just signatures <- pure (closureSignatures stFin.closTable)
            | Nothing => failE (ErrInternal (bodyGraph (head wrappers)).fnName Misfit)
          Just (Because targets) <- pure (findAttached (worker :: support) plan)
            | Nothing => failE (ErrInternal path Misfit)
          let finSums = sumInfosMap stFin.sumReg
              allSums = map (\si => (si.sumId, map (.fieldTys) si.ctors)) (values finSums)
          let Element bodies listed = share (worker :: (support ++ forget wrappers))
          let Element attrPlan attrPlanned = share (assembledPlan bodies)
          let Element allFns exact = share (applyPlan attrPlan)
          when doTrace $ coreLift (ignore $ fPutStrLn stderr "[trace] checking mutable cycles")
          case checkMutableCycles entry mainDef.location finSums allFns of
            Left err => failE err
            Right () =>
              pure (admitTranslation inputs.leaves world (execution inputs) (entryImage entry) path owner localRoot
                                        worker source support (workerReceipt source :: workers) plan targets
                                        stFin.nextFn wrappers bodies attrPlan
                                        (MkUIRModule (map (\w => (bodyGraph w).fnId) wrappers) end allSums signatures allFns)
                                        made Refl listed attrPlanned exact)
