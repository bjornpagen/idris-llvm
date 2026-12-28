-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pre/post-lowering user-module audit and transitive proof-totality check.
module Front.Lower.Audit

import Core.Binary
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Termination
import Core.TT
import Core.TT.Primitive
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.RelParam
import Front.Lower.State
import Front.Prims.Hooks
import Front.Prims.Types
import Idris.Snapshot
import Idris.Syntax.Pragmas
import Libraries.Data.NameMap
import Libraries.Data.WithDefault
import Parser.Lexer.Pragma
import UOp.Id

%default covering

-- `%pair` is one: proof search applies the projections it names unchecked.
isForbiddenPragma : KwPragma -> Bool
isForbiddenPragma k = k `elem` [KwBuiltin, KwExtern, KwForeign, KwInline, KwNoInline,
                                KwPair, KwSpec, KwTCInline, KwTransform, KwUnsafe]

namesHatch : String -> Bool
namesHatch name = name `elem` ["prim__believe_me", "believe_me", "prim__crash", "idris_crash",
                               "assert_total", "assert_smaller", "assert_linear"]

unsolvedHole : Ident -> FC -> Either FrontErr ()
unsolvedHole hId hLoc =
  Left (refuse RefEscapeHatch hLoc ("unsolved hole ?" ++ show hId) "fill all program holes before compilation")

checkSource : FC -> List PragmaUse -> SourceSpelling -> Either FrontErr ()
checkSource _ ps sp = case find (\p => isForbiddenPragma p.kind) ps of
  Just (MkPragmaUse k loc) => Left (refuse RefPragma loc ("%" ++ spelling k ++ " pragma is forbidden in user code")
                                  "remove backend or unsafe pragmas from user modules")
  Nothing => case sp.holes of
    (h,fc) :: _ => unsolvedHole h fc
    [] => Right ()

checkEscapes : FC -> SourceSpelling -> Either FrontErr ()
checkEscapes fc sp = case find (\i => namesHatch i.text) sp.identifiers of
  Nothing => Right ()
  Just i => let shown = if isPrefixOf "prim__" i.text then i.text else "Builtin." ++ i.text in
            Left (refuse RefEscapeHatch fc ("escape hatch " ++ shown ++ " is forbidden in user code")
                    "remove unchecked casts, crashes, and totality assertions")

-- A freshly parsed root has its own spelling. A reloaded root is among
-- the local imports, in the order the context records them.
auditLoadedWith : (FC -> List PragmaUse -> SourceSpelling -> Either FrontErr ()) ->
                  FC -> Defs -> Either FrontErr ()
auditLoadedWith f fc defs = do
  f fc defs.pragmaUses defs.sourceSpelling
  go defs.allImported
  where
    go : List Loaded -> Either FrontErr ()
    go [] = Right ()
    go (l :: ls) = case l.localSource of
      Nothing => go ls
      Just (ps, sp) => do
        f (MkFC (PhysicalIdrSrc l.ident) (0, 0) (0, 0)) ps sp
        go ls

mainFcOf : ModuleIdent -> GlobalDef -> FC
mainFcOf mainMod mainDef = if mainDef.location == EmptyFC then MkFC (PhysicalIdrSrc mainMod) (0, 0) (0, 0) else mainDef.location

export
auditMain : {auto c : Ref Ctxt Defs} -> ModuleIdent -> Name -> GlobalDef -> Core (Either FrontErr ())
auditMain mainMod mainName mainDef = do
  defs <- get Ctxt
  let mainFc = mainFcOf mainMod mainDef
  mainIdent <- intern "main"
  visMains <- lookupCtxtName (UN (Basic mainIdent)) defs.gamma
  fullMains <- traverse (\(n, _, gd) => (\fn => (fn, gd.visibility)) <$> toFullNames n) visMains
  let uniqMains = nubBy (==) (mapMaybe (\(fn, vis) =>
        if fn == mainName || collapseDefault vis /= Private then Just fn else Nothing) fullMains)
  if length uniqMains > 1
    then pure (Left (refuse RefProgram mainFc ("ambiguous entry point main: " ++ joinBy ", " (map show uniqMains))
               "hide or rename imported main definitions so only Main.main is visible"))
    else do
      normMainTy <- normaliseHead mainDef.type
      let isIO = case fst (unwindApp normMainTy) of
                   Ref _ (TyCon _) tn => classifyTyConName tn == Just STIO
                   _ => False
      pure (if isIO then Right ()
            else Left (refuse RefProgram mainFc ("main must be an IO action, got " ++ show normMainTy) "give main the type IO ()"))

||| Post-lowering audit catching erased-only escape hatches in user source.
export
auditAfterLower : {auto c : Ref Ctxt Defs} -> ModuleIdent -> GlobalDef -> Core (Either FrontErr ())
auditAfterLower mainMod mainDef = do
  defs <- get Ctxt
  pure (auditLoadedWith (\fc, _, sp => checkEscapes fc sp) (mainFcOf mainMod mainDef) defs)

-- The checked tree keeps calls in erased arguments. Audit its references
-- and the signature of every local declaration, including private imports.
export
auditSource : {auto c : Ref Ctxt Defs} -> ModuleIdent -> GlobalDef -> Core (Either FrontErr ())
auditSource mainMod mainDef = do
  defs <- get Ctxt
  Right () <- pure (auditLoadedWith checkSource (mainFcOf mainMod mainDef) defs) | Left err => pure (Left err)
  Nothing <- externalHole defs | Just (h,fc) => pure (unsolvedHole h fc)
  names <- for (mapMaybe (\l => map (const l.ident) l.localSource) defs.allImported) $ \m => do
    file <- moduleFile defs.files defs.gamma.idents !(settledFile defs.files EmptyFC m)
    pure (map fst file.definitions)
  audit defs (savedNames defs ++ concat names)
  where
    forbidden : FC -> Name -> Maybe FrontErr
    forbidden fc n = do
      FnHook (HookRefuse k pre suf how) <- classifyKnownFn n | _ => Nothing
      let err = Just (refuse k fc (pre ++ show n ++ suf) how)
      case k of RefThreads => err; RefFinalizer => err; _ => Nothing

    audit : Defs -> List Name -> Core (Either FrontErr ())
    audit _ [] = pure (Right ())
    audit defs (n :: ns) = do
      Just gd <- lookupCtxtExact n defs.gamma | Nothing => throw (UndefinedName EmptyFC n)
      let Just sig = signatureRefs gd | Nothing => throw (InternalError ("cannot resolve signature of " ++ show n))
      deps <- case (gd.definition, gd.refersToM) of
        (PMDef _ _ body, Nothing) => keys . CaseTree.addRefs (NS builtinNS (knownUN Kassert_total)) empty <$> treeOf body
        _ => pure (map fst (refersTo gd))
      refs <- traverse toFullNames (deps ++ sig)
      case mapMaybe (forbidden gd.location) refs of
        [] => audit defs ns
        e :: _ => pure (Left e)

||| Shared covering driver for the single world-indexed, resumable
||| `Front.Builder` proof-closure auditor. Settles ONLY the exact `Unchecked`
||| dependency requested by `ClosureNeedsCheck` and resumes the same ledger.
export
driveProofClosure : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                    {auto ls : Ref LSt (LowerState world)} ->
                    (roots : List (DeclHandle world)) ->
                    Core (Maybe (TrustedClosure world roots))
driveProofClosure roots = do
  st <- get LSt
  let startFn : ProofClosureLedger world -> (rs : List (DeclHandle world)) -> Core (ClosureStep world rs)
      startFn = replace {p = \w => ProofClosureLedger w -> (rs : List (DeclHandle w)) -> Core (ClosureStep w rs)}
                        st.worldEq (startProofClosure st.checkedWorld)
  rawStep <- startFn st.closureLedger roots
  loop rawStep
  where
    loop : {0 rs : List (DeclHandle world)} -> ClosureStep world rs -> Core (Maybe (TrustedClosure world rs))
    loop (ClosureTrusted ledger' cert) = do
      update LSt { closureLedger := ledger' }
      pure (Just cert)
    loop (ClosureRejected ledger' _) = do
      update LSt { closureLedger := ledger' }
      pure Nothing
    loop (ClosureNeedsCheck fc nm pend) = do
      ignore (checkTotal fc nm)
      st <- get LSt
      let resumeFn : {0 rs' : List (DeclHandle world)} -> PendingClosure world rs' -> Core (ClosureStep world rs')
          resumeFn = replace {p = \w => {0 rs' : List (DeclHandle w)} -> PendingClosure w rs' -> Core (ClosureStep w rs')}
                             st.worldEq (resumeProofClosure st.checkedWorld)
      rawNext <- resumeFn pend
      loop rawNext

||| Trust a complete proof only when its entire reference closure is
||| total, covering, strictly positive, and escape-hatch-free in `world`.
export
isProofTermTrusted : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                     {auto ls : Ref LSt (LowerState world)} -> ClosedTerm -> Core Bool
isProofTermTrusted tm = do
  st <- get LSt
  Just rawRoots <- resolveProofTermRoots st.checkedWorld tm | Nothing => pure False
  let roots = withWorldEq st {p = \w => List (DeclHandle w)} rawRoots
  isJust <$> driveProofClosure roots

-- A builtin must present the same evidence as a local definition. Its
-- name can force a refusal, never select an operand or the cast direction.
export total
requiresPassage : Name -> Bool
requiresPassage (NS ns (UN (Basic ident))) =
  ns == builtinNS && (ident.text == "rewrite__impl" || ident.text == "replace")
requiresPassage _ = False

export total
isAnyEqTyCon : Name -> Bool
isAnyEqTyCon n = elem n [NS builtinNS (knownUN KEqual), NS builtinNS (knownUN KHomoEq),
                         NS builtinNS (knownUN KHeteroEq)]

-- Ordinary identities need no new boundary. Compare in the telescope,
-- before closing the application could merge two unknown indices.
total
candidate : Scope -> ClosedTerm -> Maybe (Nat, Passage)
candidate args ty = go [] Nothing args ty
  where
    go : (bs : Scope) -> Maybe (Var bs, Term bs) -> Scope -> Term bs -> Maybe (Nat, Passage)
    go bs (Just (v, src)) [] dst = toMaybe (not (sameIndex Transporting src dst))
      (minus (length bs) (S v.varIdx), Transfer bs v src dst)
    go bs held (_ :: ps) (Bind _ x (Pi _ q _ dom) sc) =
      if isErased q then go (x :: bs) (map (\(v,t) => (Var.later v, weaken t)) held) ps sc
      else case held of
        Nothing => go (x :: bs) (Just (MkVar First, weaken dom)) ps sc
        Just _ => Nothing
    go _ _ _ _ = Nothing

-- Static producer discovery must not look through a checked move.
export total
forwardsPayload : Scope -> ClosedTerm -> Term vs -> Bool
forwardsPayload args ty (Local _ _ i _) = maybe False ((== i) . fst) (candidate args ty)
forwardsPayload _ _ _ = False

-- A direct variable under a sole, exhaustive erased split still denotes
-- that argument. Never promote a failed split check to an ordinary call.
projection : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
             {0 t : Scoped} -> Leaves t -> Passage -> Nat -> Nat -> CaseTree' t vs -> Core (Maybe Passage)
projection leaf path offset atArg (STerm _ rhs) = do
  Local _ _ i _ <- leafTerm leaf rhs | _ => pure Nothing
  pure (toMaybe (i == offset + atArg) path)
projection leaf path offset atArg (Case i _ ty [ConCase cn tag args sc]) = do
  False <- pure (i == offset + atArg) | True => pure Nothing
  Just p <- projection leaf path (offset + length args) atArg sc | Nothing => pure Nothing
  let bad : Core (Maybe Passage)
      bad = pure (Just UnverifiedTransfer)
  Just d <- constructorDecl cn | Nothing => bad
  Just parent <- pure d.resultFamily | Nothing => bad
  Ref _ _ tn <- getFn <$> leafTerm leaf ty | _ => bad
  head <- toFullNames tn
  True <- pure (parent == head || (parent == NS builtinNS (knownUN KEqual) && isBuiltinEq head)) | False => bad
  True <- pure (tag == d.ctorTag && length args == d.ctorArity) | False => bad
  Just (TCon _ _ _ flags _ (Just [only]) _) <- lookupDefExact parent (!(get Ctxt)).gamma | _ => bad
  True <- pure (not flags.external && !(toFullNames only) == d.fullCtor) | False => bad
  pure (Just p)
projection _ _ _ _ _ = pure Nothing

-- A signature can suggest a carrier crossing. Its structural law still
-- needs the actual operand at each call.
carrierShape : {0 ws : Scope} -> Nat -> Nat -> Maybe Nat -> Maybe Nat -> Term ws -> Maybe (Name, BoundaryDirection)
carrierShape ar d a n (Bind _ _ (Pi _ rig _ dom) sc) =
  if isErased rig && isSeqTypeTerm dom && isNothing a then carrierShape ar (S d) (Just d) n sc
  else if isErased rig && isSeqNatTy dom && isNothing n then carrierShape ar (S d) a (Just d) sc
  else do
    guard (not (isErased rig || isLinear rig) && S d == ar)
    i <- a
    case n of
      Just j => do
        (Ref _ (TyCon _) f, _) <- pure (unwindApp (stripWrap dom)) | _ => Nothing
        toMaybe (isSeqFamilyApp f d i j dom && isSeqUnaryTyApp seqListN ar i sc) (f, ToCarrier)
      Nothing => do
        (Ref _ (TyCon _) f, [t, _]) <- pure (unwindApp (stripWrap sc)) | _ => Nothing
        toMaybe (isSeqUnaryTyApp seqListN d i dom && isSeqLocalPos ar i t) (f, FromCarrier)
carrierShape _ _ _ _ _ = Nothing

export
callShape : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
            Name -> GlobalDef -> Core (Maybe (Name, BoundaryDirection), Maybe Passage)
callShape name gd = cachedNameMap (.callShapes) (\f, s => { callShapes $= f } s) name $ do
  PMDef _ args body <- pure gd.definition | _ => pure (Nothing, Nothing)
  ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
  let ar = length args
      dir = if ar == 2 || ar == 3 then carrierShape ar 0 Nothing Nothing ty else Nothing
      ordinary = (dir, toMaybe (requiresPassage name) UnverifiedTransfer)
  Just (i, path) <- pure (candidate args ty) | Nothing => pure ordinary
  Just p <- walkTree body (\leaf => projection leaf path 0 i) | Nothing => pure ordinary
  pure (dir, Just p)

export
passage : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
          Name -> GlobalDef -> Core (Maybe Passage)
passage name gd = snd <$> callShape name gd

export
checksPayload : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Name -> GlobalDef -> Core Bool
checksPayload n gd = isJust <$> passage n gd

-- All three terms live in the caller's scope. In particular, a dynamic
-- limit can refer to a real local instead of a closed placeholder.
export total
crossing : Passage -> List (Term vs) -> Maybe (Term vs, Term vs, Term vs)
crossing (Transfer bs v src dst) args = do
  (env, []) <- substEnvFor bs (reverse args) | _ => Nothing
  pure (instantiateAll env src, Core.TT.Subst.Var.index env v, instantiateAll env dst)
crossing UnverifiedTransfer _ = Nothing

-- Integer and Nat share a carrier. Only the inclusion into Integer is free.
export
integerToNat : ClosedTerm -> ClosedTerm -> Bool
integerToNat (PrimVal _ (PrT IntegerType)) (Ref _ (TyCon _) n) = classifyTyConName n == Just STNat
integerToNat _ _ = False

-- natToFin checks both ends of the range and returns Nothing on failure.
-- Fuse that check only with an immediate, proven single-operand projection.
export
finiteInput : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
              LocalEnv vs -> Term vs -> Core (Term vs)
finiteInput env arg = do
  (Ref _ Func n, args) <- pure (unwindApp arg) | _ => pure arg
  full <- toFullNames n
  Just call <- fileCall full | Nothing => pure arg
  Nothing <- pure call.selection | Just _ => pure arg
  Just path <- passage full call.callee | Nothing => pure arg
  Just (src, value, dst) <- pure (crossing path args) | Nothing => pure arg
  s <- normaliseHead (substStaticEnv env src)
  d <- normaliseHead (substStaticEnv env dst)
  pure (if integerToNat s d then value else arg)

-- Recognize witnesses whose only constructor identifies two indices,
-- including user-defined equalities. A normal erased parameter transports
-- nothing, even when supplied by a partial definition.
transportSite : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                FC -> GlobalDef -> List (Term vars) -> LocalEnv vars -> Core (Maybe Origin)
transportSite fc gd args env = go gd.type args
  where
    same : Term vs -> Bool
    same (Bind _ _ (Pi {}) sc) = same sc
    same (App _ (App _ _ x) y) = x == y
    same _ = False

    family : Term vs -> Core Bool
    family dom = do
      Ref _ _ tn <- pure (fst (unwindApp dom)) | _ => pure False
      if isAnyEqTyCon !(toFullNames tn) then pure True else do
        defs <- get Ctxt
        Just (TCon _ _ _ _ _ (Just [only]) _) <- lookupDefExact tn defs.gamma | _ => pure False
        Just ctor <- lookupCtxtExact only defs.gamma | _ => pure False
        pure (same ctor.type)

    result : Term vs -> Term vs -> Term vs -> Bool
    result x y (Bind _ _ (Pi {}) sc) = result (weaken x) (weaken y) sc
    result x y ty = any (\a => x == a || y == a) (snd (unwindApp ty))

    go : {0 vs : Scope} -> Term vs -> List (Term vars) -> Core (Maybe Origin)
    go (Bind _ _ (Pi _ rig _ dom@(App _ (App _ _ x) y)) sc) (a :: rest) = do
      if isErased rig && x /= y && result (weaken x) (weaken y) sc then do
        st <- get LSt
        if not (isUserFC st.userMods fc) then pure Nothing else do
          let prf = substStaticEnv env a
          Ref _ Func _ <- pure (fst (unwindApp prf)) | _ => go sc rest
          if not !(family dom) then go sc rest
            else if !(isProofTermTrusted prf) then go sc rest
                 else pure (Just (Transport (fcToLoc fc)))
       else go sc rest
    go (Bind _ _ (Pi {}) sc) (_ :: rest) = go sc rest
    go _ _ = pure Nothing

-- A rewrite can return an existing value without emitting a call. An
-- existing value stays unmarked when only the function result is retyped.
export
noteTransport : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                (m : CallDest) -> FC -> GlobalDef -> List (Term vars) -> LocalEnv vars ->
                CallOut m -> Core (Either FrontErr (CallOut m))
noteTransport m fc gd args env result = do
  Just (Transport loc) <- transportSite fc gd args env | _ => ok result
  case m of
    DestExpr => let (u, b) = result in ok (u, remember (Transport loc) u b)
    DestTail => let (exit, b) = result in
      if returnsFromFn b then ok (exit, rememberResult (ReturnedTransport loc) b)
      else case exit of
        YieldValue u => ok (exit, remember (Transport loc) u b)
        _ => ok result
