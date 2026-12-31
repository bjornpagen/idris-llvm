-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pre/post-lowering user-module audit and transitive proof-totality check.
module Front.Lower.Audit

import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.TT
import Core.TT.Primitive
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedSet
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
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

unsolvedHole : Ident -> FC -> Either FrontErr ()
unsolvedHole hId hLoc =
  Left (refuse RefEscapeHatch hLoc ("unsolved hole ?" ++ show hId) "fill all program holes before compilation")

refuseUnfinished : List PragmaUse -> SourceSpelling -> Either FrontErr ()
refuseUnfinished ps sp = case find (\p => isForbiddenPragma p.kind) ps of
  Just (MkPragmaUse k loc) => Left (refuse RefPragma loc ("%" ++ spelling k ++ " pragma is forbidden in user code")
                                  "remove backend or unsafe pragmas from user modules")
  Nothing => case sp.holes of
    (h,fc) :: _ => unsolvedHole h fc
    [] => Right ()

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

-- An escape hatch a term of the program refers to, and where. A name of the
-- program's own that is spelled alike is none, and one in a library's body
-- the checker unfolded here is the library's.
hatchUses : (spelt : List Ident) -> (written : FC -> Bool) -> Term vs -> List (Name, FC)
hatchUses spelt written = go
  where
    isHatch : Name -> Bool
    isHatch (NS ns (UN (Basic i))) = ns == builtinNS && elem i spelt
    isHatch (UN (Basic i)) = elem i spelt
    isHatch _ = False

    go : Term us -> List (Name, FC)
    go (Ref fc _ n) = if isHatch n && written fc then [(n, fc)] else []
    go (Meta _ _ _ args) = concatMap go args
    go (Bind _ _ b sc) = foldMap go b ++ go sc
    go (App _ f a) = go f ++ go a
    go (As _ _ _ p) = go p
    go (TDelayed _ _ t) = go t
    go (TDelay _ _ ty t) = go ty ++ go t
    go (TForce _ _ t) = go t
    go _ = []

||| Refuse an escape hatch no lowered code met, in the definition that uses it.
||| One that elaboration erased from every definition is refused where the
||| source first spells it.
export
auditAfterLowerWorld : {auto c : Ref Ctxt Defs} -> CheckedWorld -> Core (Either FrontErr ())
auditAfterLowerWorld world = case concatMap (\(_, _, sp) => sp.hatches) sources of
  [] => pure (Right ())
  spelt@((i, fc) :: _) => do
    uses <- traverse (usesOf (map fst spelt) . fst) !(localDeclarations world)
    let shown = if isPrefixOf "prim__" i.text then i.text else "Builtin." ++ i.text
        (hatch, at) = maybe (shown, fc) (mapFst show) (head' (concat uses))
    pure (Left (refuse RefEscapeHatch at ("escape hatch " ++ hatch ++ " is forbidden in user code")
                  "remove unchecked casts, crashes, and totality assertions"))
  where
    sources : List (ModuleIdent, List PragmaUse, SourceSpelling)
    sources = worldLocalSources world

    usesOf : List Ident -> GlobalDef -> Core (List (Name, FC))
    usesOf spelt gd = do
      let found : {0 us : Scope} -> Term us -> Core (List (Name, FC))
          found tm = hatchUses spelt (isUserFCSet (SortedSet.fromList (map fst sources))) <$> toFullNames tm
          inTree : {0 t : Scoped} -> {0 us : Scope} -> Leaves t -> CaseTree' t us -> Core (List (Name, FC))
          inTree leaf (STerm _ rhs) = leafTerm leaf rhs >>= found
          inTree leaf (Case _ _ _ alts) = concat <$> traverse (\alt => withAltTree 0 alt (\_, sc => inTree leaf sc)) alts
          inTree _ _ = pure []
      signature <- found gd.type
      body <- case gd.definition of
        PMDef _ _ tree => walkTree tree inTree
        _ => pure []
      pure (signature ++ body)

-- The checked tree keeps calls in erased arguments. Audit its references
-- and the signature of every local declaration, including private imports.
export
auditSource : {auto c : Ref Ctxt Defs} -> CheckedWorld -> Core (Either FrontErr ())
auditSource world = do
  defs <- get Ctxt
  Right () <- pure (Prelude.traverse_ (\(_, ps, sp) => refuseUnfinished ps sp) (worldLocalSources world)) | Left err => pure (Left err)
  Nothing <- externalHole ({ externalHoleSites := worldExternalHoles world } defs)
    | Just (h,fc) => pure (unsolvedHole h fc)
  decls <- localDeclarations world
  audit (map fst decls)
  where
    forbidden : FC -> Name -> Maybe FrontErr
    forbidden fc n = do
      FnHook (HookRefuse k pre suf how) <- classifyKnownFn n | _ => Nothing
      let err = Just (refuse k fc (pre ++ show n ++ suf) how)
      case k of RefThreads => err; RefFinalizer => err; _ => Nothing

    audit : List GlobalDef -> Core (Either FrontErr ())
    audit [] = pure (Right ())
    audit (gd :: gds) = do
      let Just sig = signatureRefs gd | Nothing => throw (InternalError ("cannot resolve signature of " ++ show gd.fullname))
      deps <- case (gd.definition, gd.refersToM) of
        (PMDef _ _ body, Nothing) => keys . CaseTree.addRefs (NS builtinNS (knownUN Kassert_total)) empty <$> treeOf body
        _ => pure (map fst (refersTo gd))
      refs <- traverse toFullNames (deps ++ sig)
      case mapMaybe (forbidden gd.location) refs of
        [] => audit gds
        e :: _ => pure (Left e)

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
      (minus (length bs) (S (varIdx v)), Transfer bs v src dst)
    go bs held (_ :: ps) (Bind _ x (Pi _ q _ dom) sc) =
      if isErased q then go (x :: bs) (map (\(v,t) => (Var.later v, weaken t)) held) ps sc
      else case held of
        Nothing => go (x :: bs) (Just (Var.first, weaken dom)) ps sc
        Just _ => Nothing
    go _ _ _ _ = Nothing

-- Static producer discovery must not look through a checked move.
export total
forwardsPayload : Scope -> ClosedTerm -> Term vs -> Bool
forwardsPayload args ty (Local _ _ i) = maybe False ((== ixNat i) . fst) (candidate args ty)
forwardsPayload _ _ _ = False

-- A direct variable under a sole, exhaustive erased split still denotes
-- that argument. Never promote a failed split check to an ordinary call.
projection : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
             {0 t : Scoped} -> Leaves t -> Passage -> Nat -> Nat -> CaseTree' t vs -> Core (Maybe Passage)
projection leaf path offset atArg (STerm _ rhs) = do
  Local _ _ i <- leafTerm leaf rhs | _ => pure Nothing
  pure (toMaybe (ixNat i == offset + atArg) path)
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
projection leaf path offset atArg (Case i _ _ [DelayCase _ _ sc]) = do
  False <- pure (i == offset + atArg) | True => pure Nothing
  projection leaf path (offset + 2) atArg sc
projection _ _ _ _ _ = pure Nothing

export
passage : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
          Name -> GlobalDef -> Core (Maybe Passage)
passage name gd = cachedNameMap (.passages) (\f, s => { passages $= f } s) name $ do
  PMDef _ args body <- pure gd.definition | _ => pure Nothing
  ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
  let ordinary = toMaybe (requiresPassage name) UnverifiedTransfer
  Just (i, path) <- pure (candidate args ty) | Nothing => pure ordinary
  Just p <- walkTree body (\leaf => projection leaf path 0 i) | Nothing => pure ordinary
  pure (Just p)

export
checksPayload : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Name -> GlobalDef -> Core Bool
checksPayload n gd = isJust <$> passage n gd

-- Integer and Nat share a carrier. Only the inclusion into Integer is free.
export
integerToNat : ClosedTerm -> ClosedTerm -> Bool
integerToNat (PrimVal _ (PrT IntegerType)) (Ref _ (TyCon _) n) = classifyTyConName n == Just STNat
integerToNat _ _ = False

-- natToFin consumes the full signed coordinate and checks both bounds.
-- Only an immediate, single-payload projection can share that check.
export
finCandidate : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
               LocalEnv vs -> Term vs -> Core (Term vs)
finCandidate env arg = do
  (Ref _ Func n, args) <- pure (unwindApp arg) | _ => pure arg
  name <- toFullNames n
  Just call <- fileCall name | Nothing => pure arg
  Nothing <- pure call.selection | Just _ => pure arg
  Just path <- passage name call.callee | Nothing => pure arg
  Just (src, value, dst) <- pure (crossing path args) | Nothing => pure arg
  from <- normaliseHead (substStaticEnv env src)
  to <- normaliseHead (substStaticEnv env dst)
  pure (if integerToNat from to then value else arg)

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
        if not (isUserFCSet st.userModSet fc) then pure Nothing else do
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
                CallOut m -> Core (CallOut m)
noteTransport DestExpr fc gd args env (u, b) = do
  Just (Transport loc) <- transportSite fc gd args env | _ => pure (u, b)
  pure (u, remember (Transport loc) u b)
noteTransport DestTail fc gd args env (YieldValue u, b) = do
  Just (Transport loc) <- transportSite fc gd args env | _ => pure (YieldValue u, b)
  pure (YieldValue u, if returnsFromFn b then rememberResult (ReturnedTransport loc) b else remember (Transport loc) u b)
noteTransport DestTail fc gd args env (exit, b) = do
  Just (Transport loc) <- transportSite fc gd args env | _ => pure (exit, b)
  pure (exit, if returnsFromFn b then rememberResult (ReturnedTransport loc) b else b)
