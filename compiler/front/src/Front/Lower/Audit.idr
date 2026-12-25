-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pre/post-lowering user-module audit and transitive proof-totality check.
module Front.Lower.Audit

import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Termination
import Core.TT
import Data.List
import Data.Maybe
import Data.String
import Front.Diag
import Front.Lower.Env
import Front.Lower.State
import Front.Prims.Types
import Idris.Syntax.Pragmas
import Libraries.Data.NameMap
import Libraries.Data.WithDefault
import Parser.Lexer.Pragma

%default covering

isForbiddenPragma : KwPragma -> Bool
isForbiddenPragma KwBuiltin   = True; isForbiddenPragma KwExport    = True; isForbiddenPragma KwExtern   = True
isForbiddenPragma KwForeign   = True; isForbiddenPragma KwInline    = True
isForbiddenPragma KwNoInline  = True; isForbiddenPragma KwNoMangle  = True; isForbiddenPragma KwRunElab  = True
isForbiddenPragma KwSpec      = True; isForbiddenPragma KwStart     = True; isForbiddenPragma KwTCInline = True
isForbiddenPragma KwTransform = True; isForbiddenPragma KwUnsafe    = True; isForbiddenPragma _          = False

escapeHatchDisplay : String -> Maybe String
escapeHatchDisplay "prim__believe_me" = Just "prim__believe_me"; escapeHatchDisplay "believe_me" = Just "Builtin.believe_me"
escapeHatchDisplay "prim__crash" = Just "prim__crash";           escapeHatchDisplay "idris_crash" = Just "Builtin.idris_crash"
escapeHatchDisplay "assert_total" = Just "Builtin.assert_total"; escapeHatchDisplay "assert_smaller" = Just "Builtin.assert_smaller"
escapeHatchDisplay "assert_linear" = Just "Builtin.assert_linear"; escapeHatchDisplay _ = Nothing

checkPragmaList : List PragmaUse -> Either FrontErr ()
checkPragmaList [] = Right ()
checkPragmaList (MkPragmaUse k loc :: rest) =
  if isForbiddenPragma k
    then Left (refuse RefPragma loc ("%" ++ spelling k ++ " pragma is forbidden in user code")
                 "remove backend or unsafe pragmas from user modules")
    else checkPragmaList rest

unsolvedHole : Ident -> FC -> Either FrontErr ()
unsolvedHole hId hLoc =
  Left (refuse RefEscapeHatch hLoc ("unsolved hole ?" ++ show hId) "fill all program holes before compilation")

checkHolesAndFin : FC -> SourceSpelling -> Either FrontErr ()
checkHolesAndFin fallbackFc sp = case sp.holes of
  ((hId, hLoc) :: _) => unsolvedHole hId hLoc
  [] => go sp.identifiers
  where
    go : List Ident -> Either FrontErr ()
    go [] = Right ()
    go (idn :: rest) = case idn.text of
      "onCollectAny" => finErr; "onCollect" => finErr; "prim__onCollectAny" => finErr; "prim__onCollect" => finErr
      "makeMutex" => thrErr; "makeCondition" => thrErr; "mutexAcquire" => thrErr
      "mutexRelease" => thrErr; "conditionWait" => thrErr; "conditionSignal" => thrErr
      _ => go rest
      where
        finErr : Either FrontErr ()
        finErr = Left (refuse RefFinalizer fallbackFc ("GC finalizer Prelude.IO." ++ idn.text ++ " is forbidden in counted memory")
                   "remove finalizer registration; resources are released by reference counting")
        thrErr : Either FrontErr ()
        thrErr = Left (refuse RefThreads fallbackFc ("concurrency primitive System.Concurrency." ++ idn.text ++ " is not supported")
                   "remove System.Concurrency thread primitives")

checkEscapes : FC -> SourceSpelling -> Either FrontErr ()
checkEscapes fallbackFc sp = go sp.identifiers
  where
    go : List Ident -> Either FrontErr ()
    go [] = Right ()
    go (idn :: rest) = case escapeHatchDisplay idn.text of
      Just disp => Left (refuse RefEscapeHatch fallbackFc ("escape hatch " ++ disp ++ " is forbidden in user code")
                           "remove unchecked casts, crashes, and totality assertions")
      Nothing   => go rest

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

||| Every entry, including a library, runs the same source audit.
export
auditSource : {auto c : Ref Ctxt Defs} -> ModuleIdent -> GlobalDef -> Core (Either FrontErr ())
auditSource mainMod mainDef = do
  defs <- get Ctxt
  let mainFc = mainFcOf mainMod mainDef
      preCheck = \fc, ps, sp => checkPragmaList ps >> checkHolesAndFin fc sp
  Right () <- pure (auditLoadedWith preCheck mainFc defs) | Left err => pure (Left err)
  case !(externalHole defs) of
    Just (h, fc) => pure (unsolvedHole h fc)
    Nothing => pure (Right ())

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
      normMainTy <- normaliseTypeTerm mainDef.type
      let isIO = case fst (unwindApp normMainTy) of
                   Ref _ (TyCon _) tn => case splitLeaf tn of Just (_, i) => i == known KIO; Nothing => False
                   _ => False
      pure (if isIO then Right ()
            else Left (refuse RefProgram mainFc ("main must be an IO action, got " ++ show normMainTy) "give main the type IO ()"))

||| Post-lowering audit catching erased-only escape hatches in user source.
export
auditAfterLower : {auto c : Ref Ctxt Defs} -> ModuleIdent -> GlobalDef -> Core (Either FrontErr ())
auditAfterLower mainMod mainDef = do
  defs <- get Ctxt
  pure (auditLoadedWith (\fc, _, sp => checkEscapes fc sp) (mainFcOf mainMod mainDef) defs)

-- Closing over a runtime local leaves a placeholder. It contributes no
-- references, even when a total helper takes it as the proof argument.
completeProof : {0 vs : Scope} -> Term vs -> Bool
completeProof (Meta {}) = False
completeProof (Erased _ _) = False
completeProof (Bind _ _ b sc) = all completeProof b && completeProof sc
completeProof (App _ f a) = completeProof f && completeProof a
completeProof (As _ _ a t) = completeProof a && completeProof t
completeProof (TDelayed _ _ t) = completeProof t
completeProof (TDelay _ _ ty t) = completeProof ty && completeProof t
completeProof (TForce _ _ t) = completeProof t
completeProof (Local {}) = True
completeProof (Ref {}) = True
completeProof (PrimVal {}) = True
completeProof (TType {}) = True

||| Trust a complete proof only when its entire reference closure is
||| total, covering, strictly positive, and escape-hatch-free.
export
isProofTermTrusted : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> ClosedTerm -> Core Bool
isProofTermTrusted tm =
  if not (completeProof tm) then pure False else
    let refs = getRefs assertion tm in
    if any id (values refs) then pure False else checkAll (keys refs)
  where
    assertion : Name
    assertion = NS builtinNS (knownUN Kassert_total)

    markUntrusted : Name -> Core Bool
    markUntrusted k = update LSt { trustedMap $= insert k False } >> pure False

    -- Generated functions can still be unchecked. Failure to establish
    -- termination or positivity leaves the runtime check in place.
    checked : Name -> GlobalDef -> Core Bool
    checked fullN gd = do
      result <- case gd.totality.isTerminating of
        Unchecked => catch (checkTotal gd.location fullN) (\_ => pure Unchecked)
        t => pure t
      pure $ case result of IsTerminating => True; _ => False

    -- A name only `stated` in a type must end, or the type can prove anything.
    -- There a primitive ends, and an installed library's assertion is taken.
    trustedDef : (stated : Bool) -> LowerState -> Name -> GlobalDef -> NameMap Bool -> Core Bool
    trustedDef stated st fullN gd types =
      if gd.isEscapeHatch || (not stated || isUserFC st.userMods gd.location) && any id (values (refersTo gd) ++ values types) then pure False else
      case gd.definition of
        PMDef {} => case (gd.totality.isCovering, gd.refersToM) of
          (IsCovering, Just _) => checked fullN gd
          _ => pure False
        TCon {} => checked fullN gd
        DCon {} => pure (isTrustedTotal gd)
        Builtin BelieveMe => pure False
        Builtin Crash => pure False
        Builtin _ => pure (stated || isTrustedTotal gd)
        _ => pure False

    -- What types state waits at the end, so a name in both is met as a proof's.
    bfs : List (Bool, Name) -> NameMap () -> Core Bool
    bfs [] _ = pure True
    bfs ((stated, n) :: ns) seen = do
      fullN <- toFullNames n; st <- get LSt; defs <- get Ctxt
      let seen' = insert fullN () seen
          no = if stated then pure False else markUntrusted fullN
      case (lookup fullN seen, lookup fullN st.trustedMap) of
        (Just (), _) => bfs ns seen
        (_, Just True) => bfs ns seen'
        (_, known) => if not stated && isJust known then pure False else do
          Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => no
          let types = addRefs False assertion (getMetas gd.type) gd.type
          True <- trustedDef stated st fullN gd types | False => no
          bfs (map (stated,) (keys (refersTo gd)) ++ ns ++ map (True,) (keys types)) seen'

    checkAll : List Name -> Core Bool
    checkAll = allM $ \r => do
      fullR <- toFullNames r; st <- get LSt
      let Nothing = lookup fullR st.trustedMap | Just known => pure known
      ok <- bfs [(False, fullR)] empty
      update LSt { trustedMap $= insert fullR ok }; pure ok

public export
data RewriteKind = RwImpl | RwReplace

export
rewriteKind : Name -> Maybe RewriteKind
rewriteKind (NS ns (UN (Basic ident))) =
  if ns /= builtinNS then Nothing else case ident.text of
    "rewrite__impl" => Just RwImpl
    "replace" => Just RwReplace
    _ => Nothing
rewriteKind _ = Nothing

equalityHead : {auto c : Ref Ctxt Defs} -> Name -> Core Bool
equalityHead tn = do
  full <- toFullNames tn
  pure (elem full [NS builtinNS (knownUN KEqual), NS builtinNS (knownUN KHomoEq),
                   NS builtinNS (knownUN KHeteroEq)])

||| An untrusted equality cast must check the result at this call site.
export
checkUntrustedPremise : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                        Name -> GlobalDef -> List (Term vars) -> LocalEnv vars -> Core (Maybe RewriteKind)
checkUntrustedPremise fullN gdef callArgs lenv = case rewriteKind fullN of
  Just rw => checkArgs rw gdef.type callArgs
  Nothing => pure Nothing
  where
    -- The declared domain can retain either elaboration of (=), or its
    -- unfolded Equal head. The preceding erased indices are ordinary values.
    equalityDomain : {0 vs : Scope} -> Term vs -> Core Bool
    equalityDomain dom = case fst (unwindApp dom) of
      Ref _ _ tn => equalityHead tn
      _ => pure False

    checkArgs : {0 vs : Scope} -> RewriteKind -> Term vs -> List (Term vars) -> Core (Maybe RewriteKind)
    checkArgs rw (Bind _ _ (Pi _ rig _ dom) cod) (a :: as) = do
      if isErased rig && !(equalityDomain dom)
        then if !(isProofTermTrusted (substStaticEnv lenv a)) then pure Nothing else pure (Just rw)
        else checkArgs rw cod as
    checkArgs rw _ _ = pure (Just rw)

-- Recognize witnesses whose only constructor identifies two indices,
-- including user-defined equalities. A normal erased parameter transports
-- nothing, even when supplied by a partial definition.
export
noteTransport : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                GlobalDef -> List (Term vars) -> LocalEnv vars -> FnBuilder -> Core FnBuilder
noteTransport gd args env b = go gd.type args
  where
    same : Term vs -> Bool
    same (Bind _ _ (Pi {}) sc) = same sc
    same (App _ (App _ _ x) y) = x == y
    same _ = False

    family : Term vs -> Core Bool
    family dom = do
      Ref _ _ tn <- pure (fst (unwindApp dom)) | _ => pure False
      if !(equalityHead tn) then pure True else do
        defs <- get Ctxt
        Just (TCon _ _ _ _ _ (Just [only]) _) <- lookupDefExact tn defs.gamma | _ => pure False
        Just ctor <- lookupCtxtExact only defs.gamma | _ => pure False
        pure (same ctor.type)

    result : Term vs -> Term vs -> Term vs -> Bool
    result x y (Bind _ _ (Pi {}) sc) = result (weaken x) (weaken y) sc
    result x y ty = any (\a => x == a || y == a) (snd (unwindApp ty))

    go : {0 vs : Scope} -> Term vs -> List (Term vars) -> Core FnBuilder
    go (Bind _ _ (Pi _ rig _ dom@(App _ (App _ _ x) y)) sc) (a :: rest) = do
      if isErased rig && x /= y && result (weaken x) (weaken y) sc then do
        st <- get LSt
        if not (isUserFC st.userMods gd.location) then pure b else do
          let prf = substStaticEnv env a
          Ref _ Func _ <- pure (fst (unwindApp prf)) | _ => go sc rest
          if not !(family dom) then go sc rest
            else if !(isProofTermTrusted prf) then go sc rest
                 else pure (rememberResult (Transport (fcToLoc gd.location)) b)
       else go sc rest
    go (Bind _ _ (Pi {}) sc) (_ :: rest) = go sc rest
    go _ _ = pure b
