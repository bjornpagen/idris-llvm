-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pre/post-lowering user-module audit and transitive proof-totality check.
module Front.Lower.Audit

import Core.Binary
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.TT.Term
import Data.List
import Data.Maybe
import Data.SortedMap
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
isForbiddenPragma KwForeign   = True; isForbiddenPragma KwInline    = True; isForbiddenPragma KwMacro    = True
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

checkHolesAndFin : FC -> SourceSpelling -> Either FrontErr ()
checkHolesAndFin fallbackFc sp = case sp.holes of
  ((hId, hLoc) :: _) =>
    Left (refuse RefEscapeHatch hLoc ("unsolved hole ?" ++ show hId) "fill all program holes before compilation")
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

auditLoadedWith : {auto c : Ref Ctxt Defs} -> (FC -> List PragmaUse -> SourceSpelling -> Either FrontErr ()) ->
                  List Loaded -> Core (Either FrontErr ())
auditLoadedWith _ [] = pure (Right ())
auditLoadedWith f (l :: ls) = case l.foundIn of
  InBuild => do
    (ps, sp) <- readKeptSource l.ident l.file
    case f (MkFC (PhysicalIdrSrc l.ident) (0, 0) (0, 0)) ps sp of
      Left err => pure (Left err); Right () => auditLoadedWith f ls
  _ => auditLoadedWith f ls

mainFcOf : ModuleIdent -> GlobalDef -> FC
mainFcOf mainMod mainDef = if mainDef.location == EmptyFC then MkFC (PhysicalIdrSrc mainMod) (0, 0) (0, 0) else mainDef.location

||| Pre-lowering audit: forbidden pragmas, holes, finalizers, and `main` checks.
export
auditBeforeLower : {auto c : Ref Ctxt Defs} -> ModuleIdent -> Name -> GlobalDef -> Core (Either FrontErr ())
auditBeforeLower mainMod mainName mainDef = do
  defs <- get Ctxt
  let mainFc = mainFcOf mainMod mainDef
      preCheck = \fc, ps, sp => checkPragmaList ps >> checkHolesAndFin fc sp
  Right () <- pure (preCheck mainFc defs.pragmaUses defs.sourceSpelling) | Left err => pure (Left err)
  Right () <- auditLoadedWith preCheck defs.allImported | Left err => pure (Left err)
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
  Right () <- pure (checkEscapes (mainFcOf mainMod mainDef) defs.sourceSpelling) | Left err => pure (Left err)
  auditLoadedWith (\fc, _, sp => checkEscapes fc sp) defs.allImported

collectTermRefs : Term vars -> List Name
collectTermRefs (Ref _ Func n)               = [n]
collectTermRefs (Ref _ (TyCon _) n)          = [n]
collectTermRefs (App _ f a)                  = collectTermRefs f ++ collectTermRefs a
collectTermRefs (Bind _ _ (Let _ _ v t) sc)  = collectTermRefs v ++ collectTermRefs t ++ collectTermRefs sc
collectTermRefs (Bind _ _ (PLet _ _ v t) sc) = collectTermRefs v ++ collectTermRefs t ++ collectTermRefs sc
collectTermRefs (Bind _ _ (Lam _ _ _ t) sc)  = collectTermRefs t ++ collectTermRefs sc
collectTermRefs (Bind _ _ (Pi _ _ _ t) sc)   = collectTermRefs t ++ collectTermRefs sc
collectTermRefs (As _ _ _ p)                 = collectTermRefs p
collectTermRefs (TDelay _ _ _ a)             = collectTermRefs a
collectTermRefs (TForce _ _ t)               = collectTermRefs t
collectTermRefs (Erased _ (Dotted t))        = collectTermRefs t
collectTermRefs _                            = []

||| True iff every definition transitively referenced by an erased proof term is
||| total, covering, strictly positive, and escape-hatch-free.
export
isProofTermTrusted : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> ClosedTerm -> Core Bool
isProofTermTrusted tm = get Ctxt >>= \defs => checkAll defs (collectTermRefs tm)
  where
    markUntrusted : String -> Core Bool
    markUntrusted k = get LSt >>= \st => put LSt ({ trustedMap $= insert k False } st) >> pure False

    bfs : Defs -> List Name -> NameMap () -> Core Bool
    bfs _ [] _ = pure True
    bfs defs (n :: ns) seen = do
      fullN <- toFullNames n
      case lookup fullN seen of
        Just () => bfs defs ns seen
        Nothing => do
          st <- get LSt; let k = canonicalNameKey fullN; seen' = insert fullN () seen
          case lookup k st.trustedMap of
            Just True  => bfs defs ns seen'
            Just False => pure False
            Nothing => do
              Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => bfs defs ns seen'
              case gd.definition of
                PMDef {} => if not (isTrustedTotal gd) then markUntrusted k else bfs defs (keys (refersTo gd) ++ ns) seen'
                TCon {}  => case gd.totality.isTerminating of IsTerminating => bfs defs ns seen'; _ => markUntrusted k
                Hole {}  => pure False
                _        => bfs defs ns seen'

    checkAll : Defs -> List Name -> Core Bool
    checkAll _ [] = pure True
    checkAll defs (r :: rs) = do
      fullR <- toFullNames r; st <- get LSt
      let k = canonicalNameKey fullR
      case lookup k st.trustedMap of
        Just True  => checkAll defs rs
        Just False => pure False
        Nothing => do
          ok <- bfs defs [fullR] empty
          st1 <- get LSt; put LSt ({ trustedMap $= insert k ok } st1)
          if ok then checkAll defs rs else pure False

public export
data RewriteKind = RwImpl | RwReplace

||| Inspect erased proof arguments at a call site and record the user-visible
||| presumption location when a `rewrite`/`replace`/`natToFinLT` or user GADT
||| equality cast relies on an untrusted proof.
export
checkUntrustedPremise : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                        Name -> FC -> GlobalDef -> List (Term vars) -> LocalEnv vars -> Core (Maybe RewriteKind)
checkUntrustedPremise fullN callFc gdef callArgs lenv = do
  st <- get LSt
  let (mRw, isFin) : (Maybe RewriteKind, Bool) = case splitLeaf fullN of
        Just (_, l) => case l.text of
          "rewrite__impl" => (Just RwImpl, False); "replace" => (Just RwReplace, False)
          "natToFinLT" => (Nothing, True); "natToFinLt" => (Nothing, True); _ => (Nothing, False)
        Nothing => (Nothing, False)
      isSpec = isJust mRw || isFin
      finClosed = isFin && case callArgs of (_ :: nTm :: _) => (case substStaticEnv lenv nTm of Erased _ _ => False; _ => True); _ => False
  if isSpec || isUserFC st.userMods gdef.location
    then checkArgs mRw isSpec finClosed gdef.type callArgs (if isSpec then callFc else gdef.location)
    else pure Nothing
  where
    isProofDomain : {0 vs : Scope} -> Term vs -> Bool
    isProofDomain (TType _ _) = False; isProofDomain (Bind _ _ (Pi {}) _) = False
    isProofDomain dom = case fst (unwindApp dom) of
      Ref _ (TyCon _) tn => case splitLeaf tn of Just (_, i) => i.text /= "InBounds"; _ => True
      _                  => True

    checkArgs : {0 vs : Scope} -> Maybe RewriteKind -> Bool -> Bool -> Term vs -> List (Term vars) -> FC -> Core (Maybe RewriteKind)
    checkArgs mRw isSpec finClosed (Bind _ _ (Pi _ rig _ dom) cod) (a :: as) siteFc =
      if isErased rig && isProofDomain dom
        then let closedA = substStaticEnv lenv a in
             if isSpec || not (isNil (collectTermRefs closedA))
               then if not !(isProofTermTrusted closedA)
                      then notePremiseFc isSpec (isJust mRw) finClosed siteFc >> pure mRw
                      else checkArgs mRw isSpec finClosed cod as siteFc
               else checkArgs mRw isSpec finClosed cod as siteFc
        else checkArgs mRw isSpec finClosed cod as siteFc
    checkArgs _ _ _ _ _ _ = pure Nothing
