-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Error

import Core.Env

import Idris.Resugar
import Idris.Syntax
import Idris.Pretty

import Data.Either
import Data.List
import Data.Nat
import Data.String

import Libraries.Data.List.Extra
import Libraries.Data.NameMap
import Libraries.Data.WithDefault
import Libraries.Text.Distance.Levenshtein

import Parser.Lexer.Pragma

import System.File

%default covering

-- Not fully correct, see e.g. `UnreachableClause` where we don't check the
-- Envs & Terms because we don't yet have equality instances for these
export
Eq Warning where
  ParserWarning fc1 x1 == ParserWarning fc2 x2 = fc1 == fc2 && x1 == x2
  UnreachableClause fc1 rho1 s1 == UnreachableClause fc2 rho2 s2 = fc1 == fc2
  ShadowingGlobalDefs fc1 xs1 == ShadowingGlobalDefs fc2 xs2 = fc1 == fc2 && xs1 == xs2
  IncompatibleVisibility fc1 x1 y1 n1 == IncompatibleVisibility fc2 x2 y2 n2
    = fc1 == fc2 && x1 == x2 && y1 == y2 && n1 == n2
  Deprecated fc1 x1 y1 == Deprecated fc2 x2 y2 = fc1 == fc2 && x1 == x2 && y1 == y2
  GenericWarn fc1 x1 == GenericWarn fc2 x2 = fc1 == fc2 && x1 == x2
  _ == _ = False

export
Eq TTCErrorMsg where
  Format x1 y1 z1 == Format x2 y2 z2 = x1 == x2 && y1 == y2 && z1 == z2
  EndOfBuffer x1 == EndOfBuffer x2 = x1 == x2
  Corrupt x1 == Corrupt x2 = x1 == x2
  _ == _ = False

export
Eq FileError where
  GenericFileError x1 == GenericFileError x2 = x1 == x2
  FileReadError == FileReadError = True
  FileWriteError == FileWriteError = True
  FileNotFound == FileNotFound = True
  PermissionDenied == PermissionDenied = True
  FileExists == FileExists = True
  _ == _ = False

eqCaseError : CaseError -> CaseError -> Bool
eqCaseError DifferingArgNumbers DifferingArgNumbers = True
eqCaseError DifferingTypes DifferingTypes = True
eqCaseError UnknownType UnknownType = True
eqCaseError _ _ = False

eqDotReason : DotReason -> DotReason -> Bool
eqDotReason NonLinearVar NonLinearVar = True
eqDotReason VarApplied VarApplied = True
eqDotReason NotConstructor NotConstructor = True
eqDotReason ErasedArg ErasedArg = True
eqDotReason UserDotted UserDotted = True
eqDotReason UnderAppliedCon UnderAppliedCon = True
eqDotReason _ _ = False

eqPartialReason : PartialReason -> PartialReason -> Bool
eqPartialReason NotStrictlyPositive NotStrictlyPositive = True
eqPartialReason (BadCall ns1) (BadCall ns2) = ns1 == ns2
eqPartialReason (BadPath p1 n1) (BadPath p2 n2) = p1 == p2 && n1 == n2
eqPartialReason (RecPath p1) (RecPath p2) = p1 == p2
eqPartialReason _ _ = False

eqClosedTerms : List ClosedTerm -> List ClosedTerm -> Bool
eqClosedTerms [] [] = True
eqClosedTerms (t1 :: ts1) (t2 :: ts2) = eqTerm t1 t2 && eqClosedTerms ts1 ts2
eqClosedTerms _ _ = False

eqNamedTerms : List (Name, Term vs) -> List (Name, Term vs') -> Bool
eqNamedTerms [] [] = True
eqNamedTerms ((n1, t1) :: xs1) ((n2, t2) :: xs2) = n1 == n2 && eqTerm t1 t2 && eqNamedTerms xs1 xs2
eqNamedTerms _ _ = False

eqCovering : Covering -> Covering -> Bool
eqCovering IsCovering IsCovering = True
eqCovering (MissingCases c1) (MissingCases c2) = eqClosedTerms c1 c2
eqCovering (NonCoveringCall n1) (NonCoveringCall n2) = n1 == n2
eqCovering _ _ = False

-- Errors nest (a failure holds the failure of each alternative tried), so
-- equality recurses through the lists of them by functions of its own
-- rather than through `List`'s `Eq`: every recursive call is then on a part
-- of the error it was given. Compare full payloads so two distinct failures
-- at the same source location never compare equal.
mutual
  eqError : Error -> Error -> Bool
  eqError (Fatal err1) (Fatal err2) = eqError err1 err2
  eqError (CantConvert fc1 gam1 rho1 s1 t1) (CantConvert fc2 gam2 rho2 s2 t2)
    = fc1 == fc2 && eqTerm s1 s2 && eqTerm t1 t2
  eqError (CantSolveEq fc1 gam1 rho1 s1 t1) (CantSolveEq fc2 gam2 rho2 s2 t2)
    = fc1 == fc2 && eqTerm s1 s2 && eqTerm t1 t2
  eqError (PatternVariableUnifies fc1 fct1 rho1 n1 s1) (PatternVariableUnifies fc2 fct2 rho2 n2 s2)
    = fc1 == fc2 && fct1 == fct2 && n1 == n2 && eqTerm s1 s2
  eqError (CyclicMeta fc1 rho1 n1 s1) (CyclicMeta fc2 rho2 n2 s2)
    = fc1 == fc2 && n1 == n2 && eqTerm s1 s2
  eqError (WhenUnifying fc1 gam1 rho1 s1 t1 err1) (WhenUnifying fc2 gam2 rho2 s2 t2 err2)
    = fc1 == fc2 && eqTerm s1 s2 && eqTerm t1 t2 && eqError err1 err2
  eqError (ValidCase fc1 rho1 (Left t1)) (ValidCase fc2 rho2 (Left t2)) = fc1 == fc2 && eqTerm t1 t2
  eqError (ValidCase fc1 rho1 (Right e1)) (ValidCase fc2 rho2 (Right e2)) = fc1 == fc2 && eqError e1 e2
  eqError (UndefinedName fc1 n1) (UndefinedName fc2 n2) = fc1 == fc2 && n1 == n2
  eqError (InvisibleName fc1 n1 x1) (InvisibleName fc2 n2 x2) = fc1 == fc2 && n1 == n2 && x1 == x2
  eqError (BadTypeConType fc1 n1) (BadTypeConType fc2 n2) = fc1 == fc2 && n1 == n2
  eqError (BadDataConType fc1 n1 m1) (BadDataConType fc2 n2 m2) = fc1 == fc2 && n1 == n2 && m1 == m2
  eqError (NotCovering fc1 n1 x1) (NotCovering fc2 n2 x2) = fc1 == fc2 && n1 == n2 && eqCovering x1 x2
  eqError (NotTotal fc1 n1 x1) (NotTotal fc2 n2 x2) = fc1 == fc2 && n1 == n2 && eqPartialReason x1 x2
  eqError (LinearUsed fc1 k1 n1) (LinearUsed fc2 k2 n2) = fc1 == fc2 && k1 == k2 && n1 == n2
  eqError (LinearMisuse fc1 n1 x1 y1) (LinearMisuse fc2 n2 x2 y2) = fc1 == fc2 && n1 == n2 && x1 == x2 && y1 == y2
  eqError (BorrowPartial fc1 rho1 s1 t1) (BorrowPartial fc2 rho2 s2 t2)
    = fc1 == fc2 && eqTerm s1 s2 && eqTerm t1 t2
  eqError (BorrowPartialType fc1 rho1 s1) (BorrowPartialType fc2 rho2 s2)
    = fc1 == fc2 && eqTerm s1 s2
  eqError (AmbiguousName fc1 xs1) (AmbiguousName fc2 xs2) = fc1 == fc2 && xs1 == xs2
  eqError (AmbiguousElab fc1 rho1 xs1) (AmbiguousElab fc2 rho2 xs2) = fc1 == fc2 && length xs1 == length xs2
  eqError (AmbiguousSearch fc1 rho1 s1 xs1) (AmbiguousSearch fc2 rho2 s2 xs2)
    = fc1 == fc2 && eqTerm s1 s2 && length xs1 == length xs2
  eqError (AllFailed xs1) (AllFailed xs2) = eqAlts xs1 xs2
  eqError (RecordTypeNeeded fc1 rho1) (RecordTypeNeeded fc2 rho2) = fc1 == fc2
  eqError (DuplicatedRecordUpdatePath fc1 xs1) (DuplicatedRecordUpdatePath fc2 xs2) = fc1 == fc2 && xs1 == xs2
  eqError (NotRecordField fc1 x1 y1) (NotRecordField fc2 x2 y2) = fc1 == fc2 && x1 == x2 && y1 == y2
  eqError (NotRecordType fc1 n1) (NotRecordType fc2 n2) = fc1 == fc2 && n1 == n2
  eqError (IncompatibleFieldUpdate fc1 xs1) (IncompatibleFieldUpdate fc2 xs2) = fc1 == fc2 && xs1 == xs2
  eqError (InvalidArgs fc1 rho1 xs1 s1) (InvalidArgs fc2 rho2 xs2 s2)
    = fc1 == fc2 && xs1 == xs2 && eqTerm s1 s2
  eqError (TryWithImplicits fc1 rho1 xs1) (TryWithImplicits fc2 rho2 xs2) = fc1 == fc2 && eqNamedTerms xs1 xs2
  eqError (BadUnboundImplicit fc1 rho1 n1 s1) (BadUnboundImplicit fc2 rho2 n2 s2)
    = fc1 == fc2 && n1 == n2 && eqTerm s1 s2
  eqError (CantSolveGoal fc1 gam1 rho1 s1 x1) (CantSolveGoal fc2 gam2 rho2 s2 x2)
    = fc1 == fc2 && eqTerm s1 s2
  eqError (DeterminingArg fc1 n1 x1 rho1 s1) (DeterminingArg fc2 n2 x2 rho2 s2)
    = fc1 == fc2 && n1 == n2 && x1 == x2 && eqTerm s1 s2
  eqError (GrowingSearch fc1 _ _ _ hs1) (GrowingSearch fc2 _ _ _ hs2) = fc1 == fc2 && hs1 == hs2
  eqError (UnsolvedHoles xs1) (UnsolvedHoles xs2) = xs1 == xs2
  eqError (CantInferArgType fc1 rho1 n1 m1 s1) (CantInferArgType fc2 rho2 n2 m2 s2)
    = fc1 == fc2 && n1 == n2 && m1 == m2 && eqTerm s1 s2
  eqError (SolvedNamedHole fc1 rho1 n1 s1) (SolvedNamedHole fc2 rho2 n2 s2)
    = fc1 == fc2 && n1 == n2 && eqTerm s1 s2
  eqError (VisibilityError fc1 x1 n1 y1 m1) (VisibilityError fc2 x2 n2 y2 m2)
    = fc1 == fc2 && x1 == x2 && n1 == n2 && y1 == y2 && m1 == m2
  eqError (NonLinearPattern fc1 n1) (NonLinearPattern fc2 n2) = fc1 == fc2 && n1 == n2
  eqError (BadPattern fc1 n1) (BadPattern fc2 n2) =  fc1 == fc2 && n1 == n2
  eqError (NoDeclaration fc1 n1) (NoDeclaration fc2 n2) = fc1 == fc2 && n1 == n2
  eqError (AlreadyDefined fc1 n1) (AlreadyDefined fc2 n2) = fc1 == fc2 && n1 == n2
  eqError (NotFunctionType fc1 rho1 s1) (NotFunctionType fc2 rho2 s2) = fc1 == fc2 && eqTerm s1 s2
  eqError (RewriteNoChange fc1 rho1 s1 t1) (RewriteNoChange fc2 rho2 s2 t2)
    = fc1 == fc2 && eqTerm s1 s2 && eqTerm t1 t2
  eqError (NotRewriteRule fc1 rho1 s1) (NotRewriteRule fc2 rho2 s2) = fc1 == fc2 && eqTerm s1 s2
  eqError (CaseCompile fc1 n1 x1) (CaseCompile fc2 n2 x2) = fc1 == fc2 && n1 == n2 && eqCaseError x1 x2
  eqError (MatchTooSpecific fc1 rho1 s1) (MatchTooSpecific fc2 rho2 s2) = fc1 == fc2 && eqTerm s1 s2
  eqError (BadDotPattern fc1 rho1 x1 s1 t1) (BadDotPattern fc2 rho2 x2 s2 t2)
    = fc1 == fc2 && eqDotReason x1 x2 && eqTerm s1 s2 && eqTerm t1 t2
  eqError (BadImplicit fc1 x1) (BadImplicit fc2 x2) = fc1 == fc2 && x1 == x2
  eqError (GenericMsg fc1 x1) (GenericMsg fc2 x2) = fc1 == fc2 && x1 == x2
  eqError (GenericMsgSol fc1 x1 y1 z1) (GenericMsgSol fc2 x2 y2 z2) = fc1 == fc2 && x1 == x2 && y1 == y2 && z1 == z2
  eqError (TTCError x1) (TTCError x2) = x1 == x2
  eqError (FileErr x1 y1) (FileErr x2 y2) = x1 == x2 && y1 == y2
  eqError (CantFindPackage x1) (CantFindPackage x2) = x1 == x2
  eqError (LexFail fc1 x1) (LexFail fc2 x2) = fc1 == fc2 && x1 == x2
  eqError (ParseFail xs1) (ParseFail xs2) = xs1 == xs2
  eqError (ModuleNotFound fc1 x1) (ModuleNotFound fc2 x2) = fc1 == fc2 && x1 == x2
  eqError (ModuleCycle fc x xs) (ModuleCycle fc' y ys) = fc == fc' && x == y && xs == ys
  eqError (InternalError x1) (InternalError x2) = x1 == x2
  eqError (Unsupported fc1 r1) (Unsupported fc2 r2) = fc1 == fc2 && r1 == r2
  eqError (UserError x1) (UserError x2) = x1 == x2
  eqError (BadMultiline fc1 x1) (BadMultiline fc2 x2) = fc1 == fc2 && x1 == x2
  eqError (FailingDidNotFail fc1) (FailingDidNotFail fc2) = fc1 == fc2
  eqError (FailingWrongError fc1 x1 err1) (FailingWrongError fc2 x2 err2)
    = fc1 == fc2 && x1 == x2 && eqErrors1 err1 err2
  eqError (InType fc1 n1 err1) (InType fc2 n2 err2) = fc1 == fc2 && n1 == n2 && eqError err1 err2
  eqError (InCon n1 err1) (InCon n2 err2) = n1 == n2 && eqError err1 err2
  eqError (InLHS fc1 n1 err1) (InLHS fc2 n2 err2) = fc1 == fc2 && n1 == n2 && eqError err1 err2
  eqError (InRHS fc1 n1 err1) (InRHS fc2 n2 err2) = fc1 == fc2 && n1 == n2 && eqError err1 err2
  eqError (WarningAsError wrn1) (WarningAsError wrn2) = wrn1 == wrn2
  eqError _ _ = False

  eqAlts : List (Maybe Name, Error) -> List (Maybe Name, Error) -> Bool
  eqAlts [] [] = True
  eqAlts ((n1, err1) :: alts1) ((n2, err2) :: alts2)
      = n1 == n2 && eqError err1 err2 && eqAlts alts1 alts2
  eqAlts _ _ = False

  eqErrors : List Error -> List Error -> Bool
  eqErrors [] [] = True
  eqErrors (err1 :: errs1) (err2 :: errs2) = eqError err1 err2 && eqErrors errs1 errs2
  eqErrors _ _ = False

  eqErrors1 : List1 Error -> List1 Error -> Bool
  eqErrors1 (err1 ::: errs1) (err2 ::: errs2) = eqError err1 err2 && eqErrors errs1 errs2

export
Eq Error where
  x == y = eqError x y

-- | Add binding site information if the term is simply a machine-inserted name
pShowMN : {vars : _} -> Term vars -> Env t vars -> Doc -> Doc
pShowMN t env acc = case t of
  Local _ _ ix => case dropAllNS (scopeNameAt {vars} (MkVar ix)) of
      MN {} => acc <++> parens ("implicitly bound at" <++> pretty (getBinderLoc (MkVar ix) env))
      _ => acc
  _ => acc

pshow : {vars : _} ->
        {auto c : Ref Ctxt Defs} ->
        {auto s : Ref Syn SyntaxInfo} ->
        Env Term vars -> Term vars -> Core Doc
pshow env tm
    = do defs <- get Ctxt
         ntm <- normaliseHoles defs env tm
         itm <- resugar env ntm
         pure (pShowMN ntm env $ pretty itm)

pshowNoNorm : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              Env Term vars -> Term vars -> Core Doc
pshowNoNorm env tm
    = do itm <- resugar env tm
         pure (pShowMN tm env $ pretty itm)

-- Run a formatting action temporarily viewing an error's captured `Context`,
-- always restoring the caller's `Defs` even if formatting throws.
withCtxt : {auto c : Ref Ctxt Defs} -> Context -> Core a -> Core a
withCtxt gam act
    = do defs <- get Ctxt
         setCtxt gam
         catch (do res <- act
                   put Ctxt defs
                   pure res)
               (\err => do put Ctxt defs
                           throw err)

-- Strip leading `Pi`/`Let` binders from a closed goal term so implementation
-- search diagnostics display the target constraint rather than its telescope.
dropEnv : {vars : _} ->
          Env Term vars -> Term vars ->
          (ns ** (Env Term ns, Term ns))
dropEnv env (Bind _ _ b@(Pi {}) sc) = dropEnv (b :: env) sc
dropEnv env (Bind _ _ b@(Let {}) sc) = dropEnv (b :: env) sc
dropEnv env tm = (_ ** (env, tm))

extractRange : Nat -> Nat -> List String -> List String
extractRange s e xs = if e < s then [] else take ((e `minus` s) + 1) (drop s xs)

padLineNo : Nat -> String -> String
padLineNo size s = replicate (size `minus` length s) '0' ++ s

addLineNumbers : Nat -> Nat -> List Doc -> List Doc
addLineNumbers size st xs =
  snd $ foldl (\(i, s), l => (S i, snoc s (space <+> (pretty (padLineNo size $ show $ i + 1) <++> pipe) <++> l))) (st, []) xs

-- A failing declaration can appear in its own source excerpt. Only a
-- display request has access to that text, including in nested errors.
data Excerpts = MessageOnly | WithSource (List String)

||| The source the messages that follow show their excerpts of.
export
setCurrentElabSource : {auto c : Ref Ctxt Defs} -> SourceBuf -> Core ()
setCurrentElabSource src = update Ctxt { currentElabSource := Just src, naturalSource := Nothing }

withSource : {auto c : Ref Ctxt Defs} -> Core Excerpts
withSource = case currentElabSource !(get Ctxt) of
  Nothing => pure (WithSource [])
  Just sb => WithSource . lines <$> coreLift (sliceUtf8IO sb 0 (sourceLen sb))

ploc : {auto excerpts : Excerpts} -> FC -> Core Doc
ploc {excerpts = MessageOnly} _ = pure emptyDoc
ploc {excerpts = WithSource source} fc = do
    let Just (fn, s, e) = isNonEmptyFC fc
        | Nothing => pure emptyDoc
    let (sr, sc) = the (Nat, Nat) (mapHom cast s)
    let (er, ec) = the (Nat, Nat) (mapHom cast e)
    let nsize = length $ show (er + 1)
    let head = pretty fc
    if sr == er
       then do
         let emph = spaces (cast $ nsize + sc + 4) <+> pretty (replicate (ec `minus` sc) '^')
         let firstr = er `minus` 4
         pure $ vsep ([emptyDoc, head] ++ (addLineNumbers nsize firstr (pretty <$> extractRange firstr er source)) ++ [emph]) <+> line
       else pure $ vsep (emptyDoc :: head :: addLineNumbers nsize sr (pretty <$> extractRange sr (Prelude.min er (sr + 5)) source)) <+> line

hasFC : FC -> Bool
hasFC = isJust . isNonEmptyFC

allUndefined : List (Maybe Name, Error) -> Maybe Error
allUndefined [] = Nothing
allUndefined [(_, err@(UndefinedName {}))] = Just err
allUndefined ((_, err@(UndefinedName {})) :: es) = allUndefined es
allUndefined _ = Nothing

-- Whether `perrorRaw` renders at least one non-empty source excerpt for `err`.
-- Mirrors `perrorRaw` across wrappers and compound errors so `fallbackLoc`
-- never emits duplicate excerpts on nested wrappers (e.g. `InType`/`InLHS`/
-- `WhenUnifying`).
hasRenderedLoc : Error -> Bool
hasRenderedLoc (Fatal err) = hasRenderedLoc err
hasRenderedLoc (PatternVariableUnifies fc fct _ _ _) = hasFC fc || hasFC fct
hasRenderedLoc (WhenUnifying fc _ _ _ _ err) = hasFC fc || hasRenderedLoc err
hasRenderedLoc (ValidCase fc _ (Left _)) = hasFC fc
hasRenderedLoc (ValidCase fc _ (Right err)) = hasFC fc || hasRenderedLoc err
hasRenderedLoc (NotCovering _ _ IsCovering) = False
hasRenderedLoc (AllFailed ts)
    = case allUndefined ts of
           Just e => hasRenderedLoc e
           Nothing => any (hasRenderedLoc . snd) ts
hasRenderedLoc (CantSolveGoal fc _ _ _ reason)
    = hasFC fc || maybe False hasRenderedLoc reason
hasRenderedLoc (UnsolvedHoles hs) = any (hasFC . fst) hs
hasRenderedLoc (ParseFail errs) = hasFC (fst (List1.last errs))
hasRenderedLoc (FailingWrongError fc _ errs)
    = hasFC fc || any hasRenderedLoc (forget errs)
hasRenderedLoc (InType fc _ err) = hasFC fc || hasRenderedLoc err
hasRenderedLoc (InCon n err) = hasFC n.fc || hasRenderedLoc err
hasRenderedLoc (InLHS fc _ err) = hasFC fc || hasRenderedLoc err
hasRenderedLoc (InRHS fc _ err) = hasFC fc || hasRenderedLoc err
hasRenderedLoc err = maybe False hasFC (getErrorLoc err)

-- Emit the enclosing `fc` only when `perrorRaw err` does not already render a
-- non-empty source location, so provenance is preserved without duplicating
-- excerpts on nested wrappers.
fallbackLoc : {auto excerpts : Excerpts} -> FC -> Error -> Core Doc
fallbackLoc {excerpts = MessageOnly} _ _ = pure emptyDoc
fallbackLoc fc err = if hasRenderedLoc err then pure emptyDoc else ploc fc

-- Assumes the two FCs are sorted
ploc2 : {auto excerpts : Excerpts} -> FC -> FC -> Core Doc
ploc2 {excerpts = MessageOnly} _ _ = pure emptyDoc
ploc2 {excerpts = WithSource source} fc1 fc2 =
    do let excerpt = ploc {excerpts = WithSource source}
       let Just (fn1, s1, e1) = isNonEmptyFC fc1
           | Nothing => excerpt fc2
       let Just (fn2, s2, e2) = isNonEmptyFC fc2
           | Nothing => excerpt fc1
       let (sr1, sc1) = the (Nat, Nat) (mapHom cast s1)
       let (sr2, sc2) = the (Nat, Nat) (mapHom cast s2)
       let (er1, ec1) = the (Nat, Nat) (mapHom cast e1)
       let (er2, ec2) = the (Nat, Nat) (mapHom cast e2)
       if fn1 /= fn2 || (er2 > the Nat (er1 + 5))
          then pure $ !(excerpt (MkFC fn1 s1 e1)) <+> line <+> !(excerpt (MkFC fn2 s2 e2))
          else do let nsize = length $ show (er2 + 1)
                  let head = pretty (MkFC fn1 s1 e2)
                  let firstRow = spaces (cast $ nsize + 2) <+> pipe
                  let row = \r, e => (space <+> byShow (r + 1)) <++> align (vsep [pipe <++> maybe emptyDoc pretty (elemAt source r), e])
                      carets = \gap, c1, c2 => spaces (cast gap) <+> pretty (String.replicate (c2 `minus` c1) '^')
                      one = \r, c1, c2 => row r (pipe <++> carets c1 c1 c2)
                      block = \mid => vsep $ [emptyDoc, head, firstRow] ++ mid ++ [emptyDoc]
                      nums = \a, b => addLineNumbers nsize a (pretty <$> extractRange a b source)
                      afterFirst = block (one sr1 sc1 ec1 :: nums (sr1 + 1) (Prelude.max er1 er2))
                  pure $ case (sr1 == er1, sr2 == er2, sr1 == sr2) of
                       (True, True, True) => block [row sr1 (pipe <++> carets sc1 sc1 ec1 <+> carets (sc2 `minus` ec1) sc2 ec2)]
                       (True, True, False) =>
                         let numbered = if (sr2 `minus` er1) <= 1 then [] else nums (sr1 + 1) (sr2 `minus` 1)
                         in block ([one sr1 sc1 ec1] ++ numbered ++ [one sr2 sc2 ec2])
                       (True, False, _) => afterFirst
                       (False, True, True) => afterFirst
                       (False, True, False) => block (nums sr1 (sr2 `minus` 1) ++ [one sr2 sc2 ec2])
                       (_, _, _) => vsep (emptyDoc :: head :: nums sr1 er2) <+> line

||| The warning's message.
warningText : ParseWarning -> String
warningText TrailingLambda = "DEPRECATED: trailing lambda. Use a $ or parens"
warningText OldRecordUpdate
    = unlines
        [ "DEPRECATED: old record update syntax."
        , #"  Use "{ f := v } p" instead of "record { f = v } p""#
        , #"  and "{ f $= v } p" instead of "record { f $= v } p""#
        ]
warningText OldParameterSyntax
    = "DEPRECATED: old parameter syntax https://github.com/idris-lang/Idris2/issues/3447"

pwarningRaw : {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto excerpts : Excerpts} ->
              Warning -> Core Doc
pwarningRaw (ParserWarning fc w)
    = pure $ pretty (warningText w) <+> line <+> !(ploc fc)
pwarningRaw (UnreachableClause fc env tm)
    = pure $ (reflow "Unreachable clause:"
        <++> !(pshow env tm))
        <+> line <+> !(ploc fc)
pwarningRaw (ShadowingGlobalDefs fc ns)
    = pure $ vcat
    $ reflow "We are about to implicitly bind the following lowercase names."
   :: reflow "You may be unintentionally shadowing the associated global definitions:"
   :: map pshadowing (forget ns)
   `snoc` !(ploc fc)
  where
    pshadowing : (Name, List1 Name) -> Doc
    pshadowing (n, ns) = indent 2 $ hsep $
                           pretty n
                        :: reflow "is shadowing"
                        :: punctuate comma (map pretty (forget ns))

pwarningRaw (IncompatibleVisibility fc vx vy n)
    = pure $ (pretty (sugarName n)
        <++> reflow "has been forward-declared with"
        <++> pretty vx <++> reflow "visibility, cannot change to"
        <++> pretty vy <+> reflow ". This will be an error in a later release.")
        <+> line <+> !(ploc fc)

pwarningRaw (ShadowingLocalBindings fc ns)
    = pure $ vcat
    [ reflow "You may be unintentionally shadowing the following local bindings:"
    , indent 2 $ concatWith (surround (comma <+> space)) $ map (pretty . fst) $ forget ns
    , !(ploc fc)
    ]

pwarningRaw (Deprecated fc s fcAndName)
    = pure $ "Deprecation warning:" <++> pretty s <+> line <+> !(ploc fc)
pwarningRaw (GenericWarn fc s)
    = pure $ vcat [pretty s, !(ploc fc)]

pwarning : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           Warning -> Core Doc
pwarning wrn = pwarningRaw {excerpts = !withSource} !(toFullNames wrn)

-- Find similar looking names in the context (moved from Core.Context).
export
getSimilarNames : {auto c : Ref Ctxt Defs} ->
                  {default Nothing keepPredicate : Maybe ((Name, GlobalDef) -> Core Bool)} ->
                  Name -> Core (List (Name, Visibility, Nat))
getSimilarNames nm = case show <$> userNameRoot nm of
  Nothing => pure []
  Just str => if length str <= 1 then pure [] else
    do defs <- get Ctxt
       let threshold : Nat := max 1 (divNatNZ (length str) 3 ItIsSucc)
       let test : Name -> Core (Maybe (Visibility, Nat)) := \ nm => do
               let (Just str') = show <$> userNameRoot nm
                   | _ => pure Nothing
               dist <- coreLift $ Levenshtein.compute str str'
               let True = dist <= threshold
                   | False => pure Nothing
               Just def <- lookupCtxtExact nm (gamma defs)
                   | Nothing => pure Nothing
               let predicate = fromMaybe (\_ => pure True) keepPredicate
               True <- predicate (nm, def)
                   | False => pure Nothing
               pure (Just (collapseDefault $ visibility def, dist))
       kept <- NameMap.mapMaybeM @{CORE} test (resolvedAs (gamma defs))
       pure (toList kept)

export
showSimilarNames : Namespace -> Name -> List (Name, Visibility, Nat) -> List String
showSimilarNames ns nm kept
  = let (loc, priv) := partitionEithers $ kept <&> \ (nm', vis, n) =>
                         let False = fst (splitNS nm') `isParentOf` ns
                               | _ => Left (nm', n)
                             Private = vis
                               | _ => Left (nm', n)
                         in Right (nm', n)
        sorted      := sortBy (\(m, d), (m', d') => compare d d' <+> contentOrder m m')
        roots1      := mapMaybe (showNames nm False . fst) (sorted loc)
        roots2      := mapMaybe (showNames nm True  . fst) (sorted priv)
    in nub roots1 ++ nub roots2
  where
    sameRoot : Name -> Name -> Bool
    sameRoot target nm = case (userNameRoot target, userNameRoot nm) of
      (Just (Basic t), Just (Basic c)) => t == c
      (Just (Basic t), Just (Field c)) => t == c
      _ => False

    showNames : Name -> Bool -> Name -> Maybe String
    showNames target priv nm = do
      let adj  = if priv then " (not exported)" else ""
      let root = nameRoot nm
      let True = sameRoot target nm
        | _ => pure (root ++ adj)
      let full = show (pretty nm)
      let True = (nm == target || Just nm == map UN (userNameRoot target)) && not priv
        | _ => pure (full ++ adj)
      Nothing

export
misspellings : {auto c : Ref Ctxt Defs} -> Name -> Core (List String)
misspellings nm = do
  ns <- currentNS <$> get Ctxt
  pure (showSimilarNames ns nm !(getSimilarNames nm))

-- What a name with no definition may have been meant as, shown after the
-- error that names it: nothing where no name in scope is spelled like it.
didYouMean : {auto c : Ref Ctxt Defs} -> Name -> Core Doc
didYouMean n = pure $ case !(misspellings n) of
  [] => emptyDoc
  [m] => reflow "Did you mean:" <++> pretty m <+> "?"
  m :: ms => let (xs, x) = unsnoc (m ::: ms) in
       reflow "Did you mean any of:"
       <++> concatWith (surround (comma <+> space)) (map pretty xs)
       <+> comma <++> "or" <++> pretty x <+> "?"

atLoc : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
        {auto excerpts : Excerpts} -> FC -> Doc -> Core Doc
atLoc fc desc = pure $ desc <+> line <+> !(ploc fc)

cantPair : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
           {auto excerpts : Excerpts} -> {vars : _} ->
           String -> FC -> Context -> Env Term vars -> Term vars -> Term vars -> Core Doc
cantPair msg fc gam env l r = withCtxt gam $ do
  l' <- pshow env l
  r' <- pshow env r
  atLoc fc (hsep [reflow msg <+> colon, l', "and", r' <+> dot])

||| The checker prints these together. A compiler can report them in separate fields.
export
refusalDetails : CheckerRefusal -> (String, String)
refusalDetails (RefusedPragma p why) =
  let (reason, hint) = purpose why in ("the pragma %" ++ Pragma.spelling p ++ " " ++ reason, hint)
  where
    foreignExport : (String, String)
    foreignExport = ("names a function for a foreign language to call, and this compiler has no foreign interface",
                     "remove the foreign export pragma; foreign code cannot call into Idris in this compiler.")
    purpose : Refused kw -> (String, String)
    purpose RunsScript = ("runs an explicit elaborator script, which this compiler does not support",
                          "write the generated definitions directly instead of running elaborator reflection.")
    purpose Exports = foreignExport
    purpose ExportsByOldName = foreignExport
    purpose Starts = ("names an expression for a REPL session to run, and this compiler runs no REPL",
                      "define `main : IO ()` instead of a `%start` REPL entry point.")
refusalDetails (RefusedElab op) = ("unsupported elaborator operation " ++ show op,
                                    "use a pure expression macro with supported elaborator operations.")
refusalDetails (Script p _) = ("the package field `\{propertySpelling p}` runs a shell script, which this compiler does not run",
                               "remove the package build hook and run build steps outside the `.ipkg` file.")

mutual
  inStage : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
            {auto excerpts : Excerpts} ->
            String -> FC -> Name -> Error -> Core Doc
  inStage stage fc n err
      = pure $ hsep [ (reflow stage <++> pretty !(prettyName n)) <+> dot
                    , !(perrorRaw err)
                    ] <+> !(fallbackLoc fc err)

  perrorRaw : {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto excerpts : Excerpts} ->
              Error -> Core Doc
  perrorRaw (Fatal err) = perrorRaw err
  perrorRaw (CantConvert fc gam env l r) = cantPair "Mismatch between" fc gam env l r
  perrorRaw (CantSolveEq fc gam env l r) = cantPair "Can't solve constraint between" fc gam env l r
  perrorRaw (PatternVariableUnifies fc fct env n tm)
      = do let (min, max) = order fc fct
           pure $ (hsep [ reflow "Pattern variable"
                    , prettyVar n
                    , reflow "unifies with" <+> colon
                    , !(pshow env tm) <+> dot
                    ]) <+> line <+> !(ploc2 min max) <+> line
                       <+> reflow "Suggestion: Use the same name for both pattern variables, since they unify."
    where
      prettyVar : Name -> Doc
      prettyVar (PV n _) = prettyVar n
      prettyVar n = pretty n
      order : FC -> FC -> (FC, FC)
      order fc1 fc2 =
        let Just (_, sr1, sc1) = isNonEmptyFC fc1
             | Nothing => (EmptyFC, fc2)
            Just (_, sr2, sc2) = isNonEmptyFC fc2
             | Nothing => (fc1, EmptyFC)
        in if sr1 < sr2 then (fc1, fc2) else if sr1 == sr2 && sc1 < sc2 then (fc1, fc2) else (fc2, fc1)
  perrorRaw (CyclicMeta fc env n tm)
      = atLoc fc (reflow "Cycle detected in solution of metavariable"
          <++> pretty !(prettyName n) <++> equals
          <++> !(pshow env tm))
  perrorRaw (WhenUnifying fc gam env x y err)
      = withCtxt gam $
          pure $ (reflow "When unifying:" <+> line
                    <+> "    " <+> !(pshow env x) <+> line <+> "and:" <+> line
                    <+> "    " <+> !(pshow env y)) <+> line <+> !(perrorRaw err)
                    <+> !(fallbackLoc fc err)
  perrorRaw (ValidCase fc env (Left tm))
      = atLoc fc (!(pshow env tm) <++> reflow "is not a valid impossible case.")
  perrorRaw (ValidCase fc env (Right err))
      = pure $ (reflow "Impossible pattern gives an error" <+> colon)
          <+> line <+> !(perrorRaw err) <+> !(fallbackLoc fc err)
  perrorRaw (UndefinedName fc x)
      = pure $ (reflow "Undefined name" <++> pretty x <+> dot) <++> line <+> !(ploc fc)
          <+> !(didYouMean x)
  perrorRaw (InvisibleName fc n mns)
      = pure $ !(atLoc fc (case mns of
             Just ns => "Name" <++> pretty n <++> reflow "is inaccessible since"
                 <++> pretty ns <++> reflow "is not explicitly imported."
             Nothing => "Name" <++> pretty n <++> reflow "is private."))
          <+> line <+> reflow "Suggestion: add an explicit" <++> "export" <++> "or" <++> ("public" <++> "export")
          <++> reflow "modifier. By default, all names are" <++> "private" <++> reflow "in namespace blocks."
  perrorRaw (BadTypeConType fc n)
      = atLoc fc (reflow "Return type of" <++> pretty n <++> reflow "must be" <++> "Type" <+> dot)
  perrorRaw (BadDataConType fc n fam)
      = atLoc fc (reflow "Return type of" <++> pretty n <++> reflow "must be in" <++> pretty fam)
  perrorRaw (NotCovering fc n IsCovering)
      = pure $ reflow "Internal error" <++> parens (reflow "Coverage of" <++> pretty n)
  perrorRaw (NotCovering fc n (MissingCases cs))
      = pure $ !(atLoc fc (pretty !(prettyName n) <++> reflow "is not covering.")) <+> line
          <+> reflow "Missing cases" <+> colon <+> line
          <+> indent 4 (vsep !(traverse (pshow Env.empty) cs)) <+> line
  perrorRaw (NotCovering fc n (NonCoveringCall ns))
      = pure $ !(atLoc fc (pretty !(prettyName n) <++> reflow "is not covering.")) <+> line
          <+> reflow "Calls non covering function" <+>
          case ns of
               [fn] => space <+> pretty fn
               _ => pretty 's' <+> colon <++> concatWith (surround (comma <+> space)) (pretty <$> ns)
  perrorRaw (NotTotal fc n r)
      = atLoc fc (pretty !(prettyName n) <++> reflow "is not total," <++> pretty r)
  perrorRaw ImpossibleCase
      = pure $ reflow "<ImpossibleCase: this should never be displayed>"
  perrorRaw (LinearUsed fc count n)
      = pure $ (reflow "There are" <++> byShow count <++> reflow "uses of linear name"
          <++> pretty (sugarName n) <+> dot)
          <++> line <+> !(ploc fc)
          <+> line <+> reflow "Suggestion: linearly bounded variables must be used exactly once."
  perrorRaw (LinearMisuse fc n exp ctx)
      = atLoc fc $
          if isErased exp
             then pretty n <++> reflow "is not accessible in this context."
             else reflow "Trying to use" <++> prettyRig exp <++> "name"
                    <++> pretty (sugarName n) <++> "in" <++> prettyRel ctx <++> "context."
    where
      prettyRig : RigCount -> Doc
      prettyRig = elimSemi "irrelevant"
                           "linear"
                           (const "unrestricted")

      prettyRel : RigCount -> Doc
      prettyRel = elimSemi "irrelevant"
                           "relevant"
                           (const "non-linear")
  perrorRaw (BorrowPartial fc env tm arg)
      = atLoc fc (!(pshow env tm) <++> reflow "borrows argument" <++> !(pshow env arg) <++> reflow "so must be fully applied.")
  perrorRaw (BorrowPartialType fc env tm)
      = atLoc fc (!(pshow env tm) <++> reflow "borrows, so must return a concrete type.")
  perrorRaw (AmbiguousName fc ns)
      = atLoc fc (reflow "Ambiguous name" <++> prettyList ns)
  perrorRaw (AmbiguousElab fc env ts_in)
      = do pp <- getPPrint
           update Ctxt { options->printing := { fullNamespace := True } pp }
           catch (do ts_show <- traverse (\(gam, t) => withCtxt gam (pshow env t)) ts_in
                     let res = vsep [ reflow "Ambiguous elaboration. Possible results" <+> colon
                                    , indent 4 (vsep ts_show)
                                    ] <+> line <+> !(ploc fc)
                     update Ctxt { options->printing := pp }
                     pure res)
                 (\err => do update Ctxt { options->printing := pp }
                             throw err)
  perrorRaw (AmbiguousSearch fc env tgt ts)
      = pure $ vsep [ reflow "Multiple solutions found in search of" <+> colon
                    , indent 4 !(pshowNoNorm env tgt)
                    , !(ploc fc)
                    , reflow "Possible correct results" <+> colon
                    , indent 4 (vsep !(traverse (pshowNoNorm env) ts))
                    ]
  perrorRaw (AllFailed ts)
      = case allUndefined ts of
             Just e => perrorRaw e
             _ => pure $ (reflow "Sorry, I can't find any elaboration which works. All errors" <+> colon) <+> line
                    <+> vsep !(traverse pAlterror ts)
    where
      pAlterror : (Maybe Name, Error) -> Core Doc
      pAlterror (Just n, err)
         = pure $ "If" <++> pretty !(aliasName !(getFullName n)) <+> colon <++> !(perrorRaw err)
      pAlterror (Nothing, err)
         = pure $ reflow "Possible error" <+> colon <+> line <+> indent 4 !(perrorRaw err)
  perrorRaw (RecordTypeNeeded fc _)
      = atLoc fc (reflow "Can't infer type for this record update.")
  perrorRaw (DuplicatedRecordUpdatePath fc ps)
      = pure $ vcat $
        reflow "Duplicated record update paths:"
        :: map (indent 2 . prettyFieldPath) ps
        ++ [line <+> !(ploc fc)]
  perrorRaw (NotRecordField fc fld Nothing)
      = atLoc fc (pretty fld <++> reflow "is not part of a record type.")
  perrorRaw (NotRecordField fc fld (Just ty))
      = atLoc fc (reflow "Record type" <++> pretty !(getFullName ty) <++> reflow "has no field" <++> pretty fld <+> dot)
  perrorRaw (NotRecordType fc ty)
      = atLoc fc (pretty !(getFullName ty) <++> reflow "is not a record type.")
  perrorRaw (IncompatibleFieldUpdate fc flds)
      = pure $ reflow "Field update" <++> prettyFieldPath flds
               <++> reflow "not compatible with other updates at" <+> colon <+> line <+> !(ploc fc)
  perrorRaw (InvalidArgs fc env [n] tm)
      = atLoc fc (pretty n <++> reflow "is not a valid argument in" <++> !(pshow env tm) <+> dot)
  perrorRaw (InvalidArgs fc env ns tm)
      = atLoc fc (concatWith (surround (comma <+> space)) (pretty <$> ns)
          <++> reflow "are not valid arguments in" <++> !(pshow env tm) <+> dot)
  perrorRaw (TryWithImplicits fc env imps)
      = atLoc fc (reflow "Need to bind implicits"
          <++> concatWith (surround (comma <+> space)) !(traverse (tshow env) imps) <+> dot)
    where
      tshow : {vars : _} ->
              Env Term vars -> (Name, Term vars) -> Core Doc
      tshow env (n, ty) = pure $ pretty n <++> colon <++> !(pshow env ty)
  perrorRaw (BadUnboundImplicit fc env n ty)
      = pure $ !(atLoc fc (reflow "Can't bind name" <++> pretty (nameRoot n)
          <++> reflow "with type" <++> !(pshow env ty) <+> colon))
          <+> line <+> reflow "Suggestion: try an explicit bind."
  perrorRaw (CantSolveGoal fc gam env g reason)
      = do res <- withCtxt gam $ do
             let (_ ** (env', g')) = dropEnv env g
             atLoc fc (reflow "Can't find an implementation for" <++> !(pshow env' g') <+> dot)
           case reason of
                Nothing => pure res
                Just r => do rdesc <- perrorRaw r
                             pure (res <+> line <+>
                                   (reflow "Possible cause:" <++> rdesc))

  perrorRaw (GrowingSearch fc gam earlier later hints)
      = withCtxt gam $ do
          let (_ ** (eenv, egoal)) = dropEnv Env.empty earlier
          let (_ ** (lenv, lgoal)) = dropEnv Env.empty later
          let chain = case hints of
                           [] => emptyDoc
                           _ => line <+> reflow "through" <++> concatWith (surround " --> ") (pretty <$> hints)
          pure $ (reflow "Can't find an implementation: the search grows from"
                      <++> !(pshow eenv egoal) <++> reflow "to" <++> !(pshow lenv lgoal)
                      <+> dot) <+> line <+> !(ploc fc) <+> chain
                      <+> line <+> reflow "Suggestion: break the recursive hint cycle or supply an explicit implementation."

  perrorRaw (DeterminingArg fc n i env g)
      = atLoc fc (reflow "Can't find an implementation for" <++> !(pshow env g) <+> line
          <+> reflow "since I can't infer a value for argument" <++> pretty n <+> dot)
  perrorRaw (UnsolvedHoles hs)
      = pure $ (reflow "Unsolved holes" <+> colon) <+> line <+> !(prettyHoles hs)
    where
      prettyHoles : List (FC, Name) -> Core Doc
      prettyHoles [] = pure emptyDoc
      prettyHoles ((fc, n) :: hs)
          = pure $ pretty n <++> reflow "introduced at:" <++> !(ploc fc) <+> !(prettyHoles hs)
  perrorRaw (CantInferArgType fc env n h ty)
      = pure $ (reflow "Can't infer type for argument" <++> pretty n) <+> line
          <+> "Got" <++> !(pshow env ty) <++> reflow "with hole" <++> pretty h <+> dot
          <+> line <+> !(ploc fc)
  perrorRaw (SolvedNamedHole fc env h tm)
      = pure $ (reflow "Named hole" <++> pretty h
          <++> reflow "has been solved by unification.") <+> line
          <+> "Result" <+> colon <++> !(pshow env tm)
          <+> line <+> !(ploc fc)
  perrorRaw (VisibilityError fc vx x vy y)
      = atLoc fc (pretty vx <++> pretty (sugarName x) <++> reflow "cannot refer to" <++> pretty vy <++> pretty (sugarName y))
  perrorRaw (NonLinearPattern fc n)
      = atLoc fc (reflow "Non linear pattern" <++> pretty (sugarName n) <+> dot)
  perrorRaw (BadPattern fc n)
      = atLoc fc (reflow "Pattern not allowed here" <+> colon <++> pretty n <+> dot)
  perrorRaw (NoDeclaration fc n)
      = pure $ !(atLoc fc (reflow "No type declaration for" <++> pretty n <+> dot)) <+> !(didYouMean n)
  perrorRaw (AlreadyDefined fc n)
      = atLoc fc (pretty n <++> reflow "is already defined.")
  perrorRaw (NotFunctionType fc env tm)
      = atLoc fc (!(pshow env tm) <++> reflow "is not a function type.")
  perrorRaw (RewriteNoChange fc env rule ty)
      = atLoc fc (reflow "Rewriting by" <++> !(pshow env rule) <++> reflow "did not change type" <++> !(pshow env ty) <+> dot)
  perrorRaw (NotRewriteRule fc env rule)
      = atLoc fc (!(pshow env rule) <++> reflow "is not a rewrite rule type.")
  perrorRaw (CaseCompile fc n DifferingArgNumbers)
      = atLoc fc (reflow "Patterns for" <++> pretty !(prettyName n) <++> reflow "have differing numbers of arguments.")
  perrorRaw (CaseCompile fc n DifferingTypes)
      = atLoc fc (reflow "Patterns for" <++> pretty !(prettyName n) <++> reflow "require matching on different types.")
  perrorRaw (CaseCompile fc n UnknownType)
      = atLoc fc (reflow "Can't infer type to match in" <++> pretty !(prettyName n) <+> dot)
  perrorRaw (BadDotPattern fc env reason x y)
      = atLoc fc (reflow "Can't match on" <++> !(pshow env x) <++> parens (pretty reason) <+> dot)
  perrorRaw (MatchTooSpecific fc env tm)
      = atLoc fc (reflow "Can't match on" <++> !(pshow env tm) <++> reflow "as it must have a polymorphic type.")
  perrorRaw (BadImplicit fc str)
      = pure $ !(atLoc fc (reflow "Can't infer type for unbound implicit name" <++> pretty str <+> dot))
          <+> line <+> reflow "Suggestion: try making it a bound implicit."
  perrorRaw (GenericMsg fc str) = pure $ pretty str <+> line <+> !(ploc fc)
  perrorRaw (GenericMsgSol fc header solutionHeader solutions)
      = pure $ pretty header <+> line <+> !(ploc fc)
         <+> line
         <+> fromString "\{solutionHeader}:" <+> line
         <+> indent 1 (vsep (map (\s => "-" <++> pretty s) solutions))
  perrorRaw (OperatorBindingMismatch fc expected actual opName rhs candidates)
      = pure $ "Operator" <++> pretty !(getFullName (fromEither opName)) <++> "is"
         <++> printBindingInfo expected-- .bindingInfo
         <++> "operator, but is used as" <++> printBindingModifier actual.getBinder
         <++> "operator."
         <+> line <+> !(ploc fc)
         <+> "Explanation: regular, typebind and autobind operators all use a slightly different"
         <++> "syntax, typebind looks like this: '(name : type)" <++> infixOpName
         <++> "expr', autobind looks like this: '(name <- expr)" <++> infixOpName
         <++> "expr'."
         <+> line <+> line
         <+> "Possible solutions:" <+> line
         <+> indent 1 (vsep (map ("-" <++>)
             (expressionDiagnostic ++ [fixityDiagnostic, moduleDiagnostic] ++ spellingCandidates)))
      where
        spellingCandidates : List Doc
        spellingCandidates = case candidates of
                                [] => []
                                [x] => ["Did you mean" <++> enclose "'" "'" (pretty x) <++> "?"]
                                xs => ["Did you mean either of:" <++> hcat (punctuate ", "
                                         (map (enclose "'" "'" . pretty) xs)) <++> "?"]


        moduleDiagnostic : Doc
        moduleDiagnostic = case expected of
                                UndeclaredFixity => "Import a module that exports a suitable fixity."
                                (DeclaredFixity e) => "Hide or remove the fixity at" <++> byShow e.fc
                                    <++> "and import a module that exports a compatible fixity."

        infixOpName : Doc
        infixOpName = case opName of
                           Left backtickedOp => enclose "`" "`" (byShow backtickedOp)
                           Right symbolOp => byShow symbolOp

        displayFixityInfo : FixityInfo -> BindingModifier -> Doc
        displayFixityInfo (MkFixityInfo fc1 vis _ fix precedence) NotBinding
          = byShow vis <++> byShow fix <++> byShow precedence <++> pretty (fromEither opName)
        displayFixityInfo (MkFixityInfo _ vis _ fix precedence) usedBinder
          = byShow vis <++> byShow usedBinder <++> byShow fix <++> byShow precedence <++> pretty (fromEither opName)

        expressionDiagnostic : List Doc
        expressionDiagnostic = case expected of
            UndeclaredFixity => []
            DeclaredFixity e => let sentence = "Write the expression using" <++> byShow e.bindingInfo <++> "syntax:"
              in pure $ sentence <++> enclose "'" "'" (case e.bindingInfo of
                      NotBinding =>
                         actual.getLhs <++> infixOpName <++> rhs
                      Autobind =>
                         parens (maybe "_" id actual.getBoundPat <++> "<-"
                                 <++> actual.getLhs)
                         <++> infixOpName <++> rhs
                      Typebind =>
                         parens (maybe "_" id actual.getBoundPat <++> ":"
                                 <++> actual.getLhs)
                         <++> infixOpName <++> rhs
                      ) <+> dot


        fixityDiagnostic : Doc
        fixityDiagnostic = case expected of
             UndeclaredFixity => "Define a new fixity:" <++> "infixr 0" <++> infixOpName
             (DeclaredFixity fix) =>
              "Change the fixity defined at" <++> pretty fix.fc <++> "to"
              <++> enclose "'" "'" (displayFixityInfo fix actual.getBinder)
              <+> dot

        printBindingModifier : BindingModifier -> Doc
        printBindingModifier NotBinding = "a regular"
        printBindingModifier Typebind = "a type-binding (typebind)"
        printBindingModifier Autobind = "an automatically-binding (autobind)"

        printBindingInfo : FixityDeclarationInfo -> Doc
        printBindingInfo UndeclaredFixity = "a regular"
        printBindingInfo (DeclaredFixity x) = printBindingModifier x.bindingInfo


  perrorRaw (TTCError msg)
      = pure $ reflow "Error in TTC file" <+> colon <++> byShow msg
  perrorRaw (FileErr fname err)
      = pure $ reflow "File error in" <++> pretty fname <++> colon
         <++> byShow err
  perrorRaw (CantFindPackage fname)
      = pure $ reflow "Can't find package " <++> pretty fname
  perrorRaw (LazyImplicitFunction fc)
      = atLoc fc (reflow "Implicit lazy functions are not yet supported.")
  perrorRaw (LazyPatternVar fc)
      = atLoc fc (reflow "Defining lazy functions via pattern matching is not yet supported.")
  perrorRaw (LexFail fc msg)
      = atLoc fc (pretty msg)
  perrorRaw (ParseFail ((fc, msg) ::: Nil))
      = atLoc fc (pretty msg)
  perrorRaw (ParseFail errs)
      = do -- The last alternative's error is shown, and how many others failed.
           let (fc, msg) = List1.last errs
           let others = pred (length (nub (forget errs)))
           pure $ (reflow "Couldn't parse any alternatives" <+> colon) <+> line
             <+> pretty "1: \{msg}" <+> line <+> !(ploc fc)
             <+> (if others == 0 then emptyDoc else pretty "... (\{show others} others)")
  perrorRaw (ModuleNotFound fc ns)
      = atLoc fc ("Module" <++> pretty ns <++> reflow "not found")
  perrorRaw (ModuleCycle fc first via)
      = atLoc fc (pretty ("Module imports form a cycle: " ++ joinBy " -> " (map show (first :: via ++ [first]))))
  perrorRaw (InternalError str) = pure $ (reflow "INTERNAL ERROR" <+> colon) <++> pretty str
  perrorRaw (Unsupported fc r)
      = let (what, hint) = refusalDetails r in
        pure $ !(atLoc fc (pretty ("unsupported: " ++ what) <+> dot))
          <+> line <+> reflow ("Suggestion: " ++ hint)
  perrorRaw (UserError str) = pure $ pretty str
  perrorRaw (BadMultiline fc str)
    = atLoc fc (reflow "While processing multi-line string" <+> dot <++> pretty str <+> dot)

  perrorRaw (FailingDidNotFail fc)
    = atLoc fc (reflow "Failing block did not fail" <+> dot)
  perrorRaw (FailingWrongError fc msg err)
    = pure $ vcat [ reflow "Failing block failed with the wrong error" <+> dot
                  , !(ploc fc)
                  , "Expected" <++> dquote <+> pretty msg <+> dquote <++> "but got:"
                  , vsep !(traverse perrorRaw (forget err))
                  ]

  perrorRaw (InType fc n err) = inStage "While processing type of" fc n err
  perrorRaw (InCon n err) = inStage "While processing constructor" n.fc n.val err
  perrorRaw (InLHS fc n err) = inStage "While processing left hand side of" fc n err
  perrorRaw (InRHS fc n err) = inStage "While processing right hand side of" fc n err

  perrorRaw (WarningAsError warn) = pwarningRaw warn

export
perror : {auto c : Ref Ctxt Defs} ->
         {auto s : Ref Syn SyntaxInfo} ->
         Error -> Core Doc
perror err = perrorRaw {excerpts = !withSource} !(toFullNames err)

||| Unannotated diagnostic text for matching and structured refusals.
export
errorText :
  {auto c : Ref Ctxt Defs} ->
  {auto s : Ref Syn SyntaxInfo} ->
  Error -> Core String
errorText err = show <$> perrorRaw {excerpts = MessageOnly} !(toFullNames err)

||| What a `failing` block that met these errors is answered: nothing where it
||| gives no message, or one error's text (`errorText`) holds it, wherever
||| either breaks its lines; else that it failed with the wrong error.
export
wrongFailure :
  {auto c : Ref Ctxt Defs} ->
  {auto s : Ref Syn SyntaxInfo} ->
  FC -> Maybe String -> List1 Error -> Core (Maybe Error)
wrongFailure _ Nothing _ = pure Nothing
wrongFailure fc (Just msg) errs = do
  texts <- traverse errorText (forget errs)
  let expected = unwords (words msg)
  pure $ toMaybe (not (any (\text => expected `isInfixOf` unwords (words text)) texts))
                 (FailingWrongError fc msg errs)

export
display : {auto c : Ref Ctxt Defs} ->
          {auto s : Ref Syn SyntaxInfo} ->
          Error -> Core Doc
display err = do
  pure $ "Error:" <++> !(perror err)

export
displayWarning : {auto c : Ref Ctxt Defs} ->
                 {auto s : Ref Syn SyntaxInfo} ->
                 Warning -> Core Doc
displayWarning w
    = pure $ "Warning:" <++> !(pwarning w)

-- A compilation prints errors alone, so a note or a warning it does not show
-- is never built.
printInfo : {auto c : Ref Ctxt Defs} -> Core Doc -> Core ()
printInfo msg = case verbosity !getSession of
  ErrorLvl => pure ()
  InfoLvl => msg >>= coreLift . putStrLn . show

||| Print a note on the progress of the run.
export
iputStrLn : {auto c : Ref Ctxt Defs} -> Doc -> Core ()
iputStrLn = printInfo . pure

emitError : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            Error -> Core ()
emitError e = display e >>= coreLift . putStrLn . show

export
emitWarning : {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              Warning -> Core ()
emitWarning w = printInfo (displayWarning w)

export
emitWarnings : {auto c : Ref Ctxt Defs} ->
               {auto s : Ref Syn SyntaxInfo} ->
               Core (List Error)
emitWarnings
    = do defs <- get Ctxt
         let ws = reverse (warnings defs)
         session <- getSession
         if session.warningsAsErrors
           then let errs = WarningAsError <$> ws in
                errs <$ traverse_ emitError errs
           else [] <$ traverse_ emitWarning ws

export
emitWarningsAndErrors : {auto c : Ref Ctxt Defs} ->
                        {auto s : Ref Syn SyntaxInfo} ->
                        List Error -> Core (List Error)
emitWarningsAndErrors errs = do
  ws <- emitWarnings
  traverse_ emitError errs
  pure ws
