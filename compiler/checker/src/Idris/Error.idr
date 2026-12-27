-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Error

import Core.Env

import Idris.REPL.Opts
import Idris.Resugar
import Idris.Syntax
import Idris.Pretty

import Data.List
import Data.Either
import Data.List1
import Data.Nat
import Data.String

import Libraries.Data.List.Extra
import Libraries.Text.PrettyPrint.Prettyprinter.Util

import Parser.Lexer.Pragma
import Parser.Lexer.Property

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

eqTerminating : Terminating -> Terminating -> Bool
eqTerminating Unchecked Unchecked = True
eqTerminating IsTerminating IsTerminating = True
eqTerminating (NotTerminating p1) (NotTerminating p2) = eqPartialReason p1 p2
eqTerminating _ _ = False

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

keyword : Doc IdrisAnn -> Doc IdrisAnn
keyword = annotate (Syntax Keyword)

-- | Add binding site information if the term is simply a machine-inserted name
pShowMN : {vars : _} -> Term vars -> Env t vars -> Doc IdrisAnn -> Doc IdrisAnn
pShowMN t env acc = case t of
  Local fc _ idx p => case dropAllNS (nameAt p) of
      MN {} => acc <++> parens ("implicitly bound at" <++> pretty0 (getBinderLoc p env))
      _ => acc
  _ => acc

pshow : {vars : _} ->
        {auto c : Ref Ctxt Defs} ->
        {auto s : Ref Syn SyntaxInfo} ->
        Env Term vars -> Term vars -> Core (Doc IdrisAnn)
pshow env tm
    = do defs <- get Ctxt
         ntm <- normaliseHoles defs env tm
         itm <- resugar env ntm
         pure (pShowMN ntm env $ prettyBy Syntax itm)

pshowNoNorm : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              Env Term vars -> Term vars -> Core (Doc IdrisAnn)
pshowNoNorm env tm
    = do itm <- resugar env tm
         pure (pShowMN tm env $ prettyBy Syntax itm)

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

addLineNumbers : Nat -> Nat -> List (Doc IdrisAnn) -> List (Doc IdrisAnn)
addLineNumbers size st xs =
  snd $ foldl (\(i, s), l => (S i, snoc s (space <+> annotate FileCtxt (pretty0 (padLineNo size $ show $ i + 1) <++> pipe) <++> l))) (st, []) xs

-- A failing declaration can appear in its own source excerpt. Only a
-- display request has access to that text, including in nested errors.
data Excerpts = MessageOnly | WithSource (Ref ROpts REPLOpts)

ploc : {auto excerpts : Excerpts} -> FC -> Core (Doc IdrisAnn)
ploc {excerpts = MessageOnly} _ = pure emptyDoc
ploc {excerpts = WithSource o} fc = do
    let Just (fn, s, e) = isNonEmptyFC fc
        | Nothing => pure emptyDoc
    let (sr, sc) = mapHom (fromInteger . cast) s
    let (er, ec) = mapHom (fromInteger . cast) e
    let nsize = length $ show (er + 1)
    let head = annotate FileCtxt (pretty0 fc)
    source <- lines <$> getCurrentElabSource
    if sr == er
       then do
         let emph = spaces (cast $ nsize + sc + 4) <+> annotate Error (pretty0 (replicate (ec `minus` sc) '^'))
         let firstr = er `minus` 4
         pure $ vsep ([emptyDoc, head] ++ (addLineNumbers nsize firstr (pretty0 <$> extractRange firstr er source)) ++ [emph]) <+> line
       else pure $ vsep (emptyDoc :: head :: addLineNumbers nsize sr (pretty0 <$> extractRange sr (Prelude.min er (sr + 5)) source)) <+> line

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
fallbackLoc : {auto excerpts : Excerpts} -> FC -> Error -> Core (Doc IdrisAnn)
fallbackLoc {excerpts = MessageOnly} _ _ = pure emptyDoc
fallbackLoc fc err = if hasRenderedLoc err then pure emptyDoc else ploc fc

-- Assumes the two FCs are sorted
ploc2 : {auto excerpts : Excerpts} -> FC -> FC -> Core (Doc IdrisAnn)
ploc2 {excerpts = MessageOnly} _ _ = pure emptyDoc
ploc2 {excerpts = WithSource o} fc1 fc2 =
    do let excerpt = ploc {excerpts = WithSource o}
       let Just (fn1, s1, e1) = isNonEmptyFC fc1
           | Nothing => excerpt fc2
       let Just (fn2, s2, e2) = isNonEmptyFC fc2
           | Nothing => excerpt fc1
       let (sr1, sc1) = mapHom (fromInteger . cast) s1
       let (sr2, sc2) = mapHom (fromInteger . cast) s2
       let (er1, ec1) = mapHom (fromInteger . cast) e1
       let (er2, ec2) = mapHom (fromInteger . cast) e2
       if fn1 /= fn2 || (er2 > the Nat (er1 + 5))
          then pure $ !(excerpt (MkFC fn1 s1 e1)) <+> line <+> !(excerpt (MkFC fn2 s2 e2))
          else do let nsize = length $ show (er2 + 1)
                  let head = annotate FileCtxt (pretty0 $ MkFC fn1 s1 e2)
                  let firstRow = annotate FileCtxt (spaces (cast $ nsize + 2) <+> pipe)
                  source <- lines <$> getCurrentElabSource
                  case (sr1 == er1, sr2 == er2, sr1 == sr2) of
                       (True, True, True) => do
                         let line = fileCtxt pipe <++> maybe emptyDoc pretty0 (elemAt source sr1)
                         let emph = fileCtxt pipe <++> spaces (cast sc1) <+> error (pretty0 (replicate (ec1 `minus` sc1) '^'))
                                      <+> spaces (cast $ sc2 `minus` ec1) <+> error (pretty0 (replicate (ec2 `minus` sc2) '^'))
                         pure $ vsep [emptyDoc, head, firstRow, fileCtxt (space <+> byShow (sr1 + 1)) <++> align (vsep [line, emph]), emptyDoc]
                       (True, True, False) => do
                         let line1 = fileCtxt pipe <++> maybe emptyDoc pretty0 (elemAt source sr1)
                         let emph1 = fileCtxt pipe <++> spaces (cast sc1) <+> error (pretty0 (replicate (ec1 `minus` sc1) '^'))
                         let line2 = fileCtxt pipe <++> maybe emptyDoc pretty0 (elemAt source sr2)
                         let emph2 = fileCtxt pipe <++> spaces (cast sc2) <+> error (pretty0 (replicate (ec2 `minus` sc2) '^'))
                         let numbered = if (sr2 `minus` er1) <= 1
                                           then []
                                           else addLineNumbers nsize (sr1 + 1) (pretty0 <$> extractRange (sr1 + 1) (sr2 `minus` 1) source)
                         pure $ vsep $ [emptyDoc, head, firstRow, fileCtxt (space <+> byShow (sr1 + 1)) <++> align (vsep [line1, emph1])]
                            ++ numbered
                            ++ [fileCtxt (space <+> byShow (sr2 + 1)) <++> align (vsep [line2, emph2]), emptyDoc]
                       (True, False, _) => do
                         let line = fileCtxt pipe <++> maybe emptyDoc pretty0 (elemAt source sr1)
                         let emph = fileCtxt pipe <++> spaces (cast sc1) <+> error (pretty0 (replicate (ec1 `minus` sc1) '^'))
                         pure $ vsep $ [emptyDoc, head, firstRow, fileCtxt (space <+> byShow (sr1 + 1)) <++> align (vsep [line, emph])]
                            ++ addLineNumbers nsize (sr1 + 1) (pretty0 <$> extractRange (sr1 + 1) (Prelude.max er1 er2) source)
                            ++ [emptyDoc]
                       (False, True, True) => do
                         let line = fileCtxt pipe <++> maybe emptyDoc pretty0 (elemAt source sr1)
                         let emph = fileCtxt pipe <++> spaces (cast sc1) <+> error (pretty0 (replicate (ec1 `minus` sc1) '^'))
                         pure $ vsep $ [emptyDoc, head, firstRow, fileCtxt (space <+> byShow (sr1 + 1)) <++> align (vsep [line, emph])]
                            ++ addLineNumbers nsize (sr1 + 1) (pretty0 <$> extractRange (sr1 + 1) (Prelude.max er1 er2) source)
                            ++ [emptyDoc]
                       (False, True, False) => do
                         let top = addLineNumbers nsize sr1 (pretty0 <$> extractRange sr1 (sr2 `minus` 1) source)
                         let line = fileCtxt pipe <++> maybe emptyDoc pretty0 (elemAt source sr2)
                         let emph = fileCtxt pipe <++> spaces (cast sc2) <+> error (pretty0 (replicate (ec2 `minus` sc2) '^'))
                         pure $ vsep $ [emptyDoc, head, firstRow] ++ top ++ [fileCtxt (space <+> byShow (sr2 + 1)) <++> align (vsep [line, emph]), emptyDoc]
                       (_, _, _) => pure $ vsep (emptyDoc :: head :: addLineNumbers nsize sr1 (pretty0 <$> extractRange sr1 er2 source)) <+> line

pwarningRaw : {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto excerpts : Excerpts} ->
              Warning -> Core (Doc IdrisAnn)
pwarningRaw (ParserWarning fc w)
    = pure $ pretty0 (warningText w) <+> line <+> !(ploc fc)
pwarningRaw (UnreachableClause fc env tm)
    = pure $ errorDesc (reflow "Unreachable clause:"
        <++> code !(pshow env tm))
        <+> line <+> !(ploc fc)
pwarningRaw (ShadowingGlobalDefs fc ns)
    = pure $ vcat
    $ reflow "We are about to implicitly bind the following lowercase names."
   :: reflow "You may be unintentionally shadowing the associated global definitions:"
   :: map pshadowing (forget ns)
   `snoc` !(ploc fc)
  where
    pshadowing : (Name, List1 Name) -> Doc IdrisAnn
    pshadowing (n, ns) = indent 2 $ hsep $
                           pretty0 n
                        :: reflow "is shadowing"
                        :: punctuate comma (map pretty0 (forget ns))

pwarningRaw (IncompatibleVisibility fc vx vy n)
    = pure $ warning (code (pretty0 (sugarName n))
        <++> reflow "has been forward-declared with"
        <++> keyword (pretty0 vx) <++> reflow "visibility, cannot change to"
        <++> keyword (pretty0 vy) <+> reflow ". This will be an error in a later release.")
        <+> line <+> !(ploc fc)

pwarningRaw (ShadowingLocalBindings fc ns)
    = pure $ vcat
    [ reflow "You may be unintentionally shadowing the following local bindings:"
    , indent 2 $ concatWith (surround (comma <+> space)) $ map (code . pretty0 . fst) $ forget ns
    , !(ploc fc)
    ]

pwarningRaw (Deprecated fc s fcAndName)
    = pure $ "Deprecation warning:" <++> pretty0 s <+> line <+> !(ploc fc)
pwarningRaw (GenericWarn fc s)
    = pure $ vcat [pretty0 s, !(ploc fc)]

pwarning : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           Warning -> Core (Doc IdrisAnn)
pwarning wrn = pwarningRaw {excerpts = WithSource o} !(toFullNames wrn)

-- What a name with no definition may have been meant as, shown after the
-- error that names it: nothing where no name in scope is spelled like it.
didYouMean : {auto c : Ref Ctxt Defs} -> Name -> Core (Doc IdrisAnn)
didYouMean n = pure $ case !(misspellings n) of
  [] => emptyDoc
  [m] => reflow "Did you mean:" <++> code (pretty0 m) <+> "?"
  m :: ms => let (xs, x) = unsnoc (m ::: ms) in
       reflow "Did you mean any of:"
       <++> concatWith (surround (comma <+> space)) (map (code . pretty0) xs)
       <+> comma <++> "or" <++> code (pretty0 x) <+> "?"

perrorRaw : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto excerpts : Excerpts} ->
            Error -> Core (Doc IdrisAnn)
perrorRaw (Fatal err) = perrorRaw err
perrorRaw (CantConvert fc gam env l r)
    = withCtxt gam $
        pure $ errorDesc (hsep [ reflow "Mismatch between" <+> colon
                 , code !(pshow env l)
                 , "and"
                 , code !(pshow env r) <+> dot
                 ]) <+> line <+> !(ploc fc)
perrorRaw (CantSolveEq fc gam env l r)
    = withCtxt gam $
        pure $ errorDesc (hsep [ reflow "Can't solve constraint between" <+> colon
                     , code !(pshow env l)
                     , "and"
                     , code !(pshow env r) <+> dot
                     ]) <+> line <+> !(ploc fc)
perrorRaw (PatternVariableUnifies fc fct env n tm)
    = do let (min, max) = order fc fct
         pure $ errorDesc (hsep [ reflow "Pattern variable"
                  , code (prettyVar n)
                  , reflow "unifies with" <+> colon
                  , code !(pshow env tm) <+> dot
                  ]) <+> line <+> !(ploc2 min max) <+> line
                     <+> reflow "Suggestion: Use the same name for both pattern variables, since they unify."
  where
    prettyVar : Name -> Doc IdrisAnn
    prettyVar (PV n _) = prettyVar n
    prettyVar n = pretty0 n
    order : FC -> FC -> (FC, FC)
    order fc1 fc2 =
      let Just (_, sr1, sc1) = isNonEmptyFC fc1
           | Nothing => (EmptyFC, fc2)
          Just (_, sr2, sc2) = isNonEmptyFC fc2
           | Nothing => (fc1, EmptyFC)
      in if sr1 < sr2 then (fc1, fc2) else if sr1 == sr2 && sc1 < sc2 then (fc1, fc2) else (fc2, fc1)
perrorRaw (CyclicMeta fc env n tm)
    = pure $ errorDesc (reflow "Cycle detected in solution of metavariable"
        <++> meta (pretty0 !(prettyName n)) <++> equals
        <++> code !(pshow env tm)) <+> line <+> !(ploc fc)
perrorRaw (WhenUnifying fc gam env x y err)
    = withCtxt gam $
        pure $ errorDesc (reflow "When unifying:" <+> line
                  <+> "    " <+> code !(pshow env x) <+> line <+> "and:" <+> line
                  <+> "    " <+> code !(pshow env y)) <+> line <+> !(perrorRaw err)
                  <+> !(fallbackLoc fc err)
perrorRaw (ValidCase fc env (Left tm))
    = pure $ errorDesc (code !(pshow env tm) <++> reflow "is not a valid impossible case.")
        <+> line <+> !(ploc fc)
perrorRaw (ValidCase fc env (Right err))
    = pure $ errorDesc (reflow "Impossible pattern gives an error" <+> colon)
        <+> line <+> !(perrorRaw err) <+> !(fallbackLoc fc err)
perrorRaw (UndefinedName fc x)
    = pure $ errorDesc (reflow "Undefined name" <++> code (pretty0 x) <+> dot) <++> line <+> !(ploc fc)
        <+> !(didYouMean x)
perrorRaw (InvisibleName fc n (Just ns))
    = pure $ errorDesc ("Name" <++> code (pretty0 n) <++> reflow "is inaccessible since"
        <++> code (pretty0 ns) <++> reflow "is not explicitly imported.")
        <+> line <+> !(ploc fc)
        <+> line <+> reflow "Suggestion: add an explicit" <++> keyword "export" <++> "or" <++> keyword ("public" <++> "export")
        <++> reflow "modifier. By default, all names are" <++> keyword "private" <++> reflow "in namespace blocks."
perrorRaw (InvisibleName fc x Nothing)
    = pure $ errorDesc ("Name" <++> code (pretty0 x) <++> reflow "is private.") <+> line <+> !(ploc fc)
        <+> line <+> reflow "Suggestion: add an explicit" <++> keyword "export" <++> "or" <++> keyword ("public" <++> "export")
        <++> reflow "modifier. By default, all names are" <++> keyword "private" <++> reflow "in namespace blocks."
perrorRaw (BadTypeConType fc n)
    = pure $ errorDesc (reflow "Return type of" <++> code (pretty0 n) <++> reflow "must be" <++> code "Type"
        <+> dot) <+> line <+> !(ploc fc)
perrorRaw (BadDataConType fc n fam)
    = pure $ errorDesc (reflow "Return type of" <++> code (pretty0 n) <++> reflow "must be in"
        <++> code (pretty0 fam)) <++> line <+> !(ploc fc)
perrorRaw (NotCovering fc n IsCovering)
    = pure $ errorDesc (reflow "Internal error" <++> parens (reflow "Coverage of" <++> code (pretty0 n)))
perrorRaw (NotCovering fc n (MissingCases cs))
    = pure $ errorDesc (code (pretty0 !(prettyName n)) <++> reflow "is not covering.")
        <+> line <+> !(ploc fc) <+> line
        <+> reflow "Missing cases" <+> colon <+> line
        <+> indent 4 (vsep !(traverse (pshow Env.empty) cs)) <+> line
perrorRaw (NotCovering fc n (NonCoveringCall ns))
    = pure $ errorDesc (pretty0 !(prettyName n) <++> reflow "is not covering.")
        <+> line <+> !(ploc fc) <+> line
        <+> reflow "Calls non covering function" <+>
        case ns of
             [fn] => space <+> pretty0 fn
             _ => pretty0 's' <+> colon <++> concatWith (surround (comma <+> space)) (pretty0 <$> ns)
perrorRaw (NotTotal fc n r)
    = pure $ errorDesc (code (pretty0 !(prettyName n)) <++> reflow "is not total," <++> pretty0 r)
        <+> line <+> !(ploc fc)
perrorRaw ImpossibleCase
    = pure $ errorDesc (reflow "<ImpossibleCase: this should never be displayed>")
perrorRaw (LinearUsed fc count n)
    = pure $ errorDesc (reflow "There are" <++> byShow count <++> reflow "uses of linear name"
        <++> code (pretty0 (sugarName n)) <+> dot)
        <++> line <+> !(ploc fc)
        <+> line <+> reflow "Suggestion: linearly bounded variables must be used exactly once."
perrorRaw (LinearMisuse fc n exp ctx)
    = if isErased exp
         then pure $ errorDesc (code (pretty0 n) <++> reflow "is not accessible in this context.")
                <+> line <+> !(ploc fc)
         else pure $ errorDesc (reflow "Trying to use" <++> prettyRig exp <++> "name"
                <++> code (pretty0 (sugarName n)) <++> "in" <++> prettyRel ctx <++> "context.")
                <+> line <+> !(ploc fc)
  where
    prettyRig : RigCount -> Doc ann
    prettyRig = elimSemi "irrelevant"
                         "linear"
                         (const "unrestricted")

    prettyRel : RigCount -> Doc ann
    prettyRel = elimSemi "irrelevant"
                         "relevant"
                         (const "non-linear")
perrorRaw (BorrowPartial fc env tm arg)
    = pure $ errorDesc (code !(pshow env tm) <++> reflow "borrows argument" <++> code !(pshow env arg)
        <++> reflow "so must be fully applied.")
        <+> line <+> !(ploc fc)
perrorRaw (BorrowPartialType fc env tm)
    = pure $ errorDesc (code !(pshow env tm) <++>
        reflow "borrows, so must return a concrete type.") <+> line <+> !(ploc fc)
perrorRaw (AmbiguousName fc ns)
    = pure $ errorDesc (reflow "Ambiguous name" <++> code (cast $ prettyList ns))
        <+> line <+> !(ploc fc)
perrorRaw (AmbiguousElab fc env ts_in)
    = do pp <- getPPrint
         setPPrint ({ fullNamespace := True } pp)
         catch (do ts_show <- traverse (\(gam, t) => withCtxt gam (pshow env t)) ts_in
                   let res = vsep [ errorDesc (reflow "Ambiguous elaboration. Possible results" <+> colon)
                                  , indent 4 (vsep ts_show)
                                  ] <+> line <+> !(ploc fc)
                   setPPrint pp
                   pure res)
               (\err => do setPPrint pp
                           throw err)
perrorRaw (AmbiguousSearch fc env tgt ts)
    = pure $ vsep [ errorDesc (reflow "Multiple solutions found in search of" <+> colon)
                  , indent 4 !(pshowNoNorm env tgt)
                  , !(ploc fc)
                  , reflow "Possible correct results" <+> colon
                  , indent 4 (vsep !(traverse (pshowNoNorm env) ts))
                  ]
perrorRaw (AllFailed ts)
    = case allUndefined ts of
           Just e => perrorRaw e
           _ => pure $ errorDesc (reflow "Sorry, I can't find any elaboration which works. All errors" <+> colon) <+> line
                  <+> vsep !(traverse pAlterror ts)
  where
    pAlterror : (Maybe Name, Error) -> Core (Doc IdrisAnn)
    pAlterror (Just n, err)
       = pure $ "If" <++> code (pretty0 !(aliasName !(getFullName n))) <+> colon <++> !(perrorRaw err)
    pAlterror (Nothing, err)
       = pure $ reflow "Possible error" <+> colon <+> line <+> indent 4 !(perrorRaw err)
perrorRaw (RecordTypeNeeded fc _)
    = pure $ errorDesc (reflow "Can't infer type for this record update.") <+> line <+> !(ploc fc)
perrorRaw (DuplicatedRecordUpdatePath fc ps)
    = pure $ vcat $
      errorDesc (reflow "Duplicated record update paths:")
      :: map (indent 2 . reAnnotate Syntax . prettyFieldPath) ps
      ++ [line <+> !(ploc fc)]
perrorRaw (NotRecordField fc fld Nothing)
    = pure $ errorDesc (code (pretty0 fld) <++> reflow "is not part of a record type.") <+> line <+> !(ploc fc)
perrorRaw (NotRecordField fc fld (Just ty))
    = pure $ errorDesc (reflow "Record type" <++> code (pretty0 !(getFullName ty)) <++> reflow "has no field"
        <++> code (pretty0 fld) <+> dot) <+> line <+> !(ploc fc)
perrorRaw (NotRecordType fc ty)
    = pure $ errorDesc (code (pretty0 !(getFullName ty)) <++> reflow "is not a record type.") <+> line <+> !(ploc fc)
perrorRaw (IncompatibleFieldUpdate fc flds)
    = pure $ reflow "Field update" <++> reAnnotate Syntax (prettyFieldPath flds)
             <++> reflow "not compatible with other updates at" <+> colon <+> line <+> !(ploc fc)
perrorRaw (InvalidArgs fc env [n] tm)
    = pure $ errorDesc (code (pretty0 n) <++> reflow "is not a valid argument in" <++> !(pshow env tm)
        <+> dot) <+> line <+> !(ploc fc)
perrorRaw (InvalidArgs fc env ns tm)
    = pure $ errorDesc (concatWith (surround (comma <+> space)) (code . pretty0 <$> ns)
        <++> reflow "are not valid arguments in" <++> !(pshow env tm) <+> dot)
        <+> line <+> !(ploc fc)
perrorRaw (TryWithImplicits fc env imps)
    = pure $ errorDesc (reflow "Need to bind implicits"
        <++> concatWith (surround (comma <+> space)) !(traverse (tshow env) imps) <+> dot)
        <+> line <+> !(ploc fc)
  where
    tshow : {vars : _} ->
            Env Term vars -> (Name, Term vars) -> Core (Doc IdrisAnn)
    tshow env (n, ty) = pure $ pretty0 n <++> colon <++> code !(pshow env ty)
perrorRaw (BadUnboundImplicit fc env n ty)
    = pure $ errorDesc (reflow "Can't bind name" <++> code (pretty0 (nameRoot n))
        <++> reflow "with type" <++> code !(pshow env ty)
        <+> colon) <+> line <+> !(ploc fc) <+> line <+> reflow "Suggestion: try an explicit bind."
perrorRaw (CantSolveGoal fc gam env g reason)
    = do res <- withCtxt gam $ do
           let (_ ** (env', g')) = dropEnv env g
           pure $ errorDesc (reflow "Can't find an implementation for" <++> code !(pshow env' g')
                    <+> dot) <+> line <+> !(ploc fc)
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
                         _ => line <+> reflow "through" <++> concatWith (surround " --> ") (pretty0 <$> hints)
        pure $ errorDesc (reflow "Can't find an implementation: the search grows from"
                    <++> code !(pshow eenv egoal) <++> reflow "to" <++> code !(pshow lenv lgoal)
                    <+> dot) <+> line <+> !(ploc fc) <+> chain
                    <+> line <+> reflow "Suggestion: break the recursive hint cycle or supply an explicit implementation."

perrorRaw (DeterminingArg fc n i env g)
    = pure $ errorDesc (reflow "Can't find an implementation for" <++> code !(pshow env g) <+> line
        <+> reflow "since I can't infer a value for argument" <++> code (pretty0 n) <+> dot)
        <+> line <+> !(ploc fc)
perrorRaw (UnsolvedHoles hs)
    = pure $ errorDesc (reflow "Unsolved holes" <+> colon) <+> line <+> !(prettyHoles hs)
  where
    prettyHoles : List (FC, Name) -> Core (Doc IdrisAnn)
    prettyHoles [] = pure emptyDoc
    prettyHoles ((fc, n) :: hs)
        = pure $ meta (pretty0 n) <++> reflow "introduced at:" <++> !(ploc fc) <+> !(prettyHoles hs)
perrorRaw (CantInferArgType fc env n h ty)
    = pure $ errorDesc (reflow "Can't infer type for argument" <++> code (pretty0 n)) <+> line
        <+> "Got" <++> code !(pshow env ty) <++> reflow "with hole" <++> meta (pretty0 h) <+> dot
        <+> line <+> !(ploc fc)
perrorRaw (SolvedNamedHole fc env h tm)
    = pure $ errorDesc (reflow "Named hole" <++> meta (pretty0 h)
        <++> reflow "has been solved by unification.") <+> line
        <+> "Result" <+> colon <++> code !(pshow env tm)
        <+> line <+> !(ploc fc)
perrorRaw (VisibilityError fc vx x vy y)
    = pure $ errorDesc (keyword (pretty0 vx) <++> code (pretty0 (sugarName x))
        <++> reflow "cannot refer to" <++> keyword (pretty0 vy) <++> code (pretty0 (sugarName y)))
        <+> line <+> !(ploc fc)
perrorRaw (NonLinearPattern fc n)
    = pure $ errorDesc (reflow "Non linear pattern" <++> code (pretty0 (sugarName n)) <+> dot)
        <+> line <+> !(ploc fc)
perrorRaw (BadPattern fc n)
    = pure $ errorDesc (reflow "Pattern not allowed here" <+> colon <++> code (pretty0 n) <+> dot)
        <+> line <+> !(ploc fc)
perrorRaw (NoDeclaration fc n)
    = pure $ errorDesc (reflow "No type declaration for" <++> code (pretty0 n) <+> dot)
        <+> line <+> !(ploc fc) <+> !(didYouMean n)
perrorRaw (AlreadyDefined fc n)
    = pure $ errorDesc (code (pretty0 n) <++> reflow "is already defined.")
        <+> line <+> !(ploc fc)
perrorRaw (NotFunctionType fc env tm)
    = pure $ errorDesc (code !(pshow env tm) <++> reflow "is not a function type.")
        <+> line <+> !(ploc fc)
perrorRaw (RewriteNoChange fc env rule ty)
    = pure $ errorDesc (reflow "Rewriting by" <++> code !(pshow env rule)
        <++> reflow "did not change type" <++> code !(pshow env ty) <+> dot)
        <+> line <+> !(ploc fc)
perrorRaw (NotRewriteRule fc env rule)
    = pure $ errorDesc (code !(pshow env rule) <++> reflow "is not a rewrite rule type.")
        <+> line <+> !(ploc fc)
perrorRaw (CaseCompile fc n DifferingArgNumbers)
    = pure $ errorDesc (reflow "Patterns for" <++> code (pretty0 !(prettyName n))
       <++> reflow "have differing numbers of arguments.")
        <+> line <+> !(ploc fc)
perrorRaw (CaseCompile fc n DifferingTypes)
    = pure $ errorDesc (reflow "Patterns for" <++> code (pretty0 !(prettyName n))
       <++> reflow "require matching on different types.")
        <+> line <+> !(ploc fc)
perrorRaw (CaseCompile fc n UnknownType)
    = pure $ errorDesc (reflow "Can't infer type to match in"
       <++> code (pretty0 !(prettyName n)) <+> dot)
        <+> line <+> !(ploc fc)
perrorRaw (BadDotPattern fc env reason x y)
    = pure $ errorDesc (reflow "Can't match on" <++> code !(pshow env x)
        <++> parens (pretty reason) <+> dot) <+> line <+> !(ploc fc)
perrorRaw (MatchTooSpecific fc env tm)
    = pure $ errorDesc (reflow "Can't match on" <++> code !(pshow env tm)
        <++> reflow "as it must have a polymorphic type.") <+> line <+> !(ploc fc)
perrorRaw (BadImplicit fc str)
    = pure $ errorDesc (reflow "Can't infer type for unbound implicit name" <++> code (pretty0 str) <+> dot)
        <+> line <+> !(ploc fc) <+> line <+> reflow "Suggestion: try making it a bound implicit."
perrorRaw (GenericMsg fc str) = pure $ pretty0 str <+> line <+> !(ploc fc)
perrorRaw (GenericMsgSol fc header solutionHeader solutions)
    = pure $ pretty0 header <+> line <+> !(ploc fc)
       <+> line
       <+> fromString "\{solutionHeader}:" <+> line
       <+> indent 1 (vsep (map (\s => "-" <++> pretty0 s) solutions))
perrorRaw (OperatorBindingMismatch fc expected actual opName rhs candidates)
    = pure $ "Operator" <++> pretty0 !(getFullName (fromEither opName)) <++> "is"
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
      spellingCandidates : List (Doc IdrisAnn)
      spellingCandidates = case candidates of
                              [] => []
                              [x] => ["Did you mean" <++> enclose "'" "'" (pretty0 x) <++> "?"]
                              xs => ["Did you mean either of:" <++> hcat (punctuate ", "
                                       (map (enclose "'" "'" . pretty0) xs)) <++> "?"]


      moduleDiagnostic : Doc IdrisAnn
      moduleDiagnostic = case expected of
                              UndeclaredFixity => "Import a module that exports a suitable fixity."
                              (DeclaredFixity e) => "Hide or remove the fixity at" <++> byShow e.fc
                                  <++> "and import a module that exports a compatible fixity."

      infixOpName : Doc IdrisAnn
      infixOpName = case opName of
                         Left backtickedOp => enclose "`" "`" (byShow backtickedOp)
                         Right symbolOp => byShow symbolOp

      displayFixityInfo : FixityInfo -> BindingModifier -> Doc IdrisAnn
      displayFixityInfo (MkFixityInfo fc1 vis _ fix precedence) NotBinding
        = byShow vis <++> byShow fix <++> byShow precedence <++> pretty0 (fromEither opName)
      displayFixityInfo (MkFixityInfo _ vis _ fix precedence) usedBinder
        = byShow vis <++> byShow usedBinder <++> byShow fix <++> byShow precedence <++> pretty0 (fromEither opName)

      printE : Doc () -> Doc IdrisAnn
      printE x = reAnnotate (const Code) x

      expressionDiagnostic : List (Doc IdrisAnn)
      expressionDiagnostic = case expected of
          UndeclaredFixity => []
          DeclaredFixity e => let sentence = "Write the expression using" <++> byShow e.bindingInfo <++> "syntax:"
            in pure $ sentence <++> enclose "'" "'" (case e.bindingInfo of
                    NotBinding =>
                       printE actual.getLhs <++> infixOpName <++> printE rhs
                    Autobind =>
                       parens (maybe "_" printE actual.getBoundPat <++> "<-"
                               <++> printE actual.getLhs)
                       <++> infixOpName <++> printE rhs
                    Typebind =>
                       parens (maybe "_" printE actual.getBoundPat <++> ":"
                               <++> printE actual.getLhs)
                       <++> infixOpName <++> printE rhs
                    ) <+> dot


      fixityDiagnostic : Doc IdrisAnn
      fixityDiagnostic = case expected of
           UndeclaredFixity => "Define a new fixity:" <++> "infixr 0" <++> infixOpName
           (DeclaredFixity fix) =>
            "Change the fixity defined at" <++> pretty0 fix.fc <++> "to"
            <++> enclose "'" "'" (displayFixityInfo fix actual.getBinder)
            <+> dot

      printBindingModifier : BindingModifier -> Doc IdrisAnn
      printBindingModifier NotBinding = "a regular"
      printBindingModifier Typebind = "a type-binding (typebind)"
      printBindingModifier Autobind = "an automatically-binding (autobind)"

      printBindingInfo : FixityDeclarationInfo -> Doc IdrisAnn
      printBindingInfo UndeclaredFixity = "a regular"
      printBindingInfo (DeclaredFixity x) = printBindingModifier x.bindingInfo


perrorRaw (TTCError msg)
    = pure $ errorDesc (reflow "Error in TTC file" <+> colon <++> byShow msg)
perrorRaw (FileErr fname err)
    = pure $ errorDesc (reflow "File error in" <++> pretty0 fname <++> colon)
       <++> byShow err
perrorRaw (CantFindPackage fname)
    = pure $ errorDesc (reflow "Can't find package " <++> pretty0 fname)
perrorRaw (LazyImplicitFunction fc)
    = pure $ errorDesc (reflow "Implicit lazy functions are not yet supported.") <+> line <+> !(ploc fc)
perrorRaw (LazyPatternVar fc)
    = pure $ errorDesc (reflow "Defining lazy functions via pattern matching is not yet supported.") <+> line <+> !(ploc fc)
perrorRaw (LexFail fc msg)
    = pure $ errorDesc (pretty0 msg) <+> line <+> !(ploc fc)
perrorRaw (ParseFail ((fc, msg) ::: Nil))
    = pure $ errorDesc (pretty0 msg) <+> line <+> !(ploc fc)
perrorRaw (ParseFail errs)
    = do -- The last alternative's error is shown, and how many others failed.
         let (fc, msg) = List1.last errs
         let others = pred (length (nub (forget errs)))
         pure $ errorDesc (reflow "Couldn't parse any alternatives" <+> colon) <+> line
           <+> warning (pretty0 "1: \{msg}") <+> line <+> !(ploc fc)
           <+> (if others == 0 then emptyDoc else meta (pretty0 "... (\{show others} others)"))
perrorRaw (ModuleNotFound fc ns)
    = pure $ errorDesc ("Module" <++> annotate FileCtxt (pretty0 ns) <++> reflow "not found")
        <+> line <+> !(ploc fc)
perrorRaw (InternalError str) = pure $ errorDesc (reflow "INTERNAL ERROR" <+> colon) <++> pretty0 str
perrorRaw (Unsupported fc r)
    = pure $ errorDesc (pretty0 ("unsupported: " ++ refusal r) <+> dot) <+> line <+> !(ploc fc)
        <+> line <+> reflow ("Suggestion: " ++ guidance r)
  where
    -- Why the pragma is refused: what it would have the checker do.
    reason : Refused p -> String
    reason RunsScript = "runs an explicit elaborator script, which this compiler does not support"
    reason Exports = "names a function for a foreign language to call, and this compiler has no foreign interface"
    reason ExportsByOldName = "names a function for a foreign language to call, and this compiler has no foreign interface"
    reason Starts = "names an expression for a REPL session to run, and this compiler runs no REPL"

    refusal : CheckerRefusal -> String
    refusal (RefusedPragma p why) = "the pragma %" ++ Pragma.spelling p ++ " " ++ reason why
    refusal (RefusedElab op) = "unsupported elaborator operation " ++ show op
    refusal (Script p _)
        = "the package field `\{propertySpelling p}` runs a shell script, which this compiler does not run"

    guidance : CheckerRefusal -> String
    guidance (RefusedPragma _ RunsScript) = "write the generated definitions directly instead of running elaborator reflection."
    guidance (RefusedElab _) = "use a pure expression macro with supported elaborator operations."
    guidance (RefusedPragma _ Exports) = "remove the foreign export pragma; foreign code cannot call into Idris in this compiler."
    guidance (RefusedPragma _ ExportsByOldName) = "remove the foreign export pragma; foreign code cannot call into Idris in this compiler."
    guidance (RefusedPragma _ Starts) = "define `main : IO ()` instead of a `%start` REPL entry point."
    guidance (Script _ _) = "remove the package build hook and run build steps outside the `.ipkg` file."
perrorRaw (UserError str) = pure . errorDesc $ pretty0 str
perrorRaw (BadMultiline fc str)
  = pure $ errorDesc (reflow "While processing multi-line string" <+> dot <++> pretty0 str <+> dot)
      <+> line <+> !(ploc fc)

perrorRaw (FailingDidNotFail fc)
  = pure $ errorDesc (reflow "Failing block did not fail" <+> dot)
    <+> line <+> !(ploc fc)
perrorRaw (FailingWrongError fc msg err)
  = pure $ vcat [ errorDesc (reflow "Failing block failed with the wrong error" <+> dot)
                , !(ploc fc)
                , "Expected" <++> dquote <+> pretty0 msg <+> dquote <++> "but got:"
                , vsep !(traverse perrorRaw (forget err))
                ]

perrorRaw (InType fc n err)
    = pure $ hsep [ errorDesc (reflow "While processing type of" <++> code (pretty0 !(prettyName n))) <+> dot
                  , !(perrorRaw err)
                  ] <+> !(fallbackLoc fc err)
perrorRaw (InCon n err)
    = pure $ hsep [ errorDesc (reflow "While processing constructor" <++> code (pretty0 !(prettyName n.val))) <+> dot
                  , !(perrorRaw err)
                  ] <+> !(fallbackLoc n.fc err)
perrorRaw (InLHS fc n err)
    = pure $ hsep [ errorDesc (reflow "While processing left hand side of" <++> code (pretty0 !(prettyName n))) <+> dot
                  , !(perrorRaw err)
                  ] <+> !(fallbackLoc fc err)
perrorRaw (InRHS fc n err)
    = pure $ hsep [ errorDesc (reflow "While processing right hand side of" <++> code (pretty0 !(prettyName n))) <+> dot
                  , !(perrorRaw err)
                  ] <+> !(fallbackLoc fc err)

perrorRaw (WarningAsError warn) = pwarningRaw warn

export
perror : {auto c : Ref Ctxt Defs} ->
         {auto s : Ref Syn SyntaxInfo} ->
         {auto o : Ref ROpts REPLOpts} ->
         Error -> Core (Doc IdrisAnn)
perror err = perrorRaw {excerpts = WithSource o} !(toFullNames err)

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
  LogTopic -> FC -> Maybe String -> List1 Error -> Core (Maybe Error)
wrongFailure _ _ Nothing _ = pure Nothing
wrongFailure topic fc (Just msg) errs = do
  texts <- traverse errorText (forget errs)
  logC topic 10 $ pure "Failing block based on \{show msg} failed with \{show texts}"
  let expected = unwords (words msg)
  pure $ toMaybe (not (any (\text => expected `isInfixOf` unwords (words text)) texts))
                 (FailingWrongError fc msg errs)

export
display : {auto c : Ref Ctxt Defs} ->
          {auto s : Ref Syn SyntaxInfo} ->
          {auto o : Ref ROpts REPLOpts} ->
          Error -> Core (Doc IdrisAnn)
display err = do
  pure $ annotate Error "Error:" <++> !(perror err)

export
displayWarning : {auto c : Ref Ctxt Defs} ->
                 {auto s : Ref Syn SyntaxInfo} ->
                 {auto o : Ref ROpts REPLOpts} ->
                 Warning -> Core (Doc IdrisAnn)
displayWarning w
    = pure $ annotate Warning "Warning:" <++> !(pwarning w)
