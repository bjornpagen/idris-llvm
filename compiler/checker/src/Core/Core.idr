-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Core

import Core.Context.Context
import Core.Env
import public Core.WithData

import Data.List
import Data.List1
import Data.SnocList
import Data.Vect

import Parser.Lexer.Pragma
import Parser.Lexer.Property
import public Parser.Warning

import Libraries.Data.List01
import Libraries.Data.IMaybe
import Libraries.Text.PrettyPrint.Prettyprinter
import Libraries.Text.PrettyPrint.Prettyprinter.Util

import public Data.IORef
import System.File

%default total

public export
data TTCErrorMsg
    = Format String Int Int
    | EndOfBuffer String
    | Corrupt String

public export
data CaseError = DifferingArgNumbers
               | DifferingTypes
               | MatchErased (vars ** (Env Term vars, Term vars))
               | NotFullyApplied Name
               | UnknownType

public export
data DotReason = NonLinearVar
               | VarApplied
               | NotConstructor
               | ErasedArg
               | UserDotted
               | UnknownDot
               | UnderAppliedCon

export
Show DotReason where
  show NonLinearVar = "Non linear pattern variable"
  show VarApplied = "Variable applied to arguments"
  show NotConstructor = "Not a constructor application or primitive"
  show ErasedArg = "Erased argument"
  show UserDotted = "User dotted"
  show UnknownDot = "Unknown reason"
  show UnderAppliedCon = "Under-applied constructor"

export
Pretty ann DotReason where
  pretty NonLinearVar = reflow "Non linear pattern variable"
  pretty VarApplied = reflow "Variable applied to arguments"
  pretty NotConstructor = reflow "Not a constructor application or primitive"
  pretty ErasedArg = reflow "Erased argument"
  pretty UserDotted = reflow "User dotted"
  pretty UnknownDot = reflow "Unknown reason"
  pretty UnderAppliedCon = reflow "Under-applied constructor"

||| A pragma the checker refuses where it reads it, by what it would have
||| the checker do: each means something outside the language this compiler
||| compiles, so the checker cannot go on past it.
public export
data Refused : KwPragma -> Type where
  ||| `%runElab` runs an elaborator script while the program is elaborated
  ||| (reading and writing files among what a script may do).
  RunsScript : Refused KwRunElab
  ||| `%export` names a function's symbol for a foreign language to call.
  Exports : Refused KwExport
  ||| `%nomangle`, `%export`'s old spelling.
  ExportsByOldName : Refused KwNoMangle
  ||| `%start` names the expression a REPL session runs first.
  Starts : Refused KwStart

||| Whether the checker refuses a pragma, with the evidence of why.
export
refusedPragma : (p : KwPragma) -> Maybe (Refused p)
refusedPragma KwRunElab = Just RunsScript
refusedPragma KwExport = Just Exports
refusedPragma KwNoMangle = Just ExportsByOldName
refusedPragma KwStart = Just Starts
refusedPragma _ = Nothing

||| A package property whose value is a shell script, run around a build,
||| an install or a clean.
public export
data IsScript : Property -> Type where
  BeforeBuild : IsScript PropPrebuild
  AfterBuild : IsScript PropPostbuild
  BeforeInstall : IsScript PropPreinstall
  AfterInstall : IsScript PropPostinstall
  BeforeClean : IsScript PropPreclean
  AfterClean : IsScript PropPostclean

||| What the checker refuses where it reads it, by what it is: a construct
||| outside the language this compiler compiles, which the checker cannot
||| go on past. The compiler the checker runs in files each under its own
||| rule; the message is the error's rendering.
public export
data CheckerRefusal : Type where
  ||| A pragma, and why it is refused.
  RefusedPragma : (p : KwPragma) -> Refused p -> CheckerRefusal
  RefusedElab : Name -> CheckerRefusal
  ||| A package's script.
  Script : (p : Property) -> (0 _ : IsScript p) -> CheckerRefusal

export
Eq CheckerRefusal where
  RefusedPragma p _ == RefusedPragma q _ = p == q
  RefusedElab x == RefusedElab y = x == y
  Script p _ == Script q _ = p == q
  _ == _ = False

public export
data Warning : Type where
     ParserWarning : FC -> ParseWarning -> Warning
     UnreachableClause : {vars : _} ->
                         FC -> Env Term vars -> Term vars -> Warning
     ShadowingGlobalDefs : FC -> List1 (Name, List1 Name) -> Warning
     ||| Soft-breaking change, make an error later.
     ||| @ original Originally declared visibility on forward decl
     ||| @ new      Incompatible new visibility on actual declaration.
     IncompatibleVisibility : FC -> (original : Visibility) ->
                              (new : Visibility) -> Name -> Warning
     ||| First FC is type
     ||| @ shadowed list of names which are shadowed,
     |||   where they originally appear
     |||   and where they are shadowed
     ShadowingLocalBindings : FC -> (shadowed : List1 (String, FC, FC)) -> Warning
     ||| A warning about a deprecated definition. Supply an FC and Name to
     ||| have the documentation for the definition printed with the warning.
     Deprecated : FC -> String -> Maybe (FC, Name) -> Warning
     GenericWarn : FC -> String -> Warning

%name Warning wrn

-- All possible errors, carrying a location
public export
data Error : Type where
     Fatal : Error -> Error -- flag as unrecoverable (so don't postpone awaiting further info)
     CantConvert : {vars : _} ->
                   FC -> Context -> Env Term vars -> Term vars -> Term vars -> Error
     CantSolveEq : {vars : _} ->
                   FC -> Context -> Env Term vars -> Term vars -> Term vars -> Error
     PatternVariableUnifies : {vars : _} ->
                              FC -> FC -> Env Term vars -> Name -> Term vars -> Error
     CyclicMeta : {vars : _} ->
                  FC -> Env Term vars -> Name -> Term vars -> Error
     WhenUnifying : {vars : _} ->
                    FC -> Context -> Env Term vars -> Term vars -> Term vars -> Error -> Error
     ValidCase : {vars : _} ->
                 FC -> Env Term vars -> Either (Term vars) Error -> Error

     UndefinedName : FC -> Name -> Error
     InvisibleName : FC -> Name -> Maybe Namespace -> Error
     BadTypeConType : FC -> Name -> Error
     BadDataConType : FC -> Name -> Name -> Error
     NotCovering : FC -> Name -> Covering -> Error
     NotTotal : FC -> Name -> PartialReason -> Error
     ImpossibleCase : Error
        -- ^ Not a true error.
        -- Thrown deliberately to signal the coverage checker that a case is impossible
        -- (e.g. pattern match against an empty type).
     LinearUsed : FC -> Nat -> Name -> Error
     LinearMisuse : FC -> Name -> RigCount -> RigCount -> Error
     BorrowPartial : {vars : _} ->
                     FC -> Env Term vars -> Term vars -> Term vars -> Error
     BorrowPartialType : {vars : _} ->
                         FC -> Env Term vars -> Term vars -> Error
     AmbiguousName : FC -> List Name -> Error
     AmbiguousElab : {vars : _} ->
                     FC -> Env Term vars -> List (Context, Term vars) -> Error
     AmbiguousSearch : {vars : _} ->
                       FC -> Env Term vars -> Term vars -> List (Term vars) -> Error
     AllFailed : List (Maybe Name, Error) -> Error
     RecordTypeNeeded : {vars : _} ->
                        FC -> Env Term vars -> Error
     DuplicatedRecordUpdatePath : FC -> List (List String) -> Error
     NotRecordField : FC -> String -> Maybe Name -> Error
     NotRecordType : FC -> Name -> Error
     IncompatibleFieldUpdate : FC -> List String -> Error
     InvalidArgs : {vars : _} ->
                        FC -> Env Term vars -> List Name -> Term vars -> Error
     TryWithImplicits : {vars : _} ->
                        FC -> Env Term vars -> List (Name, Term vars) -> Error
     BadUnboundImplicit : {vars : _} ->
                          FC -> Env Term vars -> Name -> Term vars -> Error
     CantSolveGoal : {vars : _} ->
                     FC -> Context -> Env Term vars -> Term vars ->
                     Maybe Error -> Error
     DeterminingArg : {vars : _} ->
                      FC -> Name -> Int -> Env Term vars -> Term vars -> Error
     ||| The refusal of a program whose automatic search grows: a later goal
     ||| of one of its paths embeds an earlier goal of the same type
     ||| constructor, and no later round of elaboration can change that. A
     ||| search that never ends meets such a pair, so the search stops there,
     ||| by construction, with no count. The goals are closed over their
     ||| environments and read in the context given; the names are the hints
     ||| between them, in the order the search applied them.
     GrowingSearch : FC -> Context ->
                     (earlier, later : ClosedTerm) -> (hints : List Name) -> Error
     UnsolvedHoles : List (FC, Name) -> Error
     CantInferArgType : {vars : _} ->
                        FC -> Env Term vars -> Name -> Name -> Term vars -> Error
     SolvedNamedHole : {vars : _} ->
                       FC -> Env Term vars -> Name -> Term vars -> Error
     VisibilityError : FC -> Visibility -> Name -> Visibility -> Name -> Error
     NonLinearPattern : FC -> Name -> Error
     BadPattern : FC -> Name -> Error
     NoDeclaration : FC -> Name -> Error
     AlreadyDefined : FC -> Name -> Error
     NotFunctionType : {vars : _} ->
                       FC -> Env Term vars -> Term vars -> Error
     RewriteNoChange : {vars : _} ->
                       FC -> Env Term vars -> Term vars -> Term vars -> Error
     NotRewriteRule : {vars : _} ->
                      FC -> Env Term vars -> Term vars -> Error
     CaseCompile : FC -> Name -> CaseError -> Error

     MatchTooSpecific : {vars : _} ->
                        FC -> Env Term vars -> Term vars -> Error
     BadDotPattern : {vars : _} ->
                     FC -> Env Term vars -> DotReason -> Term vars -> Term vars -> Error
     BadImplicit : FC -> String -> Error
     GenericMsg : FC -> String -> Error
     GenericMsgSol : FC -> (message : String) ->
                           (solutionHeader : String) -> (solutions : List String) -> Error
     -- The use site's expressions are kept as the documents an error
     -- prints, rendered where the error is raised.
     OperatorBindingMismatch :
         FC -> (expectedFixity : FixityDeclarationInfo) -> (use_site : OperatorLHSInfo (Doc ())) ->
         -- left: backticked, right: op symbolds
         (opName : Either Name Name) -> (rhs : Doc ()) -> (candidates : List String) -> Error
     TTCError : TTCErrorMsg -> Error
     FileErr : String -> FileError -> Error
     CantFindPackage : String -> Error
     LazyImplicitFunction : FC -> Error
     LazyPatternVar :  FC -> Error
     LitFail : FC -> Error
     LexFail : FC -> String -> Error
     ParseFail : List1 (FC, String) -> Error
     ModuleNotFound : FC -> ModuleIdent -> Error
     CyclicImports : List ModuleIdent -> Error
     ForceNeeded : Error
     InternalError : String -> Error
     ||| The program refused where this is thrown, by the compiler this
     ||| checker runs in, which records what it refused where it keeps its
     ||| refusals: this carries nothing, since the checker imports nothing of
     ||| that compiler's.
     ProgramRefused : Error
     ||| A construct the checker refuses where it reads it.
     Unsupported : FC -> CheckerRefusal -> Error
     UserError : String -> Error
     ||| Contains list of specifiers for which foreign call cannot be resolved
     BadMultiline : FC -> String -> Error
     FailingDidNotFail : FC -> Error
     FailingWrongError : FC -> String -> List1 Error -> Error

     InType : FC -> Name -> Error -> Error
     InCon : WithFC Name -> Error -> Error
     InLHS : FC -> Name -> Error -> Error
     InRHS : FC -> Name -> Error -> Error

     WarningAsError : Warning -> Error

%name Error err

export
Show TTCErrorMsg where
  show (Format file ver exp) =
    let age = if ver < exp then "older" else "newer" in
        "TTC data is in an " ++ age ++ " format, file: " ++ file ++ ", expected version: " ++ show exp ++ ", actual version: " ++ show ver
  show (EndOfBuffer when) = "End of buffer when reading " ++ when
  show (Corrupt ty) = "Corrupt TTC data for " ++ ty

getWarningLoc : Warning -> FC
getWarningLoc (ParserWarning fc _) = fc
getWarningLoc (UnreachableClause fc _ _) = fc
getWarningLoc (ShadowingGlobalDefs fc _) = fc
getWarningLoc (IncompatibleVisibility loc _ _ _) = loc
getWarningLoc (ShadowingLocalBindings fc _) = fc
getWarningLoc (Deprecated fc _ fcAndName) = fromMaybe fc (fst <$> fcAndName)
getWarningLoc (GenericWarn fc _) = fc

export
getErrorLoc : Error -> Maybe FC
getErrorLoc (Fatal err) = getErrorLoc err
getErrorLoc (CantConvert loc _ _ _ _) = Just loc
getErrorLoc (CantSolveEq loc _ _ _ _) = Just loc
getErrorLoc (PatternVariableUnifies loc _ _ _ _) = Just loc
getErrorLoc (CyclicMeta loc _ _ _) = Just loc
getErrorLoc (WhenUnifying loc _ _ _ _ _) = Just loc
getErrorLoc (ValidCase loc _ _) = Just loc
getErrorLoc (UndefinedName loc _) = Just loc
getErrorLoc (InvisibleName loc _ _) = Just loc
getErrorLoc (BadTypeConType loc _) = Just loc
getErrorLoc (BadDataConType loc _ _) = Just loc
getErrorLoc (NotCovering loc _ _) = Just loc
getErrorLoc (NotTotal loc _ _) = Just loc
getErrorLoc ImpossibleCase = Nothing
getErrorLoc (LinearUsed loc _ _) = Just loc
getErrorLoc (LinearMisuse loc _ _ _) = Just loc
getErrorLoc (BorrowPartial loc _ _ _) = Just loc
getErrorLoc (BorrowPartialType loc _ _) = Just loc
getErrorLoc (AmbiguousName loc _) = Just loc
getErrorLoc (AmbiguousElab loc _ _) = Just loc
getErrorLoc (AmbiguousSearch loc _ _ _) = Just loc
getErrorLoc (AllFailed ((_, x) :: _)) = getErrorLoc x
getErrorLoc (AllFailed []) = Nothing
getErrorLoc (RecordTypeNeeded loc _) = Just loc
getErrorLoc (DuplicatedRecordUpdatePath loc _) = Just loc
getErrorLoc (NotRecordField loc _ _) = Just loc
getErrorLoc (NotRecordType loc _) = Just loc
getErrorLoc (IncompatibleFieldUpdate loc _) = Just loc
getErrorLoc (InvalidArgs loc _ _ _) = Just loc
getErrorLoc (TryWithImplicits loc _ _) = Just loc
getErrorLoc (BadUnboundImplicit loc _ _ _) = Just loc
getErrorLoc (CantSolveGoal loc _ _ _ _) = Just loc
getErrorLoc (DeterminingArg loc _ _ _ _) = Just loc
getErrorLoc (GrowingSearch loc _ _ _ _) = Just loc
getErrorLoc (UnsolvedHoles ((loc, _) :: _)) = Just loc
getErrorLoc (UnsolvedHoles []) = Nothing
getErrorLoc (CantInferArgType loc _ _ _ _) = Just loc
getErrorLoc (SolvedNamedHole loc _ _ _) = Just loc
getErrorLoc (VisibilityError loc _ _ _ _) = Just loc
getErrorLoc (NonLinearPattern loc _) = Just loc
getErrorLoc (BadPattern loc _) = Just loc
getErrorLoc (NoDeclaration loc _) = Just loc
getErrorLoc (AlreadyDefined loc _) = Just loc
getErrorLoc (NotFunctionType loc _ _) = Just loc
getErrorLoc (RewriteNoChange loc _ _ _) = Just loc
getErrorLoc (NotRewriteRule loc _ _) = Just loc
getErrorLoc (CaseCompile loc _ _) = Just loc
getErrorLoc (MatchTooSpecific loc _ _) = Just loc
getErrorLoc (BadDotPattern loc _ _ _ _) = Just loc
getErrorLoc (BadImplicit loc _) = Just loc
getErrorLoc (GenericMsg loc _) = Just loc
getErrorLoc (GenericMsgSol loc _ _ _) = Just loc
getErrorLoc (TTCError _) = Nothing
getErrorLoc (FileErr _ _) = Nothing
getErrorLoc (CantFindPackage _) = Nothing
getErrorLoc (LazyImplicitFunction loc) = Just loc
getErrorLoc (LazyPatternVar loc) = Just loc
getErrorLoc (LitFail loc) = Just loc
getErrorLoc (LexFail loc _) = Just loc
getErrorLoc (ParseFail ((loc, _) ::: _)) = Just loc
getErrorLoc (ModuleNotFound loc _) = Just loc
getErrorLoc (CyclicImports _) = Nothing
getErrorLoc ForceNeeded = Nothing
getErrorLoc (InternalError _) = Nothing
getErrorLoc ProgramRefused = Nothing
getErrorLoc (Unsupported loc _) = Just loc
getErrorLoc (UserError _) = Nothing
getErrorLoc (BadMultiline loc _) = Just loc
getErrorLoc (InType _ _ err) = getErrorLoc err
getErrorLoc (InCon _ err) = getErrorLoc err
getErrorLoc (FailingDidNotFail loc) = Just loc
getErrorLoc (FailingWrongError loc _ _) = Just loc
getErrorLoc (InLHS _ _ err) = getErrorLoc err
getErrorLoc (InRHS _ _ err) = getErrorLoc err
getErrorLoc (WarningAsError warn) = Just (getWarningLoc warn)
getErrorLoc (OperatorBindingMismatch loc _ _ _ _ _) = Just loc

killWarningLoc : Warning -> Warning
killWarningLoc (ParserWarning fc x) = ParserWarning emptyFC x
killWarningLoc (UnreachableClause fc x y) = UnreachableClause emptyFC x y
killWarningLoc (ShadowingGlobalDefs fc xs) = ShadowingGlobalDefs emptyFC xs
killWarningLoc (IncompatibleVisibility fc x y z) = IncompatibleVisibility emptyFC x y z
killWarningLoc (ShadowingLocalBindings fc xs) =
    ShadowingLocalBindings emptyFC $ (\(n, _, _) => (n, emptyFC, emptyFC)) <$> xs
killWarningLoc (Deprecated fc x y) = Deprecated emptyFC x (map ((emptyFC,) . snd) y)
killWarningLoc (GenericWarn fc x) = GenericWarn emptyFC x

-- The errors an error holds are walked by functions of their own, so
-- that each recursive call is on a part of the error it was given.
mutual
  export
  killErrorLoc : Error -> Error
  killErrorLoc (Fatal err) = Fatal (killErrorLoc err)
  killErrorLoc (CantConvert fc x y z w) = CantConvert emptyFC x y z w
  killErrorLoc (CantSolveEq fc x y z w) = CantSolveEq emptyFC x y z w
  killErrorLoc (PatternVariableUnifies fc fct x y z) = PatternVariableUnifies emptyFC emptyFC x y z
  killErrorLoc (CyclicMeta fc x y z) = CyclicMeta emptyFC x y z
  killErrorLoc (WhenUnifying fc x y z w err) = WhenUnifying emptyFC x y z w (killErrorLoc err)
  killErrorLoc (ValidCase fc x y) = ValidCase emptyFC x y
  killErrorLoc (UndefinedName fc x) = UndefinedName emptyFC x
  killErrorLoc (InvisibleName fc x y) = InvisibleName emptyFC x y
  killErrorLoc (BadTypeConType fc x) = BadTypeConType emptyFC x
  killErrorLoc (BadDataConType fc x y) = BadDataConType emptyFC x y
  killErrorLoc (NotCovering fc x y) = NotCovering emptyFC x y
  killErrorLoc ImpossibleCase = ImpossibleCase
  killErrorLoc (NotTotal fc x y) = NotTotal emptyFC x y
  killErrorLoc (LinearUsed fc k x) = LinearUsed emptyFC k x
  killErrorLoc (LinearMisuse fc x y z) = LinearMisuse emptyFC x y z
  killErrorLoc (BorrowPartial fc x y z) = BorrowPartial emptyFC x y z
  killErrorLoc (BorrowPartialType fc x y) = BorrowPartialType emptyFC x y
  killErrorLoc (AmbiguousName fc xs) = AmbiguousName emptyFC xs
  killErrorLoc (AmbiguousElab fc x xs) = AmbiguousElab emptyFC x xs
  killErrorLoc (AmbiguousSearch fc x y xs) = AmbiguousSearch emptyFC x y xs
  killErrorLoc (AllFailed xs) = AllFailed (killFailedLocs xs)
  killErrorLoc (RecordTypeNeeded fc x) = RecordTypeNeeded emptyFC x
  killErrorLoc (DuplicatedRecordUpdatePath fc xs) = DuplicatedRecordUpdatePath emptyFC xs
  killErrorLoc (NotRecordField fc x y) = NotRecordField emptyFC x y
  killErrorLoc (NotRecordType fc x) = NotRecordType emptyFC x
  killErrorLoc (IncompatibleFieldUpdate fc xs) = IncompatibleFieldUpdate emptyFC xs
  killErrorLoc (InvalidArgs fc x xs y) = InvalidArgs emptyFC x xs y
  killErrorLoc (TryWithImplicits fc x xs) = TryWithImplicits emptyFC x xs
  killErrorLoc (BadUnboundImplicit fc x y z) = BadUnboundImplicit emptyFC x y z
  killErrorLoc (CantSolveGoal fc x y z w) = CantSolveGoal emptyFC x y z w
  killErrorLoc (DeterminingArg fc x y z w) = DeterminingArg emptyFC x y z w
  killErrorLoc (GrowingSearch fc gam e l hs) = GrowingSearch emptyFC gam e l hs
  killErrorLoc (UnsolvedHoles xs) = UnsolvedHoles xs
  killErrorLoc (CantInferArgType fc x y z w) = CantInferArgType emptyFC x y z w
  killErrorLoc (SolvedNamedHole fc x y z) = SolvedNamedHole emptyFC x y z
  killErrorLoc (VisibilityError fc x y z w) = VisibilityError emptyFC x y z w
  killErrorLoc (NonLinearPattern fc x) = NonLinearPattern emptyFC x
  killErrorLoc (BadPattern fc x) = BadPattern emptyFC x
  killErrorLoc (NoDeclaration fc x) = NoDeclaration emptyFC x
  killErrorLoc (AlreadyDefined fc x) = AlreadyDefined emptyFC x
  killErrorLoc (NotFunctionType fc x y) = NotFunctionType emptyFC x y
  killErrorLoc (RewriteNoChange fc x y z) = RewriteNoChange emptyFC x y z
  killErrorLoc (NotRewriteRule fc x y) = NotRewriteRule emptyFC x y
  killErrorLoc (CaseCompile fc x y) = CaseCompile emptyFC x y
  killErrorLoc (MatchTooSpecific fc x y) = MatchTooSpecific emptyFC x y
  killErrorLoc (BadDotPattern fc x y z w) = BadDotPattern emptyFC x y z w
  killErrorLoc (BadImplicit fc x) = BadImplicit emptyFC x
  killErrorLoc (GenericMsg fc x) = GenericMsg emptyFC x
  killErrorLoc (GenericMsgSol fc x y z) = GenericMsgSol emptyFC x y z
  killErrorLoc (TTCError x) = TTCError x
  killErrorLoc (FileErr x y) = FileErr x y
  killErrorLoc (CantFindPackage x) = CantFindPackage x
  killErrorLoc (LazyImplicitFunction fc) = LazyImplicitFunction emptyFC
  killErrorLoc (LazyPatternVar fc) = LazyPatternVar emptyFC
  killErrorLoc (LitFail fc) = LitFail emptyFC
  killErrorLoc (LexFail fc x) = LexFail emptyFC x
  killErrorLoc (ParseFail xs) = ParseFail $ map ((emptyFC,) . snd) $ xs
  killErrorLoc (ModuleNotFound fc x) = ModuleNotFound emptyFC x
  killErrorLoc (CyclicImports xs) = CyclicImports xs
  killErrorLoc ForceNeeded = ForceNeeded
  killErrorLoc (InternalError x) = InternalError x
  killErrorLoc ProgramRefused = ProgramRefused
  killErrorLoc (Unsupported fc r) = Unsupported emptyFC r
  killErrorLoc (UserError x) = UserError x
  killErrorLoc (BadMultiline fc x) = BadMultiline emptyFC x
  killErrorLoc (FailingDidNotFail fc) = FailingDidNotFail emptyFC
  killErrorLoc (FailingWrongError fc x (e ::: es)) = FailingWrongError emptyFC x (killErrorLoc e ::: killErrorLocs es)
  killErrorLoc (InType fc x err) = InType emptyFC x (killErrorLoc err)
  killErrorLoc (InCon x err) = InCon (NoFC x.val) (killErrorLoc err)
  killErrorLoc (InLHS fc x err) = InLHS emptyFC x (killErrorLoc err)
  killErrorLoc (InRHS fc x err) = InRHS emptyFC x (killErrorLoc err)
  killErrorLoc (WarningAsError wrn) = WarningAsError (killWarningLoc wrn)
  killErrorLoc (OperatorBindingMismatch fc expected actual opName rhs candidates)
               = OperatorBindingMismatch emptyFC expected actual opName rhs candidates

  killFailedLocs : List (Maybe Name, Error) -> List (Maybe Name, Error)
  killFailedLocs [] = []
  killFailedLocs ((n, e) :: es) = (n, killErrorLoc e) :: killFailedLocs es

  killErrorLocs : List Error -> List Error
  killErrorLocs [] = []
  killErrorLocs (e :: es) = killErrorLoc e :: killErrorLocs es


-- Core is the elaborator's monad: a function of the world that ends with
-- an error or a result, not an IO action wrapped in a record. Its
-- combinators and primitive readers pass that world linearly.
export
record Core t where
  constructor MkCore
  runCore : PrimIO (Either Error t)

-- One computation, then another given its result. The world the second
-- runs in is the one the first was given, as the prelude's io_bind passes
-- it: a world matched out of an IORes is erased in the code the stock
-- compiler generates, so a computation applied to it would be a closed
-- term, which common subexpression elimination lifts to the top level and
-- runs once, when the program loads.
%inline
seqCore : PrimIO a -> (a -> PrimIO b) -> PrimIO b
seqCore act k = toPrim (io_bind (fromPrim act) (\x => fromPrim (k x)))

export %inline
coreRun : Core a ->
          (Error -> IO b) -> (a -> IO b) -> IO b
coreRun act err ok = fromPrim (seqCore (runCore act) (\r => toPrim (either err ok r)))

||| Runs a `Core` action constructed on demand inside the resulting `IO`, so
||| the `IO` closure captures only the thunk's own arguments rather than a
||| pre-built `Core` closure.
export
coreRunLazy : (() -> Core a) -> (Error -> IO a) -> IO a
coreRunLazy mk err = fromPrim (\w =>
  case runCore (mk ()) w of
    MkIORes (Right x) w' => MkIORes x w'
    MkIORes (Left e)  w' => toPrim (err e) w')

export %inline
coreFail : Error -> Core a
coreFail e = MkCore (\w => MkIORes (Left e) w)

export %inline
wrapError : (Error -> Error) -> Core a -> Core a
wrapError fe prog
    = MkCore (seqCore (runCore prog) (\r, w => MkIORes (mapFst fe r) w))

-- An IO reader that already returns the elaborator's result needs no
-- second success wrapper and bind to unpack it.
export %inline
coreResult : PrimIO (Either Error a) -> Core a
coreResult = MkCore

-- This would be better if we restrict it to a limited set of IO operations
export
%inline
coreLift : IO a -> Core a
coreLift op = MkCore (seqCore (toPrim op) (\a, w => MkIORes (Right a) w))

{- Monad, Applicative, Traversable are specialised by hand for Core.
In theory, this shouldn't be necessary, but it turns out that Idris 1 doesn't
specialise interfaces under 'case' expressions, and this has a significant
impact on both compile time and run time.

Of course it would be a good idea to fix this in Idris, but it's not an urgent
thing on the road to self hosting, and we can make sure this isn't a problem
in the next version (i.e., in this project...)! -}

-- Functor (specialised)
export %inline
map : (a -> b) -> Core a -> Core b
map f a
    = MkCore (seqCore (runCore a) (\r, w => MkIORes (map f r) w))

export %inline
(<$>) : (a -> b) -> Core a -> Core b
(<$>) f a
    = MkCore (seqCore (runCore a) (\r, w => MkIORes (map f r) w))

export %inline
(<$) : b -> Core a -> Core b
(<$) x a = map (\_ => x) a

export %inline
ignore : Core a -> Core ()
ignore a = map (\_ => ()) a

-- This would be better if we restrict it to a limited set of IO operations
export
%inline
coreLift_ : IO a -> Core ()
coreLift_ op = ignore (coreLift op)

-- Monad (specialised)
export %inline
(>>=) : Core a -> (a -> Core b) -> Core b
(>>=) act f
    = MkCore (seqCore (runCore act)
                      (\r => either (\err => toPrim (io_pure (Left err)))
                                    (\val => runCore (f val))
                                    r))

export %inline
(>>) : Core () -> Lazy (Core a) -> Core a
ma >> mb = ma >>= (\_ => mb)

-- Flipped bind
export %inline
(=<<) : (a -> Core b) -> Core a -> Core b
(=<<) f m = m >>= f

-- Kleisli compose
export %inline
(>=>) : (a -> Core b) -> (b -> Core c) -> (a -> Core c)
f >=> g = (g =<<) . f

-- Applicative (specialised)
export %inline
pure : a -> Core a
pure x = MkCore (\w => MkIORes (Right x) w)

-- The applicative combinators run both computations, whether or not the
-- first fails, and then combine the results, the first error winning.
export %inline
(<*>) : Core (a -> b) -> Core a -> Core b
(<*>) f a
    = MkCore (seqCore (runCore f) (\rf => seqCore (runCore a) (\ra, w => MkIORes (rf <*> ra) w)))

export %inline
(*>) : Core a -> Core b -> Core b
(*>) a b
    = MkCore (seqCore (runCore a) (\ra => seqCore (runCore b) (\rb, w => MkIORes (ra *> rb) w)))

export %inline
(<*) : Core a -> Core b -> Core a
(<*) a b
    = MkCore (seqCore (runCore a) (\ra => seqCore (runCore b) (\rb, w => MkIORes (ra <* rb) w)))

export %inline
when : Bool -> Lazy (Core ()) -> Core ()
when True f = f
when False f = pure ()


export %inline
unless : Bool -> Lazy (Core ()) -> Core ()
unless = when . not

iwhen : (b : Bool) -> Lazy (Core a) -> Core (IMaybe b a)
iwhen True f = Just <$> f
iwhen False _ = pure Nothing

export
iunless : (b : Bool) -> Lazy (Core a) -> Core (IMaybe (not b) a)
iunless b f = iwhen (not b) f

export %inline
whenJust : Maybe a -> (a -> Core ()) -> Core ()
whenJust (Just a) k = k a
whenJust Nothing k = pure ()

export
iwhenJust : IMaybe b a -> (a -> Core ()) -> Core ()
iwhenJust (Just a) k = k a
iwhenJust Nothing k = pure ()

-- Control.Catchable in Idris 1, just copied here (but maybe no need for
-- it since we'll only have the one instance for Core Error...)
public export
interface Catchable m t | m where
    throw : {0 a : Type} -> t -> m a
    catch : m a -> (t -> m a) -> m a

    breakpoint : m a -> m (Either t a)

export %inline
catchCore : Core a -> (Error -> Core a) -> Core a
catchCore prog h
    = MkCore (seqCore (runCore prog)
                      (\r => either (\e => runCore (h e))
                                    (\val => toPrim (io_pure (Right val)))
                                    r))

export %inline
breakpointCore : Core a -> Core (Either Error a)
breakpointCore prog
    = MkCore (seqCore (runCore prog) (\r, w => MkIORes (Right r) w))

export
Catchable Core Error where
  catch = catchCore
  breakpoint = breakpointCore
  throw = coreFail

-- Prelude.Monad.foldlM hand specialised for Core
export
foldlC : Foldable t => (a -> b -> Core a) -> a -> t b -> Core a
foldlC fm a0 = foldl (\ma,b => ma >>= flip fm b) (pure a0)

-- Traversable (specialised)
traverse' : (a -> Core b) -> List a -> List b -> Core (List b)
traverse' f [] acc = pure (reverse acc)
traverse' f (x :: xs) acc
    = traverse' f xs (!(f x) :: acc)

%inline
export
traverse : (a -> Core b) -> List a -> Core (List b)
traverse f xs = traverse' f xs []

namespace SnocList
  -- Traversable (specialised)
  traverse' : (a -> Core b) -> SnocList a -> SnocList b -> Core (SnocList b)
  traverse' f [<] acc = pure acc
  traverse' f (xs :< x) acc
      = traverse' f xs (acc :< !(f x))

  %inline
  export
  traverse : (a -> Core b) -> SnocList a -> Core (SnocList b)
  traverse f xs = traverse' f (reverse xs) [<]

export
mapMaybeM : (a -> Core (Maybe b)) -> List a -> Core (List b)
mapMaybeM f = go [<] where
  go : SnocList b -> List a -> Core (List b)
  go acc [] = pure (acc <>> [])
  go acc (a::as) = do
    mb <- f a
    go (maybe id (flip (:<)) mb acc) as

%inline
export
for : List a -> (a -> Core b) -> Core (List b)
for = flip traverse

export
traverseList1 : (a -> Core b) -> List1 a -> Core (List1 b)
traverseList1 f xxs
    = let x = head xxs
          xs = tail xxs in
          [| f x ::: traverse f xs |]

export
traverseVect : (a -> Core b) -> Vect n a -> Core (Vect n b)
traverseVect f [] = pure []
traverseVect f (x :: xs) = [| f x :: traverseVect f xs |]

export
traverseList01 : (a -> Core b) -> List01 ne a -> Core (List01 ne b)
traverseList01 f [] = pure []
traverseList01 f (x :: xs) = [| f x :: traverseList01 f xs |]

%inline
export
traverseOpt : (a -> Core b) -> Maybe a -> Core (Maybe b)
traverseOpt f Nothing = pure Nothing
traverseOpt f (Just x) = map Just (f x)

export
traversePair : (a -> Core b) -> (w, a) -> Core (w, b)
traversePair f (w, a) = (w,) <$> f a

namespace List
  export
  traverse_ : (a -> Core b) -> List a -> Core ()
  traverse_ f [] = pure ()
  traverse_ f (x :: xs)
      = Core.do ignore (f x)
                traverse_ f xs

  %inline
  export
  for_ : List a -> (a -> Core ()) -> Core ()
  for_ = flip traverse_

  export
  sequence : List (Core a) -> Core (List a)
  sequence [] = pure []
  sequence (x :: xs) = [| x :: sequence xs |]

export
traverseList1_ : (a -> Core b) -> List1 a -> Core ()
traverseList1_ f xxs
    = do let x = head xxs
         let xs = tail xxs
         ignore (f x)
         traverse_ f xs

namespace SnocList
  traverse_' : (a -> Core b) -> SnocList a -> Core ()
  traverse_' f [<] = pure ()
  traverse_' f (xs :< x)
      = Core.do _ <- f x
                traverse_' f xs

  export
  traverse_ : (a -> Core b) -> SnocList a -> Core ()
  traverse_ f xs = traverse_' f (reverse xs)

-- The payload of a combination of metadata, traversed; the metadata stays.
-- Each combination has a `traverse` of its own, so that the name resolves
-- by the type it is applied to, as it does for a list.
namespace WithFC
  %inline export
  traverse : (ty -> Core sy) -> WithFC ty -> Core (WithFC sy)
  traverse f (MkFCVal fc x) = MkFCVal fc <$> f x

namespace WithName
  %inline export
  traverse : (ty -> Core sy) -> WithName ty -> Core (WithName sy)
  traverse f (MkWithName n x) = MkWithName n <$> f x

namespace WithFCTyName
  %inline export
  traverse : (ty -> Core sy) -> WithFCTyName ty -> Core (WithFCTyName sy)
  traverse f (MkWithFCTyName fc n x) = MkWithFCTyName fc n <$> f x

namespace WithRigName
  %inline export
  traverse : (ty -> Core sy) -> WithRigName ty -> Core (WithRigName sy)
  traverse f (MkWithRigName r n x) = MkWithRigName r n <$> f x

namespace WithFCRigName
  %inline export
  traverse : (ty -> Core sy) -> WithFCRigName ty -> Core (WithFCRigName sy)
  traverse f (MkWithFCRigName fc r n x) = MkWithFCRigName fc r n <$> f x

namespace WithNameOpts
  %inline export
  traverse : (ty -> Core sy) -> WithNameOpts ty -> Core (WithNameOpts sy)
  traverse f (MkWithNameOpts n o x) = MkWithNameOpts n o <$> f x

namespace WithFCDocRigNames
  %inline export
  traverse : (ty -> Core sy) -> WithFCDocRigNames ty -> Core (WithFCDocRigNames sy)
  traverse f (MkWithFCDocRigNames fc d r ns x) = MkWithFCDocRigNames fc d r ns <$> f x

namespace PiInfo
  export
  traverse : (a -> Core b) -> PiInfo a -> Core (PiInfo b)
  traverse f Explicit = pure Explicit
  traverse f Implicit = pure Implicit
  traverse f AutoImplicit = pure AutoImplicit
  traverse f (DefImplicit t) = pure (DefImplicit !(f t))

namespace PiBindData
  export
  traverse : (a -> Core b) -> PiBindData a -> Core (PiBindData b)
  traverse f (MkPiBindData info boundType) = MkPiBindData <$> traverse f info <*> f boundType

namespace Binder
  export
  traverse : (a -> Core b) -> Binder a -> Core (Binder b)
  traverse f (Lam fc c p ty) = pure $ Lam fc c !(traverse f p) !(f ty)
  traverse f (Let fc c val ty) = pure $ Let fc c !(f val) !(f ty)
  traverse f (Pi fc c p ty) = pure $ Pi fc c !(traverse f p) !(f ty)
  traverse f (PVar fc c p ty) = pure $ PVar fc c !(traverse f p) !(f ty)
  traverse f (PLet fc c val ty) = pure $ PLet fc c !(f val) !(f ty)
  traverse f (PVTy fc c ty) = pure $ PVTy fc c !(f ty)

-- A metavariable's arguments and a binder's terms are walked by functions of
-- their own rather than by `traverse`, in its order and stopping at the
-- first failure as it does, so that each recursive call is on a part of the
-- term it was given and the traversal is total by its structure.
export
total
mapTermM : ({vars : _} -> Term vars -> Core (Term vars)) ->
           ({vars : _} -> Term vars -> Core (Term vars))
mapTermM f = goTerm where

    goTerm : {vars : _} -> Term vars -> Core (Term vars)
    goTerms : {vars : _} -> List (Term vars) -> Core (List (Term vars))
    goPiInfo : {vars : _} -> PiInfo (Term vars) -> Core (PiInfo (Term vars))
    goBinder : {vars : _} -> Binder (Term vars) -> Core (Binder (Term vars))

    goTerms [] = pure []
    goTerms (t :: ts) = pure (!(goTerm t) :: !(goTerms ts))

    goPiInfo Implicit = pure Implicit
    goPiInfo Explicit = pure Explicit
    goPiInfo AutoImplicit = pure AutoImplicit
    goPiInfo (DefImplicit t) = pure (DefImplicit !(goTerm t))

    goBinder (Lam fc c p ty) = pure $ Lam fc c !(goPiInfo p) !(goTerm ty)
    goBinder (Let fc c val ty) = pure $ Let fc c !(goTerm val) !(goTerm ty)
    goBinder (Pi fc c p ty) = pure $ Pi fc c !(goPiInfo p) !(goTerm ty)
    goBinder (PVar fc c p ty) = pure $ PVar fc c !(goPiInfo p) !(goTerm ty)
    goBinder (PLet fc c val ty) = pure $ PLet fc c !(goTerm val) !(goTerm ty)
    goBinder (PVTy fc c ty) = pure $ PVTy fc c !(goTerm ty)

    goTerm tm@(Local {}) = f tm
    goTerm tm@(Ref {}) = f tm
    goTerm (Meta fc n i args) = f =<< Meta fc n i <$> goTerms args
    goTerm (Bind fc x bd sc) = f =<< Bind fc x <$> goBinder bd <*> goTerm sc
    goTerm (App fc fn arg) = f =<< App fc <$> goTerm fn <*> goTerm arg
    goTerm (As fc u as pat) = f =<< As fc u <$> goTerm as <*> goTerm pat
    goTerm (TDelayed fc la d) = f =<< TDelayed fc la <$> goTerm d
    goTerm (TDelay fc la ty arg) = f =<< TDelay fc la <$> goTerm ty <*> goTerm arg
    goTerm (TForce fc la t) = f =<< TForce fc la <$> goTerm t
    goTerm tm@(PrimVal {}) = f tm
    goTerm (Erased fc (Dotted t)) = f =<< Erased fc . Dotted <$> goTerm t
    goTerm tm@(Erased {}) = f tm
    goTerm tm@(TType {}) = f tm

-- A dot tells the pattern matcher not to look. A type or a body reads the
-- term itself, so none is kept where a pattern becomes a type.
export
total
undotted : {vars : _} -> Term vars -> Core (Term vars)
undotted = mapTermM plain where
    plain : {vs : _} -> Term vs -> Core (Term vs)
    plain (Erased _ (Dotted t)) = pure t
    plain t = pure t

export
anyM : (a -> Core Bool) -> List a -> Core Bool
anyM f [] = pure False
anyM f (x :: xs)
    = if !(f x)
         then pure True
         else anyM f xs

namespace SnocList
  anyM' : (a -> Core Bool) -> SnocList a -> Core Bool
  anyM' f [<] = pure False
  anyM' f (xs :< x)
      = if !(f x)
          then pure True
          else anyM' f xs

  export
  anyM : (a -> Core Bool) -> SnocList a -> Core Bool
  anyM f xs = anyM' f (reverse xs)

export
allM : (a -> Core Bool) -> List a -> Core Bool
allM f [] = pure True
allM f (x :: xs)
    = if !(f x)
         then allM f xs
         else pure False

export
filterM : (a -> Core Bool) -> List a -> Core (List a)
filterM p [] = pure []
filterM p (x :: xs)
    = if !(p x)
         then do xs' <- filterM p xs
                 pure (x :: xs')
         else filterM p xs

export
newRef : (0 x : label) -> t -> Core (Ref x t)
newRef x val
    = do ref <- coreLift (newIORef val)
         pure (MkRef ref)

export %inline
get : (0 x : label) -> {auto ref : Ref x a} -> Core a
get x {ref = MkRef io} = coreLift (readIORef io)

export %inline
put : (0 x : label) -> {auto ref : Ref x a} -> a -> Core ()
put x {ref = MkRef io} val = coreLift (writeIORef io val)

export %inline
update : (0 x : label) -> {auto ref : Ref x a} -> (a -> a) -> Core ()
update x {ref = MkRef io} f
  = coreLift (io_bind (readIORef io) (\v => writeIORef io (f v)))

export
wrapRef : (0 x : label) -> {auto ref : Ref x a} ->
          (a -> Core ()) ->
          Core b ->
          Core b
wrapRef x onClose op
  = do v <- get x
       let restore = put x v >> onClose v
       o <- catch op $ \err =>
              do restore
                 throw err
       restore
       pure o

export
writeFile : (fname : String) -> (content : String) -> Core ()
writeFile fname content =
  coreLift (writeFile fname content) >>= \case
    Right () => pure ()
    Left err => throw $ FileErr fname err

-- Reading a file is the base library's, which is not total.
export covering
readFile : (fname : String) -> Core String
readFile fname =
  coreLift (readFile fname) >>= \case
    Right content => pure content
    Left err => throw $ FileErr fname err

namespace Functor

  export
  [CORE] Functor Core where
    map = Core.map

namespace Applicative

  export
  [CORE] Applicative Core using Functor.CORE where
    pure = Core.pure
    (<*>) = Core.(<*>)

namespace Monad

  export
  [CORE] Monad Core using Applicative.CORE where
    (>>=) = Core.(>>=)
    join mma = Core.(>>=) mma id
