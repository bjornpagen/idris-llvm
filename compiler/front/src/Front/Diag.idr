-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Structured 4-field unsupported diagnostics and closed refusal taxonomy.
module Front.Diag

import Core.FC
import Core.Name.Namespace
import UOp.Typed

%default total

||| Closed taxonomy of user-program refusal categories.
public export
data RefusalKind
  = RefForeign | RefRawPointer | RefFinalizer | RefEscapeHatch | RefPolymorphism
  | RefPrimitive | RefElaboration | RefDependentField | RefLibrary | RefThreads
  | RefProcess | RefSignal | RefCycle | RefPragma | RefProgram | RefDeprecated
  | RefType | RefHook | RefUniqueness | RefUnsupported

public export
refusalKindName : RefusalKind -> String
refusalKindName RefForeign = "foreign";           refusalKindName RefRawPointer = "raw pointer"
refusalKindName RefFinalizer = "finalizer";       refusalKindName RefEscapeHatch = "escape hatch"
refusalKindName RefPolymorphism = "polymorphism"; refusalKindName RefPrimitive = "primitive"
refusalKindName RefElaboration = "elaboration";   refusalKindName RefDependentField = "dependent field"
refusalKindName RefLibrary = "library";           refusalKindName RefThreads = "threads"
refusalKindName RefProcess = "process";           refusalKindName RefSignal = "signal"
refusalKindName RefCycle = "cycle";               refusalKindName RefPragma = "pragma"
refusalKindName RefProgram = "program";           refusalKindName RefDeprecated = "deprecated"
refusalKindName RefType = "type";                 refusalKindName RefHook = "hook"
refusalKindName RefUniqueness = "uniqueness";     refusalKindName RefUnsupported = "unsupported"

public export
Eq RefusalKind where
  a == b = refusalKindName a == refusalKindName b

public export
Show RefusalKind where
  show = refusalKindName

||| Structured 4-field refusal diagnostic (`what`, `where`, `why`, `guidance`).
public export
record UnsupportedDiag where
  constructor MkDiag
  kind     : RefusalKind
  what     : String
  whereLoc : Loc
  guidance : String

||| Top-level frontend failure classification determining process exit status.
public export
data FrontErr = ErrDiag UnsupportedDiag | ErrUsage String | ErrIO String

public export
exitCodeUnsupported : Int
exitCodeUnsupported = 3

public export
frontErrExitCode : FrontErr -> Int
frontErrExitCode (ErrDiag _)  = exitCodeUnsupported
frontErrExitCode (ErrUsage _) = 2
frontErrExitCode (ErrIO _)    = 1

originFileName : OriginDesc -> String
originFileName (PhysicalIdrSrc mi) = ModuleIdent.toPath mi ++ ".idr"
originFileName (PhysicalPkgSrc fn) = fn
originFileName (Virtual _)         = "<virtual>"

||| Convert checker `FC` (0-based line/col) into 1-based UOp `Loc`.
public export
fcToLoc : FC -> Loc
fcToLoc (MkFC orig (l, c) _)        = MkLoc (originFileName orig) (cast (l + 1)) (cast (c + 1))
fcToLoc (MkVirtualFC orig (l, c) _) = MkLoc (originFileName orig) (cast (l + 1)) (cast (c + 1))
fcToLoc EmptyFC                     = MkLoc "<unknown>" 0 0

public export
formatDiag : UnsupportedDiag -> String
formatDiag d =
  "unsupported (" ++ refusalKindName d.kind ++ "): " ++ d.what ++ "\n"
  ++ "  where: " ++ show d.whereLoc ++ "\n"
  ++ "  why: " ++ refusalKindName d.kind ++ "\n"
  ++ "  guidance: " ++ d.guidance

public export
formatFrontErr : FrontErr -> String
formatFrontErr (ErrDiag d)  = formatDiag d
formatFrontErr (ErrUsage m) = "usage error: " ++ m
formatFrontErr (ErrIO m)    = "fatal: " ++ m

public export
refuse : RefusalKind -> FC -> (what : String) -> (guidance : String) -> FrontErr
refuse k fc what guidance = ErrDiag (MkDiag k what (fcToLoc fc) guidance)
