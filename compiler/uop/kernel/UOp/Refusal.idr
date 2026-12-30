-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The one refusal of a user's program, and its one rendering.
module UOp.Refusal

import UOp.Literal

%default total

||| Closed taxonomy of user-program refusal categories.
public export
data RefusalKind
  = RefForeign | RefRawPointer | RefFinalizer | RefEscapeHatch | RefPolymorphism
  | RefPrimitive | RefElaboration | RefDependentField | RefLibrary | RefThreads
  | RefProcess | RefSignal | RefCycle | RefPragma | RefProgram | RefDeprecated
  | RefType | RefHook | RefUnsupported | RefUniqueness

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
refusalKindName RefUnsupported = "unsupported";   refusalKindName RefUniqueness = "uniqueness"

||| Why a program is refused, from the code that refuses it. The caller that
||| holds the source adds where, and only then can it be printed.
public export
record Refusal where
  constructor MkRefusal
  kind           : RefusalKind
  what, guidance : String

||| The refusal a user sees (`what`, `where`, `why`, `guidance`).
public export
record UnsupportedDiag where
  constructor MkDiag
  refusal  : Refusal
  whereLoc : Loc

export
formatDiag : UnsupportedDiag -> String
formatDiag (MkDiag r loc) =
  "unsupported (" ++ refusalKindName r.kind ++ "): " ++ r.what ++ "\n"
  ++ "  where: " ++ show loc ++ "\n"
  ++ "  why: " ++ refusalKindName r.kind ++ "\n"
  ++ "  guidance: " ++ r.guidance
