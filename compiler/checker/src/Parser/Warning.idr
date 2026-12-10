-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| What a parse warns of, one case per kind: syntax upstream deprecated.
||| The grammar gives the kind where it reads the syntax; its message is
||| the warning's rendering.
module Parser.Warning

import Data.String

%default total

public export
data ParseWarning
  = ||| A lambda written after an application's last argument.
    TrailingLambda
  | ||| `record { f = v } p`, the old record update.
    OldRecordUpdate
  | ||| A `parameters` block's old syntax.
    OldParameterSyntax

export
Eq ParseWarning where
  TrailingLambda == TrailingLambda = True
  OldRecordUpdate == OldRecordUpdate = True
  OldParameterSyntax == OldParameterSyntax = True
  _ == _ = False

||| The warning's message.
export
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
