-- SPDX-License-Identifier: BSD-3-Clause
-- Adapted from Idris 2 contrib, Language.JSON.Parser.
-- Copyright (c) 2020 Edwin Brady, School of Computer Science, University of St Andrews
-- Copyright (c) 2026 Bjorn Pagen
module Language.JSON.Parser

import Language.JSON.Data
import Language.JSON.Lexer
import Text.Lexer.Core
import public Language.JSON.Tokens
import Text.Bounded
import Text.Token

%default total

Members : Type
Members = List (String, JSON)

-- A nested value always has one place to go. Lists grow in reverse order
-- until their closing bracket, so even repeated keys keep their position.
data Parent = Root | Item (List JSON) Parent | Property String Members Parent

data State = NeedValue Parent
           | ArrayBody (List JSON) Parent
           | ObjectBody Members Parent
           | NeedKey Members Parent
           | NeedColon String Members Parent
           | Done JSON

attach : Parent -> JSON -> State
attach Root value = Done value
attach (Item xs parent) value = ArrayBody (value :: xs) parent
attach (Property key xs parent) value = ObjectBody ((key, value) :: xs) parent

beginValue : Parent -> JSONToken -> Maybe State
beginValue p (Tok (JTPunct (Square Open)) "[") = Just (ArrayBody [] p)
beginValue p (Tok (JTPunct (Curly Open)) "{") = Just (ObjectBody [] p)
beginValue p (Tok JTNull "null") = Just (attach p JNull)
beginValue p (Tok JTBoolean "true") = Just (attach p (JBoolean True))
beginValue p (Tok JTBoolean "false") = Just (attach p (JBoolean False))
beginValue p (Tok JTString raw) = map (attach p . JString) (tokValue JTString raw)
beginValue p (Tok JTNumber raw) = map (attach p . JNumber) (readNumber raw)
beginValue _ _ = Nothing

key : Members -> Parent -> JSONToken -> Maybe State
key xs p (Tok JTString raw) = map (\k => NeedColon k xs p) (tokValue JTString raw)
key _ _ _ = Nothing

-- A comma leaves a required value or key, so only a freshly opened
-- container can close before its first member.
step : State -> JSONToken -> Maybe State
step state (Tok JTIgnore raw) =
  if raw /= "" && all jsonSpace (unpack raw) then Just state else Nothing
step (NeedValue p) tok = beginValue p tok
step (ArrayBody xs p) (Tok (JTPunct (Square Close)) "]") = Just (attach p (JArray (reverse xs)))
step (ArrayBody [] p) tok = beginValue (Item [] p) tok
step (ArrayBody xs p) (Tok (JTPunct Comma) ",") = Just (NeedValue (Item xs p))
step (ObjectBody xs p) (Tok (JTPunct (Curly Close)) "}") = Just (attach p (JObject (reverse xs)))
step (ObjectBody [] p) tok = key [] p tok
step (ObjectBody xs p) (Tok (JTPunct Comma) ",") = Just (NeedKey xs p)
step (NeedKey xs p) tok = key xs p tok
step (NeedColon k xs p) (Tok (JTPunct Colon) ":") = Just (NeedValue (Property k xs p))
step _ _ = Nothing

finish : State -> Maybe JSON
finish (Done value) = Just value
finish _ = Nothing

export
parseJSON : List (WithBounds JSONToken) -> Maybe JSON
parseJSON toks = foldlM (\s, t => step s t.val) (NeedValue Root) toks >>= finish

export
parseDocument : String -> Maybe JSON
parseDocument input = foldTokens jsonTokenMap step (NeedValue Root) input >>= finish
