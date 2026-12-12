-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
-- Adapted from Idris 2's Idris.IDEMode.Holes.
module Front.Holes

import Core.Context
import Core.Env
import Core.Normalise
import Core.TT
import Data.Maybe
import Data.String
import Front.Diag
import Idris.Resugar
import Idris.Syntax
import Libraries.Data.NameMap
import UOp.Typed

%default covering

-- The local count separates the captured context from any function
-- arguments that are part of the goal itself.
export
showGoal : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
           FC -> Name -> Nat -> ClosedTerm -> Core String
showGoal fc name locals ty = do
  (_, rows) <- collect !(get Ctxt) Env.empty locals ty
  pure (show (fcToLoc fc) ++ "\n" ++ joinBy "\n" rows)
  where
    render : {vars : _} -> Defs -> Env Term vars -> Term vars -> Core String
    render defs env tm = show <$> resugar env !(normaliseHoles defs env tm)

    -- Anonymous binders can carry evidence such as Show a. They are in
    -- scope even though the source cannot refer to a generated name.
    localName : Name -> Maybe Name
    localName (UN Underscore) = Nothing
    localName (MN {}) = Nothing
    localName x = Just x

    collect : {vars : _} -> Defs -> Env Term vars -> Nat -> Term vars ->
              Core (NameMap (), List String)
    collect defs env (S n) (Bind _ _ (Let _ _ val _) body) =
      collect defs env n (subst val body)
    collect defs env (S n) (Bind _ x binder body) = do
      -- Even a hidden binder belongs in the environment of later types.
      (seen, rest) <- collect defs (extend x binder env) n body
      let key = localName (dropAllNS x)
      case key >>= (\k => NameMap.lookup k seen) of
        Just () => pure (seen, rest)
        Nothing => do
          t <- render defs env (binderType binder)
          let decl = showCount (multiplicity binder) ++ maybe "_" show key ++ " : " ++ t
              row = if isImplicit binder then "{" ++ decl ++ "}" else decl
              names = maybe seen (\k => NameMap.insert k () seen) key
          pure (names, ("  " ++ row) :: rest)
    collect defs env _ goal = do
      t <- render defs env goal
      pure (NameMap.empty, ["?" ++ show name ++ " : " ++ t])
