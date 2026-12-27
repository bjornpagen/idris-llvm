-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Top-level entry point for the direct-style Idris 2 parser powered by
||| `Typecomb.Direct` and `Typecomb.Layout`.
module Idris.Parser

import public Idris.Parser.Common
import Idris.Parser.ExprAtom
import Idris.Parser.Expr
import Idris.Parser.Decl

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

------------------------------------------------------------------------------
-- The single recursive function in the entire Idris 2 parser (1-function SCC)
------------------------------------------------------------------------------

runNT : {0 bound : Nat} -> (0 acc : Accessible LT bound) ->
        PRead -> NT a -> PState bound -> IO (PRes True bound a)
runNT (Access rec) env nt st =
  let r : Rec bound
      r = MkRec (Access rec) (\env', lt, nt', s' => fromPrim (\w => toPrim (runNT (rec _ lt) env' nt' s') w))
  in case nt of
       NTType q ind        => parseTypeExpr q ind env r reflexive st
       NTExpr q ind        => parseExpr q ind env r reflexive st
       NTOp q ind          => parseOpExpr q ind env r reflexive st
       NTOpBase q ind      => parseOpExprBase q ind env r reflexive st
       NTSimple ind        => parseSimpleExpr ind env r reflexive st
       NTDecl ind          => parseTopDecl ind env r reflexive st
       NTClause w mlhs ind => parseClause w mlhs ind env r reflexive st

mkRec : {0 bound : Nat} -> (0 acc : Accessible LT bound) -> Rec bound
mkRec (Access rec) = MkRec (Access rec) (\env', lt, nt', s' => fromPrim (\w => toPrim (runNT (rec _ lt) env' nt' s') w))

------------------------------------------------------------------------------
-- Top-level module entry points
------------------------------------------------------------------------------

||| Parse only a module's header (`doc`, `module ...`, `import ...`).
export
progHdr : {0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes False rem Module)
progHdr env acc st = fromPrim (\w => toPrim (parseModuleHead env acc reflexive st) w)

progImpl : {0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes False rem Module)
progImpl env acc st =
  andThen StepSame (parseModuleHead env acc reflexive st) $ \le, st, mod =>
  let r = mkRec acc in
  andThen le (parseBlock env acc (stepLte le) st
                (\ind, leStep, s => fromPrim (\w => toPrim (parseTopDecl ind env r (transitive leStep (stepLte le)) s) w))) $ \le, st, ds =>
  andCheck (checkEOI env st) $ \st =>
  pure (DOk le st ({ decls := collectDefs ds } mod))

||| Parse a complete Idris 2 module (`moduleHead`, `block topDecl`, `eoi`).
export
prog : {0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes False rem Module)
prog env acc st = fromPrim (\w => toPrim (progImpl env acc st) w)
