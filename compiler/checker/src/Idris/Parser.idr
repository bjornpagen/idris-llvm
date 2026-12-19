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
progImpl env acc st = do
  r1 <- parseModuleHead env acc reflexive st
  case r1 of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk le1 st1 mod => do
      let r = mkRec acc
      r2 <- parseBlock env acc (stepLte le1) st1
              (\ind, leStep, s => fromPrim (\w => toPrim (parseTopDecl ind env r (transitive leStep (stepLte le1)) s) w))
      case r2 of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk le2 st2 ds => do
          r3 <- checkEOI env st2
          case r3 of
            DCErr st3 sev es => pure (DErr st3 sev es)
            DCOk st3 =>
              pure (DOk (stepAdd le1 le2) st3 ({ decls := collectDefs ds } mod))

||| Parse a complete Idris 2 module (`moduleHead`, `block topDecl`, `eoi`).
export
prog : {0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes False rem Module)
prog env acc st = fromPrim (\w => toPrim (progImpl env acc st) w)

exprImpl : {0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes True rem PTerm)
exprImpl env acc st = do
  r1 <- parseTypeExpr pdef initIndent env (mkRec acc) reflexive st
  case r1 of
    DErr st1 sev es => pure {f = IO} (DErr st1 sev es)
    DOk lt st1 tm => do
      r2 <- checkEOI env st1
      case r2 of
        DCErr st2 sev es => pure {f = IO} (DErr st2 sev es)
        DCOk st2 => pure {f = IO} (DOk lt st2 tm)

||| Parse a single Idris 2 expression followed by end-of-input.
export
expr : {0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes True rem PTerm)
expr env acc st = fromPrim (\w => toPrim (exprImpl env acc st) w)
