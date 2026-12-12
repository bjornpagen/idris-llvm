-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Top-level entry point for the direct-style, zero-closure Idris 2 parser.
|||
||| Ties the non-recursive DAG modules (`Common`, `ExprAtom`, `Expr`, `Decl`)
||| together through a single 10-line self-recursive well-founded dispatcher
||| `runNT` (`%default total`, zero `mutual` blocks, zero `Grammar` closures).
module Idris.Parser

import public Idris.Parser.Common
import Idris.Parser.ExprAtom
import Idris.Parser.Expr
import Idris.Parser.Decl

%default total

------------------------------------------------------------------------------
-- The single recursive function in the entire Idris 2 parser (1-function SCC)
------------------------------------------------------------------------------

runNT : {n : Nat} -> {0 bound : Nat} -> (0 acc : Accessible LT bound) ->
        PRead n -> NT a -> (1 _ : PState n bound) -> PRes n True bound a
runNT (Access rec) env nt st =
  let r : Rec n bound
      r = MkRec (Access rec) (\env', lt, nt', s' => runNT (rec _ lt) env' nt' s')
  in case nt of
       NTType q ind        => parseTypeExpr q ind env r reflexive st
       NTExpr q ind        => parseExpr q ind env r reflexive st
       NTOp q ind          => parseOpExpr q ind env r reflexive st
       NTOpBase q ind      => parseOpExprBase q ind env r reflexive st
       NTSimple ind        => parseSimpleExpr ind env r reflexive st
       NTDecl ind          => parseTopDecl ind env r reflexive st
       NTClause w mlhs ind => parseClause w mlhs ind env r reflexive st

mkRec : {n : Nat} -> {0 bound : Nat} -> (0 acc : Accessible LT bound) -> Rec n bound
mkRec (Access rec) = MkRec (Access rec) (\env', lt, nt', s' => runNT (rec _ lt) env' nt' s')

------------------------------------------------------------------------------
-- Top-level module entry points
------------------------------------------------------------------------------

||| Parse only a module's header (`doc`, `module ...`, `import ...`).
export
progHdr : {n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 _ : PState n n) -> PRes n False n Module
progHdr env acc st = parseModuleHead env acc reflexive st

||| Parse a complete Idris 2 module (`moduleHead`, `block topDecl`, `eoi`).
export
prog : {n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 _ : PState n n) -> PRes n False n Module
prog env acc st =
  case parseModuleHead env acc reflexive st of
    PErr st1 sev es => PErr st1 sev es
    POk le1 st1 mod =>
      let r = mkRec acc in
      case parseBlock env acc (stepLte le1) st1 (\ind, leStep, s => parseTopDecl ind env r (transitive leStep (stepLte le1)) s) of
        PErr st2 sev es => PErr st2 sev es
        POk le2 st2 ds =>
          case checkEOI env st2 of
            CErr st3 sev es => PErr st3 sev es
            COk st3 =>
              POk (stepAdd le1 le2) st3 ({ decls := collectDefs ds } mod)

||| Parse a single Idris 2 expression followed by end-of-input.
export
expr : {n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 _ : PState n n) -> PRes n True n PTerm
expr env acc st =
  case parseTypeExpr pdef initIndent env (mkRec acc) reflexive st of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 tm =>
      case checkEOI env st1 of
        CErr st2 sev es => PErr st2 sev es
        COk st2 => POk lt st2 tm
