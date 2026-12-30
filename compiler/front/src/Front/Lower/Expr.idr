-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Value-position TT expression lowering facade backed by the unified
||| `EvalMode × CallDest` lowerer in `Front.Lower.Tail`.
module Front.Lower.Expr

import Core.FC
import Core.Name.Scoped
import Core.TT.Term
import Front.Builder
import Front.Lower.Env
import Front.Lower.State
import Front.Lower.Tail
import UOp.Arena
import UOp.Types

%default covering

||| Lower a value-position TT expression into `(UOpId, FnBuilder)`.
export
lowerExpr : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
            Term vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerExpr = lowerValueExpr
