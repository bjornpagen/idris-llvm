-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.InitPrimitives

import Core.Context
import Core.Primitives

%default total

addPrim : {auto c : Ref Ctxt Defs} ->
          Prim -> Core ()
addPrim p
    = do let n = UN (Basic !(intern (called p)))
         addBuiltin n (type p) (totality p) (fn p)
         when p.escapeHatch (setIsEscapeHatch emptyFC n)

export
addPrimitives : {auto c : Ref Ctxt Defs} -> Core ()
addPrimitives
    = traverse_ addPrim allPrimitives
