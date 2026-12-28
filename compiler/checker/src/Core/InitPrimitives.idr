-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.InitPrimitives

import Core.Context
import Core.Primitives

%default total

||| Fold the very names and operations installed in the new context.
export
addPrimitives : {auto c : Ref Ctxt Defs} ->
                (a -> Name -> (arity : Nat) -> PrimFn arity -> a) -> a -> Core a
addPrimitives keep initial = go initial allPrimitives
  where
    go : a -> List Prim -> Core a
    go acc [] = pure acc
    go acc (MkPrim {arity} called op ty tot hatch :: ps) = do
      let n = UN (Basic !(intern called))
      addBuiltin n ty tot op
      when hatch (setIsEscapeHatch emptyFC n)
      go (keep acc n arity op) ps
