-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| What the checker takes from the primitives of the hosts that run it,
||| where a primitive is partial or a number is too large for a type, stated
||| once, here. Two hosts run it: Chez Scheme, under stock Idris, and
||| idris-llvm's own code. A primitive declared partial (a string's head, a
||| division) is reached through the prelude's own function or method, and
||| only where the primitive is defined, so the checker asserts nothing of
||| it. The number a type must not build in unary is held here by name, with
||| what a proof reads of it.
module Core.Primitives.Host

import Data.Nat

%default total

------------------------------------------------------------------------------
-- A number held by name
------------------------------------------------------------------------------

-- The type checker computes naturals in unary, so a type that held two to
-- 32 would build that number wherever the type is normalised or compared,
-- past what a type check affords. It is exported by name alone: the checker
-- unfolds it nowhere outside this module, so it is stuck in every type
-- there. A program computes it as any other number.

||| 2^32: the ratio of one limb's weight to the next in a TTC's integer
||| (`Core.Binary.Prims`).
export
limbBase : Nat
limbBase = 4294967296

||| The limbs' ratio is at least two, so their weights grow.
export
0 limbBaseAbove : LTE 2 Host.limbBase
limbBaseAbove = LTESucc (LTESucc LTEZero)

------------------------------------------------------------------------------
-- Partial primitives
------------------------------------------------------------------------------

-- Each function below gives nothing where its primitive is undefined, of
-- values the program being checked holds and so known only when the
-- checker runs. Each reaches the primitive through the prelude: a string's
-- head and tail through `strUncons`, its character at an index through the
-- total `prim__strSubstr` and `strUncons`, a division and a remainder
-- through `Integral`'s `div` and `mod`, each defined at every divisor but
-- zero. The primitive's partiality is the prelude's, stated once there for
-- both hosts.

-- An empty string has no head or tail, and an index names a character only
-- within the string.
export
stringHead : String -> Maybe Char
stringHead str = map fst (strUncons str)

export
stringTail : String -> Maybe String
stringTail str = map snd (strUncons str)

export
stringIndex : String -> Int -> Maybe Char
stringIndex str i
    = if i >= 0 && integerToNat (cast i) < length str
         then map fst (strUncons (prim__strSubstr i 1 str))
         else Nothing

-- Integer division and remainder are undefined at a zero divisor alone.
export
quotient : Integral a => Eq a => a -> a -> Maybe a
quotient x y = if y == 0 then Nothing else Just (div x y)

export
remainder : Integral a => Eq a => a -> a -> Maybe a
remainder x y = if y == 0 then Nothing else Just (mod x y)
