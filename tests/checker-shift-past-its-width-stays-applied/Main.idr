-- expect-stdout: 0\n-9223372036854775808\n0\n-1\n0\n0\n-1\n
module Main

-- A fixed-width integer's shift means the runtime's: an amount at or past
-- the width leaves only the fill, a negative signed amount turns the
-- direction, and the result wraps to the width. The type checker computes
-- a shift whose amount is a place of the width, from 0 below it, where
-- every host's primitive computes that meaning, and leaves any other
-- applied: on Chez the host's primitive moves an exact integer, so a right
-- shift by a negative amount would stay unwrapped, and a left shift by a
-- huge amount would exhaust the compiler's memory. The types below reach
-- shifts of both kinds, and the run computes shifts at amounts that are no
-- place, each by the runtime's meaning. The first line is a fuzzer's case,
-- whose shift the termination check of `main` once computed on Chez until
-- its memory ran out.

import Prelude

%default total

-- At a place of the width, a type computes the shift.

0 leftWithin : prim__shl_Int 1 3 = 8
leftWithin = Refl

0 rightKeepsTheSign : prim__shr_Int (-16) 2 = (-4)
rightKeepsTheSign = Refl

0 wrapsToTheWidth : prim__shl_Bits8 255 1 = 254
wrapsToTheWidth = Refl

-- Past the width, the shift stays applied in a type: its two sides are one
-- term as written.

0 pastTheWidth : prim__shl_Int 1 9223372036854775807 = prim__shl_Int 1 9223372036854775807
pastTheWidth = Refl

main : IO ()
main = do
  putStrLn (prim__cast_IntString (prim__shr_Int (-9223372036854775808) (prim__add_Int 1480154996869695166 (-9223372036854775808))))
  printLn (prim__shr_Int 3 (-63))
  printLn (prim__shl_Int 1 9223372036854775807)
  printLn (prim__shr_Int (-1) 9223372036854775807)
  printLn (prim__shr_Int8 (-128) (-1))
  printLn (prim__shl_Bits64 1 18446744073709551615)
  printLn (prim__shl_Int32 (-1) (-2147483648))
