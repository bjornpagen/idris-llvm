-- case: 0	0	nan\n0.0\nnan\nnan\nnan\nnan\nJust (-0.0)\n0.0\n
-- case: 1	1	5e-324\n5e-324\n-2.5e-310\n1.1125369292536007e-308\n2.225073858507201e-308\n2.2250738585072014e-308\nJust (-5e-324)\n5e-324\n
-- case: 7	7	5e-324\n3.5e-323\n-2.5e-310\n1.1125369292536007e-308\n2.225073858507201e-308\n2.2250738585072014e-308\nJust (-3.5e-323)\n3.5e-323\n
-- case: 9	9	5e-324\n4.4e-323\n-2.5e-310\n1.1125369292536007e-308\n2.225073858507201e-308\n2.2250738585072014e-308\nJust (-4.4e-323)\n4.4e-323\n
module Main

-- A subnormal double is written as any other, with the fewest significant
-- digits that read back as it: the least is 5e-324. Its text reads back
-- through `cast`, and `show` puts a negative one in parentheses. Values
-- made from stdin, so that the runtime computes them.

import Builtin
import Prelude

line : Double -> IO ()
line d = putStrLn (prim__cast_DoubleString d)

partial
main : IO ()
main = do
  c <- getChar
  let x = prim__cast_IntDouble (prim__sub_Int (prim__cast_CharInt c) 48)
  let one = prim__div_Double x x
  line (prim__mul_Double one 4.9e-324)
  line (prim__mul_Double x 5.0e-324)
  line (prim__negate_Double (prim__mul_Double one 2.5e-310))
  line (prim__div_Double 2.2250738585072014e-308 (prim__add_Double one one))
  line (prim__sub_Double 2.2250738585072014e-308 (prim__mul_Double one 4.9e-324))
  line (prim__mul_Double one 2.2250738585072014e-308)
  putStrLn (show (Just (prim__negate_Double (prim__mul_Double x 5.0e-324))))
  line (cast (prim__cast_DoubleString (prim__mul_Double x 5.0e-324)))
