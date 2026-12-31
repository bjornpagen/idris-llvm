-- expect: elaboration, line 12
-- message: While processing right hand side of none. verbos is not a valid argument in MkOptions
module Main

-- `[]` is a list or a vector, so it is checked after the rest, which fails on
-- a field the record has not got. No value of `[]` mends that, so nothing is
-- walked twice at each `[]`, or each function around it: time doubled per one.
import Data.Vect

-- What a refused clause asked of its patterns is not asked of what follows.
applied : Nat -> Maybe Nat -> Nat
applied (Z n) (Just {y = 1}) = 0

record Options where
  constructor MkOptions
  a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x : List Nat
  verbose : Bool

inside : (Nat -> Options) -> Options
inside f = f 0

none : Options
none = inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ => inside (\_ =>
       MkOptions { a = [], b = [], c = [], d = [], e = [], f = [], g = [], h = [], i = []
                 , j = [], k = [], l = [], m = [], n = [], o = [], p = [], q = [], r = []
                 , s = [], t = [], u = [], v = [], w = [], x = [], verbos = False }))))))))))))))))))))))))
