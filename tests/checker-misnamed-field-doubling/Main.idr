-- expect: elaboration, line 20
-- message: verbos is not a valid argument in MkOptions
module Main

-- `[]` is a list or a vector, so it is checked after the rest, which fails on
-- a field the record has not got. No value of `[]` mends that, so the fields are
-- not walked twice at each `[]`, which took time doubling per field.
import Data.Vect

-- What a refused clause asked of its patterns is not asked of what follows.
applied : Nat -> Maybe Nat -> Nat
applied (Z n) (Just {y = 1}) = 0

record Options where
  constructor MkOptions
  a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x : List Nat
  verbose : Bool

none : Options
none = MkOptions { a = [], b = [], c = [], d = [], e = [], f = [], g = [], h = [], i = []
                 , j = [], k = [], l = [], m = [], n = [], o = [], p = [], q = [], r = []
                 , s = [], t = [], u = [], v = [], w = [], x = [], verbos = False }
