-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Bound

-- The same chain in a do block, after a bind: the lets are under the
-- lambda the bind takes, an argument of `>>=`.

data T = L | N T T

grow : T -> IO T
grow x0 = do
  _ <- pure ()
  let x1 = N x0 x0
      x2 = N x1 x1
      x3 = N x2 x2
      x4 = N x3 x3
      x5 = N x4 x4
      x6 = N x5 x5
      x7 = N x6 x6
      x8 = N x7 x7
      x9 = N x8 x8
      x10 = N x9 x9
      x11 = N x10 x10
      x12 = N x11 x11
      x13 = N x12 x12
      x14 = N x13 x13
      x15 = N x14 x14
      x16 = N x15 x15
      x17 = N x16 x16
      x18 = N x17 x17
      x19 = N x18 x18
      x20 = N x19 x19
      x21 = N x20 x20
      x22 = N x21 x21
      x23 = N x22 x22
      x24 = N x23 x23
      x25 = N x24 x24
  pure x25
