-- expect-stdout: (65, 17)\n
module Main

record Position (limit : Bits32) where
  constructor AtIndex
  value : Bits32
  0 within : (value < limit) = True

data Block : Bits32 -> Type where
  Pack : (limit : Bits32) -> Bits32 -> Block limit

-- The positions erase their limit. Only the block stores it. Either
-- pattern order must recover the same value without reading a proof.
update : Position n -> Position n -> Block n -> Block n
update (AtIndex i _) (AtIndex j _) (Pack size x) = Pack size (x + i + j)

inspect : Block n -> Position n -> (Bits32, Bits32)
inspect (Pack size x) (AtIndex i _) = (size, x + i)

main : IO ()
main = printLn (inspect (update (AtIndex 1 Refl) (AtIndex 2 Refl) (Pack 65 10)) (AtIndex 4 Refl))
