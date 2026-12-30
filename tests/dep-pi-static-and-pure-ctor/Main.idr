-- stdin:
-- expect-stdout: tagA:2\ntagB:3\nscalar:7\n
module Main

-- Dependent Pi types (`(k : Kind) -> Shape k`) must be classified as non-monomorphic
-- static templates, static applications inside template arguments (`shapeOf k`) must
-- be recognized as ready, and pure multi-branch constructor-returning functions
-- (`scalarFor`) must unfold through `formation`/`formedConstructor`.

import Prelude

%default total

data Kind = KA | KB

data Entry : Kind -> Type where
  EA : Int -> Entry KA
  EB : String -> Entry KB

Shape : Kind -> Type
Shape k = List (Entry k)

shapeOf : (k : Kind) -> Shape k
shapeOf KA = [EA 10, EA 20]
shapeOf KB = [EB "a", EB "b", EB "c"]

countWith : (f : (k : Kind) -> Shape k) -> (k : Kind) -> Nat
countWith f k = length (f k)

data Atom : Type -> Type where
  AInt : Int -> Atom Int
  AStr : String -> Atom String

data Spec : Type -> Type where
  MkSpec : (0 t : Type) -> Atom t -> Spec t

scalarFor : Kind -> Spec Int
scalarFor KA = MkSpec Int (AInt 7)
scalarFor KB = MkSpec Int (AInt 9)

extractInt : Spec Int -> Int
extractInt (MkSpec _ (AInt n)) = n

applySpec : ((k : Kind) -> Spec Int) -> Kind -> Int
applySpec f k = extractInt (f k)

main : IO ()
main = do
  putStrLn ("tagA:" ++ show (countWith shapeOf KA))
  putStrLn ("tagB:" ++ show (countWith shapeOf KB))
  putStrLn ("scalar:" ++ show (applySpec scalarFor KA))
