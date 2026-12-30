-- expect-stdout: 3\n4\n5\n0\n
module Main

-- An implicit argument of a local function hides the enclosing function's
-- variable of the same name, even in a clause that leaves the argument out.
-- Taking the enclosing one instead still checks where the types agree, and
-- gives 7 for each line here. Where they differ it refuses the program.

import Prelude

%default total

inBody : Nat -> Nat
inBody n = local {n = 3}
  where
    local : {n : Nat} -> Nat
    local = n

inNestedBody : {n : Nat} -> Nat
inNestedBody = local {n = 4}
  where
    local : {n : Nat} -> Nat
    local = inner
      where
        inner : Nat
        inner = n

Indexed : List Nat -> Type
Indexed _ = Nat

-- The nested signature's `n` is the list, not the enclosing number.
inNestedType : Nat -> Nat
inNestedType n = local {n = []} 5
  where
    local : {0 n : List Nat} -> Indexed n -> Nat
    local k = same k
      where
        same : Indexed n -> Nat
        same j = j

typeOfSameName : {a : Type} -> List a
typeOfSameName = local
  where
    local : {a : Type} -> List a
    local = Nil {a}

main : IO ()
main = do
  printLn (inBody 7)
  printLn (inNestedBody {n = 7})
  printLn (inNestedType 7)
  printLn (length (typeOfSameName {a = Nat}))
