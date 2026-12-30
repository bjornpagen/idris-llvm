-- stdin:
-- expect-stdout: 1\n0\n
module Main

-- Non-erased type-list implicits (`{ts : List Type}` under `%unbound_implicits off`),
-- functions returning `List (List Type)`, and multi-branch type-family calls
-- (`KnotTy KTag`) passed to static type parameters (`setOf (knot KTag)`).

import Prelude

%default total
%unbound_implicits off

data Knot = KNum | KTag

data NumVal = MkNum Int
data TagVal = MkTag String

KnotTy : Knot -> Type
KnotTy KNum = NumVal
KnotTy KTag = TagVal

KnotArms : Knot -> List (List Type)
KnotArms KNum = [[]]
KnotArms KTag = [[]]

data Spec : Type -> Type where
  SKnot : (k : Knot) -> Spec (KnotTy k)
  SList : {0 a : Type} -> Spec a -> Spec (List a)

data Fields : List Type -> Type where
  FNil : Fields []
  FMem : {0 t : Type} -> {0 ts : List Type} -> Spec t -> Fields ts -> Fields (t :: ts)

data Shape : List (List Type) -> Type where
  OneArm : {0 ts : List Type} -> Fields ts -> Shape [ts]

knot : (k : Knot) -> Spec (KnotTy k)
knot k = SKnot k

setOf : {a : Type} -> Spec a -> Spec (List a)
setOf = SList

keep : {ts : List Type} -> Fields ts -> Fields ts
keep fs = fs

knotShape : (k : Knot) -> Shape (KnotArms k)
knotShape KNum = OneArm FNil
knotShape KTag = OneArm FNil

tagFields : Fields [List TagVal]
tagFields = keep (FMem (setOf (knot KTag)) FNil)

fieldCount : {0 ts : List Type} -> Fields ts -> Nat
fieldCount FNil = 0
fieldCount (FMem _ fs) = S (fieldCount fs)

countShape : {0 tss : List (List Type)} -> Shape tss -> Nat
countShape (OneArm fs) = fieldCount fs

shapeCount : (armsOf : Knot -> List (List Type)) -> (shapeOf : (k : Knot) -> Shape (armsOf k)) -> (k : Knot) -> Nat
shapeCount _ shapeOf k = countShape (shapeOf k)

main : IO ()
main = do
  printLn (fieldCount tagFields)
  printLn (shapeCount KnotArms knotShape KTag)
