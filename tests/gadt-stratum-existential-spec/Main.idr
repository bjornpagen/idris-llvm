-- stdin:
-- expect-stdout: [empty:,named:s=hi]\n{v=7}\n42\n
module Main

-- Static specialization of existential-bearing GADT/record universes (`Obj`,
-- `Spec Outer`, multi-arm `Shape Outer` where an earlier arm has empty fields),
-- eta-reduced constructor aliases (`setOf = SList`, `obj = SObj`), and
-- GADT-stratum discrimination ruling out `SObj` on `Spec Inner`.

import Prelude

%default total

data Stratum = Inner | Outer

data All : List Type -> Type where
  Nil : All []
  (::) : t -> All ts -> All (t :: ts)

data Choice : List (List Type) -> Type where
  Here : All ts -> Choice (ts :: tss)
  There : Choice tss -> Choice (ts :: tss)

mutual
  data Spec : Stratum -> Type -> Type where
    SInt : Spec v Int
    SStr : Spec v String
    SList : Spec v a -> Spec v (List a)
    SObj : Obj a -> Spec Outer a

  data Fields : Stratum -> List Type -> Type where
    FNil : Fields v []
    FMem : String -> Spec v t -> Fields v ts -> Fields v (t :: ts)

  data Arms : Stratum -> Type -> List (List Type) -> Type where
    ALast : String -> Fields v ts -> Arms v a [ts]
    ACons : String -> Fields v ts -> Arms v a tss -> Arms v a (ts :: tss)

  data Shape : Stratum -> Type -> List (List Type) -> Type where
    Rec : Fields v ts -> Shape v a [ts]
    Sum : Arms v a tss -> Shape v a tss

  record Obj (a : Type) where
    constructor MkObj
    {0 arms : List (List Type)}
    shape : Shape Outer a arms
    from : a -> Choice arms

record Tag where
  constructor MkTag
  val : Int

data Item = Empty | Named String

setOf : Spec v a -> Spec v (List a)
setOf = SList

obj : Obj a -> Spec Outer a
obj = SObj

mkRecObj : {0 ts : List Type} -> Fields Outer ts -> (a -> All ts) -> Obj a
mkRecObj fs f = MkObj (Rec fs) (\x => Here (f x))

mkSumObj : {0 tss : List (List Type)} -> Arms Outer a tss -> (a -> Choice tss) -> Obj a
mkSumObj as f = MkObj (Sum as) f

itemObj : Obj Item
itemObj =
  mkSumObj (ACons "empty" FNil (ALast "named" (FMem "s" SStr FNil)))
           (\case Empty => Here []; Named s => There (Here [s]))

tagObj : Obj Tag
tagObj = mkRecObj (FMem "v" SInt FNil) (\(MkTag v) => [v])

mutual
  encOut : Spec Outer a -> a -> String
  encOut SInt n = show n
  encOut SStr s = s
  encOut (SList s) xs = "[" ++ encOutList s xs ++ "]"
  encOut (SObj (MkObj sh f)) x = encShape sh (f x)

  encOutList : Spec Outer a -> List a -> String
  encOutList _ [] = ""
  encOutList s [x] = encOut s x
  encOutList s (x :: xs) = encOut s x ++ "," ++ encOutList s xs

  encShape : Shape Outer a tss -> Choice tss -> String
  encShape (Rec fs) (Here hs) = "{" ++ encFields fs hs ++ "}"
  encShape (Sum as) c = encArms as c

  encArms : Arms Outer a tss -> Choice tss -> String
  encArms (ALast tag fs) (Here hs) = tag ++ ":" ++ encFields fs hs
  encArms (ACons tag fs _) (Here hs) = tag ++ ":" ++ encFields fs hs
  encArms (ACons _ _ rest) (There c) = encArms rest c

  encFields : Fields Outer ts -> All ts -> String
  encFields FNil [] = ""
  encFields (FMem k s FNil) [x] = k ++ "=" ++ encOut s x
  encFields (FMem k s fs) (x :: xs) = k ++ "=" ++ encOut s x ++ ";" ++ encFields fs xs

-- Runtime Inner spec: SObj is uninhabited because Inner /= Outer.
encInner : Spec Inner Int -> Int -> String
encInner SInt n = show n

main : IO ()
main = do
  putStrLn (encOut (setOf (obj itemObj)) [Empty, Named "hi"])
  putStrLn (encOut (obj tagObj) (MkTag 7))
  putStrLn (encInner SInt 42)
