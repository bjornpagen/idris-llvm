-- stdin:
-- expect-stdout: str:abc\nraw:9\nint:5\n[text:x,text:y]\n
module Main

-- Constructor return-type matching must reject primitive vs TyCon mismatches
-- (`List a` vs `String`) and check type-function images (`KnotTy k` vs `Int`
-- impossible, `KnotTy k` vs `BoxInt` inhabited with union coercion).

import Prelude

%default total

data Knot = KInt | KText

data BoxInt = MkBoxInt Int
data BoxText = MkBoxText String

KnotTy : Knot -> Type
KnotTy KInt = BoxInt
KnotTy KText = BoxText

data Spec : Type -> Type where
  SLeaf : List a -> Spec a
  SStr : Spec String
  SInt : Spec Int
  SList : Spec a -> Spec (List a)
  SKnot : (k : Knot) -> Spec (KnotTy k)

encKnot : (k : Knot) -> KnotTy k -> String
encKnot KInt (MkBoxInt n) = "int:" ++ show n
encKnot KText (MkBoxText s) = "text:" ++ s

enc : {0 a : Type} -> Spec a -> a -> String
enc (SLeaf _) _ = "leaf"
enc SStr s = "str:" ++ s
enc SInt n = "raw:" ++ show n
enc (SList s) xs = "[" ++ encList s xs ++ "]"
  where
    encList : Spec b -> List b -> String
    encList _ [] = ""
    encList sp [y] = enc sp y
    encList sp (y :: ys) = enc sp y ++ "," ++ encList sp ys
enc (SKnot k) x = encKnot k x

main : IO ()
main = do
  putStrLn (enc SStr "abc")
  putStrLn (enc SInt 9)
  putStrLn (enc (SKnot KInt) (MkBoxInt 5))
  putStrLn (enc (SList (SKnot KText)) [MkBoxText "x", MkBoxText "y"])
