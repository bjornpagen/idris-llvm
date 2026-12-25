-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure `%default total` strict-subset Idris 2 source code emitters for
||| `PrimProg`, `AdtProg`, and `STProg`.
module FuzzWhole.Emit

import Data.List
import Data.Nat
import Data.String
import FuzzWhole.IR
import FuzzWhole.Model

%default total

------------------------------------------------------------------------------
-- Safe Idris Literal Formatting Helpers
------------------------------------------------------------------------------

parenInt : Integer -> String
parenInt n = if n < 0 then "(" ++ show n ++ ")" else show n

parenI : Int -> String
parenI n = if n < 0 then "(" ++ show n ++ ")" else show n

emitStrLit : List Utf8Atom -> String
emitStrLit xs = "\"" ++ pack (map atomChar xs) ++ "\""

------------------------------------------------------------------------------
-- 1. Emit `PrimProg` (Compile-Time Constant + Runtime Stdin Side by Side!)
------------------------------------------------------------------------------

emitSignedExpr : String -> SignedOp -> String -> String -> String
emitSignedExpr ty op a b =
  let bNz = "(if " ++ b ++ " == 0 then 1 else " ++ b ++ ")"
  in case op of
       SAdd => "show (prim__add_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       SSub => "show (prim__sub_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       SMul => "show (prim__mul_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       SDiv => "show (prim__div_" ++ ty ++ " " ++ a ++ " " ++ bNz ++ ")"
       SMod => "show (prim__mod_" ++ ty ++ " " ++ a ++ " " ++ bNz ++ ")"
       SShl => "show (prim__shl_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       SShr => "show (prim__shr_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       SLt  => "show (prim__lt_"  ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       SEq  => "show (prim__eq_"  ++ ty ++ " " ++ a ++ " " ++ b ++ ")"

emitUnsignedExpr : String -> UnsignedOp -> String -> String -> String
emitUnsignedExpr ty op a b =
  let bNz = "(if " ++ b ++ " == 0 then 1 else " ++ b ++ ")"
  in case op of
       UAdd => "show (prim__add_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       USub => "show (prim__sub_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       UMul => "show (prim__mul_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       UDiv => "show (prim__div_" ++ ty ++ " " ++ a ++ " " ++ bNz ++ ")"
       UMod => "show (prim__mod_" ++ ty ++ " " ++ a ++ " " ++ bNz ++ ")"
       UAnd => "show (prim__and_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       UOr  => "show (prim__or_"  ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       UXor => "show (prim__xor_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       UShl => "show (prim__shl_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       UShr => "show (prim__shr_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       ULt        => "show (prim__lt_"  ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       UEq        => "show (prim__eq_"  ++ ty ++ " " ++ a ++ " " ++ b ++ ")"
       UAsInteger => "show (prim__cast_" ++ ty ++ "Integer " ++ a ++ ") ++ \",\" ++ show (prim__cast_" ++ ty ++ "Integer " ++ b ++ ")"

emitBigExpr : BigOp -> String -> String -> String
emitBigExpr op a b =
  let bNz = "(if " ++ b ++ " == 0 then 1 else " ++ b ++ ")"
  in case op of
       BAdd => "show (prim__add_Integer " ++ a ++ " " ++ b ++ ")"
       BSub => "show (prim__sub_Integer " ++ a ++ " " ++ b ++ ")"
       BMul => "show (prim__mul_Integer " ++ a ++ " " ++ b ++ ")"
       BDiv => "show (prim__div_Integer " ++ a ++ " " ++ bNz ++ ")"
       BMod => "show (prim__mod_Integer " ++ a ++ " " ++ bNz ++ ")"
       BLt  => "show (prim__lt_Integer "  ++ a ++ " " ++ b ++ ")"
       BEq  => "show (prim__eq_Integer "  ++ a ++ " " ++ b ++ ")"

emitNatExpr : NatOp -> String -> String -> String
emitNatExpr op a b = case op of
  NAdd => "show (" ++ a ++ " + " ++ b ++ ")"
  NSub => "show (minus " ++ a ++ " " ++ b ++ ")"
  NMul => "show (" ++ a ++ " * " ++ b ++ ")"
  NDiv => "show (natDiv " ++ a ++ " " ++ b ++ ")"
  NMod => "show (natMod " ++ a ++ " " ++ b ++ ")"
  NCmp => "showOrd (compare " ++ a ++ " " ++ b ++ ")"

emitDblExpr : DblOp -> String -> String -> String
emitDblExpr op aInt bInt =
  let da = "(prim__div_Double (prim__cast_IntDouble " ++ aInt ++ ") 4.0)"
      db = "(prim__div_Double (prim__cast_IntDouble " ++ bInt ++ ") 4.0)"
  in case op of
       DAdd   => "show (prim__cast_DoubleInt (prim__mul_Double (prim__add_Double " ++ da ++ " " ++ db ++ ") 16.0))"
       DSub   => "show (prim__cast_DoubleInt (prim__mul_Double (prim__sub_Double " ++ da ++ " " ++ db ++ ") 16.0))"
       DMul   => "show (prim__cast_DoubleInt (prim__mul_Double (prim__mul_Double " ++ da ++ " " ++ db ++ ") 16.0))"
       DHalf  => "show (prim__cast_DoubleInt (prim__mul_Double (prim__div_Double " ++ da ++ " 2.0) 16.0))"
       DFloor => "show (prim__cast_DoubleInt (prim__doubleFloor " ++ da ++ "))"
       DCeil  => "show (prim__cast_DoubleInt (prim__doubleCeiling " ++ da ++ "))"
       DTrunc => "show (prim__cast_DoubleInt " ++ da ++ ")"
       DLt    => "show (prim__lt_Double " ++ da ++ " " ++ db ++ ")"
       DEq    => "show (prim__eq_Double " ++ da ++ " " ++ db ++ ")"

emitCharExpr : String -> String -> String
emitCharExpr a b =
  "(let ca = prim__cast_IntChar " ++ a ++ "; cb = prim__cast_IntChar " ++ b
  ++ " in show (prim__cast_CharInt ca) ++ \",\" ++ show (prim__cast_CharInt cb)"
  ++ " ++ \",\" ++ show (prim__lt_Char ca cb) ++ \",\" ++ show (prim__eq_Char ca cb))"

emitStrExpr : StrOp -> String -> String -> String
emitStrExpr op a b = case op of
  SLen     => "show (prim__strLength " ++ a ++ ")"
  SByteLen => "show (stringByteLength " ++ a ++ ")"
  SAppend  => "(let z = prim__strAppend " ++ a ++ " " ++ b
           ++ " in show (prim__strLength z) ++ \":\" ++ show (stringByteLength z) ++ \":\" ++ z)"
  SReverse => "(let r = prim__strReverse " ++ a
           ++ " in show (prim__strLength r) ++ \":\" ++ r)"
  SSubstr off len =>
    "(let sl = prim__strSubstr " ++ show off ++ " " ++ show len ++ " " ++ a
    ++ " in show (prim__strLength sl) ++ \":\" ++ sl)"
  SIndex idx =>
    "(let n = prim__strLength " ++ a
    ++ " in if n == 0 then \"empty\" else show (prim__cast_CharInt (prim__strIndex "
    ++ a ++ " (prim__mod_Int " ++ show idx ++ " n))))"
  SCons atom =>
    "(let z = prim__strCons (prim__cast_IntChar " ++ show (atomCodepoint atom) ++ ") " ++ a
    ++ " in show (prim__strLength z) ++ \":\" ++ z)"
  SHeadTail =>
    "(if prim__strLength " ++ a ++ " == 0 then \"empty\""
    ++ " else show (prim__cast_CharInt (prim__strHead " ++ a ++ ")) ++ \":\" ++ prim__strTail " ++ a ++ ")"
  SCmp =>
    "(if prim__eq_String " ++ a ++ " " ++ b ++ " /= 0 then \"EQ\""
    ++ " else if prim__lt_String " ++ a ++ " " ++ b ++ " /= 0 then \"LT\" else \"GT\")"

emitSignedConst : String -> Integer -> String
emitSignedConst ty n =
  let w = wrapS 64 n
  in if w == (-9223372036854775808)
       then "(prim__sub_" ++ ty ++ " (-9223372036854775807) 1)"
       else "(the " ++ ty ++ " " ++ parenInt w ++ ")"

emitPrimItemLines : Nat -> PrimItem -> List String
emitPrimItemLines idx it =
  let sa = "sa_" ++ show idx
      sb = "sb_" ++ show idx
      cLine = \expr => "  putStrLn (\"C:" ++ show idx ++ ":\" ++ " ++ expr ++ ")"
      rLine = \expr => "  putStrLn (\"R:" ++ show idx ++ ":\" ++ " ++ expr ++ ")"
  in case it of
       ItemInt op a b =>
         let ca = emitSignedConst "Int" a
             cb = emitSignedConst "Int" b
             ra = "(prim__cast_IntegerInt (prim__cast_StringInteger " ++ sa ++ "))"
             rb = "(prim__cast_IntegerInt (prim__cast_StringInteger " ++ sb ++ "))"
         in [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
            , cLine (emitSignedExpr "Int" op ca cb)
            , rLine (emitSignedExpr "Int" op ra rb) ]
       ItemInt64 op a b =>
         let ca = emitSignedConst "Int64" a
             cb = emitSignedConst "Int64" b
             ra = "(prim__cast_IntegerInt64 (prim__cast_StringInteger " ++ sa ++ "))"
             rb = "(prim__cast_IntegerInt64 (prim__cast_StringInteger " ++ sb ++ "))"
         in [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
            , cLine (emitSignedExpr "Int64" op ca cb)
            , rLine (emitSignedExpr "Int64" op ra rb) ]
       ItemBits8 op a b =>
         let ca = "(the Bits8 " ++ show (wrapU 8 a) ++ ")"
             cb = "(the Bits8 " ++ show (wrapU 8 b) ++ ")"
             ra = "(prim__cast_IntegerBits8 (prim__cast_StringInteger " ++ sa ++ "))"
             rb = "(prim__cast_IntegerBits8 (prim__cast_StringInteger " ++ sb ++ "))"
         in [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
            , cLine (emitUnsignedExpr "Bits8" op ca cb)
            , rLine (emitUnsignedExpr "Bits8" op ra rb) ]
       ItemBits32 op a b =>
         let ca = "(the Bits32 " ++ show (wrapU 32 a) ++ ")"
             cb = "(the Bits32 " ++ show (wrapU 32 b) ++ ")"
             ra = "(prim__cast_IntegerBits32 (prim__cast_StringInteger " ++ sa ++ "))"
             rb = "(prim__cast_IntegerBits32 (prim__cast_StringInteger " ++ sb ++ "))"
         in [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
            , cLine (emitUnsignedExpr "Bits32" op ca cb)
            , rLine (emitUnsignedExpr "Bits32" op ra rb) ]
       ItemBits64 op a b =>
         let ca = "(the Bits64 " ++ show (wrapU 64 a) ++ ")"
             cb = "(the Bits64 " ++ show (wrapU 64 b) ++ ")"
             ra = "(prim__cast_IntegerBits64 (prim__cast_StringInteger " ++ sa ++ "))"
             rb = "(prim__cast_IntegerBits64 (prim__cast_StringInteger " ++ sb ++ "))"
         in [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
            , cLine (emitUnsignedExpr "Bits64" op ca cb)
            , rLine (emitUnsignedExpr "Bits64" op ra rb) ]
       ItemInteger op a b =>
         let ca = "(the Integer " ++ parenInt a ++ ")"
             cb = "(the Integer " ++ parenInt b ++ ")"
             ra = "(prim__cast_StringInteger " ++ sa ++ ")"
             rb = "(prim__cast_StringInteger " ++ sb ++ ")"
         in [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
            , cLine (emitBigExpr op ca cb)
            , rLine (emitBigExpr op ra rb) ]
       ItemNat op a b =>
         let ca = "(the Nat " ++ show a ++ ")"
             cb = "(the Nat " ++ show b ++ ")"
             ra = "(the Nat (fromInteger (prim__cast_StringInteger " ++ sa ++ ")))"
             rb = "(the Nat (fromInteger (prim__cast_StringInteger " ++ sb ++ ")))"
         in [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
            , cLine (emitNatExpr op ca cb)
            , rLine (emitNatExpr op ra rb) ]
       ItemDouble op a b =>
         let ca = "(the Int " ++ parenInt a ++ ")"
             cb = "(the Int " ++ parenInt b ++ ")"
             ra = "(prim__cast_IntegerInt (prim__cast_StringInteger " ++ sa ++ "))"
             rb = "(prim__cast_IntegerInt (prim__cast_StringInteger " ++ sb ++ "))"
         in [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
            , cLine (emitDblExpr op ca cb)
            , rLine (emitDblExpr op ra rb) ]
       ItemChar a b =>
         let ca = "(the Int " ++ parenInt a ++ ")"
             cb = "(the Int " ++ parenInt b ++ ")"
             ra = "(prim__cast_IntegerInt (prim__cast_StringInteger " ++ sa ++ "))"
             rb = "(prim__cast_IntegerInt (prim__cast_StringInteger " ++ sb ++ "))"
         in [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
            , cLine (emitCharExpr ca cb)
            , rLine (emitCharExpr ra rb) ]
       ItemString op a b =>
         let ca = emitStrLit a
             cb = emitStrLit b
         in [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
            , cLine (emitStrExpr op ca cb)
            , rLine (emitStrExpr op sa sb) ]

public export
emitPrimProg : PrimProg -> String
emitPrimProg prog =
  let body = concat (go 0 prog.items)
      bodyOrUnit = if null body then ["  pure ()"] else body
  in fastUnlines $
    [ "module Main"
    , "import Prelude"
    , "import Data.Bits"
    , "import Data.Buffer"
    , "import Data.Nat"
    , "import Data.String"
    , ""
    , "natDiv : Nat -> Nat -> Nat"
    , "natDiv a Z = a"
    , "natDiv a (S k) = divNatNZ a (S k) ItIsSucc"
    , ""
    , "natMod : Nat -> Nat -> Nat"
    , "natMod _ Z = 0"
    , "natMod a (S k) = modNatNZ a (S k) ItIsSucc"
    , ""
    , "showOrd : Ordering -> String"
    , "showOrd LT = \"LT\""
    , "showOrd EQ = \"EQ\""
    , "showOrd GT = \"GT\""
    , ""
    , "partial"
    , "main : IO ()"
    , "main = do"
    ] ++ bodyOrUnit
  where
    go : Nat -> List PrimItem -> List (List String)
    go _ [] = []
    go i (x :: xs) = emitPrimItemLines i x :: go (S i) xs

------------------------------------------------------------------------------
-- 2. Emit `AdtProg` (Sum Trees, Wide Records, Closures, TRMC, Perceus Reuse)
------------------------------------------------------------------------------

emitTreeExpr : TreeSpec -> String
emitTreeExpr (TLeaf v k) = "(ELeaf (" ++ parenI v ++ " + seed) " ++ show k ++ ")"
emitTreeExpr (TUnary k t) = "(EUnary " ++ show k ++ " " ++ emitTreeExpr t ++ ")"
emitTreeExpr (TBranch v k l r) =
  "(EBranch " ++ parenI v ++ " " ++ show k ++ " " ++ emitTreeExpr l ++ " " ++ emitTreeExpr r ++ ")"

emitIntList : List Int -> String
emitIntList xs = "[" ++ fastConcat (intersperse ", " (map parenI xs)) ++ "]"

emitAdtSceneLines : Nat -> AdtScene -> List String
emitAdtSceneLines idx sc = case sc of
  SceneSumTree t delta =>
    [ "  let t_" ++ show idx ++ " = " ++ emitTreeExpr t
    , "  putStrLn (runTreeScene " ++ parenI delta ++ " t_" ++ show idx ++ ")"
    ]
  SceneWideRec a b c flag =>
    [ "  putStrLn (runWideScene seed " ++ parenI a ++ " " ++ parenI b ++ " " ++ parenI c ++ " " ++ show flag ++ ")" ]
  SceneClosure a b calls =>
    [ "  putStrLn (runClosureScene seed " ++ parenI a ++ " " ++ parenI b ++ " " ++ show calls ++ ")" ]
  SceneTRMCList xs delta doFilt =>
    [ "  putStrLn (runListScene seed " ++ emitIntList xs ++ " " ++ parenI delta ++ " " ++ show doFilt ++ ")" ]
  SceneSharedUnique xs a b =>
    [ "  putStrLn (runReuseScene seed " ++ emitIntList xs ++ " " ++ parenI a ++ " " ++ parenI b ++ ")" ]

public export
emitAdtProg : AdtProg -> String
emitAdtProg p =
  let sceneLines = concat (go 0 p.scenes)
      body = if null sceneLines then ["  pure ()"] else sceneLines
  in fastUnlines $
    [ "module Main"
    , "import Prelude"
    , "import Data.List"
    , "import Data.String"
    , ""
    , "data ExprTree"
    , "  = ELeaf Int Nat"
    , "  | EUnary Nat ExprTree"
    , "  | EBranch Int Nat ExprTree ExprTree"
    , ""
    , "evalTree : ExprTree -> (Int, String)"
    , "evalTree (ELeaf x k) = (x, \"L\" ++ show k ++ \":\" ++ show x)"
    , "evalTree (EUnary k t) ="
    , "  let (s, str) = evalTree t"
    , "  in (s + cast k, \"U\" ++ show k ++ \"(\" ++ str ++ \")\")"
    , "evalTree (EBranch v k l r) ="
    , "  let (sl, strL) = evalTree l"
    , "      (sr, strR) = evalTree r"
    , "  in (v + sl + sr, \"B\" ++ show k ++ \"[\" ++ strL ++ \"|\" ++ strR ++ \"]\")"
    , ""
    , "mapTree : Int -> ExprTree -> ExprTree"
    , "mapTree d (ELeaf x k)       = ELeaf (x + d) k"
    , "mapTree d (EUnary k t)      = EUnary k (mapTree d t)"
    , "mapTree d (EBranch v k l r) = EBranch (v + d) k (mapTree d l) (mapTree d r)"
    , ""
    , "mirrorTree : ExprTree -> ExprTree"
    , "mirrorTree (ELeaf x k)       = ELeaf x k"
    , "mirrorTree (EUnary k t)      = EUnary k (mirrorTree t)"
    , "mirrorTree (EBranch v k l r) = EBranch v k (mirrorTree r) (mirrorTree l)"
    , ""
    , "runTreeScene : Int -> ExprTree -> String"
    , "runTreeScene d t ="
    , "  let (s1, str1) = evalTree t"
    , "      (s2, str2) = evalTree (mirrorTree (mapTree d t))"
    , "  in \"tree:\" ++ show s1 ++ \":\" ++ show s2 ++ \":\" ++ str1 ++ \":\" ++ str2"
    , ""
    , "record WideRec where"
    , "  constructor MkWideRec"
    , "  f0 : Int"
    , "  f1 : String"
    , "  f2 : Int"
    , "  f3 : List Int"
    , "  f4 : Int"
    , "  f5 : String"
    , "  f6 : Int"
    , ""
    , "updateWide : WideRec -> WideRec"
    , "updateWide r = { f1 := r.f1 ++ \"!\", f4 := r.f4 + 7, f5 := r.f5 ++ \"+\" } r"
    , ""
    , "runWideScene : Int -> Int -> Int -> Int -> Bool -> String"
    , "runWideScene seed a b c flag ="
    , "  let r0 = MkWideRec (a + seed) (\"w\" ++ show (a + seed)) (b * 3 + seed) [a, b, c] (c - seed) (\"t\" ++ show c ++ \"_\" ++ show seed) (a + b + c)"
    , "      wrapped : Either WideRec WideRec"
    , "      wrapped = if flag then Right (updateWide r0) else Left r0"
    , "  in case wrapped of"
    , "       Right r => \"wrec:\" ++ show (r.f0 + r.f2 + r.f4 + r.f6 + cast (length r.f3)) ++ \":\" ++ r.f1 ++ \"/\" ++ r.f5"
    , "       Left r  => \"wrec:\" ++ show (r.f0 + r.f2 + r.f4 + r.f6) ++ \":\" ++ r.f1 ++ \"/\" ++ r.f5"
    , ""
    , "callN : (Nat -> String) -> Nat -> Nat -> List String"
    , "callN _ _ Z = []"
    , "callN f i (S k) = f i :: callN f (S i) k"
    , ""
    , "runClosureScene : Int -> Int -> Int -> Nat -> String"
    , "runClosureScene seed a b calls ="
    , "  let base = a + seed"
    , "      ownedTag = \"c\" ++ show base ++ \":\" ++ show b"
    , "      clo : Nat -> String"
    , "      clo i = ownedTag ++ \"=\" ++ show (base + b * cast i)"
    , "      outs = case calls of"
    , "               Z   => [\"unused:\" ++ show base]"
    , "               S k => callN clo 1 (S k)"
    , "  in \"clo:\" ++ fastConcat (intersperse \",\" outs)"
    , ""
    , "mapBox : Int -> List Int -> List (Int, String)"
    , "mapBox _ [] = []"
    , "mapBox d (x :: xs) = (x + d, \"m\" ++ show (x + d)) :: mapBox d xs"
    , ""
    , "filterEven : List (Int, String) -> List (Int, String)"
    , "filterEven [] = []"
    , "filterEven (p@(v, _) :: xs) = if mod v 2 == 0 then p :: filterEven xs else filterEven xs"
    , ""
    , "runListScene : Int -> List Int -> Int -> Bool -> String"
    , "runListScene seed xs d doFilt ="
    , "  let seeded = map (+ seed) xs"
    , "      mapped = mapBox d seeded"
    , "      kept   = if doFilt then filterEven mapped else mapped"
    , "      revd   = reverse kept"
    , "      tot    = foldl (\\acc, (v, _) => acc + v) 0 revd"
    , "      txt    = fastConcat (intersperse \"|\" (map snd revd))"
    , "  in \"list:\" ++ show (length revd) ++ \":\" ++ show tot ++ \":\" ++ txt"
    , ""
    , "runReuseScene : Int -> List Int -> Int -> Int -> String"
    , "runReuseScene seed xs a b ="
    , "  let base = map (+ seed) xs"
    , "      upd  = map (+ a) base"
    , "      origSum = foldl (+) 0 base"
    , "      shSum   = foldl (+) 0 upd"
    , "      uniqSum = foldl (+) 0 (map (\\x => x * 2 + b) (map (+ seed) xs))"
    , "  in \"reuse:\" ++ show origSum ++ \":\" ++ show shSum ++ \":\" ++ show uniqSum"
    , ""
    , "main : IO ()"
    , "main = do"
    , "  sLine <- getLine"
    , "  let seed : Int = prim__cast_IntegerInt (prim__cast_StringInteger sLine)"
    ] ++ body
  where
    go : Nat -> List AdtScene -> List (List String)
    go _ [] = []
    go i (x :: xs) = emitAdtSceneLines i x :: go (S i) xs

------------------------------------------------------------------------------
-- 3. Emit `STProg` (`Linear.ST` Randomized Mutation/Query Script)
------------------------------------------------------------------------------

emitSTCmdLines : STCmd -> List String
emitSTCmdLines cmd = case cmd of
  CmdRefWrite v   => ["  writeSTRef rInt (" ++ parenI v ++ " + seed)"]
  CmdRefMod d     => ["  modifySTRef rInt (+ " ++ parenI d ++ ")"]
  CmdRefRead      => ["  rv <- readSTRef rInt", "  _ <- pushSTVec logs (\"ref=\" ++ show rv)"]
  CmdArrWrite i v => ["  writeSTArrayNat arrInt " ++ show i ++ " (" ++ parenI v ++ " + seed)"]
  CmdArrMod i d   => ["  modifySTArrayNat arrInt " ++ show i ++ " (+ " ++ parenI d ++ ")"]
  CmdArrSwap i j  => ["  swapSTArrayNat arrInt " ++ show i ++ " " ++ show j]
  CmdArrRead i    =>
    [ "  av <- readSTArrayNat arrInt " ++ show i
    , "  _ <- pushSTVec logs (\"arr[" ++ show i ++ "]=\" ++ maybe \"none\" show av)"
    ]
  CmdArrStrWr i v => ["  writeSTArrayNat arrStr " ++ show i ++ " (\"s\" ++ show (" ++ parenI v ++ " + seed))"]
  CmdArrStrRd i   =>
    [ "  sv <- readSTArrayNat arrStr " ++ show i
    , "  _ <- pushSTVec logs (\"sarr[" ++ show i ++ "]=\" ++ fromMaybe \"none\" sv)"
    ]
  CmdVecPush v    =>
    [ "  vi <- pushSTVec vecInt (" ++ parenI v ++ " + seed)"
    , "  _ <- pushSTVec logs (\"vpush=\" ++ show vi)"
    ]
  CmdVecPop       =>
    [ "  vp <- popSTVec vecInt"
    , "  _ <- pushSTVec logs (\"vpop=\" ++ maybe \"none\" show vp)"
    ]
  CmdVecWrite i v => ["  _ <- replaceSTVec vecInt " ++ show i ++ " (" ++ parenI v ++ " + seed)"]
  CmdVecRead i    =>
    [ "  vr <- readSTVec vecInt " ++ show i
    , "  _ <- pushSTVec logs (\"vec[" ++ show i ++ "]=\" ++ maybe \"none\" show vr)"
    ]
  CmdVecClear     =>
    [ "  clearSTVec vecInt"
    , "  _ <- pushSTVec logs \"vclr\""
    ]
  CmdVecStrPush v =>
    [ "  svi <- pushSTVec vecStr (\"vs\" ++ show (" ++ parenI v ++ " + seed))"
    , "  _ <- pushSTVec logs (\"svpush=\" ++ show svi)"
    ]
  CmdVecStrPop    =>
    [ "  svp <- popSTVec vecStr"
    , "  _ <- pushSTVec logs (\"svpop=\" ++ fromMaybe \"none\" svp)"
    ]
  CmdTblInsert k v => ["  insertST tblInt " ++ show k ++ " (" ++ parenI v ++ " + seed)"]
  CmdTblDelete k   => ["  deleteST tblInt " ++ show k]
  CmdTblLookup k   =>
    [ "  tv <- lookupST tblInt " ++ show k
    , "  _ <- pushSTVec logs (\"tbl[" ++ show k ++ "]=\" ++ maybe \"none\" show tv)"
    ]
  CmdTblMod k Nothing => ["  modifyST tblInt " ++ show k ++ " (\\_ => Nothing)"]
  CmdTblMod k (Just d) =>
    [ "  modifyST tblInt " ++ show k ++ " (\\m => Just (case m of Nothing => " ++ parenI d ++ " + seed; Just cur => cur + " ++ parenI d ++ "))" ]
  CmdTblClear      =>
    [ "  clearST tblInt"
    , "  _ <- pushSTVec logs \"tclr\""
    ]
  CmdTblStrIns k v => ["  insertST tblStr " ++ show k ++ " (\"ts\" ++ show (" ++ parenI v ++ " + seed))"]
  CmdTblStrDel k   => ["  deleteST tblStr " ++ show k]
  CmdBsSet isB bit =>
    let bs = if isB then "bsB" else "bsA"
    in ["  setBitST " ++ bs ++ " " ++ show bit]
  CmdBsClear isB bit =>
    let bs = if isB then "bsB" else "bsA"
    in ["  clearBitST " ++ bs ++ " " ++ show bit]
  CmdBsTest isB bit =>
    let bs = if isB then "bsB" else "bsA"
    in [ "  bt <- testBitST " ++ bs ++ " " ++ show bit
       , "  _ <- pushSTVec logs (\"btst=\" ++ (if bt then \"1\" else \"0\"))"
       ]
  CmdBsUnion =>
    [ "  chg <- unionInPlaceChangedST bsA bsB"
    , "  cnt <- countBitsST bsA"
    , "  _ <- pushSTVec logs (\"bunion=\" ++ (if chg then \"1\" else \"0\") ++ \":\" ++ show cnt)"
    ]
  CmdBsIntersect =>
    [ "  intersectInPlaceST bsA bsB"
    , "  cnt <- countBitsST bsA"
    , "  emp <- isEmptyST bsA"
    , "  _ <- pushSTVec logs (\"binter=\" ++ show cnt ++ \":\" ++ (if emp then \"1\" else \"0\"))"
    ]

public export
emitSTProg : STProg -> String
emitSTProg p =
  let cmdLines = concatMap emitSTCmdLines p.cmds
  in fastUnlines $
    [ "module Main"
    , "import Prelude"
    , "import Array"
    , "import Data.List"
    , "import Data.Maybe"
    , "import Data.String"
    , "import Linear.ST"
    , ""
    , "%hide Prelude.(>>)"
    , ""
    , "runScript : Int -> List String"
    , "runScript seed = runST (\\s => do"
    , "  logs   <- the (ST s (STVec s String)) (newSTVec 32)"
    , "  rInt   <- newSTRef seed"
    , "  arrInt <- newSTArray " ++ show p.arrLen ++ " (the Int 0)"
    , "  arrStr <- newSTArray " ++ show p.arrLen ++ " (\"init\" ++ show seed)"
    , "  vecInt <- the (ST s (STVec s Int)) (newSTVec 4)"
    , "  vecStr <- the (ST s (STVec s String)) (newSTVec 4)"
    , "  tblInt <- the (ST s (STTable s Int)) (newSTTable 4)"
    , "  tblStr <- the (ST s (STTable s String)) (newSTTable 4)"
    , "  bsA    <- newSTBitSet " ++ show p.bsBits
    , "  bsB    <- newSTBitSet " ++ show p.bsBits
    ] ++ cmdLines ++
    [ "  fArr  <- freezeSTArray arrInt"
    , "  fSarr <- freezeSTArray arrStr"
    , "  fVec  <- toListSTVec vecInt"
    , "  fSvec <- toListSTVec vecStr"
    , "  fTbl  <- toListST tblInt"
    , "  fStbl <- toListST tblStr"
    , "  bsAcc <- the (ST s (STVec s Nat)) (newSTVec 16)"
    , "  forEachBitST bsA (\\b => do _ <- pushSTVec bsAcc b; pure ())"
    , "  fBs   <- toListSTVec bsAcc"
    , "  outL  <- toListSTVec logs"
    , "  let arrLine  = \"final-arr:\"  ++ fastConcat (intersperse \",\" (map show (toList fArr)))"
    , "      sarrLine = \"final-sarr:\" ++ fastConcat (intersperse \",\" (toList fSarr))"
    , "      vecLine  = \"final-vec:\"  ++ fastConcat (intersperse \",\" (map show fVec))"
    , "      svecLine = \"final-svec:\" ++ fastConcat (intersperse \",\" fSvec)"
    , "      tblLine  = \"final-tbl:\"  ++ fastConcat (intersperse \",\" (map (\\(k, v) => show k ++ \"=\" ++ show v) fTbl))"
    , "      stblLine = \"final-stbl:\" ++ fastConcat (intersperse \",\" (map (\\(k, v) => show k ++ \"=\" ++ v) fStbl))"
    , "      bsLine   = \"final-bs:\"   ++ fastConcat (intersperse \",\" (map show fBs))"
    , "  pure (outL ++ [arrLine, sarrLine, vecLine, svecLine, tblLine, stblLine, bsLine]))"
    , ""
    , "main : IO ()"
    , "main = do"
    , "  sLine <- getLine"
    , "  let seed : Int = prim__cast_IntegerInt (prim__cast_StringInteger sLine)"
    , "  putStr (fastUnlines (runScript seed))"
    ]
