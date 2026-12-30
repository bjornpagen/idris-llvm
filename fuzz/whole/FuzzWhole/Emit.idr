-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure `%default total` strict-subset Idris 2 source code emitters for `PrimProg`, `AdtProg`, and `STProg`.
module FuzzWhole.Emit

import Data.List
import Data.Nat
import Data.String
import FuzzWhole.IR
import FuzzWhole.Model

%default total

parenInt : Integer -> String
parenInt n = if n < 0 then "(" ++ show n ++ ")" else show n

parenI : Int -> String
parenI n = if n < 0 then "(" ++ show n ++ ")" else show n

prim2 : String -> String -> String -> String -> String
prim2 op ty a b = "show (prim__" ++ op ++ "_" ++ ty ++ " " ++ a ++ " " ++ b ++ ")"

nzArg : String -> String
nzArg b = "(if " ++ b ++ " == 0 then 1 else " ++ b ++ ")"

emitSignedExpr : String -> SignedOp -> String -> String -> String
emitSignedExpr ty op a b =
  let nm = case op of SAdd => "add"; SSub => "sub"; SMul => "mul"; SDiv => "div"; SMod => "mod"; SShl => "shl"; SShr => "shr"; SLt => "lt"; SEq => "eq"
  in prim2 nm ty a (case op of SDiv => nzArg b; SMod => nzArg b; _ => b)

emitUnsignedExpr : String -> UnsignedOp -> String -> String -> String
emitUnsignedExpr ty UAsInteger a b = "show (prim__cast_" ++ ty ++ "Integer " ++ a ++ ") ++ \",\" ++ show (prim__cast_" ++ ty ++ "Integer " ++ b ++ ")"
emitUnsignedExpr ty op a b =
  let nm = case op of UAdd => "add"; USub => "sub"; UMul => "mul"; UDiv => "div"; UMod => "mod"; UAnd => "and"; UOr => "or"; UXor => "xor"; UShl => "shl"; UShr => "shr"; ULt => "lt"; UEq => "eq"
  in prim2 nm ty a (case op of UDiv => nzArg b; UMod => nzArg b; _ => b)

emitBigExpr : BigOp -> String -> String -> String
emitBigExpr op a b =
  let nm = case op of BAdd => "add"; BSub => "sub"; BMul => "mul"; BDiv => "div"; BMod => "mod"; BLt => "lt"; BEq => "eq"
  in prim2 nm "Integer" a (case op of BDiv => nzArg b; BMod => nzArg b; _ => b)

emitNatExpr : NatOp -> String -> String -> String
emitNatExpr NAdd a b = "show (" ++ a ++ " + " ++ b ++ ")"
emitNatExpr NSub a b = "show (minus " ++ a ++ " " ++ b ++ ")"
emitNatExpr NMul a b = "show (" ++ a ++ " * " ++ b ++ ")"
emitNatExpr NDiv a b = "show (natDiv " ++ a ++ " " ++ b ++ ")"
emitNatExpr NMod a b = "show (natMod " ++ a ++ " " ++ b ++ ")"
emitNatExpr NCmp a b = "showOrd (compare " ++ a ++ " " ++ b ++ ")"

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

emitStrExpr : StrOp -> String -> String -> String
emitStrExpr SLen     a _ = "show (prim__strLength " ++ a ++ ")"
emitStrExpr SByteLen a _ = "show (stringByteLength " ++ a ++ ")"
emitStrExpr SAppend  a b = "(let z = prim__strAppend " ++ a ++ " " ++ b ++ " in show (prim__strLength z) ++ \":\" ++ show (stringByteLength z) ++ \":\" ++ z)"
emitStrExpr SReverse a _ = "(let r = prim__strReverse " ++ a ++ " in show (prim__strLength r) ++ \":\" ++ r)"
emitStrExpr (SSubstr o l) a _ = "(let sl = prim__strSubstr " ++ show o ++ " " ++ show l ++ " " ++ a ++ " in show (prim__strLength sl) ++ \":\" ++ sl)"
emitStrExpr (SIndex i) a _ = "(let n = prim__strLength " ++ a ++ " in if n == 0 then \"empty\" else show (prim__cast_CharInt (prim__strIndex " ++ a ++ " (prim__mod_Int " ++ show i ++ " n))))"
emitStrExpr (SCons c) a _ = "(let z = prim__strCons (prim__cast_IntChar " ++ show (atomCodepoint c) ++ ") " ++ a ++ " in show (prim__strLength z) ++ \":\" ++ z)"
emitStrExpr SHeadTail a _ = "(if prim__strLength " ++ a ++ " == 0 then \"empty\" else show (prim__cast_CharInt (prim__strHead " ++ a ++ ")) ++ \":\" ++ prim__strTail " ++ a ++ ")"
emitStrExpr SCmp a b = "(if prim__eq_String " ++ a ++ " " ++ b ++ " /= 0 then \"EQ\" else if prim__lt_String " ++ a ++ " " ++ b ++ " /= 0 then \"LT\" else \"GT\")"

emitPrimItemLines : Nat -> PrimItem -> List String
emitPrimItemLines idx it =
  let sa = "sa_" ++ show idx; sb = "sb_" ++ show idx
      pair = \ca, cb, ra, rb, f =>
        [ "  " ++ sa ++ " <- getLine", "  " ++ sb ++ " <- getLine"
        , "  putStrLn (\"C:" ++ show idx ++ ":\" ++ " ++ f ca cb ++ ")"
        , "  putStrLn (\"R:" ++ show idx ++ ":\" ++ " ++ f ra rb ++ ")" ]
      fromStr = \ty, s => "(prim__cast_Integer" ++ ty ++ " (prim__cast_StringInteger " ++ s ++ "))"
      typedPair = \ty, ca, cb, f => pair ca cb (fromStr ty sa) (fromStr ty sb) f
      theInt = \x => "(the Int " ++ parenInt x ++ ")"
  in case it of
       ItemSigned is64 op a b =>
         let ty = if is64 then "Int64" else "Int"; w = wrapS 64
             lit = \n => if w n == (-9223372036854775808) then "(prim__sub_" ++ ty ++ " (-9223372036854775807) 1)" else "(the " ++ ty ++ " " ++ parenInt (w n) ++ ")"
         in typedPair ty (lit a) (lit b) (emitSignedExpr ty op)
       ItemUnsigned w op a b =>
         let ty = show w; wn = bitsWidthNat w
         in typedPair ty ("(the " ++ ty ++ " " ++ show (wrapU wn a) ++ ")") ("(the " ++ ty ++ " " ++ show (wrapU wn b) ++ ")") (emitUnsignedExpr ty op)
       ItemInteger op a b =>
         pair ("(the Integer " ++ parenInt a ++ ")") ("(the Integer " ++ parenInt b ++ ")")
              ("(prim__cast_StringInteger " ++ sa ++ ")") ("(prim__cast_StringInteger " ++ sb ++ ")") (emitBigExpr op)
       ItemNat op a b =>
         pair ("(the Nat " ++ show a ++ ")") ("(the Nat " ++ show b ++ ")")
              ("(the Nat (fromInteger (prim__cast_StringInteger " ++ sa ++ ")))")
              ("(the Nat (fromInteger (prim__cast_StringInteger " ++ sb ++ ")))") (emitNatExpr op)
       ItemDouble op a b => typedPair "Int" (theInt a) (theInt b) (emitDblExpr op)
       ItemChar a b => typedPair "Int" (theInt a) (theInt b) $ \x, y =>
         "(let ca = prim__cast_IntChar " ++ x ++ "; cb = prim__cast_IntChar " ++ y
         ++ " in show (prim__cast_CharInt ca) ++ \",\" ++ show (prim__cast_CharInt cb)"
         ++ " ++ \",\" ++ show (prim__lt_Char ca cb) ++ \",\" ++ show (prim__eq_Char ca cb))"
       ItemString op a b => pair ("\"" ++ pack (map atomChar a) ++ "\"") ("\"" ++ pack (map atomChar b) ++ "\"") sa sb (emitStrExpr op)

public export
emitPrimProg : PrimProg -> String
emitPrimProg prog =
  let body = concat (zipWith emitPrimItemLines [0 .. length prog.items] prog.items)
  in fastUnlines $
    [ "module Main", "import Prelude", "import Data.Bits", "import Data.Buffer", "import Data.Nat", "import Data.String", ""
    , "natDiv : Nat -> Nat -> Nat", "natDiv a Z = a", "natDiv a (S k) = divNatNZ a (S k) ItIsSucc"
    , "natMod : Nat -> Nat -> Nat", "natMod _ Z = 0", "natMod a (S k) = modNatNZ a (S k) ItIsSucc"
    , "showOrd : Ordering -> String", "showOrd LT = \"LT\"", "showOrd EQ = \"EQ\"", "showOrd GT = \"GT\""
    , "partial", "main : IO ()", "main = do"
    ] ++ (if null body then ["  pure ()"] else body)

emitTreeExpr : TreeSpec -> String
emitTreeExpr (TLeaf v k)       = "(ELeaf (" ++ parenI v ++ " + seed) " ++ show k ++ ")"
emitTreeExpr (TUnary k t)      = "(EUnary " ++ show k ++ " " ++ emitTreeExpr t ++ ")"
emitTreeExpr (TBranch v k l r) = "(EBranch " ++ parenI v ++ " " ++ show k ++ " " ++ emitTreeExpr l ++ " " ++ emitTreeExpr r ++ ")"

emitIntList : List Int -> String
emitIntList xs = "[" ++ fastConcat (intersperse ", " (map parenI xs)) ++ "]"

emitAdtSceneLines : Nat -> AdtScene -> List String
emitAdtSceneLines idx (SceneSumTree t delta) =
  ["  let t_" ++ show idx ++ " = " ++ emitTreeExpr t, "  putStrLn (runTreeScene " ++ parenI delta ++ " t_" ++ show idx ++ ")"]
emitAdtSceneLines _ (SceneWideRec a b c flag) =
  ["  putStrLn (runWideScene seed " ++ parenI a ++ " " ++ parenI b ++ " " ++ parenI c ++ " " ++ show flag ++ ")"]
emitAdtSceneLines _ (SceneClosure a b calls) =
  ["  putStrLn (runClosureScene seed " ++ parenI a ++ " " ++ parenI b ++ " " ++ show calls ++ ")"]
emitAdtSceneLines _ (SceneTRMCList xs delta doFilt) =
  ["  putStrLn (runListScene seed " ++ emitIntList xs ++ " " ++ parenI delta ++ " " ++ show doFilt ++ ")"]
emitAdtSceneLines _ (SceneSharedUnique xs a b) =
  ["  putStrLn (runReuseScene seed " ++ emitIntList xs ++ " " ++ parenI a ++ " " ++ parenI b ++ ")"]

public export
emitAdtProg : AdtProg -> String
emitAdtProg p =
  let sceneLines = concat (zipWith emitAdtSceneLines [0 .. length p.scenes] p.scenes)
  in fastUnlines $
    [ "module Main", "import Prelude", "import Data.List", "import Data.String", ""
    , "data ExprTree = ELeaf Int Nat | EUnary Nat ExprTree | EBranch Int Nat ExprTree ExprTree"
    , "evalTree : ExprTree -> (Int, String)"
    , "evalTree (ELeaf x k) = (x, \"L\" ++ show k ++ \":\" ++ show x)"
    , "evalTree (EUnary k t) = let (s, str) = evalTree t in (s + cast k, \"U\" ++ show k ++ \"(\" ++ str ++ \")\")"
    , "evalTree (EBranch v k l r) = let (sl, strL) = evalTree l; (sr, strR) = evalTree r in (v + sl + sr, \"B\" ++ show k ++ \"[\" ++ strL ++ \"|\" ++ strR ++ \"]\")"
    , "mapMirrorTree : Int -> ExprTree -> ExprTree"
    , "mapMirrorTree d (ELeaf x k) = ELeaf (x + d) k"
    , "mapMirrorTree d (EUnary k t) = EUnary k (mapMirrorTree d t)"
    , "mapMirrorTree d (EBranch v k l r) = EBranch (v + d) k (mapMirrorTree d r) (mapMirrorTree d l)"
    , "runTreeScene : Int -> ExprTree -> String"
    , "runTreeScene d t = let (s1, str1) = evalTree t; (s2, str2) = evalTree (mapMirrorTree d t) in \"tree:\" ++ show s1 ++ \":\" ++ show s2 ++ \":\" ++ str1 ++ \":\" ++ str2"
    , "record WideRec where"
    , "  constructor MkWideRec"
    , "  f0 : Int; f1 : String; f2 : Int; f3 : List Int; f4 : Int; f5 : String; f6 : Int"
    , "updateWide : WideRec -> WideRec"
    , "updateWide r = { f1 := r.f1 ++ \"!\", f4 := r.f4 + 7, f5 := r.f5 ++ \"+\" } r"
    , "runWideScene : Int -> Int -> Int -> Int -> Bool -> String"
    , "runWideScene seed a b c flag ="
    , "  let r0 = MkWideRec (a + seed) (\"w\" ++ show (a + seed)) (b * 3 + seed) [a, b, c] (c - seed) (\"t\" ++ show c ++ \"_\" ++ show seed) (a + b + c)"
    , "      wrapped : Either WideRec WideRec = if flag then Right (updateWide r0) else Left r0"
    , "  in case wrapped of"
    , "       Right r => \"wrec:\" ++ show (r.f0 + r.f2 + r.f4 + r.f6 + cast (length r.f3)) ++ \":\" ++ r.f1 ++ \"/\" ++ r.f5"
    , "       Left r  => \"wrec:\" ++ show (r.f0 + r.f2 + r.f4 + r.f6) ++ \":\" ++ r.f1 ++ \"/\" ++ r.f5"
    , "callN : (Nat -> String) -> Nat -> Nat -> List String"
    , "callN _ _ Z = []; callN f i (S k) = f i :: callN f (S i) k"
    , "runClosureScene : Int -> Int -> Int -> Nat -> String"
    , "runClosureScene seed a b calls ="
    , "  let base = a + seed; ownedTag = \"c\" ++ show base ++ \":\" ++ show b"
    , "      clo : Nat -> String = \\i => ownedTag ++ \"=\" ++ show (base + b * cast i)"
    , "      outs = case calls of Z => [\"unused:\" ++ show base]; S k => callN clo 1 (S k)"
    , "  in \"clo:\" ++ fastConcat (intersperse \",\" outs)"
    , "mapBox : Int -> List Int -> List (Int, String)"
    , "mapBox _ [] = []; mapBox d (x :: xs) = (x + d, \"m\" ++ show (x + d)) :: mapBox d xs"
    , "filterEven : List (Int, String) -> List (Int, String)"
    , "filterEven [] = []; filterEven (p@(v, _) :: xs) = if mod v 2 == 0 then p :: filterEven xs else filterEven xs"
    , "runListScene : Int -> List Int -> Int -> Bool -> String"
    , "runListScene seed xs d doFilt ="
    , "  let kept = let m = mapBox d (map (+ seed) xs) in if doFilt then filterEven m else m"
    , "      revd = reverse kept; tot = foldl (\\acc, (v, _) => acc + v) 0 revd"
    , "  in \"list:\" ++ show (length revd) ++ \":\" ++ show tot ++ \":\" ++ fastConcat (intersperse \"|\" (map snd revd))"
    , "runReuseScene : Int -> List Int -> Int -> Int -> String"
    , "runReuseScene seed xs a b ="
    , "  let base = map (+ seed) xs; upd = map (+ a) base"
    , "  in \"reuse:\" ++ show (foldl (+) 0 base) ++ \":\" ++ show (foldl (+) 0 upd) ++ \":\" ++ show (foldl (+) 0 (map (\\x => x * 2 + b) (map (+ seed) xs)))"
    , "main : IO ()", "main = do", "  sLine <- getLine", "  let seed : Int = prim__cast_IntegerInt (prim__cast_StringInteger sLine)"
    ] ++ (if null sceneLines then ["  pure ()"] else sceneLines)

emitSTCmdLines : STCmd -> List String
emitSTCmdLines cmd =
  let log = \s => "  _ <- pushSTVec logs (" ++ s ++ ")"
      bsOf = \b => if b then "bsB" else "bsA"
  in case cmd of
    CmdRefWrite v    => ["  writeSTRef rInt (" ++ parenI v ++ " + seed)"]
    CmdRefMod d      => ["  modifySTRef rInt (+ " ++ parenI d ++ ")"]
    CmdRefRead       => ["  rv <- readSTRef rInt", log "\"ref=\" ++ show rv"]
    CmdArrWrite i v  => ["  writeSTArrayNat arrInt " ++ show i ++ " (" ++ parenI v ++ " + seed)"]
    CmdArrMod i d    => ["  modifySTArrayNat arrInt " ++ show i ++ " (+ " ++ parenI d ++ ")"]
    CmdArrSwap i j   => ["  swapSTArrayNat arrInt " ++ show i ++ " " ++ show j]
    CmdArrRead i     => ["  av <- readSTArrayNat arrInt " ++ show i, log "\"arr[" ++ show i ++ "]=\" ++ maybe \"none\" show av"]
    CmdArrStrWr i v  => ["  writeSTArrayNat arrStr " ++ show i ++ " (\"s\" ++ show (" ++ parenI v ++ " + seed))"]
    CmdArrStrRd i    => ["  sv <- readSTArrayNat arrStr " ++ show i, log "\"sarr[" ++ show i ++ "]=\" ++ fromMaybe \"none\" sv"]
    CmdVecPush v     => ["  vi <- pushSTVec vecInt (" ++ parenI v ++ " + seed)", log "\"vpush=\" ++ show vi"]
    CmdVecPop        => ["  vp <- popSTVec vecInt", log "\"vpop=\" ++ maybe \"none\" show vp"]
    CmdVecWrite i v  => ["  _ <- replaceSTVec vecInt " ++ show i ++ " (" ++ parenI v ++ " + seed)"]
    CmdVecRead i     => ["  vr <- readSTVec vecInt " ++ show i, log "\"vec[" ++ show i ++ "]=\" ++ maybe \"none\" show vr"]
    CmdVecClear      => ["  clearSTVec vecInt", log "\"vclr\""]
    CmdVecStrPush v  => ["  svi <- pushSTVec vecStr (\"vs\" ++ show (" ++ parenI v ++ " + seed))", log "\"svpush=\" ++ show svi"]
    CmdVecStrPop     => ["  svp <- popSTVec vecStr", log "\"svpop=\" ++ fromMaybe \"none\" svp"]
    CmdTblInsert k v => ["  insertST tblInt " ++ show k ++ " (" ++ parenI v ++ " + seed)"]
    CmdTblDelete k   => ["  deleteST tblInt " ++ show k]
    CmdTblLookup k   => ["  tv <- lookupST tblInt " ++ show k, log "\"tbl[" ++ show k ++ "]=\" ++ maybe \"none\" show tv"]
    CmdTblMod k Nothing  => ["  modifyST tblInt " ++ show k ++ " (\\_ => Nothing)"]
    CmdTblMod k (Just d) => ["  modifyST tblInt " ++ show k ++ " (\\m => Just (case m of Nothing => " ++ parenI d ++ " + seed; Just cur => cur + " ++ parenI d ++ "))"]
    CmdTblClear      => ["  clearST tblInt", log "\"tclr\""]
    CmdTblStrIns k v => ["  insertST tblStr " ++ show k ++ " (\"ts\" ++ show (" ++ parenI v ++ " + seed))"]
    CmdTblStrDel k   => ["  deleteST tblStr " ++ show k]
    CmdBsSet b bit   => ["  setBitST " ++ bsOf b ++ " " ++ show bit]
    CmdBsClear b bit => ["  clearBitST " ++ bsOf b ++ " " ++ show bit]
    CmdBsTest b bit  => ["  bt <- testBitST " ++ bsOf b ++ " " ++ show bit, log "\"btst=\" ++ (if bt then \"1\" else \"0\")"]
    CmdBsUnion       => ["  chg <- unionInPlaceChangedST bsA bsB", "  cnt <- countBitsST bsA", log "\"bunion=\" ++ (if chg then \"1\" else \"0\") ++ \":\" ++ show cnt"]
    CmdBsIntersect   => ["  intersectInPlaceST bsA bsB", "  cnt <- countBitsST bsA", "  emp <- isEmptyST bsA", log "\"binter=\" ++ show cnt ++ \":\" ++ (if emp then \"1\" else \"0\")"]

public export
emitSTProg : STProg -> String
emitSTProg p = fastUnlines $
  [ "module Main", "import Prelude", "import Array", "import Data.List", "import Data.Maybe", "import Data.String", "import Linear.ST", ""
  , "%hide Prelude.(>>)"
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
  ] ++ concatMap emitSTCmdLines p.cmds ++
  [ "  fArr <- freezeSTArray arrInt; fSarr <- freezeSTArray arrStr"
  , "  fVec <- toListSTVec vecInt; fSvec <- toListSTVec vecStr"
  , "  fTbl <- toListST tblInt; fStbl <- toListST tblStr"
  , "  bsAcc <- the (ST s (STVec s Nat)) (newSTVec 16)"
  , "  forEachBitST bsA (\\b => do _ <- pushSTVec bsAcc b; pure ())"
  , "  fBs <- toListSTVec bsAcc; outL <- toListSTVec logs"
  , "  let csv = fastConcat . intersperse \",\""
  , "      kvs = map (\\(k, v) => show k ++ \"=\" ++ v)"
  , "  pure (outL ++ [\"final-arr:\" ++ csv (map show (toList fArr)), \"final-sarr:\" ++ csv (toList fSarr), \"final-vec:\" ++ csv (map show fVec), \"final-svec:\" ++ csv fSvec, \"final-tbl:\" ++ csv (kvs (map (map show) fTbl)), \"final-stbl:\" ++ csv (kvs fStbl), \"final-bs:\" ++ csv (map show fBs)]))"
  , "main : IO ()", "main = getLine >>= \\s => putStr (fastUnlines (runScript (prim__cast_IntegerInt (prim__cast_StringInteger s))))" ]
