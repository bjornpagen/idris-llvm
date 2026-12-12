-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed IRs and closed `Finite` swarm vocabularies for whole-program
||| model-oracle fuzzing of `idris-llvm`:
|||   1. `PrimProg`: all 10 primitive families (`Int`, `Int64`, `Bits8`,
|||      `Bits32`, `Bits64`, `Integer`, `Nat`, `Double`, `Char`, `String`)
|||      tested as BOTH compile-time constants AND runtime stdin-driven exprs.
|||   2. `AdtProg`: nested sum/product trees, wide records, closures capturing
|||      owned values, recursion, TRMC, and Perceus shared-vs-unique reuse.
|||   3. `STProg`: randomized `Linear.ST` (`STRef`, `STArray`, `STVec`,
|||      `STTable`, `STBitSet`) mutation/query loops.
module FuzzWhole.IR

import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import Test.Search.Finite

%default total

------------------------------------------------------------------------------
-- 1. Primitive Semantics IR (`PrimProg`)
------------------------------------------------------------------------------

public export
data PrimFeat
  = PFInt | PFInt64 | PFBits8 | PFBits32 | PFBits64
  | PFInteger | PFNat | PFDouble | PFChar | PFString

public export
Show PrimFeat where
  show PFInt = "Int"; show PFInt64 = "Int64"; show PFBits8 = "Bits8"
  show PFBits32 = "Bits32"; show PFBits64 = "Bits64"; show PFInteger = "Integer"
  show PFNat = "Nat"; show PFDouble = "Double"; show PFChar = "Char"
  show PFString = "String"

public export
Finite PrimFeat where
  count = 10
  toFin PFInt = 0; toFin PFInt64 = 1; toFin PFBits8 = 2; toFin PFBits32 = 3; toFin PFBits64 = 4
  toFin PFInteger = 5; toFin PFNat = 6; toFin PFDouble = 7; toFin PFChar = 8; toFin PFString = 9
  fromFin 0 = PFInt; fromFin 1 = PFInt64; fromFin 2 = PFBits8; fromFin 3 = PFBits32; fromFin 4 = PFBits64
  fromFin 5 = PFInteger; fromFin 6 = PFNat; fromFin 7 = PFDouble; fromFin 8 = PFChar; fromFin 9 = PFString
  toFrom PFInt = Refl; toFrom PFInt64 = Refl; toFrom PFBits8 = Refl; toFrom PFBits32 = Refl; toFrom PFBits64 = Refl
  toFrom PFInteger = Refl; toFrom PFNat = Refl; toFrom PFDouble = Refl; toFrom PFChar = Refl; toFrom PFString = Refl
  fromTo 0 = Refl; fromTo 1 = Refl; fromTo 2 = Refl; fromTo 3 = Refl; fromTo 4 = Refl
  fromTo 5 = Refl; fromTo 6 = Refl; fromTo 7 = Refl; fromTo 8 = Refl; fromTo 9 = Refl

public export
Eq PrimFeat where
  a == b = finiteEq a b

public export
data SignedOp = SAdd | SSub | SMul | SDiv | SMod | SShl | SShr | SLt | SEq

public export
Show SignedOp where
  show SAdd = "+"; show SSub = "-"; show SMul = "*"; show SDiv = "div"; show SMod = "mod"
  show SShl = "shl"; show SShr = "shr"; show SLt = "<"; show SEq = "=="

public export
data UnsignedOp = UAdd | USub | UMul | UDiv | UMod | UAnd | UOr | UXor | UShl | UShr | ULt | UEq | UAsInteger

public export
Show UnsignedOp where
  show UAdd = "+"; show USub = "-"; show UMul = "*"; show UDiv = "div"; show UMod = "mod"
  show UAnd = "&"; show UOr = "|"; show UXor = "^"; show UShl = "shl"; show UShr = "shr"
  show ULt = "<"; show UEq = "=="; show UAsInteger = "toInteger"

public export
data BigOp = BAdd | BSub | BMul | BDiv | BMod | BLt | BEq

public export
Show BigOp where
  show BAdd = "+"; show BSub = "-"; show BMul = "*"; show BDiv = "div"; show BMod = "mod"
  show BLt = "<"; show BEq = "=="

public export
data NatOp = NAdd | NSub | NMul | NDiv | NMod | NCmp

public export
Show NatOp where
  show NAdd = "+"; show NSub = "minus"; show NMul = "*"; show NDiv = "div"; show NMod = "mod"; show NCmp = "cmp"

||| Exact dyadic rational `num / 4` (guaranteed exact in IEEE-754 binary64).
public export
data DblOp = DAdd | DSub | DMul | DHalf | DFloor | DCeil | DTrunc | DLt | DEq

public export
Show DblOp where
  show DAdd = "+"; show DSub = "-"; show DMul = "*"; show DHalf = "/2"
  show DFloor = "floor"; show DCeil = "ceil"; show DTrunc = "trunc"; show DLt = "<"; show DEq = "=="

||| Curated Unicode scalar pool spanning 1-, 2-, 3-, and 4-byte UTF-8 sequences.
public export
data Utf8Atom = A_a | A_Z | A_0 | A_eacute | A_lambda | A_euro | A_zhong | A_grin

public export
atomCodepoint : Utf8Atom -> Integer
atomCodepoint A_a      = 97      -- 'a' (1 byte)
atomCodepoint A_Z      = 90      -- 'Z' (1 byte)
atomCodepoint A_0      = 48      -- '0' (1 byte)
atomCodepoint A_eacute = 233     -- 'é' (2 bytes)
atomCodepoint A_lambda = 955     -- 'λ' (2 bytes)
atomCodepoint A_euro   = 8364    -- '€' (3 bytes)
atomCodepoint A_zhong  = 20013   -- '中' (3 bytes)
atomCodepoint A_grin   = 128512  -- '😀' (4 bytes)

public export
atomChar : Utf8Atom -> Char
atomChar = chr . cast . atomCodepoint

public export
atomUtf8Bytes : Utf8Atom -> Nat
atomUtf8Bytes A_a      = 1
atomUtf8Bytes A_Z      = 1
atomUtf8Bytes A_0      = 1
atomUtf8Bytes A_eacute = 2
atomUtf8Bytes A_lambda = 2
atomUtf8Bytes A_euro   = 3
atomUtf8Bytes A_zhong  = 3
atomUtf8Bytes A_grin   = 4

public export
Finite Utf8Atom where
  count = 8
  toFin A_a = 0; toFin A_Z = 1; toFin A_0 = 2; toFin A_eacute = 3
  toFin A_lambda = 4; toFin A_euro = 5; toFin A_zhong = 6; toFin A_grin = 7
  fromFin 0 = A_a; fromFin 1 = A_Z; fromFin 2 = A_0; fromFin 3 = A_eacute
  fromFin 4 = A_lambda; fromFin 5 = A_euro; fromFin 6 = A_zhong; fromFin 7 = A_grin
  toFrom A_a = Refl; toFrom A_Z = Refl; toFrom A_0 = Refl; toFrom A_eacute = Refl
  toFrom A_lambda = Refl; toFrom A_euro = Refl; toFrom A_zhong = Refl; toFrom A_grin = Refl
  fromTo 0 = Refl; fromTo 1 = Refl; fromTo 2 = Refl; fromTo 3 = Refl
  fromTo 4 = Refl; fromTo 5 = Refl; fromTo 6 = Refl; fromTo 7 = Refl

public export
data StrOp = SLen | SByteLen | SAppend | SReverse | SSubstr Nat Nat | SIndex Nat | SCons Utf8Atom | SHeadTail | SCmp

public export
Show StrOp where
  show SLen = "length"; show SByteLen = "byteLen"; show SAppend = "++"
  show SReverse = "reverse"; show (SSubstr o l) = "substr(" ++ show o ++ "," ++ show l ++ ")"
  show (SIndex i) = "index(" ++ show i ++ ")"; show (SCons a) = "cons(" ++ show (atomCodepoint a) ++ ")"
  show SHeadTail = "head-tail"; show SCmp = "cmp"

public export
data PrimItem
  = ItemInt     SignedOp   Integer Integer
  | ItemInt64   SignedOp   Integer Integer
  | ItemBits8   UnsignedOp Integer Integer
  | ItemBits32  UnsignedOp Integer Integer
  | ItemBits64  UnsignedOp Integer Integer
  | ItemInteger BigOp      Integer Integer
  | ItemNat     NatOp      Nat     Nat
  | ItemDouble  DblOp      Integer Integer   -- numerator of exact dyadic `n / 4`
  | ItemChar    Integer    Integer           -- tests scalar bounds, surrogates, cmp
  | ItemString  StrOp      (List Utf8Atom) (List Utf8Atom)

public export
primItemFeat : PrimItem -> PrimFeat
primItemFeat (ItemInt _ _ _)     = PFInt
primItemFeat (ItemInt64 _ _ _)   = PFInt64
primItemFeat (ItemBits8 _ _ _)   = PFBits8
primItemFeat (ItemBits32 _ _ _)  = PFBits32
primItemFeat (ItemBits64 _ _ _)  = PFBits64
primItemFeat (ItemInteger _ _ _) = PFInteger
primItemFeat (ItemNat _ _ _)     = PFNat
primItemFeat (ItemDouble _ _ _)  = PFDouble
primItemFeat (ItemChar _ _)      = PFChar
primItemFeat (ItemString _ _ _)  = PFString

public export
Show PrimItem where
  show (ItemInt op a b)     = "Int(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemInt64 op a b)   = "Int64(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemBits8 op a b)   = "Bits8(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemBits32 op a b)  = "Bits32(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemBits64 op a b)  = "Bits64(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemInteger op a b) = "Integer(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemNat op a b)     = "Nat(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemDouble op a b)  = "Double(" ++ show op ++ " " ++ show a ++ "/4 " ++ show b ++ "/4)"
  show (ItemChar a b)       = "Char(" ++ show a ++ ", " ++ show b ++ ")"
  show (ItemString op a b)  = "String(" ++ show op ++ " len=" ++ show (length a) ++ "," ++ show (length b) ++ ")"

public export
record PrimProg where
  constructor MkPrimProg
  items : List PrimItem

public export
Show PrimProg where
  show p = "PrimProg(" ++ show (length p.items) ++ ": " ++ fastConcat (intersperse "; " (map show p.items)) ++ ")"

------------------------------------------------------------------------------
-- 2. ADTs, Wide Records, Closures, Recursion, TRMC & Perceus Reuse (`AdtProg`)
------------------------------------------------------------------------------

public export
data AdtFeat
  = AFSumTree | AFWideRec | AFClosure | AFClosureUnused
  | AFTRMCMap | AFTRMCFilter | AFSharedUpdate | AFUniqueReuse

public export
Show AdtFeat where
  show AFSumTree = "sum-tree"; show AFWideRec = "wide-rec"; show AFClosure = "closure"
  show AFClosureUnused = "closure-unused"; show AFTRMCMap = "trmc-map"
  show AFTRMCFilter = "trmc-filter"; show AFSharedUpdate = "shared-update"
  show AFUniqueReuse = "unique-reuse"

public export
Finite AdtFeat where
  count = 8
  toFin AFSumTree = 0; toFin AFWideRec = 1; toFin AFClosure = 2; toFin AFClosureUnused = 3
  toFin AFTRMCMap = 4; toFin AFTRMCFilter = 5; toFin AFSharedUpdate = 6; toFin AFUniqueReuse = 7
  fromFin 0 = AFSumTree; fromFin 1 = AFWideRec; fromFin 2 = AFClosure; fromFin 3 = AFClosureUnused
  fromFin 4 = AFTRMCMap; fromFin 5 = AFTRMCFilter; fromFin 6 = AFSharedUpdate; fromFin 7 = AFUniqueReuse
  toFrom AFSumTree = Refl; toFrom AFWideRec = Refl; toFrom AFClosure = Refl; toFrom AFClosureUnused = Refl
  toFrom AFTRMCMap = Refl; toFrom AFTRMCFilter = Refl; toFrom AFSharedUpdate = Refl; toFrom AFUniqueReuse = Refl
  fromTo 0 = Refl; fromTo 1 = Refl; fromTo 2 = Refl; fromTo 3 = Refl
  fromTo 4 = Refl; fromTo 5 = Refl; fromTo 6 = Refl; fromTo 7 = Refl

public export
Eq AdtFeat where
  a == b = finiteEq a b

public export
data TreeSpec
  = TLeaf Int Nat
  | TUnary Nat TreeSpec
  | TBranch Int Nat TreeSpec TreeSpec

public export
Show TreeSpec where
  show (TLeaf v k) = "L(" ++ show v ++ "," ++ show k ++ ")"
  show (TUnary k t) = "U(" ++ show k ++ "," ++ show t ++ ")"
  show (TBranch v k l r) = "B(" ++ show v ++ "," ++ show k ++ "," ++ show l ++ "," ++ show r ++ ")"

public export
data AdtScene
  = SceneSumTree      TreeSpec Int         -- eval + TRMC mapTree (+ delta) + mirror
  | SceneWideRec      Int Int Int Bool     -- 7-field wide record build, update, sum wrap
  | SceneClosure      Int Int Nat          -- closure capturing owned String & WideRec, called `n` times (0/1/2+)
  | SceneTRMCList     (List Int) Int Bool  -- TRMC mapList / filterList / appendList on heap-boxed pairs
  | SceneSharedUnique (List Int) Int Int   -- shared value (must preserve original!) vs unique value (FBIP reuse)

public export
Show AdtScene where
  show (SceneSumTree t d)        = "SumTree(delta=" ++ show d ++ ", " ++ show t ++ ")"
  show (SceneWideRec a b c fl)   = "WideRec(" ++ show a ++ "," ++ show b ++ "," ++ show c ++ "," ++ show fl ++ ")"
  show (SceneClosure a b n)      = "Closure(" ++ show a ++ "," ++ show b ++ ", calls=" ++ show n ++ ")"
  show (SceneTRMCList xs d fl)   = "TRMCList(n=" ++ show (length xs) ++ ", d=" ++ show d ++ ", filt=" ++ show fl ++ ")"
  show (SceneSharedUnique xs a b) = "SharedUnique(n=" ++ show (length xs) ++ ", a=" ++ show a ++ ", b=" ++ show b ++ ")"

public export
record AdtProg where
  constructor MkAdtProg
  seedInput : Int
  scenes    : List AdtScene

public export
Show AdtProg where
  show p = "AdtProg(seed=" ++ show p.seedInput ++ ", " ++ fastConcat (intersperse "; " (map show p.scenes)) ++ ")"

------------------------------------------------------------------------------
-- 3. `Linear.ST` Randomized Mutation/Query Script IR (`STProg`)
------------------------------------------------------------------------------

public export
data STFeat
  = SFRef | SFArray | SFArrayStr | SFVec | SFVecGrow
  | SFTable | SFBitSet | SFBitSetOps

public export
Show STFeat where
  show SFRef = "STRef"; show SFArray = "STArray"; show SFArrayStr = "STArray-Str"
  show SFVec = "STVec"; show SFVecGrow = "STVec-grow"; show SFTable = "STTable"
  show SFBitSet = "STBitSet"; show SFBitSetOps = "STBitSet-ops"

public export
Finite STFeat where
  count = 8
  toFin SFRef = 0; toFin SFArray = 1; toFin SFArrayStr = 2; toFin SFVec = 3
  toFin SFVecGrow = 4; toFin SFTable = 5; toFin SFBitSet = 6; toFin SFBitSetOps = 7
  fromFin 0 = SFRef; fromFin 1 = SFArray; fromFin 2 = SFArrayStr; fromFin 3 = SFVec
  fromFin 4 = SFVecGrow; fromFin 5 = SFTable; fromFin 6 = SFBitSet; fromFin 7 = SFBitSetOps
  toFrom SFRef = Refl; toFrom SFArray = Refl; toFrom SFArrayStr = Refl; toFrom SFVec = Refl
  toFrom SFVecGrow = Refl; toFrom SFTable = Refl; toFrom SFBitSet = Refl; toFrom SFBitSetOps = Refl
  fromTo 0 = Refl; fromTo 1 = Refl; fromTo 2 = Refl; fromTo 3 = Refl
  fromTo 4 = Refl; fromTo 5 = Refl; fromTo 6 = Refl; fromTo 7 = Refl

public export
Eq STFeat where
  a == b = finiteEq a b

public export
data STCmd
  = CmdRefWrite   Int
  | CmdRefMod     Int
  | CmdRefRead
  | CmdArrWrite   Nat Int
  | CmdArrMod     Nat Int
  | CmdArrSwap    Nat Nat
  | CmdArrRead    Nat
  | CmdArrStrWr   Nat Int      -- writes runtime heap string `"a" ++ show (seed + v)`
  | CmdArrStrRd   Nat
  | CmdVecPush    Int
  | CmdVecPop
  | CmdVecWrite   Nat Int
  | CmdVecRead    Nat
  | CmdVecClear
  | CmdVecStrPush Int
  | CmdVecStrPop
  | CmdTblInsert  Nat Int
  | CmdTblDelete  Nat
  | CmdTblLookup  Nat
  | CmdTblMod     Nat (Maybe Int)
  | CmdTblClear
  | CmdTblStrIns  Nat Int
  | CmdTblStrDel  Nat
  | CmdBsSet      Bool Nat     -- False => bsA, True => bsB
  | CmdBsClear    Bool Nat
  | CmdBsTest     Bool Nat
  | CmdBsUnion                 -- bsA |= bsB (also logs changed bool + count)
  | CmdBsIntersect             -- bsA &= bsB (logs count + isEmpty)

public export
Show STCmd where
  show (CmdRefWrite v)    = "ref:=" ++ show v
  show (CmdRefMod d)      = "ref+=" ++ show d
  show CmdRefRead         = "ref?"
  show (CmdArrWrite i v)  = "arr[" ++ show i ++ "]:=" ++ show v
  show (CmdArrMod i d)    = "arr[" ++ show i ++ "]+=" ++ show d
  show (CmdArrSwap i j)   = "arr.swap(" ++ show i ++ "," ++ show j ++ ")"
  show (CmdArrRead i)     = "arr[" ++ show i ++ "]?"
  show (CmdArrStrWr i v)  = "sarr[" ++ show i ++ "]:=" ++ show v
  show (CmdArrStrRd i)    = "sarr[" ++ show i ++ "]?"
  show (CmdVecPush v)     = "vec.push(" ++ show v ++ ")"
  show CmdVecPop          = "vec.pop"
  show (CmdVecWrite i v)  = "vec[" ++ show i ++ "]:=" ++ show v
  show (CmdVecRead i)     = "vec[" ++ show i ++ "]?"
  show CmdVecClear        = "vec.clear"
  show (CmdVecStrPush v)  = "svec.push(" ++ show v ++ ")"
  show CmdVecStrPop       = "svec.pop"
  show (CmdTblInsert k v) = "tbl[" ++ show k ++ "]:=" ++ show v
  show (CmdTblDelete k)   = "tbl.del(" ++ show k ++ ")"
  show (CmdTblLookup k)   = "tbl[" ++ show k ++ "]?"
  show (CmdTblMod k mv)   = "tbl.mod(" ++ show k ++ "," ++ show mv ++ ")"
  show CmdTblClear        = "tbl.clear"
  show (CmdTblStrIns k v) = "stbl[" ++ show k ++ "]:=" ++ show v
  show (CmdTblStrDel k)   = "stbl.del(" ++ show k ++ ")"
  show (CmdBsSet b i)     = (if b then "bsB" else "bsA") ++ ".set(" ++ show i ++ ")"
  show (CmdBsClear b i)   = (if b then "bsB" else "bsA") ++ ".clr(" ++ show i ++ ")"
  show (CmdBsTest b i)    = (if b then "bsB" else "bsA") ++ ".tst(" ++ show i ++ ")"
  show CmdBsUnion         = "bsA|=bsB"
  show CmdBsIntersect     = "bsA&=bsB"

public export
record STProg where
  constructor MkSTProg
  seedInput : Int
  arrLen    : Nat      -- 1..8
  bsBits    : Nat      -- 65..135 (crosses 64-bit word boundary!)
  cmds      : List STCmd

public export
Show STProg where
  show p = "STProg(seed=" ++ show p.seedInput ++ ", arrLen=" ++ show p.arrLen
        ++ ", bsBits=" ++ show p.bsBits ++ ", cmds=" ++ show (length p.cmds) ++ ": "
        ++ fastConcat (intersperse "; " (map show p.cmds)) ++ ")"
