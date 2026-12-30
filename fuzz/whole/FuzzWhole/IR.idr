-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed IRs and closed `Finite` swarm vocabularies for whole-program model-oracle fuzzing.
module FuzzWhole.IR

import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import Test.Search.Finite

%default total

public export
record Tag (0 tag : Type) (n : Nat) where
  constructor MkTag
  idx : Fin n

public export
{0 tag : Type} -> {0 n : Nat} -> Eq (Tag tag n) where
  a == b = a.idx == b.idx

public export
{0 tag : Type} -> {n : Nat} -> Finite (Tag tag n) where
  count = n
  toFin = (.idx)
  fromFin = MkTag
  toFrom (MkTag _) = Refl
  fromTo _ = Refl

------------------------------------------------------------------------------
-- 1. Primitive Semantics IR (`PrimProg`)
------------------------------------------------------------------------------

public export data PrimTag : Type where
public export PrimFeat : Type; PrimFeat = Tag PrimTag 10

public export
Show (Tag PrimTag 10) where
  show (MkTag i) = index i ["Int", "Int64", "Bits8", "Bits32", "Bits64", "Integer", "Nat", "Double", "Char", "String"]

public export
pfInt, pfInt64, pfBits8, pfBits32, pfBits64, pfInteger, pfNat, pfDouble, pfChar, pfString : PrimFeat
pfInt = MkTag 0; pfInt64 = MkTag 1; pfBits8 = MkTag 2; pfBits32 = MkTag 3; pfBits64 = MkTag 4
pfInteger = MkTag 5; pfNat = MkTag 6; pfDouble = MkTag 7; pfChar = MkTag 8; pfString = MkTag 9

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

public export
data DblOp = DAdd | DSub | DMul | DHalf | DFloor | DCeil | DTrunc | DLt | DEq

public export
Show DblOp where
  show DAdd = "+"; show DSub = "-"; show DMul = "*"; show DHalf = "/2"
  show DFloor = "floor"; show DCeil = "ceil"; show DTrunc = "trunc"; show DLt = "<"; show DEq = "=="

public export data Utf8Tag : Type where
public export Utf8Atom : Type; Utf8Atom = Tag Utf8Tag 8

public export
atomCodepoint : Utf8Atom -> Integer
atomCodepoint a = index a.idx [97, 90, 48, 233, 955, 8364, 20013, 128512]

public export
atomChar : Utf8Atom -> Char
atomChar = chr . cast . atomCodepoint

public export
atomUtf8Bytes : Utf8Atom -> Nat
atomUtf8Bytes a = index a.idx [1, 1, 1, 2, 2, 3, 3, 4]

public export
data StrOp = SLen | SByteLen | SAppend | SReverse | SSubstr Nat Nat | SIndex Nat | SCons Utf8Atom | SHeadTail | SCmp

public export
Show StrOp where
  show SLen = "length"; show SByteLen = "byteLen"; show SAppend = "++"
  show SReverse = "reverse"; show (SSubstr o l) = "substr(" ++ show o ++ "," ++ show l ++ ")"
  show (SIndex i) = "index(" ++ show i ++ ")"; show (SCons a) = "cons(" ++ show (atomCodepoint a) ++ ")"
  show SHeadTail = "head-tail"; show SCmp = "cmp"

public export
data BitsWidth = BW8 | BW32 | BW64

public export
bitsWidthNat : BitsWidth -> Nat
bitsWidthNat BW8 = 8; bitsWidthNat BW32 = 32; bitsWidthNat BW64 = 64

public export
Show BitsWidth where
  show BW8 = "Bits8"; show BW32 = "Bits32"; show BW64 = "Bits64"

public export
data PrimItem
  = ItemSigned   Bool      SignedOp   Integer Integer
  | ItemUnsigned BitsWidth UnsignedOp Integer Integer
  | ItemInteger  BigOp     Integer    Integer
  | ItemNat      NatOp     Nat        Nat
  | ItemDouble   DblOp     Integer    Integer
  | ItemChar     Integer   Integer
  | ItemString   StrOp     (List Utf8Atom) (List Utf8Atom)

public export
primItemFeat : PrimItem -> PrimFeat
primItemFeat (ItemSigned False _ _ _)     = pfInt
primItemFeat (ItemSigned True _ _ _)      = pfInt64
primItemFeat (ItemUnsigned BW8 _ _ _)     = pfBits8
primItemFeat (ItemUnsigned BW32 _ _ _)    = pfBits32
primItemFeat (ItemUnsigned BW64 _ _ _)    = pfBits64
primItemFeat (ItemInteger _ _ _)          = pfInteger
primItemFeat (ItemNat _ _ _)              = pfNat
primItemFeat (ItemDouble _ _ _)           = pfDouble
primItemFeat (ItemChar _ _)               = pfChar
primItemFeat (ItemString _ _ _)           = pfString

public export
Show PrimItem where
  show (ItemSigned is64 op a b) = (if is64 then "Int64" else "Int") ++ "(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemUnsigned w op a b)  = show w ++ "(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemInteger op a b)     = "Integer(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemNat op a b)         = "Nat(" ++ show op ++ " " ++ show a ++ " " ++ show b ++ ")"
  show (ItemDouble op a b)      = "Double(" ++ show op ++ " " ++ show a ++ "/4 " ++ show b ++ "/4)"
  show (ItemChar a b)           = "Char(" ++ show a ++ ", " ++ show b ++ ")"
  show (ItemString op a b)      = "String(" ++ show op ++ " len=" ++ show (length a) ++ "," ++ show (length b) ++ ")"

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

public export data AdtTag : Type where
public export AdtFeat : Type; AdtFeat = Tag AdtTag 8

public export
Show (Tag AdtTag 8) where
  show (MkTag i) = index i ["sum-tree", "wide-rec", "closure", "closure-unused", "trmc-map", "trmc-filter", "shared-update", "unique-reuse"]

public export
afSumTree, afWideRec, afClosure, afClosureUnused, afTRMCMap, afTRMCFilter, afSharedUpdate, afUniqueReuse : AdtFeat
afSumTree = MkTag 0; afWideRec = MkTag 1; afClosure = MkTag 2; afClosureUnused = MkTag 3
afTRMCMap = MkTag 4; afTRMCFilter = MkTag 5; afSharedUpdate = MkTag 6; afUniqueReuse = MkTag 7

public export
data TreeSpec = TLeaf Int Nat | TUnary Nat TreeSpec | TBranch Int Nat TreeSpec TreeSpec

public export
Show TreeSpec where
  show (TLeaf v k)       = "L(" ++ show v ++ "," ++ show k ++ ")"
  show (TUnary k t)      = "U(" ++ show k ++ "," ++ show t ++ ")"
  show (TBranch v k l r) = "B(" ++ show v ++ "," ++ show k ++ "," ++ show l ++ "," ++ show r ++ ")"

public export
data AdtScene
  = SceneSumTree      TreeSpec Int
  | SceneWideRec      Int Int Int Bool
  | SceneClosure      Int Int Nat
  | SceneTRMCList     (List Int) Int Bool
  | SceneSharedUnique (List Int) Int Int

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

public export data STTag : Type where
public export STFeat : Type; STFeat = Tag STTag 8

public export
Show (Tag STTag 8) where
  show (MkTag i) = index i ["STRef", "STArray", "STArray-Str", "STVec", "STVec-grow", "STTable", "STBitSet", "STBitSet-ops"]

public export
sfRef, sfArray, sfArrayStr, sfVec, sfVecGrow, sfTable, sfBitSet, sfBitSetOps : STFeat
sfRef = MkTag 0; sfArray = MkTag 1; sfArrayStr = MkTag 2; sfVec = MkTag 3
sfVecGrow = MkTag 4; sfTable = MkTag 5; sfBitSet = MkTag 6; sfBitSetOps = MkTag 7

public export
data STCmd
  = CmdRefWrite Int | CmdRefMod Int | CmdRefRead
  | CmdArrWrite Nat Int | CmdArrMod Nat Int | CmdArrSwap Nat Nat | CmdArrRead Nat
  | CmdArrStrWr Nat Int | CmdArrStrRd Nat
  | CmdVecPush Int | CmdVecPop | CmdVecWrite Nat Int | CmdVecRead Nat | CmdVecClear
  | CmdVecStrPush Int | CmdVecStrPop
  | CmdTblInsert Nat Int | CmdTblDelete Nat | CmdTblLookup Nat | CmdTblMod Nat (Maybe Int) | CmdTblClear
  | CmdTblStrIns Nat Int | CmdTblStrDel Nat
  | CmdBsSet Bool Nat | CmdBsClear Bool Nat | CmdBsTest Bool Nat | CmdBsUnion | CmdBsIntersect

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
  arrLen    : Nat
  bsBits    : Nat
  cmds      : List STCmd

public export
Show STProg where
  show p = "STProg(seed=" ++ show p.seedInput ++ ", arrLen=" ++ show p.arrLen
        ++ ", bsBits=" ++ show p.bsBits ++ ", cmds=" ++ show (length p.cmds) ++ ": "
        ++ fastConcat (intersperse "; " (map show p.cmds)) ++ ")"
