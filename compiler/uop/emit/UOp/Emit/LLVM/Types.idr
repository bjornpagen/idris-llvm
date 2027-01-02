-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Core LLVM 24 text-IR emitter types, zero-alloc typed LLVM IR types/values,
||| flat O(1) `Linear.ST` basic-block/PHI function buffer with closed one-shot
||| dead-block pruning, and split `ModCtx` / `EmitCtx` / `FnCtx` emission contexts.
module UOp.Emit.LLVM.Types
import Control.Monad.Identity

import Array
import Data.Bits
import Data.Buffer
import Data.DPair
import Data.Fin
import Data.List
import Data.List1
import Data.List.Elem
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import Decidable.Equality
import Linear.ST
import Linear.String.Iterator as StrIter
import UOp.Arena
import UOp.Bits
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Shard
import public UOp.Emit.Stack
import UOp.Op
import UOp.ExtSym
import UOp.TargetProofs
import UOp.Literal
import UOp.Types
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Pass.Pipeline
import UOp.Pass.STTables
import UOp.Props
import public UOp.Pass.Tail.Loop

%hide Prelude.(>>)
%hide StrIter.unpack
%default total

-- 2. Closed LLVM IR Type & Value Representations

public export
data LlvmTy = LVoid | LPtr | LInt Nat | LF16 | LBF16 | LF32 | LF64 | LVec Nat LlvmTy | LArray Nat LlvmTy | LStruct Bool (List LlvmTy)

mutual
  public export
  showLlvmTy : LlvmTy -> String
  showLlvmTy LVoid      = "void"
  showLlvmTy LPtr       = "ptr"
  showLlvmTy (LInt 1)   = "i1"
  showLlvmTy (LInt 8)   = "i8"
  showLlvmTy (LInt 16)  = "i16"
  showLlvmTy (LInt 32)  = "i32"
  showLlvmTy (LInt 64)  = "i64"
  showLlvmTy (LInt 128) = "i128"
  showLlvmTy (LInt bw)  = "i" ++ show bw
  showLlvmTy LF16       = "half"
  showLlvmTy LBF16      = "bfloat"
  showLlvmTy LF32       = "float"
  showLlvmTy LF64       = "double"
  showLlvmTy (LVec n el) = "<" ++ show n ++ " x " ++ showLlvmTy el ++ ">"
  showLlvmTy (LArray n el) = "[" ++ show n ++ " x " ++ showLlvmTy el ++ "]"
  showLlvmTy (LStruct False fs) = "{ " ++ showLlvmTyList fs ++ " }"
  showLlvmTy (LStruct True  fs) = "<{ " ++ showLlvmTyList fs ++ " }>"

  showLlvmTyList : List LlvmTy -> String
  showLlvmTyList []        = ""
  showLlvmTyList [x]       = showLlvmTy x
  showLlvmTyList (x :: xs) = showLlvmTy x ++ ", " ++ showLlvmTyList xs

mutual
  eqLlvmTy : LlvmTy -> LlvmTy -> Bool
  eqLlvmTy LVoid           LVoid           = True
  eqLlvmTy LPtr            LPtr            = True
  eqLlvmTy (LInt a)        (LInt b)        = a == b
  eqLlvmTy LF16            LF16            = True
  eqLlvmTy LBF16           LBF16           = True
  eqLlvmTy LF32            LF32            = True
  eqLlvmTy LF64            LF64            = True
  eqLlvmTy (LVec n1 e1)    (LVec n2 e2)    = n1 == n2 && eqLlvmTy e1 e2
  eqLlvmTy (LArray n1 e1)  (LArray n2 e2)  = n1 == n2 && eqLlvmTy e1 e2
  eqLlvmTy (LStruct p1 f1) (LStruct p2 f2) = p1 == p2 && eqLlvmTyList f1 f2
  eqLlvmTy _               _               = False

  eqLlvmTyList : List LlvmTy -> List LlvmTy -> Bool
  eqLlvmTyList []        []        = True
  eqLlvmTyList (x :: xs) (y :: ys) = eqLlvmTy x y && eqLlvmTyList xs ys
  eqLlvmTyList _         _         = False

public export
Show LlvmTy where show = showLlvmTy

public export
Eq LlvmTy where (==) = eqLlvmTy

public export lVoid, lPtr, lI1, lI8, lI16, lI32, lI64, lF16, lBF16, lF32, lF64, lBuilderTy : LlvmTy
lVoid = LVoid; lPtr = LPtr; lI1 = LInt 1; lI8 = LInt 8; lI16 = LInt 16; lI32 = LInt 32; lI64 = LInt 64
lF16 = LF16; lBF16 = LBF16; lF32 = LF32; lF64 = LF64
lBuilderTy = LStruct False [lPtr, lI64, lI64, lI64]

public export
llvmIntBits : LlvmTy -> Maybe Nat
llvmIntBits (LInt bw) = Just bw
llvmIntBits _         = Nothing

public export
llvmIntrSuffix : LlvmTy -> String
llvmIntrSuffix LF64      = "f64"
llvmIntrSuffix LF32      = "f32"
llvmIntrSuffix LF16      = "f16"
llvmIntrSuffix LBF16     = "bf16"
llvmIntrSuffix (LInt bw) = "i" ++ show bw
llvmIntrSuffix LPtr        = "p0"
llvmIntrSuffix (LVec n el) = "v" ++ show n ++ llvmIntrSuffix el
llvmIntrSuffix t           = showLlvmTy t

||| Single physical pointer facts alias directly from `UOp.Pass.Layout`.
public export
PtrFacts : Type
PtrFacts = PtrPhysicalFacts

emptyPtrFacts : PtrFacts
emptyPtrFacts = MkPtrPhysicalFacts False 0 0

scalarLlvmTy : Ty -> LlvmTy
scalarLlvmTy TUnit = lI8; scalarLlvmTy TBool = lI1; scalarLlvmTy (TInt w _) = LInt (widthBits w)
scalarLlvmTy TF64 = lF64; scalarLlvmTy TF32 = lF32; scalarLlvmTy TF16 = lF16; scalarLlvmTy TBF16 = lBF16
scalarLlvmTy TF8E4M3 = lI8; scalarLlvmTy TF8E5M2 = lI8; scalarLlvmTy (TPacked4 _) = lI8
scalarLlvmTy TChar = lI32; scalarLlvmTy (TFin b) = LInt (widthBits (finBoundWidth b))
scalarLlvmTy TBig = lI64; scalarLlvmTy TBuilder = lBuilderTy; scalarLlvmTy (TProd []) = lI8
scalarLlvmTy _ = lPtr

||| Linear O(total bytes) string join via `fastConcat` (avoids quadratic `joinBy`).
public export
fastJoinBy : String -> List String -> String
fastJoinBy _   []        = ""
fastJoinBy _   [x]       = x
fastJoinBy sep (x :: xs) = fastConcat (x :: go xs)
  where
    go : List String -> List String
    go []        = []
    go (y :: ys) = sep :: y :: go ys

public export
fmtAttrs : List (Bool, String) -> String
fmtAttrs = fastJoinBy " " . map snd . filter fst

||| Sum-indexed LLVM physical types and pointer facts sealed to the exact
||| `LayoutTable` and `SumOrder`. Private constructor forbids forging from a
||| generic `Vector` or `SealedSumVec`.
export
data PhysSumTable : {0 tbl : LayoutTable} -> (0 order : SumOrder tbl) -> Type where
  MkPhysSumTable : {0 tbl : LayoutTable} -> {0 order : SumOrder tbl} ->
                   SealedSumVec tbl (LlvmTy, PtrFacts) -> PhysSumTable order

export
picPieFlags : Nat -> (String, List (Nat, String))
picPieFlags base =
  ( "!llvm.module.flags = !{!" ++ show base ++ ", !" ++ show (S base) ++ "}"
  , [(base, "!{i32 8, !\"PIC Level\", i32 2}"), (S base, "!{i32 7, !\"PIE Level\", i32 2}")] )

-- Single recursive Ty -> LlvmTy translator shared by `resolvePhysTy` and `buildPhysSumTable`.
translateLlvmTyM : Monad m => (Nat -> m (Either VerifyError LlvmTy)) -> Ty -> m (Either VerifyError LlvmTy)
translateLlvmTyM onSum = go
  where
    mutual
      go : Ty -> m (Either VerifyError LlvmTy)
      go (TSum sid) = onSum sid
      go (TVec n el) = map (map (LVec n)) (go el)
      go (TProd els@(_ :: _)) = map (map (LStruct False)) (goList els)
      go ty = pure (Right (scalarLlvmTy ty))
      goList : List Ty -> m (Either VerifyError (List LlvmTy))
      goList [] = pure (Right [])
      goList (t :: ts) = do
        Right lt <- go t | Left e => pure (Left e)
        map (map (lt ::)) (goList ts)

translateLlvmTyListM : Monad m => (Nat -> m (Either VerifyError LlvmTy)) -> List Ty -> m (Either VerifyError (List LlvmTy))
translateLlvmTyListM _ [] = pure (Right [])
translateLlvmTyListM onSum (t :: ts) = do
  Right lt <- translateLlvmTyM onSum t | Left e => pure (Left e)
  map (map (lt ::)) (translateLlvmTyListM onSum ts)

||| Single-lookup physical type and pointer-fact resolver bound to `phys`.
||| Reads cached recursive `PtrFacts` directly for `TSum` (no recomputation).
export
resolvePhysTy : PhysSumTable order -> Ty -> Either VerifyError (LlvmTy, PtrFacts)
resolvePhysTy (MkPhysSumTable sv) (TSum sid) =
  maybe (Left (ErrOpenType (TSum sid))) Right (lookupSealedSum sv sid)
resolvePhysTy (MkPhysSumTable sv) ty = do
  let tbl = sealedSumTable sv
  lt <- runIdentity (translateLlvmTyM (\sid => Id $ maybe (Left (ErrOpenType (TSum sid))) (Right . Builtin.fst) (lookupSealedSum sv sid)) ty)
  Right (lt, fromMaybe emptyPtrFacts (ptrFactsForTy tbl ty))

||| Single-lookup physical type, pointer facts, and LLVM attributes (avoids
||| re-resolving the same `TSum` slot for attributes).
export
resolvePhysSlot : PhysSumTable order -> Ty -> Either VerifyError (LlvmTy, PtrFacts, String)
resolvePhysSlot phys@(MkPhysSumTable sv) ty = do
  (lty, pf) <- resolvePhysTy phys ty
  let attrs = case lty of
        LPtr => fmtAttrs
          [ (pf.nonNull, "nonnull")
          , (pf.align > 1, "align " ++ show pf.align)
          , (pf.derefBytes > 0, "dereferenceable(" ++ show pf.derefBytes ++ ")") ]
        LInt bw => case intRangeForTy (sealedSumTable sv) ty of
          Just (w, hi) => if widthBits w == bw then "range(i" ++ show bw ++ " 0, " ++ show hi ++ ")" else ""
          Nothing => ""
        _ => ""
  Right (lty, pf, attrs)

export
buildPhysSumTable : (tbl : LayoutTable) -> (order : SumOrder tbl) -> Either VerifyError (PhysSumTable order)
buildPhysSumTable tbl order = runST (\s => do
  res <- foldSumOrderST order (lPtr, emptyPtrFacts) (\readSlot, fi => do
    let si = index1 tbl.bySlot fi
        onSum : Nat -> ST s (Either VerifyError LlvmTy)
        onSum sid = case slotOfSum tbl sid of
          Just sl => Right . Builtin.fst <$> readSlot sl
          Nothing => pure (Left (ErrOpenType (TSum sid)))
        readLT = translateLlvmTyM onSum
        readLTList = translateLlvmTyListM onSum
    eLt <- case si.repr of
      Zero                              => pure (Right lI8)
      ScalarBits w _                    => pure (Right (LInt (widthBits w)))
      NullablePtr _ _ (PPDirect _ _ ty) => pure (Right (if nullOptionIsInt64 ty then lI64 else lPtr))
      InlineUnion UTNone [(_, ty)] _    => readLT ty
      InlineUnion UTNone slots _        => map (map (LStruct False)) (readLTList (map snd slots))
      InlineUnion (UTOption _ _) ss _   => map (map (LStruct False . (lI8 ::))) (readLTList (map snd ss))
      InlineUnion (UTEither True) ((_, t0) :: _) _ => map (map (\et => LStruct False [lI8, et])) (readLT t0)
      InlineUnion (UTEither False) [(_, t0), (_, t1)] _ => do
        Right lt0 <- readLT t0 | Left e => pure (Left e)
        map (map (\lt1 => LStruct False [lI8, lt0, lt1])) (readLT t1)
      _                                 => pure (Right lPtr)
    case eLt of
      Left e   => pure (Left e)
      Right lt => case si.repr of
        NullablePtr _ _ (PPDirect _ _ (TSum inner)) => case slotOfSum tbl inner of
          Just sl => do
            (_, innerPf) <- readSlot sl
            pure (Right (lt, MkPtrPhysicalFacts False innerPf.align 0))
          Nothing => pure (Left (ErrOpenType (TSum inner)))
        _ => pure (Right (lt, fromMaybe emptyPtrFacts (ptrFactsForTy tbl (TSum si.sumId)))))
  pure (map (MkPhysSumTable . sealSumVec tbl) res))

public export
data ValKind = VKReg | VKConst | VKConstInt Integer

public export
record LlvmVal where
  constructor MkLlvmVal
  ty   : LlvmTy
  repr : String
  kind : ValKind

public export
showTypedVal : LlvmVal -> String
showTypedVal v = showLlvmTy v.ty ++ " " ++ v.repr

public export
mkReg : LlvmTy -> String -> LlvmVal
mkReg t r = MkLlvmVal t r VKReg

public export
mkConst : LlvmTy -> String -> LlvmVal
mkConst t r = MkLlvmVal t r VKConst

public export
mkConstInt : Nat -> Integer -> LlvmVal
mkConstInt b n = MkLlvmVal (LInt b) (show n) (VKConstInt n)

public export unitVal, nullPtr : LlvmVal
unitVal = mkConstInt 8 0
nullPtr = mkConst lPtr "null"

public export
nullOptionVal : Ty -> LlvmVal
nullOptionVal pty = if nullOptionIsInt64 pty then mkConstInt 64 bigNullSentinel else nullPtr

public export
zeroVal : LlvmTy -> LlvmVal
zeroVal LPtr      = nullPtr
zeroVal (LInt bw) = mkConstInt bw 0
zeroVal t         = mkConst t "zeroinitializer"

public export
boolVal : Bool -> LlvmVal
boolVal b = MkLlvmVal lI1 (if b then "true" else "false") (VKConstInt (if b then 1 else 0))

public export
ci32 : Nat -> LlvmVal
ci32 n = mkConstInt 32 (cast n)

public export
ci64 : Nat -> LlvmVal
ci64 n = mkConstInt 64 (cast n)

public export
ci64Signed : Integer -> LlvmVal
ci64Signed n = mkConstInt 64 n

public export
isConstVal : LlvmVal -> Bool
isConstVal v = case v.kind of VKReg => False; _ => True

public export
asConstInt : LlvmVal -> Maybe Integer
asConstInt v = case v.kind of VKConstInt n => Just n; _ => Nothing

public export
hexNibble : Bits8 -> Char
hexNibble n = if n < 10 then chr (ord '0' + cast n) else chr (ord 'A' + cast (n - 10))

isBareIdentChar : Bool -> Char -> Bool
isBareIdentChar first c =
  let o = ord c
  in (o >= 97 && o <= 122) || (o >= 65 && o <= 90)
     || c == '_' || c == '.' || c == '$' || c == '-'
     || (not first && o >= 48 && o <= 57)

encodeUtf8Char : Char -> List Bits8
encodeUtf8Char c =
  let cp = the Bits32 (cast (ord c))
  in if cp <= 0x7F then [cast cp]
     else if cp <= 0x7FF then [cast (0xC0 .|. shiftR cp 6), cast (0x80 .|. (cp .&. 0x3F))]
     else if cp <= 0xFFFF then [cast (0xE0 .|. shiftR cp 12), cast (0x80 .|. (shiftR cp 6 .&. 0x3F)), cast (0x80 .|. (cp .&. 0x3F))]
     else [cast (0xF0 .|. shiftR cp 18), cast (0x80 .|. (shiftR cp 12 .&. 0x3F)), cast (0x80 .|. (shiftR cp 6 .&. 0x3F)), cast (0x80 .|. (cp .&. 0x3F))]

public export
utf8Bytes : String -> List Bits8
utf8Bytes = concatMap encodeUtf8Char . unpack

-- LLVM escapes bytes. Use the same UTF-8 spelling in symbols and literals.
public export
escapeBytes : List Bits8 -> String
escapeBytes = pack . concatMap escape
  where
    escape : Bits8 -> List Char
    escape b = if b >= 0x20 && b < 0x7F && b /= 0x22 && b /= 0x5C
      then [chr (cast b)]
      else ['\\', hexNibble (shiftR b 4), hexNibble (b .&. 15)]

needsLlvmEscape : String -> Nat -> Int -> Bool
needsLlvmEscape _ Z _ = False
needsLlvmEscape s (S k) i =
  let o = ord (StrIter.strCharAt s i)
  in (o < 0x20 || o >= 0x7F || o == 0x22 || o == 0x5C) || needsLlvmEscape s k (i + 1)

public export
escapeLlvmString : String -> String
escapeLlvmString s =
  let n : Int = prim__strLength s
  in if stringByteLength s == n && not (needsLlvmEscape s (cast n) 0)
       then s
       else escapeBytes (utf8Bytes s)

export
formatModuleHeader : ConcreteTarget -> String -> String
formatModuleHeader tid srcName = fastUnlines
  [ "source_filename = \"" ++ escapeLlvmString srcName ++ "\""
  , "target datalayout = \"" ++ targetDataLayout tid ++ "\""
  , "target triple = \"" ++ targetTriple tid ++ "\"" ]


isBareLlvmIdent : String -> Bool
isBareLlvmIdent s =
  let n : Int = prim__strLength s
  in stringByteLength s == n && go (cast n) 0
  where
    go : Nat -> Int -> Bool
    go Z _ = True
    go (S k) i = isBareIdentChar (i == 0) (StrIter.strCharAt s i) && go k (i + 1)

public export
llvmIdent : String -> String
llvmIdent s =
  if s == "" then "\"\""
  else if isBareLlvmIdent s then s
  else "\"" ++ escapeLlvmString s ++ "\""

public export
llvmGlobalRef : String -> String
llvmGlobalRef s = "@" ++ llvmIdent s

-- 3. Conventions, Extern Declarations & Function Signature Summary

public export
data FnLinkage = LinkInternal | LinkHidden | LinkOnceODR | LinkExported

public export
showLinkage : FnLinkage -> Bool -> String
showLinkage LinkInternal dso = if dso then "internal dso_local " else "internal "
showLinkage LinkHidden   dso = if dso then "dso_local hidden " else "hidden "
showLinkage LinkOnceODR  dso = if dso then "linkonce_odr dso_local hidden " else "linkonce_odr hidden "
showLinkage LinkExported dso = if dso then "dso_local " else ""

||| Required C-ABI attributes. Kept separate from declaration-only
||| attributes so call sites keep `sret`, `zeroext` and `signext` and never receive
||| `allocptr`, `readonly`, `captures(none)`, `noalias`, `dereferenceable`, or `range`.
public export
data AbiExt = ExtNone | ExtZExt | ExtSExt | ExtSRet LlvmTy

public export
Eq AbiExt where
  ExtNone == ExtNone = True
  ExtZExt == ExtZExt = True
  ExtSExt == ExtSExt = True
  (ExtSRet t) == (ExtSRet u) = t == u
  _       == _       = False

public export
showAbiExt : AbiExt -> String
showAbiExt ExtNone = ""
showAbiExt ExtZExt = "zeroext"
showAbiExt ExtSExt = "signext"
showAbiExt (ExtSRet t) = "sret(" ++ showLlvmTy t ++ ")"

public export
rustExtToAbi : RustExtension -> AbiExt
rustExtToAbi RustPlain      = ExtNone
rustExtToAbi RustZeroExt    = ExtZExt
rustExtToAbi RustSignExt    = ExtSExt
rustExtToAbi RustRawSlice   = ExtNone
rustExtToAbi RustBufferCell = ExtNone

public export
record AbiSlot where
  constructor MkAbiSlot
  ty        : LlvmTy
  abiExt    : AbiExt
  declAttrs : String

public export
Eq AbiSlot where
  a == b = a.ty == b.ty && a.abiExt == b.abiExt && a.declAttrs == b.declAttrs

public export ParamAbi, RetAbi : Type
ParamAbi = AbiSlot; RetAbi = AbiSlot

public export plainAbi : LlvmTy -> AbiSlot
plainAbi t = MkAbiSlot t ExtNone ""

fmtExtAttr : AbiExt -> String -> String
fmtExtAttr ext decl = fmtAttrs [(ext /= ExtNone, showAbiExt ext), (decl /= "", decl)]

public export
formatDeclRet : RetAbi -> String
formatDeclRet r = let a = fmtExtAttr r.abiExt r.declAttrs in (if a == "" then "" else a ++ " ") ++ showLlvmTy r.ty

public export
formatCallRet : RetAbi -> String
formatCallRet r = let e = showAbiExt r.abiExt in (if e == "" then "" else e ++ " ") ++ showLlvmTy r.ty

public export
formatDeclParam : ParamAbi -> String -> String
formatDeclParam p name =
  let a = fmtExtAttr p.abiExt p.declAttrs
  in showLlvmTy p.ty ++ (if a == "" then "" else " " ++ a) ++ (if name == "" then "" else " " ++ name)

||| Check physical operand type against declared `ParamAbi` and emit ONLY the
||| required ABI extension (`zeroext`/`signext`), never declaration-only attrs.
public export
formatCallArg : ParamAbi -> LlvmVal -> Either () String
formatCallArg p v =
  if p.ty /= v.ty then Left ()
  else let e = showAbiExt p.abiExt
       in Right (showLlvmTy p.ty ++ (if e == "" then " " else " " ++ e ++ " ") ++ v.repr)

||| Optimization tier for an emitted LLVM function.
||| Separates hot execution paths from cold overflow and size-sensitive dispatchers/releases.
public export
data FnOptTier = OptHot | OptCold | OptSize | OptColdSize | OptNested FnId UOpId

-- WebAssembly has no tailcc, and on x86-64 it returns only three integers.
export
showCC : HwTarget -> CallConv -> String
showCC _  CCC    = ""
showCC hw CCTail = if isX86Target (hwTargetId hw) || hwBackend hw == BackendWasm64 then "swifttailcc " else "tailcc "

public export
showMemEff : MemEffect -> String
showMemEff MemWrite      = ""
showMemEff MemNone       = "memory(none)"
showMemEff MemRead       = "memory(read)"
showMemEff MemArgMemRead = "memory(argmem: read)"

public export
record ExternDecl where
  constructor MkExternDecl
  name     : String
  ret      : RetAbi
  params   : List ParamAbi
  fnAttrs  : String
  dsoLocal : Bool
  cc       : CallConv

||| Single canonical signature formatter shared by definitions, helpers, and declarations.
formatSig : HwTarget -> FnLinkage -> Bool -> CallConv -> RetAbi -> String -> List (ParamAbi, String) -> String
formatSig hw link dso cc ret globalRef ps =
  showLinkage link dso ++ showCC hw cc ++ formatDeclRet ret ++ " " ++ globalRef
  ++ "(" ++ fastJoinBy ", " (map (uncurry formatDeclParam) ps) ++ ")"

public export
formatFnHeader : HwTarget -> FnLinkage -> CallConv -> RetAbi -> String -> List (ParamAbi, String) -> String
formatFnHeader hw link = formatSig hw link True

||| Number ABI parameters as `%arg0`, `%arg1`, ... for definitions and helpers alike.
export
numberAbiParams : List ParamAbi -> (List (ParamAbi, String), List LlvmVal)
numberAbiParams = go 0
  where
    go : Nat -> List ParamAbi -> (List (ParamAbi, String), List LlvmVal)
    go _ [] = ([], [])
    go i (p :: rest) =
      let nm = "%arg" ++ show i
          (rs, vs) = go (S i) rest
      in ((p, nm) :: rs, mkReg p.ty nm :: vs)

formatExternDecl : HwTarget -> Bool -> Maybe Nat -> ExternDecl -> String
formatExternDecl hw hidden mGrp d =
  "declare " ++ formatSig hw (if hidden then LinkHidden else LinkExported) d.dsoLocal d.cc d.ret
                          (llvmGlobalRef d.name) (map (, "") d.params)
  ++ maybe "" (\g => " #" ++ show g) mGrp

public export
record FnParamSpec where
  constructor MkFnParamSpec
  sourceTy  : Ty
  ownership : OwnershipMode
  abi       : ParamAbi

||| Cached per-function LLVM local attributes and acyclicity computed once in `describeAllFns`.
public export
record LocalFnAttrs where
  constructor MkLocalFnAttrs
  noFree       : Bool
  noSync       : Bool
  mustProgress : Bool
  acyclic      : Bool

public export
tierFnAttrs : FnOptTier -> Bool -> List (Bool, String)
tierFnAttrs tier noInline =
  let isCold  = case tier of OptCold => True; OptColdSize => True; _ => False
      isOptSz = case tier of OptSize => True; OptColdSize => True; _ => False
  in [(isCold, "cold"), (isOptSz, "optsize"), (noInline, "noinline")]

public export
targetBaseFnAttrs : LlvmEmitOptions -> String
targetBaseFnAttrs opts =
  let cpu    = targetCpuFlag opts.target.targetId
      ft     = opts.target.features
      isCpu  = hwBackend opts.target.hw == BackendCpu
      -- Drive BTI/PAC from hardware capabilities so AArch64 Linux matches
      -- `mitigationFlags` and `idris_rt.thin.o` under ThinLTO.
      hasPac = case hwCaps opts.target.hw of
                 CapsCpu c => c.hasPacBti
                 _         => False
      keepFp = isCpu && (opts.target.isDarwin || opts.debugInfo)
  in fmtAttrs
       [ (True, "nounwind")
       , (hasPac, "\"branch-target-enforcement\"")
       -- Instrument surviving bodies after inlining. LLVM places the exit
       -- before musttail transfers, where the caller still owns its frame.
       , (opts.tracy, "\"instrument-function-entry-inlined\"=\"__cyg_profile_func_enter\"")
       , (opts.tracy, "\"instrument-function-exit-inlined\"=\"__cyg_profile_func_exit\"")
       , (opts.tracy, "uwtable \"frame-pointer\"=\"all\"")
       , (keepFp && not opts.tracy, "\"frame-pointer\"=\"non-leaf\"")
       , (hasPac, "\"sign-return-address\"=\"non-leaf\" \"sign-return-address-key\"=\"a_key\"")
       , (cpu /= "", "\"target-cpu\"=\"" ++ cpu ++ "\"")
       , (ft /= "", "\"target-features\"=\"" ++ ft ++ "\"")
       , (True, "\"warn-stack-size\"=\"0\"")
       , (opts.target.prefer256BitVec, "\"prefer-vector-width\"=\"256\"") ]

||| Unified per-function signature computed once in `PlanIndex`, indexed by
||| the exact sealed `UIRModule` whose `fns` contains `fg`.
||| Drives body parameters, return attributes, calling convention, linkage,
||| cross-CGU declarations, worker call checks, and Wasm wrappers.
public export
record FnEmitSig (0 m : UIRModule) where
  constructor Resolved
  graph      : FnGraph
  0 inMod    : Elem graph m.fns
  globalRef  : String
  cc         : CallConv
  ret        : RetAbi
  params     : List FnParamSpec
  optTier    : FnOptTier
  noInline   : Bool
  localAttrs : LocalFnAttrs
  linkage    : FnLinkage

export (.retTy) : FnEmitSig m -> LlvmTy
(.retTy) sig = sig.ret.ty

export
localFnAttrList : LocalFnAttrs -> List (Bool, String)
localFnAttrList a = [(a.noFree, "nofree"), (a.noSync, "nosync"), (a.mustProgress, "mustprogress")]

export
sigToExternDecl : FnEmitSig m -> ExternDecl
sigToExternDecl sig =
  let attrs = fmtAttrs ((True, "nounwind") :: tierFnAttrs sig.optTier sig.noInline ++ localFnAttrList sig.localAttrs)
  in MkExternDecl sig.graph.fnName sig.ret (map (.abi) sig.params) attrs True sig.cc

-- Hot code calls the overflow entry, so that one also stays out of line.
roleTier : FrameRole -> (FnOptTier, Bool)
roleTier Direct   = (OptHot, False)
roleTier Overflow = (OptColdSize, True)
roleTier Shadowed = (OptColdSize, False)
roleTier Shared   = (OptSize, False)

||| Small-integer C-ABI extension (`zeroext`/`signext`) for a source type on `tp`.
||| Required on BOTH declarations and call sites across every supported target.
cAbiExt : TargetProfile -> Ty -> AbiExt
cAbiExt _ ty = case ty of
  TBool             => ExtZExt
  TInt W8 Unsigned  => ExtZExt
  TInt W8 Signed    => ExtSExt
  TInt W16 Unsigned => ExtZExt
  TInt W16 Signed   => ExtSExt
  TFin b            => case finBoundWidth b of
                         W8  => ExtZExt
                         W16 => ExtZExt
                         _   => ExtNone
  _                 => ExtNone

-- 4. Flat Linear.ST Basic Block, PHI, and Function IR Buffer

||| Terminator line paired with the positions of its CFG successors: an
||| unterminated block cannot carry stray successor edges.
public export
record BlockTerm where
  constructor MkBlockTerm
  line  : String
  succs : List Nat

||| An incoming edge keeps its predecessor's position and label, not the block.
||| A loop's block would otherwise reach itself through its own phi.
public export
record STPhi (0 s : Type) where
  constructor MkSTPhi
  reg      : String
  ty       : LlvmTy
  incoming : STRef s (List (Nat, LlvmVal, String))

public export
record STBlock (0 s : Type) where
  constructor MkSTBlock
  bbId     : Nat
  label    : String
  labelRef : String
  phis     : STRef s (List (STPhi s))
  insts    : STRef s (List String)
  termRef  : STRef s (Maybe BlockTerm)

public export
Eq (STBlock s) where
  a == b = a.bbId == b.bbId

||| Dense O(1) mutable function IR buffer: `blocks[bid]` IS block `bid` in
||| exact creation order. A block and a phi are named by themselves, so an
||| instruction, an edge or a branch cannot name one that does not exist.
record STFnBuf (0 s : Type) where
  constructor MkSTFnBuf
  nextRegRef   : STRef s Nat
  curBlockRef  : STRef s (STBlock s)
  blocks       : STVec s (STBlock s)
  entryAllocas : STRef s (List String)

public export
forEachVecST : STVec s a -> (a -> ST s ()) -> ST s ()
forEachVecST v f = do
  n <- lenSTVec v
  forRangeST 0 n (\i => do mx <- readSTVec v i; whenJustST mx f)

newSTBlock : Nat -> String -> ST s (STBlock s)
newSTBlock bid lbl =
  MkSTBlock bid lbl ("%" ++ lbl) <$> newSTRef [] <*> newSTRef [] <*> newSTRef Nothing

newSTFnBuf : ST s (STFnBuf s)
newSTFnBuf = do
  nr <- newSTRef (the Nat 0)
  bb0 <- newSTBlock 0 "entry"
  cb <- newSTRef bb0
  bs <- newSTVec 8
  ignore (pushSTVec bs bb0)
  as <- newSTRef []
  pure (MkSTFnBuf nr cb bs as)

-- A second operand occurrence retires the candidate, even in the same user.
public export
data CmpUse = UnusedCmp | EqualAt UOpId | UnequalAt UOpId | FusedCmp

||| Reusable per-function lowering scratch tables allocated once per module and
||| cleared on entry and exit of each assigned function.
public export
record FnScratch (0 s : Type) where
  constructor MkFnScratch
  nodeMap      : STMap UOpId s UOpNode
  argMap       : STMap UOpId s BlockArg
  rgnMap       : STMap RegionId s RegionNode
  recipes      : STVec s UOpId
  vals         : STMap UOpId s LlvmVal
  valTrail     : STVec s (UOpId, Maybe LlvmVal)
  scopeDepth   : STRef s Nat
  rgnEntryBB   : STMap RegionId s (STBlock s)
  rgnPhis      : STMap RegionId s (List (STPhi s))
  bfsChildMap  : STMap RegionId s (List RegionId)
  views        : STMap UOpId s StridedView
  bfsQueue     : STVec s RegionId
  comparisons  : STMap UOpId s CmpUse

newFnScratch : ST s (FnScratch s)
newFnScratch = do
  nm <- newSTTable emptyBound
  am <- newSTTable emptyBound
  rm <- newSTTable emptyBound
  recipes <- newSTVec 32
  vs <- newSTTable emptyBound
  vt <- newSTVec 16
  sd <- newSTRef (the Nat 0)
  rb <- newSTTable emptyBound
  rp <- newSTTable emptyBound
  bc <- newSTTable emptyBound
  views <- newSTTable emptyBound
  bq <- newSTVec 32
  pure (MkFnScratch nm am rm recipes vs vt sd rb rp bc views bq !(newSTTable emptyBound))

||| Fold a vector from its last element to its first, emptying it.
export
drainBackST : STVec s a -> (Nat -> a -> b -> ST s b) -> b -> ST s b
drainBackST vec step acc = lenSTVec vec >>= go acc
  where
    go : b -> Nat -> ST s b
    go acc Z = pure acc
    go acc (S k) = case !(popSTVec vec) of
      Just x  => do next <- step k x acc; go next k
      Nothing => go acc k

-- Match the sorted edge multisets. Parallel edges carry one typed SSA value.
matchesPhi : LlvmTy -> List Nat -> List (Nat, LlvmVal, String) -> Bool
matchesPhi _ [] [] = True
matchesPhi ty (p :: ps) ((q, v, lbl) :: rest) =
  let agrees = case rest of [] => True; (r, w, l) :: _ => q /= r || (v.repr == w.repr && lbl == l)
  in p == q && ty == v.ty && agrees && matchesPhi ty ps rest
matchesPhi _ _ _ = False

||| The text of the blocks that the entry reaches. Its pieces are listed from
||| the last to the first, so each is copied once, into the finished text.
renderFnBufST : STFnBuf s -> STRef s (Maybe AdmitError) -> Maybe Nat -> ST s (List String)
renderFnBufST fb errors loc = do
  size <- lenSTVec fb.blocks
  ifST (size == 0) (pure ["\n", "}\n"]) $ do
    incoming <- newSTNatMap {a = List Nat} size
    let reject : AdmitError -> ST s ()
        reject err = modifySTRef errors (<|> Just err)
    -- Visit successors in branch order on the LIFO worklist. Keeping each
    -- arm together avoids long gaps in the live ranges of its captures.
    order <- newSTRef (the (List (STBlock s)) [])
    Right reachedView <- visitOnceCheckedST size [0] (\bid => do
      Just bb <- readSTVec fb.blocks bid | Nothing => pure []
      modifySTRef order (bb ::)
      Just tm <- readSTRef bb.termRef | Nothing => pure []
      foldListST (\todo, dest => do
        consNatMap incoming dest bid
        pure (dest :: todo)) [] tm.succs) | Left bad => reject (ErrUnterminatedBlock ("missing successor #" ++ show bad)) >> pure ["\n", "}\n"]
    let reached = memberVisited reachedView
        ending = maybe "\n" (\lid => ", !dbg !" ++ show lid ++ "\n") loc
        separator = ending ++ "  "
        drain : STRef s (List a) -> ST s (List a)
        drain ref = do rev <- readSTRef ref; writeSTRef ref []; pure rev
        lines : STRef s (List String) -> List String -> ST s (List String)
        lines texts below = foldl (\rest, text => text :: separator :: rest) below <$> drain texts
    blocks <- foldListST (\below, bb => do
      let bid = bb.bbId
      Just term <- readSTRef bb.termRef | Nothing => do reject (ErrUnterminatedBlock bb.label); pure below
      insts <- lines bb.insts (term.line :: ending :: below)
      start <- ifST (bid == 0) (lines fb.entryAllocas insts) (pure insts)
      phis <- foldListST (\rest, pn => do
        edges <- foldListST (\more, edge => do
          known <- reached (fst edge)
          pure (if known then edge :: more else more)) [] !(drain pn.incoming)
        preds <- lookupST incoming bid
        let ordered = sortBy (\a, b => compare (fst a) (fst b)) edges
        let True = maybe False (\ps => matchesPhi pn.ty (sort ps) ordered) preds
          | False => do reject (ErrInvalidPhi bb.label pn.reg); pure rest
        let from = fastJoinBy ", " (map (\(_, v, lbl) => "[ " ++ v.repr ++ ", " ++ lbl ++ " ]") edges)
        pure (pn.reg :: " = phi " :: showLlvmTy pn.ty :: " " :: from :: "\n  " :: rest)) start !(drain bb.phis)
      pure (bb.label :: ":\n  " :: phis)) ["}\n"] !(drain order)
    pure ("\n" :: blocks)

-- 5. Module, Function-Builder, and Per-Function Lowering Contexts (`ModCtx`, `EmitCtx`, `FnCtx`)

-- Entries describe constructors whose storage may be larger than their layout.
-- A raw allocation supplies a count, with no constructor identity.
public export
data UnsizedCells : (0 s : Type) -> Type where
  RawSum : UnsizedCells s
  ReusedCtors : STNatMap s () -> UnsizedCells s

||| Active DWARF v4 LineTablesOnly metadata state for one emitted LLVM module.
||| Bundling all CU/file/type IDs into one record keeps partial debug state unrepresentable.
public export
record DebugCtx (0 s : Type) where
  constructor MkDebugCtx
  cuId        : Nat
  subTyId     : Nat
  defaultFile : Nat
  filePoolRef : STRef s (StrMap Nat)

-- Shards share immutable signatures, single-issuer `SumOrder`, and dense O(1)
-- physical type & pointer-fact vectors. No mutable table escapes indexing.
export
data PlanIndex : {0 opts : LlvmEmitOptions} -> {0 image : Image src opts} ->
                 (0 work : Distribution opts image) -> Type where
  IndexedPlan : {0 image : Image src opts} -> {0 work : Distribution opts image} ->
            (order : SumOrder (emissionLayouts image.result)) ->
            (phys : PhysSumTable order) ->
            FnFacts (Maybe (FnEmitSig (emissionModule image.result))) -> List (Nat, SumUnsizedState) ->
            List (Nat, ReleaseKind) -> Bool -> PlanIndex work

record Buffers (0 s : Type) where
  constructor MkBuffers
  targetBaseAttrs     : String
  unsizedCells        : SumTable s (UnsizedCells s)
  definedSeenRef      : STRef s (StrMap ())
  externSeenRef       : STRef s (StrMap (Bool, ExternDecl))
  externDecls, globals : STVec s String
  helperFns           : STVec s String
  strPoolRef, textPoolRef : STRef s (StrMap String)
  atomPool            : SumTable s (STNatMap s String)
  sumReleaseKnown, sumReleaseChildDone : STBitSet s
  releaseKinds        : SumTable s ReleaseKind
  cafGlobals          : STRef s (StrMap (), List (LlvmVal, Nat))
  mdPoolRef           : STRef s (StrMap Nat)
  mdList              : STVec s String
  debugCtx            : Maybe (DebugCtx s)
  attrGroupMapRef     : STRef s (StrMap Nat)
  attrGroupList       : STVec s String
  uniqueCounterRef    : STRef s Nat
  errRef              : STRef s (Maybe AdmitError)
  scratch             : FnScratch s

-- The graph, layouts and calling conventions are projections of one image.
-- A helper can change linkage without replacing any part of that image.
export
data ModCtx : (0 s : Type) -> Type where
  MkModCtx : (opts : LlvmEmitOptions) -> (image : Image src opts) ->
             {0 work : Distribution opts image} -> PlanIndex work ->
             (shard : CguShard (emissionModule image.result) (emissionLayouts image.result)) ->
             (0 assigned : Elem shard (codeUnits (partitionPlan work))) -> FnLinkage -> Buffers s -> ModCtx s

export
resetHelpers : ModCtx s -> ModCtx s
resetHelpers (MkModCtx opts image ix sh atSh LinkHidden buf) = MkModCtx opts image ix sh atSh LinkOnceODR buf
resetHelpers mod = mod

buffers : ModCtx s -> Buffers s
buffers (MkModCtx _ _ _ _ _ _ buf) = buf

namespace ModCtx
  export (.uir) : ModCtx s -> UIRModule
  (.uir) (MkModCtx _ image _ _ _ _ _) = emissionModule image.result
  export (.layouts) : ModCtx s -> LayoutTable
  (.layouts) (MkModCtx _ image _ _ _ _ _) = emissionLayouts image.result
  export (.shard) : (m : ModCtx s) -> CguShard m.uir m.layouts
  (.shard) (MkModCtx _ _ _ sh _ _ _) = sh
  export (.opts) : ModCtx s -> LlvmEmitOptions
  (.opts) (MkModCtx opts _ _ _ _ _ _) = opts
  export (.fnSigs) : (m : ModCtx s) -> FnFacts (Maybe (FnEmitSig m.uir))
  (.fnSigs) (MkModCtx _ _ (IndexedPlan _ _ sigs _ _ _) _ _ _ _) = sigs
  export (.sharedPop) : ModCtx s -> Bool
  (.sharedPop) (MkModCtx _ _ (IndexedPlan _ _ _ _ _ pop) _ _ _ _) = pop
  export (.sumOrder) : (m : ModCtx s) -> SumOrder m.layouts
  (.sumOrder) (MkModCtx _ _ (IndexedPlan ord _ _ _ _ _) _ _ _ _) = ord
  export (.physSums) : (m : ModCtx s) -> PhysSumTable m.sumOrder
  (.physSums) (MkModCtx _ _ (IndexedPlan _ phys _ _ _ _) _ _ _ _) = phys
  export llvmTyChecked : ModCtx s -> Ty -> Either VerifyError LlvmTy
  llvmTyChecked m ty = fst <$> resolvePhysTy m.physSums ty
  export ptrFactsChecked : ModCtx s -> Ty -> Either VerifyError PtrFacts
  ptrFactsChecked m ty = snd <$> resolvePhysTy m.physSums ty
  export (.shardRole) : ModCtx s -> ShardRole
  (.shardRole) m = m.shard.role
  export (.targetBaseAttrs) : ModCtx s -> String
  (.targetBaseAttrs) m = (buffers m).targetBaseAttrs
  export (.unsizedCells) : ModCtx s -> SumTable s (UnsizedCells s)
  (.unsizedCells) m = (buffers m).unsizedCells
  export (.strPoolRef) : ModCtx s -> STRef s (StrMap String)
  (.strPoolRef) m = (buffers m).strPoolRef
  export (.textPoolRef) : ModCtx s -> STRef s (StrMap String)
  (.textPoolRef) m = (buffers m).textPoolRef
  export (.atomPool) : ModCtx s -> SumTable s (STNatMap s String)
  (.atomPool) m = (buffers m).atomPool
  export (.sumReleaseKnown) : ModCtx s -> STBitSet s
  (.sumReleaseKnown) m = (buffers m).sumReleaseKnown
  export (.sumReleaseChildDone) : ModCtx s -> STBitSet s
  (.sumReleaseChildDone) m = (buffers m).sumReleaseChildDone
  export releaseKindAt : ModCtx s -> Nat -> ST s (Maybe ReleaseKind)
  releaseKindAt m = lookupSumEntry (buffers m).releaseKinds
  export (.cafGlobals) : ModCtx s -> STRef s (StrMap (), List (LlvmVal, Nat))
  (.cafGlobals) m = (buffers m).cafGlobals
  export (.debugCtx) : ModCtx s -> Maybe (DebugCtx s)
  (.debugCtx) m = (buffers m).debugCtx
  export emissionError : ModCtx s -> ST s (Maybe AdmitError)
  emissionError m = readSTRef (buffers m).errRef
  export (.scratch) : ModCtx s -> FnScratch s
  (.scratch) m = (buffers m).scratch

-- Drain in reverse to keep the canonical section order without copying text.
drainPrefixed : STVec s String -> (Nat -> String -> List String -> List String) -> List String -> ST s (List String)
drainPrefixed vec step rest =
  ifST (!(lenSTVec vec) == 0) (pure rest) (map ("\n" ::) (drainBackST vec (\k, x => pure . step k x) rest))

export
drainDeclarations : ModCtx s -> List String -> ST s (List String)
drainDeclarations mod rest = do
  let buf = buffers mod
      line = \_, txt, acc => txt :: "\n" :: acc
  helpers <- drainBackST buf.helperFns (\k, text => pure . line k text) rest
  drainPrefixed buf.externDecls line helpers >>= drainPrefixed buf.globals line

export
drainMetadata : ModCtx s -> ST s (List String)
drainMetadata mod = do
  let buf = buffers mod
  baseMdLen <- lenSTVec buf.mdList
  let (flagsLine, picPie) = picPieFlags baseMdLen
      pie = S baseMdLen
      (flagNamed, flagExtra) : (List String, List (Nat, String)) =
        if hwBackend mod.opts.target.hw == BackendWasm64
          then ([], [])
          else case mod.debugCtx of
            Nothing => ([flagsLine], picPie)
            Just d =>
              ( [ "!llvm.dbg.cu = !{!" ++ show d.cuId ++ "}"
                , "!llvm.module.flags = !{!" ++ show baseMdLen ++ ", !" ++ show pie ++ ", !" ++ show (S pie) ++ ", !" ++ show (S (S pie)) ++ "}" ]
              , picPie ++ [(S pie, "!{i32 7, !\"Dwarf Version\", i32 4}"), (S (S pie), "!{i32 2, !\"Debug Info Version\", i32 3}")] )
      fmtMd = \mid, rhs => "!" ++ show mid ++ " = " ++ rhs ++ "\n"
  numbered <- ifST (baseMdLen == 0 && isNil flagExtra) (pure [])
                (map ("\n" ::) (drainBackST buf.mdList (\mid, rhs, acc => pure (fmtMd mid rhs :: acc)) (map (uncurry fmtMd) flagExtra)))
  let named = case flagNamed of [] => numbered; ns => "\n" :: fastUnlines ns :: numbered
  drainPrefixed buf.attrGroupList (\gid, txt, acc => ("attributes #" ++ show gid ++ " = { " ++ txt ++ " }\n") :: acc) named

export
record EmitCtx (0 s : Type) where
  constructor MkEmitCtx
  owner : ModCtx s
  fb  : STFnBuf s

export (.mod) : EmitCtx s -> ModCtx s
(.mod) ctx = ctx.owner

export
data FnCtx : (0 s : Type) -> Type where
  MkFnCtx : (ctx : EmitCtx s) -> (fid : FnId) -> (sig : FnEmitSig ctx.mod.uir) -> Bound Regions ->
            (0 assigned : Elem fid ctx.mod.shard.fnIds) ->
            (0 selected : factAt ctx.mod.fnSigs fid = Just sig) ->
            (0 exactId : sig.graph.fnId = fid) -> FnCtx s

namespace FnCtx
  export (.emit) : FnCtx s -> EmitCtx s
  (.emit) (MkFnCtx ctx _ _ _ _ _ _) = ctx
  export (.fnSig) : (fc : FnCtx s) -> FnEmitSig fc.emit.mod.uir
  (.fnSig) (MkFnCtx _ _ sig _ _ _ _) = sig
  export (.fg) : FnCtx s -> FnGraph
  (.fg) (MkFnCtx _ _ sig _ _ _ _) = sig.graph
  export (.rgnCap) : FnCtx s -> Bound Regions
  (.rgnCap) (MkFnCtx _ _ _ cap _ _ _) = cap
  export (.scratch) : FnCtx s -> FnScratch s
  (.scratch) fc = fc.emit.mod.scratch

  public export (.nodeMap)     : FnCtx s -> STMap UOpId s UOpNode
  (.nodeMap) fc = fc.scratch.nodeMap

  public export (.rgnMap)      : FnCtx s -> STMap RegionId s RegionNode
  (.rgnMap) fc = fc.scratch.rgnMap

  public export (.rgnEntryBB)  : FnCtx s -> STMap RegionId s (STBlock s)
  (.rgnEntryBB) fc = fc.scratch.rgnEntryBB

-- A helper may emit a recipe from its caller's graph in the same shard.
export
atHelper : (fc : FnCtx s) -> (ctx : EmitCtx s) -> (0 same : fc.emit.mod = ctx.mod) -> FnCtx s
atHelper (MkFnCtx (MkEmitCtx m _) i sig cap own selected eq) (MkEmitCtx _ fb) Refl =
  MkFnCtx (MkEmitCtx m fb) i sig cap own selected eq

resetFnScratch : FnScratch s -> ST s ()
resetFnScratch sc = do
  clearST sc.nodeMap; clearST sc.argMap; clearST sc.rgnMap
  clearSTVec sc.recipes; clearST sc.vals; clearSTVec sc.valTrail
  writeSTRef sc.scopeDepth 0
  clearST sc.rgnEntryBB; clearST sc.rgnPhis
  clearST sc.bfsChildMap; clearST sc.views; clearSTVec sc.bfsQueue
  clearST sc.comparisons

-- Arguments and instruction results share an ID space. Only results
-- have an instruction to inspect when choosing a lowering.
public export
lookupValueTy : FnCtx s -> UOpId -> ST s (Maybe Ty)
lookupValueTy fc = lookupValueTyST fc.scratch.nodeMap fc.scratch.argMap

public export
sumCtor : LayoutTable -> (sid, cid : Nat) -> Maybe (SumLayoutInfo, CtorLayout)
sumCtor lays sid cid = do
  si <- findSum sid lays
  cl <- findCtor cid si
  Just (si, cl)

-- Delegate intrinsic instruction attributes directly to A4's canonical `UOp.Props`.
export
computeLocalFnAttrs : FnGraph -> LocalFnAttrs
computeLocalFnAttrs fg =
  let (nf, ns, mp, jumps) = Prelude.foldl step (True, True, True, False) fg.nodes
      acyc = if jumps then acyclicTransfers fg else True
  in MkLocalFnAttrs nf (nf && ns) (mp && acyc) acyc
  where
    step : (Bool, Bool, Bool, Bool) -> UOpNode -> (Bool, Bool, Bool, Bool)
    step (nf, ns, mp, j) n =
      let a = instrLlvmAttrs n.instr in (nf && a.noFree, ns && a.noSync, mp && a.mustProgress, j || n.op == OpJump)

abiSlotOf : TargetProfile -> PhysSumTable order -> Ty -> Either VerifyError AbiSlot
abiSlotOf tp phys ty = do
  (lty, _, attrs) <- resolvePhysSlot phys ty
  Right (MkAbiSlot lty (cAbiExt tp ty) attrs)

describeParams : TargetProfile -> PhysSumTable order -> List (Ty, OwnershipMode) -> Either VerifyError (List FnParamSpec)
describeParams _ _ [] = Right []
describeParams tp phys ((t, own) :: rest) = do
  slot <- abiSlotOf tp phys t
  (MkFnParamSpec t own slot ::) <$> describeParams tp phys rest

-- Keep the one call whose result feeds a same-region parent update.
-- A second such caller would duplicate the child once per update.
data UpdateUse = IntoField FnId UOpId | SeveralFields | OnlyCrash

UpdateUses : Type
UpdateUses = SM.SortedMap FnId UpdateUse

updateUses : UpdateUses -> FnGraph -> UpdateUses
updateUses uses f = case f.nodes of
  [n] => if n.op == OpCrash then SM.insert f.fnId OnlyCrash uses else uses
  ns => let inputs = foldl fields SS.empty ns
        in if null inputs then uses else foldl (site inputs) uses ns
  where
    fields : SS.SortedSet (RegionId,UOpId) -> UOpNode -> SS.SortedSet (RegionId,UOpId)
    fields acc n = case (n.instr, n.src) of
      (InstReuse _ _ (SameCtor _), _ :: vs) => foldl (\a,v => SS.insert (n.home,v) a) acc vs
      _ => acc
    combine : UpdateUse -> UpdateUse -> UpdateUse
    combine OnlyCrash _ = OnlyCrash
    combine _ OnlyCrash = OnlyCrash
    combine _ _ = SeveralFields
    site : SS.SortedSet (RegionId,UOpId) -> UpdateUses -> UOpNode -> UpdateUses
    site fields acc n = case n.instr of
      InstCall k _ => if SS.contains (n.home,n.nodeId) fields
        then SM.insertWith combine k (IntoField f.fnId n.nodeId) acc else acc
      _ => acc

-- Inline a single level of an update chain. The child can leave the
-- function only by returning or transferring to an unconditional crash.
updateTier : UpdateUses -> FnGraph -> LocalFnAttrs -> FnOptTier -> FnOptTier
updateTier uses f attrs OptHot = case SM.lookup f.fnId uses of
  Just (IntoField parent site) =>
    if attrs.acyclic && any (\n => n.op == OpStore) f.nodes && any rebuild f.nodes && all local f.nodes
      then OptNested parent site else OptHot
  _ => OptHot
  where
    rebuild, local : UOpNode -> Bool
    rebuild n = case n.instr of
      InstReuse s _ (SameCtor _) => f.retTy == TSum s
      _ => False
    local n = case n.instr of
      InstTailCall k _ => case SM.lookup k uses of Just OnlyCrash => True; _ => False
      _ => not (elem n.op (the (List Op) [OpCall,OpFrameOp,OpMemoForce,OpMemoDelay,OpLambda,OpApply,OpSync,OpExtCall]))
updateTier _ _ _ tier = tier

describeAllFns : {0 m : UIRModule} -> {0 tbl : LayoutTable} -> {0 order : SumOrder tbl} ->
                 UpdateUses ->
                 PhysSumTable order -> LlvmEmitOptions -> FnFacts CallConv -> FnLinkage ->
                 (todo : List FnGraph) ->
                 (0 inMod : {0 fg : FnGraph} -> Elem fg todo -> Elem fg m.fns) ->
                 Either VerifyError (List (FnId, Maybe (FnEmitSig m)))
describeAllFns _ _ _ _ _ [] _ = Right []
describeAllFns uses phys opts callConvs linkage (fg :: rest) inMod = do
  retAbi <- abiSlotOf opts.target phys fg.retTy
  paramSpecs <- describeParams opts.target phys fg.params
  let local = computeLocalFnAttrs fg
      (tier, noInl) = roleTier (factAt opts.frameRoles fg.fnId)
      sig = (fg.fnId, Just (Resolved fg (inMod Here) (llvmGlobalRef fg.fnName) (factAt callConvs fg.fnId)
                                     retAbi paramSpecs (updateTier uses fg local tier) noInl local linkage))
  (sig ::) <$> describeAllFns uses phys opts callConvs linkage rest (\p => inMod (There p))

export
buildPlanIndex : (opts : LlvmEmitOptions) -> (image : Image src opts) ->
                 (work : Distribution opts image) ->
                 Either VerifyError (PlanIndex work)
buildPlanIndex opts image work = do
  let order = sumOrderOf work
      units = codeUnits (partitionPlan work)
      linkage = case units of
                  [_] => LinkInternal
                  _   => LinkHidden
      callConvs = tailConventionsOf work
  phys <- buildPhysSumTable (emissionLayouts image.result) order
  let uses = foldl updateUses SM.empty (emissionModule image.result).fns
  sigList <- describeAllFns {m = emissionModule image.result} uses phys opts callConvs linkage (emissionModule image.result).fns (\p => p)
  let sigs = factsFrom Nothing (emissionModule image.result).nextFn sigList
      us = unsizedEntries (emissionUnsizedCtors image.result)
      groups = concatMap (.releases) units
  Right (IndexedPlan order phys sigs us
                 [((index1 (emissionLayouts image.result).bySlot fi).sumId, g.releaseKind) | g <- groups, fi <- forget g.members]
                 (any needsSharedPop groups))

fmtDiFile : String -> String -> String
fmtDiFile dir file =
  "!DIFile(filename: \"" ++ escapeLlvmString file ++ "\", directory: \"" ++ escapeLlvmString dir ++ "\")"

splitDebugPath : String -> (String, String)
splitDebugPath path =
  case break (== '/') (reverse (unpack path)) of
    (revBase, '/' :: revDir) =>
      let dir  = pack (reverse revDir)
          file = pack (reverse revBase)
      in (if dir == "" then "/" else dir, if file == "" then path else file)
    _ => (".", if path == "" then "idris_module.idr" else path)

export
ctxFromPlanIndex : (opts : LlvmEmitOptions) -> (image : Image src opts) ->
                   (0 work : Distribution opts image) -> PlanIndex work ->
                   (shard : CguShard (emissionModule image.result) (emissionLayouts image.result)) ->
                   (0 assigned : Elem shard (codeUnits (partitionPlan work))) -> ST s (ModCtx s)
ctxFromPlanIndex opts image work ix@(IndexedPlan _ _ _ us st _) shard assigned = do
  let lays = emissionLayouts image.result
  errRef <- newSTRef (the (Maybe AdmitError) Nothing)
  unsized <- newSumTable lays
  forEachST us (\(sid, state) => case state of
    RawSumUnsized => whenJustST !(putSumEntryChecked unsized sid RawSum) (\err => modifySTRef errRef (<|> Just (ErrAdmitVerify err)))
    ReusedCtorIds cs => fromListNatMap (length cs) (map (, ()) cs) >>= \m =>
      whenJustST !(putSumEntryChecked unsized sid (ReusedCtors m)) (\err => modifySTRef errRef (<|> Just (ErrAdmitVerify err))))
  releases <- newSumTable lays
  forEachST st (\(sid, release) => do
    whenJustST !(insertOwner releases sid release) (\err => modifySTRef errRef (<|> Just (ErrAdmitVerify err))))
  scratch <- newFnScratch
  definedSeenRef <- newSTRef (the (StrMap ()) smEmpty)
  externSeenRef <- newSTRef (the (StrMap (Bool, ExternDecl)) smEmpty)
  externDecls <- newSTVec 32
  globals <- newSTVec 32
  helperFns <- newSTVec 16
  strPoolRef <- newSTRef (the (StrMap String) smEmpty)
  textPoolRef <- newSTRef (the (StrMap String) smEmpty)
  atomPool <- newSumTable lays
  sumReleaseKnown <- newSTBitSet (sumCount lays)
  sumReleaseChildDone <- newSTBitSet (sumCount lays)
  cafGlobals <- newSTRef (smEmpty, [])
  mdPoolRef <- newSTRef (smInsert "!{}" (the Nat 0) smEmpty)
  mdList <- newSTVec 16
  ignore (pushSTVec mdList "!{}")
  mDbg <- ifST (opts.debugInfo && hwBackend opts.target.hw == BackendCpu)
            (do let defPath = if opts.programName == "" then "idris_module.idr" else opts.programName
                    (defDir, defFile) = splitDebugPath defPath
                    optStr = if opts.optimize then "true" else "false"
                fId <- pushSTVec mdList (fmtDiFile defDir defFile)
                cuId <- pushSTVec mdList ("distinct !DICompileUnit(language: DW_LANG_C99, file: !" ++ show fId
                                          ++ ", producer: \"idris-llvm\", isOptimized: " ++ optStr
                                          ++ ", runtimeVersion: 0, emissionKind: LineTablesOnly)")
                subTyId <- pushSTVec mdList "!DISubroutineType(types: !0)"
                fpRef <- newSTRef (smInsert defPath fId smEmpty)
                pure (Just (MkDebugCtx cuId subTyId fId fpRef)))
            (pure Nothing)
  attrGroupMapRef <- newSTRef (the (StrMap Nat) smEmpty)
  attrGroupList <- newSTVec 16
  uniqueCounterRef <- newSTRef (the Nat 0)
  let helperLink = case shard.role of
        ShardSingle => LinkInternal
        _           => LinkHidden
  pure (MkModCtx opts image ix shard assigned helperLink
    (MkBuffers (targetBaseFnAttrs opts) unsized definedSeenRef externSeenRef externDecls globals helperFns
      strPoolRef textPoolRef atomPool sumReleaseKnown sumReleaseChildDone releases
      cafGlobals mdPoolRef mdList mDbg attrGroupMapRef attrGroupList uniqueCounterRef errRef scratch))

||| Bind an SSA value in `fc.scratch.vals`, logging to `valTrail` only inside inline scopes.
public export
bindVal : FnCtx s -> UOpId -> LlvmVal -> ST s ()
bindVal fc uid val = do
  let sc = fc.scratch
  d <- readSTRef sc.scopeDepth
  whenST (d > 0) $ do
    prev <- lookupST sc.vals uid
    ignore (pushSTVec sc.valTrail (uid, prev))
  insertST sc.vals uid val

||| Isolate inner `vals` mutations inside an inline loop/update sub-region so
||| inner SSA definitions can never escape to violate outer LLVM dominance.
public export
withInlineScope : FnCtx s -> ST s a -> ST s a
withInlineScope fc act = do
  mark <- lenSTVec fc.scratch.valTrail
  modifySTRef fc.scratch.scopeDepth S
  res <- act
  let sc = fc.scratch
  modifySTRef sc.scopeDepth pred
  curLen <- lenSTVec sc.valTrail
  forRangeST mark curLen (\_ => do
    mp <- popSTVec sc.valTrail
    whenJustST mp (\(uid, mPrev) => case mPrev of
      Just old => insertST sc.vals uid old
      Nothing  => deleteST sc.vals uid))
  pure res

-- 6. Module-Level and Hot Per-Function IR Builder Primitives

public export
recordError : ModCtx s -> VerifyError -> ST s ()
recordError mod err = modifySTRef (buffers mod).errRef (<|> Just (ErrAdmitVerify err))

export
recordHelperError : ModCtx s -> String -> ST s ()
recordHelperError mod name = modifySTRef (buffers mod).errRef (<|> Just (ErrHelperArity name))

export
rejectPhysical : ModCtx s -> ST s ()
rejectPhysical mod = modifySTRef (buffers mod).errRef
  (<|> Just (ErrInvalidContract "physical dispatch requires a native scalar worker with a closed, pure word transfer"))

public export
hasError : ModCtx s -> ST s Bool
hasError mod = isJust <$> emissionError mod

public export
failEmitVal : EmitCtx s -> VerifyError -> ST s LlvmVal
failEmitVal ctx err = do recordError ctx.mod err; pure unitVal

public export
withLlvmTy : EmitCtx s -> Ty -> (LlvmTy -> ST s ()) -> ST s ()
withLlvmTy ctx ty k = case llvmTyChecked ctx.mod ty of
  Right lt => k lt
  Left err => recordError ctx.mod err

public export
withLlvmTyVal : EmitCtx s -> Ty -> (LlvmTy -> ST s LlvmVal) -> ST s LlvmVal
withLlvmTyVal ctx ty k = case llvmTyChecked ctx.mod ty of
  Right lt => k lt
  Left err => failEmitVal ctx err

public export
freshUnique : ModCtx s -> ST s Nat
freshUnique mod = do
  n <- readSTRef (buffers mod).uniqueCounterRef
  writeSTRef (buffers mod).uniqueCounterRef (S n)
  pure n

internInPool : STRef s (StrMap Nat) -> STVec s String -> String -> String -> ST s Nat
internInPool mapRef listRef key body = do
  m <- readSTRef mapRef
  case smLookup key m of
    Just idx => pure idx
    Nothing => do
      idx <- pushSTVec listRef body
      writeSTRef mapRef (smInsert key idx m)
      pure idx

public export
internAttrGroup : ModCtx s -> String -> ST s (Maybe Nat)
internAttrGroup _ "" = pure Nothing
internAttrGroup mod txt = Just <$> internInPool (buffers mod).attrGroupMapRef (buffers mod).attrGroupList txt txt

public export
internMd : ModCtx s -> String -> ST s Nat
internMd mod body = internInPool (buffers mod).mdPoolRef (buffers mod).mdList body body

||| Allocate a self-referencing distinct loop metadata node `!lid = distinct !{!lid, !m1, ...}`.
public export
freshSelfRefLoopMd : ModCtx s -> List Nat -> ST s Nat
freshSelfRefLoopMd mod extras = do
  lid <- lenSTVec (buffers mod).mdList
  let refs = fastJoinBy ", " (map (\m => "!" ++ show m) (lid :: extras))
  ignore (pushSTVec (buffers mod).mdList ("distinct !{" ++ refs ++ "}"))
  pure lid

export
recordDefinedSym : ModCtx s -> String -> ST s ()
recordDefinedSym mod name = do
  defs <- readSTRef (buffers mod).definedSeenRef
  exts <- readSTRef (buffers mod).externSeenRef
  whenST (isJust (smLookup name defs) || isJust (smLookup name exts))
    (modifySTRef (buffers mod).errRef (<|> Just (ErrDuplicateLabel name)))
  writeSTRef (buffers mod).definedSeenRef (smInsert name () defs)

declareExternWith : Bool -> ModCtx s -> ExternDecl -> ST s ()
declareExternWith hidden mod decl = do
  defs <- readSTRef (buffers mod).definedSeenRef
  ifST (isJust (smLookup decl.name defs))
    (modifySTRef (buffers mod).errRef (<|> Just (ErrDuplicateLabel decl.name))) $ do
      seen <- readSTRef (buffers mod).externSeenRef
      case smLookup decl.name seen of
        Just (visibility, prior) => do
          unlessST (visibility == hidden && prior.cc == decl.cc && prior.dsoLocal == decl.dsoLocal &&
                    prior.ret == decl.ret && prior.params == decl.params &&
                    prior.fnAttrs == decl.fnAttrs)
            (modifySTRef (buffers mod).errRef (<|> Just (ErrDuplicateLabel decl.name)))
        Nothing => do
          mGrp <- internAttrGroup mod decl.fnAttrs
          ignore (pushSTVec (buffers mod).externDecls (formatExternDecl mod.opts.target.hw hidden mGrp decl))
          modifySTRef (buffers mod).externSeenRef (smInsert decl.name (hidden, decl))

public export
declareExtern : ModCtx s -> ExternDecl -> ST s ()
declareExtern = declareExternWith False

public export
declareHiddenExtern : ModCtx s -> ExternDecl -> ST s ()
declareHiddenExtern = declareExternWith True

public export
addGlobal : ModCtx s -> String -> ST s ()
addGlobal mod l = ignore (pushSTVec (buffers mod).globals l)

internDebugFile : ModCtx s -> DebugCtx s -> String -> ST s Nat
internDebugFile mod dctx path =
  if path == "" then pure dctx.defaultFile
  else let (dir, file) = splitDebugPath path
       in internInPool dctx.filePoolRef (buffers mod).mdList path (fmtDiFile dir file)

||| Allocate a DWARF v4 `!DISubprogram` and entry `!DILocation` for a defined
||| function when `--debug` is enabled; no-op otherwise.
public export
attachFnDebug : ModCtx s -> String -> String -> Maybe Loc -> ST s (String, Maybe Nat)
attachFnDebug mod dispName linkName mLoc = case mod.debugCtx of
  Nothing => pure ("", Nothing)
  Just dctx => do
    fId <- case mLoc of
             Just loc => internDebugFile mod dctx loc.file
             Nothing  => pure dctx.defaultFile
    let ln = maybe 1 (\l => if l.line > 0 then l.line else 1) mLoc
        col = maybe 1 (\l => if l.col > 0 then l.col else 1) mLoc
        spFlags = "DISPFlagDefinition" ++ if mod.opts.optimize then " | DISPFlagOptimized" else ""
    spId <- pushSTVec (buffers mod).mdList
              ("distinct !DISubprogram(name: \"" ++ escapeLlvmString dispName ++ "\", linkageName: \"" ++ escapeLlvmString linkName
               ++ "\", scope: !" ++ show fId ++ ", file: !" ++ show fId ++ ", line: " ++ show ln
               ++ ", type: !" ++ show dctx.subTyId ++ ", scopeLine: " ++ show ln
               ++ ", flags: DIFlagPrototyped, spFlags: " ++ spFlags ++ ", unit: !" ++ show dctx.cuId ++ ")")
    locId <- internMd mod ("!DILocation(line: " ++ show ln ++ ", column: " ++ show col ++ ", scope: !" ++ show spId ++ ")")
    pure (" !dbg !" ++ show spId, Just locId)

export
beginBlocks : (mod : ModCtx s) -> ST s (Subset (EmitCtx s) (\ctx => ctx.mod = mod))
beginBlocks mod = (\fb => Element (MkEmitCtx mod fb) Refl) <$> newSTFnBuf

export
finishBlocks : EmitCtx s -> Maybe Nat -> ST s (List String)
finishBlocks ctx = renderFnBufST ctx.fb (buffers ctx.mod).errRef

export
withHelperFnBuf : (mod : ModCtx s) -> (FnLinkage -> String) -> Maybe Nat ->
                  ((ctx : EmitCtx s) -> (0 _ : ctx.mod = mod) -> ST s ()) -> ST s ()
withHelperFnBuf mod@(MkModCtx _ _ _ _ _ link _) mkHeader loc body = do
  Element ctx same <- beginBlocks mod
  body ctx same
  ignore (pushSTVec (buffers mod).helperFns (fastConcat ("\n" :: mkHeader link :: !(finishBlocks ctx loc))))

-- The shard supplies only FnId views; both body and ABI come from the sealed module index.
export
forAssigned : ModCtx s -> (FnCtx s -> ST s ()) -> ST s ()
forAssigned mod visit = go mod.shard.fnIds (\p => p)
  where
    emit : (fid : FnId) -> (0 assigned : Elem fid mod.shard.fnIds) -> ST s ()
    emit fid assigned with (factAt mod.fnSigs fid) proof selected
      _ | Nothing = recordError mod (ErrMissingFunction fid)
      _ | Just sig with (decEq sig.graph.fnId fid)
        _ | No _ = recordError mod (ErrMissingFunction fid)
        _ | Yes exactId = do
          fb <- newSTFnBuf
          resetFnScratch mod.scratch
          visit (MkFnCtx (MkEmitCtx mod fb) fid sig (regionCapacity sig.graph) assigned selected exactId)
          resetFnScratch mod.scratch

    go : (todo : List FnId) ->
         (0 owns : {0 fid : FnId} -> Elem fid todo -> Elem fid mod.shard.fnIds) -> ST s ()
    go [] _ = pure ()
    go (fid :: rest) owns = unlessST !(hasError mod) $ do
      emit fid (owns Here)
      go rest (\p => owns (There p))

public export
freshReg : EmitCtx s -> String -> ST s String
freshReg ctx tag = do
  n <- readSTRef ctx.fb.nextRegRef
  writeSTRef ctx.fb.nextRegRef (S n)
  pure ("%" ++ (if tag == "" then "t" ++ show n else tag ++ "." ++ show n))

public export
mkBB : EmitCtx s -> String -> ST s (STBlock s)
mkBB ctx tag = do
  bid <- lenSTVec ctx.fb.blocks
  let lbl = if tag == "" then "bb." ++ show bid else tag ++ "." ++ show bid
  bb <- newSTBlock bid lbl
  ignore (pushSTVec ctx.fb.blocks bb)
  pure bb

public export
getInsertBlock : EmitCtx s -> ST s (STBlock s)
getInsertBlock ctx = readSTRef ctx.fb.curBlockRef

public export
setInsertPoint : EmitCtx s -> STBlock s -> ST s ()
setInsertPoint ctx bb = writeSTRef ctx.fb.curBlockRef bb

public export
hasTerminator : EmitCtx s -> ST s Bool
hasTerminator ctx = do
  bb <- readSTRef ctx.fb.curBlockRef
  mt <- readSTRef bb.termRef
  pure (isJust mt)

public export
emitLine : EmitCtx s -> String -> ST s ()
emitLine ctx line = do
  bb <- readSTRef ctx.fb.curBlockRef
  modifySTRef bb.insts (line ::)

public export
emitTermWithSuccs : EmitCtx s -> String -> List (STBlock s) -> ST s ()
emitTermWithSuccs ctx line scs = do
  bb <- readSTRef ctx.fb.curBlockRef
  mt <- readSTRef bb.termRef
  whenST (isNothing mt) $
    writeSTRef bb.termRef (Just (MkBlockTerm line (map (.bbId) scs)))

public export
emitTerm : EmitCtx s -> String -> ST s ()
emitTerm ctx line = emitTermWithSuccs ctx line []

public export
emitEntryAlloca : EmitCtx s -> String -> LlvmTy -> Nat -> ST s LlvmVal
emitEntryAlloca ctx tag ty align = do
  reg <- freshReg ctx tag
  let al = if align > 1 then ", align " ++ show align else ""
  modifySTRef ctx.fb.entryAllocas ((reg ++ " = alloca " ++ showLlvmTy ty ++ al) ::)
  pure (mkReg lPtr reg)

public export
createPhiIn : EmitCtx s -> STBlock s -> LlvmTy -> String -> ST s (STPhi s, LlvmVal)
createPhiIn ctx bb ty tag = do
  reg <- freshReg ctx tag
  phi <- MkSTPhi reg ty <$> newSTRef []
  modifySTRef bb.phis (phi ::)
  pure (phi, mkReg ty reg)

public export
createPhi : EmitCtx s -> LlvmTy -> String -> ST s (STPhi s, LlvmVal)
createPhi ctx ty tag = do
  cur <- getInsertBlock ctx
  createPhiIn ctx cur ty tag

public export
addPhiIncoming : STPhi s -> LlvmVal -> STBlock s -> ST s ()
addPhiIncoming phi val pred = modifySTRef phi.incoming ((pred.bbId, val, pred.labelRef) ::)

-- Structured loops use the enclosing region emitter.

public export
RegionExit : Type -> Type
RegionExit s = ReturnMode (STBlock s, Maybe (STPhi s))

public export
lookupArgTys : FnCtx s -> List UOpId -> ST s (Maybe (List Ty))
lookupArgTys _  []        = pure (Just [])
lookupArgTys fc (u :: us) = do
  Just t  <- lookupValueTy fc u | Nothing => pure Nothing
  Just ts <- lookupArgTys fc us | Nothing => pure Nothing
  pure (Just (t :: ts))

public export
LowerRegionFn : Type -> Type
LowerRegionFn s = FnCtx s -> RegionId -> RegionExit s -> ST s ()
