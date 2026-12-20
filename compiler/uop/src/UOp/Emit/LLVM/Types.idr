-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Core LLVM 24 text-IR emitter types, zero-alloc typed LLVM IR types/values,
||| flat O(1) `Linear.ST` basic-block/PHI function buffer with `STWorklist`
||| dead-block pruning, and split `ModCtx` / `EmitCtx` / `FnCtx` emission contexts.
module UOp.Emit.LLVM.Types

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.String
import Linear.ST
import Linear.String.Iterator as StrIter
import UOp.Arena
import UOp.Bits
import UOp.Emit.Driver
import public UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Shard
import UOp.Op
import UOp.ExtSym
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.Layout
import public UOp.Pass.Ordered
import UOp.Pass.Pipeline
import UOp.Pass.STTables
import public UOp.Pass.TailLoop

%hide Prelude.(>>)
%hide StrIter.unpack
%hide StrIter.foldl
%default total

-- 1. Emit Options & Canonical Node Flags

public export
record LlvmEmitOptions where
  constructor MkLlvmEmitOptions
  target         : TargetProfile
  checkedRuntime : Bool
  optimize       : Bool
  emitNvptxIr    : Bool
  debugInfo      : Bool
  programName    : String
  rustImports    : RustRegistry
  profileHints   : ProfileHints

public export
defaultEmitOptions : TargetProfile -> LlvmEmitOptions
defaultEmitOptions tp = MkLlvmEmitOptions tp False True (hwBackend tp.hw == BackendPTX) False "a.out" noImports emptyProfileHints

-- 2. Closed LLVM IR Type & Value Representations

public export
data LlvmTy = LVoid | LPtr | LInt Nat | LF16 | LBF16 | LF32 | LF64 | LVec Nat LlvmTy | LArray Nat LlvmTy | LStruct Bool (List LlvmTy)

mutual
  public export
  showLlvmTy : LlvmTy -> String
  showLlvmTy t = case t of
    LVoid => "void"; LPtr => "ptr"; LInt bw => "i" ++ show bw
    LF16 => "half"; LBF16 => "bfloat"; LF32 => "float"; LF64 => "double"
    LVec n el => "<" ++ show n ++ " x " ++ showLlvmTy el ++ ">"
    LArray n el => "[" ++ show n ++ " x " ++ showLlvmTy el ++ "]"
    LStruct False fs => "{ " ++ showLlvmTyList fs ++ " }"
    LStruct True  fs => "<{ " ++ showLlvmTyList fs ++ " }>"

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

public export lVoid, lPtr, lI1, lI8, lI16, lI32, lI64, lF16, lBF16, lF32, lF64, lHeaderTy, lBuilderTy : LlvmTy
lVoid = LVoid; lPtr = LPtr; lI1 = LInt 1; lI8 = LInt 8; lI16 = LInt 16; lI32 = LInt 32; lI64 = LInt 64
lF16 = LF16; lBF16 = LBF16; lF32 = LF32; lF64 = LF64
lHeaderTy  = LStruct False [lI32, lI32]
lBuilderTy = LStruct False [lPtr, lI64, lI64, lI64]

public export
llvmIntBits : LlvmTy -> Maybe Nat
llvmIntBits (LInt bw) = Just bw
llvmIntBits _         = Nothing

public export
llvmFloatBits : LlvmTy -> Maybe Nat
llvmFloatBits LF16  = Just 16
llvmFloatBits LBF16 = Just 16
llvmFloatBits LF32  = Just 32
llvmFloatBits LF64  = Just 64
llvmFloatBits _     = Nothing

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

mutual
  llvmTyFuel : Nat -> LayoutTable -> Ty -> LlvmTy
  llvmTyFuel Z _ _ = lPtr
  llvmTyFuel (S k) lays t = case t of
    TUnit => lI8; TBool => lI1; TInt w _ => LInt (widthBits w)
    TF64 => lF64; TF32 => lF32; TF16 => lF16; TBF16 => lBF16
    TF8E4M3 => lI8; TF8E5M2 => lI8; TPacked4 _ => lI8
    TVec n el => LVec n (llvmTyFuel k lays el)
    TChar => lI32; TFin b => LInt (widthBits (finBoundWidth b)); TBig => lI64; TBuilder => lBuilderTy
    TSum sid => case findSum sid lays of
      Just si => case si.repr of
        SLZeroWord                   => lI8
        SLPureEnum nc                => LInt (enumBits nc)
        SLNullPtrOption _ _ _ pty    => if pty == TBig then lI64 else lPtr
        SLScalarNiche _ _ _ _ nw _   => LInt (widthBits nw)
        SLScalarEither _ _ _ _ _ w _ => LInt (widthBits w)
        SLBitPacked _ w _            => LInt (widthBits w)
        SLInlineProd slots _         => LStruct False (llvmTyListFuel k lays (map snd slots))
        SLInlineOption _ _ slots _  => LStruct False (lI8 :: llvmTyListFuel k lays (map snd slots))
        SLInlineEither t0 _ _ _ _   => LStruct False [lI8, llvmTyFuel k lays t0]
        _                           => lPtr
      Nothing => lPtr
    TProd []  => lI8
    TProd els => LStruct False (llvmTyListFuel k lays els)
    _ => lPtr

  llvmTyListFuel : Nat -> LayoutTable -> List Ty -> List LlvmTy
  llvmTyListFuel _ _    []        = []
  llvmTyListFuel k lays (x :: xs) = llvmTyFuel k lays x :: llvmTyListFuel k lays xs

public export
llvmTy : LayoutTable -> Ty -> LlvmTy
llvmTy lays = llvmTyFuel (S (sumCount lays)) lays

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
nullOptionVal TBig = mkConstInt 64 0
nullOptionVal _    = nullPtr

public export
poisonVal : LlvmTy -> LlvmVal
poisonVal t = mkConst t "poison"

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

public export
escapeLlvmString : String -> String
escapeLlvmString = escapeBytes . utf8Bytes

isBareLlvmIdent : String -> Nat -> Bool
isBareLlvmIdent _ Z = False
isBareLlvmIdent s (S rest) =
  isBareIdentChar True (StrIter.strCharAt s 0) && scan rest 1
  where
    scan : Nat -> Int -> Bool
    scan Z _ = True
    scan (S k) i = isBareIdentChar False (StrIter.strCharAt s i) && scan k (i + 1)

public export
llvmIdent : String -> String
llvmIdent s =
  let n = length s
  in if n == 0 then "\"\""
     else if isBareLlvmIdent s n then s
     else "\"" ++ escapeLlvmString s ++ "\""

public export
llvmGlobalRef : String -> String
llvmGlobalRef s = "@" ++ llvmIdent s

public export
llvmLocalRef : String -> String
llvmLocalRef s = "%" ++ llvmIdent s

-- 3. Conventions, Extern Declarations & Function Signature Summary

public export data Linkage    = LinkExternal | LinkInternal | LinkPrivate
public export data HelperVis  = VisInternal | VisHidden
public export data LlvmMemEff = EffDefault | EffNone | EffReadOnly | EffArgMemRead

||| Optimization tier for an emitted LLVM function.
||| Separates hot execution paths from cold overflow and size-sensitive dispatchers/releases.
public export
data FnOptTier = OptHot | OptCold | OptSize | OptColdSize

public export
Eq LlvmMemEff where
  EffDefault    == EffDefault    = True
  EffNone       == EffNone       = True
  EffReadOnly   == EffReadOnly   = True
  EffArgMemRead == EffArgMemRead = True
  _             == _             = False

public export
showCC : CallConv -> String
showCC CCC    = ""
showCC CCTail = "tailcc "

public export
showMemEff : LlvmMemEff -> String
showMemEff EffDefault    = ""
showMemEff EffNone       = "memory(none)"
showMemEff EffReadOnly   = "memory(read)"
showMemEff EffArgMemRead = "memory(argmem: read)"

public export
record ExternDecl where
  constructor MkExternDecl
  name, retAttrs, fnAttrs : String
  retTy    : LlvmTy
  params   : List (LlvmTy, String)
  dsoLocal : Bool
  cc       : CallConv

public export
formatExternDecl : Maybe Nat -> ExternDecl -> String
formatExternDecl mGrp d =
  let dso = if d.dsoLocal then "dso_local " else ""
      ra  = if d.retAttrs == "" then "" else d.retAttrs ++ " "
      ps  = fastJoinBy ", " (map (\(t, a) => if a == "" then showLlvmTy t else showLlvmTy t ++ " " ++ a) d.params)
      ga  = maybe "" (\g => " #" ++ show g) mGrp
  in "declare " ++ dso ++ showCC d.cc ++ ra ++ showLlvmTy d.retTy ++ " " ++ llvmGlobalRef d.name ++ "(" ++ ps ++ ")" ++ ga

public export
formatHiddenExternDecl : Maybe Nat -> ExternDecl -> String
formatHiddenExternDecl mGrp d =
  let vis = if d.dsoLocal then "dso_local hidden " else "hidden "
      ra  = if d.retAttrs == "" then "" else d.retAttrs ++ " "
      ps  = fastJoinBy ", " (map (\(t, a) => if a == "" then showLlvmTy t else showLlvmTy t ++ " " ++ a) d.params)
      ga  = maybe "" (\g => " #" ++ show g) mGrp
  in "declare " ++ vis ++ showCC d.cc ++ ra ++ showLlvmTy d.retTy ++ " " ++ llvmGlobalRef d.name ++ "(" ++ ps ++ ")" ++ ga

||| Unified per-function call signature computed once at module entry.
public export
record FnEmitSig where
  constructor MkFnEmitSig
  graph     : FnGraph
  globalRef : String
  cc        : CallConv
  retTy     : LlvmTy

-- 4. Flat Linear.ST Basic Block, PHI, and Function IR Buffer

public export BlockId, PhiId : Type
BlockId = Nat
PhiId   = Nat

||| Terminator line paired with its typed CFG successors: an unterminated block
||| cannot carry stray successor edges.
public export
record BlockTerm where
  constructor MkBlockTerm
  line  : String
  succs : List BlockId

public export
record STPhi (0 s : Type) where
  constructor MkSTPhi
  reg      : String
  ty       : LlvmTy
  incoming : STVec s (String, BlockId)

public export
record STBlock (0 s : Type) where
  constructor MkSTBlock
  bbId     : BlockId
  label    : String
  labelRef : String
  phiIds   : STVec s PhiId
  insts    : STVec s String
  termRef  : STRef s (Maybe BlockTerm)

||| Dense O(1) mutable function IR buffer: `blocks[bid]` IS block `bid` in
||| exact creation order, `phis[pid]` IS PHI `pid`, and `curBlockRef` points
||| directly to the active block (invalid current block is unrepresentable).
public export
record STFnBuf (0 s : Type) where
  constructor MkSTFnBuf
  header       : String
  nextRegRef   : STRef s Nat
  curBlockRef  : STRef s (STBlock s)
  blocks       : STVec s (STBlock s)
  phis         : STVec s (STPhi s)
  entryAllocas : STVec s String
  dbgLocRef    : STRef s (Maybe Nat)

public export
forEachVecST : STVec s a -> (a -> ST s ()) -> ST s ()
forEachVecST v f = do
  n <- lenSTVec v
  forRangeST 0 n (\i => do mx <- readSTVec v i; whenJustST mx f)

newSTBlock : BlockId -> String -> ST s (STBlock s)
newSTBlock bid lbl = do
  ps <- newSTVec 4
  is <- newSTVec 8
  tr <- newSTRef (the (Maybe BlockTerm) Nothing)
  pure (MkSTBlock bid lbl ("%" ++ lbl) ps is tr)

public export
newSTFnBuf : String -> Maybe Nat -> ST s (STFnBuf s)
newSTFnBuf hdr initDbgLoc = do
  nr <- newSTRef (the Nat 0)
  bb0 <- newSTBlock 0 "entry"
  cb <- newSTRef bb0
  bs <- newSTVec 8
  _ <- pushSTVec bs bb0
  ps <- newSTVec 8
  as <- newSTVec 4
  dl <- newSTRef initDbgLoc
  pure (MkSTFnBuf hdr nr cb bs ps as dl)

||| Reusable per-function scratch tables allocated once per module and cleared
||| in O(high-water mark) between top-level functions (zero per-fn table churn).
public export
record FnScratch (0 s : Type) where
  constructor MkFnScratch
  nodeMap      : STNatMap s UOpNode
  argMap       : STNatMap s BlockArg
  rgnMap       : STNatMap s RegionNode
  recipes      : STVec s UOpId
  vals         : STNatMap s LlvmVal
  valTrail     : STVec s (UOpId, Maybe LlvmVal)
  scopeDepth   : STRef s Nat
  rgnEntryBB   : STNatMap s BlockId
  rgnPhis      : STNatMap s (List PhiId)
  bfsChildMap  : STNatMap s (List RegionId)
  views        : STNatMap s StridedView
  bfsQueue     : STVec s RegionId
  renderLines  : STVec s String
  renderIncBuf : STVec s String
  bigCmpEqOnly : STNatMap s ()
  bigCmpEqRes  : STNatMap s LlvmVal

newFnScratch : ST s (FnScratch s)
newFnScratch = do
  nm <- newSTNatMap 64
  am <- newSTNatMap 16
  rm <- newSTNatMap 32
  recipes <- newSTVec 32
  vs <- newSTNatMap 64
  vt <- newSTVec 16
  sd <- newSTRef (the Nat 0)
  rb <- newSTNatMap 32
  rp <- newSTNatMap 32
  bc <- newSTNatMap 32
  views <- newSTNatMap 0
  bq <- newSTVec 32
  rl <- newSTVec 64
  ri <- newSTVec 8
  bce <- newSTNatMap 8
  bcr <- newSTNatMap 8
  pure (MkFnScratch nm am rm recipes vs vt sd rb rp bc views bq rl ri bce bcr)

||| O(V + E) dead-block pruning via `STWorklist s VisitOnce` + `STBitSet` and
||| linear single-pass LLVM text rendering via `fastUnlines`.
public export
renderFnBufST : FnScratch s -> STFnBuf s -> ST s String
renderFnBufST sc fb = do
  nBlocks <- lenSTVec fb.blocks
  let outLines = sc.renderLines
      incBuf   = sc.renderIncBuf
  clearSTVec outLines
  _ <- pushSTVec outLines fb.header
  ifST (nBlocks <= 1)
    (do mbb <- readSTVec fb.blocks 0
        whenJustST mbb (\bb => do
          _ <- pushSTVec outLines (bb.label ++ ":")
          forEachVecST bb.phiIds (\pid => do
            mpn <- readSTVec fb.phis pid
            whenJustST mpn (\pn => do
              clearSTVec incBuf
              forEachVecST pn.incoming (\(vStr, predId) =>
                whenST (predId == 0) (do _ <- pushSTVec incBuf ("[ " ++ vStr ++ ", %entry ]"); pure ()))
              pairs <- toListSTVec incBuf
              let rhs = case pairs of [] => "[ poison, %entry ]"; xs => fastJoinBy ", " xs
              _ <- pushSTVec outLines ("  " ++ pn.reg ++ " = phi " ++ showLlvmTy pn.ty ++ " " ++ rhs)
              pure ()))
          forEachVecST fb.entryAllocas (\al => do _ <- pushSTVec outLines al; pure ())
          forEachVecST bb.insts (\inst => do _ <- pushSTVec outLines inst; pure ())
          mt <- readSTRef bb.termRef
          _ <- pushSTVec outLines (maybe "  unreachable" (.line) mt)
          pure ()))
    (do wl <- newVisitWorklist nBlocks
        _ <- pushWorklist wl 0
        drainVisitOnce wl (\bid => do
          mbb <- readSTVec fb.blocks bid
          whenJustST mbb (\bb => do
            mt <- readSTRef bb.termRef
            whenJustST mt (\tm => pushAllWorklist wl tm.succs)))
        let reach = visitedSet wl
        forRangeST 0 nBlocks (\bid => do
          live <- testBitST reach bid
          whenST live $ do
            mbb <- readSTVec fb.blocks bid
            whenJustST mbb (\bb => do
              _ <- pushSTVec outLines (bb.label ++ ":")
              forEachVecST bb.phiIds (\pid => do
                mpn <- readSTVec fb.phis pid
                whenJustST mpn (\pn => do
                  clearSTVec incBuf
                  forEachVecST pn.incoming (\(vStr, predId) => do
                    pl <- testBitST reach predId
                    whenST pl $ do
                      mpb <- readSTVec fb.blocks predId
                      let plbl = maybe "%entry" (.labelRef) mpb
                      _ <- pushSTVec incBuf ("[ " ++ vStr ++ ", " ++ plbl ++ " ]")
                      pure ())
                  pairs <- toListSTVec incBuf
                  let rhs = case pairs of
                              [] => "[ poison, %entry ]"
                              xs => fastJoinBy ", " xs
                  _ <- pushSTVec outLines ("  " ++ pn.reg ++ " = phi " ++ showLlvmTy pn.ty ++ " " ++ rhs)
                  pure ()))
              whenST (bid == 0) $
                forEachVecST fb.entryAllocas (\al => do _ <- pushSTVec outLines al; pure ())
              forEachVecST bb.insts (\inst => do _ <- pushSTVec outLines inst; pure ())
              mt <- readSTRef bb.termRef
              _ <- pushSTVec outLines (maybe "  unreachable" (.line) mt)
              pure ())))
  _ <- pushSTVec outLines "}"
  lines <- toListSTVec outLines
  pure (fastUnlines lines)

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

||| Module-scoped mutable LLVM emission context (allocated once per module, never copied).
public export
record ModCtx (0 s : Type) where
  constructor MkModCtx
  uir                 : UIRModule
  layouts             : LayoutTable
  dispatch            : Dispatch uir layouts
  opts                : LlvmEmitOptions
  unsizedCells        : SumTable s (UnsizedCells s)
  fnSigsByIdx         : STVec s FnEmitSig
  fnSigByName         : StrMap FnEmitSig
  fnOptTiers          : STVec s (FnOptTier, Bool)
  externSeenRef       : STRef s (StrMap ())
  externDecls         : STVec s String
  globals             : STVec s String
  helperFns           : STVec s String
  emittedFns          : STVec s String
  nvptxKernels        : STVec s String
  strPoolRef          : STRef s (StrMap String)
  textPoolRef         : STRef s (StrMap String)
  atomPool            : SumTable s (STNatMap s String)
  sumReleaseKnown     : STBitSet s
  sumReleaseChildDone : STBitSet s
  sumSccGroup         : SumTable s Nat
  cafGlobals          : STRef s (StrMap (), List (LlvmVal, Nat))
  mdPoolRef           : STRef s (StrMap Nat)
  mdList              : STVec s String
  debugCtx            : Maybe (DebugCtx s)
  attrGroupMapRef     : STRef s (StrMap Nat)
  attrGroupList       : STVec s String
  uniqueCounterRef    : STRef s Nat
  shardRole           : ShardRole
  helperVis           : HelperVis
  errRef              : STRef s (Maybe String)
  scratch             : FnScratch s

||| Active-function builder context: pairs module state with a live `STFnBuf`
||| so emitting into a missing function is unrepresentable by type.
public export
record EmitCtx (0 s : Type) where
  constructor MkEmitCtx
  mod : ModCtx s
  fb  : STFnBuf s

-- A certified scan fills a single preassigned result. No other constructor
-- is permitted to allocate inside that leaf.
public export
data CellSource : (0 body : FnGraph) -> Type where
  FreshCells : CellSource g
  ReservedCell : (make : UOpId) -> (items, dst : LlvmVal) ->
                 {0 counted : CounterScan m lays srcSum dstSum f sel g make cl} -> CellSource g

||| Per-function UOp lowering context with flat O(1) tables and an undo trail
||| that isolates inline loop/update sub-region SSA bindings with zero top-level cost.
public export
record FnCtx (0 s : Type) where
  constructor MkFnCtx
  emit         : EmitCtx s
  fg           : FnGraph
  fnCC         : CallConv
  cells        : CellSource fg
  nodeCap      : Nat
  rgnCap       : Nat
  nodeMap      : STNatMap s UOpNode
  argMap       : STNatMap s BlockArg
  rgnMap       : STNatMap s RegionNode
  recipes      : STVec s UOpId
  vals         : STNatMap s LlvmVal
  valTrail     : STVec s (UOpId, Maybe LlvmVal)
  scopeDepth   : STRef s Nat
  rgnEntryBB   : STNatMap s BlockId
  rgnPhis      : STNatMap s (List PhiId)
  bigCmpEqOnly : STNatMap s ()
  bigCmpEqRes  : STNatMap s LlvmVal

-- Arguments and instruction results share an ID space. Only results
-- have an instruction to inspect when choosing a lowering.
public export
lookupValueTy : FnCtx s -> UOpId -> ST s (Maybe Ty)
lookupValueTy fc = lookupValueTyST fc.nodeMap fc.argMap

buildFnSigsST : UIRModule -> LayoutTable -> LlvmEmitOptions -> ST s (STVec s FnEmitSig, StrMap FnEmitSig)
buildFnSigsST uir lays opts = do
  let nFns = length uir.fns
  sigsVec <- newSTVec nFns
  tailBits <- tailConventionsST opts.emitNvptxIr uir
  sigMapRef <- newSTRef (the (StrMap FnEmitSig) smEmpty)
  forEachST uir.fns (\fg => do
    i <- lenSTVec sigsVec
    isTail <- testBitST tailBits i
    let cc = if isTail then CCTail else CCC
        sig = MkFnEmitSig fg (llvmGlobalRef fg.fnName) cc (llvmTy lays fg.retTy)
    _ <- pushSTVec sigsVec sig
    modifySTRef sigMapRef (smInsert fg.fnName sig))
  sm <- readSTRef sigMapRef
  pure (sigsVec, sm)

||| Shared read-only module-wide signature and layout cache reused across CGU shards.
export
record SharedModMeta (0 s : Type) (0 uir : UIRModule) (0 lays : LayoutTable) where
  constructor MkSharedModMeta
  steps        : SumTable s Nat
  unsizedCells : SumTable s (UnsizedCells s)
  fnSigsByIdx  : STVec s FnEmitSig
  fnSigByName  : StrMap FnEmitSig
  fnOptTiers   : STVec s (FnOptTier, Bool)
  scratch      : FnScratch s

stripKnownSuffix : String -> String -> Maybe String
stripKnownSuffix suf s =
  let sl = length suf
      nl = length s
  in if nl >= sl && isSuffixOf suf s
       then Just (substr 0 (minus nl sl) s)
       else Nothing

parseFrameSccId : String -> Maybe Nat
parseFrameSccId nm =
  let n : Nat = length nm
      start : Maybe Nat =
        if isPrefixOf "__idr_ret_s" nm then Just 11
        else if isPrefixOf "__idr_cont_s" nm then Just 12
        else Nothing
  in case start of
       Nothing => Nothing
       Just i0 => go (minus n i0) i0 0 False
  where
    go : Nat -> Nat -> Nat -> Bool -> Maybe Nat
    go Z _ _ _ = Nothing
    go (S fuel) i acc seen =
      let c = StrIter.strCharAt nm (cast i)
      in if c >= '0' && c <= '9'
           then go fuel (S i) (acc * 10 + cast (ord c - ord '0')) True
         else if c == '_' && seen then Just acc
         else Nothing

-- Classify cold frame-overflow wrappers (`__slow`), framed workers shadowed by
-- a bounded native-stack `__fast` path, and SCC return/continuation dispatchers
-- once per module so LLVM focuses `-O3` inlining/vectorization on hot code.
classifyFnTiersST : UIRModule -> ST s (STVec s (FnOptTier, Bool))
classifyFnTiersST uir = do
  let nFns = length uir.fns
  fastBasesRef <- newSTRef (the (StrMap ()) smEmpty)
  forEachST uir.fns (\fg =>
    case stripKnownSuffix "__fast" fg.fnName of
      Just base => modifySTRef fastBasesRef (smInsert base ())
      Nothing   => pure ())
  fastBases <- readSTRef fastBasesRef
  liveFramedScc <- newSTNatMap 16
  forEachST uir.fns (\fg =>
    case stripKnownSuffix "__fr" fg.fnName of
      Just base =>
        whenST (isNothing (smLookup base fastBases)) $
          forEachST fg.nodes (\nd => case directCall nd of
            Just ct => whenJustST (parseFrameSccId ct.callee) (\sid => insertNatMap liveFramedScc sid ())
            Nothing => pure ())
      Nothing => pure ())
  tiers <- newSTVec nFns
  forEachST uir.fns (\fg => do
    tier <-
      if isSuffixOf "__slow" fg.fnName then pure (OptColdSize, True)
      else case stripKnownSuffix "__fr" fg.fnName of
        Just base => pure (if isJust (smLookup base fastBases) then (OptColdSize, False) else (OptHot, False))
        Nothing => case parseFrameSccId fg.fnName of
          Just sid => do
            hasFramedOnly <- containsNatMap liveFramedScc sid
            pure (if hasFramedOnly then (OptSize, False) else (OptColdSize, False))
          Nothing => pure (OptHot, False)
    _ <- pushSTVec tiers tier
    pure ())
  pure tiers

ctorCellBytes : LayoutTable -> Nat -> Nat -> Maybe Nat
ctorCellBytes lays sid cid = do
  si <- findSum sid lays
  cl <- findCtor cid si
  if ctorIsAtom cl then Nothing else Just (ctorTotalBytes cl)

markUnsizedCtor : SumTable s (UnsizedCells s) -> STRef s Bool -> Nat -> Nat -> ST s Bool
markUnsizedCtor unsized anyMarkedRef sid cid = do
  entry <- lookupSumEntry unsized sid
  case entry of
    Just RawSum => pure False
    Just (ReusedCtors cs) => do
      already <- containsNatMap cs cid
      ifST already (pure False) (do insertNatMap cs cid (); writeSTRef anyMarkedRef True; pure True)
    Nothing => do
      cs <- newSTNatMap 4
      insertNatMap cs cid ()
      putSumEntry unsized sid (ReusedCtors cs)
      writeSTRef anyMarkedRef True
      pure True

checkUnsized : LayoutTable -> SumTable s (UnsizedCells s) -> Nat -> Maybe Nat -> ST s Bool
checkUnsized lays unsized sid mcid = do
  entry <- lookupSumEntry unsized sid
  case entry of
    Nothing => pure False
    Just RawSum => pure True
    Just (ReusedCtors cs) => case mcid of
      Just cid => containsNatMap cs cid
      Nothing => case findSum sid lays of
        Nothing => pure True
        Just si => anyListST (\cl => containsNatMap cs cl.ctorId) si.ctors

data TokOrigin = TokUnknown | TokKnown (List (Nat, Maybe Nat, Nat))

mergeTokOrigin : TokOrigin -> TokOrigin -> TokOrigin
mergeTokOrigin TokUnknown _ = TokUnknown
mergeTokOrigin _ TokUnknown = TokUnknown
mergeTokOrigin (TokKnown a) (TokKnown b) = TokKnown (a ++ b)

localTokOriginST : LayoutTable -> STTable s Definition -> UOpId -> ST s TokOrigin
localTokOriginST lays defs tok = do
  mTok <- lookupST defs tok
  case mTok of
    Just (Result rst) => case (rst.instr, rst.src) of
      (InstReset (TakeFields srcSid srcCid), _) =>
        pure (case ctorCellBytes lays srcSid srcCid of
          Just b => TokKnown [(srcSid, Just srcCid, b)]
          Nothing => TokUnknown)
      (InstReset ReleaseFields, src :: _) => do
        mSrc <- lookupST defs src
        pure (case map defTy mSrc of
          Just (TSum srcSid) => case findSum srcSid lays >>= (.uniformCellBytes) of
            Just b => TokKnown [(srcSid, Nothing, b)]
            Nothing => TokUnknown
          _ => TokUnknown)
      _ => pure TokUnknown
    _ => pure TokUnknown

mergeTokMap : Ord k => k -> TokOrigin -> SM.SortedMap k TokOrigin -> SM.SortedMap k TokOrigin
mergeTokMap k o m = case SM.lookup k m of
  Nothing => SM.insert k o m
  Just prev => SM.insert k (mergeTokOrigin prev o) m

findRootArgIdx : UOpId -> List BlockArg -> Maybe Nat
findRootArgIdx target = go 0
  where
    go : Nat -> List BlockArg -> Maybe Nat
    go _ [] = Nothing
    go k (a :: rest) = if a.argId == target then Just k else go (S k) rest

buildArmTagMapST : FnGraph -> ST s (STNatMap s Integer)
buildArmTagMapST fg = do
  let rCap = regionCapacity fg
  tags <- newSTNatMap (max 4 rCap)
  ns <- newSTNatMap (max 4 (definitionCapacity fg))
  forEachST fg.nodes (\nd => insertNatMap ns nd.nodeId nd)
  forEachST fg.regions (\rn => do
    mTerm <- lookupNatMap ns rn.term
    whenJustST mTerm (\tn => case tn.instr of
      InstSwitch arms _ => forEachST arms (\(k, armR) => insertNatMap tags armR k)
      _ => pure ()))
  -- Propagate switch-arm tags to child regions without their own tag.
  whileFuelST (S (length fg.regions)) $ do
    changed <- newSTRef False
    forEachST fg.regions (\rn => do
      has <- containsNatMap tags rn.rgnId
      unlessST has $ whenJustST rn.parent (\p => do
        mp <- lookupNatMap tags p
        whenJustST mp (\k => do insertNatMap tags rn.rgnId k; writeSTRef changed True)))
    readSTRef changed
  pure tags

public export
newSharedModMeta : (uir : UIRModule) -> (lays : LayoutTable) -> LlvmEmitOptions -> ST s (SharedModMeta s uir lays)
newSharedModMeta uir lays opts = do
  (fnSigsByIdx, fnSigByName) <- buildFnSigsST uir lays opts
  fnOptTiers <- classifyFnTiersST uir
  scratch <- newFnScratch
  -- A reuse token carries no size and can cross function and shard boundaries.
  -- Only mark a constructor unsized when a reuse can actually supply a cell
  -- of a different (or unknown) allocation size class.
  unsized <- newSumTable lays
  depsRef <- newSTRef (the (List (Nat, Maybe Nat, Nat, Nat)) [])
  anyMarkedRef <- newSTRef False
  let markCtor = markUnsizedCtor unsized anyMarkedRef
  let hasCrossFnTok = any (\fg => any (\p => fst p == TReuseTok) fg.params) uir.fns
  paramMapRef <- newSTRef (the (SM.SortedMap (String, Nat) TokOrigin) SM.empty)
  whenST hasCrossFnTok $ do
    let nFns = length uir.fns
    fnIdxMapRef <- newSTRef (the (StrMap Nat) smEmpty)
    idx0 <- newSTRef (the Nat 0)
    forEachST uir.fns (\fg => do
      fi <- readSTRef idx0; writeSTRef idx0 (S fi)
      modifySTRef fnIdxMapRef (smInsert fg.fnName fi))
    fnIdxMap <- readSTRef fnIdxMapRef
    -- Undirected connected components over tail calls group each framed
    -- worker with its return dispatcher and continuations without crossing
    -- sentinel `InstCall` boundaries.
    uf <- newSTUnionFind (max 1 nFns)
    idxRef <- newSTRef (the Nat 0)
    forEachST uir.fns (\fg => do
      fi <- readSTRef idxRef; writeSTRef idxRef (S fi)
      forEachST fg.nodes (\nd => case nd.instr of
        InstTailCall nm => whenJustST (smLookup nm fnIdxMap) (\cfi => ignore (unionUF uf fi cfi))
        _ => pure ()))
    taintedGroups <- newSTBitSet (max 1 nFns)
    frameMapRef <- newSTRef (the (SM.SortedMap (Nat, Integer, Nat) TokOrigin) SM.empty)
    -- Pass A: collect frame-stored TReuseTok origins keyed by (group, contTag, offset).
    idxA <- newSTRef (the Nat 0)
    forEachST uir.fns (\fg => do
      fi <- readSTRef idxA; writeSTRef idxA (S fi)
      whenST (any (\nd => nd.op == OpFrameOp) fg.nodes) $ do
        defs <- definitionTableST fg
        grp <- findUF uf fi
        forEachST fg.regions (\rn => do
          let hasTokStore = any (\u => True) rn.stmts
          whenST hasTokStore $ do
            pushRef <- newSTRef (the (Maybe (UOpId, Nat)) Nothing)
            multiPush <- newSTRef False
            tokStores <- newSTVec 4
            forEachST rn.stmts (\u => do
              Just (Result nd) <- lookupST defs u | _ => pure ()
              case (nd.instr, nd.src) of
                (InstFrameOp FramePush sz, _) => do
                  prev <- readSTRef pushRef
                  case prev of
                    Nothing => writeSTRef pushRef (Just (nd.nodeId, sz))
                    Just _ => writeSTRef multiPush True
                (InstFrameOp FrameFieldStore off, [p, v]) => do
                  Just dv <- lookupST defs v | Nothing => pure ()
                  whenST (defTy dv == TReuseTok) (ignore (pushSTVec tokStores (off, p, v)))
                _ => pure ())
            nToks <- lenSTVec tokStores
            whenST (nToks > 0) $ do
              mp <- readSTRef multiPush
              mPush <- readSTRef pushRef
              case (mp, mPush) of
                (False, Just (pushId, sz)) => ifST (sz < 8) (setBitST taintedGroups grp) $ do
                  let tagOff = minus sz 8
                  tagRef <- newSTRef (the (Maybe Integer) Nothing)
                  forEachST rn.stmts (\u => do
                    Just (Result nd) <- lookupST defs u | _ => pure ()
                    case (nd.instr, nd.src) of
                      (InstFrameOp FrameFieldStore off, [p, tv]) =>
                        whenST (p == pushId && off == tagOff) $ do
                          Just (Result tnd) <- lookupST defs tv | _ => pure ()
                          case tnd.instr of
                            InstConst (CBits W64 _ raw) => writeSTRef tagRef (Just raw)
                            _ => pure ()
                      _ => pure ())
                  mTag <- readSTRef tagRef
                  case mTag of
                    Nothing => setBitST taintedGroups grp
                    Just tag => do
                      ts <- toListSTVec tokStores
                      forEachST ts (\(off, p, v) =>
                        ifST (p /= pushId) (setBitST taintedGroups grp) $ do
                          orig <- localTokOriginST lays defs v
                          modifySTRef frameMapRef (mergeTokMap (grp, tag, off) orig))
                _ => setBitST taintedGroups grp))
    -- Pass B: collect TReuseTok origins passed into function parameters.
    fMap <- readSTRef frameMapRef
    idxB <- newSTRef (the Nat 0)
    forEachST uir.fns (\fg => do
      fi <- readSTRef idxB; writeSTRef idxB (S fi)
      let usesTok = any (\nd => nd.ty == TReuseTok) fg.nodes || any (\p => fst p == TReuseTok) fg.params
      whenST usesTok $ do
        defs <- definitionTableST fg
        grp <- findUF uf fi
        tainted <- testBitST taintedGroups grp
        armTags <- ifST (any (\nd => nd.op == OpFrameOp) fg.nodes)
                     (buildArmTagMapST fg) (newSTNatMap 1)
        forEachST fg.nodes (\nd => whenJustST (directCall nd) (\ct => let calleeNm = ct.callee in do
          let walkArgs : Nat -> List UOpId -> ST s ()
              walkArgs _ [] = pure ()
              walkArgs k (u :: us) = do
                Just du <- lookupST defs u | Nothing => walkArgs (S k) us
                whenST (defTy du == TReuseTok) $ do
                  orig <- case du of
                    Result rn => case rn.instr of
                      InstReset _ => localTokOriginST lays defs u
                      InstFrameOp FrameFieldLoad off =>
                        ifST tainted (pure TokUnknown) $ do
                          mTag <- lookupNatMap armTags rn.home
                          pure (case mTag of
                            Just tag => fromMaybe TokUnknown (SM.lookup (grp, tag, off) fMap)
                            Nothing => TokUnknown)
                      _ => pure TokUnknown
                    _ => pure TokUnknown
                  modifySTRef paramMapRef (mergeTokMap (calleeNm, k) orig)
                walkArgs (S k) us
          walkArgs 0 nd.src)))
  paramMap <- readSTRef paramMapRef
  forEachST uir.fns (\fg => do
    let needsScan = any (\nd => nd.op == OpReuse || nd.op == OpAlloc) fg.nodes
    whenST needsScan $ do
      defs <- definitionTableST fg
      let rootArgs = fromMaybe [] fg.rootArgs
      forEachST fg.nodes (\nd => case nd.instr of
        InstReuse sid cid plan =>
          unlessST (keepsTag plan) $ case nd.src of
            tok :: _ => do
              let dstBytes = ctorCellBytes lays sid cid
              mTok <- lookupST defs tok
              orig <- case mTok of
                Just (Result _) => localTokOriginST lays defs tok
                Just (Argument rId _) =>
                  ifST (rId == fg.root && fg.fnName /= uir.entryName)
                    (pure (case findRootArgIdx tok rootArgs of
                       Just k => fromMaybe TokUnknown (SM.lookup (fg.fnName, k) paramMap)
                       Nothing => TokUnknown))
                    (pure TokUnknown)
                Nothing => pure TokUnknown
              case orig of
                TokKnown srcs@(_ :: _) =>
                  if isJust dstBytes && all (\(_, _, b) => Just b == dstBytes) srcs
                    then forEachST srcs (\(srcSid, mSrcCid, _) =>
                           unlessST (srcSid == sid && mSrcCid == Just cid)
                             (modifySTRef depsRef ((srcSid, mSrcCid, sid, cid) ::)))
                    else ignore (markCtor sid cid)
                _ => ignore (markCtor sid cid)
            [] => ignore (markCtor sid cid)
        InstAlloc _ => case nd.ty of
          TSum sid => do putSumEntry unsized sid RawSum; writeSTRef anyMarkedRef True
          _ => pure ()
        _ => pure ()))
  -- Propagate unsized taint along same-size cross-constructor reuse edges.
  anyMarked <- readSTRef anyMarkedRef
  whenST anyMarked $ do
    deps <- readSTRef depsRef
    whileFuelST (S (length deps)) (do
      changed <- newSTRef False
      forEachST deps (\(srcSid, mSrcCid, dstSid, dstCid) => do
        bad <- checkUnsized lays unsized srcSid mSrcCid
        whenST bad $ do
          added <- markCtor dstSid dstCid
          whenST added (writeSTRef changed True))
      readSTRef changed)
  steps <- newSumTable lays
  pure (MkSharedModMeta steps unsized fnSigsByIdx fnSigByName fnOptTiers scratch)

-- Resolve the entire plan before the first shard can import a release.
-- A recursive group owns one entry per sum, with initial depth zero.
export
indexSteps : SumTable s Nat -> List ReleaseGroup -> ST s ()
indexSteps steps groups = forEachST groups (\g =>
  case g.releaseKind of
    RelStepped c => forEachST g.members (\si => putSumEntry steps si.sumId c)
    _ => pure ())

export
indexShards : SharedModMeta s wire lays -> List CguShard -> ST s ()
indexShards meta units = forEachST units (indexSteps meta.steps . releases)

splitDebugPath : String -> (String, String)
splitDebugPath path =
  case break (== '/') (reverse (unpack path)) of
    (revBase, '/' :: revDir) =>
      let dir  = pack (reverse revDir)
          file = pack (reverse revBase)
      in (if dir == "" then "/" else dir, if file == "" then path else file)
    _ => (".", if path == "" then "idris_module.idr" else path)

public export
newModCtxFromShared : (uir : UIRModule) -> (lays : LayoutTable) -> LlvmEmitOptions ->
                      Dispatch uir lays -> SharedModMeta s uir lays -> Nat -> ST s (ModCtx s)
newModCtxFromShared uir lays opts jobs shared fnHint = do
  externSeenRef <- newSTRef (the (StrMap ()) smEmpty)
  externDecls <- newSTVec 32
  globals <- newSTVec 32
  helperFns <- newSTVec 16
  emittedFns <- newSTVec (max 16 fnHint)
  nvptxKernels <- newSTVec 4
  strPoolRef <- newSTRef (the (StrMap String) smEmpty)
  textPoolRef <- newSTRef (the (StrMap String) smEmpty)
  atomPool <- newSumTable lays
  sumReleaseKnown <- newSTBitSet (sumCount lays)
  sumReleaseChildDone <- newSTBitSet (sumCount lays)
  cafGlobals <- newSTRef (smEmpty, [])
  mdPoolRef <- newSTRef (smInsert "!{}" (the Nat 0) smEmpty)
  mdList <- newSTVec 16
  _ <- pushSTVec mdList "!{}"
  mDbg <- ifST (opts.debugInfo && not opts.emitNvptxIr && hwBackend opts.target.hw == BackendCpu)
            (do let defPath = if opts.programName == "" then "idris_module.idr" else opts.programName
                    (defDir, defFile) = splitDebugPath defPath
                    optStr = if opts.optimize then "true" else "false"
                fId <- pushSTVec mdList ("!DIFile(filename: \"" ++ escapeLlvmString defFile
                                         ++ "\", directory: \"" ++ escapeLlvmString defDir ++ "\")")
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
  errRef <- newSTRef (the (Maybe String) Nothing)
  pure (MkModCtx uir lays jobs opts shared.unsizedCells shared.fnSigsByIdx shared.fnSigByName shared.fnOptTiers
          externSeenRef externDecls globals helperFns emittedFns nvptxKernels
          strPoolRef textPoolRef atomPool
          sumReleaseKnown sumReleaseChildDone shared.steps
          cafGlobals mdPoolRef mdList mDbg attrGroupMapRef attrGroupList
          uniqueCounterRef ShardSingle VisInternal errRef shared.scratch)

public export
newModCtx : UIRModule -> LayoutTable -> LlvmEmitOptions -> ST s (ModCtx s)
newModCtx uir lays opts = do
  shared <- newSharedModMeta uir lays opts
  newModCtxFromShared uir lays opts serial shared (length uir.fns)

||| Bind an SSA value in `fc.vals`, logging to `valTrail` only inside inline scopes.
public export
bindVal : FnCtx s -> UOpId -> LlvmVal -> ST s ()
bindVal fc uid val = do
  d <- readSTRef fc.scopeDepth
  whenST (d > 0) $ do
    prev <- lookupNatMap fc.vals uid
    _ <- pushSTVec fc.valTrail (uid, prev)
    pure ()
  insertNatMap fc.vals uid val

||| Isolate inner `vals` mutations inside an inline loop/update sub-region so
||| inner SSA definitions can never escape to violate outer LLVM dominance.
public export
withInlineScope : FnCtx s -> ST s a -> ST s a
withInlineScope fc act = do
  mark <- lenSTVec fc.valTrail
  modifySTRef fc.scopeDepth S
  res <- act
  modifySTRef fc.scopeDepth pred
  curLen <- lenSTVec fc.valTrail
  forRangeST mark curLen (\_ => do
    mp <- popSTVec fc.valTrail
    whenJustST mp (\(uid, mPrev) => case mPrev of
      Just old => insertNatMap fc.vals uid old
      Nothing  => deleteNatMap fc.vals uid))
  pure res

-- 6. Module-Level and Hot Per-Function IR Builder Primitives

public export
recordError : ModCtx s -> String -> ST s ()
recordError mod msg = do
  cur <- readSTRef mod.errRef
  whenST (isNothing cur) (writeSTRef mod.errRef (Just msg))

public export
hasError : ModCtx s -> ST s Bool
hasError mod = do cur <- readSTRef mod.errRef; pure (isJust cur)

public export
failEmitVal : EmitCtx s -> String -> ST s LlvmVal
failEmitVal ctx msg = do recordError ctx.mod msg; pure unitVal

public export
freshUnique : ModCtx s -> ST s Nat
freshUnique mod = do
  n <- readSTRef mod.uniqueCounterRef
  writeSTRef mod.uniqueCounterRef (S n)
  pure n

public export
internAttrGroup : ModCtx s -> String -> ST s (Maybe Nat)
internAttrGroup _ "" = pure Nothing
internAttrGroup mod txt = do
  am <- readSTRef mod.attrGroupMapRef
  case smLookup txt am of
    Just gid => pure (Just gid)
    Nothing  => do
      gid <- pushSTVec mod.attrGroupList txt
      writeSTRef mod.attrGroupMapRef (smInsert txt gid am)
      pure (Just gid)

public export
internMd : ModCtx s -> String -> ST s Nat
internMd mod body = do
  mp <- readSTRef mod.mdPoolRef
  case smLookup body mp of
    Just mid => pure mid
    Nothing  => do
      mid <- pushSTVec mod.mdList body
      writeSTRef mod.mdPoolRef (smInsert body mid mp)
      pure mid

public export
freshDistinctMd : ModCtx s -> String -> ST s Nat
freshDistinctMd mod body = pushSTVec mod.mdList ("distinct " ++ body)

||| Allocate a self-referencing distinct loop metadata node `!lid = distinct !{!lid, !m1, ...}`.
public export
freshSelfRefLoopMd : ModCtx s -> List Nat -> ST s Nat
freshSelfRefLoopMd mod extras = do
  lid <- lenSTVec mod.mdList
  let refs = fastJoinBy ", " (map (\m => "!" ++ show m) (lid :: extras))
  _ <- pushSTVec mod.mdList ("distinct !{" ++ refs ++ "}")
  pure lid

public export
declareExtern : ModCtx s -> ExternDecl -> ST s String
declareExtern mod decl = do
  seen <- readSTRef mod.externSeenRef
  case smLookup decl.name seen of
    Just _  => pure decl.name
    Nothing => do
      mGrp <- internAttrGroup mod decl.fnAttrs
      _ <- pushSTVec mod.externDecls (formatExternDecl mGrp decl)
      modifySTRef mod.externSeenRef (smInsert decl.name ())
      pure decl.name

public export
declareHiddenExtern : ModCtx s -> ExternDecl -> ST s String
declareHiddenExtern mod decl = do
  seen <- readSTRef mod.externSeenRef
  case smLookup decl.name seen of
    Just _  => pure decl.name
    Nothing => do
      mGrp <- internAttrGroup mod decl.fnAttrs
      _ <- pushSTVec mod.externDecls (formatHiddenExternDecl mGrp decl)
      modifySTRef mod.externSeenRef (smInsert decl.name ())
      pure decl.name

public export
addGlobal : ModCtx s -> String -> ST s ()
addGlobal mod l = do _ <- pushSTVec mod.globals l; pure ()

promoteInternalToHidden : String -> String
promoteInternalToHidden hdr =
  if isPrefixOf "define internal dso_local " hdr
    then "define dso_local hidden " ++ substr 26 (minus (length hdr) 26) hdr
  else if isPrefixOf "define internal " hdr
    then "define hidden " ++ substr 16 (minus (length hdr) 16) hdr
  else hdr

internDebugFile : ModCtx s -> DebugCtx s -> String -> ST s Nat
internDebugFile mod dctx path =
  if path == "" then pure dctx.defaultFile
  else do
    fp <- readSTRef dctx.filePoolRef
    case smLookup path fp of
      Just fid => pure fid
      Nothing => do
        let (dir, file) = splitDebugPath path
        fid <- internMd mod ("!DIFile(filename: \"" ++ escapeLlvmString file
                             ++ "\", directory: \"" ++ escapeLlvmString dir ++ "\")")
        writeSTRef dctx.filePoolRef (smInsert path fid fp)
        pure fid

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
    let ln  = case mLoc of Just loc => if loc.line > 0 then loc.line else 1; Nothing => 1
        col = case mLoc of Just loc => if loc.col > 0 then loc.col else 1; Nothing => 1
        spFlags = if mod.opts.optimize
                    then "DISPFlagDefinition | DISPFlagOptimized"
                    else "DISPFlagDefinition"
    spId <- freshDistinctMd mod
              ("!DISubprogram(name: \"" ++ escapeLlvmString dispName
               ++ "\", linkageName: \"" ++ escapeLlvmString linkName
               ++ "\", scope: !" ++ show fId
               ++ ", file: !" ++ show fId
               ++ ", line: " ++ show ln
               ++ ", type: !" ++ show dctx.subTyId
               ++ ", scopeLine: " ++ show ln
               ++ ", flags: DIFlagPrototyped, spFlags: " ++ spFlags
               ++ ", unit: !" ++ show dctx.cuId ++ ")")
    locId <- internMd mod ("!DILocation(line: " ++ show ln ++ ", column: " ++ show col ++ ", scope: !" ++ show spId ++ ")")
    pure (" !dbg !" ++ show spId, Just locId)

public export
withHelperFnBuf : ModCtx s -> String -> Maybe Nat -> (EmitCtx s -> ST s ()) -> ST s ()
withHelperFnBuf mod hdr dbgLoc body = do
  let effHdr = case mod.helperVis of
                 VisInternal => hdr
                 VisHidden   => promoteInternalToHidden hdr
  fb <- newSTFnBuf effHdr dbgLoc
  body (MkEmitCtx mod fb)
  ir <- renderFnBufST mod.scratch fb
  _ <- pushSTVec mod.helperFns ir
  pure ()

public export
withEmittedFnBuf : ModCtx s -> String -> Maybe Nat -> (STFnBuf s -> ST s ()) -> ST s ()
withEmittedFnBuf mod hdr dbgLoc body = do
  fb <- newSTFnBuf hdr dbgLoc
  body fb
  ir <- renderFnBufST mod.scratch fb
  _ <- pushSTVec mod.emittedFns ir
  pure ()

public export
freshReg : EmitCtx s -> String -> ST s String
freshReg ctx tag = do
  n <- readSTRef ctx.fb.nextRegRef
  writeSTRef ctx.fb.nextRegRef (S n)
  pure ("%" ++ (if tag == "" then "t" ++ show n else tag ++ "." ++ show n))

public export
mkBB : EmitCtx s -> String -> ST s BlockId
mkBB ctx tag = do
  bid <- lenSTVec ctx.fb.blocks
  let lbl = if tag == "" then "bb." ++ show bid else tag ++ "." ++ show bid
  bb <- newSTBlock bid lbl
  _ <- pushSTVec ctx.fb.blocks bb
  pure bid

public export
getInsertBlock : EmitCtx s -> ST s BlockId
getInsertBlock ctx = do
  bb <- readSTRef ctx.fb.curBlockRef
  pure bb.bbId

public export
setInsertPoint : EmitCtx s -> BlockId -> ST s ()
setInsertPoint ctx bid = do
  mbb <- readSTVec ctx.fb.blocks bid
  case mbb of
    Just bb => writeSTRef ctx.fb.curBlockRef bb
    Nothing => recordError ctx.mod ("setInsertPoint: unknown block " ++ show bid)

public export
getBlockLabelRef : EmitCtx s -> BlockId -> ST s String
getBlockLabelRef ctx bid = do
  mbb <- readSTVec ctx.fb.blocks bid
  case mbb of
    Just bb => pure bb.labelRef
    Nothing => do recordError ctx.mod ("unknown block " ++ show bid); pure "%entry"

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
  mLoc <- readSTRef ctx.fb.dbgLocRef
  let text = case mLoc of
               Nothing  => "  " ++ line
               Just lid => "  " ++ line ++ ", !dbg !" ++ show lid
  _ <- pushSTVec bb.insts text
  pure ()

public export
emitTermWithSuccs : EmitCtx s -> String -> List BlockId -> ST s ()
emitTermWithSuccs ctx line scs = do
  bb <- readSTRef ctx.fb.curBlockRef
  mt <- readSTRef bb.termRef
  whenST (isNothing mt) $ do
    mLoc <- readSTRef ctx.fb.dbgLocRef
    let text = case mLoc of
                 Nothing  => "  " ++ line
                 Just lid => "  " ++ line ++ ", !dbg !" ++ show lid
    writeSTRef bb.termRef (Just (MkBlockTerm text scs))

public export
emitTerm : EmitCtx s -> String -> ST s ()
emitTerm ctx line = emitTermWithSuccs ctx line []

public export
emitEntryAlloca : EmitCtx s -> String -> LlvmTy -> Nat -> ST s LlvmVal
emitEntryAlloca ctx tag ty align = do
  reg <- freshReg ctx tag
  mLoc <- readSTRef ctx.fb.dbgLocRef
  let al = if align > 1 then ", align " ++ show align else ""
      dbg = maybe "" (\lid => ", !dbg !" ++ show lid) mLoc
  _ <- pushSTVec ctx.fb.entryAllocas ("  " ++ reg ++ " = alloca " ++ showLlvmTy ty ++ al ++ dbg)
  pure (mkReg lPtr reg)

public export
createPhiIn : EmitCtx s -> BlockId -> LlvmTy -> String -> ST s (PhiId, LlvmVal)
createPhiIn ctx bid ty tag = do
  reg <- freshReg ctx tag
  mbb <- readSTVec ctx.fb.blocks bid
  case mbb of
    Nothing => do recordError ctx.mod ("createPhiIn: unknown block " ++ show bid); pure (0, mkReg ty reg)
    Just bb => do
      inc <- newSTVec 4
      pid <- pushSTVec ctx.fb.phis (MkSTPhi reg ty inc)
      _ <- pushSTVec bb.phiIds pid
      pure (pid, mkReg ty reg)

public export
createPhi : EmitCtx s -> LlvmTy -> String -> ST s (PhiId, LlvmVal)
createPhi ctx ty tag = do
  cur <- getInsertBlock ctx
  createPhiIn ctx cur ty tag

public export
addPhiIncoming : EmitCtx s -> PhiId -> LlvmVal -> BlockId -> ST s ()
addPhiIncoming ctx pid val predBB = do
  mpn <- readSTVec ctx.fb.phis pid
  case mpn of
    Nothing => recordError ctx.mod ("unknown phi " ++ show pid)
    Just pn => do _ <- pushSTVec pn.incoming (val.repr, predBB); pure ()

-- Structured loops use the enclosing region emitter.

public export
RegionExit : Type
RegionExit = ReturnMode (BlockId, Maybe PhiId)

public export
LowerRegionFn : Type -> Type
LowerRegionFn s = FnCtx s -> RegionId -> RegionExit -> ST s ()
