-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Core LLVM 24 text-IR emitter types, zero-alloc typed LLVM IR types/values,
||| flat O(1) `Linear.ST` basic-block/PHI function buffer with `STWorklist`
||| dead-block pruning, and split `ModCtx` / `EmitCtx` / `FnCtx` emission contexts.
module UOp.Emit.LLVM.Types

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Emit.Driver
import UOp.Emit.LLVM.Shard
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Borrow
import UOp.Pass.Layout
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

-- 1. Emit Options & Canonical Node Flags

public export
record LlvmEmitOptions where
  constructor MkLlvmEmitOptions
  target         : TargetProfile
  checkedRuntime : Bool
  optimize       : Bool
  emitNvptxIr    : Bool
  programName    : String

public export
defaultEmitOptions : TargetProfile -> LlvmEmitOptions
defaultEmitOptions tp = MkLlvmEmitOptions tp False True (tp.hw.backend == BackendPTX) "a.out"

public export nfStaticCell, nfMustTail, nfGpuKernel, nfTrmcLoop, nfInvariantLoad, nfNoAlias, nfAsyncCopy, nfTensorMma, nfFrameStack : Bits16
nfStaticCell = 1; nfMustTail = 2; nfGpuKernel = 4; nfTrmcLoop = 8
nfInvariantLoad = 16; nfNoAlias = 32; nfAsyncCopy = 64; nfTensorMma = 128; nfFrameStack = 256

public export
hasNodeFlag : Bits16 -> Bits16 -> Bool
hasNodeFlag fl bit = (fl .&. bit) /= 0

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
  public export
  llvmTy : LayoutTable -> Ty -> LlvmTy
  llvmTy lays t = case t of
    TUnit => lI8; TBool => lI1; TInt w _ => LInt (widthBits w)
    TF64 => lF64; TF32 => lF32; TF16 => lF16; TBF16 => lBF16
    TF8E4M3 => lI8; TF8E5M2 => lI8; TPacked4 _ => lI8
    TVec n el => LVec n (llvmTy lays el)
    TChar => lI32; TBig => lI64; THandle => lI64; TBuilder => lBuilderTy
    TSum sid => case findSum sid lays of
      Just si => case si.repr of
        SLZeroWord    => lI8
        SLPureEnum nc => if nc <= 256 then lI8 else lI16
        _             => lPtr
      Nothing => lPtr
    TProd []  => lI8
    TProd els => LStruct False (llvmTyList lays els)
    _ => lPtr

  llvmTyList : LayoutTable -> List Ty -> List LlvmTy
  llvmTyList _    []        = []
  llvmTyList lays (x :: xs) = llvmTy lays x :: llvmTyList lays xs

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

escapeIdent : List Char -> List Char
escapeIdent [] = []
escapeIdent (c :: cs) =
  let o = ord c
  in if o >= 32 && o < 127 && c /= '"' && c /= '\\'
       then c :: escapeIdent cs
       else let b : Bits8 = cast (o `mod` 256)
            in '\\' :: hexNibble (shiftR b 4) :: hexNibble (b .&. 15) :: escapeIdent cs

public export
escapeLlvmString : String -> String
escapeLlvmString s = pack (escapeIdent (unpack s))

public export
llvmIdent : String -> String
llvmIdent s = case unpack s of
  []        => "\"\""
  (c :: cs) => if isBareIdentChar True c && all (isBareIdentChar False) cs
                 then s
                 else "\"" ++ pack (escapeIdent (c :: cs)) ++ "\""

public export
llvmGlobalRef : String -> String
llvmGlobalRef s = "@" ++ llvmIdent s

public export
llvmLocalRef : String -> String
llvmLocalRef s = "%" ++ llvmIdent s

-- 3. Conventions, Extern Declarations & Function Signature Summary

public export data ReturnMode = RMFnReturn | RMInlineExit
public export data CallConv   = CCC | CCTail
public export data Linkage    = LinkExternal | LinkInternal | LinkPrivate
public export data HelperVis  = VisInternal | VisHidden
public export data LlvmMemEff = EffDefault | EffNone | EffReadOnly | EffArgMemRead

public export
Eq ReturnMode where
  RMFnReturn   == RMFnReturn   = True
  RMInlineExit == RMInlineExit = True
  _            == _            = False

public export
Eq CallConv where
  CCC    == CCC    = True
  CCTail == CCTail = True
  _      == _      = False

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
  name      : String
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

public export
forEachVecST : STVec s a -> (a -> ST s ()) -> ST s ()
forEachVecST v f = do
  n <- lenSTVec v
  forRangeST 0 n (\i => do mx <- readSTVec v i; whenJustST mx f)

public export
mapListST : (a -> ST s b) -> List a -> ST s (List b)
mapListST _ [] = pure []
mapListST f xs = do
  acc <- newSTRef (the (List b) [])
  forEachST xs (\x => do y <- f x; modifySTRef acc (y ::))
  rev <- readSTRef acc
  pure (reverse rev)

newSTBlock : BlockId -> String -> ST s (STBlock s)
newSTBlock bid lbl = do
  ps <- newSTVec 4
  is <- newSTVec 8
  tr <- newSTRef (the (Maybe BlockTerm) Nothing)
  pure (MkSTBlock bid lbl ("%" ++ lbl) ps is tr)

public export
newSTFnBuf : String -> ST s (STFnBuf s)
newSTFnBuf hdr = do
  nr <- newSTRef (the Nat 0)
  bb0 <- newSTBlock 0 "entry"
  cb <- newSTRef bb0
  bs <- newSTVec 8
  _ <- pushSTVec bs bb0
  ps <- newSTVec 8
  as <- newSTVec 4
  pure (MkSTFnBuf hdr nr cb bs ps as)

||| Reusable per-function scratch tables allocated once per module and cleared
||| in O(high-water mark) between top-level functions (zero per-fn table churn).
public export
record FnScratch (0 s : Type) where
  constructor MkFnScratch
  nodeMap      : STNatMap s UOpNode
  rgnMap       : STNatMap s RegionNode
  stmtBitsRef  : STRef s (STBitSet s)
  pureByRegion : STNatMap s (List UOpId)
  vals         : STNatMap s LlvmVal
  valTrail     : STVec s (UOpId, Maybe LlvmVal)
  scopeDepth   : STRef s Nat
  rgnEntryBB   : STNatMap s BlockId
  rgnPhis      : STNatMap s (List PhiId)
  bfsChildMap  : STNatMap s (List RegionId)
  bfsQueue     : STVec s RegionId
  renderLines  : STVec s String
  renderIncBuf : STVec s String

newFnScratch : ST s (FnScratch s)
newFnScratch = do
  nm <- newSTNatMap 64
  rm <- newSTNatMap 32
  sb <- newSTBitSet 64
  sbRef <- newSTRef sb
  pr <- newSTNatMap 32
  vs <- newSTNatMap 64
  vt <- newSTVec 16
  sd <- newSTRef (the Nat 0)
  rb <- newSTNatMap 32
  rp <- newSTNatMap 32
  bc <- newSTNatMap 32
  bq <- newSTVec 32
  rl <- newSTVec 64
  ri <- newSTVec 8
  pure (MkFnScratch nm rm sbRef pr vs vt sd rb rp bc bq rl ri)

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

||| Module-scoped mutable LLVM emission context (allocated once per module, never copied).
public export
record ModCtx (0 s : Type) where
  constructor MkModCtx
  uir                 : UIRModule
  layouts             : LayoutTable
  opts                : LlvmEmitOptions
  sumTbl              : STNatMap s SumLayoutInfo
  sumCap              : Nat
  unsizedCells        : STNatMap s (UnsizedCells s)
  fnSigsByIdx         : STVec s FnEmitSig
  fnSigByName         : StrMap FnEmitSig
  externSeenRef       : STRef s (StrMap ())
  externDecls         : STVec s String
  globals             : STVec s String
  helperFns           : STVec s String
  emittedFns          : STVec s String
  nvptxKernels        : STVec s String
  strPoolRef          : STRef s (StrMap String)
  textPoolRef         : STRef s (StrMap String)
  atomPool            : STNatMap s (STNatMap s String)
  sumReleaseDone      : STBitSet s
  sumReleaseChildDone : STBitSet s
  sumSccStepDone      : STBitSet s
  sumSccGroup         : STNatMap s Nat
  sccPopDoneRef       : STRef s Bool
  memoTrackDoneRef    : STRef s Bool
  memoUntrackDoneRef  : STRef s Bool
  liveMemoHeadRef     : STRef s Bool
  cafGlobals          : STVec s (String, String)
  mdPoolRef           : STRef s (StrMap Nat)
  mdList              : STVec s String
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

||| Per-function UOp lowering context with flat O(1) tables and an undo trail
||| that isolates inline loop/update sub-region SSA bindings with zero top-level cost.
public export
record FnCtx (0 s : Type) where
  constructor MkFnCtx
  emit         : EmitCtx s
  fg           : FnGraph
  fnCC         : CallConv
  fnRetTy      : LlvmTy
  nodeCap      : Nat
  rgnCap       : Nat
  nodeMap      : STNatMap s UOpNode
  rgnMap       : STNatMap s RegionNode
  pureByRegion : STNatMap s (List UOpId)
  vals         : STNatMap s LlvmVal
  valTrail     : STVec s (UOpId, Maybe LlvmVal)
  scopeDepth   : STRef s Nat
  rgnEntryBB   : STNatMap s BlockId
  rgnPhis      : STNatMap s (List PhiId)

buildFnSigsST : UIRModule -> LayoutTable -> LlvmEmitOptions -> ST s (STVec s FnEmitSig, StrMap FnEmitSig)
buildFnSigsST uir lays opts = do
  let nFns = length uir.fns
  sigsVec <- newSTVec nFns
  ifST opts.emitNvptxIr
    (do sigMapRef <- newSTRef (the (StrMap FnEmitSig) smEmpty)
        forEachST uir.fns (\fg => do
          let sig = MkFnEmitSig fg.fnName (llvmGlobalRef fg.fnName) CCC (llvmTy lays fg.retTy)
          _ <- pushSTVec sigsVec sig
          modifySTRef sigMapRef (smInsert fg.fnName sig))
        sm <- readSTRef sigMapRef
        pure (sigsVec, sm))
    (do retByIdx <- newSTVec nFns
        nameIdxRef <- newSTRef (the (StrMap Nat) smEmpty)
        idxRef <- newSTRef (the Nat 0)
        forEachST uir.fns (\fg => do
          i <- readSTRef idxRef
          writeSTRef idxRef (S i)
          _ <- pushSTVec retByIdx fg.retTy
          modifySTRef nameIdxRef (smInsert fg.fnName i))
        nameIdx <- readSTRef nameIdxRef
        tailBits <- newSTBitSet nFns
        writeSTRef idxRef 0
        forEachST uir.fns (\fg => do
          callerIdx <- readSTRef idxRef
          writeSTRef idxRef (S callerIdx)
          let callerRet = fg.retTy
          forEachST fg.nodes (\nd =>
            whenST (nd.op == OpTailCall && hasNodeFlag nd.flags nfMustTail) $
              case nd.arg of
                ArgCall idx nm =>
                  let mCallee = if nm /= "" then smLookup nm nameIdx else Just idx
                  in whenJustST mCallee (\ci => do
                       mCret <- readSTVec retByIdx ci
                       whenST (mCret == Just callerRet) $ do
                         setBitST tailBits callerIdx
                         setBitST tailBits ci)
                _ => pure ()))
        sigMapRef <- newSTRef (the (StrMap FnEmitSig) smEmpty)
        writeSTRef idxRef 0
        forEachST uir.fns (\fg => do
          i <- readSTRef idxRef
          writeSTRef idxRef (S i)
          isTail <- testBitST tailBits i
          let cc  = if isTail then CCTail else CCC
              sig = MkFnEmitSig fg.fnName (llvmGlobalRef fg.fnName) cc (llvmTy lays fg.retTy)
          _ <- pushSTVec sigsVec sig
          modifySTRef sigMapRef (smInsert fg.fnName sig))
        sm <- readSTRef sigMapRef
        pure (sigsVec, sm))

||| Shared read-only module-wide signature and layout cache reused across CGU shards.
public export
record SharedModMeta (0 s : Type) where
  constructor MkSharedModMeta
  sumTbl      : STNatMap s SumLayoutInfo
  sumCap      : Nat
  unsizedCells : STNatMap s (UnsizedCells s)
  fnSigsByIdx : STVec s FnEmitSig
  fnSigByName : StrMap FnEmitSig
  scratch     : FnScratch s

public export
newSharedModMeta : UIRModule -> LayoutTable -> LlvmEmitOptions -> ST s (SharedModMeta s)
newSharedModMeta uir lays opts = do
  (sumTbl, sumCap) <- buildSumLayoutTblST lays
  (fnSigsByIdx, fnSigByName) <- buildFnSigsST uir lays opts
  scratch <- newFnScratch
  -- A reuse token carries no size and can cross function and shard boundaries.
  unsized <- newSTNatMap sumCap
  forEachST uir.fns (\fg => forEachST fg.nodes (\nd => case nd.instr of
    InstReuse sid cid _ => do
      entry <- lookupNatMap unsized sid
      case entry of
        Just RawSum => pure ()
        Just (ReusedCtors cs) => insertNatMap cs cid ()
        Nothing => do
          cs <- newSTNatMap 4
          insertNatMap cs cid ()
          insertNatMap unsized sid (ReusedCtors cs)
    InstAlloc _ => case nd.ty of TSum sid => insertNatMap unsized sid RawSum; _ => pure ()
    _ => pure ()))
  pure (MkSharedModMeta sumTbl sumCap unsized fnSigsByIdx fnSigByName scratch)

public export
newModCtxFromShared : UIRModule -> LayoutTable -> LlvmEmitOptions -> SharedModMeta s -> Nat -> ST s (ModCtx s)
newModCtxFromShared uir lays opts shared fnHint = do
  externSeenRef <- newSTRef (the (StrMap ()) smEmpty)
  externDecls <- newSTVec 32
  globals <- newSTVec 32
  helperFns <- newSTVec 16
  emittedFns <- newSTVec (max 16 fnHint)
  nvptxKernels <- newSTVec 4
  strPoolRef <- newSTRef (the (StrMap String) smEmpty)
  textPoolRef <- newSTRef (the (StrMap String) smEmpty)
  atomPool <- newSTNatMap 16
  sumReleaseDone <- newSTBitSet shared.sumCap
  sumReleaseChildDone <- newSTBitSet shared.sumCap
  sumSccStepDone <- newSTBitSet shared.sumCap
  sumSccGroup <- newSTNatMap shared.sumCap
  sccPopDoneRef <- newSTRef False
  memoTrackDoneRef <- newSTRef False
  memoUntrackDoneRef <- newSTRef False
  liveMemoHeadRef <- newSTRef False
  cafGlobals <- newSTVec 8
  mdPoolRef <- newSTRef (smInsert "!{}" (the Nat 0) smEmpty)
  mdList <- newSTVec 16
  _ <- pushSTVec mdList "!{}"
  attrGroupMapRef <- newSTRef (the (StrMap Nat) smEmpty)
  attrGroupList <- newSTVec 16
  uniqueCounterRef <- newSTRef (the Nat 0)
  errRef <- newSTRef (the (Maybe String) Nothing)
  pure (MkModCtx uir lays opts shared.sumTbl shared.sumCap shared.unsizedCells shared.fnSigsByIdx shared.fnSigByName
          externSeenRef externDecls globals helperFns emittedFns nvptxKernels
          strPoolRef textPoolRef atomPool
          sumReleaseDone sumReleaseChildDone sumSccStepDone sumSccGroup
          sccPopDoneRef memoTrackDoneRef memoUntrackDoneRef liveMemoHeadRef
          cafGlobals mdPoolRef mdList attrGroupMapRef attrGroupList
          uniqueCounterRef ShardSingle VisInternal errRef shared.scratch)

public export
newModCtx : UIRModule -> LayoutTable -> LlvmEmitOptions -> ST s (ModCtx s)
newModCtx uir lays opts = do
  shared <- newSharedModMeta uir lays opts
  newModCtxFromShared uir lays opts shared (length uir.fns)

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

||| Build a fresh isolated `FnCtx` for a memo eval helper sharing read-only graph tables.
public export
newIsolatedFnCtx : EmitCtx s -> FnCtx s -> CallConv -> LlvmTy -> ST s (FnCtx s)
newIsolatedFnCtx subEmit fc cc retTy = do
  vals <- newSTNatMap fc.nodeCap
  trail <- newSTVec 8
  depth <- newSTRef (the Nat 0)
  rgnBB <- newSTNatMap fc.rgnCap
  rgnPh <- newSTNatMap fc.rgnCap
  pure (MkFnCtx subEmit fc.fg cc retTy fc.nodeCap fc.rgnCap
          fc.nodeMap fc.rgnMap fc.pureByRegion vals trail depth rgnBB rgnPh)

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
lookupSum : ModCtx s -> Nat -> ST s (Maybe SumLayoutInfo)
lookupSum mod sid = lookupNatMap mod.sumTbl sid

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

public export
withHelperFnBuf : ModCtx s -> String -> (EmitCtx s -> ST s ()) -> ST s ()
withHelperFnBuf mod hdr body = do
  let effHdr = case mod.helperVis of
                 VisInternal => hdr
                 VisHidden   => promoteInternalToHidden hdr
  fb <- newSTFnBuf effHdr
  body (MkEmitCtx mod fb)
  ir <- renderFnBufST mod.scratch fb
  _ <- pushSTVec mod.helperFns ir
  pure ()

public export
withEmittedFnBuf : ModCtx s -> String -> (EmitCtx s -> ST s ()) -> ST s ()
withEmittedFnBuf mod hdr body = do
  fb <- newSTFnBuf hdr
  body (MkEmitCtx mod fb)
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
  _ <- pushSTVec bb.insts ("  " ++ line)
  pure ()

public export
emitTermWithSuccs : EmitCtx s -> String -> List BlockId -> ST s ()
emitTermWithSuccs ctx line scs = do
  bb <- readSTRef ctx.fb.curBlockRef
  mt <- readSTRef bb.termRef
  whenST (isNothing mt) (writeSTRef bb.termRef (Just (MkBlockTerm ("  " ++ line) scs)))

public export
emitTerm : EmitCtx s -> String -> ST s ()
emitTerm ctx line = emitTermWithSuccs ctx line []

public export
emitEntryAlloca : EmitCtx s -> String -> LlvmTy -> Nat -> ST s LlvmVal
emitEntryAlloca ctx tag ty align = do
  reg <- freshReg ctx tag
  let al = if align > 1 then ", align " ++ show align else ""
  _ <- pushSTVec ctx.fb.entryAllocas ("  " ++ reg ++ " = alloca " ++ showLlvmTy ty ++ al)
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

-- 7. Callback Signatures Breaking Module Cycles Cleanly (Control -> MemoStr/Loops)

public export
LowerRegionFn : Type -> Type
LowerRegionFn s = FnCtx s -> RegionId -> ReturnMode -> Maybe (BlockId, Maybe PhiId) -> ST s ()

public export
EmitCrashFn : Type -> Type
EmitCrashFn s = FnCtx s -> CrashCause -> Loc -> List LlvmVal -> ST s ()
