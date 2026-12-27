-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Core LLVM 24 text-IR emitter types, zero-alloc typed LLVM IR types/values,
||| flat O(1) `Linear.ST` basic-block/PHI function buffer with `STWorklist`
||| dead-block pruning, and split `ModCtx` / `EmitCtx` / `FnCtx` emission contexts.
module UOp.Emit.LLVM.Types

import Data.Bits
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.SortedMap as SM
import Data.String
import Linear.ST
import Linear.String.Iterator as StrIter
import UOp.Arena
import UOp.Bits
import public UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Shard
import public UOp.Emit.Stack
import UOp.Op
import UOp.ExtSym
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.FrameCycles
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import Front
import UOp.Pass.Pipeline
import UOp.Pass.STTables
import public UOp.Pass.TailLoop

%hide Prelude.(>>)
%hide StrIter.unpack
%hide StrIter.foldl
%default total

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

public export lVoid, lPtr, lI1, lI8, lI32, lI64, lF16, lBF16, lF32, lF64, lBuilderTy : LlvmTy
lVoid = LVoid; lPtr = LPtr; lI1 = LInt 1; lI8 = LInt 8; lI32 = LInt 32; lI64 = LInt 64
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

mutual
  llvmTyFuel : Nat -> LayoutTable -> Ty -> LlvmTy
  llvmTyFuel Z _ (TSum _) = lPtr
  llvmTyFuel (S k) lays (TSum sid) = case findSum sid lays of
    Just si => case si.repr of
      SLZeroWord                   => lI8
      SLPureEnum nc                => LInt (enumBits nc)
      SLNullPtrOption _ _ _ pty    => if pty == TBig then lI64 else lPtr
      SLScalarNiche _ _ _ _ nw _   => LInt (widthBits nw)
      SLScalarEither _ _ _ _ _ w _ => LInt (widthBits w)
      SLBitPacked _ w _            => LInt (widthBits w)
      SLInlineProd slots _         => LStruct False (llvmTyListFuel k lays (map snd slots))
      SLInlineOption _ _ slots _   => LStruct False (lI8 :: llvmTyListFuel k lays (map snd slots))
      SLInlineEither t0 _ _ _ _    => LStruct False [lI8, llvmTyFuel k lays t0]
      _                            => lPtr
    Nothing => lPtr
  llvmTyFuel k lays t = case t of
    TUnit => lI8; TBool => lI1; TInt w _ => LInt (widthBits w)
    TF64 => lF64; TF32 => lF32; TF16 => lF16; TBF16 => lBF16
    TF8E4M3 => lI8; TF8E5M2 => lI8; TPacked4 _ => lI8
    TVec n el => LVec n (llvmTyFuel k lays el)
    TChar => lI32; TFin b => LInt (widthBits (finBoundWidth b)); TBig => lI64; TBuilder => lBuilderTy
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

-- 3. Conventions, Extern Declarations & Function Signature Summary

data HelperVis = VisInternal | VisHidden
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

-- WebAssembly has no tailcc, and on x86-64 it returns only three integers.
export
showCC : HwTarget -> CallConv -> String
showCC _  CCC    = ""
showCC hw CCTail = if isX86Target (hwTargetId hw) || hwBackend hw == BackendWasm64 then "swifttailcc " else "tailcc "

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

formatExternDecl : HwTarget -> Bool -> Maybe Nat -> ExternDecl -> String
formatExternDecl hw hidden mGrp d =
  let vis = (if d.dsoLocal then "dso_local " else "") ++ (if hidden then "hidden " else "")
      ra  = if d.retAttrs == "" then "" else d.retAttrs ++ " "
      ps  = fastJoinBy ", " (map (\(t, a) => if a == "" then showLlvmTy t else showLlvmTy t ++ " " ++ a) d.params)
      ga  = maybe "" (\g => " #" ++ show g) mGrp
  in "declare " ++ vis ++ showCC hw d.cc ++ ra ++ showLlvmTy d.retTy ++ " " ++ llvmGlobalRef d.name ++ "(" ++ ps ++ ")" ++ ga

||| Unified per-function call signature computed once at module entry.
export
data FnEmitSig = Resolved FnGraph String CallConv LlvmTy

export (.graph) : FnEmitSig -> FnGraph
(.graph) (Resolved g _ _ _) = g
export (.globalRef) : FnEmitSig -> String
(.globalRef) (Resolved _ ref _ _) = ref
export (.cc) : FnEmitSig -> CallConv
(.cc) (Resolved _ _ cc _) = cc
export (.retTy) : FnEmitSig -> LlvmTy
(.retTy) (Resolved _ _ _ result) = result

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
  incoming : STVec s (Nat, LlvmVal, String)

public export
record STBlock (0 s : Type) where
  constructor MkSTBlock
  bbId     : Nat
  label    : String
  labelRef : String
  phis     : STVec s (STPhi s)
  insts    : STVec s String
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
  entryAllocas : STVec s String

public export
forEachVecST : STVec s a -> (a -> ST s ()) -> ST s ()
forEachVecST v f = do
  n <- lenSTVec v
  forRangeST 0 n (\i => do mx <- readSTVec v i; whenJustST mx f)

newSTBlock : Nat -> String -> ST s (STBlock s)
newSTBlock bid lbl = do
  ps <- newSTVec 4
  is <- newSTVec 8
  tr <- newSTRef (the (Maybe BlockTerm) Nothing)
  pure (MkSTBlock bid lbl ("%" ++ lbl) ps is tr)

newSTFnBuf : ST s (STFnBuf s)
newSTFnBuf = do
  nr <- newSTRef (the Nat 0)
  bb0 <- newSTBlock 0 "entry"
  cb <- newSTRef bb0
  bs <- newSTVec 8
  _ <- pushSTVec bs bb0
  as <- newSTVec 4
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
  wl <- newVisitWorklist size
  incoming <- newSTNatMap {a = List Nat} size
  let reject : AdmitError -> ST s ()
      reject err = modifySTRef errors (<|> Just err)
  ignore (pushWorklist wl 0)
  drainVisitOnce wl (\bid => do
    mbb <- readSTVec fb.blocks bid
    whenJustST mbb (\bb => do
      whenJustST !(readSTRef bb.termRef) (\tm => forEachST tm.succs (\dest => do
        consNatMap incoming dest bid
        ignore (pushWorklist wl dest)))))
  let reached = testBitST (visitedSet wl)
      suffix = maybe "" (\lid => ", !dbg !" ++ show lid) loc
      line : String -> List String -> List String
      line text below = "  " :: text :: suffix :: "\n" :: below
      lines : STVec s String -> List String -> ST s (List String)
      lines texts = drainBackST texts (\_, text, below => pure (line text below))
  blocks <- drainBackST fb.blocks (\bid, bb, below => do
    live <- reached bid
    ifST (not live) (pure below) $ do
      Just term <- readSTRef bb.termRef | Nothing => do reject (ErrUnterminatedBlock bb.label); pure below
      insts <- lines bb.insts (line term.line below)
      start <- ifST (bid == 0) (lines fb.entryAllocas insts) (pure insts)
      phis <- drainBackST bb.phis (\_, pn, rest => do
        edges <- drainBackST pn.incoming (\_, edge, more => do
          known <- reached (fst edge)
          pure (if known then edge :: more else more)) []
        preds <- lookupNatMap incoming bid
        let ordered = sortBy (\a, b => compare (fst a) (fst b)) edges
        let True = maybe False (\ps => matchesPhi pn.ty (sort ps) ordered) preds
          | False => do reject (ErrInvalidPhi bb.label pn.reg); pure rest
        let from = fastJoinBy ", " (map (\(_, v, lbl) => "[ " ++ v.repr ++ ", " ++ lbl ++ " ]") edges)
        pure ("  " :: pn.reg :: " = phi " :: showLlvmTy pn.ty :: " " :: from :: "\n" :: rest)) start
      pure (bb.label :: ":\n" :: phis)) ["}\n"]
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

-- Shards share immutable signatures and sparse release facts. No mutable
-- table escapes the computation which indexed the image.
export
data PlanIndex : (0 work : Distribution opts image) -> Type where
  Indexed : FnFacts (Maybe FnEmitSig) -> List (Nat, Either () (List Nat)) ->
            List (Nat, ReleaseKind) -> Bool -> PlanIndex work

record Buffers (0 s : Type) where
  constructor MkBuffers
  unsizedCells        : SumTable s (UnsizedCells s)
  externSeenRef       : STRef s (StrMap (Bool, ExternDecl))
  externDecls, globals, helperFns : STVec s String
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
  MkModCtx : (kind : ImageKind) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
             {0 work : Distribution opts image} -> PlanIndex work -> (shard : CguShard) ->
             (0 assigned : Elem shard (codeUnits (partitionPlan work))) -> HelperVis -> Buffers s -> ModCtx s

export
hiddenHelpers : ModCtx s -> ModCtx s
hiddenHelpers (MkModCtx k opts image ix sh atSh _ buf) = MkModCtx k opts image ix sh atSh VisHidden buf

buffers : ModCtx s -> Buffers s
buffers (MkModCtx _ _ _ _ _ _ _ buf) = buf

namespace ModCtx
  export (.product) : ModCtx s -> ImageKind
  (.product) (MkModCtx k _ _ _ _ _ _ _) = k
  export (.shard) : ModCtx s -> CguShard
  (.shard) (MkModCtx _ _ _ _ sh _ _ _) = sh
  export (.uir) : ModCtx s -> UIRModule
  (.uir) (MkModCtx _ _ image _ _ _ _ _) = emissionModule image.result
  export (.layouts) : ModCtx s -> LayoutTable
  (.layouts) (MkModCtx _ _ image _ _ _ _ _) = emissionLayouts image.result
  export (.opts) : ModCtx s -> LlvmEmitOptions
  (.opts) (MkModCtx _ opts _ _ _ _ _ _) = opts
  export (.fnSigs) : ModCtx s -> FnFacts (Maybe FnEmitSig)
  (.fnSigs) (MkModCtx _ _ _ (Indexed sigs _ _ _) _ _ _ _) = sigs
  export (.sharedPop) : ModCtx s -> Bool
  (.sharedPop) (MkModCtx _ _ _ (Indexed _ _ _ pop) _ _ _ _) = pop
  export (.shardRole) : ModCtx s -> ShardRole
  (.shardRole) m = m.shard.role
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
  helpers <- drainBackST buf.helperFns (\_, body, acc => pure ("\n" :: body :: acc)) rest
  drainPrefixed buf.externDecls line helpers >>= drainPrefixed buf.globals line

export
drainMetadata : ModCtx s -> ST s (List String)
drainMetadata mod = do
  let buf = buffers mod
  baseMdLen <- lenSTVec buf.mdList
  let pie = S baseMdLen
      picPie = [(baseMdLen, "!{i32 8, !\"PIC Level\", i32 2}"), (pie, "!{i32 7, !\"PIE Level\", i32 2}")]
      (flagNamed, flagExtra) : (List String, List (Nat, String)) =
        if hwBackend mod.opts.target.hw == BackendWasm64
          then ([], [])
          else case mod.debugCtx of
            Nothing => (["!llvm.module.flags = !{!" ++ show baseMdLen ++ ", !" ++ show pie ++ "}"], picPie)
            Just d =>
              (
                [ "!llvm.dbg.cu = !{!" ++ show d.cuId ++ "}"
                , "!llvm.module.flags = !{!" ++ show baseMdLen ++ ", !" ++ show pie ++ ", !" ++ show (S pie) ++ ", !" ++ show (S (S pie)) ++ "}" ]
              , picPie ++ [(S pie, "!{i32 7, !\"Dwarf Version\", i32 4}"), (S (S pie), "!{i32 2, !\"Debug Info Version\", i32 3}")])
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
  MkFnCtx : (ctx : EmitCtx s) -> (fg : FnGraph) -> (sig : FnEmitSig) -> Bound Regions ->
            (0 assigned : Elem fg ctx.mod.shard.fnEntries) ->
            (0 selected : factAt ctx.mod.fnSigs fg.fnId = Just sig) -> FnCtx s

namespace FnCtx
  export (.emit) : FnCtx s -> EmitCtx s
  (.emit) (MkFnCtx ctx _ _ _ _ _) = ctx
  export (.fg) : FnCtx s -> FnGraph
  (.fg) (MkFnCtx _ fg _ _ _ _) = fg
  export (.fnSig) : FnCtx s -> FnEmitSig
  (.fnSig) (MkFnCtx _ _ sig _ _ _) = sig
  export (.rgnCap) : FnCtx s -> Bound Regions
  (.rgnCap) (MkFnCtx _ _ _ cap _ _) = cap
  export (.scratch) : FnCtx s -> FnScratch s
  (.scratch) fc = fc.emit.mod.scratch

  public export (.nodeMap)     : FnCtx s -> STMap UOpId s UOpNode
  (.nodeMap) fc = fc.scratch.nodeMap

  public export (.rgnMap)      : FnCtx s -> STMap RegionId s RegionNode
  (.rgnMap) fc = fc.scratch.rgnMap

  public export (.rgnEntryBB)  : FnCtx s -> STMap RegionId s (STBlock s)
  (.rgnEntryBB) fc = fc.scratch.rgnEntryBB

resetFnScratch : FnScratch s -> ST s ()
resetFnScratch sc = do
  clearNatMap sc.nodeMap; clearNatMap sc.argMap; clearNatMap sc.rgnMap
  clearSTVec sc.recipes; clearNatMap sc.vals; clearSTVec sc.valTrail
  writeSTRef sc.scopeDepth 0
  clearNatMap sc.rgnEntryBB; clearNatMap sc.rgnPhis
  clearNatMap sc.bfsChildMap; clearNatMap sc.views; clearSTVec sc.bfsQueue
  clearNatMap sc.comparisons

-- Arguments and instruction results share an ID space. Only results
-- have an instruction to inspect when choosing a lowering.
public export
lookupValueTy : FnCtx s -> UOpId -> ST s (Maybe Ty)
lookupValueTy fc = lookupValueTyST fc.scratch.nodeMap fc.scratch.argMap

buildFnSigsST : UIRModule -> LayoutTable -> ST s (FnFacts (Maybe FnEmitSig))
buildFnSigsST uir lays = do
  tails <- tailConventionsST uir
  factsFrom Nothing uir.nextFn <$> mapListST (\fg => do
    isTail <- testBitST tails fg.fnId
    pure (fg.fnId, Just (Resolved fg (llvmGlobalRef fg.fnName) (if isTail then CCTail else CCC) (llvmTy lays fg.retTy)))) uir.fns

public export
sumCtor : LayoutTable -> (sid, cid : Nat) -> Maybe (SumLayoutInfo, CtorLayout)
sumCtor lays sid cid = do
  si <- findSum sid lays
  cl <- findCtor cid si
  Just (si, cl)

ctorCellBytes : LayoutTable -> Nat -> Nat -> Maybe Nat
ctorCellBytes lays sid cid = do
  (_, cl) <- sumCtor lays sid cid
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
      cs <- newSTNatMap (the Nat 4)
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

localTokOriginST : LayoutTable -> STMap UOpId s Definition -> UOpId -> ST s TokOrigin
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

buildArmTagMapST : FnGraph -> ST s (STMap RegionId s Integer)
buildArmTagMapST fg = do
  tags <- newSTTable (regionCapacity fg)
  ns <- newSTTable (definitionCapacity fg)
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

unsizedCtors : UIRModule -> LayoutTable -> ST s (SumTable s (UnsizedCells s))
unsizedCtors uir lays = do
  -- A reuse token carries no size and can cross function and shard boundaries.
  -- Only mark a constructor unsized when a reuse can actually supply a cell
  -- of a different (or unknown) allocation size class.
  unsized <- newSumTable lays
  depsRef <- newSTRef (the (List (Nat, Maybe Nat, Nat, Nat)) [])
  anyMarkedRef <- newSTRef False
  let markCtor = markUnsizedCtor unsized anyMarkedRef
  let hasCrossFnTok = any (\fg => any (\p => fst p == TReuseTok) fg.params) uir.fns
  paramMapRef <- newSTRef (the (SM.SortedMap (FnId, Nat) TokOrigin) SM.empty)
  whenST hasCrossFnTok $ do
    -- Undirected connected components over tail calls group each framed
    -- worker with its return dispatcher and continuations without crossing
    -- sentinel `InstCall` boundaries.
    uf <- newSTUnionFind uir.nextFn.size
    forEachST uir.fns (\fg => forEachST fg.nodes (\nd => case nd.instr of
      InstTailCall fn => ignore (unionUF uf fg.fnId.ordinal fn.ordinal)
      _ => pure ()))
    taintedGroups <- newSTBitSet uir.nextFn.size
    frameMapRef <- newSTRef (the (SM.SortedMap (Nat, Integer, Nat) TokOrigin) SM.empty)
    -- Pass A: collect frame-stored TReuseTok origins keyed by (group, contTag, offset).
    forEachST uir.fns (\fg =>
      whenST (any (\nd => nd.op == OpFrameOp) fg.nodes) $ do
        defs <- definitionTableST fg
        grp <- findUF uf fg.fnId.ordinal
        forEachST fg.regions (\rn =>
          unlessST (isNil rn.stmts) $ do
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
    forEachST uir.fns (\fg => do
      let usesTok = any (\nd => nd.ty == TReuseTok) fg.nodes || any (\p => fst p == TReuseTok) fg.params
      whenST usesTok $ do
        defs <- definitionTableST fg
        grp <- findUF uf fg.fnId.ordinal
        tainted <- testBitST taintedGroups grp
        armTags <- ifST (any (\nd => nd.op == OpFrameOp) fg.nodes)
                     (buildArmTagMapST fg) (newSTTable emptyBound)
        forEachST fg.nodes (\nd => whenJustST (directCall nd) (\ct => do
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
                  modifySTRef paramMapRef (mergeTokMap (ct.callee, k) orig)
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
                  ifST (rId == fg.root && not (elem fg.fnId uir.roots))
                    (pure (case findRootArgIdx tok rootArgs of
                       Just k => fromMaybe TokUnknown (SM.lookup (fg.fnId, k) paramMap)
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
  pure unsized

export
buildPlanIndex : (0 opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
                 (work : Distribution opts image) -> PlanIndex work
buildPlanIndex opts image work = runST (\s => do
  let graph = emissionModule image.result
      lays = emissionLayouts image.result
      units = codeUnits (partitionPlan work)
  sigs <- buildFnSigsST {s} graph lays
  cells <- unsizedCtors graph lays
  us <- foldListST (\us, si => do
    case !(lookupSumEntry cells si.sumId) of
      Nothing => pure us
      Just RawSum => pure ((si.sumId, Left ()) :: us)
      Just (ReusedCtors cm) => map (\cs => (si.sumId, Right (map fst cs)) :: us) (toListNatMap cm)) [] lays.sums
  let groups = concatMap (.releases) units
  pure (Indexed sigs us [(si.sumId, g.releaseKind) | g <- groups, si <- g.members] (any needsSharedPop groups)))

splitDebugPath : String -> (String, String)
splitDebugPath path =
  case break (== '/') (reverse (unpack path)) of
    (revBase, '/' :: revDir) =>
      let dir  = pack (reverse revDir)
          file = pack (reverse revBase)
      in (if dir == "" then "/" else dir, if file == "" then path else file)
    _ => (".", if path == "" then "idris_module.idr" else path)

export
ctxFromPlanIndex : (kind : ImageKind) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
                   (0 work : Distribution opts image) -> PlanIndex work -> (shard : CguShard) ->
                   (0 assigned : Elem shard (codeUnits (partitionPlan work))) -> ST s (ModCtx s)
ctxFromPlanIndex kind opts image work ix@(Indexed _ us st _) shard assigned = do
  let lays = emissionLayouts image.result
  unsized <- newSumTable lays
  forEachST us (\(sid, e) => case e of
    Left () => putSumEntry unsized sid RawSum
    Right cs => fromListNatMap (length cs) (map (, ()) cs) >>= putSumEntry unsized sid . ReusedCtors)
  releases <- newSumTable lays
  errRef <- newSTRef (the (Maybe AdmitError) Nothing)
  forEachST st (\(sid, release) => do
    whenJustST !(insertOwner releases sid release) (\err => modifySTRef errRef (<|> Just (ErrAdmitVerify err))))
  scratch <- newFnScratch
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
  _ <- pushSTVec mdList "!{}"
  mDbg <- ifST (opts.debugInfo && hwBackend opts.target.hw == BackendCpu)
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
  pure (MkModCtx kind opts image ix shard assigned VisInternal
    (MkBuffers unsized externSeenRef externDecls globals helperFns
      strPoolRef textPoolRef atomPool sumReleaseKnown sumReleaseChildDone releases
      cafGlobals mdPoolRef mdList mDbg attrGroupMapRef attrGroupList uniqueCounterRef errRef scratch))

||| Bind an SSA value in `fc.scratch.vals`, logging to `valTrail` only inside inline scopes.
public export
bindVal : FnCtx s -> UOpId -> LlvmVal -> ST s ()
bindVal fc uid val = do
  let sc = fc.scratch
  d <- readSTRef sc.scopeDepth
  whenST (d > 0) $ do
    prev <- lookupNatMap sc.vals uid
    ignore (pushSTVec sc.valTrail (uid, prev))
  insertNatMap sc.vals uid val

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
      Just old => insertNatMap sc.vals uid old
      Nothing  => deleteNatMap sc.vals uid))
  pure res

-- 6. Module-Level and Hot Per-Function IR Builder Primitives

public export
recordError : ModCtx s -> VerifyError -> ST s ()
recordError mod err = modifySTRef (buffers mod).errRef (<|> Just (ErrAdmitVerify err))

export
recordHelperError : ModCtx s -> String -> ST s ()
recordHelperError mod name = modifySTRef (buffers mod).errRef (<|> Just (ErrHelperArity name))

public export
hasError : ModCtx s -> ST s Bool
hasError mod = isJust <$> emissionError mod

public export
failEmitVal : EmitCtx s -> VerifyError -> ST s LlvmVal
failEmitVal ctx err = do recordError ctx.mod err; pure unitVal

public export
freshUnique : ModCtx s -> ST s Nat
freshUnique mod = do
  n <- readSTRef (buffers mod).uniqueCounterRef
  writeSTRef (buffers mod).uniqueCounterRef (S n)
  pure n

public export
internAttrGroup : ModCtx s -> String -> ST s (Maybe Nat)
internAttrGroup _ "" = pure Nothing
internAttrGroup mod txt = do
  am <- readSTRef (buffers mod).attrGroupMapRef
  case smLookup txt am of
    Just gid => pure (Just gid)
    Nothing  => do
      gid <- pushSTVec (buffers mod).attrGroupList txt
      writeSTRef (buffers mod).attrGroupMapRef (smInsert txt gid am)
      pure (Just gid)

public export
internMd : ModCtx s -> String -> ST s Nat
internMd mod body = do
  mp <- readSTRef (buffers mod).mdPoolRef
  case smLookup body mp of
    Just mid => pure mid
    Nothing  => do
      mid <- pushSTVec (buffers mod).mdList body
      writeSTRef (buffers mod).mdPoolRef (smInsert body mid mp)
      pure mid

public export
freshDistinctMd : ModCtx s -> String -> ST s Nat
freshDistinctMd mod body = pushSTVec (buffers mod).mdList ("distinct " ++ body)

||| Allocate a self-referencing distinct loop metadata node `!lid = distinct !{!lid, !m1, ...}`.
public export
freshSelfRefLoopMd : ModCtx s -> List Nat -> ST s Nat
freshSelfRefLoopMd mod extras = do
  lid <- lenSTVec (buffers mod).mdList
  let refs = fastJoinBy ", " (map (\m => "!" ++ show m) (lid :: extras))
  _ <- pushSTVec (buffers mod).mdList ("distinct !{" ++ refs ++ "}")
  pure lid

declareExternWith : Bool -> ModCtx s -> ExternDecl -> ST s ()
declareExternWith hidden mod decl = do
  seen <- readSTRef (buffers mod).externSeenRef
  case smLookup decl.name seen of
    Just (visibility, prior) => do
      unlessST (visibility == hidden && prior.cc == decl.cc && prior.dsoLocal == decl.dsoLocal &&
                prior.retTy == decl.retTy && prior.params == decl.params &&
                prior.retAttrs == decl.retAttrs && prior.fnAttrs == decl.fnAttrs)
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

export
beginBlocks : ModCtx s -> ST s (EmitCtx s)
beginBlocks mod = MkEmitCtx mod <$> newSTFnBuf

export
finishBlocks : EmitCtx s -> Maybe Nat -> ST s (List String)
finishBlocks ctx = renderFnBufST ctx.fb (buffers ctx.mod).errRef

export
withHelperFnBuf : ModCtx s -> String -> Maybe Nat -> (EmitCtx s -> ST s ()) -> ST s ()
withHelperFnBuf mod@(MkModCtx _ _ _ _ _ _ vis _) hdr loc body = do
  let header = case vis of
        VisInternal => hdr
        VisHidden   => promoteInternalToHidden hdr
  ctx <- beginBlocks mod
  body ctx
  ignore (pushSTVec (buffers mod).helperFns (fastConcat (header :: !(finishBlocks ctx loc))))

-- The shard supplies the graph. Only the ABI comes from the global index.
export
forAssigned : ModCtx s -> (FnCtx s -> ST s ()) -> ST s ()
forAssigned mod visit = go mod.shard.fnEntries (\p => p)
  where
    emit : (fg : FnGraph) -> (0 assigned : Elem fg mod.shard.fnEntries) -> ST s ()
    emit fg assigned with (factAt mod.fnSigs fg.fnId) proof selected
      _ | Nothing = recordError mod (ErrMissingFunction fg.fnId)
      _ | Just sig = do
        fb <- newSTFnBuf
        resetFnScratch mod.scratch
        visit (MkFnCtx (MkEmitCtx mod fb) fg sig (regionCapacity fg) assigned selected)
        resetFnScratch mod.scratch

    go : (todo : List FnGraph) ->
         (0 owns : {0 fg : FnGraph} -> Elem fg todo -> Elem fg mod.shard.fnEntries) -> ST s ()
    go [] _ = pure ()
    go (fg :: rest) owns = unlessST !(hasError mod) $ do
      emit fg (owns Here)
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
  _ <- pushSTVec ctx.fb.blocks bb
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
  ignore (pushSTVec bb.insts line)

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
  ignore (pushSTVec ctx.fb.entryAllocas (reg ++ " = alloca " ++ showLlvmTy ty ++ al))
  pure (mkReg lPtr reg)

public export
createPhiIn : EmitCtx s -> STBlock s -> LlvmTy -> String -> ST s (STPhi s, LlvmVal)
createPhiIn ctx bb ty tag = do
  reg <- freshReg ctx tag
  phi <- MkSTPhi reg ty <$> newSTVec 4
  _ <- pushSTVec bb.phis phi
  pure (phi, mkReg ty reg)

public export
createPhi : EmitCtx s -> LlvmTy -> String -> ST s (STPhi s, LlvmVal)
createPhi ctx ty tag = do
  cur <- getInsertBlock ctx
  createPhiIn ctx cur ty tag

public export
addPhiIncoming : STPhi s -> LlvmVal -> STBlock s -> ST s ()
addPhiIncoming phi val pred = ignore (pushSTVec phi.incoming (pred.bbId, val, pred.labelRef))

-- Structured loops use the enclosing region emitter.

public export
RegionExit : Type -> Type
RegionExit s = ReturnMode (STBlock s, Maybe (STPhi s))

public export
LowerRegionFn : Type -> Type
LowerRegionFn s = FnCtx s -> RegionId -> RegionExit s -> ST s ()
