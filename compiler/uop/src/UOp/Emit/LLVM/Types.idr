-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Core LLVM 24 text-IR emitter types, hardware target descriptors,
||| typed LLVM IR types/values, basic-block/PHI function buffer, and total `EmitM`.
module UOp.Emit.LLVM.Types

import Data.Bits
import Data.List
import Data.Maybe
import Data.SnocList
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.TargetProofs
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout

%default total

-- 1. Hardware Target Specifications (mirrors core/Target/HwTarget.{h,cpp})

public export
data TargetId = TgtHost | TgtAppleM6 | TgtZen3 | TgtMetalM6 | TgtPtxSm86 | TgtArm64Linux16K | TgtArm64Linux4K

public export
record TargetSpec where
  constructor MkTargetSpec
  id : TargetId
  name, triple, cpu, features, dataLayout : String
  backend : BackendKind
  pageBytes, cacheLineBytes, vectorBits, redZoneBytes : Nat
  hasDmp, hasFastBmi2, hasFma, hasUnifiedMemory, isDarwin, prefer256BitVec : Bool

public export darwinArm64DL, x8664LinuxDL, aarch64LinuxDL, nvptx64DL : String
darwinArm64DL  = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
x8664LinuxDL   = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
aarch64LinuxDL = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
nvptx64DL      = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-i128:128:128-f32:32:32-f64:64:64-v16:16:16-v32:32:32-v64:64:64-v128:128:128-n16:32:64"

public export targetSpecFor : TargetId -> TargetSpec
targetSpecFor TgtHost          = MkTargetSpec TgtHost "apple-host" "arm64-apple-macosx14.0" "apple-m1" "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2,-ssbs" darwinArm64DL BackendLLVM 16384 128 128 128 True False True True True False
targetSpecFor TgtAppleM6       = MkTargetSpec TgtAppleM6 "apple-m6" "arm64-apple-macosx14.0" "apple-m6" "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2,+cssc,+faminmax,+sme,+sme2" darwinArm64DL BackendLLVM 16384 128 512 128 True False True True True False
targetSpecFor TgtZen3          = MkTargetSpec TgtZen3 "zen3" "x86_64-unknown-linux-gnu" "znver3" "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,-avx512f" x8664LinuxDL BackendLLVM 4096 64 256 128 False True True False False True
targetSpecFor TgtMetalM6       = MkTargetSpec TgtMetalM6 "metal-m6" "air64-apple-macos" "metal3.2" "" darwinArm64DL BackendMetal 16384 128 1024 0 False False True True True False
targetSpecFor TgtPtxSm86       = MkTargetSpec TgtPtxSm86 "ptx-sm86" "nvptx64-nvidia-cuda" "sm_86" "+ptx80,+sm_86" nvptx64DL BackendPTX 4096 128 1024 0 False False True False False False
targetSpecFor TgtArm64Linux16K = MkTargetSpec TgtArm64Linux16K "aarch64-linux-16k" "aarch64-unknown-linux-gnu" "cortex-a76" "+fp-armv8,+neon,+crc,+dotprod,+lse,+rcpc" aarch64LinuxDL BackendLLVM 16384 64 128 0 False False True False False False
targetSpecFor TgtArm64Linux4K  = MkTargetSpec TgtArm64Linux4K "aarch64-linux-4k" "aarch64-unknown-linux-gnu" "generic" "+fp-armv8,+neon" aarch64LinuxDL BackendLLVM 4096 64 128 0 False False True False False False

public export
Eq TargetId where a == b = (targetSpecFor a).name == (targetSpecFor b).name
public export parseTargetId : String -> Maybe TargetId
parseTargetId s = lookup s
  [ ("host", TgtHost), ("apple-host", TgtHost), ("native", TgtHost), ("arm64-apple-darwin", TgtHost), ("apple-m6", TgtAppleM6), ("m6", TgtAppleM6)
  , ("zen3", TgtZen3), ("amd-zen3", TgtZen3), ("x86_64-linux", TgtZen3), ("metal-m6", TgtMetalM6), ("metal", TgtMetalM6)
  , ("ptx-sm86", TgtPtxSm86), ("ptx", TgtPtxSm86), ("rtx3090", TgtPtxSm86), ("aarch64-linux-16k", TgtArm64Linux16K)
  , ("arm64-linux-16k", TgtArm64Linux16K), ("aarch64-linux-4k", TgtArm64Linux4K), ("arm64-linux-4k", TgtArm64Linux4K) ]
public export targetSpecFromHw : HwTarget -> TargetSpec
targetSpecFromHw hw = targetSpecFor (fromMaybe TgtHost (parseTargetId hw.name))

-- 2. Emit Options & Canonical Node Flags

public export
record LlvmEmitOptions where
  constructor MkLlvmEmitOptions
  target : TargetSpec
  checkedRuntime, emitNvptxIr : Bool
  programName : String

public export defaultEmitOptions : TargetSpec -> LlvmEmitOptions
defaultEmitOptions tgt = MkLlvmEmitOptions tgt False False "a.out"
public export nfStaticCell, nfMustTail, nfGpuKernel, nfTrmcLoop, nfInvariantLoad, nfNoAlias, nfAsyncCopy, nfTensorMma, nfFrameStack : Bits16
nfStaticCell = 1; nfMustTail = 2; nfGpuKernel = 4; nfTrmcLoop = 8
nfInvariantLoad = 16; nfNoAlias = 32; nfAsyncCopy = 64; nfTensorMma = 128; nfFrameStack = 256
public export hasNodeFlag : Bits16 -> Bits16 -> Bool
hasNodeFlag fl bit = (fl .&. bit) /= 0

-- 3. Closed LLVM IR Type & Value Representations

public export
data LlvmTy = LVoid | LPtr | LInt Nat | LF16 | LBF16 | LF32 | LF64 | LArray Nat LlvmTy | LStruct Bool (List LlvmTy)

mutual
  public export showLlvmTy : LlvmTy -> String
  showLlvmTy t = case t of
    LVoid => "void"; LPtr => "ptr"; LInt bw => "i" ++ show bw
    LF16 => "half"; LBF16 => "bfloat"; LF32 => "float"; LF64 => "double"
    LArray n el => "[" ++ show n ++ " x " ++ showLlvmTy el ++ "]"
    LStruct False fs => "{ " ++ showLlvmTyList fs ++ " }"
    LStruct True  fs => "<{ " ++ showLlvmTyList fs ++ " }>"
  showLlvmTyList : List LlvmTy -> String
  showLlvmTyList [] = ""
  showLlvmTyList [x] = showLlvmTy x
  showLlvmTyList (x :: xs) = showLlvmTy x ++ ", " ++ showLlvmTyList xs

public export
Show LlvmTy where show = showLlvmTy
public export
Eq LlvmTy where a == b = showLlvmTy a == showLlvmTy b
public export lVoid, lPtr, lI1, lI8, lI16, lI32, lI64, lF16, lBF16, lF32, lF64, lHeaderTy, lBuilderTy : LlvmTy
lVoid = LVoid; lPtr = LPtr; lI1 = LInt 1; lI8 = LInt 8; lI16 = LInt 16; lI32 = LInt 32; lI64 = LInt 64
lF16 = LF16; lBF16 = LBF16; lF32 = LF32; lF64 = LF64
lHeaderTy = LStruct False [lI32, lI32]; lBuilderTy = LStruct False [lPtr, lI64, lI64, lI64]
public export llvmIntBits, llvmFloatBits : LlvmTy -> Maybe Nat
llvmIntBits t = case t of LInt bw => Just bw; _ => Nothing
llvmFloatBits t = case t of LF16 => Just 16; LBF16 => Just 16; LF32 => Just 32; LF64 => Just 64; _ => Nothing
public export llvmIntrSuffix : LlvmTy -> String
llvmIntrSuffix t = case t of LF64 => "f64"; LF32 => "f32"; LF16 => "f16"; LBF16 => "bf16"; LInt bw => "i" ++ show bw; LPtr => "p0"; _ => showLlvmTy t

mutual
  public export llvmTy : LayoutTable -> Ty -> LlvmTy
  llvmTy lays t = case t of
    TUnit => lI8; TBool => lI1; TInt w _ => LInt (widthBits w)
    TF64 => lF64; TF32 => lF32; TF16 => lF16; TBF16 => lBF16
    TChar => lI32; TBig => lI64; THandle => lI64; TBuilder => lBuilderTy
    TSum sid => case findSum sid lays of
      Just si => case si.repr of SLZeroWord => lI8; SLPureEnum nc => if nc <= 256 then lI8 else lI16; _ => lPtr
      Nothing => lPtr
    TProd []  => lI8
    TProd els => LStruct False (llvmTyList lays els)
    _ => lPtr
  llvmTyList : LayoutTable -> List Ty -> List LlvmTy
  llvmTyList _ [] = []
  llvmTyList lays (x :: xs) = llvmTy lays x :: llvmTyList lays xs

public export data ValKind = VKReg | VKConst | VKConstInt Integer
public export
record LlvmVal where
  constructor MkLlvmVal
  ty : LlvmTy
  repr : String
  kind : ValKind

public export mkReg, mkConst : LlvmTy -> String -> LlvmVal
mkReg t r = MkLlvmVal t r VKReg; mkConst t r = MkLlvmVal t r VKConst
public export mkConstInt : Nat -> Integer -> LlvmVal
mkConstInt b n = MkLlvmVal (LInt b) (show n) (VKConstInt n)
public export unitVal, nullPtr : LlvmVal
unitVal = mkConstInt 8 0; nullPtr = mkConst lPtr "null"
public export boolVal : Bool -> LlvmVal
boolVal b = MkLlvmVal lI1 (if b then "true" else "false") (VKConstInt (if b then 1 else 0))
public export ci32, ci64 : Nat -> LlvmVal
ci32 n = mkConstInt 32 (cast n); ci64 n = mkConstInt 64 (cast n)
public export ci64Signed : Integer -> LlvmVal
ci64Signed n = mkConstInt 64 n
public export isConstVal : LlvmVal -> Bool
isConstVal v = case v.kind of VKReg => False; _ => True
public export asConstInt : LlvmVal -> Maybe Integer
asConstInt v = case v.kind of VKConstInt n => Just n; _ => Nothing
public export hexNibble : Bits8 -> Char
hexNibble n = if n < 10 then chr (ord '0' + cast n) else chr (ord 'A' + cast (n - 10))

isBareIdentChar : Bool -> Char -> Bool
isBareIdentChar first c = let o = ord c in (o >= 97 && o <= 122) || (o >= 65 && o <= 90) || c == '_' || c == '.' || c == '$' || c == '-' || (not first && o >= 48 && o <= 57)

escapeIdent : List Char -> List Char
escapeIdent [] = []
escapeIdent (c :: cs) = let o = ord c in if o >= 32 && o < 127 && c /= '"' && c /= '\\' then c :: escapeIdent cs
  else let b : Bits8 = cast (o `mod` 256) in '\\' :: hexNibble (shiftR b 4) :: hexNibble (b .&. 15) :: escapeIdent cs

public export llvmIdent : String -> String
llvmIdent s = case unpack s of
  [] => "\"\""
  (c :: cs) => if isBareIdentChar True c && all (isBareIdentChar False) cs then s else "\"" ++ pack (escapeIdent (c :: cs)) ++ "\""

public export llvmGlobalRef, llvmLocalRef : String -> String
llvmGlobalRef s = "@" ++ llvmIdent s; llvmLocalRef s = "%" ++ llvmIdent s

-- 4. Conventions, Runtime Declarations, Blocks & State

public export data ReturnMode = RMFnReturn | RMInlineExit
public export data CallConv   = CCC | CCTail
public export data Linkage    = LinkExternal | LinkInternal | LinkPrivate
public export data LlvmMemEff = EffDefault | EffNone | EffReadOnly | EffArgMemRead

public export
showCC : CallConv -> String
showCC c = case c of CCC => ""; CCTail => "tailcc "
public export
showMemEff : LlvmMemEff -> String
showMemEff e = case e of EffDefault => ""; EffNone => "memory(none)"; EffReadOnly => "memory(read)"; EffArgMemRead => "memory(argmem: read)"
public export
Eq CallConv where a == b = showCC a == showCC b
public export
Eq LlvmMemEff where a == b = showMemEff a == showMemEff b

public export
record ExternDecl where
  constructor MkExternDecl
  name, retAttrs, fnAttrs : String
  retTy : LlvmTy
  params : List (LlvmTy, String)
  dsoLocal : Bool
  cc : CallConv
public export
record RuntimeDecls where
  constructor MkRuntimeDecls
  byName : StrMap ExternDecl
  order : SnocList String

public export formatExternDecl : Maybe Nat -> ExternDecl -> String
formatExternDecl mGrp d =
  let dso = if d.dsoLocal then "dso_local " else ""
      ra  = if d.retAttrs == "" then "" else d.retAttrs ++ " "
      ps  = joinBy ", " (map (\(t, a) => if a == "" then showLlvmTy t else showLlvmTy t ++ " " ++ a) d.params)
      ga  = maybe "" (\g => " #" ++ show g) mGrp
  in "declare " ++ dso ++ showCC d.cc ++ ra ++ showLlvmTy d.retTy ++ " " ++ llvmGlobalRef d.name ++ "(" ++ ps ++ ")" ++ ga

public export BlockId, PhiId : Type
BlockId = Nat; PhiId = Nat
public export
record PhiNode where
  constructor MkPhiNode
  reg : String
  ty : LlvmTy
  incoming : SnocList (String, String)
public export
record BasicBlock where
  constructor MkBasicBlock
  bbId : BlockId
  label : String
  phiIds : SnocList PhiId
  insts : SnocList String
  term : Maybe String
public export
record FnBuf where
  constructor MkFnBuf
  header : String
  nextBlock, nextPhi, nextReg, curBlock : Nat
  blocks : NatMap BasicBlock
  blockOrder : SnocList BlockId
  phis : NatMap PhiNode
  entryAllocas : SnocList String
public export initFnBuf : String -> FnBuf
initFnBuf hdr = MkFnBuf hdr 1 0 0 0 (nmInsert 0 (MkBasicBlock 0 "entry" [<] [<] Nothing) nmEmpty) [< 0] nmEmpty [<]

public export
record FnState where
  constructor MkFnState
  fg : FnGraph
  fnName : String
  fnCC : CallConv
  fnRetTy : LlvmTy
  nodeMap : NatMap UOpNode
  rgnMap : NatMap RegionNode
  vals : NatMap LlvmVal
  rgnEntryBB : NatMap BlockId
  rgnPhis : NatMap (List PhiId)
  pureByRegion : NatMap (List UOpId)
  stmtNodes : NatSet

public export
record LlvmEmitState where
  constructor MkLlvmEmitState
  uir : UIRModule
  layouts : LayoutTable
  opts : LlvmEmitOptions
  usesTailCC, neededSumHelpers, neededSccStepHelpers : NatSet
  fnCCByName : StrMap CallConv
  fnDeclByIdx : NatMap (String, LlvmTy, CallConv)
  externs : RuntimeDecls
  globals, emittedFns, nvptxKernels : SnocList String
  strPool, textPool, atomPool : StrMap String
  sumReleaseHelpers, sumReleaseChildHelpers, sumSccStepHelpers : NatMap String
  sumSccGroup : NatMap Nat
  sumSccsComputed : Bool
  sccPopFn, memoTrackFn, memoUntrackFn, liveMemoHead : Maybe String
  cafGlobals : SnocList (String, String)
  mdPool, attrGroupMap : StrMap Nat
  mdList, attrGroupList : SnocList (Nat, String)
  nextMd, nextAttrGroup, uniqueCounter : Nat
  curFn : Maybe FnBuf

public export initEmitState : UIRModule -> LayoutTable -> LlvmEmitOptions -> LlvmEmitState
initEmitState mod lays opts = MkLlvmEmitState
  mod lays opts nsEmpty nsEmpty nsEmpty smEmpty nmEmpty (MkRuntimeDecls smEmpty [<])
  [<] [<] [<] smEmpty smEmpty smEmpty nmEmpty nmEmpty nmEmpty nmEmpty False
  Nothing Nothing Nothing Nothing [<] (smInsert "!{}" 0 smEmpty) smEmpty [< (0, "!{}")] [<] 1 0 0 Nothing

-- 5. Total State+Either Monad (`EmitM`) and Core IR Builder Primitives

public export
data EmitM : Type -> Type where
  MkEmitM : (LlvmEmitState -> Either String (a, LlvmEmitState)) -> EmitM a
public export runEmitM : EmitM a -> LlvmEmitState -> Either String (a, LlvmEmitState)
runEmitM (MkEmitM f) st = f st
public export
Functor EmitM where map g (MkEmitM f) = MkEmitM (\st => case f st of Left e => Left e; Right (x, s1) => Right (g x, s1))
public export
Applicative EmitM where
  pure x = MkEmitM (\st => Right (x, st))
  MkEmitM ff <*> MkEmitM fx = MkEmitM (\st => case ff st of Left e => Left e; Right (g, s1) => case fx s1 of Left e => Left e; Right (x, s2) => Right (g x, s2))
public export
Monad EmitM where MkEmitM fx >>= k = MkEmitM (\st => case fx st of Left e => Left e; Right (x, s1) => runEmitM (k x) s1)
public export getState : EmitM LlvmEmitState
getState = MkEmitM (\st => Right (st, st))
public export putState : LlvmEmitState -> EmitM ()
putState st = MkEmitM (\_ => Right ((), st))
public export modifyState : (LlvmEmitState -> LlvmEmitState) -> EmitM ()
modifyState f = MkEmitM (\st => Right ((), f st))
public export failEmit : String -> EmitM a
failEmit msg = MkEmitM (\_ => Left msg)
public export forEachM : List a -> (a -> EmitM ()) -> EmitM ()
forEachM [] _ = pure ()
forEachM (x :: xs) f = do f x; forEachM xs f
public export foldM : (acc -> a -> EmitM acc) -> acc -> List a -> EmitM acc
foldM _ acc [] = pure acc
foldM f acc (x :: xs) = do acc1 <- f acc x; foldM f acc1 xs
public export freshUnique : EmitM Nat
freshUnique = do st <- getState; putState ({ uniqueCounter := S st.uniqueCounter } st); pure st.uniqueCounter

public export internAttrGroup : String -> EmitM (Maybe Nat)
internAttrGroup "" = pure Nothing
internAttrGroup txt = do
  st <- getState
  case smLookup txt st.attrGroupMap of
    Just gid => pure (Just gid)
    Nothing => let gid = st.nextAttrGroup in do putState ({ attrGroupMap := smInsert txt gid st.attrGroupMap, attrGroupList := st.attrGroupList :< (gid, txt), nextAttrGroup := S gid } st); pure (Just gid)
public export internMd : String -> EmitM Nat
internMd body = do
  st <- getState
  case smLookup body st.mdPool of
    Just mid => pure mid
    Nothing => let mid = st.nextMd in do putState ({ mdPool := smInsert body mid st.mdPool, mdList := st.mdList :< (mid, body), nextMd := S mid } st); pure mid
public export freshDistinctMd : String -> EmitM Nat
freshDistinctMd body = do
  st <- getState
  let mid = st.nextMd
  putState ({ mdList := st.mdList :< (mid, "distinct " ++ body), nextMd := S mid } st)
  pure mid
public export declareExtern : ExternDecl -> EmitM String
declareExtern decl = do
  st <- getState
  case smLookup decl.name st.externs.byName of
    Just _ => pure decl.name
    Nothing => do
      _ <- internAttrGroup decl.fnAttrs; st1 <- getState
      putState ({ externs := MkRuntimeDecls (smInsert decl.name decl st1.externs.byName) (st1.externs.order :< decl.name) } st1); pure decl.name

public export addGlobal : String -> EmitM ()
addGlobal l = modifyState (\st => { globals := st.globals :< l } st)
public export withCurFn : (FnBuf -> Either String (a, FnBuf)) -> EmitM a
withCurFn f = MkEmitM (\st => case st.curFn of Nothing => Left "no active function"; Just fb => case f fb of Left e => Left e; Right (x, fb1) => Right (x, { curFn := Just fb1 } st))
updCurBB : (BasicBlock -> BasicBlock) -> EmitM ()
updCurBB f = withCurFn (\fb => case nmLookup fb.curBlock fb.blocks of Just bb => Right ((), { blocks := nmInsert fb.curBlock (f bb) fb.blocks } fb); Nothing => Left "invalid block")

public export freshReg : String -> EmitM String
freshReg tag = withCurFn (\fb => let n = fb.nextReg in Right (llvmLocalRef (if tag == "" then "t" ++ show n else tag ++ "." ++ show n), { nextReg := S n } fb))
public export mkBB : String -> EmitM BlockId
mkBB tag = withCurFn (\fb => let bid = fb.nextBlock; lbl = if tag == "" then "bb." ++ show bid else tag ++ "." ++ show bid in Right (bid, { nextBlock := S bid, blocks := nmInsert bid (MkBasicBlock bid lbl [<] [<] Nothing) fb.blocks, blockOrder := fb.blockOrder :< bid } fb))
public export getInsertBlock : EmitM BlockId
getInsertBlock = withCurFn (\fb => Right (fb.curBlock, fb))
public export setInsertPoint : BlockId -> EmitM ()
setInsertPoint bid = withCurFn (\fb => Right ((), { curBlock := bid } fb))
public export getBlockLabel : BlockId -> EmitM String
getBlockLabel bid = withCurFn (\fb => case nmLookup bid fb.blocks of Just bb => Right (bb.label, fb); Nothing => Left ("unknown block " ++ show bid))
public export hasTerminator : EmitM Bool
hasTerminator = withCurFn (\fb => case nmLookup fb.curBlock fb.blocks of Just bb => Right (isJust bb.term, fb); Nothing => Left "invalid block")
public export emitLine : String -> EmitM ()
emitLine line = updCurBB (\bb => { insts := bb.insts :< ("  " ++ line) } bb)
public export emitTerm : String -> EmitM ()
emitTerm line = updCurBB (\bb => { term := Just ("  " ++ line) } bb)
public export emitEntryAlloca : String -> LlvmTy -> Nat -> EmitM LlvmVal
emitEntryAlloca tag ty align = do
  reg <- freshReg tag
  let al = if align > 1 then ", align " ++ show align else ""
  withCurFn (\fb => Right ((), { entryAllocas := fb.entryAllocas :< ("  " ++ reg ++ " = alloca " ++ showLlvmTy ty ++ al) } fb))
  pure (mkReg lPtr reg)
public export createPhi : LlvmTy -> String -> EmitM (PhiId, LlvmVal)
createPhi ty tag = do
  reg <- freshReg tag
  withCurFn (\fb => case nmLookup fb.curBlock fb.blocks of
    Nothing => Left "createPhi outside block"
    Just bb => let pid = fb.nextPhi in Right ((pid, mkReg ty reg), { nextPhi := S pid, blocks := nmInsert fb.curBlock ({ phiIds := bb.phiIds :< pid } bb) fb.blocks, phis := nmInsert pid (MkPhiNode reg ty [<]) fb.phis } fb))
public export addPhiIncoming : PhiId -> LlvmVal -> BlockId -> EmitM ()
addPhiIncoming pid val predBB = do
  predLbl <- getBlockLabel predBB
  withCurFn (\fb => case nmLookup pid fb.phis of Nothing => Left ("unknown phi " ++ show pid); Just pn => Right ((), { phis := nmInsert pid ({ incoming := pn.incoming :< (val.repr, llvmLocalRef predLbl) } pn) fb.phis } fb))

public export renderFnBuf : FnBuf -> String
renderFnBuf fb = unlines ((fb.header :: concatMap renderBlock (fb.blockOrder <>> [])) ++ ["}"])
  where
    renderPhi : PhiId -> List String
    renderPhi pid = case nmLookup pid fb.phis of
      Nothing => []
      Just pn => case pn.incoming <>> [] of [] => []; incs => ["  " ++ pn.reg ++ " = phi " ++ showLlvmTy pn.ty ++ " " ++ joinBy ", " (map (\(v, l) => "[ " ++ v ++ ", " ++ l ++ " ]") incs)]
    renderBlock : BlockId -> List String
    renderBlock bid = case nmLookup bid fb.blocks of
      Nothing => []
      Just bb => (llvmIdent bb.label ++ ":") :: (concatMap renderPhi (bb.phiIds <>> []) ++ (if bid == 0 then fb.entryAllocas <>> [] else []) ++ (bb.insts <>> []) ++ [fromMaybe "  unreachable" bb.term])

public export beginFn : String -> EmitM (Maybe FnBuf)
beginFn hdr = do st <- getState; putState ({ curFn := Just (initFnBuf hdr) } st); pure st.curFn
public export finishFn : Maybe FnBuf -> EmitM ()
finishFn prev = do st <- getState; case st.curFn of Nothing => failEmit "finishFn without active fn"; Just fb => putState ({ emittedFns := st.emittedFns :< renderFnBuf fb, curFn := prev } st)
