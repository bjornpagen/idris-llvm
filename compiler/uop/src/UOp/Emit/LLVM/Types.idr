-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Core LLVM 24 text-IR emitter types, typed LLVM IR types/values,
||| dense integer-indexed basic-block/PHI function buffer with typed CFG
||| dead-block pruning, unified module state, and total `EmitM`.
module UOp.Emit.LLVM.Types

import Data.Bits
import Data.List
import Data.Maybe
import Data.SnocList
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.Driver
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout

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
data LlvmTy = LVoid | LPtr | LInt Nat | LF16 | LBF16 | LF32 | LF64 | LArray Nat LlvmTy | LStruct Bool (List LlvmTy)

mutual
  public export
  showLlvmTy : LlvmTy -> String
  showLlvmTy t = case t of
    LVoid => "void"; LPtr => "ptr"; LInt bw => "i" ++ show bw
    LF16 => "half"; LBF16 => "bfloat"; LF32 => "float"; LF64 => "double"
    LArray n el => "[" ++ show n ++ " x " ++ showLlvmTy el ++ "]"
    LStruct False fs => "{ " ++ showLlvmTyList fs ++ " }"
    LStruct True  fs => "<{ " ++ showLlvmTyList fs ++ " }>"

  showLlvmTyList : List LlvmTy -> String
  showLlvmTyList []        = ""
  showLlvmTyList [x]       = showLlvmTy x
  showLlvmTyList (x :: xs) = showLlvmTy x ++ ", " ++ showLlvmTyList xs

public export
Show LlvmTy where show = showLlvmTy

public export
Eq LlvmTy where a == b = showLlvmTy a == showLlvmTy b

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
llvmIntrSuffix LPtr      = "p0"
llvmIntrSuffix t         = showLlvmTy t

mutual
  public export
  llvmTy : LayoutTable -> Ty -> LlvmTy
  llvmTy lays t = case t of
    TUnit => lI8; TBool => lI1; TInt w _ => LInt (widthBits w)
    TF64 => lF64; TF32 => lF32; TF16 => lF16; TBF16 => lBF16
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

-- 3. Conventions, Runtime Declarations, Typed Blocks/PHIs & Unified State

public export data ReturnMode = RMFnReturn | RMInlineExit
public export data CallConv   = CCC | CCTail
public export data Linkage    = LinkExternal | LinkInternal | LinkPrivate
public export data LlvmMemEff = EffDefault | EffNone | EffReadOnly | EffArgMemRead

public export
Eq ReturnMode where
  RMFnReturn   == RMFnReturn   = True
  RMInlineExit == RMInlineExit = True
  _            == _            = False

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
Eq CallConv where a == b = showCC a == showCC b

public export
Eq LlvmMemEff where a == b = showMemEff a == showMemEff b

public export
record ExternDecl where
  constructor MkExternDecl
  name, retAttrs, fnAttrs : String
  retTy    : LlvmTy
  params   : List (LlvmTy, String)
  dsoLocal : Bool
  cc       : CallConv

public export
record RuntimeDecls where
  constructor MkRuntimeDecls
  byName : StrMap ExternDecl
  order  : SnocList String

public export
formatExternDecl : Maybe Nat -> ExternDecl -> String
formatExternDecl mGrp d =
  let dso = if d.dsoLocal then "dso_local " else ""
      ra  = if d.retAttrs == "" then "" else d.retAttrs ++ " "
      ps  = joinBy ", " (map (\(t, a) => if a == "" then showLlvmTy t else showLlvmTy t ++ " " ++ a) d.params)
      ga  = maybe "" (\g => " #" ++ show g) mGrp
  in "declare " ++ dso ++ showCC d.cc ++ ra ++ showLlvmTy d.retTy ++ " " ++ llvmGlobalRef d.name ++ "(" ++ ps ++ ")" ++ ga

public export BlockId, PhiId : Type
BlockId = Nat
PhiId   = Nat

public export
record PhiNode where
  constructor MkPhiNode
  reg      : String
  ty       : LlvmTy
  incoming : SnocList (String, BlockId)

public export
record BasicBlock where
  constructor MkBasicBlock
  bbId   : BlockId
  label  : String
  phiIds : SnocList PhiId
  insts  : SnocList String
  term   : Maybe String
  succs  : List BlockId

public export
record FnBuf where
  constructor MkFnBuf
  header       : String
  nextBlock    : Nat
  nextPhi      : Nat
  nextReg      : Nat
  curBlock     : BlockId
  blocks       : NatMap BasicBlock
  blockOrder   : SnocList BlockId
  phis         : NatMap PhiNode
  entryAllocas : SnocList String

public export
initFnBuf : String -> FnBuf
initFnBuf hdr =
  MkFnBuf hdr 1 0 0 0
    (nmInsert 0 (MkBasicBlock 0 "entry" [<] [<] Nothing []) nmEmpty)
    [< 0] nmEmpty [<]

public export
record FnState where
  constructor MkFnState
  fg           : FnGraph
  fnName       : String
  fnCC         : CallConv
  fnRetTy      : LlvmTy
  nodeMap      : NatMap UOpNode
  rgnMap       : NatMap RegionNode
  vals         : NatMap LlvmVal
  rgnEntryBB   : NatMap BlockId
  rgnPhis      : NatMap (List PhiId)
  pureByRegion : NatMap (List UOpId)
  stmtNodes    : NatSet

public export
record LlvmEmitState where
  constructor MkLlvmEmitState
  uir                    : UIRModule
  layouts                : LayoutTable
  opts                   : LlvmEmitOptions
  usesTailCC             : NatSet
  neededSumHelpers       : NatSet
  neededSccStepHelpers   : NatSet
  fnCCByName             : StrMap CallConv
  fnRetTyByName          : StrMap LlvmTy
  fnNameByIdx            : NatMap String
  externs                : RuntimeDecls
  globals                : SnocList String
  helperFns              : SnocList String
  emittedFns             : SnocList String
  nvptxKernels           : SnocList String
  strPool                : StrMap String
  textPool               : StrMap String
  atomPool               : StrMap String
  sumReleaseHelpers      : NatMap String
  sumReleaseChildHelpers : NatMap String
  sumSccStepHelpers      : NatMap String
  sumSccGroup            : NatMap Nat
  sumSccsComputed        : Bool
  sccPopFn               : Maybe String
  memoTrackFn            : Maybe String
  memoUntrackFn          : Maybe String
  liveMemoHead           : Maybe String
  cafGlobals             : SnocList (String, String)
  mdPool                 : StrMap Nat
  attrGroupMap           : StrMap Nat
  mdList                 : SnocList (Nat, String)
  attrGroupList          : SnocList (Nat, String)
  nextMd                 : Nat
  nextAttrGroup          : Nat
  uniqueCounter          : Nat
  curFn                  : Maybe FnBuf

public export
initEmitState : UIRModule -> LayoutTable -> LlvmEmitOptions -> LlvmEmitState
initEmitState mod lays opts = MkLlvmEmitState
  mod lays opts nsEmpty nsEmpty nsEmpty smEmpty smEmpty nmEmpty
  (MkRuntimeDecls smEmpty [<])
  [<] [<] [<] [<] smEmpty smEmpty smEmpty
  nmEmpty nmEmpty nmEmpty nmEmpty False
  Nothing Nothing Nothing Nothing [<]
  (smInsert "!{}" 0 smEmpty) smEmpty [< (0, "!{}")] [<] 1 0 0 Nothing

-- 4. Total State+Either Monad (`EmitM`) and Core IR Builder Primitives

public export
data EmitM : Type -> Type where
  MkEmitM : (LlvmEmitState -> Either String (a, LlvmEmitState)) -> EmitM a

public export
runEmitM : EmitM a -> LlvmEmitState -> Either String (a, LlvmEmitState)
runEmitM (MkEmitM f) st = f st

public export
Functor EmitM where
  map g (MkEmitM f) = MkEmitM (\st => case f st of Left e => Left e; Right (x, s1) => Right (g x, s1))

public export
Applicative EmitM where
  pure x = MkEmitM (\st => Right (x, st))
  MkEmitM ff <*> MkEmitM fx = MkEmitM (\st => case ff st of
    Left e        => Left e
    Right (g, s1) => case fx s1 of
      Left e        => Left e
      Right (x, s2) => Right (g x, s2))

public export
Monad EmitM where
  MkEmitM fx >>= k = MkEmitM (\st => case fx st of Left e => Left e; Right (x, s1) => runEmitM (k x) s1)

public export
getState : EmitM LlvmEmitState
getState = MkEmitM (\st => Right (st, st))

public export
putState : LlvmEmitState -> EmitM ()
putState st = MkEmitM (\_ => Right ((), st))

public export
modifyState : (LlvmEmitState -> LlvmEmitState) -> EmitM ()
modifyState f = MkEmitM (\st => Right ((), f st))

public export
failEmit : String -> EmitM a
failEmit msg = MkEmitM (\_ => Left msg)

public export
forEachM : List a -> (a -> EmitM ()) -> EmitM ()
forEachM []        _ = pure ()
forEachM (x :: xs) f = do f x; forEachM xs f

public export
foldM : (acc -> a -> EmitM acc) -> acc -> List a -> EmitM acc
foldM _ acc []        = pure acc
foldM f acc (x :: xs) = do acc1 <- f acc x; foldM f acc1 xs

public export
freshUnique : EmitM Nat
freshUnique = do
  st <- getState
  putState ({ uniqueCounter := S st.uniqueCounter } st)
  pure st.uniqueCounter

public export
internAttrGroup : String -> EmitM (Maybe Nat)
internAttrGroup "" = pure Nothing
internAttrGroup txt = do
  st <- getState
  case smLookup txt st.attrGroupMap of
    Just gid => pure (Just gid)
    Nothing  =>
      let gid = st.nextAttrGroup
      in do
        putState ({ attrGroupMap := smInsert txt gid st.attrGroupMap
                  , attrGroupList := st.attrGroupList :< (gid, txt)
                  , nextAttrGroup := S gid } st)
        pure (Just gid)

public export
internMd : String -> EmitM Nat
internMd body = do
  st <- getState
  case smLookup body st.mdPool of
    Just mid => pure mid
    Nothing  =>
      let mid = st.nextMd
      in do
        putState ({ mdPool := smInsert body mid st.mdPool
                  , mdList := st.mdList :< (mid, body)
                  , nextMd := S mid } st)
        pure mid

public export
freshDistinctMd : String -> EmitM Nat
freshDistinctMd body = do
  st <- getState
  let mid = st.nextMd
  putState ({ mdList := st.mdList :< (mid, "distinct " ++ body), nextMd := S mid } st)
  pure mid

||| Allocate a self-referencing distinct loop metadata node `!lid = distinct !{!lid, !m1, ...}`.
public export
freshSelfRefLoopMd : List Nat -> EmitM Nat
freshSelfRefLoopMd extras = do
  st <- getState
  let lid  = st.nextMd
      refs = joinBy ", " (map (\m => "!" ++ show m) (lid :: extras))
      rhs  = "distinct !{" ++ refs ++ "}"
  putState ({ mdList := st.mdList :< (lid, rhs), nextMd := S lid } st)
  pure lid

public export
declareExtern : ExternDecl -> EmitM String
declareExtern decl = do
  st <- getState
  case smLookup decl.name st.externs.byName of
    Just _  => pure decl.name
    Nothing => do
      _ <- internAttrGroup decl.fnAttrs
      st1 <- getState
      putState ({ externs := MkRuntimeDecls (smInsert decl.name decl st1.externs.byName) (st1.externs.order :< decl.name) } st1)
      pure decl.name

public export
addGlobal : String -> EmitM ()
addGlobal l = modifyState (\st => { globals := st.globals :< l } st)

public export
withCurFn : (FnBuf -> Either String (a, FnBuf)) -> EmitM a
withCurFn f = MkEmitM (\st => case st.curFn of
  Nothing => Left "no active function"
  Just fb => case f fb of
    Left e        => Left e
    Right (x, b1) => Right (x, { curFn := Just b1 } st))

updCurBB : (BasicBlock -> BasicBlock) -> EmitM ()
updCurBB f = withCurFn (\fb => case nmLookup fb.curBlock fb.blocks of
  Just bb => Right ((), { blocks := nmInsert fb.curBlock (f bb) fb.blocks } fb)
  Nothing => Left "invalid block")

public export
freshReg : String -> EmitM String
freshReg tag = withCurFn (\fb =>
  let n = fb.nextReg
  in Right (llvmLocalRef (if tag == "" then "t" ++ show n else tag ++ "." ++ show n), { nextReg := S n } fb))

public export
mkBB : String -> EmitM BlockId
mkBB tag = withCurFn (\fb =>
  let bid = fb.nextBlock
      lbl = if tag == "" then "bb." ++ show bid else tag ++ "." ++ show bid
  in Right (bid, { nextBlock := S bid
                 , blocks := nmInsert bid (MkBasicBlock bid lbl [<] [<] Nothing []) fb.blocks
                 , blockOrder := fb.blockOrder :< bid } fb))

public export
getInsertBlock : EmitM BlockId
getInsertBlock = withCurFn (\fb => Right (fb.curBlock, fb))

public export
setInsertPoint : BlockId -> EmitM ()
setInsertPoint bid = withCurFn (\fb => Right ((), { curBlock := bid } fb))

public export
getBlockLabel : BlockId -> EmitM String
getBlockLabel bid = withCurFn (\fb => case nmLookup bid fb.blocks of
  Just bb => Right (bb.label, fb)
  Nothing => Left ("unknown block " ++ show bid))

public export
hasTerminator : EmitM Bool
hasTerminator = withCurFn (\fb => case nmLookup fb.curBlock fb.blocks of
  Just bb => Right (isJust bb.term, fb)
  Nothing => Left "invalid block")

public export
emitLine : String -> EmitM ()
emitLine line = updCurBB (\bb => { insts := bb.insts :< ("  " ++ line) } bb)

public export
emitTermWithSuccs : String -> List BlockId -> EmitM ()
emitTermWithSuccs line scs = updCurBB (\bb =>
  case bb.term of
    Just _  => bb
    Nothing => { term := Just ("  " ++ line), succs := scs } bb)

public export
emitTerm : String -> EmitM ()
emitTerm line = emitTermWithSuccs line []

public export
emitEntryAlloca : String -> LlvmTy -> Nat -> EmitM LlvmVal
emitEntryAlloca tag ty align = do
  reg <- freshReg tag
  let al = if align > 1 then ", align " ++ show align else ""
  withCurFn (\fb => Right ((), { entryAllocas := fb.entryAllocas :< ("  " ++ reg ++ " = alloca " ++ showLlvmTy ty ++ al) } fb))
  pure (mkReg lPtr reg)

public export
createPhiIn : BlockId -> LlvmTy -> String -> EmitM (PhiId, LlvmVal)
createPhiIn bid ty tag = do
  reg <- freshReg tag
  withCurFn (\fb => case nmLookup bid fb.blocks of
    Nothing => Left ("createPhiIn: unknown block " ++ show bid)
    Just bb =>
      let pid = fb.nextPhi
      in Right ((pid, mkReg ty reg),
                { nextPhi := S pid
                , blocks := nmInsert bid ({ phiIds := bb.phiIds :< pid } bb) fb.blocks
                , phis := nmInsert pid (MkPhiNode reg ty [<]) fb.phis } fb))

public export
createPhi : LlvmTy -> String -> EmitM (PhiId, LlvmVal)
createPhi ty tag = do
  cur <- getInsertBlock
  createPhiIn cur ty tag

public export
getPhiTy : PhiId -> EmitM LlvmTy
getPhiTy pid = withCurFn (\fb => case nmLookup pid fb.phis of
  Just pn => Right (pn.ty, fb)
  Nothing => Left ("unknown phi " ++ show pid))

public export
addPhiIncoming : PhiId -> LlvmVal -> BlockId -> EmitM ()
addPhiIncoming pid val predBB =
  withCurFn (\fb => case nmLookup pid fb.phis of
    Nothing => Left ("unknown phi " ++ show pid)
    Just pn => Right ((), { phis := nmInsert pid ({ incoming := pn.incoming :< (val.repr, predBB) } pn) fb.phis } fb))

-- Dead-block pruning over typed `BasicBlock.succs` (zero IR string parsing)

reachableBlocks : List BlockId -> NatMap BasicBlock -> List BlockId -> NatSet -> NatSet
reachableBlocks [] _ _ vis = vis
reachableBlocks (_ :: fuel) blks frontier vis =
  case frontier of
    [] => vis
    _  =>
      let nexts = concatMap (\bid => case nmLookup bid blks of
                    Nothing => []
                    Just bb => filter (\s => not (nsMember s vis)) bb.succs) frontier
          (vis', uniqNext) : (NatSet, List BlockId) =
            foldl (\(v, acc), s =>
              if nsMember s v then (v, acc) else (nsInsert s v, s :: acc))
              (vis, []) nexts
      in reachableBlocks fuel blks uniqNext vis'

public export
renderFnBuf : FnBuf -> String
renderFnBuf fb =
  let ordered = fb.blockOrder <>> []
      reach   = reachableBlocks ordered fb.blocks [0] (nsInsert 0 nsEmpty)
      kept    = filter (\bid => nsMember bid reach) ordered
  in unlines ((fb.header :: concatMap (renderBlock reach) kept) ++ ["}"])
  where
    labelOf : BlockId -> String
    labelOf bid = case nmLookup bid fb.blocks of
      Just bb => llvmLocalRef bb.label
      Nothing => "%entry"

    renderPhi : NatSet -> PhiId -> List String
    renderPhi reach pid = case nmLookup pid fb.phis of
      Nothing => []
      Just pn =>
        let liveIncs = filter (\(_, predId) => nsMember predId reach) (pn.incoming <>> [])
            pairs    = case liveIncs of
                         [] => ["[ poison, %entry ]"]
                         xs => map (\(v, pId) => "[ " ++ v ++ ", " ++ labelOf pId ++ " ]") xs
        in ["  " ++ pn.reg ++ " = phi " ++ showLlvmTy pn.ty ++ " " ++ joinBy ", " pairs]

    renderBlock : NatSet -> BlockId -> List String
    renderBlock reach bid = case nmLookup bid fb.blocks of
      Nothing => []
      Just bb =>
        (llvmIdent bb.label ++ ":") ::
        (concatMap (renderPhi reach) (bb.phiIds <>> [])
         ++ (if bid == 0 then fb.entryAllocas <>> [] else [])
         ++ (bb.insts <>> [])
         ++ [fromMaybe "  unreachable" bb.term])

public export
beginFn : String -> EmitM (Maybe FnBuf)
beginFn hdr = do
  st <- getState
  putState ({ curFn := Just (initFnBuf hdr) } st)
  pure st.curFn

public export
finishHelperFn : Maybe FnBuf -> EmitM ()
finishHelperFn prev = do
  st <- getState
  case st.curFn of
    Nothing => failEmit "finishHelperFn without active fn"
    Just fb => putState ({ helperFns := st.helperFns :< renderFnBuf fb, curFn := prev } st)

public export
finishFn : Maybe FnBuf -> EmitM ()
finishFn prev = do
  st <- getState
  case st.curFn of
    Nothing => failEmit "finishFn without active fn"
    Just fb => putState ({ emittedFns := st.emittedFns :< renderFnBuf fb, curFn := prev } st)

-- 5. Callback Signatures Breaking Module Cycles cleanly (Control -> MemoStr/Loops)

public export
LowerRegionFn : Type
LowerRegionFn = FnState -> RegionId -> ReturnMode -> Maybe (BlockId, Maybe PhiId) -> EmitM FnState

public export
EmitCrashFn : Type
EmitCrashFn = FnState -> CrashCause -> Loc -> List LlvmVal -> EmitM ()
