-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Versioned library boundary for freestanding wasm64. Only closed, checked
||| entry signatures reach the wire. All ordinary bodies use the LLVM emitter.
module UOp.Emit.Wasm

import Array
import Front
import UOp.Emit.LLVM.PieceLayout
import Data.List
import Data.List.Elem
import Data.SortedSet as SS
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Contract
import UOp.Emit.Error
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.Shard
import UOp.Emit.LLVM.Types
import UOp.Emit.Stack
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Pipeline
import UOp.TargetProofs
import UOp.Types

%hide Prelude.(>>)
%default total

data VariantAbi = VarZero | VarPtr | VarTrunc Nat

data Field = Empty | Bit | Word Width | Real64 | Text | Bytes | Composite Nat WireShape VariantAbi

-- The erased Either type is represented by its two one-field constructors.
-- Keep each payload paired with its physical offset through emission.
record Arm where
  constructor MkArm
  slot : FieldSlot
  payload : Field

data Reply = Direct Field | Fallible Arm Arm

refuse : String -> WasmRefusal -> Either CompileError a
refuse fn why = Left (WasmRefused fn why)

primField : Ty -> Maybe Field
primField TUnit      = Just Empty
primField TBool      = Just Bit
primField (TInt w _) = Just (Word w)
primField TF64       = Just Real64
primField TStr       = Just Text
primField TBuffer    = Just Bytes
primField _          = Nothing

-- Only representations understood by `runtime/rust/wasm/codec.rs` (`%idris_shape`) may cross the wire.
sumVariantAbi : SumRepr -> Maybe VariantAbi
sumVariantAbi SLZeroWord           = Just VarZero
sumVariantAbi (SLPureEnum n)       = Just (VarTrunc (enumBits n))
sumVariantAbi SLSingle             = Just VarPtr
sumVariantAbi (SLPtrNiche sole atom) = if sole == atom then Just VarPtr else Nothing
sumVariantAbi SLTagged             = Just VarPtr
sumVariantAbi _                    = Nothing

checkField : LayoutTable -> String -> WireShape -> Ty -> Either CompileError Field
checkField _ fn (Primitive tag) ty = do
  Just expected <- pure (wirePrimTy tag) | Nothing => refuse fn RefCompositeWireTy
  True <- pure (ty == expected) | False => refuse fn (RefTypeMismatch expected ty)
  maybe (refuse fn (RefUnsupportedWireTy ty)) Right (primField ty)
checkField lays fn shape (TSum sid) = do
  Just si <- pure (findSum sid lays) | Nothing => refuse fn RefMissingLayout
  Just abi <- pure (sumVariantAbi si.repr) | Nothing => refuse fn (RefUnsupportedWireTy (TSum sid))
  Right (Composite sid shape abi)
checkField _ fn _ ty = refuse fn (RefExpectedSum ty)

shapeRef : Nat -> String
shapeRef sid = "@__idris_shape_" ++ show sid

fieldAbi : Field -> (Nat, LlvmTy, Nat, String)
fieldAbi Empty                          = (0, lI8, 0, "null")
fieldAbi Bit                            = (1, lI1, 1, "null")
fieldAbi (Word w)                       = (widthBits w `div` 8, LInt (widthBits w), 0, "null")
fieldAbi Real64                         = (8, lF64, 0, "null")
fieldAbi Text                           = (8, lPtr, 2, "null")
fieldAbi Bytes                          = (8, lPtr, 4, "null")
fieldAbi (Composite sid _ VarZero)      = (0, lI8, 3, shapeRef sid)
fieldAbi (Composite sid _ VarPtr)       = (8, lPtr, 3, shapeRef sid)
fieldAbi (Composite sid _ (VarTrunc w)) = (w `div` 8, LInt w, 3, shapeRef sid)

slotBoundsOk : CtorLayout -> FieldSlot -> Nat -> Bool
slotBoundsOk cl slot w =
  slot.byteSize == w && (w == 0 || (slot.byteOffset >= cellHeaderBytes && slot.byteOffset + w <= ctorTotalBytes cl))

checkArm : LayoutTable -> String -> CtorLayout -> FieldSlot -> WireShape -> Either CompileError Arm
checkArm lays fn cl slot sh = do
  f <- checkField lays fn sh slot.ty
  case fieldAbi f of
    (w, _, _, _) => if slotBoundsOk cl slot w then Right (MkArm slot f) else refuse fn RefInconsistentShape

replyOf : LayoutTable -> FnGraph -> WireShape -> Maybe WireShape -> Either CompileError Reply
replyOf lays entry ok Nothing = Direct <$> checkField lays entry.fnName ok entry.retTy
replyOf lays entry ok (Just err) = do
  TSum sid <- pure entry.retTy | _ => bad
  Just si <- pure (findSum sid lays) | Nothing => bad
  (SLTagged, [l, r]) <- pure (si.repr, si.ctors) | _ => bad
  (True, [failure], [success]) <- pure (l.ctorId == 0 && r.ctorId == 1 && ctorTotalBytes l >= cellHeaderBytes && ctorTotalBytes r >= cellHeaderBytes, ctorFields l, ctorFields r) | _ => bad
  Fallible <$> checkArm lays entry.fnName l failure err <*> checkArm lays entry.fnName r success ok
  where
    bad : Either CompileError Reply
    bad = refuse entry.fnName RefExpectedTaggedEither

record Exported where
  constructor MkExported
  index : Nat
  entry : FnEmitSig
  arguments : List Field
  reply : Reply

checkArgs : LayoutTable -> String -> List WireShape -> List (Ty, a) -> Either CompileError (List Field)
checkArgs _    _  []        []             = Right []
checkArgs lays fn (s :: ss) ((t, _) :: ts) = (::) <$> checkField lays fn s t <*> checkArgs lays fn ss ts
checkArgs _    fn _         _              = refuse fn RefContractArityMismatch

signature : ModCtx s -> LayoutTable -> (WireOp, FnId) -> Either CompileError Exported
signature ctx lays (op, root) = do
  Just sig <- pure (factAt ctx.fnSigs root) | Nothing => refuse (invokeName op.id) RefMissingLibraryRoot
  let f = sig.graph
  args <- checkArgs lays f.fnName op.args f.params
  MkExported op.id sig args <$> replyOf lays f op.result op.failure

-- Freestanding wasm64 builtins (default-deny for any new BuiltinSym).
-- TODO(@HQ): promote to `esWasmFreestanding : Bool` on `ExtSym` in `UOp.ExtSym`.
wasmBuiltinCodes : SortedSet Bits8
wasmBuiltinCodes = SS.fromList $ map symCode
  [ SymStrLength, SymStrBytesLength, SymStrHead, SymStrTail
  , SymStrIndex, SymStrReverse, SymStrSubstr, SymStrCmp
  , SymStrScalarAt, SymStrDropBytes, SymStrScalarBytes, SymStrConcat
  , SymStrToInt, SymStrToDouble, SymStrFreeze, SymStrPutS
  , SymStrPutC, SymStrPutI, SymStrPutU, SymStrPutD, SymStrPutB
  , SymBigFromIntU, SymBigFromIntS, SymNatFromBig, SymBigCmp, SymBigAdd
  , SymBigPred, SymBigToInt, SymBigSub, SymBigMul
  , SymBigDiv, SymBigMod, SymBigNeg, SymBigAnd, SymBigOr
  , SymBigXor, SymBigShl, SymBigShr, SymBigFromDouble
  , SymBigToDouble, SymBigFromStr, SymSmallWord, SymToInt
  , SymIoBufferCopy, SymIoBufferSetString, SymIoBufferGetString
  , SymKt128Init, SymKt128Update, SymKt128Finalize, SymKt128Oneshot ]

-- Target-specific runtime dependencies have to be known before linking.
-- Heap cells, internal algebraic data and the frame stack all live in
-- linear memory. External primitives need an explicit freestanding ABI.
checkNodeTy : String -> Ty -> Either CompileError ()
checkNodeTy fn (TMemo _)     = refuse fn RefResidualMemoValue
checkNodeTy _  TUnit         = Right ()
checkNodeTy _  TBool         = Right ()
checkNodeTy _  (TInt _ _)    = Right ()
checkNodeTy _  TF64          = Right ()
checkNodeTy _  TStr          = Right ()
checkNodeTy _  TBuffer       = Right ()
checkNodeTy _  TChar         = Right ()
checkNodeTy _  (TFin _)      = Right ()
checkNodeTy _  TBig          = Right ()
checkNodeTy _  (TIOArray _)  = Right ()
checkNodeTy _  (TIORef _)    = Right ()
checkNodeTy _  (TArray _ _)  = Right ()
checkNodeTy _  (TLArray _ _) = Right ()
checkNodeTy _  (TSum _)      = Right ()
checkNodeTy _  TBuilder      = Right ()
checkNodeTy _  TReuseTok     = Right ()
checkNodeTy _  (THolePtr _)  = Right ()
checkNodeTy fn t             = refuse fn (RefUnsupportedWireTy t)

checkNode : String -> UOpNode -> Either CompileError ()
checkNode fn n = checkInstr *> checkNodeTy fn n.ty
  where
    checkInstr : Either CompileError ()
    checkInstr = case n.instr of
      InstExtCall (RustCall nm)   => refuse fn (RefNativeRustImport nm)
      InstExtCall (BuiltinCall s) =>
        if SS.contains (symCode s) wasmBuiltinCodes then Right () else refuse fn (RefUnavailableBuiltin s)
      InstAlloc AllocCaf => refuse fn RefCafLifetime
      InstMemoDelay _ _  => refuse fn RefResidualMemoDelay
      InstMemoForce _    => refuse fn RefResidualMemoForce
      _                  => Right ()

-- Static descriptions are shared by all occurrences of a monomorphic sum.
-- Constructor fields follow the public order. Each carries its actual
-- physical offset and width, so pointer-first packing stays private.
variants : WireIndex -> WireShape -> Either CompileError (Nat, List (List WireShape))
variants defIdx sh = case (sh, shapeVariants defIdx sh) of
  (Optional _,  Just cs)          => Right (1, cs)
  (Sequence _,  Just cs)          => Right (2, cs)
  (Named _,     Just [(f :: fs)]) => Right (0, [f :: fs])
  (Named _,     Just cs)          => Right (3, cs)
  (Named n,     Nothing)          => refuse n RefMissingType
  (Primitive t, Nothing)          => refuse ("p" ++ show (wireTag t)) RefInconsistentShape
  _                               => refuse "" RefInconsistentShape

descriptor : String -> Nat -> Nat -> Nat -> String -> String
descriptor ty a b c ref = ty ++ " { i64 " ++ show a ++ ", i64 " ++ show b ++ ", i64 "
                        ++ show c ++ ", ptr " ++ ref ++ " }"

array : String -> String -> List String -> String
array name ty items = name ++ " = private constant [" ++ show (length items) ++ " x "
                   ++ ty ++ "] [" ++ fastJoinBy ", " items ++ "]"

slotSpec : LayoutTable -> String -> CtorLayout -> Nat -> WireShape -> Either CompileError String
slotSpec lays fn cl i shape = do
  Just slot <- pure (findLogicalField i cl) | _ => refuse fn RefMissingCtorField
  f <- checkField lays fn shape slot.ty
  case fieldAbi f of
    (wireBytes, _, kind, ref) => do
      True <- pure (slotBoundsOk cl slot wireBytes) | False => refuse fn RefInconsistentShape
      pure (descriptor "%idris_slot" slot.byteOffset slot.byteSize kind ref)

ctorSpec : LayoutTable -> SumLayoutInfo -> (CtorLayout, List WireShape) ->
           Either CompileError (String, String)
ctorSpec lays si (cl, shapes) = do
  let fn = shapeRef si.sumId ++ "_" ++ show cl.ctorId
  True <- pure (length shapes == length (ctorFields cl)) | False => refuse fn RefCtorArityMismatch
  slots <- traverseSlots fn 0 shapes
  -- An atom constructor has no bytes on the wire and no base address.
  let stored = if ctorIsAtom cl then [] else slots
      fields = array fn "%idris_slot" stored
      ctor = "%idris_ctor { i64 " ++ show (ctorTotalBytes cl) ++ ", i64 " ++
             show (length stored) ++ ", ptr " ++ fn ++ " }"
  pure (fields, ctor)
  where
    traverseSlots : String -> Nat -> List WireShape -> Either CompileError (List String)
    traverseSlots _ _ [] = Right []
    traverseSlots fn i (sh :: rest) = (::) <$> slotSpec lays fn cl i sh <*> traverseSlots fn (S i) rest

ctorsValid : Nat -> Nat -> List CtorLayout -> Bool
ctorsValid _ _ [] = True
ctorsValid i imm (cl :: rest) =
  let b = ctorTotalBytes cl
  in cl.ctorId == i
       && ((b == 0) == (i < imm))
       && (b == 0 || b >= cellHeaderBytes)
       && ctorsValid (S i) imm rest

sumSpec : LayoutTable -> WireIndex -> SumLayoutInfo -> WireShape -> Either CompileError String
sumSpec lays defIdx si shape = do
  let fn = shapeRef si.sumId
  Just _ <- pure (sumVariantAbi si.repr) | Nothing => refuse fn (RefUnsupportedWireTy (TSum si.sumId))
  (kind, ctors) <- variants defIdx shape
  True <- pure (length ctors == length si.ctors) | False => refuse fn RefCtorCountMismatch
  True <- pure ((kind /= 2 || si.repr == SLPtrNiche 1 1) && ctorsValid 0 (immediateLimit si.repr) si.ctors)
    | False => refuse fn RefInconsistentShape
  specs <- traverse (ctorSpec lays si) (zip si.ctors ctors)
  let ds = array (fn ++ "_ctors") "%idris_ctor" (map snd specs)
      header = fn ++ " = private constant " ++ descriptor "%idris_shape" kind
                   (immediateLimit si.repr) (length ctors) (fn ++ "_ctors")
  pure (fastUnlines (header :: ds :: map fst specs))

-- Emit descriptors directly from the nominal boundary sealed by `Stack.verifyPostPassWireRoots`.
descriptors : (lays : LayoutTable) -> WireIndex -> WasmBoundary lays -> Either CompileError (List String)
descriptors lays wireIdx boundary =
  traverse (\(fi, sh) => sumSpec lays wireIdx (index1 lays.bySlot fi) sh) (boundaryOrdered boundary)

callWasm : EmitCtx s -> RtSym -> List LlvmVal -> ST s LlvmVal
callWasm ctx sym args = declRtSym ctx.mod sym >>= \fn => emitRuntime ctx fn args

readArgument : EmitCtx s -> Field -> ST s LlvmVal
readArgument _ Empty = pure unitVal
readArgument ctx Bit = callWasm ctx RtWasmWord [ci32 1] >>= \r => emitCastInst ctx "trunc" r lI1
readArgument ctx (Word w) = let b = widthBits w in callWasm ctx RtWasmWord [ci32 b] >>= \r => if b == 64 then pure r else emitCastInst ctx "trunc" r (LInt b)
readArgument ctx Real64 = callWasm ctx RtWasmWord [ci32 64] >>= \r => emitCastInst ctx "bitcast" r lF64
readArgument ctx Text = callWasm ctx RtWasmText []
readArgument ctx Bytes = callWasm ctx RtWasmBuffer []
readArgument ctx (Composite sid _ abi) = do
  raw <- callWasm ctx RtWasmReadVariant [mkConst lPtr (shapeRef sid)]
  case abi of
    VarZero    => emitCastInst ctx "trunc" raw lI8
    VarPtr     => emitCastInst ctx "inttoptr" raw lPtr
    VarTrunc w => emitCastInst ctx "trunc" raw (LInt w)

writeAnswer : EmitCtx s -> LlvmVal -> Field -> ST s LlvmVal
writeAnswer ctx _ Empty = callWasm ctx RtWasmReply [ci64 0, ci32 0]
writeAnswer ctx val Bit = emitCastInst ctx "zext" val lI64 >>= \w => callWasm ctx RtWasmReply [w, ci32 1]
writeAnswer ctx val (Word w) = let b = widthBits w in (if b == 64 then pure val else emitCastInst ctx "zext" val lI64) >>= \v => callWasm ctx RtWasmReply [v, ci32 (b `div` 8)]
writeAnswer ctx val Real64 = emitCastInst ctx "bitcast" val lI64 >>= \b => callWasm ctx RtWasmReply [b, ci32 8]
writeAnswer ctx val Text = callWasm ctx RtWasmReplyText [val]
writeAnswer ctx val Bytes = callWasm ctx RtWasmReplyBuffer [val]
writeAnswer ctx val (Composite sid _ abi) = do
  bits <- case abi of
    VarPtr => emitCastInst ctx "ptrtoint" val lI64
    _      => emitCastInst ctx "zext" val lI64
  callWasm ctx RtWasmWriteVariant [mkConst lPtr (shapeRef sid), bits]

emitArmReply : EmitCtx s -> LlvmVal -> Arm -> ST s LlvmVal
emitArmReply ctx cell a = case a.slot.byteSize of
  Z   => writeAnswer ctx unitVal a.payload
  S _ => case fieldAbi a.payload of
    (_, ty, _, _) => loadInv ctx ty cell a.slot.byteOffset (alignBytes a.slot.align) >>= \v => writeAnswer ctx v a.payload

emitInvokeHelper : (mod : ModCtx s) -> Exported -> ST s (RuntimeFn mod)
emitInvokeHelper mod op = emitHelperFn mod (invokeName op.index) lI32 "" [] CCC OptHot False (\ctx, _ => do
  args <- mapListST (readArgument ctx) op.arguments
  state <- callWasm ctx RtWasmReady []
  valid <- emitICmp ctx "eq" state (ci32 0)
  invBB <- mkBB ctx "invoke"
  badBB <- mkBB ctx "invalid"
  emitCondBr ctx valid invBB badBB
  setInsertPoint ctx badBB
  emitRet ctx state
  setInsertPoint ctx invBB
  res <- emitWorker ctx op.entry args
  case op.reply of
    Direct ty => writeAnswer ctx res ty >>= emitRet ctx
    Fallible l r => do
      tag <- loadInv ctx lI32 res ctorTagOffset 4
      refused <- emitICmp ctx "eq" tag (ci32 0)
      lBB <- mkBB ctx "left.arm"
      rBB <- mkBB ctx "right.arm"
      emitCondBr ctx refused lBB rBB
      setInsertPoint ctx lBB
      ls <- emitArmReply ctx res l
      posted <- emitICmp ctx "eq" ls (ci32 0)
      code <- emitSelect ctx posted (ci32 1) ls
      emitRet ctx code
      setInsertPoint ctx rBB
      emitArmReply ctx res r >>= emitRet ctx)

emitBoundary : ModCtx s -> List Exported -> List String -> ST s ()
emitBoundary mod ops ds = do
  addGlobal mod $ fastUnlines $
    [ "%idris_slot = type { i64, i64, i64, ptr }"
    , "%idris_ctor = type { i64, i64, ptr }"
    , "%idris_shape = type { i64, i64, i64, ptr }"
    , "@idris_wasm_count = constant i32 " ++ show (length ops) ] ++ ds
  ctx <- beginBlocks mod
  entries <- mapListST (\op => (op,) <$> emitInvokeHelper ctx.mod op) ops
  -- Exported `@run(i32 %handle)` dispatcher built through `STFnBuf` + `RtSym`.
  define <- defineFn mod OptHot False []
  let hdr = define (formatFnHeader mod.opts.target.hw LinkExported CCC (plainAbi lI32) "@run"
                                   [(plainAbi lI32, "%handle")]) ""
  opCode <- callWasm ctx RtWasmOperation [mkReg lI32 "%handle"]
  staleBB <- mkBB ctx "stale"
  branches <- mapListST (\(op, decl) => map (\bb => (op, decl, bb)) (mkBB ctx ("call" ++ show op.index))) entries
  emitSwitch ctx opCode staleBB (map (\(op, _, bb) => (ci32 op.index, bb)) branches)
  setInsertPoint ctx staleBB
  emitRet ctx (ci32 2)
  forEachST branches (\(_, decl, bb) => do
    setInsertPoint ctx bb
    emitRuntime ctx decl [] >>= emitRet ctx)
  addGlobal mod (fastConcat (hdr :: !(finishBlocks ctx Nothing)))

export
openShard : (kind : ImageKind) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
            (work : Distribution opts image) -> PlanIndex work -> (shard : CguShard) ->
            (0 assigned : Elem shard (codeUnits (partitionPlan work))) ->
            ST s (Either CompileError (ModCtx s, Either FnEmitSig (ST s ())))
openShard kind opts image work idx shard assigned = do
  ctx <- ctxFromPlanIndex kind opts image work idx shard assigned
  let lays = emissionLayouts image.result
  pure $
    if lays.target /= opts.target.hw
      then Left WrongImage
      else case (entryPlan work, lays.image) of
        (ProgramRoot root _, ProgramImage) =>
          if hwBackend opts.target.hw /= BackendCpu
            then Left WrongImage
            else case shard.role of
              ShardMultiLeaf => Right (ctx, Right (pure ()))
              _ => do
                entry <- mapFst BrokenGraph (imageEntry ProgramImage root (.graph) (factAt ctx.fnSigs root))
                Right (ctx, Left entry)
        (WireRoots contract ops _ wireIdx boundary, LibraryImage imgC) =>
          if hwBackend opts.target.hw /= BackendWasm64 || imgC /= contract
            then Left WrongImage
            else if opts.checkedRuntime then Left CheckedWasm
            else case shard.role of
              ShardSingle => do
                () <- traverse_ (\f => checkNodeTy f.fnName f.retTy
                              *> traverse_ (\r => traverse_ (checkNodeTy f.fnName . (.argTy)) r.args) f.regions
                              *> traverse_ (checkNode f.fnName) f.nodes) ctx.uir.fns
                entries <- traverse (signature ctx lays) ops
                ds <- descriptors lays wireIdx boundary
                Right (ctx, Right $ do
                  let quoted = formatLlvmBytes contract
                  ident <- internMd ctx ("!{!\"idris2ts\", !" ++ substr 1 (length quoted) quoted ++ "}")
                  addGlobal ctx ("!wasm.custom_sections = !{!" ++ show ident ++ "}")
                  emitBoundary ctx entries ds)
              _ => Left WrongUnits
        _ => Left WrongImage
