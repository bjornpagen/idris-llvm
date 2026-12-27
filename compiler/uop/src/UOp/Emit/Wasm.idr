-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Versioned library boundary for freestanding wasm64. Only closed, checked
||| entry signatures reach the wire. All ordinary bodies use the LLVM emitter.
module UOp.Emit.Wasm

import Control.WellFounded
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Data.SortedMap as SM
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
import UOp.Types

%hide Prelude.(>>)
%default total

data VariantAbi = VarPtr | VarTrunc Nat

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

wireTable : List (WireTag, Ty, Field)
wireTable =
  [ (WUnit, TUnit, Empty), (WBool, TBool, Bit)
  , (WInt, TInt W64 Signed, Word W64), (WInt8, TInt W8 Signed, Word W8)
  , (WInt16, TInt W16 Signed, Word W16), (WInt32, TInt W32 Signed, Word W32)
  , (WInt64, TInt W64 Signed, Word W64), (WBits8, TInt W8 Unsigned, Word W8)
  , (WBits16, TInt W16 Unsigned, Word W16), (WBits32, TInt W32 Unsigned, Word W32)
  , (WBits64, TInt W64 Unsigned, Word W64), (WDouble, TF64, Real64)
  , (WString, TStr, Text), (WBytes, TBuffer, Bytes) ]

checkField : ModCtx s -> String -> WireShape -> Ty -> Either CompileError Field
checkField _ fn (Primitive tag) ty = do
  Just (_, expected, f) <- pure (find (\(tg, _, _) => wireTag tg == wireTag tag) wireTable)
    | Nothing => refuse fn RefCompositeWireTy
  if ty == expected then Right f else refuse fn (RefTypeMismatch expected ty)
checkField ctx fn shape (TSum sid) = do
  Just si <- pure (findSum sid ctx.layouts) | Nothing => refuse fn RefMissingLayout
  -- Only representations understood by `runtime/rust/wasm/codec.rs` (`%idris_shape`) may cross the wire.
  case si.repr of
    SLZeroWord     => Right (Composite sid shape (VarTrunc 8))
    SLPureEnum n   => Right (Composite sid shape (VarTrunc (enumBits n)))
    SLSingle       => Right (Composite sid shape VarPtr)
    SLPtrNiche _ _ => Right (Composite sid shape VarPtr)
    SLTagged       => Right (Composite sid shape VarPtr)
    _              => refuse fn (RefUnsupportedWireTy (TSum sid))
checkField _ fn _ ty = refuse fn (RefExpectedSum ty)

replyOf : ModCtx s -> FnGraph -> WireShape -> Maybe WireShape -> Either CompileError Reply
replyOf ctx entry ok Nothing = Direct <$> checkField ctx entry.fnName ok entry.retTy
replyOf ctx entry ok (Just err) = do
  TSum sid <- pure entry.retTy | _ => refuse entry.fnName RefExpectedTaggedEither
  Just si <- pure (findSum sid ctx.layouts) | Nothing => refuse entry.fnName RefExpectedTaggedEither
  SLTagged <- pure si.repr | _ => refuse entry.fnName RefExpectedTaggedEither
  [l, r] <- pure si.ctors | _ => refuse entry.fnName RefExpectedTaggedEither
  True <- pure (l.ctorId == 0 && r.ctorId == 1 && ctorTotalBytes l >= cellHeaderBytes && ctorTotalBytes r >= cellHeaderBytes) | False => refuse entry.fnName RefExpectedTaggedEither
  [failure] <- pure (ctorFields l) | _ => refuse entry.fnName RefExpectedTaggedEither
  [success] <- pure (ctorFields r) | _ => refuse entry.fnName RefExpectedTaggedEither
  left <- checkField ctx entry.fnName err failure.ty
  right <- checkField ctx entry.fnName ok success.ty
  pure (Fallible (MkArm failure left) (MkArm success right))

record Exported where
  constructor MkExported
  index : Nat
  entry : FnEmitSig
  arguments : List Field
  reply : Reply

wireFields : Exported -> List Field
wireFields e = e.arguments ++ case e.reply of
  Direct f => [f]
  Fallible l r => [l.payload, r.payload]

signature : ModCtx s -> (WireOp, FnId) -> Either CompileError Exported
signature ctx (op,root) = do
  Just sig <- pure (factAt ctx.fnSigs root) | Nothing => refuse (invokeName op.id) RefMissingLibraryRoot
  let f = sig.graph
  unless (length op.args == length f.params) (refuse f.fnName RefContractArityMismatch)
  args <- traverse (uncurry (checkField ctx f.fnName)) (zip op.args (map fst f.params))
  MkExported op.id sig args <$> replyOf ctx f op.result op.failure

-- Freestanding wasm64 builtins (default-deny for any new BuiltinSym).
-- TODO(@HQ): promote to `esWasmFreestanding : Bool` on `ExtSym` in `UOp.ExtSym`.
wasmBuiltins : List BuiltinSym
wasmBuiltins =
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
checkNodeTy fn t             =
  if any (\(_, k, _) => k == t) wireTable then Right () else refuse fn (RefUnsupportedWireTy t)

checkNode : String -> UOpNode -> Either CompileError ()
checkNode fn n = checkInstr *> checkNodeTy fn n.ty
  where
    checkInstr : Either CompileError ()
    checkInstr = case n.instr of
      InstExtCall (RustCall nm)   => refuse fn (RefNativeRustImport nm)
      InstExtCall (BuiltinCall s) =>
        if elem s wasmBuiltins then Right () else refuse fn (RefUnavailableBuiltin s)
      InstAlloc AllocCaf => refuse fn RefCafLifetime
      InstMemoDelay _ _  => refuse fn RefResidualMemoDelay
      InstMemoForce _    => refuse fn RefResidualMemoForce
      _                  => Right ()

-- Static descriptions are shared by all occurrences of a monomorphic sum.
-- Constructor fields follow the public order. Each carries its actual
-- physical offset and width, so pointer-first packing stays private.
shapeRef : Nat -> String
shapeRef sid = "@__idris_shape_" ++ show sid

shapeKey : WireShape -> String
shapeKey (Primitive tag) = "p" ++ show (wireTag tag)
shapeKey (Named n) = "n" ++ n
shapeKey (Sequence s) = "l" ++ shapeKey s
shapeKey (Optional s) = "m" ++ shapeKey s

variants : List WireDef -> WireShape -> Either CompileError (Nat, List (List WireShape))
variants defs (Named n) = do
  Just d <- pure (find (\d => d.name == n) defs) | Nothing => refuse n RefMissingType
  let kind : Nat = case d.constructors of
                      [(_ :: _)] => 0
                      _ => 3
  pure (kind, d.constructors)
variants _ (Optional s) = Right (1, [[], [s]])
variants _ (Sequence s) = Right (2, [[], [s, Sequence s]])
variants _ s@(Primitive _) = refuse (shapeKey s) RefInconsistentShape

descriptor : String -> Nat -> Nat -> Nat -> String -> String
descriptor ty a b c ref = ty ++ " { i64 " ++ show a ++ ", i64 " ++ show b ++ ", i64 "
                        ++ show c ++ ", ptr " ++ ref ++ " }"

array : String -> String -> List String -> String
array name ty items = name ++ " = private constant [" ++ show (length items) ++ " x "
                   ++ ty ++ "] [" ++ fastJoinBy ", " items ++ "]"

slotSpec : ModCtx s -> String -> CtorLayout -> (Nat, WireShape) -> Either CompileError (String, Field)
slotSpec ctx fn cl (i, shape) = do
  Just slot <- pure (findLogicalField i cl) | _ => refuse fn RefMissingCtorField
  f <- checkField ctx fn shape slot.ty
  let (kind, ref) = case f of
        Empty             => (0, "null")
        Bit               => (1, "null")
        Word _            => (0, "null")
        Real64            => (0, "null")
        Text              => (2, "null")
        Bytes             => (4, "null")
        Composite sid _ _ => (3, shapeRef sid)
  pure (descriptor "%idris_slot" slot.byteOffset slot.byteSize kind ref, f)

ctorSpec : ModCtx s -> SumLayoutInfo -> (CtorLayout, List WireShape) ->
           Either CompileError (String, String, List Field)
ctorSpec ctx si (cl, shapes) = do
  let fn = shapeRef si.sumId ++ "_" ++ show cl.ctorId
  True <- pure (length shapes == length (ctorFields cl)) | False => refuse fn RefCtorArityMismatch
  slots <- traverse (slotSpec ctx fn cl) (zip [0 .. length shapes] shapes)
  -- An atom constructor has no bytes on the wire and no base address.
  let stored = if ctorIsAtom cl then [] else map fst slots
      fields = array fn "%idris_slot" stored
      ctor = "%idris_ctor { i64 " ++ show (ctorTotalBytes cl) ++ ", i64 " ++
             show (length stored) ++ ", ptr " ++ fn ++ " }"
  pure (fields, ctor, map snd slots)

sumSpec : ModCtx s -> List WireDef -> SumLayoutInfo -> WireShape -> Either CompileError (String, List Field)
sumSpec ctx defs si shape = do
  let fn = shapeRef si.sumId
  (kind, ctors) <- variants defs shape
  True <- pure (length ctors == length si.ctors) | False => refuse fn RefCtorCountMismatch
  True <- pure ((kind /= 2 || immediateLimit si.repr > 0) && all (\(idx, cl) => cl.ctorId == idx) (zip [0 .. length ctors] si.ctors))
    | False => refuse fn RefInconsistentShape
  specs <- traverse (ctorSpec ctx si) (zip si.ctors ctors)
  let ds = array (fn ++ "_ctors") "%idris_ctor" (map (fst . snd) specs)
      header = fn ++ " = private constant " ++ descriptor "%idris_shape" kind
                   (immediateLimit si.repr) (length ctors) (fn ++ "_ctors")
  pure (fastUnlines (header :: ds :: map fst specs), concatMap (snd . snd) specs)

-- O(N) descriptor walk via SortedMap deduplication, O(1)-amortized two-list
-- FIFO queue, and erased `SizeAccessible (length avail)` termination.
descriptors : ModCtx s -> List WireDef -> List Field -> Either CompileError (List String)
descriptors ctx defs fs = do
  (seen, queue) <- collect SM.empty [] fs
  go ctx.layouts.sums (sizeAccessible (length ctx.layouts.sums)) seen queue []
  where
    collect : SortedMap Nat String -> List (Nat, WireShape) -> List Field ->
              Either CompileError (SortedMap Nat String, List (Nat, WireShape))
    collect seen back [] = Right (seen, back)
    collect seen back (Composite sid s _ :: rest) = case SM.lookup sid seen of
      Just key => if shapeKey s == key then collect seen back rest else refuse (shapeRef sid) RefInconsistentShape
      Nothing  => collect (SM.insert sid (shapeKey s) seen) ((sid, s) :: back) rest
    collect seen back (_ :: rest) = collect seen back rest

    takeSum : Nat -> (xs : List SumLayoutInfo) ->
              Maybe (Subset (SumLayoutInfo, List SumLayoutInfo) (\p => LT (length (snd p)) (length xs)))
    takeSum _ [] = Nothing
    takeSum sid (si :: rest) =
      if si.sumId == sid
        then Just (Element (si, rest) reflexive)
        else map (\(Element (found, rs) lt) => Element (found, si :: rs) (LTESucc lt)) (takeSum sid rest)

    nextItem : List a -> List a -> Maybe (a, List a, List a)
    nextItem (x :: xs) b = Just (x, xs, b)
    nextItem [] b = case reverse b of
      []      => Nothing
      x :: xs => Just (x, xs, [])

    go : (avail : List SumLayoutInfo) -> (0 acc : SizeAccessible (length avail)) ->
         SortedMap Nat String -> List (Nat, WireShape) -> List (Nat, WireShape) ->
         Either CompileError (List String)
    go avail (Access rec) seen front back = case nextItem front back of
      Nothing => Right []
      Just ((sid, shape), rest, back') => do
        Just (Element (si, avail') lt) <- pure (takeSum sid avail) | Nothing => refuse (shapeRef sid) RefMissingLayout
        (txt, moreFields) <- sumSpec ctx defs si shape
        (seen', back'') <- collect seen back' moreFields
        (txt ::) <$> go avail' (rec (length avail') lt) seen' rest back''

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
    VarPtr     => emitCastInst ctx "ptrtoint" val lI64
    VarTrunc _ => emitCastInst ctx "zext" val lI64
  callWasm ctx RtWasmWriteVariant [mkConst lPtr (shapeRef sid), bits]

fieldLlvmTy : Field -> LlvmTy
fieldLlvmTy Empty                     = lI8
fieldLlvmTy Bit                       = lI1
fieldLlvmTy (Word w)                  = LInt (widthBits w)
fieldLlvmTy Real64                    = lF64
fieldLlvmTy Text                      = lPtr
fieldLlvmTy Bytes                     = lPtr
fieldLlvmTy (Composite _ _ VarPtr)     = lPtr
fieldLlvmTy (Composite _ _ (VarTrunc w)) = LInt w

emitArmReply : EmitCtx s -> LlvmVal -> Arm -> ST s LlvmVal
emitArmReply ctx cell a = case a.slot.byteSize of
  Z   => writeAnswer ctx unitVal a.payload
  S _ => loadInv ctx (fieldLlvmTy a.payload) cell a.slot.byteOffset 1 >>= \v => writeAnswer ctx v a.payload

invokeDecl : Nat -> ExternDecl
invokeDecl idx = MkExternDecl (invokeName idx) (plainAbi lI32) [] "" True CCC

emitInvokeHelper : ModCtx s -> Exported -> ExternDecl -> ST s ()
emitInvokeHelper mod op decl = ignore $ emitHelperFn mod decl.name decl.ret.ty decl.ret.declAttrs decl.params decl.cc OptHot False (\ctx, _ => do
  args <- mapListST (readArgument ctx) op.arguments
  state <- callWasm ctx RtWasmReady []
  valid <- emitICmp ctx "eq" state (ci32 0)
  invBB <- mkBB ctx "invoke"
  badBB <- mkBB ctx "invalid"
  emitCondBr ctx valid invBB badBB
  setInsertPoint ctx badBB
  emitRet ctx state
  setInsertPoint ctx invBB
  res <- emitWorker ctx RetainFrame op.entry args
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
  let entries = map (\op => (op, invokeDecl op.index)) ops
  forEachST entries (\(op, decl) => emitInvokeHelper mod op decl)
  -- Exported `@run(i32 %handle)` dispatcher built through `STFnBuf` + `RtSym`.
  define <- defineFn mod OptHot False []
  let hdr = define (formatFnHeader mod.opts.target.hw LinkExported CCC (plainAbi lI32) "@run"
                                   [(plainAbi lI32, "%handle")]) ""
  ctx <- beginBlocks mod
  opCode <- callWasm ctx RtWasmOperation [mkReg lI32 "%handle"]
  staleBB <- mkBB ctx "stale"
  branches <- mapListST (\(op, decl) => map (\bb => (op, decl, bb)) (mkBB ctx ("call" ++ show op.index))) entries
  emitSwitch ctx opCode staleBB (map (\(op, _, bb) => (ci32 op.index, bb)) branches)
  setInsertPoint ctx staleBB
  emitRet ctx (ci32 2)
  forEachST branches (\(_, decl, bb) => do
    setInsertPoint ctx bb
    emitRuntime ctx (Registered decl) [] >>= emitRet ctx)
  addGlobal mod (fastConcat (hdr :: !(finishBlocks ctx Nothing)))

export
openShard : (kind : ImageKind) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
            (work : Distribution opts image) -> PlanIndex work -> (shard : CguShard) ->
            (0 assigned : Elem shard (codeUnits (partitionPlan work))) ->
            ST s (Either CompileError (ModCtx s, Either FnEmitSig (ST s ())))
openShard kind opts image work idx shard assigned = do
  ctx <- ctxFromPlanIndex kind opts image work idx shard assigned
  pure $ case entryPlan work of
    ProgramRoot root => case shard.role of
      ShardMultiLeaf => Right (ctx, Right (pure ()))
      _ => do
        entry <- mapFst BrokenGraph (imageEntry ProgramImage root (.graph) (factAt ctx.fnSigs root))
        Right (ctx, Left entry)
    WireRoots contract ops defs => case shard.role of
      ShardSingle => do
        traverse_ (\f => checkNodeTy f.fnName f.retTy
                      *> traverse_ (checkNodeTy f.fnName . fst) f.params
                      *> traverse_ (\r => traverse_ (checkNodeTy f.fnName . (.argTy)) r.args) f.regions
                      *> traverse_ (checkNode f.fnName) f.nodes) ctx.uir.fns
        entries <- traverse (signature ctx) ops
        ds <- descriptors ctx defs (concatMap wireFields entries)
        Right (ctx, Right $ do
          let quoted = formatLlvmBytes contract
          ident <- internMd ctx ("!{!\"idris2ts\", !" ++ substr 1 (length quoted) quoted ++ "}")
          addGlobal ctx ("!wasm.custom_sections = !{!" ++ show ident ++ "}")
          emitBoundary ctx entries ds)
      _ => Left WrongUnits
