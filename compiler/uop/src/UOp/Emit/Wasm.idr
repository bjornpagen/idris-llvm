-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Versioned library boundary for freestanding wasm64. Only closed, checked
||| entry signatures reach the wire. All ordinary bodies use the LLVM emitter.
module UOp.Emit.Wasm

import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Contract
import UOp.Emit.Driver
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.Module
import UOp.Emit.LLVM.Types
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Request
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

data Field = Empty | Bit | Word Width | Real64 | Text | Bytes | Composite Nat WireShape LlvmTy

-- The erased Either type is represented by its two one-field constructors.
-- Keep each payload paired with its physical offset through emission.
record Arm where
  constructor MkArm
  slot : FieldSlot
  payload : Field

data Reply = Direct Field | Fallible Arm Arm

||| Closed wasm64 freestanding boundary refusal causes.
public export
data WasmRefusal
  = RefUnsupportedWireTy Ty
  | RefCompositeWireTy
  | RefTypeMismatch Ty Ty
  | RefExpectedSum Ty
  | RefExpectedTaggedEither
  | RefMissingLibraryRoot
  | RefContractArityMismatch
  | RefNativeRustImport String
  | RefUnavailableBuiltin BuiltinSym
  | RefCafLifetime
  | RefResidualMemoDelay
  | RefResidualMemoForce
  | RefResidualMemoValue
  | RefMissingType
  | RefMissingCtorField
  | RefCtorArityMismatch
  | RefMissingLayout
  | RefCtorCountMismatch
  | RefInconsistentShape

public export
Show WasmRefusal where
  show (RefUnsupportedWireTy t)  = "unsupported wire type " ++ show t
  show RefCompositeWireTy        = "composite wire type"
  show (RefTypeMismatch exp got) = "contract expects " ++ show exp ++ ", operation has " ++ show got
  show (RefExpectedSum t)        = "contract expects a sum, operation has " ++ show t
  show RefExpectedTaggedEither   = "expected a tagged Either result"
  show RefMissingLibraryRoot     = "missing library root"
  show RefContractArityMismatch  = "contract arity mismatch"
  show (RefNativeRustImport nm)  = "native Rust import " ++ nm
  show (RefUnavailableBuiltin s) = "unavailable runtime primitive " ++ symName s
  show RefCafLifetime            = "CAF storage requires the native program lifetime"
  show RefResidualMemoDelay      = "memo delay after closure conversion"
  show RefResidualMemoForce      = "memo force after closure conversion"
  show RefResidualMemoValue      = "memo value after closure conversion"
  show RefMissingType            = "missing type"
  show RefMissingCtorField       = "missing constructor field"
  show RefCtorArityMismatch      = "constructor arity mismatch"
  show RefMissingLayout          = "missing layout"
  show RefCtorCountMismatch      = "constructor count mismatch"
  show RefInconsistentShape      = "inconsistent shape"

||| Closed wasm64 emission error sum.
public export
data WasmError
  = ErrWasmContract ContractError
  | ErrWasmRefusal String WasmRefusal
  | ErrWasmExpectedComposite
  | ErrWasmUnknownLayout
  | ErrWasmEmit String

public export
Show WasmError where
  show (ErrWasmContract e) = show e
  show (ErrWasmRefusal fn why) =
    "unsupported (wasm): " ++ show why ++ "\n  where: " ++ fn
    ++ "\n  why: wasm\n  guidance: use a closed data type with freestanding operations"
  show ErrWasmExpectedComposite = "expected a composite shape"
  show ErrWasmUnknownLayout     = "unknown library layout"
  show (ErrWasmEmit msg)        = msg

refuse : String -> WasmRefusal -> Either WasmError a
refuse fn why = Left (ErrWasmRefusal fn why)

field : String -> Ty -> Either WasmError Field
field _ TUnit = Right Empty
field _ TBool = Right Bit
field _ (TInt w _) = Right (Word w)
field _ TF64 = Right Real64
field _ TStr = Right Text
field _ TBuffer = Right Bytes
field fn t = refuse fn (RefUnsupportedWireTy t)

payloadTy : String -> WireTag -> Either WasmError Ty
payloadTy _ WUnit = Right TUnit
payloadTy _ WBool = Right TBool
payloadTy _ WInt = Right (TInt W64 Signed)
payloadTy _ WInt8 = Right (TInt W8 Signed)
payloadTy _ WInt16 = Right (TInt W16 Signed)
payloadTy _ WInt32 = Right (TInt W32 Signed)
payloadTy _ WInt64 = Right (TInt W64 Signed)
payloadTy _ WBits8 = Right (TInt W8 Unsigned)
payloadTy _ WBits16 = Right (TInt W16 Unsigned)
payloadTy _ WBits32 = Right (TInt W32 Unsigned)
payloadTy _ WBits64 = Right (TInt W64 Unsigned)
payloadTy _ WDouble = Right TF64
payloadTy _ WString = Right TStr
payloadTy _ WBytes = Right TBuffer
payloadTy fn _ = refuse fn RefCompositeWireTy

-- A library and its compiled bodies cross the filesystem together.
-- Requiring the complete envelope keeps unrelated program inputs out.
export
decodeLibrary : HwTarget -> List Bits8 -> Either RequestError (List Bits8, String, UIRModule)
decodeLibrary hw bs = do
  afterMagic <- either (Left . ErrRequestWire) Right (readWirePrefix ContainerLibrary libraryMagic bs)
  (n, body) <- either (Left . ErrLibraryContract) Right (extent afterMagic)
  let (contract, code) = splitAt n body
  if length contract /= n
    then Left (ErrLibraryContract (ErrTruncatedContract n (length contract)))
    else if not (isPrefixOf releaseHeader contract)
      then Left (ErrLibraryContract ErrExpectedRelease)
      else do
        (source, m) <- decodeRequest hw code
        pure (contract, source, m)

checkField : LayoutTable -> String -> WireShape -> Ty -> Either WasmError Field
checkField _ fn (Primitive tag) ty = do
  expected <- payloadTy fn tag
  if ty == expected then field fn ty
     else refuse fn (RefTypeMismatch expected ty)
checkField tbl _ shape (TSum sid) = Right (Composite sid shape (llvmTy tbl (TSum sid)))
checkField _ fn _ ty = refuse fn (RefExpectedSum ty)

replyOf : LayoutTable -> FnGraph -> WireShape -> Maybe WireShape -> Either WasmError Reply
replyOf tbl entry ok Nothing = Direct <$> checkField tbl entry.fnName ok entry.retTy
replyOf tbl entry ok (Just err) = do
  TSum sid <- pure entry.retTy | _ => refuse entry.fnName RefExpectedTaggedEither
  Just si <- pure (findSum sid tbl) | Nothing => refuse entry.fnName RefExpectedTaggedEither
  SLTagged <- pure si.repr | _ => refuse entry.fnName RefExpectedTaggedEither
  [l, r] <- pure si.ctors | _ => refuse entry.fnName RefExpectedTaggedEither
  [failure] <- pure (ctorFields l) | _ => refuse entry.fnName RefExpectedTaggedEither
  [success] <- pure (ctorFields r) | _ => refuse entry.fnName RefExpectedTaggedEither
  left <- checkField tbl entry.fnName err failure.ty
  right <- checkField tbl entry.fnName ok success.ty
  pure (Fallible (MkArm failure left) (MkArm success right))

record Exported where
  constructor MkExported
  index : Nat
  entry : FnEmitSig
  arguments : List Field
  reply : Reply

roots : Exported -> List Field
roots e = e.arguments ++ case e.reply of
  Direct f => [f]
  Fallible l r => [l.payload, r.payload]

signature : ModCtx s -> WireOp -> Either WasmError Exported
signature ctx op = do
  let name = if op.id == 0 then ctx.uir.entryName else libraryRoot op.id
  Just sig <- pure (smLookup name ctx.fnSigByName)
    | Nothing => refuse name RefMissingLibraryRoot
  let params = sig.graph.params
  True <- pure (length op.args == length params) | False => refuse name RefContractArityMismatch
  args <- traverse (uncurry (checkField ctx.layouts name)) (zip op.args (map fst params))
  result <- replyOf ctx.layouts sig.graph op.result op.failure
  pure (MkExported op.id sig args result)

-- Target-specific runtime dependencies have to be known before linking.
-- Heap cells, internal algebraic data and the frame stack all live in
-- linear memory. External primitives need an explicit freestanding ABI.
checkNode : String -> UOpNode -> Either WasmError ()
checkNode fn n = case n.instr of
  InstExtCall (RustCall nm) => refuse fn (RefNativeRustImport nm)
  InstExtCall (BuiltinCall s) =>
    if elem s [SymStrLength, SymStrBytesLength, SymStrHead, SymStrTail,
               SymStrIndex, SymStrReverse, SymStrSubstr, SymStrCmp,
               SymStrScalarAt, SymStrDropBytes, SymStrScalarBytes, SymStrConcat,
               SymStrToInt, SymStrToDouble, SymStrFreeze, SymStrPutS,
               SymStrPutC, SymStrPutI, SymStrPutU, SymStrPutD, SymStrPutB,
               SymBigFromIntU, SymBigFromIntS, SymNatFromBig, SymBigCmp, SymBigAdd,
               SymBigPred, SymBigToInt, SymBigSub, SymBigMul,
               SymBigDiv, SymBigMod, SymBigNeg, SymBigAnd, SymBigOr,
               SymBigXor, SymBigShl, SymBigShr, SymBigFromDouble,
               SymBigToDouble, SymBigFromStr, SymSmallWord, SymToInt,
               SymIoBufferCopy, SymIoBufferSetString, SymIoBufferGetString]
       then Right () else refuse fn (RefUnavailableBuiltin s)
  InstAlloc AllocCaf => refuse fn RefCafLifetime
  InstMemoDelay _ _ => refuse fn RefResidualMemoDelay
  InstMemoForce _ => refuse fn RefResidualMemoForce
  InstFrameOp _ _ => Right ()
  _ => case n.ty of
    TChar => Right ()
    TBig => Right ()
    TIOArray _ => Right ()
    TIORef _ => Right ()
    TArray _ _ => Right ()
    TLArray _ _ => Right ()
    TMemo _ => refuse fn RefResidualMemoValue
    TSum _ => Right ()
    TBuilder => Right ()
    TReuseTok => Right ()
    THolePtr _ => Right ()
    t => ignore (field fn t)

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

variants : List WireDef -> WireShape -> Either WasmError (Nat, List (List WireShape))
variants defs (Named n) = do
  Just d <- pure (find (\d => d.name == n) defs) | Nothing => refuse n RefMissingType
  let kind : Nat = case d.constructors of
                      [(_ :: _)] => 0
                      _ => 3
  pure (kind, d.constructors)
variants _ (Optional s) = Right (1, [[], [s]])
variants _ (Sequence s) = Right (2, [[], [s, Sequence s]])
variants _ _ = Left ErrWasmExpectedComposite

descriptor : String -> Nat -> Nat -> Nat -> String -> String
descriptor ty a b c ref = ty ++ " { i64 " ++ show a ++ ", i64 " ++ show b ++ ", i64 "
                        ++ show c ++ ", ptr " ++ ref ++ " }"

array : String -> String -> List String -> String
array name ty items = name ++ " = private constant [" ++ show (length items) ++ " x "
                   ++ ty ++ "] [" ++ fastJoinBy ", " items ++ "]"

slotSpec : LayoutTable -> String -> CtorLayout -> (Nat, WireShape) -> Either WasmError (String, Field)
slotSpec tbl fn cl (i, shape) = do
  Just slot <- pure (findLogicalField i cl) | _ => refuse fn RefMissingCtorField
  f <- checkField tbl fn shape slot.ty
  let (kind, ref) = case f of
        Bit => (1, "null")
        Text => (2, "null")
        Bytes => (4, "null")
        Composite sid _ _ => (3, shapeRef sid)
        _ => (0, "null")
  pure (descriptor "%idris_slot" slot.byteOffset slot.byteSize kind ref, f)

ctorSpec : LayoutTable -> SumLayoutInfo -> (CtorLayout, List WireShape) ->
           Either WasmError (String, String, List Field)
ctorSpec tbl si (cl, shapes) = do
  let fn = shapeRef si.sumId ++ "_" ++ show cl.ctorId
  True <- pure (length shapes == length (ctorFields cl)) | False => refuse fn RefCtorArityMismatch
  slots <- traverse (slotSpec tbl fn cl) (zip [0 .. length shapes] shapes)
  -- A product of Units has no bytes on the wire and no base address.
  let stored = case cl.repr of
        CRAtomZero _ => []
        _ => map fst slots
      fields = array fn "%idris_slot" stored
      ctor = "%idris_ctor { i64 " ++ show (ctorTotalBytes cl) ++ ", i64 " ++
             show (length stored) ++ ", ptr " ++ fn ++ " }"
  pure (fields, ctor, map snd slots)

sumSpec : LayoutTable -> List WireDef -> Nat -> WireShape -> Either WasmError (String, List Field)
sumSpec tbl defs sid shape = do
  let fn = shapeRef sid
  Just si <- pure (findSum sid tbl) | Nothing => refuse fn RefMissingLayout
  (kind, ctors) <- variants defs shape
  True <- pure (length ctors == length si.ctors) | False => refuse fn RefCtorCountMismatch
  specs <- traverse (ctorSpec tbl si) (zip si.ctors ctors)
  let ds = array (fn ++ "_ctors") "%idris_ctor" (map (fst . snd) specs)
      header = fn ++ " = private constant " ++ descriptor "%idris_shape" kind
                   (immediateLimit si.repr) (length ctors) (fn ++ "_ctors")
  pure (fastUnlines (header :: ds :: map fst specs), concatMap (snd . snd) specs)

-- Each round visits at least one previously unseen layout. Recursive
-- fields reference their descriptor directly and never expand the graph.
descriptors : LayoutTable -> List WireDef -> List Field -> Either WasmError (List String)
descriptors tbl defs fs = do
  (seen, queue) <- collect [] fs
  go (length tbl.sums) seen queue
  where
    collect : List (Nat, String) -> List Field ->
              Either WasmError (List (Nat, String), List (Nat, WireShape))
    collect seen [] = Right (seen, [])
    collect seen (Composite sid s _ :: rest) = case lookup sid seen of
      Just key => if shapeKey s == key then collect seen rest else refuse (shapeRef sid) RefInconsistentShape
      Nothing => do
        (more, queue) <- collect ((sid, shapeKey s) :: seen) rest
        pure (more, (sid, s) :: queue)
    collect seen (_ :: rest) = collect seen rest

    go : Nat -> List (Nat, String) -> List (Nat, WireShape) -> Either WasmError (List String)
    go _ _ [] = Right []
    go Z _ _ = Left ErrWasmUnknownLayout
    go (S n) seen queue = do
      specs <- traverse (uncurry (sumSpec tbl defs)) queue
      (more, next) <- collect seen (concatMap snd specs)
      tail <- go n more next
      pure (map fst specs ++ tail)

fieldTy : Field -> String
fieldTy Empty = "i8"
fieldTy Bit = "i1"
fieldTy (Word w) = "i" ++ show (widthBits w)
fieldTy Real64 = "double"
fieldTy Text = "ptr"
fieldTy Bytes = "ptr"
fieldTy (Composite _ _ ty) = showLlvmTy ty

argument : Nat -> Field -> (List String, String)
argument i ty =
  let v = "%a" ++ show i
      readWord = \dest, bits => dest ++ " = call i64 @idris_wasm_word(i32 " ++ show (the Nat bits) ++ ")"
      narrow = \w => [readWord (v ++ ".raw") w, v ++ " = trunc i64 " ++ v ++ ".raw to " ++ fieldTy ty]
      lines = case ty of
        Empty => []
        Bit => narrow 1
        Word W64 => [readWord v 64]
        Word w => narrow (widthBits w)
        Real64 => [readWord (v ++ ".raw") 64, v ++ " = bitcast i64 " ++ v ++ ".raw to double"]
        Text => [v ++ " = call ptr @idris_wasm_text()"]
        Bytes => [v ++ " = call ptr @idris_wasm_buffer()"]
        Composite sid _ lt =>
          let op = if lt == LPtr then "inttoptr" else "trunc"
          in [ v ++ ".raw = call i64 @idris_wasm_read_variant(ptr " ++ shapeRef sid ++ ")"
             , v ++ " = " ++ op ++ " i64 " ++ v ++ ".raw to " ++ fieldTy ty ]
  in (lines, case ty of Empty => "i8 0"; _ => fieldTy ty ++ " " ++ v)

answer : String -> String -> Field -> List String
answer name value ty =
  let status = name ++ ".status"
      bits = name ++ ".bits"
      reply = \v, n => status ++ " = call i32 @idris_wasm_reply(i64 " ++ v ++ ", i32 " ++ show (the Nat n) ++ ")"
      widen = \n => [bits ++ " = zext " ++ fieldTy ty ++ " " ++ value ++ " to i64", reply bits n]
  in case ty of
       Empty => [reply "0" 0]
       Bit => widen 1
       Word W64 => [reply value 8]
       Word w => widen (widthBits w `div` 8)
       Real64 => [bits ++ " = bitcast double " ++ value ++ " to i64", reply bits 8]
       Text => [status ++ " = call i32 @idris_wasm_reply_text(ptr " ++ value ++ ")"]
       Bytes => [status ++ " = call i32 @idris_wasm_reply_buffer(ptr " ++ value ++ ")"]
       Composite sid _ lt =>
         let op = if lt == LPtr then "ptrtoint" else "zext"
         in [ bits ++ " = " ++ op ++ " " ++ fieldTy ty ++ " " ++ value ++ " to i64"
            , status ++ " = call i32 @idris_wasm_write_variant(ptr " ++ shapeRef sid ++ ", i64 " ++ bits ++ ")" ]

arm : String -> Arm -> List String
arm name a =
  let x = "%" ++ name
  in (name ++ ".arm:") :: (case a.slot.byteSize of
       Z => answer x "0" a.payload
       S _ => [ x ++ ".field = getelementptr i8, ptr %value, i32 " ++ show a.slot.byteOffset
              , x ++ " = load " ++ fieldTy a.payload ++ ", ptr " ++ x ++ ".field, align 1, !invariant.group !0"
              ] ++ answer x x a.payload)

respond : String -> String -> Reply -> List String
respond cc call (Direct ty) =
  ("%value = call " ++ cc ++ fieldTy ty ++ call) :: answer "%value" "%value" ty ++ ["ret i32 %value.status"]
respond cc call (Fallible l r) =
  [ "%value = call " ++ cc ++ "ptr" ++ call
  , "%tag.ptr = getelementptr i8, ptr %value, i32 4"
  , "%tag = load i32, ptr %tag.ptr, align 4, !invariant.group !0"
  , "%refused = icmp eq i32 %tag, 0"
  , "br i1 %refused, label %left.arm, label %right.arm"
  ] ++ arm "left" l ++
  [ "%posted = icmp eq i32 %left.status, 0"
  , "%code = select i1 %posted, i32 1, i32 %left.status"
  , "ret i32 %code"
  ] ++ arm "right" r ++ ["ret i32 %right.status"]

-- No callback from the runtime. This trampoline decodes once and only
-- enters the operation after all fields and the final extent are valid.
invoke : ModCtx s -> String -> Exported -> String
invoke ctx headerEnd op =
  let (reads, operands) = unzip (zipWith argument [0 .. length op.arguments] op.arguments)
      cc = targetCC ctx.opts op.entry.cc
  in fastUnlines $
    ["define internal i32 @__idris_invoke_" ++ show op.index ++ "()" ++ headerEnd] ++ concat reads ++
    [ "%state = call i32 @idris_wasm_ready()"
    , "%valid = icmp eq i32 %state, 0"
    , "br i1 %valid, label %invoke, label %invalid"
    , "invalid:", "ret i32 %state", "invoke:"
    ] ++ respond cc (" " ++ op.entry.globalRef ++ "(" ++ fastJoinBy ", " operands ++ ")") op.reply ++ ["}"]

boundary : ModCtx s -> Maybe Nat -> List Exported -> List String -> String
boundary ctx attrs ops ds =
  let ids = map (show . (.index)) ops
      headerEnd = maybe "" (\g => " #" ++ show g) attrs ++ " {"
  in fastUnlines $
    [ "%idris_slot = type { i64, i64, i64, ptr }"
    , "%idris_ctor = type { i64, i64, ptr }"
    , "%idris_shape = type { i64, i64, i64, ptr }"
    , "@idris_wasm_count = constant i32 " ++ show (length ops)
    , "declare i32 @idris_wasm_operation(i32)"
    , "declare i64 @idris_wasm_word(i32)"
    , "declare ptr @idris_wasm_text()"
    , "declare ptr @idris_wasm_buffer()"
    , "declare i64 @idris_wasm_read_variant(ptr)"
    , "declare i32 @idris_wasm_write_variant(ptr, i64)"
    , "declare i32 @idris_wasm_ready()"
    , "declare i32 @idris_wasm_reply(i64, i32)"
    , "declare i32 @idris_wasm_reply_text(ptr)"
    , "declare i32 @idris_wasm_reply_buffer(ptr)"
    ] ++ ds ++ map (invoke ctx headerEnd) ops ++
    [ "define i32 @run(i32 %handle)" ++ headerEnd
    , "%op = call i32 @idris_wasm_operation(i32 %handle)"
    , "switch i32 %op, label %stale ["
    ] ++ map (\i => "i32 " ++ i ++ ", label %call" ++ i) ids ++
    ["]", "stale:", "ret i32 2"] ++ concatMap branch ids ++ ["}"]
  where
    branch : String -> List String
    branch i = ["call" ++ i ++ ":", "%r" ++ i ++ " = call i32 @__idris_invoke_" ++ i ++ "()", "ret i32 %r" ++ i]

export
emitWasmChecked : UIRModule -> LayoutTable -> LlvmEmitOptions -> List Bits8 -> Either WasmError String
emitWasmChecked m layouts opts contract = do
  (ops, defs) <- either (Left . ErrWasmContract) Right (decodeRelease contract)
  () <- traverse_ (\f => traverse_ (checkNode f.fnName) f.nodes) m.fns
  runST (\s => do
      ctx <- newModCtx {s} m layouts opts
      Right entries <- pure (traverse (signature ctx) ops) | Left e => pure (Left e)
      Right ds <- pure (descriptors layouts defs (concatMap roots entries)) | Left e => pure (Left e)
      emitAllST ctx
      Nothing <- readSTRef ctx.errRef | Just err => pure (Left (ErrWasmEmit err))
      -- Reuse the byte constant encoder, dropping its leading array marker.
      let quoted = formatLlvmBytes contract
      ident <- internMd ctx ("!{!\"idris2ts\", !" ++ substr 1 (length quoted) quoted ++ "}")
      addGlobal ctx ("!wasm.custom_sections = !{!" ++ show ident ++ "}")
      attrs <- internAttrGroup ctx (targetFnAttrs opts False False)
      addGlobal ctx (boundary ctx attrs entries ds)
      Right <$> renderModuleST ctx)

export
emitWasm : UIRModule -> LayoutTable -> LlvmEmitOptions -> List Bits8 -> Either String String
emitWasm m layouts opts contract = either (Left . show) Right (emitWasmChecked m layouts opts contract)
