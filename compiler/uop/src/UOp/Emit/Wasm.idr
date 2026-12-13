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
import UOp.Emit.Analysis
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
  offset : Nat
  payload : Field

data Reply = Direct Field | Fallible Arm Arm

refuse : String -> String -> Either String a
refuse fn what = Left ("unsupported (wasm): " ++ what ++ "\n  where: " ++ fn
  ++ "\n  why: wasm\n  guidance: use a closed data type with freestanding operations")

field : String -> Ty -> Either String Field
field fn TUnit = Right Empty
field fn TBool = Right Bit
field fn (TInt w _) = Right (Word w)
field fn TF64 = Right Real64
field fn TStr = Right Text
field fn t = refuse fn ("unsupported wire type " ++ show t)

payloadTy : String -> WireTag -> Either String Ty
payloadTy fn WUnit = Right TUnit
payloadTy fn WBool = Right TBool
payloadTy fn WInt = Right (TInt W64 Signed)
payloadTy fn WInt8 = Right (TInt W8 Signed)
payloadTy fn WInt16 = Right (TInt W16 Signed)
payloadTy fn WInt32 = Right (TInt W32 Signed)
payloadTy fn WInt64 = Right (TInt W64 Signed)
payloadTy fn WBits8 = Right (TInt W8 Unsigned)
payloadTy fn WBits16 = Right (TInt W16 Unsigned)
payloadTy fn WBits32 = Right (TInt W32 Unsigned)
payloadTy fn WBits64 = Right (TInt W64 Unsigned)
payloadTy fn WDouble = Right TF64
payloadTy fn WString = Right TStr
payloadTy fn _ = refuse fn "composite wire type"

-- A library and its compiled bodies cross the filesystem together.
-- Requiring the complete envelope keeps unrelated program inputs out.
export
decodeLibrary : HwTarget -> List Bits8 -> Either String (List Bits8, String, UIRModule)
decodeLibrary hw bs = do
  True <- pure (isPrefixOf libraryMagic bs)
    | False => Left "wasm64 requires a UIRL library built with --library"
  (n, body) <- extent (drop (length libraryMagic) bs)
  let (contract, code) = splitAt n body
  True <- pure (length contract == n && isPrefixOf releaseHeader contract)
    | False => Left "invalid or truncated IDRC release contract"
  (source, m) <- decodeRequest hw code
  pure (contract, source, m)

checkField : LayoutTable -> String -> WireShape -> Ty -> Either String Field
checkField tbl fn (Primitive WBytes) (TSum sid) = do
  let mismatch = "expected a Data.Buffer.Buffer cell"
  Just si <- pure (findSum sid tbl) | Nothing => refuse fn mismatch
  SLSingle <- pure si.repr | _ => refuse fn mismatch
  [ctor] <- pure si.ctors | _ => refuse fn mismatch
  [raw, size] <- pure (ctorFields ctor) | _ => refuse fn mismatch
  if ctorTotalBytes ctor == 24 && raw.logicalIdx == 0 && raw.ty == TBuffer && raw.byteOffset == 8 &&
       size.logicalIdx == 1 && size.ty == TInt W64 Signed && size.byteOffset == 16
    then Right Bytes else refuse fn mismatch
checkField tbl fn (Primitive tag) ty = do
  expected <- payloadTy fn tag
  if ty == expected then field fn ty
     else refuse fn ("contract expects " ++ show expected ++ ", operation has " ++ show ty)
checkField tbl fn shape (TSum sid) = Right (Composite sid shape (llvmTy tbl (TSum sid)))
checkField tbl fn _ ty = refuse fn ("contract expects a sum, operation has " ++ show ty)

replyOf : LayoutTable -> FnGraph -> WireShape -> Maybe WireShape -> Either String Reply
replyOf tbl entry ok Nothing = Direct <$> checkField tbl entry.fnName ok entry.retTy
replyOf tbl entry ok (Just err) = do
  let mismatch = "expected a tagged Either result"
  TSum sid <- pure entry.retTy | _ => refuse entry.fnName mismatch
  Just si <- pure (findSum sid tbl) | Nothing => refuse entry.fnName mismatch
  SLTagged _ <- pure si.repr | _ => refuse entry.fnName mismatch
  [l, r] <- pure si.ctors | _ => refuse entry.fnName mismatch
  [failure] <- pure (ctorFields l) | _ => refuse entry.fnName mismatch
  [success] <- pure (ctorFields r) | _ => refuse entry.fnName mismatch
  left <- checkField tbl entry.fnName err failure.ty
  right <- checkField tbl entry.fnName ok success.ty
  pure (Fallible (MkArm failure.byteOffset left) (MkArm success.byteOffset right))

record Exported where
  constructor MkExported
  index : Nat
  name : String
  arguments : List Field
  reply : Reply

roots : Exported -> List Field
roots e = e.arguments ++ case e.reply of
  Direct f => [f]
  Fallible l r => [l.payload, r.payload]

signature : LayoutTable -> UIRModule -> WireOp -> Either String Exported
signature tbl m op = do
  let name = if op.id == 0 then m.entryName else libraryRoot op.id
  Just entry <- pure (find (\f => f.fnName == name) m.fns)
    | Nothing => refuse name "missing library root"
  True <- pure (length op.args == length entry.params) | False => refuse name "contract arity mismatch"
  args <- traverse (uncurry (checkField tbl name)) (zip op.args (map fst entry.params))
  result <- replyOf tbl entry op.result op.failure
  pure (MkExported op.id name args result)

-- Target-specific runtime dependencies have to be known before linking.
-- Heap cells, internal algebraic data and the frame stack all live in
-- linear memory. External primitives need an explicit freestanding ABI.
checkNode : String -> UOpNode -> Either String ()
checkNode fn n = case n.instr of
  InstExtCall sid nm =>
    case resolveBuiltinSym sid nm of
      Just s => if elem s [SymStrLength, SymStrBytesLength, SymStrHead, SymStrTail,
                           SymStrIndex, SymStrReverse, SymStrSubstr, SymStrCmp,
                           SymStrScalarAt, SymStrDropBytes, SymStrScalarBytes, SymStrConcat,
                           SymStrToInt, SymStrToDouble, SymStrFreeze, SymStrPutS,
                           SymStrPutC, SymStrPutI, SymStrPutU, SymStrPutD, SymStrPutB,
                           SymBigFromIntU, SymBigFromIntS, SymNatFromBig, SymBigCmp, SymBigAdd,
                           SymBigPred, SymBigToInt, SymBigSub, SymBigMul,
                           SymBigDiv, SymBigMod, SymBigNeg, SymBigAnd, SymBigOr,
                           SymBigXor, SymBigShl, SymBigShr, SymBigFromDouble,
                           SymBigToDouble, SymBigFromStr, SymSmallWord, SymToInt,
                           SymArenaOpen, SymArenaClose, SymMemrefCopy, SymIoArrayLen,
                           SymIoBufferCopy, SymIoBufferSetString, SymIoBufferGetString]
                   then Right () else refuse fn ("unavailable runtime primitive " ++ symName s)
      Nothing => refuse fn ("unknown runtime primitive " ++ nm)
  InstFrameOp _ _ => Right ()
  InstWait _ _ => refuse fn "waiting in a synchronous operation"
  _ => case n.ty of
    TChar => Right ()
    TBig => Right ()
    TBuffer => Right ()
    TIOArray _ => Right ()
    TIORef _ => Right ()
    TArray _ _ => Right ()
    TLArray _ _ => Right ()
    TMemo _ => Right ()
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

variants : List WireDef -> WireShape -> Either String (Nat, List (List WireShape))
variants defs (Named n) = do
  Just d <- pure (find (\d => d.name == n) defs) | Nothing => refuse n "missing type"
  let kind : Nat = case d.constructors of
                      [(_ :: _)] => 0
                      _ => 3
  pure (kind, d.constructors)
variants _ (Optional s) = Right (1, [[], [s]])
variants _ (Sequence s) = Right (2, [[], [s, Sequence s]])
variants _ _ = Left "expected a composite shape"

niches : SumRepr -> Nat
niches SLZeroWord = 1
niches (SLPureEnum n) = n
niches (SLPtrNiche _ _ n) = n
niches _ = 0

descriptor : String -> Nat -> Nat -> Nat -> String -> String
descriptor ty a b c ref = ty ++ " { i64 " ++ show a ++ ", i64 " ++ show b ++ ", i64 "
                        ++ show c ++ ", ptr " ++ ref ++ " }"

array : String -> String -> List String -> String
array name ty items = name ++ " = private constant [" ++ show (length items) ++ " x "
                   ++ ty ++ "] [" ++ fastJoinBy ", " items ++ "]"

slotSpec : LayoutTable -> String -> CtorLayout -> (Nat, WireShape) -> Either String (String, Field)
slotSpec tbl fn cl (i, shape) = do
  Just slot <- pure (findLogicalField i cl) | _ => refuse fn "missing constructor field"
  f <- checkField tbl fn shape slot.ty
  let (kind, ref) = case f of
        Bit => (1, "null")
        Text => (2, "null")
        Bytes => (4, "null")
        Composite sid _ _ => (3, shapeRef sid)
        _ => (0, "null")
  pure (descriptor "%idris_slot" slot.byteOffset slot.byteSize kind ref, f)

ctorSpec : LayoutTable -> SumLayoutInfo -> (CtorLayout, List WireShape) ->
           Either String (String, String, List Field)
ctorSpec tbl si (cl, shapes) = do
  let fn = shapeRef si.sumId ++ "_" ++ show cl.ctorId
  True <- pure (length shapes == length (ctorFields cl)) | False => refuse fn "constructor arity mismatch"
  slots <- traverse (slotSpec tbl fn cl) (zip [0 .. length shapes] shapes)
  let atom = fromMaybe 0 (nicheValueForAtom si cl.ctorId)
      fields = array fn "%idris_slot" (map fst slots)
      ctor = descriptor "%idris_ctor" (ctorTotalBytes cl) atom (length shapes) fn
  pure (fields, ctor, map snd slots)

sumSpec : LayoutTable -> List WireDef -> Nat -> WireShape -> Either String (String, List Field)
sumSpec tbl defs sid shape = do
  let fn = shapeRef sid
  Just si <- pure (findSum sid tbl) | Nothing => refuse fn "missing layout"
  (kind, ctors) <- variants defs shape
  True <- pure (length ctors == length si.ctors) | False => refuse fn "constructor count mismatch"
  specs <- traverse (ctorSpec tbl si) (zip si.ctors ctors)
  let ds = array (fn ++ "_ctors") "%idris_ctor" (map (fst . snd) specs)
      header = fn ++ " = private constant " ++ descriptor "%idris_shape" kind
                   (niches si.repr) (length ctors) (fn ++ "_ctors")
  pure (fastUnlines (header :: ds :: map fst specs), concatMap (snd . snd) specs)

-- Each round visits at least one previously unseen layout. Recursive
-- fields reference their descriptor directly and never expand the graph.
descriptors : LayoutTable -> List WireDef -> List Field -> Either String (List String)
descriptors tbl defs fs = do
  (seen, queue) <- collect [] fs
  go (length tbl.sums) seen queue
  where
    collect : List (Nat, String) -> List Field ->
              Either String (List (Nat, String), List (Nat, WireShape))
    collect seen [] = Right (seen, [])
    collect seen (Composite sid s _ :: rest) = case lookup sid seen of
      Just key => if shapeKey s == key then collect seen rest else refuse (shapeRef sid) "inconsistent shape"
      Nothing => do
        (more, queue) <- collect ((sid, shapeKey s) :: seen) rest
        pure (more, (sid, s) :: queue)
    collect seen (_ :: rest) = collect seen rest

    go : Nat -> List (Nat, String) -> List (Nat, WireShape) -> Either String (List String)
    go _ _ [] = Right []
    go Z _ _ = Left "unknown library layout"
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
          in [ v ++ ".raw = call i64 @idris_wasm_read_sum(ptr " ++ shapeRef sid ++ ")"
             , v ++ " = " ++ op ++ " i64 " ++ v ++ ".raw to " ++ fieldTy ty ]
  in (lines, case ty of Empty => "i8 0"; _ => fieldTy ty ++ " " ++ v)

answer : String -> Field -> List String
answer value ty =
  let status = value ++ ".status"
      bits = value ++ ".bits"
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
            , status ++ " = call i32 @idris_wasm_write_sum(ptr " ++ shapeRef sid ++ ", i64 " ++ bits ++ ")" ]

arm : String -> Arm -> List String
arm name (MkArm _ Empty) = (name ++ ".arm:") :: answer ("%" ++ name) Empty
arm name a =
  let x = "%" ++ name
  in [ name ++ ".arm:"
     , x ++ ".field = getelementptr i8, ptr %value, i32 " ++ show a.offset
     , x ++ " = load " ++ fieldTy a.payload ++ ", ptr " ++ x ++ ".field, align 1, !invariant.group !0"
     ] ++ answer x a.payload

respond : String -> String -> Reply -> List String
respond cc call (Direct ty) =
  ("%value = call " ++ cc ++ fieldTy ty ++ call) :: answer "%value" ty ++ ["ret i32 %value.status"]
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
invoke : ModCtx s -> Exported -> String
invoke ctx op =
  let (reads, operands) = unzip (zipWith argument [0 .. length op.arguments] op.arguments)
      cc = targetCC ctx.opts (maybe CCC (.cc) (smLookup op.name ctx.fnSigByName))
  in fastUnlines $
    ["define internal i32 @__idris_invoke_" ++ show op.index ++ "() {"] ++ concat reads ++
    [ "%state = call i32 @idris_wasm_ready()"
    , "%valid = icmp eq i32 %state, 0"
    , "br i1 %valid, label %invoke, label %invalid"
    , "invalid:", "ret i32 %state", "invoke:"
    ] ++ respond cc (" " ++ llvmGlobalRef op.name ++ "(" ++ fastJoinBy ", " operands ++ ")") op.reply ++ ["}"]

boundary : ModCtx s -> List Exported -> List String -> String
boundary ctx ops ds =
  let ids = map (show . (.index)) ops
  in fastUnlines $
    [ "%idris_slot = type { i64, i64, i64, ptr }"
    , "%idris_ctor = type { i64, i64, i64, ptr }"
    , "%idris_shape = type { i64, i64, i64, ptr }"
    , "@idris_wasm_count = constant i32 " ++ show (length ops)
    , "declare i32 @idris_wasm_operation(i32)"
    , "declare i64 @idris_wasm_word(i32)"
    , "declare ptr @idris_wasm_text()"
    , "declare ptr @idris_wasm_buffer()"
    , "declare i64 @idris_wasm_read_sum(ptr)"
    , "declare i32 @idris_wasm_write_sum(ptr, i64)"
    , "declare i32 @idris_wasm_ready()"
    , "declare i32 @idris_wasm_reply(i64, i32)"
    , "declare i32 @idris_wasm_reply_text(ptr)"
    , "declare i32 @idris_wasm_reply_buffer(ptr)"
    ] ++ ds ++ map (invoke ctx) ops ++
    [ "define i32 @run(i32 %handle) {"
    , "%op = call i32 @idris_wasm_operation(i32 %handle)"
    , "switch i32 %op, label %stale ["
    ] ++ map (\i => "i32 " ++ i ++ ", label %call" ++ i) ids ++
    ["]", "stale:", "ret i32 2"] ++ concatMap branch ids ++ ["}"]
  where
    branch : String -> List String
    branch i = ["call" ++ i ++ ":", "%r" ++ i ++ " = call i32 @__idris_invoke_" ++ i ++ "()", "ret i32 %r" ++ i]

export
emitWasm : UIRModule -> LayoutTable -> LlvmEmitOptions -> List Bits8 -> Either String String
emitWasm m layouts opts contract = do
  (ops, defs) <- decodeRelease contract
  entries <- traverse (signature layouts m) ops
  ds <- descriptors layouts defs (concatMap roots entries)
  () <- traverse_ (\f => traverse_ (checkNode f.fnName) f.nodes) m.fns
  runST (\s => do
      ctx <- newModCtx {s} m layouts opts
      emitAllST ctx
      Nothing <- readSTRef ctx.errRef | Just err => pure (Left err)
      -- Reuse the byte constant encoder, dropping its leading array marker.
      let quoted = formatLlvmBytes contract
      ident <- internMd ctx ("!{!\"idris2ts\", !" ++ substr 1 (length quoted) quoted ++ "}")
      addGlobal ctx ("!wasm.custom_sections = !{!" ++ show ident ++ "}")
      addGlobal ctx (boundary ctx entries ds)
      Right <$> renderModuleST ctx)
