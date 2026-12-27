-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Versioned library boundary for freestanding wasm64. Only closed, checked
||| entry signatures reach the wire. All ordinary bodies use the LLVM emitter.
module UOp.Emit.Wasm

import Array
import Control.WellFounded
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Data.SortedMap as SM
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
import UOp.Proofs.Emit.Delivery
import UOp.Proofs.Emit.LLVM.Shard
import UOp.Proofs.Emit.Wasm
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

wirePrim : WireTag -> Maybe (Ty, Field)
wirePrim WUnit   = Just (TUnit, Empty)
wirePrim WBool   = Just (TBool, Bit)
wirePrim WInt    = Just (TInt W64 Signed, Word W64)
wirePrim WInt8   = Just (TInt W8 Signed, Word W8)
wirePrim WInt16  = Just (TInt W16 Signed, Word W16)
wirePrim WInt32  = Just (TInt W32 Signed, Word W32)
wirePrim WInt64  = Just (TInt W64 Signed, Word W64)
wirePrim WBits8  = Just (TInt W8 Unsigned, Word W8)
wirePrim WBits16 = Just (TInt W16 Unsigned, Word W16)
wirePrim WBits32 = Just (TInt W32 Unsigned, Word W32)
wirePrim WBits64 = Just (TInt W64 Unsigned, Word W64)
wirePrim WDouble = Just (TF64, Real64)
wirePrim WString = Just (TStr, Text)
wirePrim WBytes  = Just (TBuffer, Bytes)
wirePrim _       = Nothing

checkField : ModCtx s -> String -> WireShape -> Ty -> Either CompileError Field
checkField _ fn (Primitive tag) ty = do
  Just (expected, f) <- pure (wirePrim tag)
    | Nothing => refuse fn RefCompositeWireTy
  if ty == expected then Right f else refuse fn (RefTypeMismatch expected ty)
checkField ctx fn shape (TSum sid) = do
  Just si <- pure (findSum sid ctx.layouts) | Nothing => refuse fn RefMissingLayout
  -- Only representations understood by `runtime/rust/wasm/codec.rs` (`%idris_shape`) may cross the wire.
  case si.repr of
    SLZeroWord        => Right (Composite sid shape (VarTrunc 8))
    SLPureEnum n      => Right (Composite sid shape (VarTrunc (enumBits n)))
    SLSingle          => Right (Composite sid shape VarPtr)
    SLPtrNiche sole atom =>
      if sole == atom
        then Right (Composite sid shape VarPtr)
        else refuse fn (RefUnsupportedWireTy (TSum sid))
    SLTagged          => Right (Composite sid shape VarPtr)
    _                 => refuse fn (RefUnsupportedWireTy (TSum sid))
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
shapeRef : Nat -> String
shapeRef sid = "@__idris_shape_" ++ show sid

eqWireShape : WireShape -> WireShape -> Bool
eqWireShape (Primitive a) (Primitive b) = wireTag a == wireTag b
eqWireShape (Named a)     (Named b)     = a == b
eqWireShape (Sequence a)  (Sequence b)  = eqWireShape a b
eqWireShape (Optional a)  (Optional b)  = eqWireShape a b
eqWireShape _             _             = False

indexDefs : List WireDef -> Either CompileError (SortedMap String WireDef)
indexDefs = go SM.empty
  where
    go : SortedMap String WireDef -> List WireDef -> Either CompileError (SortedMap String WireDef)
    go acc [] = Right acc
    go acc (d :: rest) = case SM.lookup d.name acc of
      Just _  => refuse d.name RefInconsistentShape
      Nothing => go (SM.insert d.name d acc) rest

variants : SortedMap String WireDef -> WireShape -> Either CompileError (Nat, List (List WireShape))
variants defIdx (Named n) = do
  Just d <- pure (SM.lookup n defIdx) | Nothing => refuse n RefMissingType
  let kind : Nat = case d.constructors of
                      [(_ :: _)] => 0
                      _ => 3
  pure (kind, d.constructors)
variants _ (Optional s) = Right (1, [[], [s]])
variants _ (Sequence s) = Right (2, [[], [s, Sequence s]])
variants _ (Primitive tag) = refuse ("p" ++ show (wireTag tag)) RefInconsistentShape

descriptor : String -> Nat -> Nat -> Nat -> String -> String
descriptor ty a b c ref = ty ++ " { i64 " ++ show a ++ ", i64 " ++ show b ++ ", i64 "
                        ++ show c ++ ", ptr " ++ ref ++ " }"

array : String -> String -> List String -> String
array name ty items = name ++ " = private constant [" ++ show (length items) ++ " x "
                   ++ ty ++ "] [" ++ fastJoinBy ", " items ++ "]"

fieldWireBytes : Field -> Nat
fieldWireBytes Empty                    = 0
fieldWireBytes Bit                      = 1
fieldWireBytes (Word w)                 = widthBits w `div` 8
fieldWireBytes Real64                   = 8
fieldWireBytes Text                     = 8
fieldWireBytes Bytes                    = 8
fieldWireBytes (Composite _ _ VarPtr)   = 8
fieldWireBytes (Composite _ _ (VarTrunc w)) = w `div` 8

slotSpec : ModCtx s -> String -> CtorLayout -> (Nat, WireShape) -> Either CompileError (String, Field)
slotSpec ctx fn cl (i, shape) = do
  Just slot <- pure (findLogicalField i cl) | _ => refuse fn RefMissingCtorField
  f <- checkField ctx fn shape slot.ty
  True <- pure (slot.byteSize == fieldWireBytes f) | False => refuse fn RefInconsistentShape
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
  slots <- traverseSlots 0 shapes
  -- An atom constructor has no bytes on the wire and no base address.
  let stored = if ctorIsAtom cl then [] else map fst slots
      fields = array fn "%idris_slot" stored
      ctor = "%idris_ctor { i64 " ++ show (ctorTotalBytes cl) ++ ", i64 " ++
             show (length stored) ++ ", ptr " ++ fn ++ " }"
  pure (fields, ctor, map snd slots)
  where
    traverseSlots : Nat -> List WireShape -> Either CompileError (List (String, Field))
    traverseSlots _ [] = Right []
    traverseSlots i (sh :: rest) = do
      pair <- slotSpec ctx fn cl (i, sh)
      (pair ::) <$> traverseSlots (S i) rest

ctorsValid : Nat -> Nat -> List CtorLayout -> Bool
ctorsValid _ _ [] = True
ctorsValid i imm (cl :: rest) =
  let b = ctorTotalBytes cl
  in cl.ctorId == i
       && ((b == 0) == (i < imm))
       && (b == 0 || b >= cellHeaderBytes)
       && ctorsValid (S i) imm rest

sumSpec : ModCtx s -> SortedMap String WireDef -> SumLayoutInfo -> WireShape -> Either CompileError (String, List Field)
sumSpec ctx defIdx si shape = do
  let fn = shapeRef si.sumId
  (kind, ctors) <- variants defIdx shape
  True <- pure (length ctors == length si.ctors) | False => refuse fn RefCtorCountMismatch
  True <- pure ((kind /= 2 || si.repr == SLPtrNiche 1 1) && ctorsValid 0 (immediateLimit si.repr) si.ctors)
    | False => refuse fn RefInconsistentShape
  specs <- traverse (ctorSpec ctx si) (zip si.ctors ctors)
  let ds = array (fn ++ "_ctors") "%idris_ctor" (map (fst . snd) specs)
      header = fn ++ " = private constant " ++ descriptor "%idris_shape" kind
                   (immediateLimit si.repr) (length ctors) (fn ++ "_ctors")
  pure (fastUnlines (header :: ds :: map fst specs), concatMap (snd . snd) specs)

data CmpLt : (m, n : Nat) -> Type where
  IsLt  : (0 pf : LT m n) -> CmpLt m n
  NotLt : (0 pf : LTE n m) -> CmpLt m n

cmpLt : (m, n : Nat) -> CmpLt m n
cmpLt m n with (lte (S m) n) proof p
  _ | True  = IsLt (lteBoolSound (S m) n p)
  _ | False = NotLt (fromLteSucc (lteFalseGe (S m) n p))

data MidSplit : (0 sp : Nat) -> Type where
  MkMidSplit : (mid : Nat) -> (0 ge1 : LTE 1 mid) -> (0 lt : LT mid sp) -> MidSplit sp

splitMid : (sp : Nat) -> (0 ge2 : LTE 2 sp) -> MidSplit sp
splitMid sp ge2 =
  let m = divNatNZ sp 2 ItIsSucc
  in case (cmpLt 0 m, cmpLt m sp) of
       (IsLt gt0, IsLt ltSp) => MkMidSplit m gt0 ltSp
       _                     => MkMidSplit 1 (LTESucc LTEZero) ge2

-- Balanced interval trie over the bounded slot domain `[0, sp)` tracking
-- the exact count of still-unseen slots in the type index.
data SlotMap : (0 sp : Nat) -> (0 unseen : Nat) -> Type where
  AllUnseen : SlotMap sp sp
  OneSeen   : (slot : Nat) -> (0 inSpan : LT slot sp) ->
              (sid : Nat) -> (shape : WireShape) ->
              SlotMap sp (minus sp 1)
  Split     : (leftSpan : Nat) ->
              (0 leftGe1 : LTE 1 leftSpan) ->
              (0 leftLt : LT leftSpan sp) ->
              SlotMap leftSpan lu ->
              SlotMap (minus sp leftSpan) ru ->
              SlotMap sp (lu + ru)

data SplitRes : (0 sp : Nat) -> Type where
  MkSplitRes : (next : SlotMap sp u') -> (0 step : S u' = minus sp 1) -> SplitRes sp

data ClaimRes : (0 sp : Nat) -> (0 unseen : Nat) -> Type where
  Claimed : (next : SlotMap sp u') -> (0 step : S u' = unseen) -> ClaimRes sp unseen
  Matched : ClaimRes sp unseen
  Refused : WasmRefusal -> ClaimRes sp unseen

splitPair : (sp : Nat) -> (0 acc : SizeAccessible sp) ->
            (s : Nat) -> (0 sIn : LT s sp) -> (prevSid : Nat) -> (prevShape : WireShape) ->
            (idx : Nat) -> (0 idxIn : LT idx sp) -> (sid : Nat) -> (shape : WireShape) ->
            (0 neq : Either (LT idx s) (LT s idx)) ->
            SplitRes sp
splitPair sp (Access rec) s sIn prevSid prevShape idx idxIn sid shape neq =
  let 0 ge2 : LTE 2 sp
      ge2 = case neq of
        Left lt  => ge2OfLtLt idx s sp lt sIn
        Right lt => ge2OfLtLt s idx sp lt idxIn
  in case splitMid sp ge2 of
       MkMidSplit mid mGe1 mLt =>
         let 0 rLt : LT (minus sp mid) sp
             rLt = minusPosLt sp mid (transitive (LTESucc LTEZero) mLt) mGe1
         in case (cmpLt s mid, cmpLt idx mid) of
              (IsLt sL, IsLt idxL) =>
                case splitPair mid (rec mid mLt) s sL prevSid prevShape idx idxL sid shape neq of
                  MkSplitRes lNext stepL =>
                    MkSplitRes (Split mid mGe1 mLt lNext AllUnseen) (splitStepLeft mid sp _ mLt stepL)
              (IsLt sL, NotLt idxR) =>
                let 0 idxInR : LT (minus idx mid) (minus sp mid)
                    idxInR = ltRightOfSplit idx mid sp idxR idxIn
                in MkSplitRes (Split mid mGe1 mLt (OneSeen s sL prevSid prevShape) (OneSeen (minus idx mid) idxInR sid shape))
                              (splitClaimStep mid sp mGe1 mLt)
              (NotLt sR, IsLt idxL) =>
                let 0 sInR : LT (minus s mid) (minus sp mid)
                    sInR = ltRightOfSplit s mid sp sR sIn
                in MkSplitRes (Split mid mGe1 mLt (OneSeen idx idxL sid shape) (OneSeen (minus s mid) sInR prevSid prevShape))
                              (splitClaimStep mid sp mGe1 mLt)
              (NotLt sR, NotLt idxR) =>
                let 0 sInR : LT (minus s mid) (minus sp mid)
                    sInR = ltRightOfSplit s mid sp sR sIn
                    0 idxInR : LT (minus idx mid) (minus sp mid)
                    idxInR = ltRightOfSplit idx mid sp idxR idxIn
                    0 rNeq : Either (LT (minus idx mid) (minus s mid)) (LT (minus s mid) (minus idx mid))
                    rNeq = case neq of
                      Left lt  => Left (subLtSub idx s mid idxR lt)
                      Right lt => Right (subLtSub s idx mid sR lt)
                in case splitPair (minus sp mid) (rec (minus sp mid) rLt) (minus s mid) sInR prevSid prevShape (minus idx mid) idxInR sid shape rNeq of
                     MkSplitRes rNext stepR =>
                       MkSplitRes (Split mid mGe1 mLt AllUnseen rNext) (splitStepRight mid sp _ mLt stepR)

claimSlot : (sp : Nat) -> SlotMap sp unseen ->
            (idx : Nat) -> (0 idxIn : LT idx sp) ->
            (sid : Nat) -> (shape : WireShape) ->
            ClaimRes sp unseen
claimSlot sp AllUnseen idx idxIn sid shape =
  Claimed (OneSeen idx idxIn sid shape) (minusOneSucc sp (transitive (LTESucc LTEZero) idxIn))
claimSlot sp (OneSeen s sIn prevSid prevShape) idx idxIn sid shape =
  case cmpLt idx s of
    IsLt idxLtS =>
      case splitPair sp (sizeAccessible sp) s sIn prevSid prevShape idx idxIn sid shape (Left idxLtS) of
        MkSplitRes next step => Claimed next step
    NotLt _ => case cmpLt s idx of
      IsLt sLtIdx =>
        case splitPair sp (sizeAccessible sp) s sIn prevSid prevShape idx idxIn sid shape (Right sLtIdx) of
          MkSplitRes next step => Claimed next step
      NotLt _ =>
        if prevSid == sid && eqWireShape prevShape shape
          then Matched
          else Refused RefInconsistentShape
claimSlot sp (Split {lu} {ru} leftSpan lGe1 lLt l r) idx idxIn sid shape =
  case cmpLt idx leftSpan of
    IsLt idxL => case claimSlot leftSpan l idx idxL sid shape of
      Claimed lNext stepL => Claimed (Split leftSpan lGe1 lLt lNext r) (cong (+ ru) stepL)
      Matched             => Matched
      Refused why         => Refused why
    NotLt idxR =>
      let 0 idxInR : LT (minus idx leftSpan) (minus sp leftSpan)
          idxInR = ltRightOfSplit idx leftSpan sp idxR idxIn
      in case claimSlot (minus sp leftSpan) r (minus idx leftSpan) idxInR sid shape of
           Claimed rNext stepR => Claimed (Split leftSpan lGe1 lLt l rNext) (trans (plusSuccRightSucc lu _) (cong (lu +) stepR))
           Matched             => Matched
           Refused why         => Refused why

-- Descriptor walk over the bounded `LayoutTable` slot domain using a single
-- `SortedMap` definition index, O(1) `sumPosition`/`bySlot`, a two-list FIFO
-- queue, and erased `SizeAccessible (twice unseen + length front + length back)`.
descriptors : ModCtx s -> List WireDef -> List Field -> Either CompileError (List String)
descriptors ctx defs fs = do
  defIdx <- indexDefs defs
  MkDiscoverRes slots back _ <- discover AllUnseen [] fs
  go defIdx slots [] back (sizeAccessible _)
  where
    data PendingSlot : Type where
      MkPendingSlot : SumLayoutInfo -> WireShape -> PendingSlot

    data DiscoverRes : (0 prevUnseen : Nat) -> (0 prevBackLen : Nat) -> Type where
      MkDiscoverRes : SlotMap ctx.layouts.sumCount u' ->
                      (nextBack : List PendingSlot) ->
                      (0 dec : LTE (twice u' + length nextBack) (twice prevUnseen + prevBackLen)) ->
                      DiscoverRes prevUnseen prevBackLen

    discover : SlotMap ctx.layouts.sumCount unseen ->
               (back : List PendingSlot) ->
               List Field ->
               Either CompileError (DiscoverRes unseen (length back))
    discover slots back [] = Right (MkDiscoverRes slots back reflexive)
    discover slots back (Composite sid s _ :: rest) = do
      Just (Element idx idxLt) <- pure (sumPosition sid ctx.layouts)
        | Nothing => refuse (shapeRef sid) RefMissingLayout
      case claimSlot ctx.layouts.sumCount slots idx idxLt sid s of
        Refused why => refuse (shapeRef sid) why
        Matched     => discover slots back rest
        Claimed slots' step => do
          Just fi <- pure (checkIndex ctx.layouts.sumCount idx)
            | Nothing => refuse (shapeRef sid) RefMissingLayout
          let si = index1 ctx.layouts.bySlot fi
          True <- pure (si.sumId == sid) | False => refuse (shapeRef sid) RefInconsistentShape
          MkDiscoverRes slots'' back'' decRest <- discover slots' (MkPendingSlot si s :: back) rest
          Right (MkDiscoverRes slots'' back'' (transitive decRest (workClaimLte _ _ (length back) step)))
    discover slots back (_ :: rest) = discover slots back rest

    go : SortedMap String WireDef ->
         SlotMap ctx.layouts.sumCount unseen ->
         (front : List PendingSlot) ->
         (back : List PendingSlot) ->
         (0 acc : SizeAccessible (twice unseen + (length front + length back))) ->
         Either CompileError (List String)
    go defIdx slots (MkPendingSlot si shape :: rest) back (Access rec) =
      stepQueue defIdx slots si shape rest back _ rec (\_, _, dec => workStepLt _ _ (length rest) _ (length back) dec)
    go defIdx slots [] back (Access rec) with (reverse back) proof revEq
      _ | [] = Right []
      _ | (MkPendingSlot si shape :: rest) =
        stepQueue defIdx slots si shape rest [] _ rec (\_, _, dec => workFlipStepLt _ _ (length rest) _ back (cong length revEq) dec)

    stepQueue : SortedMap String WireDef ->
                SlotMap ctx.layouts.sumCount unseen ->
                SumLayoutInfo -> WireShape ->
                (rest, qBack : List PendingSlot) ->
                (0 prevTot : Nat) ->
                (0 rec : (y : Nat) -> LT y prevTot -> SizeAccessible y) ->
                (0 bound : (0 u', b' : Nat) ->
                           LTE (twice u' + b') (twice unseen + length qBack) ->
                           LT (twice u' + (length rest + b')) prevTot) ->
                Either CompileError (List String)
    stepQueue di sl si sh rest qb _ rec bound = do
      (txt, moreFields) <- sumSpec ctx di si sh
      MkDiscoverRes sl' qb' dec <- discover sl qb moreFields
      (txt ::) <$> go di sl' rest qb' (rec _ (bound _ _ dec))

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
  S _ => loadInv ctx (fieldLlvmTy a.payload) cell a.slot.byteOffset (alignBytes a.slot.align) >>= \v => writeAnswer ctx v a.payload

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

opsSequential : Nat -> List (WireOp, FnId) -> Bool
opsSequential _ []              = True
opsSequential i ((op, _) :: rs) = op.id == i && opsSequential (S i) rs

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
        True <- pure (opsSequential 0 ops) | False => refuse (invokeName 0) RefInconsistentShape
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
