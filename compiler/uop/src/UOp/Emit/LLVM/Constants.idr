-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| LLVM 24 type/layout facts, attribute builders, flat `Linear.ST` instruction
||| and structured control-flow emitters, runtime ABI declarations, and static
||| constant pools.
module UOp.Emit.LLVM.Constants

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Emit.Driver
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Types

%hide Prelude.(>>)
%default total

-- 1. Layout Size/Alignment, Type Facts, and Function Attribute Builders

public export
record PtrFacts where
  constructor MkPtrFacts
  nonNull    : Bool
  align      : Nat
  derefBytes : Nat

public export
record IntRange where
  constructor MkIntRange
  bits : Nat
  hi   : Integer

ptrFactsForFuel : Nat -> LayoutTable -> Ty -> PtrFacts
ptrFactsForFuel Z _ _ = MkPtrFacts False 0 0
ptrFactsForFuel (S k) lays ty = case ty of
  TStr         => MkPtrFacts True 8 24
  TBuffer      => MkPtrFacts True wordBytes (arrayHeaderBytes ty)
  TIOArray _   => MkPtrFacts True wordBytes (arrayHeaderBytes ty)
  TIORef el    => MkPtrFacts True wordBytes (refBytes (slotLayout lays el))
  TArray _ el  => MkPtrFacts True (slotAlign (slotLayout lays el)) 0
  TLArray _ el => MkPtrFacts True (slotAlign (slotLayout lays el)) 0
  TReuseTok    => MkPtrFacts False 8 0
  TSum sid => case findSum sid lays of
    Just si => case si.repr of
      SLSingle => case si.ctors of
        (c :: _) => MkPtrFacts True (max (alignBytes (ctorAlign c)) 8) (ctorTotalBytes c)
        []       => MkPtrFacts False 0 0
      -- Derive alignment from the payload representation: a niched inner sum
      -- (`SLPtrNiche 0 n`) carries non-8-byte-aligned immediate atoms (`1..n`),
      -- so claiming `align 8` would let LLVM fold `ptrtoint >= limit` to true.
      SLNullPtrOption _ _ _ pty => MkPtrFacts False (ptrFactsForFuel k lays pty).align 0
      SLTagged => case map ctorTotalBytes si.ctors of
        []        => MkPtrFacts True 8 8
        (b :: bs) => MkPtrFacts True 8 (max (foldl min b bs) 8)
      _ => MkPtrFacts False 0 0
    Nothing => MkPtrFacts False 0 0
  _ => MkPtrFacts False 0 0

public export
ptrFactsFor : LayoutTable -> Ty -> PtrFacts
ptrFactsFor lays = ptrFactsForFuel (S (sumCount lays)) lays

public export
intRangeFor : LayoutTable -> Ty -> Maybe IntRange
intRangeFor _    TChar      = Just (MkIntRange 32 0x110000)
intRangeFor _    (TFin b)   =
  let w  = finBoundWidth b
      hi = cast b
  in if hi > 0 && hi < pow2Width w then Just (MkIntRange (widthBits w) hi) else Nothing
intRangeFor lays (TSum sid) = case findSum sid lays of
  Just si => case si.repr of
    SLPureEnum nc =>
      let bw  : Nat = enumBits nc
          lim : Nat = if bw == 8 then 256 else 65536
      in if nc > 0 && nc < lim then Just (MkIntRange bw (cast nc)) else Nothing
    SLScalarNiche _ _ _ _ w hi =>
      let totalHi = hi + 1
      in if totalHi > 0 && totalHi < pow2Width w then Just (MkIntRange (widthBits w) totalHi) else Nothing
    SLScalarEither _ _ _ _ _ w totalHi =>
      if totalHi > 0 && totalHi < pow2Width w then Just (MkIntRange (widthBits w) totalHi) else Nothing
    SLBitPacked _ w bits =>
      let bw = widthBits w
      in if bits > 0 && bits < bw then Just (MkIntRange bw (pow2Nat bits)) else Nothing
    _ => Nothing
  Nothing => Nothing
intRangeFor _ _ = Nothing

public export
fmtAttrs : List (Maybe String) -> String
fmtAttrs = fastJoinBy " " . catMaybes

-- Layout justifies facts about the value. A linear use or the absence
-- of frees proves nothing about other pointers into its storage.
public export
valueAttrs : LayoutTable -> Ty -> String
valueAttrs lays ty = case llvmTy lays ty of
  LPtr =>
    let pf = ptrFactsFor lays ty
    in fmtAttrs
         [ if pf.nonNull then Just "nonnull" else Nothing
         , if pf.align > 1 then Just ("align " ++ show pf.align) else Nothing
         , if pf.derefBytes > 0 then Just ("dereferenceable(" ++ show pf.derefBytes ++ ")") else Nothing
         ]
  LInt bw => case intRangeFor lays ty of
    Just rg => if rg.bits == bw then "range(i" ++ show bw ++ " 0, " ++ show rg.hi ++ ")" else ""
    Nothing => ""
  _ => ""

public export
cellArgAttrs : Nat -> String
cellArgAttrs d = fmtAttrs
  [ Just "nonnull"
  , Just "align 8"
  , if d > 0 then Just ("dereferenceable(" ++ show d ++ ")") else Nothing
  ]

public export
targetFnAttrs : LlvmEmitOptions -> FnOptTier -> Bool -> String
targetFnAttrs opts tier noInline =
  let cpu      = if opts.emitNvptxIr then "sm_86" else targetCpuFlag opts.target.targetId
      ft       = if opts.emitNvptxIr then "+ptx80" else opts.target.features
      isCpu    = not opts.emitNvptxIr && hwBackend opts.target.hw == BackendCpu
      -- Match `idris_rt.thin.o` (compiled with `-Zbranch-protection=bti,pac-ret`
      -- on Apple Silicon) so ThinLTO inlines runtime fast paths across modules,
      -- and preserve frame pointers on Darwin or when emitting debug unwind info.
      darwinBp = isCpu && opts.target.isDarwin
      keepFp   = isCpu && (opts.target.isDarwin || opts.debugInfo)
      isCold   = case tier of OptCold => True; OptColdSize => True; _ => False
      isOptSz  = case tier of OptSize => True; OptColdSize => True; _ => False
  in fmtAttrs
       [ Just "nounwind"
       , if isCold then Just "cold" else Nothing
       , if isOptSz then Just "optsize" else Nothing
       , if noInline then Just "noinline" else Nothing
       , if darwinBp then Just "\"branch-target-enforcement\"" else Nothing
       , if keepFp then Just "\"frame-pointer\"=\"non-leaf\"" else Nothing
       , if darwinBp then Just "\"sign-return-address\"=\"non-leaf\"" else Nothing
       , if darwinBp then Just "\"sign-return-address-key\"=\"a_key\"" else Nothing
       , if cpu /= "" then Just ("\"target-cpu\"=\"" ++ cpu ++ "\"") else Nothing
       , if ft  /= "" then Just ("\"target-features\"=\"" ++ ft ++ "\"") else Nothing
       , if not opts.emitNvptxIr then Just "\"warn-stack-size\"=\"0\"" else Nothing
       , if not opts.emitNvptxIr && opts.target.prefer256BitVec then Just "\"prefer-vector-width\"=\"256\"" else Nothing
       ]

public export
fnIsNoFree : FnGraph -> (Bool, Bool)
fnIsNoFree fg = go fg.nodes True
  where
    go : List UOpNode -> Bool -> (Bool, Bool)
    go [] ns = (True, ns)
    go (nd :: rest) ns = case nd.instr of
      InstDrop _        => (False, False)
      InstStore         => (False, False)
      InstReset _       => (False, False)
      InstReuse _ _ _   => (False, False)
      InstCall _      => (False, False)
      InstTailCall _  => (False, False)
      InstApply         => (False, False)
      InstBarrier _     => go rest False
      InstExtCall (RustCall _) => (False, False)
      InstExtCall (BuiltinCall bs) =>
        let s = builtinExtSym bs in
          if s.mem == MemWrite then (False, False)
          else go rest (ns && canEliminate s.effects)
      _ => go rest ns

-- A declaration cannot diverge. Executable backedges need a separate
-- progress argument even if every individual action terminates.
export
localProgress : UOpNode -> Bool
localProgress n = case n.instr of
  InstCall _ => False
  InstTailCall _ => False
  InstExtCall (RustCall _) => False
  InstExtCall (BuiltinCall bs) =>
    let eff = (builtinExtSym bs).effects in not (eff.diverge || eff.wait)
  _ => n.op /= OpApply

public export
fnIsMustProgress : FnGraph -> Bool
fnIsMustProgress fg = all localProgress fg.nodes &&
  (not (any (\n => n.op == OpJump) fg.nodes) || acyclicTransfers fg)

pow2Int : Nat -> Integer
pow2Int Z     = 1
pow2Int (S k) = 2 * pow2Int k

public export
makeMaskedIntConst : Nat -> Integer -> LlvmVal
makeMaskedIntConst bw raw =
  let m = pow2Int bw
      r = raw `mod` m
  in mkConstInt bw (if r < 0 then r + m else r)

-- 2. Low-Level LLVM 24 Instruction Builders

public export
gep8 : EmitCtx s -> LlvmVal -> Nat -> ST s LlvmVal
gep8 _   p Z   = pure p
gep8 ctx p off = do
  r <- freshReg ctx "gep"
  emitLine ctx (r ++ " = getelementptr inbounds i8, ptr " ++ p.repr ++ ", i64 " ++ show off)
  pure (mkReg lPtr r)

public export
gep8Signed : EmitCtx s -> LlvmVal -> Integer -> ST s LlvmVal
gep8Signed _   p 0   = pure p
gep8Signed ctx p off = do
  r <- freshReg ctx "gep"
  emitLine ctx (r ++ " = getelementptr inbounds i8, ptr " ++ p.repr ++ ", i64 " ++ show off)
  pure (mkReg lPtr r)

public export
emitElemPtr : EmitCtx s -> LlvmVal -> LlvmVal -> SlotLayout -> Nat -> ST s LlvmVal
emitElemPtr ctx base idx slot hdr = do
  let stepTy = if slot.slotStride == 1 then lI8 else LArray slot.slotStride lI8
  b <- gep8 ctx base hdr
  r <- freshReg ctx "ep"
  emitLine ctx (r ++ " = getelementptr inbounds " ++ showLlvmTy stepTy ++ ", ptr " ++ b.repr ++ ", " ++ showTypedVal idx)
  pure (mkReg lPtr r)

emitLoadRaw : EmitCtx s -> LlvmTy -> LlvmVal -> Nat -> Nat -> List String -> ST s LlvmVal
emitLoadRaw ctx ty p off al mds = do
  ptr <- gep8 ctx p off
  r   <- freshReg ctx "ld"
  let mdStr = case mds of
                [] => ""
                xs => fastConcat (map (", " ++) xs)
  emitLine ctx (r ++ " = load " ++ showLlvmTy ty ++ ", ptr " ++ ptr.repr
                ++ (if al > 0 then ", align " ++ show al else "") ++ mdStr)
  pure (mkReg ty r)

public export
loadAt : EmitCtx s -> LlvmTy -> LlvmVal -> Nat -> Nat -> ST s LlvmVal
loadAt ctx ty p off al = emitLoadRaw ctx ty p off al []

public export
loadInv : EmitCtx s -> LlvmTy -> LlvmVal -> Nat -> Nat -> ST s LlvmVal
loadInv ctx ty p off al = emitLoadRaw ctx ty p off al ["!invariant.group !0"]

public export
loadWithRange : EmitCtx s -> LlvmTy -> LlvmVal -> Nat -> Nat -> Bool -> Nat -> Integer -> Integer -> ST s LlvmVal
loadWithRange ctx ty p off al isInv bits lo hi =
  let base = if isInv then ["!invariant.group !0"] else []
  in if lo == hi || (bits < 64 && hi >= pow2Int bits)
       then emitLoadRaw ctx ty p off al base
       else do
         m <- internMd ctx.mod ("!{i" ++ show bits ++ " " ++ show lo ++ ", i" ++ show bits ++ " " ++ show hi ++ "}")
         emitLoadRaw ctx ty p off al (base ++ ["!range !" ++ show m])

public export
loadDecorated : EmitCtx s -> LlvmTy -> Ty -> LlvmVal -> Nat -> Nat -> Bool -> Bool -> ST s LlvmVal
loadDecorated ctx lty ty p off al isInv attachPtr =
  let inv = if isInv then ["!invariant.group !0"] else []
  in case lty of
    LPtr =>
      if not attachPtr then emitLoadRaw ctx lty p off al inv
      else
        let pf = ptrFactsFor ctx.mod.layouts ty
            nn = if pf.nonNull then ["!nonnull !0"] else []
        in do
          am <- if pf.align > 1
                  then do m <- internMd ctx.mod ("!{i64 " ++ show pf.align ++ "}"); pure ["!align !" ++ show m]
                  else pure []
          emitLoadRaw ctx lty p off al (inv ++ nn ++ am)
    LInt bw => case intRangeFor ctx.mod.layouts ty of
      Just rg => if rg.bits == bw then loadWithRange ctx lty p off al isInv bw 0 rg.hi else emitLoadRaw ctx lty p off al inv
      Nothing => emitLoadRaw ctx lty p off al inv
    _ => emitLoadRaw ctx lty p off al inv

emitStoreRaw : EmitCtx s -> LlvmVal -> LlvmVal -> Nat -> Nat -> Bool -> ST s ()
emitStoreRaw ctx v p off al isInv = do
  ptr <- gep8 ctx p off
  emitLine ctx ("store " ++ showLlvmTy v.ty ++ " " ++ v.repr ++ ", ptr " ++ ptr.repr
                ++ (if al > 0 then ", align " ++ show al else "")
                ++ (if isInv then ", !invariant.group !0" else ""))

public export
storeAt : EmitCtx s -> LlvmVal -> LlvmVal -> Nat -> Nat -> ST s ()
storeAt ctx v p off al = emitStoreRaw ctx v p off al False

public export
storeInv : EmitCtx s -> LlvmVal -> LlvmVal -> Nat -> Nat -> ST s ()
storeInv ctx v p off al = emitStoreRaw ctx v p off al True

public export
emitBr : EmitCtx s -> BlockId -> ST s ()
emitBr ctx dst = do
  lbl <- getBlockLabelRef ctx dst
  emitTermWithSuccs ctx ("br label " ++ lbl) [dst]

public export
emitBrLoopMd : EmitCtx s -> BlockId -> Nat -> ST s ()
emitBrLoopMd ctx dst mdId = do
  lbl <- getBlockLabelRef ctx dst
  emitTermWithSuccs ctx ("br label " ++ lbl ++ ", !llvm.loop !" ++ show mdId) [dst]

public export
emitCondBr : EmitCtx s -> LlvmVal -> BlockId -> BlockId -> ST s ()
emitCondBr ctx c t f = do
  tl <- getBlockLabelRef ctx t
  fl <- getBlockLabelRef ctx f
  emitTermWithSuccs ctx ("br i1 " ++ c.repr ++ ", label " ++ tl ++ ", label " ++ fl) [t, f]

public export
emitSwitch : EmitCtx s -> LlvmVal -> BlockId -> List (LlvmVal, BlockId) -> ST s ()
emitSwitch ctx scrut defBB arms = do
  dl <- getBlockLabelRef ctx defBB
  armLines <- mapListST (\(cv, bb) => do
                l <- getBlockLabelRef ctx bb
                pure ("    " ++ showLlvmTy cv.ty ++ " " ++ cv.repr ++ ", label " ++ l)) arms
  let pfx  = "switch " ++ showLlvmTy scrut.ty ++ " " ++ scrut.repr ++ ", label " ++ dl
      scs  = defBB :: map Builtin.snd arms
      body = case armLines of
               [] => pfx ++ " []"
               xs => pfx ++ " [\n" ++ fastUnlines xs ++ "  ]"
  emitTermWithSuccs ctx body scs

-- Matching, reset and release agree on the immutable constructor word.
-- A constructor can change only when the allocation starts a new lifetime.
ctorTagOffset : Nat
ctorTagOffset = 4

public export
storeCtorTag : EmitCtx s -> LlvmVal -> CtorLayout -> ST s ()
storeCtorTag ctx cell cl = storeInv ctx (ci32 cl.ctorId) cell ctorTagOffset 4

public export
loadCtorTag : EmitCtx s -> LlvmVal -> SumLayoutInfo -> ST s LlvmVal
loadCtorTag ctx cell si =
  loadWithRange ctx lI32 cell ctorTagOffset 4 True 32 0 (cast (length si.ctors))

public export
emitSumCtorFieldSwitch : EmitCtx s -> LlvmVal -> SumLayoutInfo -> String -> BlockId ->
                         (CtorLayout -> ST s ()) -> ST s ()
emitSumCtorFieldSwitch ctx cell si armPfx defBB onCtor = case filter (not . ctorIsAtom) si.ctors of
  [] => emitBr ctx defBB
  [cl] => onCtor cl
  pCtors => do
    tag <- loadCtorTag ctx cell si
    armList <- mapListST (\cl => do bb <- mkBB ctx (armPfx ++ show cl.ctorId); pure (cl, bb)) pCtors
    emitSwitch ctx tag defBB (map (\(cl, bb) => (ci32 cl.ctorId, bb)) armList)
    forEachST armList (\(cl, bb) => do setInsertPoint ctx bb; onCtor cl)

public export
emitRet : EmitCtx s -> LlvmVal -> ST s ()
emitRet ctx v = emitTerm ctx ("ret " ++ showLlvmTy v.ty ++ " " ++ v.repr)

public export
emitRetVoid : EmitCtx s -> ST s ()
emitRetVoid ctx = emitTerm ctx "ret void"

public export
emitUnreachable : EmitCtx s -> ST s ()
emitUnreachable ctx = emitTerm ctx "unreachable"

emitCmp : EmitCtx s -> String -> String -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitCmp ctx ins p a b = do
  r <- freshReg ctx ins
  emitLine ctx (r ++ " = " ++ ins ++ " " ++ p ++ " " ++ showLlvmTy a.ty ++ " " ++ a.repr ++ ", " ++ b.repr)
  pure (mkReg lI1 r)

public export
emitICmp : EmitCtx s -> String -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitICmp ctx = emitCmp ctx "icmp"

public export
emitFCmp : EmitCtx s -> String -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitFCmp ctx = emitCmp ctx "fcmp"

public export
emitBinOpFlags : EmitCtx s -> String -> String -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitBinOpFlags ctx op fl a b = do
  r <- freshReg ctx op
  emitLine ctx (r ++ " = " ++ op ++ (if fl == "" then "" else " " ++ fl) ++ " " ++ showLlvmTy a.ty ++ " " ++ a.repr ++ ", " ++ b.repr)
  pure (mkReg a.ty r)

public export
emitBinOp : EmitCtx s -> String -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitBinOp ctx op = emitBinOpFlags ctx op ""

public export
emitSelect : EmitCtx s -> LlvmVal -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitSelect ctx c t f = do
  r <- freshReg ctx "sel"
  emitLine ctx (r ++ " = select i1 " ++ c.repr ++ ", " ++ showLlvmTy t.ty ++ " " ++ t.repr ++ ", " ++ showLlvmTy f.ty ++ " " ++ f.repr)
  pure (mkReg t.ty r)

public export
emitCastInst : EmitCtx s -> String -> LlvmVal -> LlvmTy -> ST s LlvmVal
emitCastInst ctx op v dst =
  if v.ty == dst && elem op ["sext", "zext", "trunc", "bitcast", "fpext", "fptrunc"]
    then pure v
    else do
      r <- freshReg ctx op
      emitLine ctx (r ++ " = " ++ op ++ " " ++ showLlvmTy v.ty ++ " " ++ v.repr ++ " to " ++ showLlvmTy dst)
      pure (mkReg dst r)

public export
emitExtractValue : EmitCtx s -> LlvmVal -> Nat -> LlvmTy -> ST s LlvmVal
emitExtractValue ctx agg i elTy = do
  r <- freshReg ctx "ev"
  emitLine ctx (r ++ " = extractvalue " ++ showLlvmTy agg.ty ++ " " ++ agg.repr ++ ", " ++ show i)
  pure (mkReg elTy r)

public export
emitInsertValue : EmitCtx s -> LlvmVal -> LlvmVal -> Nat -> ST s LlvmVal
emitInsertValue ctx agg val i = do
  r <- freshReg ctx "iv"
  emitLine ctx (r ++ " = insertvalue " ++ showLlvmTy agg.ty ++ " " ++ agg.repr ++ ", " ++ showLlvmTy val.ty ++ " " ++ val.repr ++ ", " ++ show i)
  pure (mkReg agg.ty r)

-- WebAssembly supports swifttailcc for musttail across different argument
-- lists. The native tailcc convention is unavailable on this target.
export
targetCC : LlvmEmitOptions -> CallConv -> String
targetCC opts CCTail = if hwBackend opts.target.hw == BackendWasm64 then "swifttailcc " else showCC CCTail
targetCC _ cc = showCC cc

-- The Rust runtime returns predicates as i1 and takes an unsigned byte
-- at exit. Its C ABI extends both on Darwin and Wasm, only the byte on
-- x86-64 Linux. These attributes belong on declarations and calls alike.
-- Generated helpers and LLVM intrinsics have their own calling conventions.
runtimeAttrs : TargetProfile -> String -> LlvmTy -> String -> String
runtimeAttrs tp ref ty rest =
  let isWasm = hwBackend tp.hw == BackendWasm64
      extend = case ty of
        LInt 1 => tp.isDarwin || isWasm
        LInt 8 => tp.isDarwin || isWasm || isX86Target tp.targetId
        _ => False
  in if extend && isPrefixOf "@idris_rt_" ref
       then if rest == "" then "zeroext" else "zeroext " ++ rest
       else rest

export
emitCallText : EmitCtx s -> Transfer -> CallConv -> LlvmTy -> String -> String -> List String -> ST s LlvmVal
emitCallText ctx transfer cc rt ret ref args =
  let verb = case transfer of
               ReplaceFrame => "musttail call "
               RetainFrame => "call "
      rhs = verb ++ targetCC ctx.mod.opts cc ++ ret ++ " " ++ ref
            ++ "(" ++ fastJoinBy ", " args ++ ")"
  in case rt of
    LVoid => do emitLine ctx rhs; pure unitVal
    _     => do r <- freshReg ctx "c"; emitLine ctx (r ++ " = " ++ rhs); pure (mkReg rt r)

public export
emitCallCore : EmitCtx s -> Transfer -> CallConv -> LlvmTy -> String -> List LlvmVal -> ST s LlvmVal
emitCallCore ctx transfer cc rt ref args =
  let attrs = runtimeAttrs ctx.mod.opts.target ref
  in emitCallText ctx transfer cc rt (attrs rt (showLlvmTy rt)) ref
       (map (\v => showLlvmTy v.ty ++ " " ++ attrs v.ty v.repr) args)

public export
emitCall : EmitCtx s -> CallConv -> LlvmTy -> String -> List LlvmVal -> ST s LlvmVal
emitCall ctx cc rt nm = emitCallCore ctx RetainFrame cc rt (llvmGlobalRef nm)

public export
emitCallRef : EmitCtx s -> CallConv -> LlvmTy -> String -> List LlvmVal -> ST s LlvmVal
emitCallRef ctx cc rt ref = emitCallCore ctx RetainFrame cc rt ref

public export
emitMustTailVoid : EmitCtx s -> String -> List LlvmVal -> ST s ()
emitMustTailVoid ctx nm args = do
  _ <- emitCallCore ctx ReplaceFrame CCTail lVoid (llvmGlobalRef nm) args
  emitRetVoid ctx

public export
emitMustTailIndirectVoid : EmitCtx s -> LlvmVal -> List LlvmVal -> ST s ()
emitMustTailIndirectVoid ctx fp args = do
  _ <- emitCallCore ctx ReplaceFrame CCTail lVoid fp.repr args
  emitRetVoid ctx

public export
emitIntrinsic : EmitCtx s -> String -> LlvmTy -> List LlvmVal -> ST s LlvmVal
emitIntrinsic ctx nm rt args = do
  _ <- declareExtern ctx.mod (MkExternDecl nm "" "" rt (map (\v => (v.ty, "")) args) False CCC)
  emitCall ctx CCC rt nm args

public export
emitLaunderInvGroup : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitLaunderInvGroup ctx p = emitIntrinsic ctx "llvm.launder.invariant.group.p0" lPtr [p]

public export
emitMemSetZero : EmitCtx s -> LlvmVal -> LlvmVal -> Nat -> ST s ()
emitMemSetZero ctx dst len al = do
  _ <- declareExtern ctx.mod (MkExternDecl "llvm.memset.p0.i64" "" "" lVoid
         [(lPtr, "writeonly captures(none)"), (lI8, ""), (lI64, ""), (lI1, "immarg")] False CCC)
  emitLine ctx ("call void @llvm.memset.p0.i64("
                ++ (if al > 1 then "ptr align " ++ show al ++ " " else "ptr ")
                ++ dst.repr ++ ", i8 0, i64 " ++ len.repr ++ ", i1 false)")

-- 3. Helper Function Emitter & Structured Control-Flow Combinators

public export
emitHelperFn : ModCtx s -> String -> LlvmTy -> String -> List (LlvmTy, String) -> CallConv -> FnOptTier -> Bool ->
               (EmitCtx s -> List LlvmVal -> ST s ()) -> ST s String
emitHelperFn mod name retTy retAttrs params cc tier noInline body = do
  mGrp <- internAttrGroup mod (targetFnAttrs mod.opts tier noInline)
  (dbgHdr, dbgLoc) <- attachFnDebug mod name name Nothing
  let (pStrs, argVals) = mkP 0 params
      hdr = "define internal " ++ (if mod.opts.emitNvptxIr then "" else "dso_local ")
            ++ targetCC mod.opts cc ++ (if retAttrs == "" then "" else retAttrs ++ " ")
            ++ showLlvmTy retTy ++ " " ++ llvmGlobalRef name
            ++ "(" ++ fastJoinBy ", " pStrs ++ ")"
            ++ maybe "" (\g => " #" ++ show g) mGrp ++ dbgHdr ++ " {"
  withHelperFnBuf mod hdr dbgLoc (\subCtx => body subCtx argVals)
  pure name
  where
    mkP : Nat -> List (LlvmTy, String) -> (List String, List LlvmVal)
    mkP _ [] = ([], [])
    mkP i ((t, a) :: rest) =
      let nm = "%arg" ++ show i
          (rs, vs) = mkP (S i) rest
      in ((showLlvmTy t ++ (if a == "" then " " else " " ++ a ++ " ") ++ nm) :: rs, mkReg t nm :: vs)

public export
emitIfTrue : EmitCtx s -> LlvmVal -> String -> ST s () -> ST s ()
emitIfTrue ctx c tag body = do
  t <- mkBB ctx (tag ++ ".then")
  d <- mkBB ctx (tag ++ ".done")
  emitCondBr ctx c t d
  setInsertPoint ctx t
  body
  ht <- hasTerminator ctx
  unlessST ht (emitBr ctx d)
  setInsertPoint ctx d

public export
emitIfElse : EmitCtx s -> LlvmVal -> String -> ST s () -> ST s () -> ST s ()
emitIfElse ctx c tag tFn eFn = do
  t <- mkBB ctx (tag ++ ".t")
  e <- mkBB ctx (tag ++ ".f")
  d <- mkBB ctx (tag ++ ".d")
  emitCondBr ctx c t e
  setInsertPoint ctx t
  tFn
  ht <- hasTerminator ctx
  unlessST ht (emitBr ctx d)
  setInsertPoint ctx e
  eFn
  he <- hasTerminator ctx
  unlessST he (emitBr ctx d)
  setInsertPoint ctx d

public export
emitIfValue : EmitCtx s -> LlvmVal -> LlvmVal -> String -> ST s LlvmVal -> ST s LlvmVal
emitIfValue ctx c ev tag tFn = do
  pre <- getInsertBlock ctx
  t   <- mkBB ctx (tag ++ ".then")
  d   <- mkBB ctx (tag ++ ".done")
  emitCondBr ctx c t d
  setInsertPoint ctx t
  tv  <- tFn
  te  <- getInsertBlock ctx
  emitBr ctx d
  setInsertPoint ctx d
  (pid, pv) <- createPhi ctx ev.ty tag
  addPhiIncoming ctx pid ev pre
  addPhiIncoming ctx pid tv te
  pure pv

public export
emitIfElseValue : EmitCtx s -> LlvmVal -> String -> ST s LlvmVal -> ST s LlvmVal -> ST s LlvmVal
emitIfElseValue ctx c tag tFn eFn = do
  t  <- mkBB ctx (tag ++ ".t")
  e  <- mkBB ctx (tag ++ ".f")
  d  <- mkBB ctx (tag ++ ".d")
  emitCondBr ctx c t e
  setInsertPoint ctx t
  tv <- tFn
  te <- getInsertBlock ctx
  emitBr ctx d
  setInsertPoint ctx e
  fv <- eFn
  fe <- getInsertBlock ctx
  emitBr ctx d
  setInsertPoint ctx d
  (pid, pv) <- createPhi ctx tv.ty tag
  addPhiIncoming ctx pid tv te
  addPhiIncoming ctx pid fv fe
  pure pv

-- 4. Runtime ABI Declarations

public export
declRtFull : ModCtx s -> String -> LlvmTy -> String -> List (LlvmTy, String) -> LlvmMemEff -> Bool -> Bool -> String -> ST s String
declRtFull mod name rt ra ps memEff noRet cold extra =
  let ms  = let s = showMemEff memEff in if s == "" then Nothing else Just s
      fna = fmtAttrs
              [ Just "nounwind"
              , if memEff /= EffDefault && not noRet then Just "willreturn nofree nosync" else Nothing
              , ms
              , if noRet then Just "noreturn" else Nothing
              , if cold then Just "cold" else Nothing
              , if extra /= "" then Just extra else Nothing
              ]
      attrs = runtimeAttrs mod.opts.target ("@" ++ name)
      params = map (\(ty, a) => (ty, attrs ty a)) ps
  in declareExtern mod (MkExternDecl name (attrs rt ra) fna rt params (not mod.opts.emitNvptxIr) CCC)

public export
declRt : ModCtx s -> String -> LlvmTy -> List LlvmTy -> LlvmMemEff -> Bool -> Bool -> Bool -> ST s String
declRt mod nm rt ats me nr c fa =
  declRtFull mod nm rt (if fa then "noalias nonnull align 8" else "") (map (\t => (t, "")) ats) me nr c ""

public export
declStrLenRt : ModCtx s -> String -> ST s String
declStrLenRt mod nm =
  declRtFull mod nm lI64 "range(i64 0, 9223372036854775808)"
    [(lPtr, "nonnull readonly align 8 dereferenceable(24) captures(none)")]
    EffArgMemRead False False ""

public export
rtStrBytesLen : ModCtx s -> ST s String
rtStrBytesLen mod = declStrLenRt mod "idris_rt_str_bytes_length"

public export
rtStrLen : ModCtx s -> ST s String
rtStrLen mod = declStrLenRt mod "idris_rt_str_length"

-- 5. Static Constant Pools (Strings, Texts, BigInts, Atoms, Static Cells)

public export
formatLlvmBytes : List Bits8 -> String
formatLlvmBytes [] = "zeroinitializer"
formatLlvmBytes bs = "c\"" ++ escapeBytes bs ++ "\""

public export
staticHeaderConst : Nat -> String
staticHeaderConst info = "{ i32, i32 } { i32 0, i32 " ++ show info ++ " }"

public export
internStrConstant : ModCtx s -> String -> ST s LlvmVal
internStrConstant mod s = do
  sp <- readSTRef mod.strPoolRef
  case smLookup s sp of
    Just gv => pure (mkConst lPtr (llvmGlobalRef gv))
    Nothing => do
      uid <- freshUnique mod
      let bs = utf8Bytes s
          nb = length bs
          gv = "__idris_str." ++ show uid
          bt = "[" ++ show nb ++ " x i8]"
          cl = hwCacheLineBytes mod.opts.target.hw
          al = if nb >= cl && cl >= 8 then cl else 8
      addGlobal mod (llvmGlobalRef gv ++ " = private unnamed_addr constant { { i32, i32 }, i64, i64, " ++ bt
                     ++ " } { " ++ staticHeaderConst 0 ++ ", i64 " ++ show nb ++ ", i64 " ++ show (length (unpack s))
                     ++ ", " ++ bt ++ " " ++ formatLlvmBytes bs ++ " }, align " ++ show al)
      writeSTRef mod.strPoolRef (smInsert s gv sp)
      pure (mkConst lPtr (llvmGlobalRef gv))

public export
internTextConstant : ModCtx s -> String -> ST s LlvmVal
internTextConstant mod s = do
  tp <- readSTRef mod.textPoolRef
  case smLookup s tp of
    Just gv => pure (mkConst lPtr (llvmGlobalRef gv))
    Nothing => do
      uid <- freshUnique mod
      let bs = utf8Bytes s
          nb = length bs
          gv = "__idris_txt." ++ show uid
          bt = "[" ++ show nb ++ " x i8]"
      addGlobal mod (llvmGlobalRef gv ++ " = private unnamed_addr constant { i32, " ++ bt
                     ++ " } { i32 " ++ show nb ++ ", " ++ bt ++ " " ++ formatLlvmBytes bs ++ " }, align 4")
      writeSTRef mod.textPoolRef (smInsert s gv tp)
      pure (mkConst lPtr (llvmGlobalRef gv))

extractLimbs64 : Integer -> List Integer
extractLimbs64 mag = go (unpack (show mag)) mag
  where
    go : List Char -> Integer -> List Integer
    go []        _ = []
    go (_ :: rs) x = if x == 0 then [] else (x `mod` 18446744073709551616) :: go rs (x `div` 18446744073709551616)

public export
emitBigIntConst : ModCtx s -> Integer -> ST s LlvmVal
emitBigIntConst mod v =
  if v >= -4611686018427387904 && v <= 4611686018427387903
    then pure (makeMaskedIntConst 64 (v * 2 + 1))
    else do
      uid <- freshUnique mod
      let ls = extractLimbs64 (abs v)
          n  = length ls
          sc = the Integer (if v < 0 then negate (cast n) else cast n)
          gv = "__idris_big." ++ show uid
          lt = "[" ++ show n ++ " x i64]"
          la = if n == 0 then "zeroinitializer" else "[" ++ fastJoinBy ", " (map (\l => "i64 " ++ show l) ls) ++ "]"
      addGlobal mod (llvmGlobalRef gv ++ " = private unnamed_addr constant { { i32, i32 }, i64, " ++ lt
                     ++ " } { " ++ staticHeaderConst 0 ++ ", i64 " ++ show sc ++ ", " ++ lt ++ " " ++ la ++ " }, align 8")
      pure (mkConst lI64 ("ptrtoint (ptr " ++ llvmGlobalRef gv ++ " to i64)"))

-- Nullary cases and payloads share one constructor numbering. Only
-- header-backed atoms need a distinct global for their address.
public export
atomConstant : EmitCtx s -> SumLayoutInfo -> CtorLayout -> ST s LlvmVal
atomConstant ctx si cl = do
  let mod = ctx.mod
      sumId = si.sumId
      ctorId = cl.ctorId
  case si.repr of
    SLZeroWord => pure unitVal
    SLPureEnum nc => pure (mkConstInt (enumBits nc) (cast ctorId))
    SLNullPtrOption _ _ _ pty => pure (nullOptionVal pty)
    SLScalarNiche _ _ _ _ nw hi => pure (mkConstInt (widthBits nw) hi)
    SLScalarEither _ _ _ _ _ _ _ => failEmitVal ctx "scalar either used as atom"
    SLBitPacked _ _ _ => failEmitVal ctx "bit-packed product used as atom"
    SLInlineOption _ _ _ _ => pure (mkConst (llvmTy mod.layouts (TSum sumId)) "zeroinitializer")
    SLInlineProd _ _ => failEmitVal ctx "inline product used as atom"
    SLInlineEither _ _ _ _ _ => failEmitVal ctx "inline either used as atom"
    SLPtrNiche _ _ => pure (if ctorId == 0 then nullPtr
                             else mkConst lPtr ("inttoptr (i64 " ++ show ctorId ++ " to ptr)"))
    SLSingle => failEmitVal ctx "payload constructor used as atom"
    SLTagged => do
      mInner <- lookupSumEntry mod.atomPool sumId
      inner <- case mInner of
                 Just t  => pure t
                 Nothing => do t <- newSTNatMap 4; putSumEntry mod.atomPool sumId t; pure t
      mGv <- lookupNatMap inner ctorId
      case mGv of
        Just gv => pure (mkConst lPtr (llvmGlobalRef gv))
        Nothing => do
          let gv = "__idris_atom_s" ++ show sumId ++ "_c" ++ show ctorId
          addGlobal mod (llvmGlobalRef gv ++ " = private unnamed_addr constant " ++ staticHeaderConst ctorId ++ ", align 8")
          insertNatMap inner ctorId gv
          pure (mkConst lPtr (llvmGlobalRef gv))

public export
emitAtomConstant : EmitCtx s -> Nat -> Nat -> ST s LlvmVal
emitAtomConstant ctx sid cid = do
  let Just si = findSum sid ctx.mod.layouts | _ => failEmitVal ctx "missing atom sum"
  Just cl <- pure (findCtor cid si) | _ => failEmitVal ctx "missing atom constructor"
  True <- pure (ctorIsAtom cl) | False => failEmitVal ctx "atom has fields"
  atomConstant ctx si cl

public export
emitStaticCellConstant : ModCtx s -> CtorLayout -> List LlvmVal -> ST s LlvmVal
emitStaticCellConstant mod cl fieldVals = do
  uid <- freshUnique mod
  let (tys, vals, cur) = packSlots (ctorFields cl) [< "{ i32, i32 }"] [< staticHeaderConst cl.ctorId] 8
      (tysF, valsF)    = padTo (ctorTotalBytes cl) cur tys vals
      gv               = "__idris_static_cell." ++ show uid
  addGlobal mod (llvmGlobalRef gv ++ " = private unnamed_addr constant <{ " ++ fastJoinBy ", " (tysF <>> [])
                 ++ " }> <{ " ++ fastJoinBy ", " (valsF <>> []) ++ " }>, align " ++ show (max (alignBytes (ctorAlign cl)) 8))
  pure (mkConst lPtr (llvmGlobalRef gv))
  where
    padTo : Nat -> Nat -> SnocList String -> SnocList String -> (SnocList String, SnocList String)
    padTo t c ts vs =
      if t <= c then (ts, vs)
      else let pt = "[" ++ show (minus t c) ++ " x i8]" in (ts :< pt, vs :< (pt ++ " zeroinitializer"))

    packSlots : List FieldSlot -> SnocList String -> SnocList String -> Nat -> (SnocList String, SnocList String, Nat)
    packSlots []        ts vs c = (ts, vs, c)
    packSlots (s :: ss) ts vs c =
      if s.byteSize == 0 then packSlots ss ts vs c
      else case listNth s.logicalIdx fieldVals of
        Nothing => packSlots ss ts vs c
        Just fv =>
          let (ts1, vs1) = padTo s.byteOffset c ts vs
              ts'        = showLlvmTy fv.ty
          in packSlots ss (ts1 :< ts') (vs1 :< (ts' ++ " " ++ fv.repr)) (s.byteOffset + s.byteSize)
