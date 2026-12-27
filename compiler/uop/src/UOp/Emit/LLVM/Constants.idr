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
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Shard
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
fmtAttrs : List (Bool, String) -> String
fmtAttrs = fastJoinBy " " . map snd . filter fst

-- Layout justifies facts about the value. A linear use or the absence
-- of frees proves nothing about other pointers into its storage.
public export
valueAttrs : LayoutTable -> Ty -> String
valueAttrs lays ty = case llvmTy lays ty of
  LPtr =>
    let pf = ptrFactsFor lays ty
    in fmtAttrs
         [ (pf.nonNull, "nonnull")
         , (pf.align > 1, "align " ++ show pf.align)
         , (pf.derefBytes > 0, "dereferenceable(" ++ show pf.derefBytes ++ ")") ]
  LInt bw => case intRangeFor lays ty of
    Just rg => if rg.bits == bw then "range(i" ++ show bw ++ " 0, " ++ show rg.hi ++ ")" else ""
    Nothing => ""
  _ => ""

public export
cellArgAttrs : Nat -> String
cellArgAttrs d = fmtAttrs [(True, "nonnull align 8"), (d > 0, "dereferenceable(" ++ show d ++ ")")]

targetFnAttrs : LlvmEmitOptions -> FnOptTier -> Bool -> String
targetFnAttrs opts tier noInline =
  let cpu      = targetCpuFlag opts.target.targetId
      ft       = opts.target.features
      isCpu    = hwBackend opts.target.hw == BackendCpu
      -- Match `idris_rt.thin.o` (compiled with `-Zbranch-protection=bti,pac-ret`
      -- on Apple Silicon) so ThinLTO inlines runtime fast paths across modules,
      -- and preserve frame pointers on Darwin or when emitting debug unwind info.
      darwinBp = isCpu && opts.target.isDarwin
      keepFp   = isCpu && (opts.target.isDarwin || opts.debugInfo)
      isCold   = case tier of OptCold => True; OptColdSize => True; _ => False
      isOptSz  = case tier of OptSize => True; OptColdSize => True; _ => False
  in fmtAttrs
       [ (True, "nounwind")
       , (isCold, "cold")
       , (isOptSz, "optsize")
       , (noInline, "noinline")
       , (darwinBp, "\"branch-target-enforcement\"")
       , (keepFp, "\"frame-pointer\"=\"non-leaf\"")
       , (darwinBp, "\"sign-return-address\"=\"non-leaf\" \"sign-return-address-key\"=\"a_key\"")
       , (cpu /= "", "\"target-cpu\"=\"" ++ cpu ++ "\"")
       , (ft /= "", "\"target-features\"=\"" ++ ft ++ "\"")
       , (True, "\"warn-stack-size\"=\"0\"")
       , (opts.target.prefer256BitVec, "\"prefer-vector-width\"=\"256\"") ]

||| Opens the definition of a function, given its signature and metadata.
||| Only this writes a program's definitions, so LLVM reports every frame.
export
defineFn : ModCtx s -> FnOptTier -> Bool -> List (Bool, String) -> ST s (String -> String -> String)
defineFn mod tier noInline extra = do
  group <- internAttrGroup mod (fmtAttrs ((True, targetFnAttrs mod.opts tier noInline) :: extra))
  pure (\signature, metadata =>
    "define " ++ signature ++ maybe "" (\g => " #" ++ show g) group ++ metadata ++ " {")

-- Derive call effects once. A backedge needs an additional proof of progress.
localEffects : UOpNode -> (Bool, Bool, Bool)
localEffects n = case n.instr of
  InstCall _ => unknown
  InstTailCall _ => unknown
  InstApply => unknown
  InstExtCall (RustCall _) => unknown
  InstExtCall (BuiltinCall bs) =>
    let s = builtinExtSym bs in
    (s.mem /= MemWrite, canEliminate s.effects, not (s.effects.diverge || s.effects.wait))
  InstDrop _ => writes
  InstStore => writes
  InstReset _ => writes
  InstReuse _ _ _ => writes
  InstSync _ => (True, False, True)
  _ => (True, True, True)
  where
    unknown, writes : (Bool, Bool, Bool)
    unknown = (False, False, False)
    writes = (False, False, True)

export
localProgress : UOpNode -> Bool
localProgress = snd . snd . localEffects

export
localFnAttrs : FnGraph -> List (Bool, String)
localFnAttrs fg =
  let (nf, ns, mp, jumps) = foldl step (True, True, True, False) fg.nodes
  in [(nf, "nofree"), (nf && ns, "nosync"), (mp && (not jumps || acyclicTransfers fg), "mustprogress")]
  where
    step : (Bool, Bool, Bool, Bool) -> UOpNode -> (Bool, Bool, Bool, Bool)
    step (nf, ns, mp, j) n =
      let (f, s, p) = localEffects n in (nf && f, ns && s, mp && p, j || n.op == OpJump)

public export
makeMaskedIntConst : Nat -> Integer -> LlvmVal
makeMaskedIntConst bw raw =
  let m = pow2Nat bw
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
  in if lo == hi || (bits < 64 && hi >= pow2Nat bits)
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
emitBr : EmitCtx s -> STBlock s -> ST s ()
emitBr ctx dst = emitTermWithSuccs ctx ("br label " ++ dst.labelRef) [dst]

public export
emitBrLoopMd : EmitCtx s -> STBlock s -> Nat -> ST s ()
emitBrLoopMd ctx dst mdId =
  emitTermWithSuccs ctx ("br label " ++ dst.labelRef ++ ", !llvm.loop !" ++ show mdId) [dst]

public export
emitCondBr : EmitCtx s -> LlvmVal -> STBlock s -> STBlock s -> ST s ()
emitCondBr ctx c t f =
  emitTermWithSuccs ctx ("br i1 " ++ c.repr ++ ", label " ++ t.labelRef ++ ", label " ++ f.labelRef) [t, f]

public export
emitSwitch : EmitCtx s -> LlvmVal -> STBlock s -> List (LlvmVal, STBlock s) -> ST s ()
emitSwitch ctx scrut defBB arms =
  let armLines = map (\(cv, bb) => "    " ++ showLlvmTy cv.ty ++ " " ++ cv.repr ++ ", label " ++ bb.labelRef) arms
      pfx  = "switch " ++ showLlvmTy scrut.ty ++ " " ++ scrut.repr ++ ", label " ++ defBB.labelRef
      scs  = defBB :: map Builtin.snd arms
      body = case armLines of
               [] => pfx ++ " []"
               xs => pfx ++ " [\n" ++ fastUnlines xs ++ "  ]"
  in emitTermWithSuccs ctx body scs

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

-- The ABI belongs to the selected declaration, never its spelling.
export
data RuntimeFn : (0 mod : ModCtx s) -> Type where
  Registered : ExternDecl -> RuntimeFn mod

invoke : EmitCtx s -> Transfer -> CallConv -> LlvmTy -> String -> String -> List String -> ST s LlvmVal
invoke ctx transfer cc rt attrs ref args =
  let verb = case transfer of
               ReplaceFrame => "musttail call "
               RetainFrame => "call "
      ra = if attrs == "" then "" else attrs ++ " "
      rhs = verb ++ showCC ctx.mod.opts.target.hw cc ++ ra ++ showLlvmTy rt ++ " " ++ ref
            ++ "(" ++ fastJoinBy ", " args ++ ")"
  in case rt of
    LVoid => do emitLine ctx rhs; pure unitVal
    _ => do r <- freshReg ctx "c"; emitLine ctx (r ++ " = " ++ rhs); pure (mkReg rt r)

export
emitRuntime : (ctx : EmitCtx s) -> RuntimeFn ctx.mod -> List LlvmVal -> ST s LlvmVal
emitRuntime ctx (Registered d) values = do
  Just args <- pure (render d.params values)
    | Nothing => do recordHelperError ctx.mod d.name; pure unitVal
  invoke ctx RetainFrame d.cc d.retTy d.retAttrs (llvmGlobalRef d.name) args
  where
    render : List (LlvmTy, String) -> List LlvmVal -> Maybe (List String)
    render [] [] = Just []
    render ((t,a) :: ts) (v :: vs) = do
      guard (t == v.ty)
      let arg = if a == "" then showTypedVal v else showLlvmTy t ++ " " ++ a ++ " " ++ v.repr
      pure (arg :: !(render ts vs))
    render _ _ = Nothing

export
emitWorker : EmitCtx s -> Transfer -> FnEmitSig -> List LlvmVal -> ST s LlvmVal
emitWorker ctx transfer fn args =
  invoke ctx transfer fn.cc fn.retTy "" fn.globalRef (map showTypedVal args)

public export
data ReleaseTarget = FullRelease Nat ReleaseKind | ChildRelease Nat

export
releaseABI : ReleaseKind -> (CallConv, List (LlvmTy, String))
releaseABI (RelStepped _) = (CCTail, [(lPtr, cellArgAttrs 8), (lI64, "")])
releaseABI _ = (CCC, [(lPtr, cellArgAttrs 8)])

export
emitReleaseCall : EmitCtx s -> ReleaseTarget -> LlvmVal -> ST s ()
emitReleaseCall ctx target val =
  let (ref, cc, args) = case target of
        ChildRelease sid => (sumReleaseChildName sid, CCC, [val])
        FullRelease sid kind => (sumReleaseName sid, fst (releaseABI kind),
                                   if isSteppedKind kind then [val, ci64 0] else [val])
  in ignore (invoke ctx RetainFrame cc lVoid "" (llvmGlobalRef ref) (map showTypedVal args))

public export
data ResumeTarget = ResumeRelease Nat | ResumePop

resumeVoid : EmitCtx s -> String -> List LlvmVal -> ST s ()
resumeVoid ctx ref args = do
  _ <- invoke ctx ReplaceFrame CCTail lVoid "" ref (map showTypedVal args)
  emitRetVoid ctx

export
emitMustTailVoid : EmitCtx s -> ResumeTarget -> List LlvmVal -> ST s ()
emitMustTailVoid ctx target = resumeVoid ctx (llvmGlobalRef (case target of
  ResumeRelease sid => sumReleaseName sid
  ResumePop => sccPopName))

export
emitMustTailIndirectVoid : EmitCtx s -> LlvmVal -> List LlvmVal -> ST s ()
emitMustTailIndirectVoid ctx fp = resumeVoid ctx fp.repr

export
emitIntrinsic : EmitCtx s -> String -> LlvmTy -> List LlvmVal -> ST s LlvmVal
emitIntrinsic ctx nm rt args = do
  declareExtern ctx.mod (MkExternDecl nm "" "" rt (map (\v => (v.ty, "")) args) False CCC)
  invoke ctx RetainFrame CCC rt "" (llvmGlobalRef nm) (map showTypedVal args)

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
  define <- defineFn mod tier noInline []
  (dbgHdr, dbgLoc) <- attachFnDebug mod name name Nothing
  let (pStrs, argVals) = mkP 0 params
      hdr = define ("internal dso_local "
            ++ showCC mod.opts.target.hw cc ++ (if retAttrs == "" then "" else retAttrs ++ " ")
            ++ showLlvmTy retTy ++ " " ++ llvmGlobalRef name
            ++ "(" ++ fastJoinBy ", " pStrs ++ ")") dbgHdr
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
  addPhiIncoming pid ev pre
  addPhiIncoming pid tv te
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
  addPhiIncoming pid tv te
  addPhiIncoming pid fv fe
  pure pv

-- A provider carries the signedness checked before physical erasure.
export
emitProvider : (ctx : EmitCtx s) -> (0 key : String) -> (0 ts : List Ty) -> (0 out : Ty) ->
               (leaf : RustLeaf) -> (0 selected : parseRustCall ctx.mod.opts.rustImports key ts out = Right leaf) ->
               List LlvmVal -> ST s LlvmVal
emitProvider ctx _ _ _ leaf _ args = do
  let (result, ext) = rustReturn leaf
      physical = llvmTy ctx.mod.layouts
      rt = if result == TUnit then lVoid else physical result
      ps = map (\(t, e) => (physical t, extend e)) (rustParams leaf)
      fn = MkExternDecl leaf.symbol (extend ext) "nounwind" rt ps True CCC
  declareExtern ctx.mod fn
  emitRuntime ctx (Registered fn) args
  where
    extend : RustExtension -> String
    extend RustPlain = ""
    extend RustSignExt = "signext"
    extend RustZeroExt = "zeroext"

-- Only runtime declarations acquire the platform's extension attributes.
export
declRtFull : (mod : ModCtx s) -> String -> LlvmTy -> String -> List (LlvmTy, String) ->
             LlvmMemEff -> Bool -> Bool -> String -> ST s (RuntimeFn mod)
declRtFull mod name rt ra ps eff noRet cold extra = do
  let tp = mod.opts.target
      small = tp.isDarwin || hwBackend tp.hw == BackendWasm64
      attrs = \ty, a => case ty of
        LInt 1 => if small then extend a else a
        LInt 8 => if small || isX86Target tp.targetId then extend a else a
        _ => a
      access = showMemEff eff
      flags = fmtAttrs [(True, "nounwind"), (eff /= EffDefault && not noRet, "willreturn nofree nosync"),
                        (access /= "", access), (noRet, "noreturn"), (cold, "cold"), (extra /= "", extra)]
      fn = MkExternDecl name (attrs rt ra) flags rt (map (\(t,a) => (t,attrs t a)) ps) True CCC
  Registered fn <$ declareExtern mod fn
  where
    extend : String -> String
    extend "" = "zeroext"
    extend a = "zeroext " ++ a

export
declRt : (mod : ModCtx s) -> String -> LlvmTy -> List LlvmTy -> LlvmMemEff -> Bool -> Bool -> Bool -> ST s (RuntimeFn mod)
declRt mod nm rt ats me nr c fa =
  declRtFull mod nm rt (if fa then "noalias nonnull align 8" else "") (map (\t => (t, "")) ats) me nr c ""

export
declStrLenRt : (mod : ModCtx s) -> String -> ST s (RuntimeFn mod)
declStrLenRt mod nm =
  declRtFull mod nm lI64 "range(i64 0, 9223372036854775808)"
    [(lPtr, "nonnull readonly align 8 dereferenceable(24) captures(none)")]
    EffArgMemRead False False ""

export
rtStrBytesLen : (mod : ModCtx s) -> ST s (RuntimeFn mod)
rtStrBytesLen mod = declStrLenRt mod "idris_rt_str_bytes_length"

export
rtStrLen : (mod : ModCtx s) -> ST s (RuntimeFn mod)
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
atomConstant : EmitCtx s -> UOpId -> SumLayoutInfo -> CtorLayout -> ST s LlvmVal
atomConstant ctx u si cl = do
  let mod = ctx.mod
      sumId = si.sumId
      ctorId = cl.ctorId
      payload = failEmitVal ctx (ErrTypeMismatch u (TCRNonNullaryAtom (TSum sumId) (cast ctorId)))
  case si.repr of
    SLZeroWord => pure unitVal
    SLPureEnum nc => pure (mkConstInt (enumBits nc) (cast ctorId))
    SLNullPtrOption _ _ _ pty => pure (nullOptionVal pty)
    SLScalarNiche _ _ _ _ nw hi => pure (mkConstInt (widthBits nw) hi)
    SLScalarEither _ _ _ _ _ _ _ => payload
    SLBitPacked _ _ _ => payload
    SLInlineOption _ _ _ _ => pure (mkConst (llvmTy mod.layouts (TSum sumId)) "zeroinitializer")
    SLInlineProd _ _ => payload
    SLInlineEither _ _ _ _ _ => payload
    SLPtrNiche _ _ => pure (if ctorId == 0 then nullPtr
                             else mkConst lPtr ("inttoptr (i64 " ++ show ctorId ++ " to ptr)"))
    SLSingle => payload
    SLTagged => do
      mInner <- lookupSumEntry mod.atomPool sumId
      inner <- case mInner of
                 Just t  => pure t
                 Nothing => do t <- newSTNatMap (the Nat 4); putSumEntry mod.atomPool sumId t; pure t
      mGv <- lookupNatMap inner ctorId
      case mGv of
        Just gv => pure (mkConst lPtr (llvmGlobalRef gv))
        Nothing => do
          let gv = "__idris_atom_s" ++ show sumId ++ "_c" ++ show ctorId
          addGlobal mod (llvmGlobalRef gv ++ " = private unnamed_addr constant " ++ staticHeaderConst ctorId ++ ", align 8")
          insertNatMap inner ctorId gv
          pure (mkConst lPtr (llvmGlobalRef gv))

public export
emitAtomConstant : EmitCtx s -> UOpId -> Nat -> Nat -> ST s LlvmVal
emitAtomConstant ctx u sid cid = do
  let Just (si, cl) = sumCtor ctx.mod.layouts sid cid
    | _ => failEmitVal ctx (ErrTypeMismatch u (TCRUnknownCtor (TSum sid) (cast cid)))
  ifST (ctorIsAtom cl) (atomConstant ctx u si cl)
    (failEmitVal ctx (ErrTypeMismatch u (TCRNonNullaryAtom (TSum sid) (cast cid))))

public export
emitStaticCellConstant : ModCtx s -> CtorLayout -> List LlvmVal -> ST s LlvmVal
emitStaticCellConstant mod cl fieldVals = do
  uid <- freshUnique mod
  let row = slotsOf fieldVals
      (tys, vals, cur) = foldl (pack row) ([< "{ i32, i32 }"], [< staticHeaderConst cl.ctorId], 8) (ctorFields cl)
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

    pack : UOp.Pass.InlineGraph.Slots LlvmVal -> (SnocList String, SnocList String, Nat) ->
           FieldSlot -> (SnocList String, SnocList String, Nat)
    pack row acc@(ts, vs, c) s =
      if s.byteSize == 0 then acc else case slotAt s.logicalIdx row of
        Nothing => acc
        Just fv =>
          let (ts1, vs1) = padTo s.byteOffset c ts vs
              ty = showLlvmTy fv.ty
          in (ts1 :< ty, vs1 :< (ty ++ " " ++ fv.repr), s.byteOffset + s.byteSize)
