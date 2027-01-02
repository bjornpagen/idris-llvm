-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| LLVM 24 type/layout facts, attribute builders, flat `Linear.ST` instruction
||| and structured control-flow emitters, runtime ABI declarations, and static
||| constant pools.
module UOp.Emit.LLVM.Constants

import Array
import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Literal
import UOp.Types
import UOp.Pass.Graph
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Shard
import UOp.Emit.LLVM.Types

%hide Prelude.(>>)
%default total

-- 1. Layout Size/Alignment, Type Facts, and Function Attribute Builders

public export
cellArgAttrs : Nat -> String
cellArgAttrs d = fmtAttrs [(True, "nonnull align 8"), (d > 0, "dereferenceable(" ++ show d ++ ")")]

||| Opens the definition of a function, given its signature and metadata.
||| Only this writes a program's definitions, so LLVM reports every frame.
export
defineFn : ModCtx s -> String -> FnOptTier -> Bool -> List (Bool, String) -> ST s (String -> String -> String)
defineFn mod symName tier noInline extra = do
  recordDefinedSym mod symName
  group <- internAttrGroup mod (fmtAttrs ((True, mod.targetBaseAttrs) :: tierFnAttrs tier noInline ++ extra))
  pure (\signature, metadata =>
    "define " ++ signature ++ maybe "" (\g => " #" ++ show g) group ++ metadata ++ " {")

public export
makeMaskedIntConst : Nat -> Integer -> LlvmVal
makeMaskedIntConst bw raw =
  let m = pow2Nat bw
      r = raw `mod` m
  in mkConstInt bw (if r < 0 then r + m else r)

-- 2. Low-Level LLVM 24 Instruction Builders

public export gep8Signed : EmitCtx s -> LlvmVal -> Integer -> ST s LlvmVal
gep8Signed _   p 0   = pure p
gep8Signed ctx p off = do
  r <- freshReg ctx "gep"
  emitLine ctx (r ++ " = getelementptr inbounds i8, ptr " ++ p.repr ++ ", i64 " ++ show off)
  pure (mkReg lPtr r)

public export gep8 : EmitCtx s -> LlvmVal -> Nat -> ST s LlvmVal
gep8 ctx p off = gep8Signed ctx p (cast off)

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
loadDecorated : EmitCtx s -> Ty -> LlvmVal -> Nat -> Nat -> Bool -> Bool -> ST s LlvmVal
loadDecorated ctx ty p off al isInv attachPtr = case resolvePhysTy ctx.mod.physSums ty of
  Left err => failEmitVal ctx err
  Right (lty, pf) =>
    let inv = if isInv then ["!invariant.group !0"] else []
    in case lty of
      LPtr =>
        if not attachPtr then emitLoadRaw ctx lty p off al inv
        else do
          let nn = if pf.nonNull then ["!nonnull !0"] else []
          am <- if pf.align > 1
                  then do m <- internMd ctx.mod ("!{i64 " ++ show pf.align ++ "}"); pure ["!align !" ++ show m]
                  else pure []
          emitLoadRaw ctx lty p off al (inv ++ nn ++ am)
      LInt bw => case intRangeForTy ctx.mod.layouts ty of
        Just (w, hi) => if widthBits w == bw then loadWithRange ctx lty p off al isInv bw 0 hi else emitLoadRaw ctx lty p off al inv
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

-- Emit a call using only required ABI attributes,
-- never declaration-only attributes (`allocptr`, `readonly`, `captures(none)`, etc.).
invoke : EmitCtx s -> Transfer -> CallConv -> RetAbi -> String -> List String -> String -> ST s LlvmVal
invoke ctx transfer cc ret ref args site =
  let verb = case transfer of
               ReplaceFrame => "musttail call "
               RetainFrame  => "call "
      rhs  = verb ++ showCC ctx.mod.opts.target.hw cc ++ formatCallRet ret ++ " " ++ ref
             ++ "(" ++ fastJoinBy ", " args ++ ")" ++ site
  in case ret.ty of
    LVoid => do emitLine ctx rhs; pure unitVal
    _     => do r <- freshReg ctx "c"; emitLine ctx (r ++ " = " ++ rhs); pure (mkReg ret.ty r)

checkCallArgs : List ParamAbi -> List LlvmVal -> Maybe (List String)
checkCallArgs [] [] = Just []
checkCallArgs (p :: ps) (v :: vs) = case formatCallArg p v of
  Left ()   => Nothing
  Right arg => (arg ::) <$> checkCallArgs ps vs
checkCallArgs _ _ = Nothing

invokeChecked : EmitCtx s -> Transfer -> CallConv -> RetAbi -> String -> String ->
                List ParamAbi -> List LlvmVal -> String -> ST s LlvmVal
invokeChecked ctx transfer cc ret errName ref params values site = do
  Just args <- pure (checkCallArgs params values)
    | Nothing => do recordHelperError ctx.mod errName; pure unitVal
  invoke ctx transfer cc ret ref args site

runtimeCall : (ctx : EmitCtx s) -> RuntimeFn ctx.mod -> List LlvmVal -> String -> ST s LlvmVal
runtimeCall ctx (Registered d) =
  invokeChecked ctx RetainFrame d.cc d.ret d.name (llvmGlobalRef d.name) d.params

export
emitRuntime : (ctx : EmitCtx s) -> RuntimeFn ctx.mod -> List LlvmVal -> ST s LlvmVal
emitRuntime ctx fn values = runtimeCall ctx fn values ""

callWorker : (ctx : EmitCtx s) -> Transfer -> FnEmitSig ctx.mod.uir -> List LlvmVal -> String -> ST s LlvmVal
callWorker ctx transfer fn values =
  invokeChecked ctx transfer fn.cc fn.ret fn.graph.fnName fn.globalRef (map (.abi) fn.params) values

export
emitWorker : (ctx : EmitCtx s) -> FnEmitSig ctx.mod.uir -> List LlvmVal -> ST s LlvmVal
emitWorker ctx fn values = callWorker ctx RetainFrame fn values ""

-- The constructor which replaces a shared parent retains its ordinary call.
export
emitDirect : (fc : FnCtx s) -> UOpId -> FnEmitSig fc.emit.mod.uir -> List LlvmVal -> ST s LlvmVal
emitDirect fc uid fn values = callWorker fc.emit RetainFrame fn values $ case fn.optTier of
  OptNested caller site => if fc.fg.fnId == caller && uid == site then " alwaysinline" else ""
  _ => ""

-- Only the stack model's decision on this caller and callee can replace
-- a frame. The call and return are emitted together.
export
emitTailReturn : (fc : FnCtx s) -> FnEmitSig fc.emit.mod.uir -> List LlvmVal -> ST s ()
emitTailReturn fc callee values = do
  let transfer = tailTransfer fc.emit.mod.opts.target.hw fc.emit.mod.sumOrder (returnSite True)
                              fc.fnSig.cc callee.cc fc.fg.retTy callee.graph.retTy
  res <- callWorker fc.emit transfer callee values ""
  case callee.ret.ty of
    LVoid => emitRetVoid fc.emit
    _     => emitRet fc.emit res

public export
data ReleaseTarget = FullRelease Nat ReleaseKind | ChildRelease Nat

export
releaseABI : ReleaseKind -> (CallConv, List ParamAbi)
releaseABI (RelStepped _) = (CCTail, [MkAbiSlot lPtr ExtNone (cellArgAttrs 8), plainAbi lI64])
releaseABI _              = (CCC, [MkAbiSlot lPtr ExtNone (cellArgAttrs 8)])

export
emitReleaseCall : EmitCtx s -> ReleaseTarget -> LlvmVal -> ST s ()
emitReleaseCall ctx target val = case target of
  ChildRelease sid =>
    let (_, ps) = releaseABI RelAcyclic
        ref = sumReleaseChildName sid
    in ignore (invokeChecked ctx RetainFrame CCC (plainAbi lVoid) ref (llvmGlobalRef ref) ps [val] "")
  FullRelease sid kind =>
    let (cc, ps) = releaseABI kind
        ref = sumReleaseName sid
        vals = if isSteppedKind kind then [val, ci64 0] else [val]
    in ignore (invokeChecked ctx RetainFrame cc (plainAbi lVoid) ref (llvmGlobalRef ref) ps vals "")

public export
data ResumeTarget = ResumeRelease Nat | ResumePop

resumeVoid : EmitCtx s -> String -> List LlvmVal -> ST s ()
resumeVoid ctx ref values = do
  let (cc, steppedParams) = releaseABI (RelStepped 0)
  ignore (invokeChecked ctx ReplaceFrame cc (plainAbi lVoid) ref ref steppedParams values "")
  emitRetVoid ctx

export
emitMustTailVoid : EmitCtx s -> ResumeTarget -> List LlvmVal -> ST s ()
emitMustTailVoid ctx target = resumeVoid ctx (llvmGlobalRef (case target of
  ResumeRelease sid => sumReleaseName sid
  ResumePop => sccPopName))

export
emitMustTailIndirectVoid : EmitCtx s -> LlvmVal -> List LlvmVal -> ST s ()
emitMustTailIndirectVoid ctx fp = resumeVoid ctx fp.repr

||| Closed LLVM intrinsic table: every intrinsic carries checked parameter
||| and return types so arbitrary intrinsic strings cannot bypass ABI checks.
public export
data LlvmIntrinsic
  = IntrLaunderInvGroup
  | IntrMemsetZero
  | IntrMath String Nat LlvmTy
  | IntrOvfI64 String            -- e.g. "sadd", "ssub", "smul" -> { i64, i1 }
  | IntrBitCount Bool LlvmTy     -- True = ctlz, False = cttz
  | IntrBswap LlvmTy
  | IntrFshl LlvmTy

intrinsicDecl : LlvmIntrinsic -> ExternDecl
intrinsicDecl IntrLaunderInvGroup =
  MkExternDecl "llvm.launder.invariant.group.p0" (plainAbi lPtr) [plainAbi lPtr] "" False CCC
intrinsicDecl IntrMemsetZero =
  MkExternDecl "llvm.memset.p0.i64" (plainAbi lVoid)
    [MkAbiSlot lPtr ExtNone "writeonly captures(none)", plainAbi lI8, plainAbi lI64, MkAbiSlot lI1 ExtNone "immarg"]
    "" False CCC
intrinsicDecl (IntrMath op arity ty) =
  MkExternDecl ("llvm." ++ op ++ "." ++ llvmIntrSuffix ty) (plainAbi ty) (replicate arity (plainAbi ty)) "" False CCC
intrinsicDecl (IntrOvfI64 op) =
  MkExternDecl ("llvm." ++ op ++ ".with.overflow.i64") (plainAbi (LStruct False [lI64, lI1]))
    [plainAbi lI64, plainAbi lI64] "" False CCC
intrinsicDecl (IntrBitCount isLz ty) =
  MkExternDecl ("llvm." ++ (if isLz then "ctlz" else "cttz") ++ "." ++ llvmIntrSuffix ty) (plainAbi ty)
    [plainAbi ty, plainAbi lI1] "" False CCC
intrinsicDecl (IntrBswap ty) =
  MkExternDecl ("llvm.bswap." ++ llvmIntrSuffix ty) (plainAbi ty) [plainAbi ty] "" False CCC
intrinsicDecl (IntrFshl ty) =
  MkExternDecl ("llvm.fshl." ++ llvmIntrSuffix ty) (plainAbi ty) (replicate 3 (plainAbi ty)) "" False CCC

export
emitIntrinsicCall : EmitCtx s -> LlvmIntrinsic -> List LlvmVal -> ST s LlvmVal
emitIntrinsicCall ctx intr values = do
  let d = intrinsicDecl intr
  declareExtern ctx.mod d
  emitRuntime ctx (Registered d) values

public export
emitLaunderInvGroup : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitLaunderInvGroup ctx p = emitIntrinsicCall ctx IntrLaunderInvGroup [p]

public export
emitMemSetZero : EmitCtx s -> LlvmVal -> LlvmVal -> Nat -> ST s ()
emitMemSetZero ctx dst len al = do
  let d = intrinsicDecl IntrMemsetZero
  declareExtern ctx.mod d
  if dst.ty /= lPtr || len.ty /= lI64
    then recordHelperError ctx.mod d.name
    else let alAttr = if al > 1 then " align " ++ show al else ""
         in emitLine ctx ("call void @llvm.memset.p0.i64(ptr" ++ alAttr ++ " " ++ dst.repr
                          ++ ", i8 0, i64 " ++ len.repr ++ ", i1 false)")

-- 3. Helper Function Emitter & Structured Control-Flow Combinators

export
helperRef : RuntimeFn mod -> String
helperRef (Registered decl) = llvmGlobalRef decl.name

export
emitHelperFn : (mod : ModCtx s) -> String -> LlvmTy -> String -> List ParamAbi -> CallConv -> FnOptTier -> Bool ->
               ((ctx : EmitCtx s) -> (0 _ : ctx.mod = mod) -> List LlvmVal -> ST s ()) -> ST s (RuntimeFn mod)
emitHelperFn mod name retTy retAttrs params cc tier noInline body = do
  define <- defineFn mod name tier noInline []
  (dbgHdr, dbgLoc) <- attachFnDebug mod name name Nothing
  let (ps, argVals) = numberAbiParams params
      retAbi = MkAbiSlot retTy ExtNone retAttrs
      mkHdr  = \link => define (formatFnHeader mod.opts.target.hw link cc retAbi (llvmGlobalRef name) ps) dbgHdr
  withHelperFnBuf mod mkHdr dbgLoc (\subCtx, same => body subCtx same argVals)
  pure (Registered (MkExternDecl name retAbi params "" True cc))

emitBranchPair : EmitCtx s -> LlvmVal -> String -> ST s () -> Maybe (ST s ()) -> ST s ()
emitBranchPair ctx c tag tFn eFn = do
  t <- mkBB ctx (tag ++ ".t"); d <- mkBB ctx (tag ++ ".d")
  e <- maybe (pure d) (\_ => mkBB ctx (tag ++ ".f")) eFn
  emitCondBr ctx c t e
  setInsertPoint ctx t; tFn; unlessST !(hasTerminator ctx) (emitBr ctx d)
  whenJustST eFn (\f => do setInsertPoint ctx e; f; unlessST !(hasTerminator ctx) (emitBr ctx d))
  setInsertPoint ctx d

public export emitIfTrue : EmitCtx s -> LlvmVal -> String -> ST s () -> ST s ()
emitIfTrue ctx c tag tFn = emitBranchPair ctx c tag tFn Nothing

public export emitIfElse : EmitCtx s -> LlvmVal -> String -> ST s () -> ST s () -> ST s ()
emitIfElse ctx c tag tFn eFn = emitBranchPair ctx c tag tFn (Just eFn)

emitBranchVal : EmitCtx s -> LlvmVal -> String -> ST s LlvmVal -> Either LlvmVal (ST s LlvmVal) -> ST s LlvmVal
emitBranchVal ctx c tag tFn eSide = do
  pre <- getInsertBlock ctx; t <- mkBB ctx (tag ++ ".t"); d <- mkBB ctx (tag ++ ".d")
  (ev, eEnd) <- case eSide of
    Left v => emitCondBr ctx c t d >> pure (v, pre)
    Right eFn => do
      e <- mkBB ctx (tag ++ ".f"); emitCondBr ctx c t e
      setInsertPoint ctx e; fv <- eFn; fe <- getInsertBlock ctx; emitBr ctx d
      pure (fv, fe)
  setInsertPoint ctx t; tv <- tFn; te <- getInsertBlock ctx; emitBr ctx d
  setInsertPoint ctx d; (pid, pv) <- createPhi ctx tv.ty tag
  addPhiIncoming pid tv te; addPhiIncoming pid ev eEnd; pure pv

public export emitIfValue : EmitCtx s -> LlvmVal -> LlvmVal -> String -> ST s LlvmVal -> ST s LlvmVal
emitIfValue ctx c ev tag tFn = emitBranchVal ctx c tag tFn (Left ev)

public export emitIfElseValue : EmitCtx s -> LlvmVal -> String -> ST s LlvmVal -> ST s LlvmVal -> ST s LlvmVal
emitIfElseValue ctx c tag tFn eFn = emitBranchVal ctx c tag tFn (Right eFn)

-- A provider carries the signedness checked before physical erasure.
-- Parameter LLVM types are already validated by `MemoStr.rustArgList`.
export
rtFnAttrs : MemEffect -> Bool -> Bool -> String -> String
rtFnAttrs eff noRet cold extra =
  let spaced = \s => if s == "" then "" else " " ++ s
  in "nounwind" ++ (if eff /= MemWrite && not noRet then " willreturn nofree nosync" else "")
     ++ spaced (showMemEff eff) ++ (if noRet then " noreturn" else "")
     ++ (if cold then " cold" else "") ++ spaced extra

-- Only runtime declarations acquire the platform's extension attributes.
-- Small integers (`i1`, `i8`, `i16`) retain `zeroext` on declarations AND calls;
-- declaration-only attrs (`declAttrs`) stay strictly on declarations.
export
declRtFull : (mod : ModCtx s) -> String -> LlvmTy -> String -> List (LlvmTy, String) ->
             MemEffect -> Bool -> Bool -> String -> ST s (RuntimeFn mod)
declRtFull mod name rt ra ps eff noRet cold extra = do
  let extFor : LlvmTy -> AbiExt
      extFor (LInt bw) = if bw == 1 || bw == 8 || bw == 16 then ExtZExt else ExtNone
      extFor _         = ExtNone
      flags  = rtFnAttrs eff noRet cold extra
      fn     = MkExternDecl name (MkAbiSlot rt (extFor rt) ra) (map (\(t, a) => MkAbiSlot t (extFor t) a) ps) flags True CCC
  Registered fn <$ declareExtern mod fn

declRt : (mod : ModCtx s) -> String -> LlvmTy -> List LlvmTy -> MemEffect -> Bool -> Bool -> Bool -> ST s (RuntimeFn mod)
declRt mod nm rt ats me nr c fa =
  declRtFull mod nm rt (if fa then "noalias nonnull align 8" else "") (map (\t => (t, "")) ats) me nr c ""

-- OrderedOutcome is a C-layout aggregate returned indirectly on every
-- supported native target. The call and declaration need the same sret.
public export
orderedOutcome : LlvmTy
orderedOutcome = LStruct False [lI32, lI32, lI64, lPtr, lI32, lI64, lPtr, lI64]

orderedCall : (mod : ModCtx s) -> String -> List LlvmTy -> ST s (RuntimeFn mod)
orderedCall mod name params = do
  let out = MkAbiSlot lPtr (ExtSRet orderedOutcome) "align 8"
      fn  = MkExternDecl name (plainAbi lVoid) (out :: map plainAbi params) "nounwind" True CCC
  Registered fn <$ declareExtern mod fn

||| Closed runtime symbol table: one canonical declaration per `idris_rt_*` and
||| `idris_wasm_*` entry prevents attribute drift and `ErrDuplicateLabel` collisions
||| (e.g. `idris_rt_str_scalar_bytes` across `MemoStr` and `ExtSym`).
public export
data RtSym
  = RtStart Bool           -- True = checked
  | RtExit
  | RtAllocCell
  | RtFreeToken | RtFreeMaybeToken | RtFreeStr | RtFreeSized
  | RtFramePush | RtFrameTop | RtFramePop | RtFreeSpine
  | RtIncCell | RtUnshare | RtIsUnique | RtLastCell | RtLastMaybeCell | RtCafEnter
  | RtStrAlloc | RtStrGrow | RtStrFreeze | RtStrPutStr | RtStrPutChar
  | RtStrPutS | RtStrPutU | RtStrPutF64 | RtStrPutBig
  | RtStrBytesLen | RtStrLen | RtStrScalarBytes | RtStrScalarAt
  | RtTextBytesS | RtTextBytesU | RtTextBytesF64 | RtTextBytesBig
  | RtBigFromInt Bool | RtBigToInt | RtToInt | RtBigCmp
  | RtBigAddSlow | RtBigSubSlow | RtBigMulSlow
  | RtBigNegSlow | RtBigPredSlow | RtNatFromBigSlow | RtBigToIntSlow
  | RtCrashMsg | RtCrashOp | RtCrashAt
  | RtWasmOperation | RtWasmWord | RtWasmText | RtWasmBuffer
  | RtWasmReadVariant | RtWasmWriteVariant | RtWasmReady
  | RtWasmReply | RtWasmReplyText | RtWasmReplyBuffer
  | RtOrderedOpen | RtOrderedAddress | RtOrderedFinish | RtOrderedClose
  | RtOrderedAttach | RtOrderedNext | RtOrderedLeave

export
declRtSym : (mod : ModCtx s) -> RtSym -> ST s (RuntimeFn mod)
declRtSym mod sym =
  let chk = mod.opts.checkedRuntime
      isWasm = hwBackend mod.opts.target.hw == BackendWasm64
      rt     = \nm, r, ps => declRt mod nm r ps MemWrite False False False
      pureRt = \nm, r, ps, me => declRt mod nm r ps me False False False
      slow1  = \nm => declRt mod nm lI64 [lI64] MemWrite False True False
      slow2  = \nm => declRt mod nm lI64 [lI64, lI64] MemWrite False True False
      putFn  = \nm, t => rt nm lI64 [lPtr, lI64, t]
      freeFn = \nm, nn, szs =>
        declRtFull mod nm lVoid "" ((lPtr, (if nn then "nonnull " else "") ++ "align 8" ++ (if chk then "" else " allocptr")) :: szs)
          MemWrite False False (if chk then "" else "allockind(\"free\") \"alloc-family\"=\"idris_rt_cell\"")
      strLen = \nm => declRtFull mod nm lI64 "range(i64 0, 9223372036854775808)"
        [(lPtr, "nonnull readonly align 8 dereferenceable(24) captures(none)")] MemArgMemRead False False ""
      crash  = \nm, ps => declRt mod nm lVoid ps MemWrite True True False
  in case sym of
    RtStart isChk      => declRt mod (if isChk then "idris_rt_start_checked" else "idris_rt_start") lVoid [lPtr, lI32, lPtr] MemWrite True False False
    RtExit             => declRt mod "idris_rt_exit" lVoid [lI8] MemWrite True False False
    RtOrderedOpen    => orderedCall mod "idris_rt_ordered_open" [lPtr, lPtr, lI32, lI32, lI32]
    RtOrderedAddress => orderedCall mod "idris_rt_ordered_address" [lPtr, lI32, lI32, lPtr, lI32, lI64]
    RtOrderedFinish  => orderedCall mod "idris_rt_addressed_finish" [lPtr]
    RtOrderedClose   => orderedCall mod "idris_rt_ordered_close" [lPtr]
    RtOrderedAttach  => rt "idris_rt_ordered_attach" lPtr [lPtr]
    RtOrderedNext    => rt "idris_rt_ordered_next" lPtr [lPtr]
    RtOrderedLeave   => rt "idris_rt_ordered_leave" lVoid [lPtr]
    RtAllocCell        => declRt mod "idris_rt_cell" lPtr [lI64] MemWrite False False True
    RtFreeToken        => freeFn "idris_rt_free_token" True []; RtFreeMaybeToken => freeFn "idris_rt_free_maybe_token" False []
    RtFreeStr          => declRtFull mod "idris_rt_free_str" lVoid "" [(lPtr, "nonnull align 8")] MemWrite False False ""
    RtFreeSized        => freeFn "idris_rt_free_sized" True [(lI64, "")]
    RtFramePush        => rt "idris_rt_frame_push" lPtr [lI64]; RtFrameTop => rt "idris_rt_frame_top" lPtr []
    RtFramePop         => rt "idris_rt_frame_pop" lVoid [lI64]; RtFreeSpine => rt "idris_rt_free_spine" lVoid [lPtr, lI64, lI64]
    RtIncCell          => declRtFull mod "idris_rt_inc_cell" lVoid "" [(lPtr, "nonnull align 8 captures(none)")] MemWrite False False "willreturn nofree nosync memory(argmem: readwrite)"
    RtUnshare          => declRtFull mod "idris_rt_unshare" lVoid "" [(lPtr, "nonnull align 8 captures(none)")] MemWrite False False "willreturn nofree nosync memory(argmem: readwrite)"
    RtIsUnique         => declRtFull mod "idris_rt_is_unique" lI1 "" [(lPtr, "nonnull align 8 captures(none)")] MemArgMemRead False False ""
    RtLastCell         => declRtFull mod "idris_rt_last_cell" lI1 "" [(lPtr, "nonnull align 8 captures(none)")] MemWrite False False "willreturn nofree nosync memory(argmem: readwrite)"
    RtLastMaybeCell    => declRtFull mod "idris_rt_last_maybe_cell" lI1 "" [(lPtr, "align 8 captures(none)")] MemWrite False False "willreturn nofree nosync memory(argmem: readwrite)"
    RtCafEnter         => rt "idris_rt_caf_enter" lI1 [lPtr]
    RtStrAlloc         => declRt mod "idris_rt_str_alloc" lPtr [lI64, lI64] MemWrite False False True
    RtStrGrow          => declRt mod "idris_rt_str_grow" lPtr [lPtr, lI64] MemWrite False True False
    RtStrFreeze        => rt "idris_rt_str_freeze" lPtr [lPtr, lI64, lI64]
    RtStrPutStr        => putFn "idris_rt_str_put_str" lPtr; RtStrPutChar => putFn "idris_rt_str_put_char" lI32
    RtStrPutS          => putFn "idris_rt_str_put_s" lI64; RtStrPutU => putFn "idris_rt_str_put_u" lI64
    RtStrPutF64        => putFn "idris_rt_str_put_f64" lF64; RtStrPutBig => putFn "idris_rt_str_put_big" lI64
    RtStrBytesLen      => strLen "idris_rt_str_bytes_length"; RtStrLen => strLen "idris_rt_str_length"
    RtStrScalarBytes   => declRtFull mod "idris_rt_str_scalar_bytes" lI64 "" [(lI32, "range(i32 0, 1114112)")] MemNone False False ""
    RtStrScalarAt      => declRtFull mod "idris_rt_str_scalar_at" lI32 "range(i32 0, 1114112)"
                            [(lPtr, "nonnull align 8 dereferenceable(24) readonly captures(none)"), (lI64, "")] MemArgMemRead False False ""
    RtTextBytesS       => pureRt "idris_rt_text_bytes_s" lI64 [lI64] MemNone; RtTextBytesU => pureRt "idris_rt_text_bytes_u" lI64 [lI64] MemNone
    RtTextBytesF64     => pureRt "idris_rt_text_bytes_f64" lI64 [lF64] MemNone
    RtTextBytesBig     => pureRt "idris_rt_text_bytes_big" lI64 [lI64] (if isWasm then MemWrite else MemRead)
    RtBigFromInt True  => rt "idris_rt_big_from_int_s" lI64 [lI64]; RtBigFromInt False => rt "idris_rt_big_from_int_u" lI64 [lI64]
    RtBigToInt         => pureRt "idris_rt_big_to_int" lI64 [lI64] MemRead; RtToInt => pureRt "idris_rt_to_int" lI64 [lF64] MemNone
    RtBigCmp           => pureRt "idris_rt_big_cmp" lI32 [lI64, lI64] MemRead
    RtBigAddSlow       => slow2 "idris_rt_big_add_slow"; RtBigSubSlow => slow2 "idris_rt_big_sub_slow"
    RtBigMulSlow       => slow2 "idris_rt_big_mul_slow"; RtBigNegSlow => slow1 "idris_rt_big_neg_slow"
    RtBigPredSlow      => slow1 "idris_rt_big_pred_slow"; RtNatFromBigSlow => slow1 "idris_rt_nat_from_big_slow"
    RtBigToIntSlow     => slow1 "idris_rt_big_to_int_slow"
    RtCrashMsg         => crash "idris_rt_crash_message_at" [lPtr, lPtr]; RtCrashOp => crash "idris_rt_crash_operand_at" [lI32, lI64, lPtr]
    RtCrashAt          => crash "idris_rt_crash_at" [lI32, lPtr]
    RtWasmOperation    => rt "idris_wasm_operation" lI32 [lI32]; RtWasmWord => rt "idris_wasm_word" lI64 [lI32]
    RtWasmText         => rt "idris_wasm_text" lPtr []; RtWasmBuffer => rt "idris_wasm_buffer" lPtr []
    RtWasmReadVariant  => rt "idris_wasm_read_variant" lI64 [lPtr]; RtWasmWriteVariant => rt "idris_wasm_write_variant" lI32 [lPtr, lI64]
    RtWasmReady        => rt "idris_wasm_ready" lI32 []; RtWasmReply => rt "idris_wasm_reply" lI32 [lI64, lI32]
    RtWasmReplyText    => rt "idris_wasm_reply_text" lI32 [lPtr]; RtWasmReplyBuffer => rt "idris_wasm_reply_buffer" lI32 [lPtr]

-- Reuse the canonical `declRtSym` declaration whenever a sealed `idris_rt.r2i`
-- leaf overlaps an internal `RtSym` or `BuiltinSym` / `callBigSlow`, preventing
-- `ErrDuplicateLabel` attribute drift across `emitExtCall` and `emitProvider`.
rtSymByName : String -> Maybe RtSym
rtSymByName "idris_rt_exit"              = Just RtExit
rtSymByName "idris_rt_str_bytes_length"  = Just RtStrBytesLen
rtSymByName "idris_rt_str_length"        = Just RtStrLen
rtSymByName "idris_rt_str_scalar_bytes"  = Just RtStrScalarBytes
rtSymByName "idris_rt_str_scalar_at"     = Just RtStrScalarAt
rtSymByName "idris_rt_str_freeze"        = Just RtStrFreeze
rtSymByName "idris_rt_str_put_str"       = Just RtStrPutStr
rtSymByName "idris_rt_str_put_char"      = Just RtStrPutChar
rtSymByName "idris_rt_str_put_s"         = Just RtStrPutS
rtSymByName "idris_rt_str_put_u"         = Just RtStrPutU
rtSymByName "idris_rt_str_put_f64"       = Just RtStrPutF64
rtSymByName "idris_rt_str_put_big"       = Just RtStrPutBig
rtSymByName "idris_rt_text_bytes_s"      = Just RtTextBytesS
rtSymByName "idris_rt_text_bytes_u"      = Just RtTextBytesU
rtSymByName "idris_rt_text_bytes_f64"    = Just RtTextBytesF64
rtSymByName "idris_rt_text_bytes_big"    = Just RtTextBytesBig
rtSymByName "idris_rt_big_from_int_s"    = Just (RtBigFromInt True)
rtSymByName "idris_rt_big_from_int_u"    = Just (RtBigFromInt False)
rtSymByName "idris_rt_big_to_int"        = Just RtBigToInt
rtSymByName "idris_rt_to_int"            = Just RtToInt
rtSymByName "idris_rt_big_cmp"           = Just RtBigCmp
rtSymByName "idris_rt_big_add_slow"      = Just RtBigAddSlow
rtSymByName "idris_rt_big_sub_slow"      = Just RtBigSubSlow
rtSymByName "idris_rt_big_mul_slow"      = Just RtBigMulSlow
rtSymByName "idris_rt_big_neg_slow"      = Just RtBigNegSlow
rtSymByName "idris_rt_big_pred_slow"     = Just RtBigPredSlow
rtSymByName "idris_rt_nat_from_big_slow" = Just RtNatFromBigSlow
rtSymByName "idris_rt_big_to_int_slow"   = Just RtBigToIntSlow
rtSymByName _                            = Nothing

export
emitProvider : (ctx : EmitCtx s) -> (0 key : String) -> (0 ts : List Ty) -> (0 out : Ty) ->
               (leaf : RustLeaf) -> (0 selected : parseRustCall ctx.mod.opts.rustImports key ts out = Right leaf) ->
               List (LlvmTy, LlvmVal) -> ST s LlvmVal
emitProvider ctx _ _ _ leaf _ typedArgs =
  case (leaf.pkgKind, rtSymByName leaf.symbol) of
    (SealedRuntime, Just sym) =>
      declRtSym ctx.mod sym >>= \fn => emitRuntime ctx fn (map Builtin.snd typedArgs)
    _ => do
      let (result, ext) = rustReturn leaf
      rt <- if result == TUnit then pure (Just lVoid) else case llvmTyChecked ctx.mod result of
        Right lt => pure (Just lt)
        Left err => recordError ctx.mod err >> pure Nothing
      Just rTy <- pure rt | Nothing => pure unitVal
      let roPtr = leaf.mem == MemRead || leaf.mem == MemArgMemRead
          buildParams : List (Ty, RustExtension) -> List (LlvmTy, LlvmVal) -> Maybe (List ParamAbi)
          buildParams [] [] = Just []
          buildParams ((_, e) :: rest) ((lt, _) :: vs) =
            let da = if roPtr && lt == lPtr then "readonly captures(none)" else ""
            in (MkAbiSlot lt (rustExtToAbi e) da ::) <$> buildParams rest vs
          buildParams _ _ = Nothing
      Just ps <- pure (buildParams (rustParams leaf) typedArgs)
        | Nothing => do recordHelperError ctx.mod leaf.symbol; pure unitVal
      let flags   = rtFnAttrs leaf.mem False False ""
          retAttr = if leaf.allocates && rTy == lPtr then "noalias nonnull align 8" else ""
          fn = MkExternDecl leaf.symbol (MkAbiSlot rTy (rustExtToAbi ext) retAttr) ps flags True CCC
      declareExtern ctx.mod fn
      emitRuntime ctx (Registered fn) (map Builtin.snd typedArgs)

-- A dynamic size can fail at runtime. Only a fixed allocation in release
-- mode licenses LLVM to eliminate the call together with its matching free.
public export
data CellBytes = FixedBytes Nat | RuntimeBytes LlvmVal

export
emitAllocCell : EmitCtx s -> CellBytes -> ST s LlvmVal
emitAllocCell ctx size = do
  fn <- declRtSym ctx.mod RtAllocCell
  let (bytes, site) = case size of
        RuntimeBytes v => (v, "")
        FixedBytes n => (ci64 n, if ctx.mod.opts.checkedRuntime then "" else
          " allocsize(0) allockind(\"alloc,uninitialized\") \"alloc-family\"=\"idris_rt_cell\"")
  runtimeCall ctx fn [bytes] site >>= emitLaunderInvGroup ctx

-- 5. Static Constant Pools (Strings, Texts, BigInts, Atoms, Static Cells)

public export
formatLlvmBytes : List Bits8 -> String
formatLlvmBytes [] = "zeroinitializer"
formatLlvmBytes bs = "c\"" ++ escapeBytes bs ++ "\""

public export
staticHeaderConst : Nat -> String
staticHeaderConst info = "{ i32, i32 } { i32 0, i32 " ++ show info ++ " }"

internByteGlobal : ModCtx s -> STRef s (StrMap String) -> String ->
                   (String -> List Bits8 -> Nat -> String) -> String -> ST s LlvmVal
internByteGlobal mod poolRef stem fmt s = do
  pool <- readSTRef poolRef
  case smLookup s pool of
    Just gv => pure (mkConst lPtr (llvmGlobalRef gv))
    Nothing => do
      uid <- freshUnique mod
      let bs = utf8Bytes s
          gv = stem ++ show uid
      addGlobal mod (llvmGlobalRef gv ++ " = private unnamed_addr constant " ++ fmt gv bs (length bs))
      writeSTRef poolRef (smInsert s gv pool)
      pure (mkConst lPtr (llvmGlobalRef gv))

public export
internStrConstant : ModCtx s -> String -> ST s LlvmVal
internStrConstant mod s = internByteGlobal mod mod.strPoolRef "__idris_str." (\_, bs, nb =>
  let bt = "[" ++ show nb ++ " x i8]"
      cl = hwCacheLineBytes mod.opts.target.hw
      al = if nb >= cl && cl >= 8 then cl else 8
  in "{ { i32, i32 }, i64, i64, " ++ bt ++ " } { " ++ staticHeaderConst 0
     ++ ", i64 " ++ show nb ++ ", i64 " ++ show (prim__strLength s)
     ++ ", " ++ bt ++ " " ++ formatLlvmBytes bs ++ " }, align " ++ show al) s

public export
internTextConstant : ModCtx s -> String -> ST s LlvmVal
internTextConstant mod = internByteGlobal mod mod.textPoolRef "__idris_txt." (\_, bs, nb =>
  let bt = "[" ++ show nb ++ " x i8]"
  in "{ i32, " ++ bt ++ " } { i32 " ++ show nb ++ ", " ++ bt ++ " " ++ formatLlvmBytes bs ++ " }, align 4")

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
    then pure (makeMaskedIntConst 64 (v * 2))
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
      pure (mkConst lI64 ("ptrtoint (ptr getelementptr inbounds nuw (i8, ptr " ++ llvmGlobalRef gv ++ ", i64 1) to i64)"))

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
    Zero => pure unitVal
    ScalarBits nw (SDEnum _) => pure (mkConstInt (widthBits nw) (cast ctorId))
    NullablePtr _ _ (PPDirect _ _ pty) => pure (nullOptionVal pty)
    ScalarBits nw (SDNiche _ _ _ _ hi) => pure (mkConstInt (widthBits nw) hi)
    ScalarBits _ (SDEither _ _ _ _ _ _) => payload
    ScalarBits _ (SDBitPacked _ _) => payload
    InlineUnion (UTOption _ _) _ _ => case llvmTyChecked mod (TSum sumId) of
      Right lt => pure (mkConst lt "zeroinitializer")
      Left err => failEmitVal ctx err
    InlineUnion _ _ _ => payload
    NullablePtr _ _ (PPBoxed _) => pure (if ctorId == 0 then nullPtr
                                          else mkConst lPtr ("inttoptr (i64 " ++ show ctorId ++ " to ptr)"))
    HeapCell False _ => payload
    HeapCell True _ => do
      mInner <- lookupSumEntry mod.atomPool sumId
      inner <- case mInner of
                 Just t  => pure t
                 Nothing => do
                   t <- newSTNatMap (the Nat 4)
                   whenJustST !(putSumEntryChecked mod.atomPool sumId t) (recordError mod)
                   pure t
      mGv <- lookupST inner ctorId
      case mGv of
        Just gv => pure (mkConst lPtr (llvmGlobalRef gv))
        Nothing => do
          let gv = "__idris_atom_s" ++ show sumId ++ "_c" ++ show ctorId
          addGlobal mod (llvmGlobalRef gv ++ " = private unnamed_addr constant " ++ staticHeaderConst ctorId ++ ", align 8")
          insertST inner ctorId gv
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
  let row = slotsOf fieldVals
  case foldlM (pack row) ([< "{ i32, i32 }"], [< staticHeaderConst cl.ctorId], 8) (ctorFields cl) of
    Nothing => do
      recordHelperError mod "static-cell"
      pure unitVal
    Just (tys, vals, cur) => do
      uid <- freshUnique mod
      let (tysF, valsF) = padTo (ctorTotalBytes cl) cur tys vals
          gv            = "__idris_static_cell." ++ show uid
      addGlobal mod (llvmGlobalRef gv ++ " = private unnamed_addr constant <{ " ++ fastJoinBy ", " (tysF <>> [])
                     ++ " }> <{ " ++ fastJoinBy ", " (valsF <>> []) ++ " }>, align " ++ show (max (alignBytes (ctorAlign cl)) 8))
      pure (mkConst lPtr (llvmGlobalRef gv))
  where
    padTo : Nat -> Nat -> SnocList String -> SnocList String -> (SnocList String, SnocList String)
    padTo t c ts vs =
      if t <= c then (ts, vs)
      else let pt = "[" ++ show (minus t c) ++ " x i8]" in (ts :< pt, vs :< (pt ++ " zeroinitializer"))

    pack : UOp.Pass.Graph.Slots LlvmVal -> (SnocList String, SnocList String, Nat) ->
           FieldSlot -> Maybe (SnocList String, SnocList String, Nat)
    pack row acc@(ts, vs, c) s =
      if s.byteSize == 0 then Just acc else case slotAt s.logicalIdx row of
        Nothing => Nothing
        Just fv =>
          let (ts1, vs1) = padTo s.byteOffset c ts vs
              ty = showLlvmTy fv.ty
          in Just (ts1 :< ty, vs1 :< (ty ++ " " ++ fv.repr), s.byteOffset + s.byteSize)
