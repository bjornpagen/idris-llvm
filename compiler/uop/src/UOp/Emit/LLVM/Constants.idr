-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| LLVM 24 type/layout facts, attribute builders, instruction and structured
||| control-flow emitters, runtime ABI declarations, and static constant pools.
module UOp.Emit.LLVM.Constants

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Emit.Analysis
import UOp.Emit.Driver
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Emit.LLVM.Types

%default total

-- 1. Layout Size/Alignment, Type Facts, and Function Attribute Builders

public export
tyLayoutSizeAlign : LayoutTable -> Ty -> SizeAlign
tyLayoutSizeAlign = layoutTySizeAlign

public export
tyLayoutSize : LayoutTable -> Ty -> Nat
tyLayoutSize = layoutTySize

public export
tyLayoutAlign : LayoutTable -> Ty -> Align
tyLayoutAlign = layoutTyAlign

mutual
  public export
  llvmTySizeAlign : LlvmTy -> (Nat, Align)
  llvmTySizeAlign t = case t of
    LVoid => (0, A1); LPtr => (8, A8); LF16 => (2, A2); LBF16 => (2, A2); LF32 => (4, A4); LF64 => (8, A8)
    LInt bw => (divNatNZ (bw + 7) 8 ItIsSucc, if bw <= 8 then A1 else if bw <= 16 then A2 else if bw <= 32 then A4 else A8)
    LArray n el => let (sz, al) = llvmTySizeAlign el in (n * sz, al)
    LStruct True  fs => (packedSum fs, A1)
    LStruct False fs => alignedStruct fs 0 A1

  packedSum : List LlvmTy -> Nat
  packedSum []        = 0
  packedSum (x :: xs) = Builtin.fst (llvmTySizeAlign x) + packedSum xs

  alignedStruct : List LlvmTy -> Nat -> Align -> (Nat, Align)
  alignedStruct []        off ma = (alignUp off ma, ma)
  alignedStruct (x :: xs) off ma =
    let (sz, al) = llvmTySizeAlign x
    in alignedStruct xs (alignUp off al + sz) (maxAlign ma al)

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

public export
llvmTyBytes : LlvmTy -> Nat
llvmTyBytes t = Builtin.fst (llvmTySizeAlign t)

public export
isObjectArrayTy : Ty -> Bool
isObjectArrayTy (TIOArray el)  = isManagedTy el
isObjectArrayTy (TArray _ el)  = isManagedTy el
isObjectArrayTy (TLArray _ el) = isManagedTy el
isObjectArrayTy _              = False

public export
arrayHeaderBytes : Ty -> Nat
arrayHeaderBytes (TIOArray _) = 16
arrayHeaderBytes ty           = if isObjectArrayTy ty then 16 else 8

public export
ptrFactsFor : LayoutTable -> Ty -> PtrFacts
ptrFactsFor lays ty = case ty of
  TStr         => MkPtrFacts True 8 24
  TMemo _      => MkPtrFacts True 8 24
  TBuffer      => MkPtrFacts True 8 8
  TIOArray _   => MkPtrFacts True 8 16
  TIORef el    => MkPtrFacts True 8 (8 + tyLayoutSize lays el)
  TArray _ el  => MkPtrFacts True (max (alignBytes (tyLayoutAlign lays el)) 1) 0
  TLArray _ el => MkPtrFacts True (max (alignBytes (tyLayoutAlign lays el)) 1) 0
  TReuseTok    => MkPtrFacts False 8 0
  TSum sid => case findSum sid lays of
    Just si => case si.repr of
      SLSingle => case si.ctors of
        (c :: _) => MkPtrFacts True (max (alignBytes (ctorAlign c)) 8) (ctorTotalBytes c)
        []       => MkPtrFacts False 0 0
      SLTagged _ => case map ctorTotalBytes si.ctors of
        []        => MkPtrFacts True 8 8
        (b :: bs) => MkPtrFacts True 8 (max (foldl min b bs) 8)
      _ => MkPtrFacts False 0 0
    Nothing => MkPtrFacts False 0 0
  _ => MkPtrFacts False 0 0

public export
intRangeFor : LayoutTable -> Ty -> Maybe IntRange
intRangeFor _    TChar      = Just (MkIntRange 32 0x110000)
intRangeFor lays (TSum sid) = case findSum sid lays of
  Just si => case si.repr of
    SLPureEnum nc =>
      let bw  : Nat = if nc <= 256 then 8 else 16
          lim : Nat = if bw == 8 then 256 else 65536
      in if nc > 0 && nc < lim then Just (MkIntRange bw (cast nc)) else Nothing
    _ => Nothing
  Nothing => Nothing
intRangeFor _ _ = Nothing

public export
fmtAttrs : List (Maybe String) -> String
fmtAttrs = joinBy " " . catMaybes

public export
paramAttrsForTy : LayoutTable -> Ty -> Bool -> String
paramAttrsForTy lays ty addNoAlias = case llvmTy lays ty of
  LPtr =>
    let pf = ptrFactsFor lays ty
    in fmtAttrs
         [ if addNoAlias && pf.nonNull then Just "noalias" else Nothing
         , if pf.nonNull then Just "nonnull" else Nothing
         , if pf.align > 1 then Just ("align " ++ show pf.align) else Nothing
         , if pf.derefBytes > 0 then Just ("dereferenceable(" ++ show pf.derefBytes ++ ")") else Nothing
         ]
  LInt bw => case intRangeFor lays ty of
    Just rg => if rg.bits == bw then "range(i" ++ show bw ++ " 0, " ++ show rg.hi ++ ")" else ""
    Nothing => ""
  _ => ""

public export
retAttrsForTy : LayoutTable -> Ty -> String
retAttrsForTy lays ty = paramAttrsForTy lays ty False

public export
cellArgAttrs : Nat -> String
cellArgAttrs d = fmtAttrs
  [ Just "nonnull"
  , Just "align 8"
  , if d > 0 then Just ("dereferenceable(" ++ show d ++ ")") else Nothing
  ]

public export
targetFnAttrs : LlvmEmitOptions -> Bool -> Bool -> String
targetFnAttrs opts cold noInline =
  let cpu = if opts.emitNvptxIr then "sm_86" else opts.target.hw.cpuOrArch
      ft  = if opts.emitNvptxIr then "+ptx80" else opts.target.features
  in fmtAttrs
       [ Just "nounwind"
       , if cold then Just "cold" else Nothing
       , if noInline then Just "noinline" else Nothing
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
    go (nd :: rest) ns = case nd.op of
      OpDrop      => (False, False)
      OpReset     => (False, False)
      OpReuse     => (False, False)
      OpCall      => (False, False)
      OpTailCall  => (False, False)
      OpMemoForce => (False, False)
      OpWait      => (False, False)
      OpApply     => (False, False)
      OpBarrier   => go rest False
      OpExtCall   => case nd.arg of
        ArgExtSym sid nm => case resolveBuiltinSym sid nm of
          Nothing => (False, False)
          Just bs =>
            let s = builtinExtSym bs
            in if s.mem == MemWrite then (False, False)
               else go rest (ns && effectsToBits s.effects == 0)
        _ => (False, False)
      _ => go rest ns

||| True iff `fg` is provably free of non-terminating loops, calls, memo forces,
||| waits, or diverging/waiting extcalls (soundly licenses LLVM `mustprogress`).
public export
fnIsMustProgress : FnGraph -> Bool
fnIsMustProgress fg = all nodeTerminates fg.nodes
  where
    nodeTerminates : UOpNode -> Bool
    nodeTerminates nd = case nd.op of
      OpLoop      => False
      OpCall      => False
      OpTailCall  => False
      OpMemoForce => False
      OpWait      => False
      OpApply     => False
      OpExtCall   => case nd.arg of
        ArgExtSym sid nm => case resolveBuiltinSym sid nm of
          Nothing => False
          Just bs =>
            let eff = (builtinExtSym bs).effects
            in not (eff.diverge || eff.wait)
        _ => False
      _ => True

public export
isKernelFn : FnGraph -> Bool
isKernelFn fg = any (\nd => hasNodeFlag nd.flags nfGpuKernel) fg.nodes

||| Exact fuel-free fixpoint over `mod.fns` computing which functions use `tailcc`
||| so every eligible `OpTailCall` with `nfMustTail` and matching `retTy` lowers
||| to `musttail call tailcc`.
public export
computeTailCallConventions : UIRModule -> LlvmEmitOptions -> (NatSet, StrMap CallConv)
computeTailCallConventions mod opts =
  if opts.emitNvptxIr then (nsEmpty, smEmpty)
  else
    let indexed  = zipIdx 0 mod.fns
        nameIdx  = smFromList (map (\(i, f) => (f.fnName, i)) indexed)
        retByIdx = nmFromList (map (\(i, f) => (i, f.retTy)) indexed)
        flags    = fixpoint mod.fns indexed nameIdx retByIdx nsEmpty
        byName   = smFromList (map (\(i, f) => (f.fnName, if nsMember i flags then CCTail else CCC)) indexed)
    in (flags, byName)
  where
    zipIdx : Nat -> List a -> List (Nat, a)
    zipIdx _ []        = []
    zipIdx i (x :: xs) = (i, x) :: zipIdx (S i) xs

    stepFn : StrMap Nat -> NatMap Ty -> (NatSet, Bool) -> (Nat, FnGraph) -> (NatSet, Bool)
    stepFn nameIdx retByIdx acc (i, fg) = foldl (stepNode i fg.retTy) acc fg.nodes
      where
        markBoth : Nat -> Nat -> (NatSet, Bool) -> (NatSet, Bool)
        markBoth a b (s, chg) =
          let ca = not (nsMember a s)
              s1 = if ca then nsInsert a s else s
              cb = not (nsMember b s1)
              s2 = if cb then nsInsert b s1 else s1
          in (s2, chg || ca || cb)

        stepNode : Nat -> Ty -> (NatSet, Bool) -> UOpNode -> (NatSet, Bool)
        stepNode callerIdx callerRet st nd =
          if nd.op /= OpTailCall || not (hasNodeFlag nd.flags nfMustTail) then st
          else case nd.arg of
            ArgCall idx nm =>
              let mCallee = if nm /= "" then smLookup nm nameIdx else Just idx
              in case mCallee of
                Nothing => st
                Just ci => if nmLookup ci retByIdx == Just callerRet then markBoth callerIdx ci st else st
            _ => st

    fixpoint : List FnGraph -> List (Nat, FnGraph) -> StrMap Nat -> NatMap Ty -> NatSet -> NatSet
    fixpoint [] _ _ _ s = s
    fixpoint (_ :: rest) indexed nameIdx retByIdx s =
      let (s', changed) = foldl (stepFn nameIdx retByIdx) (s, False) indexed
      in if changed then fixpoint rest indexed nameIdx retByIdx s' else s'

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
gep8 : LlvmVal -> Nat -> EmitM LlvmVal
gep8 p Z   = pure p
gep8 p off = do
  r <- freshReg "gep"
  emitLine (r ++ " = getelementptr inbounds i8, ptr " ++ p.repr ++ ", i64 " ++ show off)
  pure (mkReg lPtr r)

public export
gep8Signed : LlvmVal -> Integer -> EmitM LlvmVal
gep8Signed p 0   = pure p
gep8Signed p off = do
  r <- freshReg "gep"
  emitLine (r ++ " = getelementptr inbounds i8, ptr " ++ p.repr ++ ", i64 " ++ show off)
  pure (mkReg lPtr r)

public export
emitElemPtr : LlvmVal -> LlvmVal -> Nat -> Nat -> EmitM LlvmVal
emitElemPtr base idx eb hdr = do
  let stepTy = if max eb 1 == 1 then lI8 else LArray (max eb 1) lI8
  b <- gep8 base hdr
  r <- freshReg "ep"
  emitLine (r ++ " = getelementptr inbounds " ++ showLlvmTy stepTy ++ ", ptr " ++ b.repr ++ ", " ++ showTypedVal idx)
  pure (mkReg lPtr r)

emitLoadRaw : LlvmTy -> LlvmVal -> Nat -> Nat -> List String -> EmitM LlvmVal
emitLoadRaw ty p off al mds = do
  ptr <- gep8 p off
  r   <- freshReg "ld"
  emitLine (r ++ " = load " ++ showLlvmTy ty ++ ", ptr " ++ ptr.repr
            ++ (if al > 0 then ", align " ++ show al else "")
            ++ concatMap (", " ++) mds)
  pure (mkReg ty r)

public export
loadAt : LlvmTy -> LlvmVal -> Nat -> Nat -> EmitM LlvmVal
loadAt ty p off al = emitLoadRaw ty p off al []

public export
loadInv : LlvmTy -> LlvmVal -> Nat -> Nat -> EmitM LlvmVal
loadInv ty p off al = emitLoadRaw ty p off al ["!invariant.group !0"]

public export
loadWithRange : LlvmTy -> LlvmVal -> Nat -> Nat -> Bool -> Nat -> Integer -> Integer -> EmitM LlvmVal
loadWithRange ty p off al isInv bits lo hi =
  let base = if isInv then ["!invariant.group !0"] else []
  in if lo == hi || (bits < 64 && hi >= pow2Int bits)
       then emitLoadRaw ty p off al base
       else do
         m <- internMd ("!{i" ++ show bits ++ " " ++ show lo ++ ", i" ++ show bits ++ " " ++ show hi ++ "}")
         emitLoadRaw ty p off al (base ++ ["!range !" ++ show m])

public export
loadDecorated : LlvmTy -> Ty -> LlvmVal -> Nat -> Nat -> Bool -> Bool -> EmitM LlvmVal
loadDecorated lty ty p off al isInv attachPtr = do
  st <- getState
  let inv = if isInv then ["!invariant.group !0"] else []
  case lty of
    LPtr =>
      if not attachPtr then emitLoadRaw lty p off al inv
      else
        let pf = ptrFactsFor st.layouts ty
            nn = if pf.nonNull then ["!nonnull !0"] else []
        in do
          am <- if pf.align > 1
                  then do m <- internMd ("!{i64 " ++ show pf.align ++ "}"); pure ["!align !" ++ show m]
                  else pure []
          emitLoadRaw lty p off al (inv ++ nn ++ am)
    LInt bw => case intRangeFor st.layouts ty of
      Just rg => if rg.bits == bw then loadWithRange lty p off al isInv bw 0 rg.hi else emitLoadRaw lty p off al inv
      Nothing => emitLoadRaw lty p off al inv
    _ => emitLoadRaw lty p off al inv

emitStoreRaw : LlvmVal -> LlvmVal -> Nat -> Nat -> Bool -> EmitM ()
emitStoreRaw v p off al isInv = do
  ptr <- gep8 p off
  emitLine ("store " ++ showLlvmTy v.ty ++ " " ++ v.repr ++ ", ptr " ++ ptr.repr
            ++ (if al > 0 then ", align " ++ show al else "")
            ++ (if isInv then ", !invariant.group !0" else ""))

public export
storeAt : LlvmVal -> LlvmVal -> Nat -> Nat -> EmitM ()
storeAt v p off al = emitStoreRaw v p off al False

public export
storeInv : LlvmVal -> LlvmVal -> Nat -> Nat -> EmitM ()
storeInv v p off al = emitStoreRaw v p off al True

public export
emitBr : BlockId -> EmitM ()
emitBr dst = do
  lbl <- getBlockLabel dst
  emitTermWithSuccs ("br label " ++ llvmLocalRef lbl) [dst]

public export
emitBrLoopMd : BlockId -> Nat -> EmitM ()
emitBrLoopMd dst mdId = do
  lbl <- getBlockLabel dst
  emitTermWithSuccs ("br label " ++ llvmLocalRef lbl ++ ", !llvm.loop !" ++ show mdId) [dst]

public export
emitCondBr : LlvmVal -> BlockId -> BlockId -> EmitM ()
emitCondBr c t f = do
  tl <- getBlockLabel t
  fl <- getBlockLabel f
  emitTermWithSuccs ("br i1 " ++ c.repr ++ ", label " ++ llvmLocalRef tl ++ ", label " ++ llvmLocalRef fl) [t, f]

public export
emitSwitch : LlvmVal -> BlockId -> List (LlvmVal, BlockId) -> EmitM ()
emitSwitch scrut defBB arms = do
  dl <- getBlockLabel defBB
  as <- foldM (\acc, (cv, bb) => do
          l <- getBlockLabel bb
          pure (acc :< ("    " ++ showLlvmTy cv.ty ++ " " ++ cv.repr ++ ", label " ++ llvmLocalRef l)))
        [<] arms
  let pfx  = "switch " ++ showLlvmTy scrut.ty ++ " " ++ scrut.repr ++ ", label " ++ llvmLocalRef dl
      scs  = defBB :: map Builtin.snd arms
      body = case as <>> [] of
               [] => pfx ++ " []"
               xs => pfx ++ " [\n" ++ unlines xs ++ "  ]"
  emitTermWithSuccs body scs

public export
emitRet : LlvmVal -> EmitM ()
emitRet v = emitTerm ("ret " ++ showLlvmTy v.ty ++ " " ++ v.repr)

public export
emitRetVoid : EmitM ()
emitRetVoid = emitTerm "ret void"

public export
emitUnreachable : EmitM ()
emitUnreachable = emitTerm "unreachable"

emitCmp : String -> String -> LlvmVal -> LlvmVal -> EmitM LlvmVal
emitCmp ins p a b = do
  r <- freshReg ins
  emitLine (r ++ " = " ++ ins ++ " " ++ p ++ " " ++ showLlvmTy a.ty ++ " " ++ a.repr ++ ", " ++ b.repr)
  pure (mkReg lI1 r)

public export emitICmp, emitFCmp : String -> LlvmVal -> LlvmVal -> EmitM LlvmVal
emitICmp = emitCmp "icmp"
emitFCmp = emitCmp "fcmp"

public export
emitBinOpFlags : String -> String -> LlvmVal -> LlvmVal -> EmitM LlvmVal
emitBinOpFlags op fl a b = do
  r <- freshReg op
  emitLine (r ++ " = " ++ op ++ (if fl == "" then "" else " " ++ fl) ++ " " ++ showLlvmTy a.ty ++ " " ++ a.repr ++ ", " ++ b.repr)
  pure (mkReg a.ty r)

public export
emitBinOp : String -> LlvmVal -> LlvmVal -> EmitM LlvmVal
emitBinOp op = emitBinOpFlags op ""

public export
emitSelect : LlvmVal -> LlvmVal -> LlvmVal -> EmitM LlvmVal
emitSelect c t f = do
  r <- freshReg "sel"
  emitLine (r ++ " = select i1 " ++ c.repr ++ ", " ++ showLlvmTy t.ty ++ " " ++ t.repr ++ ", " ++ showLlvmTy f.ty ++ " " ++ f.repr)
  pure (mkReg t.ty r)

public export
emitCastInst : String -> LlvmVal -> LlvmTy -> EmitM LlvmVal
emitCastInst op v dst =
  if v.ty == dst && elem op ["sext", "zext", "trunc", "bitcast", "fpext", "fptrunc"]
    then pure v
    else do
      r <- freshReg op
      emitLine (r ++ " = " ++ op ++ " " ++ showLlvmTy v.ty ++ " " ++ v.repr ++ " to " ++ showLlvmTy dst)
      pure (mkReg dst r)

public export
emitExtractValue : LlvmVal -> Nat -> LlvmTy -> EmitM LlvmVal
emitExtractValue agg i elTy = do
  r <- freshReg "ev"
  emitLine (r ++ " = extractvalue " ++ showLlvmTy agg.ty ++ " " ++ agg.repr ++ ", " ++ show i)
  pure (mkReg elTy r)

public export
emitInsertValue : LlvmVal -> LlvmVal -> Nat -> EmitM LlvmVal
emitInsertValue agg val i = do
  r <- freshReg "iv"
  emitLine (r ++ " = insertvalue " ++ showLlvmTy agg.ty ++ " " ++ agg.repr ++ ", " ++ showLlvmTy val.ty ++ " " ++ val.repr ++ ", " ++ show i)
  pure (mkReg agg.ty r)

public export
emitCallCore : String -> CallConv -> LlvmTy -> String -> List LlvmVal -> EmitM LlvmVal
emitCallCore tp cc rt ref args =
  let rhs = tp ++ "call " ++ showCC cc ++ showLlvmTy rt ++ " " ++ ref
            ++ "(" ++ joinBy ", " (map (\v => showLlvmTy v.ty ++ " " ++ v.repr) args) ++ ")"
  in case rt of
    LVoid => do emitLine rhs; pure unitVal
    _     => do r <- freshReg "c"; emitLine (r ++ " = " ++ rhs); pure (mkReg rt r)

public export
emitCall : CallConv -> LlvmTy -> String -> List LlvmVal -> EmitM LlvmVal
emitCall cc rt nm = emitCallCore "" cc rt (llvmGlobalRef nm)

public export
emitIndirectCall : CallConv -> LlvmTy -> LlvmVal -> List LlvmVal -> EmitM LlvmVal
emitIndirectCall cc rt fp = emitCallCore "" cc rt fp.repr

public export
emitMustTailVoid : String -> List LlvmVal -> EmitM ()
emitMustTailVoid nm args = do
  _ <- emitCallCore "musttail " CCTail lVoid (llvmGlobalRef nm) args
  emitRetVoid

public export
emitMustTailIndirectVoid : LlvmVal -> List LlvmVal -> EmitM ()
emitMustTailIndirectVoid fp args = do
  _ <- emitCallCore "musttail " CCTail lVoid fp.repr args
  emitRetVoid

public export
emitIntrinsic : String -> LlvmTy -> List LlvmVal -> EmitM LlvmVal
emitIntrinsic nm rt args = do
  _ <- declareExtern (MkExternDecl nm "" "" rt (map (\v => (v.ty, "")) args) False CCC)
  emitCall CCC rt nm args

public export
emitLaunderInvGroup : LlvmVal -> EmitM LlvmVal
emitLaunderInvGroup p = emitIntrinsic "llvm.launder.invariant.group.p0" lPtr [p]

public export
emitMemSetZero : LlvmVal -> LlvmVal -> Nat -> EmitM ()
emitMemSetZero dst len al = do
  _ <- declareExtern (MkExternDecl "llvm.memset.p0.i64" "" "" lVoid
         [(lPtr, "writeonly captures(none)"), (lI8, ""), (lI64, ""), (lI1, "immarg")] False CCC)
  emitLine ("call void @llvm.memset.p0.i64("
            ++ (if al > 1 then "ptr align " ++ show al ++ " " else "ptr ")
            ++ dst.repr ++ ", i8 0, i64 " ++ len.repr ++ ", i1 false)")

-- 3. Helper Function Emitter & Structured Control-Flow Combinators

public export
emitHelperFn : String -> LlvmTy -> String -> List (LlvmTy, String) -> CallConv -> Bool -> Bool ->
               (List LlvmVal -> EmitM ()) -> EmitM String
emitHelperFn name retTy retAttrs params cc cold noInline body = do
  st   <- getState
  mGrp <- internAttrGroup (targetFnAttrs st.opts cold noInline)
  let (pStrs, argVals) = mkP 0 params
      hdr = "define internal " ++ (if st.opts.emitNvptxIr then "" else "dso_local ")
            ++ showCC cc ++ (if retAttrs == "" then "" else retAttrs ++ " ")
            ++ showLlvmTy retTy ++ " " ++ llvmGlobalRef name
            ++ "(" ++ joinBy ", " pStrs ++ ")"
            ++ maybe "" (\g => " #" ++ show g) mGrp ++ " {"
  prev <- beginFn hdr
  body argVals
  finishHelperFn prev
  pure name
  where
    mkP : Nat -> List (LlvmTy, String) -> (List String, List LlvmVal)
    mkP _ [] = ([], [])
    mkP i ((t, a) :: rest) =
      let nm = "%arg" ++ show i
          (rs, vs) = mkP (S i) rest
      in ((showLlvmTy t ++ (if a == "" then " " else " " ++ a ++ " ") ++ nm) :: rs, mkReg t nm :: vs)

public export
emitIfTrue : LlvmVal -> String -> EmitM () -> EmitM ()
emitIfTrue c tag body = do
  t <- mkBB (tag ++ ".then")
  d <- mkBB (tag ++ ".done")
  emitCondBr c t d
  setInsertPoint t
  body
  ht <- hasTerminator
  if ht then pure () else emitBr d
  setInsertPoint d

public export
emitIfElse : LlvmVal -> String -> EmitM () -> EmitM () -> EmitM ()
emitIfElse c tag tFn eFn = do
  t <- mkBB (tag ++ ".t")
  e <- mkBB (tag ++ ".f")
  d <- mkBB (tag ++ ".d")
  emitCondBr c t e
  setInsertPoint t
  tFn
  ht <- hasTerminator
  if ht then pure () else emitBr d
  setInsertPoint e
  eFn
  he <- hasTerminator
  if he then pure () else emitBr d
  setInsertPoint d

public export
emitIfValue : LlvmVal -> LlvmVal -> String -> EmitM LlvmVal -> EmitM LlvmVal
emitIfValue c ev tag tFn = do
  pre <- getInsertBlock
  t   <- mkBB (tag ++ ".then")
  d   <- mkBB (tag ++ ".done")
  emitCondBr c t d
  setInsertPoint t
  tv  <- tFn
  te  <- getInsertBlock
  emitBr d
  setInsertPoint d
  (pid, pv) <- createPhi ev.ty tag
  addPhiIncoming pid ev pre
  addPhiIncoming pid tv te
  pure pv

public export
emitIfElseValue : LlvmVal -> String -> EmitM LlvmVal -> EmitM LlvmVal -> EmitM LlvmVal
emitIfElseValue c tag tFn eFn = do
  t  <- mkBB (tag ++ ".t")
  e  <- mkBB (tag ++ ".f")
  d  <- mkBB (tag ++ ".d")
  emitCondBr c t e
  setInsertPoint t
  tv <- tFn
  te <- getInsertBlock
  emitBr d
  setInsertPoint e
  fv <- eFn
  fe <- getInsertBlock
  emitBr d
  setInsertPoint d
  (pid, pv) <- createPhi tv.ty tag
  addPhiIncoming pid tv te
  addPhiIncoming pid fv fe
  pure pv

-- 4. Runtime ABI Declarations

public export
declRtFull : String -> LlvmTy -> String -> List (LlvmTy, String) -> LlvmMemEff -> Bool -> Bool -> String -> EmitM String
declRtFull name rt ra ps memEff noRet cold extra = do
  st <- getState
  let ms  = let s = showMemEff memEff in if s == "" then Nothing else Just s
      fna = fmtAttrs
              [ Just "nounwind"
              , if memEff /= EffDefault && not noRet then Just "willreturn nofree nosync" else Nothing
              , ms
              , if noRet then Just "noreturn" else Nothing
              , if cold then Just "cold" else Nothing
              , if extra /= "" then Just extra else Nothing
              ]
  declareExtern (MkExternDecl name ra fna rt ps (not st.opts.emitNvptxIr) CCC)

public export
declRt : String -> LlvmTy -> List LlvmTy -> LlvmMemEff -> Bool -> Bool -> Bool -> EmitM String
declRt nm rt ats me nr c fa =
  declRtFull nm rt (if fa then "noalias nonnull align 8" else "") (map (\t => (t, "")) ats) me nr c ""

public export
declStrLenRt : String -> EmitM String
declStrLenRt nm =
  declRtFull nm lI64 "range(i64 0, 9223372036854775808)"
    [(lPtr, "nonnull readonly align 8 dereferenceable(24) captures(none)")]
    EffArgMemRead False False ""

public export rtStrBytesLen, rtStrLen : EmitM String
rtStrBytesLen = declStrLenRt "idris_rt_str_bytes_length"
rtStrLen      = declStrLenRt "idris_rt_str_length"

-- 5. Static Constant Pools (Strings, Texts, BigInts, Atoms, Static Cells)

encodeUtf8Char : Char -> List Bits8
encodeUtf8Char c =
  let cp = the Bits32 (cast (ord c))
  in if cp <= 0x7F then [cast cp]
     else if cp <= 0x7FF then [cast (0xC0 .|. shiftR cp 6), cast (0x80 .|. (cp .&. 0x3F))]
     else if cp <= 0xFFFF then [cast (0xE0 .|. shiftR cp 12), cast (0x80 .|. (shiftR cp 6 .&. 0x3F)), cast (0x80 .|. (cp .&. 0x3F))]
     else [cast (0xF0 .|. shiftR cp 18), cast (0x80 .|. (shiftR cp 12 .&. 0x3F)), cast (0x80 .|. (shiftR cp 6 .&. 0x3F)), cast (0x80 .|. (cp .&. 0x3F))]

public export
utf8Bytes : String -> List Bits8
utf8Bytes = concatMap encodeUtf8Char . unpack

public export
formatLlvmBytes : List Bits8 -> String
formatLlvmBytes [] = "zeroinitializer"
formatLlvmBytes bs =
  "c\"" ++ pack (concatMap (\b =>
    if b >= 0x20 && b < 0x7F && b /= 0x22 && b /= 0x5C
      then [chr (cast b)]
      else ['\\', hexNibble (shiftR b 4), hexNibble (b .&. 15)]) bs) ++ "\""

public export
staticHeaderConst : Nat -> String
staticHeaderConst info = "{ i32, i32 } { i32 0, i32 " ++ show info ++ " }"

public export
internStrConstant : String -> EmitM LlvmVal
internStrConstant s = do
  st <- getState
  case smLookup s st.strPool of
    Just gv => pure (mkConst lPtr (llvmGlobalRef gv))
    Nothing => do
      uid <- freshUnique
      let bs = utf8Bytes s
          nb = length bs
          gv = "__idris_str." ++ show uid
          bt = "[" ++ show nb ++ " x i8]"
          cl = st.opts.target.hw.cacheLineBytes
          al = if nb >= cl && cl >= 8 then cl else 8
      addGlobal (llvmGlobalRef gv ++ " = private unnamed_addr constant { { i32, i32 }, i64, i64, " ++ bt
                 ++ " } { " ++ staticHeaderConst 0 ++ ", i64 " ++ show nb ++ ", i64 " ++ show (length (unpack s))
                 ++ ", " ++ bt ++ " " ++ formatLlvmBytes bs ++ " }, align " ++ show al)
      modifyState (\s1 => { strPool := smInsert s gv s1.strPool } s1)
      pure (mkConst lPtr (llvmGlobalRef gv))

public export
internTextConstant : String -> EmitM LlvmVal
internTextConstant s = do
  st <- getState
  case smLookup s st.textPool of
    Just gv => pure (mkConst lPtr (llvmGlobalRef gv))
    Nothing => do
      uid <- freshUnique
      let bs = utf8Bytes s
          nb = length bs
          gv = "__idris_txt." ++ show uid
          bt = "[" ++ show nb ++ " x i8]"
      addGlobal (llvmGlobalRef gv ++ " = private unnamed_addr constant { i32, " ++ bt
                 ++ " } { i32 " ++ show nb ++ ", " ++ bt ++ " " ++ formatLlvmBytes bs ++ " }, align 4")
      modifyState (\s1 => { textPool := smInsert s gv s1.textPool } s1)
      pure (mkConst lPtr (llvmGlobalRef gv))

extractLimbs64 : Integer -> List Integer
extractLimbs64 mag = go (unpack (show mag)) mag
  where
    go : List Char -> Integer -> List Integer
    go []        _ = []
    go (_ :: rs) x = if x == 0 then [] else (x `mod` 18446744073709551616) :: go rs (x `div` 18446744073709551616)

public export
emitBigIntConst : Integer -> EmitM LlvmVal
emitBigIntConst v =
  if v >= -4611686018427387904 && v <= 4611686018427387903
    then pure (makeMaskedIntConst 64 (v * 2 + 1))
    else do
      uid <- freshUnique
      let ls = extractLimbs64 (abs v)
          n  = length ls
          sc = the Integer (if v < 0 then negate (cast n) else cast n)
          gv = "__idris_big." ++ show uid
          lt = "[" ++ show n ++ " x i64]"
          la = if n == 0 then "zeroinitializer" else "[" ++ joinBy ", " (map (\l => "i64 " ++ show l) ls) ++ "]"
      addGlobal (llvmGlobalRef gv ++ " = private unnamed_addr constant { { i32, i32 }, i64, " ++ lt
                 ++ " } { " ++ staticHeaderConst 0 ++ ", i64 " ++ show sc ++ ", " ++ lt ++ " " ++ la ++ " }, align 8")
      pure (mkConst lI64 ("ptrtoint (ptr " ++ llvmGlobalRef gv ++ " to i64)"))

public export
emitAtomConstant : Nat -> Nat -> EmitM LlvmVal
emitAtomConstant sumId ctorId = do
  st <- getState
  case findSum sumId st.layouts of
    Nothing => pure nullPtr
    Just si => case si.repr of
      SLZeroWord     => pure (mkConstInt 8 0)
      SLPureEnum nc  => pure (mkConstInt (if nc <= 256 then 8 else 16) (cast (fromMaybe 0 (nicheValueForAtom si ctorId))))
      SLPtrNiche _ _ _ => case nicheValueForAtom si ctorId of
        Just nv => pure (if nv == 0 then nullPtr else mkConst lPtr ("inttoptr (i64 " ++ show nv ++ " to ptr)"))
        Nothing => pure nullPtr
      _ =>
        let key = show sumId ++ "_" ++ show ctorId
        in case smLookup key st.atomPool of
          Just gv => pure (mkConst lPtr (llvmGlobalRef gv))
          Nothing =>
            let gv = "__idris_atom_s" ++ show sumId ++ "_c" ++ show ctorId
            in do
              addGlobal (llvmGlobalRef gv ++ " = private unnamed_addr constant { i32, i32 } { i32 0, i32 " ++ show ctorId ++ " }, align 8")
              modifyState (\s1 => { atomPool := smInsert key gv s1.atomPool } s1)
              pure (mkConst lPtr (llvmGlobalRef gv))

public export
emitStaticCellConstant : CtorLayout -> List LlvmVal -> EmitM LlvmVal
emitStaticCellConstant cl fieldVals = do
  uid <- freshUnique
  let (tys, vals, cur) = packSlots (ctorFields cl) [< "{ i32, i32 }"] [< staticHeaderConst cl.ctorId] 8
      (tysF, valsF)    = padTo (ctorTotalBytes cl) cur tys vals
      gv               = "__idris_static_cell." ++ show uid
  addGlobal (llvmGlobalRef gv ++ " = private unnamed_addr constant <{ " ++ joinBy ", " (tysF <>> [])
             ++ " }> <{ " ++ joinBy ", " (valsF <>> []) ++ " }>, align " ++ show (max (alignBytes (ctorAlign cl)) 8))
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
          in packSlots ss (ts1 :< ts') (vs1 :< (ts' ++ " " ++ fv.repr)) (s.byteOffset + llvmTyBytes fv.ty)
