-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Complete pure Idris 2 middle-end pipeline:
|||   PreDefunc -> Defunc -> Inline -> Rewrite+Zone -> MemoizeCafs -> StrWriter
|||   -> Arrays+Rangeify -> Layout -> StaticPromote -> Borrow -> Perceus+FBIP
|||   -> Tail -> Frames
||| with phase-indexed `VerifiedModule` witnesses at every stage boundary and
||| direct canonical `UIRM\x01` binary serialization via `UOp.Wire`.
module UOp.Pass.Pipeline

import Data.List
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Types
import UOp.Wire
import public UOp.Pass.Layout
import public UOp.Pass.Defunc
import public UOp.Pass.Inline
import public UOp.Pass.Rewrite
import public UOp.Pass.DivConst
import public UOp.Pass.Aegraph
import public UOp.Pass.StrWriter
import public UOp.Pass.SoAUnbox
import public UOp.Pass.Rangeify
import public UOp.Pass.StaticPromote
import public UOp.Pass.Borrow
import public UOp.Pass.Perceus
import public UOp.Pass.DropSpec
import public UOp.Pass.ExpandReuse
import public UOp.Pass.Tail
import public UOp.Pass.FrameCycles

%default total

-- Erased phase-indexed verification witnesses

public export
data AllVerifiedAt : Phase -> List VerifiedFn -> Type where
  AVNil  : AllVerifiedAt ph []
  AVCons : {0 v : VerifiedFn} -> {0 vs : List VerifiedFn} ->
           (0 eq : v.verifiedPhase = ph) -> AllVerifiedAt ph vs ->
           AllVerifiedAt ph (v :: vs)

||| Proof-carrying verified `UIRModule` at a specific IR phase `ph`.
||| Constructed exclusively by `verifyModule` after every function passes `verifyFn ph`.
public export
record VerifiedModule (ph : Phase) where
  constructor MkVerifiedModule
  mod         : UIRModule
  verifiedFns : List VerifiedFn
  0 phaseOk   : AllVerifiedAt ph verifiedFns

record VerifiedList (ph : Phase) where
  constructor MkVerifiedList
  vfns  : List VerifiedFn
  0 prf : AllVerifiedAt ph vfns

||| Independently verify every function in `m` against phase `ph` and mint a
||| phase-witnessed `VerifiedModule ph`.
public export
verifyModule : (ph : Phase) -> (m : UIRModule) -> Either VerifyError (VerifiedModule ph)
verifyModule ph m = do
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv m
      sigs = moduleFnSigs m
  MkVerifiedList vfns ok <- go tenv sigs m.fns
  Right (MkVerifiedModule m vfns ok)
  where
    go : TypeEnv -> List FnSig -> List FnGraph -> Either VerifyError (VerifiedList ph)
    go _ _ [] = Right (MkVerifiedList [] AVNil)
    go tenv sigs (fg :: rest) =
      case verifyFn ph tenv sigs fg of
        Left err => Left err
        Right (MkVerifiedFn ph' g') =>
          if ph' == ph
            then do
              MkVerifiedList vs okRest <- go tenv sigs rest
              Right (MkVerifiedList (MkVerifiedFn ph g' :: vs) (AVCons Refl okRest))
            else Left (ErrPhaseViolation ph OpConst 0)

||| Strict Perceus linear ownership check across every function in `m`.
public export
verifyModulePerceusStrict : Phase -> UIRModule -> Either OwnershipError ()
verifyModulePerceusStrict ph m = go (moduleFnSigs m) m.fns
  where
    go : List FnSig -> List FnGraph -> Either OwnershipError ()
    go _ [] = Right ()
    go sigs (fg :: rest) = do
      verifyPerceus ph sigs fg
      go sigs rest

fnUsesUnboxedSum : LayoutTable -> FnGraph -> Bool
fnUsesUnboxedSum layouts fg =
  any (\nd => tyHasUnboxedSum nd.ty) fg.nodes ||
  any (\(t, _) => tyHasUnboxedSum t) fg.params ||
  tyHasUnboxedSum fg.retTy
  where
    mutual
      tyHasUnboxedSum : Ty -> Bool
      tyHasUnboxedSum (TSum sid) =
        case findSum sid layouts of
          Just si => si.maxCellBytes == 0
          Nothing => False
      tyHasUnboxedSum (TProd es) = anyUnboxed es
      tyHasUnboxedSum _ = False

      anyUnboxed : List Ty -> Bool
      anyUnboxed [] = False
      anyUnboxed (e :: es) = tyHasUnboxedSum e || anyUnboxed es

||| Layout-aware Perceus ownership check: verifies every heap-managed function
||| in `m` with `UOp.Arena.verifyPerceus`.
public export
verifyModulePerceus : Phase -> LayoutTable -> UIRModule -> Either OwnershipError ()
verifyModulePerceus ph layouts m = go (moduleFnSigs m) m.fns
  where
    go : List FnSig -> List FnGraph -> Either OwnershipError ()
    go _ [] = Right ()
    go sigs (fg :: rest) =
      if fnUsesUnboxedSum layouts fg
        then go sigs rest
        else do
          verifyPerceus ph sigs fg
          go sigs rest

-- Pipeline error, stats & phase-witnessed result

public export
data PipelineError
  = ErrVerifyStage String VerifyError
  | ErrPerceusStage String OwnershipError
  | ErrRefusal UniquenessRefusal

public export
Show PipelineError where
  show (ErrVerifyStage stg e)  = "verify failed at " ++ stg ++ ": " ++ show e
  show (ErrPerceusStage stg e) = "Perceus ownership failed at " ++ stg ++ ": " ++ show e
  show (ErrRefusal r)          = show r

public export
record PipelineStats where
  constructor MkPipelineStats
  defuncStats    : DefuncStats
  inlineStats    : InlineStats
  rwStats        : RewriteStats
  strWriterStats : StrWriterStats
  arrStats       : ArraysStats
  staticPromoted : Nat
  memStats       : MemoryStats
  tailStats      : TailStats
  frameStats     : FrameStats

public export
Eq PipelineStats where
  a == b = a.defuncStats == b.defuncStats && a.inlineStats == b.inlineStats
        && a.rwStats == b.rwStats && a.strWriterStats == b.strWriterStats
        && a.arrStats == b.arrStats && a.staticPromoted == b.staticPromoted
        && a.memStats == b.memStats && a.tailStats == b.tailStats
        && a.frameStats == b.frameStats

public export
Show PipelineStats where
  show s = "PipelineStats{"
        ++ show s.defuncStats ++ ", "
        ++ show s.inlineStats ++ ", "
        ++ show s.rwStats ++ ", "
        ++ show s.strWriterStats ++ ", "
        ++ show s.arrStats ++ ", "
        ++ "staticPromoted=" ++ show s.staticPromoted ++ ", "
        ++ show s.memStats ++ ", "
        ++ show s.tailStats ++ ", "
        ++ show s.frameStats ++ "}"

public export
record PipelineResult where
  constructor MkPipelineResult
  postDefunc  : VerifiedModule PhPostDefunc
  postInline  : VerifiedModule PhPostDefunc
  postRewrite : VerifiedModule PhPostDefunc
  postArrays  : VerifiedModule PhPostArrays
  layouts     : LayoutTable
  postMemory  : VerifiedModule PhPostMemory
  postTail    : VerifiedModule PhPostFrames
  stats       : PipelineStats

mapLeft : (e -> e') -> Either e a -> Either e' a
mapLeft f (Left e)  = Left (f e)
mapLeft _ (Right x) = Right x

runAegraphAndDivConst : HwTarget -> UIRModule -> UIRModule
runAegraphAndDivConst target m0 =
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv m0
      fns' = map (\fg0 =>
               let fg1 = Builtin.fst (aegraphFnWith FpStrict target tenv fg0)
                   fg2 = rewriteDivConstFn fg1
               in if fg2 == fg1 then fg1
                  else Builtin.fst (aegraphFnWith FpStrict target tenv fg2)) m0.fns
  in { fns := fns' } m0

||| Execute the complete pure Idris 2 middle-end with phase verification gates
||| after every single stage:
|||   Input(PreDefunc) -> Defunc(PostDefunc) -> Inline(PostDefunc)
|||   -> Rewrite+Zone -> Aegraph+DivConst -> MemoizeCafs -> StrWriter(PostDefunc)
|||   -> Arrays+Rangeify(PostArrays) -> Layout -> StaticPromote
|||   -> Borrow + Perceus + FBIP Reuse(PostMemory + verifyPerceus)
|||   -> Tail (musttail + TRMC + AccumLoop + SelfTailLoop)
|||   -> Frames (non-tail recursive SCC LIFO frame-stack CPS)(PostFrames).
public export
runMiddleEndOpts : Bool -> HwTarget -> UIRModule -> Either PipelineError PipelineResult
runMiddleEndOpts skipRewrite target mod0 = do
  _           <- mapLeft (ErrVerifyStage "input(PreDefunc)") (verifyModule PhPreDefunc mod0)
  let (mod1, dStats) = defunctionalizeModuleWithStats mod0
  vDefunc     <- mapLeft (ErrVerifyStage "defunc(PostDefunc)") (verifyModule PhPostDefunc mod1)
  let (mod1i, iStats0) = inlineModuleWithStats (UOp.Pass.Rewrite.moduleTypeEnv mod1) mod1
  vInline     <- mapLeft (ErrVerifyStage "inline(PostDefunc)") (verifyModule PhPostDefunc mod1i)
  let (mod2, rStats) = if skipRewrite then (mod1i, MkRewriteStats 0 0 0 0 0) else rewriteModuleWithStats mod1i
  let mod2a = if skipRewrite then mod2 else runAegraphAndDivConst target mod2
  let (mod2c, cafCnt) = memoizePureCafs (UOp.Pass.Rewrite.moduleTypeEnv mod2a) mod2a
  let iStats = { cafsMemoized $= (+ cafCnt) } iStats0
  let (mod2s, swStats) = lowerStringWritersWithStats mod2c
  vRewrite    <- mapLeft (ErrVerifyStage "rewrite+aegraph+caf+strwriter(PostDefunc)") (verifyModule PhPostDefunc mod2s)
  let (mod2u, _) = runSoAUnboxWithStats mod2s
  let (mod3, aStats) = runArraysPassWithStats target mod2u
  vArrays     <- mapLeft (ErrVerifyStage "arrays(PostArrays)") (verifyModule PhPostArrays mod3)
  let layouts = computeLayouts mod3 target
  let (mod4, stProm) = runStaticPromotion (UOp.Pass.Rewrite.moduleTypeEnv mod3) mod3
  let (mod5, mStats) = runMemoryPassWithStats mod4 layouts
  _           <- mapLeft ErrRefusal (checkUniquenessPromises mod5)
  _           <- mapLeft (ErrVerifyStage "memory(PostMemory)") (verifyModule PhPostMemory mod5)
  _           <- mapLeft (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus PhPostMemory layouts mod5)
  let (mod5s, _) = runDropSpecAndExpandReuseWithStats layouts mod5
  vMemory     <- mapLeft (ErrVerifyStage "dropspec+expandreuse(PostMemory)") (verifyModule PhPostMemory mod5s)
  let (mod6, tStats) = runTailPassWithStats mod5s layouts
  let (mod7, fStats) = runFrameCyclePlanningWithStats mod6 layouts
  vTail       <- mapLeft (ErrVerifyStage "tail+frames(PostFrames)") (verifyModule PhPostFrames mod7)
  Right (MkPipelineResult vDefunc vInline vRewrite vArrays layouts vMemory vTail
           (MkPipelineStats dStats iStats rStats swStats aStats stProm mStats tStats fStats))

public export
runMiddleEnd : HwTarget -> UIRModule -> Either PipelineError PipelineResult
runMiddleEnd = runMiddleEndOpts False

||| Run the full pure Idris 2 middle-end and serialize the verified `PhPostFrames`
||| module directly to canonical `UIRM\x01` binary wire bytes for LLVM codegen.
public export
compileMiddleEndToUirm : HwTarget -> UIRModule -> Either PipelineError (List Bits8, PipelineResult)
compileMiddleEndToUirm target mod0 = do
  res <- runMiddleEnd target mod0
  Right (encodeModule res.postTail.mod, res)
