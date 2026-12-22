-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module-level LLVM 24 orchestration in flat `Linear.ST`: single- and
||| multi-CGU emission, `tailcc`/attribute inference, sum release helpers,
||| NVPTX kernels, runtime entry trampoline, and consuming ordered emission.
module UOp.Emit.LLVM.Module

import Data.List.Quantifiers
import Data.List1
import Data.Maybe
import Data.String
import Linear.ST
import UOp.DisplayName
import UOp.Arena
import UOp.Emit.Driver
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.Drop
import UOp.Emit.LLVM.Control
import UOp.Emit.LLVM.Contraction
import UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Shard
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.ProfileHints
import UOp.Schedule.Contraction
import UOp.Schedule.Physical
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

||| Array clients lend raw storage and a fresh output. Managed Idris
||| functions keep their own calling convention and ownership lowering.
export
emitArrayModule : VerifiedKernel -> List LaunchArg -> Either String String
emitArrayModule kernel args = do
  body <- emitCpuContraction kernel args
  pure ("target triple = \"" ++ targetTriple (hwTargetId (kernelTarget kernel)) ++ "\"\n\n" ++ body)

-- 1. Runtime Entry Trampoline (`__idris_body`, `__idris_release_cells`, `@main`)

emitRuntimeEntry : ModCtx s -> String -> CallConv -> Ty -> ST s ()
emitRuntimeEntry mod entryName entryCC entryRetTy = do
  bodySym <- emitHelperFn mod bodyName lVoid "" [] CCC OptHot False (\ctx, _ => do
    cr <- emitCall ctx entryCC (llvmTy mod.layouts entryRetTy) entryName []
    whenST (isManagedTy entryRetTy) (emitDropOfTy ctx cr entryRetTy DropFull)
    emitRetVoid ctx)
  (rtTy, rtExtra) <- ifST mod.opts.checkedRuntime
    (do relSym <- emitHelperFn mod "__idris_release_cells" lVoid "" [] CCC OptColdSize False (\ctx, _ => do
          -- Each CAF owns its current payload, never its static header.
          (_, roots) <- readSTRef mod.cafGlobals
          emitReleaseCafRoots ctx roots
          emitRetVoid ctx)
        pure (", ptr", ", ptr " ++ llvmGlobalRef relSym))
    (pure ("", ""))
  addGlobal mod ("@__idris_program = private constant { ptr, i64" ++ rtTy
                 ++ " } { ptr " ++ llvmGlobalRef bodySym ++ ", i64 0" ++ rtExtra ++ " }, align 8")
  -- External `main(i32 %argc, ptr %argv)` calling `idris_rt_start[_checked]`
  mGrp <- internAttrGroup mod (targetFnAttrs mod.opts OptHot False)
  (dbgHdr, dbgLoc) <- attachFnDebug mod "main" "main" Nothing
  let hdr = "\ndefine " ++ (if mod.opts.emitNvptxIr then "" else "dso_local ")
            ++ "i32 @main(i32 %argc, ptr %argv)" ++ maybe "" (\g => " #" ++ show g) mGrp ++ dbgHdr ++ " {"
  withEmittedFnBuf mod hdr dbgLoc (\fb => do
    let ctx = MkEmitCtx mod fb
    startSym <- declRt mod (if mod.opts.checkedRuntime then "idris_rt_start_checked" else "idris_rt_start")
                  lVoid [lPtr, lI32, lPtr] EffDefault True False False
    _ <- emitCall ctx CCC lVoid startSym
           [mkConst lPtr "@__idris_program", mkReg lI32 "%argc", mkReg lPtr "%argv"]
    emitUnreachable ctx)

-- 2. Module & Sharded CGU Function Emission Orchestration

formatParamList : LayoutTable -> List (Ty, OwnershipMode) -> String
formatParamList tbl ps = fastJoinBy ", " (go 0 ps)
  where
    go : Nat -> List (Ty, OwnershipMode) -> List String
    go _ [] = []
    go k ((t, _) :: rest) =
      let attrs = valueAttrs tbl t
      in (showLlvmTy (llvmTy tbl t) ++ (if attrs == "" then " " else " " ++ attrs ++ " ") ++ "%arg" ++ show k)
         :: go (S k) rest

localFnAttrs : Bool -> FnGraph -> List (Maybe String)
localFnAttrs False _ = []
localFnAttrs True fg =
  let (noFree, noSy) = fnIsNoFree fg
  in [ if noFree then Just "nofree" else Nothing
     , if noFree && noSy then Just "nosync" else Nothing
     , if fnIsMustProgress fg then Just "mustprogress" else Nothing ]

-- Keep each definition together with the exact ABI selected for its body.
-- A missing signature cannot be replaced with the C calling convention.
emitCrossCguFnDecl : ModCtx s -> Nat -> ST s ()
emitCrossCguFnDecl mod idx = do
  Just sig <- readSTVec mod.fnSigsByIdx idx
    | Nothing => recordError mod "missing cross-unit function"
  let fg      = sig.graph
      localOn = not mod.opts.emitNvptxIr
      fnAttrs = fmtAttrs (Just "nounwind" :: localFnAttrs localOn fg)
      pSpecs  = map (\(t, _) => (llvmTy mod.layouts t, valueAttrs mod.layouts t)) fg.params
  ignore $ declareHiddenExtern mod
    (MkExternDecl fg.fnName (valueAttrs mod.layouts fg.retTy) fnAttrs sig.retTy pSpecs localOn sig.cc)

firstRealLoc : List UOpNode -> Maybe Loc
firstRealLoc [] = Nothing
firstRealLoc (nd :: rest) = case nd.instr of
  InstGuard _ _ loc => if loc.file /= "" && loc.line > 0 then Just loc else firstRealLoc rest
  InstCrash _ loc   => if loc.file /= "" && loc.line > 0 then Just loc else firstRealLoc rest
  InstMemoForce loc => if loc.file /= "" && loc.line > 0 then Just loc else firstRealLoc rest
  _                 => firstRealLoc rest

moduleFileFromDispName : String -> Maybe Loc
moduleFileFromDispName disp = case takeUpperMod (forget (split (== '.') disp)) of
  [] => Nothing
  ms => Just (MkLoc (fastJoinBy "/" ms ++ ".idr") 1 1)
  where
    takeUpperMod : List String -> List String
    takeUpperMod (seg :: rs@(_ :: _)) = case unpack seg of
      (c0 :: _) => if c0 >= 'A' && c0 <= 'Z' then seg :: takeUpperMod rs else []
      []        => []
    takeUpperMod _ = []

emitModuleFn : ModCtx s -> Bool -> Nat -> ST s ()
emitModuleFn mod hasMainEntry idx = do
  Just sig <- readSTVec mod.fnSigsByIdx idx
    | Nothing => recordError mod "missing function definition"
  let fg = sig.graph
  (fnTier, fnNoInline) <- map (fromMaybe (OptHot, False)) (readSTVec mod.fnOptTiers idx)
  let baseAttrs = targetFnAttrs mod.opts fnTier fnNoInline
      isHotFn   = case fnTier of
                    OptHot => fnHotness mod.opts.profileHints fg.fnName == HotHint
                    _      => False
      fullAttrs = fmtAttrs
                    ((if baseAttrs == "" then Nothing else Just baseAttrs)
                     :: localFnAttrs (not mod.opts.emitNvptxIr) fg
                     ++ [if isHotFn then Just "hot" else Nothing])
  mGrp <- internAttrGroup mod fullAttrs
  let dispName = displayFnName fg.fnName
      mDbgLoc  = if isJust mod.debugCtx then firstRealLoc fg.nodes <|> moduleFileFromDispName dispName else Nothing
  (dbgHdr, dbgLoc) <- attachFnDebug mod dispName fg.fnName mDbgLoc
  profMd <- case fnEntryCountHint mod.opts.profileHints fg.fnName of
    Nothing => pure ""
    Just cnt => map (\mid => " !prof !" ++ show mid) (internMd mod ("!{!\"function_entry_count\", i64 " ++ show cnt ++ "}"))
  let qual = case mod.shardRole of
               ShardSingle => (if hasMainEntry then "internal " else "") ++ (if mod.opts.emitNvptxIr then "" else "dso_local ")
               _           => if mod.opts.emitNvptxIr then "hidden " else "dso_local hidden "
      ra   = case valueAttrs mod.layouts fg.retTy of "" => ""; a => a ++ " "
      hdr  = "\ndefine " ++ qual ++ targetCC mod.opts sig.cc ++ ra ++ showLlvmTy sig.retTy
             ++ " " ++ sig.globalRef ++ "(" ++ formatParamList mod.layouts fg.params ++ ")"
             ++ maybe "" (\g => " #" ++ show g) mGrp ++ dbgHdr ++ profMd ++ " {"
  withEmittedFnBuf mod hdr dbgLoc (\fb => emitFunctionBody (MkEmitCtx mod fb) fg sig.cc)
  whenST (mod.opts.emitNvptxIr && isGpuKernelFn fg) (ignore (pushSTVec mod.nvptxKernels fg.fnName))

data EntryMode = LibraryOrKernel | ExecutableEntry FnEmitSig

resolveEntry : ModCtx s -> Either AdmitError EntryMode
resolveEntry mod =
  if mod.opts.emitNvptxIr || mod.shardRole == ShardMultiLeaf || hwBackend mod.opts.target.hw == BackendWasm64
    then Right LibraryOrKernel
    else ExecutableEntry <$> imageEntry ProgramImage mod.uir.entryName (\ef => ef.graph.params)
                               (smLookup mod.uir.entryName mod.fnSigByName)

emitShardST : ModCtx s -> Bool -> CguShard -> ST s ()
emitShardST base hasSharedPop shard = do
  let mod = { shardRole := shard.role } base
  Right entryMode <- pure (resolveEntry mod) | Left err => recordError mod (show err)
  let hasMain = case entryMode of ExecutableEntry _ => True; LibraryOrKernel => False
  emitSumReleases mod hasSharedPop shard.releases
  forEachST shard.externCallees (emitCrossCguFnDecl mod)
  forEachST shard.fnEntries (\(idx, _) => unlessST !(hasError mod) (emitModuleFn mod hasMain idx))
  unlessST !(hasError mod) $ case entryMode of
    LibraryOrKernel => pure ()
    ExecutableEntry ef => emitRuntimeEntry mod ef.graph.fnName ef.cc ef.graph.retTy

public export
emitAllST : ModCtx s -> ST s ()
emitAllST mod =
  let sh = singleUnit mod.uir (releaseGroups mod.layouts mod.opts)
  in do indexSteps mod.sumSccGroup sh.releases
        emitShardST mod (any needsSharedPop sh.releases) sh

-- Drain each module section in canonical byte order via `popSTVec`, releasing
-- every `ModCtx` vector slot without intermediate `chunks` or section copies.

planBaseSrc : LlvmEmitOptions -> String
planBaseSrc opts = if opts.programName == "" then "idris_module" else opts.programName

drainVecBack : STVec s a -> (Nat -> a -> b -> b) -> b -> ST s b
drainVecBack vec step acc = lenSTVec vec >>= go acc
  where
    go : b -> Nat -> ST s b
    go acc Z = pure acc
    go acc (S k) = case !(popSTVec vec) of
      Just x  => go (step k x acc) k
      Nothing => go acc k

drainPrefixed : STVec s String -> (Nat -> String -> List String -> List String) -> List String -> ST s (List String)
drainPrefixed vec step tail =
  ifST (!(lenSTVec vec) == 0) (pure tail) (map ("\n" ::) (drainVecBack vec step tail))

kernelMd : Nat -> List String -> (List String, List (Nat, String))
kernelMd _ [] = ([], [])
kernelMd start ks = go start ks [] []
  where
    go : Nat -> List String -> List String -> List (Nat, String) -> (List String, List (Nat, String))
    go _ [] refs ex = (["!nvvm.annotations = !{" ++ fastJoinBy ", " (reverse refs) ++ "}"], reverse ex)
    go i (nm :: rs) refs ex =
      go (S i) rs (("!" ++ show i) :: refs) ((i, "!{ptr " ++ llvmGlobalRef nm ++ ", !\"kernel\", i32 1}") :: ex)

drainModuleWithNameST : ModCtx s -> String -> ST s (List String)
drainModuleWithNameST mod srcName = do
  baseMdLen <- lenSTVec mod.mdList
  ks <- drainVecBack mod.nvptxKernels (\_, k, acc => k :: acc) []
  let pie = S baseMdLen
      picPie = [(baseMdLen, "!{i32 8, !\"PIC Level\", i32 2}"), (pie, "!{i32 7, !\"PIE Level\", i32 2}")]
      (next0, flagNamed, flagExtra) : (Nat, List String, List (Nat, String)) =
        if mod.opts.emitNvptxIr || hwBackend mod.opts.target.hw == BackendWasm64
          then (baseMdLen, [], [])
          else case mod.debugCtx of
            Nothing => (S pie, ["!llvm.module.flags = !{!" ++ show baseMdLen ++ ", !" ++ show pie ++ "}"], picPie)
            Just d =>
              ( S (S (S pie))
              , [ "!llvm.dbg.cu = !{!" ++ show d.cuId ++ "}"
                , "!llvm.module.flags = !{!" ++ show baseMdLen ++ ", !" ++ show pie ++ ", !" ++ show (S pie) ++ ", !" ++ show (S (S pie)) ++ "}" ]
              , picPie ++ [(S pie, "!{i32 7, !\"Dwarf Version\", i32 4}"), (S (S pie), "!{i32 2, !\"Debug Info Version\", i32 3}")])
      (nvNamed, nvExtra) = kernelMd next0 ks
      fmtMd = \mid, rhs => "!" ++ show mid ++ " = " ++ rhs ++ "\n"
  sec8 <- ifST (baseMdLen == 0 && isNil flagExtra && isNil nvExtra) (pure [])
            (map ("\n" ::) (drainVecBack mod.mdList (\mid, rhs, acc => fmtMd mid rhs :: acc) (map (uncurry fmtMd) (flagExtra ++ nvExtra))))
  let sec7 = case flagNamed ++ nvNamed of [] => sec8; ns => "\n" :: fastUnlines ns :: sec8
  sec6 <- drainPrefixed mod.attrGroupList (\gid, txt, acc => ("attributes #" ++ show gid ++ " = { " ++ txt ++ " }\n") :: acc) sec7
  sec5 <- drainVecBack mod.emittedFns (\_, body, acc => body :: acc) sec6
  sec4 <- drainVecBack mod.helperFns (\_, body, acc => "\n" :: body :: acc) sec5
  sec3 <- drainPrefixed mod.externDecls (\_, line, acc => line :: "\n" :: acc) sec4
  sec2 <- drainPrefixed mod.globals (\_, line, acc => line :: "\n" :: acc) sec3
  let (triple, dl) = if mod.opts.emitNvptxIr
                       then (targetTriple (TgtPtx PtxSm86), targetDataLayout (TgtPtx PtxSm86))
                       else (targetTriple mod.opts.target.targetId, mod.opts.target.dataLayout)
  pure (fastUnlines [ "source_filename = \"" ++ escapeLlvmString srcName ++ "\""
                    , "target datalayout = \"" ++ dl ++ "\""
                    , "target triple = \"" ++ triple ++ "\"" ] :: sec2)

public export
renderModuleST : ModCtx s -> ST s (List String)
renderModuleST mod = drainModuleWithNameST mod (planBaseSrc mod.opts)

||| Sealed receipt tied to exact shard `sh` of `plan`; private constructor
||| prevents forging, swapping, duplicating, or cross-plan reuse (erased indices).
export
data ShardReceipt : (0 plan : ShardPlan modUir tbl) -> (0 sh : CguShard) -> (0 f : CguShard -> Type) -> Type where
  MkShardReceipt : (payload : f sh) -> ShardReceipt plan sh f

export
receiptValue : ShardReceipt plan sh f -> f sh
receiptValue (MkShardReceipt x) = x

||| Sealed ordered drain matching `shards` of `plan` one-for-one in exact order.
export
data OrderedUnits : (0 plan : ShardPlan modUir tbl) -> (0 shards : List CguShard) -> (0 f : CguShard -> Type) -> Type where
  EndUnits : OrderedUnits plan [] f
  NextUnit : ShardReceipt plan sh f -> OrderedUnits plan more f -> OrderedUnits plan (sh :: more) f

export
unconsUnits : OrderedUnits plan (sh :: more) f -> (ShardReceipt plan sh f, OrderedUnits plan more f)
unconsUnits (NextUnit r xs) = (r, xs)

export
toListUnits : ({0 sh : CguShard} -> ShardReceipt plan sh f -> b) -> OrderedUnits plan shards f -> List b
toListUnits _ EndUnits = []
toListUnits g (NextUnit r xs) = g r :: toListUnits g xs

export
unitPayloads : OrderedUnits plan shards f -> All f shards
unitPayloads EndUnits = []
unitPayloads (NextUnit r xs) = receiptValue r :: unitPayloads xs

data PlanIndex : Type where
  MkPlanIndex : List FnEmitSig -> StrMap FnEmitSig -> List (FnOptTier, Bool) ->
                List (Nat, Either () (List Nat)) -> List (Nat, Nat) -> Bool -> PlanIndex

buildPlanIndex : (modUir : UIRModule) -> (tbl : LayoutTable) -> LlvmEmitOptions -> List CguShard -> PlanIndex
buildPlanIndex modUir tbl opts shards = runST (\s => do
  shared <- newSharedModMeta {s} modUir tbl opts
  indexShards shared shards
  ctx <- newModCtxFromShared modUir tbl opts shared 0
  (unsized, steps) <- foldListST (\(us, st), si => do
    us' <- case !(lookupSumEntry ctx.unsizedCells si.sumId) of
             Nothing => pure us
             Just RawSum => pure ((si.sumId, Left ()) :: us)
             Just (ReusedCtors cm) => map (\cs => (si.sumId, Right (map fst cs)) :: us) (toListNatMap cm)
    st' <- map (maybe st (\c => (si.sumId, c) :: st)) (lookupSumEntry ctx.sumSccGroup si.sumId)
    pure (us', st')) ([], []) tbl.sums
  pure (MkPlanIndex !(toListSTVec ctx.fnSigsByIdx) ctx.fnSigByName !(toListSTVec ctx.fnOptTiers)
          unsized steps (any (any needsSharedPop . releases) shards)))

ctxFromPlanIndex : UIRModule -> LayoutTable -> LlvmEmitOptions -> PlanIndex -> Nat -> ST s (ModCtx s)
ctxFromPlanIndex modUir tbl opts (MkPlanIndex sigs sigMap tiers us st _) fnHint = do
  let eUir = MkUIRModule "" [] [] []
      eTbl = mkLayoutTable opts.target.hw []
  base <- newSharedModMeta eUir eTbl opts >>= \sh => newModCtxFromShared eUir eTbl opts sh fnHint
  unsized <- newSumTable tbl
  forEachST us (\(sid, e) => case e of
    Left () => putSumEntry unsized sid RawSum
    Right cs => fromListNatMap (length cs) (map (, ()) cs) >>= putSumEntry unsized sid . ReusedCtors)
  steps <- newSumTable tbl
  forEachST st (\(sid, c) => putSumEntry steps sid c)
  pure ({ uir := modUir, layouts := tbl, unsizedCells := unsized, fnSigsByIdx := !(fromListSTVec sigs)
        , fnSigByName := sigMap, fnOptTiers := !(fromListSTVec tiers), atomPool := !(newSumTable tbl)
        , sumReleaseKnown := !(newSTBitSet (sumCount tbl))
        , sumReleaseChildDone := !(newSTBitSet (sumCount tbl)), sumSccGroup := steps } base)

emitCtxShardST : ModCtx s -> Bool -> CguShard -> ST s (Either String (List String))
emitCtxShardST ctx hasSharedPop shard = do
  emitShardST ctx hasSharedPop shard
  case !(readSTRef ctx.errRef) of
    Just err => do
      forEachST [ctx.globals, ctx.externDecls, ctx.helperFns, ctx.emittedFns,
                 ctx.attrGroupList, ctx.nvptxKernels, ctx.mdList] clearSTVec
      pure (Left err)
    Nothing =>
      let srcName = case shard.role of
                      ShardSingle => planBaseSrc ctx.opts
                      _ => planBaseSrc ctx.opts ++ ".cgu" ++ show shard.shardIdx
      in map Right (drainModuleWithNameST ctx srcName)

||| Index `plan` once, emit and drain one shard at a time into `sink`, and seal
||| each receipt to its exact shard and plan. Stops on the first error.
export
consumeLlvmShards :
  {0 f : CguShard -> Type} ->
  (modUir : UIRModule) -> (tbl : LayoutTable) -> LlvmEmitOptions -> (plan : ShardPlan modUir tbl) ->
  ((sh : CguShard) -> List String -> IO (Either String (f sh))) ->
  IO (Either String (OrderedUnits plan (codeUnits plan) f))
consumeLlvmShards modUir tbl opts plan sink with (codeUnits plan)
  _ | [] = pure (Right EndUnits)
  _ | shards@(_ :: _) = go (buildPlanIndex modUir tbl opts shards) shards
    where
      go : PlanIndex -> (rem : List CguShard) -> IO (Either String (OrderedUnits plan rem f))
      go _ [] = pure (Right EndUnits)
      go idx@(MkPlanIndex _ _ _ _ _ pop) (sh :: rest) =
        case runST (\s => ctxFromPlanIndex {s} modUir tbl opts idx (length sh.fnEntries) >>= \ctx => emitCtxShardST ctx pop sh) of
          Left err => pure (Left err)
          Right ir => do
            Right item <- sink sh ir | Left err => pure (Left err)
            Right more <- go idx rest | Left err => pure (Left err)
            pure (Right (NextUnit (MkShardReceipt item) more))
