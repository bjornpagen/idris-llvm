-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.Stack

import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Emit.Error
import UOp.Emit.Delivery
import UOp.Emit.LLVM.Shard
import Front
import UOp.ExtSym
import UOp.Pass.FrameCycles
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Release
import UOp.Pass.Pipeline
import UOp.Op
import UOp.Pass.STTables
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.Rust
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

public export
record LlvmEmitOptions where
  constructor MkLlvmEmitOptions
  target         : TargetProfile
  checkedRuntime : Bool
  optimize       : Bool
  debugInfo      : Bool
  programName    : String
  rustImports    : RustRegistry
  frameRoles     : FnFacts FrameRole

public export
data Managed : BackendKind -> ImageKind -> Type where
  NativeImage : Managed BackendCpu ProgramImage
  PortableImage : Managed BackendWasm64 (LibraryImage contract)

-- Only the checked result determines the callable and runtime conventions.
public export
llvmOptions : (src : SourceGraph hw imports) -> TargetProfile -> RustRegistry ->
              PipelineResult imports hw src -> LlvmEmitOptions
llvmOptions src target imports result =
  let run = src.intent in MkLlvmEmitOptions target run.checked run.improve run.debug
                       run.programName imports (emissionRoles result)

export
data Image : (0 src : SourceGraph hw imports) -> (0 kind : ImageKind) -> (0 opts : LlvmEmitOptions) -> Type where
  Rendering : {0 src : SourceGraph hw imports} -> {0 tp : TargetProfile} ->
              (p : PipelineResult imports hw src) -> (0 same : tp.hw = hw) ->
              (0 managed : Managed (hwBackend hw) src.product) -> (0 permission : Permission src) ->
              (0 physical : machineOutput src.intent.artifact = True) ->
              Image src src.product (llvmOptions src tp imports p)

export
(.result) : {0 src : SourceGraph hw imports} -> Image src kind opts -> PipelineResult imports hw src
(.result) (Rendering result _ _ _ _) = result

export
renderImage : (src : SourceGraph hw imports) -> (tp : TargetProfile) -> (imports' : RustRegistry) ->
              (planned : PipelineResult imports hw src) -> (0 same : tp.hw = hw) -> (0 registry : imports' = imports) ->
              (0 managed : Managed (hwBackend hw) src.product) -> (0 permission : Permission src) ->
              (0 physical : machineOutput src.intent.artifact = True) ->
              Image src src.product (llvmOptions src tp imports' planned)
renderImage src tp _ planned same Refl managed permission physical =
  Rendering {src} {tp} planned same managed permission physical

export
(.redZoneBytes) : TargetProfile -> Nat
(.redZoneBytes) tp = case tp.targetId of
  TgtMac _ => 128
  TgtIos _ => 128
  TgtX86 _ => 128
  _        => 0

export
insertMaxStr : String -> Nat -> StrMap Nat -> StrMap Nat
insertMaxStr k v m =
  case smLookup k m of
    Just old => smInsert k (maxOf old v) m
    Nothing  => smInsert k v m

export
smEntries : StrMap v -> List (String, v)
smEntries m = go m []
  where
    go : StrMap v -> List (String, v) -> List (String, v)
    go SME acc = acc
    go (SMT _ l _ k v r) acc = go l ((k, v) :: go r acc)

public export
mergeFrameSizes : StrMap Nat -> StrMap Nat -> StrMap Nat
mergeFrameSizes a b = foldl (\acc, (k, v) => insertMaxStr k v acc) a (smEntries b)

public export
record StackReport where
  constructor MkStackReport
  maxFrameBytes, maxStackBytes : Nat

public export
Eq StackReport where
  a == b = a.maxFrameBytes == b.maxFrameBytes && a.maxStackBytes == b.maxStackBytes

public export
Show StackReport where
  show r = "maxFrame=" ++ show r.maxFrameBytes ++ "B maxStack=" ++ show r.maxStackBytes ++ "B"

-- Both tail conventions move the argument area on a replacement, and take
-- the same arguments in registers on x86-64. The anchor is just
-- above the incoming arguments, including padding. The saved PC on x86
-- is charged by the ordinary caller and stays constant on a replacement.
export
returnSlot : TargetProfile -> Nat
returnSlot tp = if isX86Target tp.targetId then wordBytes else 0

-- Both scalar register banks cover this prefix. After the first aggregate
-- a bank may have been exhausted by a consecutive group. Allow every
-- remaining value on the stack. A builder is four machine words.
scalarArg : Maybe LayoutTable -> Ty -> Bool
scalarArg _ (TProd (_ :: _)) = False
scalarArg _ TBuilder = False
scalarArg _ (TVec _ _) = False
scalarArg (Just lays) (TSum sid) =
  maybe True (\si => not (sumIsInlineAggregate si.repr)) (findSum sid lays)
scalarArg _ _ = True

-- A fixed vector can be split, widened or scalarized. Allow each lane
-- one native vector slot and up to another slot of alignment padding.
mutual
  argumentBytes : Maybe LayoutTable -> Nat -> Ty -> Nat
  argumentBytes ml v (TProd (t :: ts)) = argumentBytes ml v t + fieldBytes ml v ts
  argumentBytes _  v (TVec n _) = n * (v + v)
  argumentBytes _  _ TBuilder = builderBytes
  argumentBytes (Just lays) _ (TSum sid) = case findSum sid lays of
    Just si => case si.repr of
      SLInlineProd _ sa         => max wordBytes (alignUp sa.byteSize A8)
      SLInlineOption _ _ _ sa   => max wordBytes (alignUp sa.byteSize A8)
      SLInlineEither _ _ _ _ sa => max wordBytes (alignUp sa.byteSize A8)
      _ => wordBytes
    Nothing => wordBytes
  argumentBytes _  _ _ = wordBytes

  fieldBytes : Maybe LayoutTable -> Nat -> List Ty -> Nat
  fieldBytes _  _ [] = 0
  fieldBytes ml v (t :: ts) = argumentBytes ml v t + fieldBytes ml v ts

-- Reserve ordinary arguments too. A caller may adjust its stack at
-- the call site instead of reserving a fixed outgoing area at entry.
export
incomingArea : Maybe LayoutTable -> TargetProfile -> CallConv -> Ty -> List (Ty, a) -> Nat
incomingArea ml tp cc result args =
  let registers : Nat = if isArm64Target tp.targetId then 8
                        else if isX86Target tp.targetId then 6
                        else 0
      slot = if cc == CCTail then returnSlot tp else 0
      simd = if isX86Target tp.targetId then divNatNZ (hwVectorBits tp.hw) 8 ItIsSucc else 16
      raw = if scalarArg ml result then spilled simd registers args
            else wordBytes + spilled simd 0 args
  in if registers == 0 then 0 else minus (16 * divNatNZ (raw + slot + 15) 16 ItIsSucc) slot
  where
    spilled : Nat -> Nat -> List (Ty, a) -> Nat
    spilled v k [] = 0
    spilled v (S k) ((t,_) :: rest) =
      if scalarArg ml t then spilled v k rest else argumentBytes ml v t + spilled v 0 rest
    spilled v Z ((t,_) :: rest) = argumentBytes ml v t + spilled v 0 rest

record StackActivation where
  constructor Calls
  symbol : String
  incoming : Nat
  edges : List (FnId, Transfer)

-- A release SCC already has a single depth. Keep each member's retained
-- calls paired with its own frame. The member with the largest frame need
-- not be the one with the deepest callee.
Vertices : Type -> Type
Vertices s = STMap FnId s (List StackActivation)

record Component where
  constructor TogetherAt
  indices : List FnId
  frames : List StackActivation
  depthBound : Nat

export
data StackPlan = Components TargetProfile (Bound Functions) (StrMap ()) (List Component)

-- Only our emitter asks LLVM for frame sizes, so every row is a function
-- of the plan, an export adapter or a function of an imported package.
-- LLVM names a copy after its original (`f.llvm.1.specialized.2`) and may
-- delete the original. The largest copy stands for it: a copy can lose
-- calls or absorb a callee, but it gains no callee the plan lacks. Any
-- other row would be a frame that the bound leaves out.
export
claimFrames : List RustPackage -> StackPlan -> StrMap Nat -> StrMap Nat -> Either CompileError (StrMap Nat)
claimFrames imports (Components _ _ names _) measured rows =
  foldlM (\acc, (name, size) => claim name size acc (reverse (forget (split (== '.') name)))) measured (smEntries rows)
  where
    known : String -> Bool
    known name = isJust (smLookup name names) || isPrefixOf "__idris_invoke_" name
      || any (\p => isJust (lookup name p.helpers) || any ((== name) . (.symbol)) p.leaves) imports

    claim : String -> Nat -> StrMap Nat -> List String -> Either CompileError (StrMap Nat)
    claim name size acc parts =
      let original = joinBy "." (reverse parts)
      in if known original then Right (insertMaxStr original size acc) else case parts of
           _ :: kind :: older => if kind == "llvm" || kind == "specialized" then claim name size acc older
                                 else Left (UnownedFrame name)
           _ => Left (UnownedFrame name)

-- Verify that every intra-component RetainFrame edge strictly decrements a
-- trailing unsigned 32-bit countdown parameter checked for zero at entry, and
-- that every external caller supplies a constant upper bound on that parameter.
verifyBoundedCycleST : STMap FnId s FnGraph -> STSet FnId s -> STIdTable FnId s (List FnId) ->
                       List FnId -> STSet FnId s -> ST s (Maybe Nat)
verifyBoundedCycleST fns tailCC callersOf part inside = do
  okRef <- newSTRef True
  budgetRef <- newSTRef (the Nat 0)
  forEachST part (\i => whenST !(readSTRef okRef) $ do
      Just fg <- lookupST fns i | Nothing => writeSTRef okRef False
      ifST (any (isValueSubRgnKind . (.kind)) fg.regions) (writeSTRef okRef False) $ do
        Just root <- pure (fastRootRegion fg) | Nothing => writeSTRef okRef False
        Just (MkBlockArg bId (TInt W32 Unsigned) _) <- pure (last' root.args)
          | _ => writeSTRef okRef False
        ns <- loadNodeTblST fg.nodes
        Just sw <- lookupST ns root.term | Nothing => writeSTRef okRef False
        (InstSwitch [(0, rSlow)] rBody, [sc]) <- pure (sw.instr, sw.src)
          | _ => writeSTRef okRef False
        ifST (sc /= bId || rSlow == rBody) (writeSTRef okRef False) $ do
          rgnMap <- loadRgnTblST fg.regions
          slowRgns <- computeDescRgnsST rgnMap fg.regions (regionCapacity fg) rSlow
          setBitST slowRgns root.rgnId
          callerTail <- testBitST tailCC i
          let isSubOne : UOpId -> ST s Bool
              isSubOne u = do
                Just n <- lookupST ns u | Nothing => pure False
                (InstAlu AluSub, [x, y]) <- pure (n.instr, n.src) | _ => pure False
                ifST (x /= bId) (pure False) $ do
                  Just k <- lookupST ns y | Nothing => pure False
                  case k.instr of
                    InstConst (CBits W32 Unsigned raw) => pure (maskBits W32 raw == 1)
                    _ => pure False
          forEachST fg.nodes (\nd => whenST !(readSTRef okRef) $ case directCall nd of
            Nothing => pure ()
            Just ct => whenJustST !(lookupST fns ct.callee) (\callee => whenST !(testBitST inside ct.callee) $ do
              inSlow <- testBitST slowRgns nd.home
              ifST inSlow (writeSTRef okRef False) $ do
                Just arg <- pure (last' nd.src) | Nothing => writeSTRef okRef False
                isRetain <- case nd.instr of
                  InstCall _ => pure True
                  InstTailCall _ => do
                    calleeTail <- testBitST tailCC ct.callee
                    pure (case tailTransfer (returnSite True) (if callerTail then CCTail else CCC)
                                 (if calleeTail then CCTail else CCC) fg.retTy callee.retTy of
                            RetainFrame => True
                            ReplaceFrame => False)
                  _ => pure True
                valid <- ifST isRetain (isSubOne arg)
                           (ifST (arg == bId) (pure True) (isSubOne arg))
                unlessST valid (writeSTRef okRef False))))
  -- Verify every external caller supplies a constant u32 budget.
  forEachST part (\v => whenST !(readSTRef okRef) $ do
    Just callers <- readIdTable callersOf v | Nothing => writeSTRef okRef False
    forEachST callers (\u => whenST !(readSTRef okRef) $ do
      inPart <- testBitST inside u
      unlessST inPart $ do
          Just callerFg <- lookupST fns u | Nothing => writeSTRef okRef False
          cns <- loadNodeTblST callerFg.nodes
          forEachST callerFg.nodes (\nd => whenST !(readSTRef okRef) $ case directCall nd of
            Nothing => pure ()
            Just ct => whenST (ct.callee == v) $ do
                Just arg <- pure (last' nd.src) | Nothing => writeSTRef okRef False
                Just cNd <- lookupST cns arg | Nothing => writeSTRef okRef False
                case cNd.instr of
                  InstConst (CBits W32 Unsigned raw) =>
                    modifySTRef budgetRef (maxOf (cast (maskBits W32 raw)))
                  _ => writeSTRef okRef False)))
  ok <- readSTRef okRef
  k <- readSTRef budgetRef
  pure (if ok then Just (max 1 k) else Nothing)

lost : VerifyError -> CompileError
lost = BrokenGraph . ErrAdmitVerify

-- Only entry-reachable components can contribute to the bound. All
-- successors precede their callers in Tarjan order.
sealStackST : TargetProfile -> (hosts : List String) -> (roots, end : Bound Functions) -> STMap FnId s FnGraph ->
              STSet FnId s -> Vertices s -> ST s (Either CompileError StackPlan)
sealStackST tp hosts roots end fns tailCC rows = do
  adj <- newSTIdTable end (the (List FnId) [])
  callersOf <- newSTIdTable end (the (List FnId) [])
  -- An unreachable function can still be emitted, so it keeps its name.
  names <- newSTRef (foldr (\name => smInsert name ()) smEmpty hosts)
  forIdsST end (\i => do
    Just members <- lookupST rows i | Nothing => pure ()
    modifySTRef names (\seen => foldr (\row => smInsert row.symbol ()) seen members)
    let es = foldr (\row, rest => foldr ((::) . fst) rest row.edges) [] members
    writeIdTable adj i es
    forEachST es (\v => modifyIdTable callersOf v (i ::)))
  parts <- idComponentsST adj
  inside <- newSTBitSet end
  reached <- newSTBitSet end
  err <- newSTRef (the (Maybe CompileError) Nothing)
  groups <- newSTRef (the (List Component) [])
  forEachST (reverse parts) (\part => do
    active <- anyListST (\i => if within roots i then containsST rows i else testBitST reached i) part
    whenST active $ do
      forEachST part (setBitST inside)
      cycle <- newSTRef (the (Maybe CompileError) Nothing)
      members <- foldListST (\acc, i => do
        Just frames <- lookupST rows i
          | Nothing => do writeSTRef err (Just (lost (ErrMissingFunction i)))
                          pure acc
        forEachST frames (\row => forEachST row.edges (\(v,t) => do
          unlessST (within roots v) (setBitST reached v)
          case t of
            ReplaceFrame => pure ()
            RetainFrame => do
              cyclic <- testBitST inside v
              whenST cyclic (modifySTRef cycle (<|> Just (StackCycle row.symbol)))))
        pure (frames ++ acc)) [] part
      bound <- case !(readSTRef cycle) of
        Nothing => pure (the Nat 0)
        found => do
          mb <- verifyBoundedCycleST fns tailCC callersOf part inside
          case mb of
            Just k => pure k
            Nothing => do
              writeSTRef err found
              pure 0
      forEachST part (clearBitST inside)
      modifySTRef groups (TogetherAt part members bound ::))
  Nothing <- readSTRef err | Just e => pure (Left e)
  Right <$> (Components tp end <$> readSTRef names <*> readSTRef groups)

record Disposal where
  constructor Release
  full, children : FnId
  kind : ReleaseKind

record StackGraph (0 s : Type) where
  constructor Graph
  rows : Vertices s
  next : STRef s (Bound Functions)
  finalizer : Maybe FnId
  sums : SumTable s Disposal
  failed : STRef s (Maybe CompileError)

-- The functions of the runtime are numbered after those of the program.
addRow : Vertices s -> STRef s (Bound Functions) -> List StackActivation -> ST s FnId
addRow rows next row = do
  fn <- allotST next
  insertST rows fn row
  pure fn

connect : StackGraph s -> FnId -> FnId -> Transfer -> ST s ()
connect g i j how = do
  Just (caller :: rest) <- lookupST g.rows i
    | _ => writeSTRef g.failed (Just (lost (ErrMissingFunction i)))
  insertST g.rows i ({ edges := (j,how) :: caller.edges } caller :: rest)

dropValue : StackGraph s -> FnId -> Ty -> ST s ()
dropValue g i ty = forEachST (releaseTargets (sumTableLayouts g.sums) ty) (\sid => do
  Just dest <- lookupSumEntry g.sums sid | Nothing => pure ()
  connect g i dest.full RetainFrame)

-- Each full-release group is already maximal under musttail or an iterative
-- spine loop. A reset retains the child helper even when it calls back into
-- that group.
releaseGraph : Nat -> StackGraph s -> List ReleaseGroup -> ST s ()
releaseGraph tailBase g groups = do
  let lays = sumTableLayouts g.sums
  forEachST groups (\group => do
    full <- addRow g.rows g.next (if needsSharedPop group then [Calls sccPopName tailBase []] else [])
    forEachST group.members (\si => do
      children <- addRow g.rows g.next [Calls (sumReleaseChildName si.sumId) 0 []]
      putSumEntry g.sums si.sumId (Release full children group.releaseKind)))
  forEachST groups (\group => forEachST group.members (\si => do
    Just node <- lookupSumEntry g.sums si.sumId | Nothing => writeSTRef g.failed (Just (lost (ErrOpenType (TSum si.sumId))))
    Just peers <- lookupST g.rows node.full | Nothing => writeSTRef g.failed (Just (lost (ErrOpenType (TSum si.sumId))))
    insertST g.rows node.full (Calls (sumReleaseName si.sumId) (if isSteppedKind node.kind then tailBase else 0) [] :: peers)
    eachReleaseTarget lays si (\sid => do
      Just dest <- lookupSumEntry g.sums sid | Nothing => pure ()
      connect g node.children dest.full RetainFrame
      unlessST (sameReleaseCycle node.kind dest.kind)
               (connect g node.full dest.full RetainFrame))))

-- Only subtrees of a value-producing region return into a continuation.
-- The same parent walk classifies these sites during tail lowering.
callsST : StackGraph s -> STMap FnId s FnGraph -> STSet FnId s -> FnGraph -> ST s ()
callsST g fns tailCC f = do
  leaves <- leavesFnST f
  caller <- testBitST tailCC f.fnId
  defs <- newSTRef (the (Maybe (STMap UOpId s Definition)) Nothing)
  forEachST f.nodes (\nd => do
    let call = \fn, isTail => case !(lookupST fns fn) of
          Nothing => writeSTRef g.failed (Just (lost (ErrTypeMismatch nd.nodeId (TCRUnknownCallee fn))))
          Just target => do
            transfer <- ifST isTail (do
              callee <- testBitST tailCC fn
              outer <- leaves nd.home
              pure (tailTransfer (returnSite outer)
                     (if caller then CCTail else CCC) (if callee then CCTail else CCC)
                     f.retTy target.retTy)) (pure RetainFrame)
            connect g f.fnId fn transfer
    let release = \x => do
          seen <- readSTRef defs
          table <- case seen of
            Just d => pure d
            Nothing => do
              d <- definitionTableST f
              writeSTRef defs (Just d)
              pure d
          Just arg <- lookupNatMap table x | Nothing => writeSTRef g.failed (Just (lost (ErrMissingNode x)))
          case (nd.instr, defTy arg) of
            -- Fused unpack bypasses the helper, but its children fit the
            -- same entry bound (fusedDropBound).
            (InstReset ReleaseFields, TSum id) => do
              Just route <- lookupSumEntry g.sums id | Nothing => pure ()
              connect g f.fnId route.children RetainFrame
            (_, ty) => dropValue g f.fnId ty
    case nd.instr of
      InstCall fn => call fn False
      InstTailCall fn => call fn True
      InstAlloc AllocCaf => whenJustST g.finalizer (\j => dropValue g j nd.ty)
      InstDrop DropFull => forEachST nd.src release
      InstDrop DropUniqueDeep => forEachST nd.src release
      InstReset ReleaseFields => whenJustST (head' nd.src) release
      InstStore => whenJustST (head' (reverse nd.src)) release
      _ => pure ())

planStack : (src : SourceGraph hw imports) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
            ShardPlan (emissionModule image.result) (emissionLayouts image.result) ->
            Either CompileError StackPlan
planStack src opts image plan = runST (\s => do
  let tp = opts.target
      checked = opts.checkedRuntime
      m = emissionModule image.result
      lays = emissionLayouts image.result
      isWasm = hwBackend tp.hw == BackendWasm64
  Right () <- pure (distinctLabels m.fns) | Left err => pure (Left (BrokenGraph err))
  let legal = case (src.product, codeUnits plan) of
        (ProgramImage, _ :: _) => True
        (LibraryImage _, [_]) => True
        _ => False
  True <- pure legal | False => pure (Left WrongUnits)
  False <- pure (isWasm && checked) | True => pure (Left CheckedWasm)
  fns <- indexFnsST {s} m
  tailCC <- tailConventionsST m
  next <- newSTRef m.nextFn
  rows <- newSTTable m.nextFn
  forEachST m.fns (\f => do
    tail <- testBitST tailCC f.fnId
    let incoming = incomingArea (Just lays) tp (if tail then CCTail else CCC) f.retTy f.params
    insertST rows f.fnId [Calls f.fnName incoming []])
  let groups = concatMap (.releases) (codeUnits plan)
  entry <- ifST isWasm (pure Nothing) (lookupST fns m.entry)
  root <- case entry of
    Nothing => pure Nothing
    Just f => do
      body <- addRow rows next [Calls bodyName 0 [(f.fnId, RetainFrame)]]
      pure (Just (body, f.retTy))
  finalizer <- ifST checked
    (Just <$> addRow rows next [Calls "__idris_release_cells" 0 []]) (pure Nothing)
  roots <- readSTRef next
  g <- Graph rows next finalizer <$> newSumTable lays <*> newSTRef Nothing
  releaseGraph (returnSlot tp) g groups
  whenJustST root (\(body,ty) => dropValue g body ty)
  forEachST m.fns (callsST g fns tailCC)
  Nothing <- readSTRef g.failed | Just e => pure (Left e)
  end <- readSTRef next
  -- `main` runs on the process stack, before the bounded one exists.
  sealStackST tp (if isWasm then ["run"] else maybe [] (const ["main"]) root) roots end fns tailCC rows)

-- Every destination consumes a checked stack computed on this very split.
export
record Distribution (0 opts : LlvmEmitOptions) (0 image : Image src kind opts) where
  constructor Split
  jobs : ShardPlan (emissionModule image.result) (emissionLayouts image.result)
  stack : StackPlan
  0 exact : partitionModule (emissionModule image.result) (emissionLayouts image.result)
              src.intent.units = Right jobs
  0 safe : planStack src opts image jobs = Right stack

export
distribute : (src : SourceGraph hw imports) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
             Either CompileError (Distribution opts image)
distribute src opts image with (partitionModule (emissionModule image.result) (emissionLayouts image.result)
    src.intent.units) proof cut
  _ | Left err = Left err
  _ | Right jobs with (planStack src opts image jobs) proof safe
    _ | Left err = Left err
    _ | Right stack = Right (Split jobs stack cut safe)

export
partitionPlan : Distribution opts image ->
                ShardPlan (emissionModule image.result) (emissionLayouts image.result)
partitionPlan = (.jobs)

export
stackPlan : Distribution opts image -> StackPlan
stackPlan = (.stack)

-- One edge contributes its own retained bytes in addition to the depth
-- reached below it. A replacement contributes no bytes across the call.
edgeDemand : Transfer -> Nat -> Nat -> Nat -> Nat
edgeDemand RetainFrame frame slot k = frame + slot + k
edgeDemand ReplaceFrame _ _ k = k

-- The update retains the witness for every already-seen caller and
-- establishes the new obligation for any successor's eventual demand.
0 coversBoth : (a,b : Nat) -> (LTE a (maxOf a b), LTE b (maxOf a b))
coversBoth Z Z = (LTEZero, LTEZero)
coversBoth Z (S b) = (LTEZero, reflexive)
coversBoth (S a) Z = (reflexive, LTEZero)
coversBoth (S a) (S b) with (coversBoth a b)
  _ | (x,y) with (a <= b)
    _ | True = (LTESucc x, LTESucc y)
    _ | False = (LTESucc x, LTESucc y)

0 underCall : (t : Transfer) -> (f, slot : Nat) -> LTE a b ->
              LTE (edgeDemand t f slot a) (edgeDemand t f slot b)
underCall ReplaceFrame _ _ le = le
underCall RetainFrame _ _ le = plusLteMonotone reflexive le

export
0 coversEdge : {0 actual : Nat} -> (t : Transfer) -> (f, slot, best, k : Nat) -> LTE actual k ->
               let bound = maxOf (edgeDemand t f slot k) best in
               (LTE best bound, LTE (edgeDemand t f slot actual) bound)
coversEdge t f slot best k ok =
  let (next, old) = coversBoth (edgeDemand t f slot k) best
  in (old, transitive (underCall t f slot ok) next)

-- A point reached after any finite sequence of transfers. The anchor
-- precedes incoming arguments. Only an ordinary call advances it.
data StackPoint : Nat -> Nat -> Nat -> Type where
  InFrame : LTE a area -> LTE l localCap -> LTE (area + localCap) k ->
            StackPoint p k (p + (a + l))
  Retarget : LTE (edgeDemand ReplaceFrame 0 0 kNext) k ->
             StackPoint p kNext h -> StackPoint p k h
  Descend : LTE a area -> LTE l localCap -> LTE s slotCap ->
            LTE (edgeDemand RetainFrame (area + localCap) slotCap kNext) k ->
            StackPoint (p + (a + l + s)) kNext h -> StackPoint p k h

0 coversPoint : StackPoint p k h -> LTE h (p + k)
coversPoint (InFrame args local row) =
  plusLteMonotone reflexive (transitive (plusLteMonotone args local) row)
coversPoint (Retarget edge rest) =
  transitive (coversPoint rest) (plusLteMonotone reflexive edge)
coversPoint {p} (Descend {a,l,s,kNext} args local ret edge rest) =
  let charged = plusLteMonotone (plusLteMonotone args local) ret
      below = transitive (plusLteMonotone charged reflexive) edge
  in transitive (coversPoint rest)
       (rewrite sym (plusAssociative p (a + l + s) kNext) in plusLteMonotone reflexive below)

-- Fusing an unpack can call a child directly. In a stepped component
-- the child already has its parent's depth. Across components the full
-- entry pays at least that much, including the retained return slot.
0 fusedDropBound : (t : Transfer) -> (caller, parent, slot, child, best : Nat) ->
    LTE (edgeDemand RetainFrame caller slot child)
        (edgeDemand RetainFrame caller slot (maxOf (edgeDemand t parent slot child) best))
fusedDropBound t caller parent slot child best =
  underCall RetainFrame caller slot
    (transitive (dominates t parent slot child) (fst (coversBoth (edgeDemand t parent slot child) best)))
  where
    0 dominates : (how : Transfer) -> (parent, slot, child : Nat) -> LTE child (edgeDemand how parent slot child)
    dominates ReplaceFrame _ _ _ = reflexive
    dominates RetainFrame parent slot child =
      rewrite plusCommutative (parent + slot) child in lteAddRight child

export
computeMaxStackBytes : StackPlan -> StrMap Nat -> StackReport
computeMaxStackBytes (Components tp n _ parts) frames = runST (\s => do
  let maxFrame = foldl (\mx, (_, sz) => maxOf mx sz) 0 (smEntries frames)
  depths <- newSTIdTable {s} n (the Nat 0)
  peak <- newSTRef maxFrame
  forEachST parts (\group => do
    ifST (group.depthBound == 0)
      (do best <- newSTRef (the Nat 0)
          forEachST group.frames (\row => do
            let size = row.incoming + fromMaybe 0 (smLookup row.symbol frames)
            modifySTRef best (maxOf size)
            forEachST row.edges (\(v, transfer) => do
              Just downstream <- readIdTable depths v | Nothing => pure ()
              modifySTRef best (maxOf (edgeDemand transfer size (returnSlot tp) downstream))))
          depth <- readSTRef best
          forEachST group.indices (\i => writeIdTable depths i depth)
          modifySTRef peak (maxOf depth))
      (do inGroup <- newSTBitSet n
          forEachST group.indices (setBitST inGroup)
          maxSelfRef <- newSTRef (the Nat 0)
          maxOutRef <- newSTRef (the Nat 0)
          forEachST group.frames (\row => do
            let size = row.incoming + fromMaybe 0 (smLookup row.symbol frames)
            modifySTRef maxSelfRef (maxOf (size + returnSlot tp))
            forEachST row.edges (\(v, transfer) => do
              intra <- testBitST inGroup v
              unlessST intra $ do
                Just downstream <- readIdTable depths v | Nothing => pure ()
                modifySTRef maxOutRef (maxOf (edgeDemand transfer size (returnSlot tp) downstream))))
          maxSelf <- readSTRef maxSelfRef
          maxOut <- readSTRef maxOutRef
          let depth = group.depthBound * maxSelf + maxOf maxSelf maxOut
          forEachST group.indices (\i => writeIdTable depths i depth)
          modifySTRef peak (maxOf depth)))
  depth <- readSTRef peak
  -- A Wasm export enters through run and exactly one generated invoke.
  -- The application graph is independent of the export table, so bound
  -- that one adapter by the largest reported frame.
  let boundary = if hwBackend tp.hw == BackendWasm64
                    then fromMaybe 0 (smLookup "run" frames) + maxFrame
                    else returnSlot tp
  pure (MkStackReport maxFrame (depth + boundary + tp.redZoneBytes)))
