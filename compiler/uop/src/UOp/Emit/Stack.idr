-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.Stack

import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import Linear.String.Iterator as StrIter
import UOp.Arena
import UOp.Bits
import UOp.Contract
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

%hide StrIter.unpack
%hide StrIter.foldl
%default total

public export
data RuntimeMode = RtRelease | RtChecked

public export
runtimeModeOf : Bool -> RuntimeMode
runtimeModeOf True  = RtChecked
runtimeModeOf False = RtRelease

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

public export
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
record StackReport where
  constructor MkStackReport
  maxFrameBytes, maxStackBytes : Nat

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
data StackPlan = Components TargetProfile (Bound Functions) RustRegistry (List String) (StrMap ()) (List Component)

-- A clone needs a backend ownership record. Its spelling proves nothing.
ownership : List RustPackage -> StackPlan -> StrMap Nat -> Either CompileError ()
ownership imports (Components _ _ registry keys names _) rows = do
  unless (map (.digest) imports == keys) (Left BadRustReceipt)
  for_ (smEntries rows) $ \(name,_) =>
    unless (isJust (smLookup name names) || isJust (resolveImport registry name) ||
            any (\p => isJust (lookup name p.helpers)) imports)
           (Left (UnownedFrame name))

mapShardError : ShardError -> CompileError
mapShardError ShardWrongUnits         = WrongUnits
mapShardError (ShardEmptyUnits n got) = EmptyUnits n got

-- Sealed backend frame-size parsers (linear `StrIter` scan; no O(N^2) indexing).
public export
parseRadixNat : Nat -> String -> Maybe Nat
parseRadixNat base s =
  let t = trim s
      body = if base == 16 && (isPrefixOf "0x" t || isPrefixOf "0X" t)
               then substr 2 (length t) t else t
      digit = \c => if c >= '0' && c <= '9' then Just (cast (ord c - ord '0'))
                    else if base == 16 && c >= 'a' && c <= 'f' then Just (10 + cast (ord c - ord 'a'))
                    else if base == 16 && c >= 'A' && c <= 'F' then Just (10 + cast (ord c - ord 'A'))
                    else Nothing
  in case unpack body of
       [] => Nothing
       cs => foldlM (\acc, c => map (\d => acc * base + d) (digit c)) 0 cs

public export
parseDecNat : String -> Maybe Nat
parseDecNat = parseRadixNat 10

matchPrefixAt : (hay : String) -> StrIter.StringIterator hay -> String -> Maybe (StrIter.StringIterator hay)
matchPrefixAt hay it pat = StrIter.withString pat (go it)
  where
    go : StrIter.StringIterator hay -> StrIter.StringIterator pat -> Maybe (StrIter.StringIterator hay)
    go hit pit = case StrIter.uncons pat pit of
      Nothing => Just hit
      Just (pc, pit') => case StrIter.uncons hay hit of
        Just (hc, hit') => if hc == pc then go hit' pit' else Nothing
        Nothing => Nothing

readWhile : (hay : String) -> (Char -> Bool) -> StrIter.StringIterator hay -> (String, StrIter.StringIterator hay)
readWhile hay keep = go []
  where
    go : List Char -> StrIter.StringIterator hay -> (String, StrIter.StringIterator hay)
    go acc it = case StrIter.uncons hay it of
      Just (c, it') => if keep c then go (c :: acc) it' else (pack (reverse acc), it)
      Nothing => (pack (reverse acc), it)

||| Linear-time parser for LLVM's `warn-stack-size` diagnostics:
||| `stack frame size (64) exceeds limit (0) in function 'foo'`.
export
parseWarnStackSizes : String -> Either CompileError (StrMap Nat)
parseWarnStackSizes txt = StrIter.withString txt (\it => go it smEmpty)
  where
    expectChar : Char -> StrIter.StringIterator txt -> Maybe (StrIter.StringIterator txt)
    expectChar ch it = case StrIter.uncons txt it of
      Just (c, it') => if c == ch then Just it' else Nothing
      Nothing => Nothing
    go : StrIter.StringIterator txt -> StrMap Nat -> Either CompileError (StrMap Nat)
    go it acc = case matchPrefixAt txt it "stack frame size (" of
      Just afterPfx => case do
          let (digits, afterDig) = readWhile txt (\c => c >= '0' && c <= '9') afterPfx
          sz <- parseDecNat digits
          afterMid <- expectChar ')' afterDig >>= \i => matchPrefixAt txt i " exceeds limit (0) in function '"
          let (fn, afterQ) = readWhile txt (/= '\'') afterMid
          afterFn <- expectChar '\'' afterQ
          if fn == "" then Nothing else Just (fn, sz, afterFn) of
        Just (fn, sz, next) => go next (insertMaxStr fn sz acc)
        Nothing => Left (UnreadReport (fst (readWhile txt (/= '\n') afterPfx)))
      Nothing => case StrIter.uncons txt it of
        Nothing => Right acc
        Just (_, it') => go it' acc

||| Parse ELF `llvm-readobj --stack-sizes` output.
export
objectFrames : String -> String -> Either CompileError (StrMap Nat)
objectFrames path txt = entries smEmpty (drop 1 (dropWhile (/= "StackSizes [") (map trim (lines txt))))
  where
    entries : StrMap Nat -> List String -> Either CompileError (StrMap Nat)
    entries acc ("]" :: _) = Right acc
    entries acc ("Entry {" :: names :: size :: "}" :: rest) =
      if not (isPrefixOf "Functions: [" names && isSuffixOf "]" names) then Left (UnreadFrames path names) else
      case (if isPrefixOf "Size:" size then parseRadixNat 16 (substr 5 (length size) size) else Nothing) of
        Nothing => Left (UnreadFrames path size)
        Just bytes => entries (foldl (\m, fn => insertMaxStr (trim fn) bytes m) acc
                                     (forget (split (== ',') (substr 12 (minus (length names) 13) names)))) rest
    entries _ (line :: _) = Left (UnreadFrames path line)
    entries _ [] = Left (CutFrames path)

-- Only backend receipts can produce a `Measured` value; raw `StrMap Nat`
-- cannot be forged outside `Stack.idr`.
export
data FrameCapture = StderrWarn String | ElfReadObj String String

export
data Measured : StackPlan -> Type where
  Claimed : {0 imports : List RustPackage} -> (rows : StrMap Nat) ->
            (0 exact : ownership imports plan rows = Right ()) -> Measured plan

parseCaptures : List FrameCapture -> Either CompileError (StrMap Nat)
parseCaptures [] = Right smEmpty
parseCaptures (c :: rest) = do
  a <- case c of StderrWarn txt => parseWarnStackSizes txt; ElfReadObj path txt => objectFrames path txt
  b <- parseCaptures rest
  Right (foldl (\acc, (k, v) => insertMaxStr k v acc) a (smEntries b))

-- Private so forged raw `StrMap Nat` cannot construct `Measured` outside `Stack`.
claimFrames : List RustPackage -> (plan : StackPlan) -> StrMap Nat -> Either CompileError (Measured plan)
claimFrames imports plan rows with (ownership imports plan rows) proof exact
  _ | Left err = Left err
  _ | Right () = Right (Claimed {imports} rows exact)

export
claimBackendFrames : List RustPackage -> (plan : StackPlan) -> List FrameCapture ->
                     Either CompileError (Measured plan)
claimBackendFrames imports plan captures = do
  rows <- parseCaptures captures
  claimFrames imports plan rows

export
frameSizes : Measured plan -> StrMap Nat
frameSizes (Claimed rows _) = rows

lost : VerifyError -> CompileError
lost = BrokenGraph . ErrAdmitVerify

-- Only entry-reachable components can contribute to the bound. All
-- successors precede their callers in Tarjan order.
-- Bounded-cycle countdown proofs come directly from `FrameCycles.verifyBoundedCycleST`.
sealStackST : {lays : LayoutTable} -> (0 m : UIRModule) -> LlvmEmitOptions -> SumOrder lays -> List String -> (roots, end : Bound Functions) -> STMap FnId s FnGraph ->
              STSet FnId s -> Vertices s -> ST s (Either CompileError StackPlan)
sealStackST m opts order providers roots end fns tailCC rows = do
  adj <- newSTIdTable end (the (List FnId) [])
  callersOf <- newSTIdTable end (the (List FnId) [])
  -- An unreachable function can still be emitted, so it keeps its name.
  names <- newSTRef (if hwBackend opts.target.hw == BackendCpu then smInsert "main" () smEmpty else smEmpty)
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
  let isRetainEdge : FnGraph -> FnGraph -> UOpNode -> ST s Bool
      isRetainEdge fg callee nd = case nd.instr of
        InstCall _ => pure True
        InstTailCall _ => do
          callerTail <- testBitST tailCC fg.fnId
          calleeTail <- testBitST tailCC callee.fnId
          pure (tailTransfer opts.target.hw order (returnSite True) (if callerTail then CCTail else CCC)
                  (if calleeTail then CCTail else CCC) fg.retTy callee.retTy == RetainFrame)
        _ => pure True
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
          res <- TailLoop.verifyBoundedCycleST m isRetainEdge fns callersOf part inside
          case res of
            Right receipt => pure (receiptBudget receipt)
            Left _ => do
              writeSTRef err found
              pure 0
      forEachST part (clearBitST inside)
      modifySTRef groups (TogetherAt part members bound ::))
  Nothing <- readSTRef err | Just e => pure (Left e)
  Right <$> (Components opts.target end opts.rustImports providers <$> readSTRef names <*> readSTRef groups)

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

dropValue : {lays : LayoutTable} -> SumOrder lays -> StackGraph s -> FnId -> Ty -> ST s ()
dropValue order g i ty = forEachST (releaseTargetsOf order ty) (\sid => do
  Just dest <- lookupSumEntry g.sums sid
    | Nothing => writeSTRef g.failed (Just (lost (ErrOpenType (TSum sid))))
  connect g i dest.full RetainFrame)

-- Each full-release group is already maximal under musttail or an iterative
-- spine loop. A reset retains the child helper even when it calls back into
-- that group.
releaseGraph : {lays : LayoutTable} -> SumOrder lays -> Nat -> StackGraph s -> List ReleaseGroup -> ST s ()
releaseGraph order tailBase g groups = do
  let failOpen = \sid => writeSTRef g.failed (Just (lost (ErrOpenType (TSum sid))))
  forEachST groups (\group => do
    full <- addRow g.rows g.next (if needsSharedPop group then [Calls sccPopName tailBase []] else [])
    forEachST group.members (\si => do
      children <- addRow g.rows g.next [Calls (sumReleaseChildName si.sumId) 0 []]
      whenJustST !(putSumEntryChecked g.sums si.sumId (Release full children group.releaseKind))
        (\err => writeSTRef g.failed (Just (lost err)))))
  forEachST groups (\group => forEachST group.members (\si => do
    Just node <- lookupSumEntry g.sums si.sumId | Nothing => failOpen si.sumId
    Just peers <- lookupST g.rows node.full | Nothing => failOpen si.sumId
    insertST g.rows node.full (Calls (sumReleaseName si.sumId) (if isSteppedKind node.kind then tailBase else 0) [] :: peers)
    case slotOfSum lays si.sumId of
      Nothing => failOpen si.sumId
      Just fi => forEachST (index1 order.helperAdj fi) (\destFi => do
        let sid = (index1 lays.bySlot destFi).sumId
        Just dest <- lookupSumEntry g.sums sid | Nothing => failOpen sid
        connect g node.children dest.full RetainFrame
        unlessST (sameReleaseCycle node.kind dest.kind)
                 (connect g node.full dest.full RetainFrame))))

-- Only subtrees of a value-producing region return into a continuation.
-- The same parent walk classifies these sites during tail lowering.
callsST : {lays : LayoutTable} -> TargetProfile -> SumOrder lays -> StackGraph s -> STMap FnId s FnGraph -> STSet FnId s -> FnGraph -> ST s ()
callsST tp order g fns tailCC f = do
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
              pure (tailTransfer tp.hw order (returnSite outer)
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
              Just route <- lookupSumEntry g.sums id
                | Nothing => writeSTRef g.failed (Just (lost (ErrOpenType (TSum id))))
              connect g f.fnId route.children RetainFrame
            (_, ty) => dropValue order g f.fnId ty
    case nd.instr of
      InstCall fn => call fn False
      InstTailCall fn => call fn True
      InstAlloc AllocCaf => whenJustST g.finalizer (\j => dropValue order g j nd.ty)
      InstDrop DropFull => forEachST nd.src release
      InstDrop DropUniqueDeep => forEachST nd.src release
      InstReset ReleaseFields => whenJustST (head' nd.src) release
      InstStore => whenJustST (head' (reverse nd.src)) release
      _ => pure ())

export
invokeName : Nat -> String
invokeName i = "__idris_invoke_" ++ show i

-- The decoder proves the operation ids are consecutive from zero. Their
-- positions select the same function ids for stack edges and wire adapters.
public export
data EntryPlan = ProgramRoot FnId | WireRoots (List Bits8) (List (WireOp, FnId)) (List WireDef)

lookupRootsST : STMap FnId s FnGraph -> List FnId -> ST s (Either CompileError (List FnGraph))
lookupRootsST _ [] = pure (Right [])
lookupRootsST fns (fid :: rest) = case !(lookupST fns fid) of
  Nothing => pure (Left (lost (ErrMissingFunction fid)))
  Just fg => map (map (fg ::)) (lookupRootsST fns rest)

planStack : (src : SourceGraph hw imports) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
            (order : SumOrder (emissionLayouts image.result)) ->
            ShardPlan (emissionModule image.result) (emissionLayouts image.result) ->
            Either CompileError (StackPlan, EntryPlan, FnFacts CallConv)
planStack src opts image order plan = runST (\s => do
  let tp = opts.target
      checked = opts.checkedRuntime
      m = emissionModule image.result
      lays = emissionLayouts image.result
  Right () <- pure (distinctLabels m.fns) | Left err => pure (Left (BrokenGraph err))
  Right () <- pure (coversSumLayouts lays m) | Left err => pure (Left (BrokenGraph err))
  fns <- indexFnsST {s} m
  tailCC <- tailConventionsST tp.hw order m
  callConvs <- fnCallConvsST m.nextFn tailCC
  next <- newSTRef m.nextFn
  rows <- newSTTable m.nextFn
  forEachST m.fns (\f => do
    tail <- testBitST tailCC f.fnId
    let incoming = incomingArea (Just lays) tp (if tail then CCTail else CCC) f.retTy f.params
    insertST rows f.fnId [Calls f.fnName incoming []])
  let groups = concatMap (.releases) (codeUnits plan)
      ids = List1.forget m.roots
  Right (root, boundary) <- (case (src.product, codeUnits plan) of
    (ProgramImage, _ :: _) => do
      [entry] <- pure ids | _ => pure (Left WrongImage)
      Just f <- lookupST fns entry | Nothing => pure (Left (lost (ErrMissingFunction entry)))
      body <- addRow rows next [Calls bodyName 0 [(entry, RetainFrame)]]
      whenST (hwBackend tp.hw == BackendCpu) $
        ignore (addRow rows next [Calls "main" 0 [(body, RetainFrame)]])
      pure (Right (Just (body, f.retTy), ProgramRoot entry))
    (LibraryImage contract, [_]) => do
      False <- pure checked | True => pure (Left CheckedWasm)
      Right (ops, defs) <- pure (decodeRelease contract) | Left e => pure (Left (WasmContract e))
      Right rootFns <- lookupRootsST fns ids | Left e => pure (Left e)
      Right () <- pure (verifyExportOrder ops rootFns) | Left e => pure (Left (WasmContract e))
      let bound = zip ops ids
      edges <- mapReverseST (\(op,fn) => do
        adapter <- addRow rows next [Calls (invokeName op.id) 0 [(fn, RetainFrame)]]
        pure (adapter, RetainFrame)) bound
      _ <- addRow rows next [Calls "run" 0 edges]
      pure (Right (Nothing, WireRoots contract bound defs))
    _ => pure (Left WrongUnits))
    | Left e => pure (Left e)
  finalizer <- ifST checked
    (Just <$> addRow rows next [Calls "__idris_release_cells" 0 []]) (pure Nothing)
  roots <- readSTRef next
  g <- Graph rows next finalizer <$> newSumTable lays <*> newSTRef Nothing
  releaseGraph order (returnSlot tp) g groups
  whenJustST root (\(body,ty) => dropValue order g body ty)
  forEachST m.fns (callsST tp order g fns tailCC)
  Nothing <- readSTRef g.failed | Just e => pure (Left e)
  end <- readSTRef next
  map (map (\sp => (sp, boundary, callConvs))) (sealStackST m opts order src.intent.providers roots end fns tailCC rows))

-- Every destination consumes a checked stack computed on this very split
-- and the single A6 `LayoutPlan` carried through `PipelineResult`.
export
record Distribution (0 opts : LlvmEmitOptions) (0 image : Image src kind opts) where
  constructor Split
  order : SumOrder (emissionLayouts image.result)
  0 samePlan : order.plan = emissionLayoutPlan image.result
  jobs : ShardPlan (emissionModule image.result) (emissionLayouts image.result)
  checked : (StackPlan, EntryPlan, FnFacts CallConv)
  0 exact : partitionModule (emissionModule image.result) (emissionLayouts image.result) order
              src.intent.units = Right jobs
  0 kept : (emissionModule image.result).roots = src.input.mod.roots
  0 safe : planStack src opts image order jobs = Right checked

export
distribute : (src : SourceGraph hw imports) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
             Either CompileError (Distribution opts image)
distribute src opts image =
  let lays = emissionLayouts image.result
      plan = emissionLayoutPlan image.result
  in build (buildSumOrder lays plan) (buildSumOrderPlan lays plan)
  where
    build : (order : SumOrder (emissionLayouts image.result)) ->
            (0 samePlan : order.plan = emissionLayoutPlan image.result) ->
            Either CompileError (Distribution opts image)
    build order samePlan with (partitionModule (emissionModule image.result) (emissionLayouts image.result) order
        src.intent.units) proof cut
      _ | Left err = Left (mapShardError err)
      _ | Right jobs with (planStack src opts image order jobs) proof safe
        _ | Left err = Left err
        _ | Right checked = Right (Split order samePlan jobs checked cut (emissionRoots image.result) safe)

export
sumOrderOf : Distribution opts image -> SumOrder (emissionLayouts image.result)
sumOrderOf = (.order)

export
partitionPlan : Distribution opts image ->
                ShardPlan (emissionModule image.result) (emissionLayouts image.result)
partitionPlan = (.jobs)

export
stackPlan : Distribution opts image -> StackPlan
stackPlan d = fst d.checked

export
entryPlan : Distribution opts image -> EntryPlan
entryPlan d = fst (snd d.checked)

export
tailConventionsOf : Distribution opts image -> FnFacts CallConv
tailConventionsOf d = snd (snd d.checked)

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
computeMaxStackBytes : (plan : StackPlan) -> Measured plan -> Either CompileError StackReport
computeMaxStackBytes (Components tp n _ _ _ parts) measured = runST (\s => do
  let frames = frameSizes measured
      maxFrame = foldl (\mx, (_, sz) => maxOf mx sz) 0 (smEntries frames)
      slot = returnSlot tp
  depths <- newSTTable {s} n
  inside <- newSTBitSet n
  err <- newSTRef (the (Maybe CompileError) Nothing)
  peak <- newSTRef maxFrame
  forEachST parts (\group => do
    forEachST group.indices (setBitST inside)
    own <- newSTRef (the Nat 0)
    outer <- newSTRef (the Nat 0)
    forEachST group.frames (\row => do
      Just localBytes <- pure (smLookup row.symbol frames)
        | Nothing => writeSTRef err (Just (UnreadFrames row.symbol "missing measurement"))
      let size = row.incoming + localBytes
      modifySTRef own (maxOf (if group.depthBound == 0 then size else size + slot))
      forEachST row.edges (\(v, transfer) => unlessST !(testBitST inside v) $ do
        Just downstream <- lookupST depths v
          | Nothing => writeSTRef err (Just (lost (ErrMissingFunction v)))
        modifySTRef outer (maxOf (edgeDemand transfer size slot downstream))))
    self <- readSTRef own
    out <- readSTRef outer
    let depth = group.depthBound * self + maxOf self out
    forEachST group.indices (\i => do clearBitST inside i; insertST depths i depth)
    modifySTRef peak (maxOf depth))
  Nothing <- readSTRef err | Just e => pure (Left e)
  depth <- readSTRef peak
  pure (Right (MkStackReport maxFrame (depth + slot + tp.redZoneBytes))))
