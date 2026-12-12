-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single-source `.uirm` lowering, verification, evaluator, and multi-target
||| emitter for the Gemma-diffusion quantized row-gather + fused projection
||| workload (`GemmaGather.idr -> gemma_gather.uirm`).
|||
||| Reads ONE concrete `UIRM\x01` module produced by `idris-llvm-front`,
||| applies four general `%default total` UOp-to-UOp passes:
|||   1. `narrowKernelFn`: strips bounds guards proven by `FrozenIndices`,
|||      narrows bounded `Nat` (`TBig`) counters to `i64`, `TIOArray -> TLArray 1`,
|||      and `TF64 -> TF32` (verified `u32 -> CastBitcast TF32` constants).
|||   2. `promoteCountedLoop`: promotes canonical tail-loop `OpLoop`s into
|||      structured `OpRange` and `OpReduce AcAdd` regions.
|||   3. `inlineCallee`: flattens helper slice calls into self-contained kernels.
|||   4. `UOp.Pass.Pipeline.verifyModule PhPostFrames`: verifies every output fn.
|||
||| From THAT EXACT `.uirm`, emits:
|||   - `gemma_gather_kernels.uirm` (for `idris-llvm --emit=obj` -> CPU 1/2/4/8 shards)
|||   - `gemma_gather_metal.metal`  (via `UOp.Emit.Metal.emitMetal` -> live M2 Max GPU)
|||   - `gemma_gather_ptx.ptx`      (via `UOp.Emit.PTX.emitPTX` -> compile-only sm_86)
|||   - `gemma_gather_tpu_shlo.mlir`(via `UOp.Emit.TPU.StableHLO` -> compile-only TPU)
||| and verifies both `UOp.Eval.runFn` and `EvalF32.runFnF32` on the exact graphs.
module LowerUirm

import Data.Bits
import Data.Buffer
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import EvalF32
import System
import System.File
import System.File.Buffer
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Kernel
import UOp.Emit.Metal.Types
import UOp.Emit.PTX.Kernel
import UOp.Emit.TPU.StableHLO
import UOp.Emit.TPU.Types
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Pipeline
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- 1. Pure Graph Utilities

maxNodeId : FnGraph -> UOpId
maxNodeId fg = foldl (\mx, n => max mx n.nodeId) 0 fg.nodes

maxRgnId : FnGraph -> RegionId
maxRgnId fg = foldl (\mx, r => max mx r.rgnId) 0 fg.regions

resolveSubst : Nat -> SM.SortedMap UOpId UOpId -> UOpId -> UOpId
resolveSubst Z _ u = u
resolveSubst (S k) mp u =
  case SM.lookup u mp of
    Nothing => u
    Just u' => if u' == u then u else resolveSubst k mp u'

findFnByPrefix : String -> List FnGraph -> Either String FnGraph
findFnByPrefix pfx [] = Left ("missing function with prefix '" ++ pfx ++ "' in gemma_gather.uirm")
findFnByPrefix pfx (fg :: rest) =
  if isPrefixOf pfx fg.fnName then Right fg else findFnByPrefix pfx rest

-- 2. Pass 1: Bounds-Guard Stripping + Bounded-Nat & FP32 Narrowing

collectNewtypes : List (Nat, List (List Ty)) -> SM.SortedMap Nat Ty
collectNewtypes sums =
  foldl (\m, (sid, ctors) => case ctors of
    [[inner]] => SM.insert sid inner m
    _         => m) SM.empty sums

narrowBaseTy : Ty -> Ty
narrowBaseTy (TIOArray el)   = TLArray 1 (narrowBaseTy el)
narrowBaseTy (TArray rk el)  = TArray rk (narrowBaseTy el)
narrowBaseTy (TLArray rk el) = TLArray rk (narrowBaseTy el)
narrowBaseTy TF64            = TF32
narrowBaseTy TBig            = TInt W64 Signed
narrowBaseTy t               = t

narrowTy : SM.SortedMap Nat Ty -> Ty -> Ty
narrowTy nt (TIOArray el)   = TLArray 1 (narrowTy nt el)
narrowTy nt (TArray rk el)  = TArray rk (narrowTy nt el)
narrowTy nt (TLArray rk el) = TLArray rk (narrowTy nt el)
narrowTy _  TF64            = TF32
narrowTy _  TBig            = TInt W64 Signed
narrowTy nt (TSum sid)      =
  case SM.lookup sid nt of
    Just inner => narrowBaseTy inner
    Nothing    => TSum sid
narrowTy _  t               = t

isNamedExt : String -> UOpNode -> Bool
isNamedExt nm nd = case (nd.op, nd.arg) of
  (OpExtCall, ArgExtSym _ s) => s == nm
  _ => False

collectWrittenParams : FnGraph -> SS.SortedSet Nat
collectWrittenParams fg =
  let rootParams = case lookupRegion fg.root fg.regions of
                     Nothing => []
                     Just rr => rr.params
      pSlotMap = foldl (\m, nd =>
                   if nd.op == OpParam && elem nd.nodeId rootParams then
                     case nd.arg of
                       ArgParamSlot sl _ => SM.insert nd.nodeId sl m
                       _ => m
                   else m) SM.empty fg.nodes
      loopParamMap = foldl (\m, nd =>
                       if nd.op == OpLoop then
                         case nd.arg of
                           ArgRegion lr =>
                             case lookupRegion lr fg.regions of
                               Just r => foldl (\m1, (lp, arg) =>
                                           case SM.lookup arg pSlotMap of
                                             Just sl => SM.insert lp sl m1
                                             Nothing => m1) m (zip r.params nd.src)
                               Nothing => m
                           _ => m
                       else m) pSlotMap fg.nodes
  in foldl (\s, nd =>
       case (nd.op, nd.src) of
         (OpStore, b :: _) =>
           case SM.lookup b loopParamMap of
             Just sl => SS.insert sl s
             Nothing => s
         _ => s) SS.empty fg.nodes

narrowKernelFn : SM.SortedMap Nat Ty -> FnGraph -> FnGraph
narrowKernelFn newtypes fg =
  let next0   = S (maxNodeId fg)
      validPs = foldl (\s, r => foldl (\s1, p => SS.insert p s1) s r.params) SS.empty fg.regions
      (newNodesRev, subst, dropIds, purifyIds, _) =
        foldl (step validPs) ([], SM.empty, SS.empty, SS.empty, next0) fg.nodes
      substLim = S (length fg.nodes)
      res : UOpId -> UOpId
      res = resolveSubst substLim subst
      nodes1 = map (\nd => { src := map res nd.src } nd) (reverse newNodesRev)
      rgns1  = map (\r =>
                 let stmts' = map res (filter (\sid => not (SS.contains sid dropIds) && not (SS.contains sid purifyIds)) r.stmts)
                 in { stmts := stmts', term := res r.term } r) fg.regions
      written = collectWrittenParams fg
      params1 = zipWith (\i, (t, _) =>
                  let nt = narrowTy newtypes t
                      om = if isArrayTy nt
                             then (if SS.contains i written then Unique else Borrow)
                             else Owned
                  in (nt, om)) [0 .. minus (length fg.params) 1] fg.params
      nodes2 = map (\nd =>
                 if nd.op == OpParam && nd.home == fg.root then
                   case nd.arg of
                     ArgParamSlot sl _ =>
                       let om = if isArrayTy nd.ty
                                  then (if SS.contains sl written then Unique else Borrow)
                                  else Owned
                       in { arg := ArgParamSlot sl om } nd
                     _ => nd
                 else nd) nodes1
  in { params := params1, retTy := narrowTy newtypes fg.retTy, nodes := nodes2, regions := rgns1 } fg
  where
    step : SS.SortedSet UOpId ->
           (List UOpNode, SM.SortedMap UOpId UOpId, SS.SortedSet UOpId, SS.SortedSet UOpId, UOpId) ->
           UOpNode ->
           (List UOpNode, SM.SortedMap UOpId UOpId, SS.SortedSet UOpId, SS.SortedSet UOpId, UOpId)
    step validPs (acc, sub, drp, pur, nid) nd =
      if nd.op == OpParam && not (SS.contains nd.nodeId validPs) then
        (acc, sub, SS.insert nd.nodeId drp, pur, nid)
      else if nd.op == OpDup || nd.op == OpDrop || isNamedExt "idris_rt_ioarray_len" nd then
        (acc, sub, SS.insert nd.nodeId drp, pur, nid)
      else if nd.op == OpField then
        case (nd.arg, nd.src) of
          (ArgField sid 0 0, [s0]) =>
            case SM.lookup sid newtypes of
              Just _  => (acc, SM.insert nd.nodeId s0 sub, SS.insert nd.nodeId drp, pur, nid)
              Nothing => ({ ty := narrowTy newtypes nd.ty } nd :: acc, sub, drp, pur, nid)
          _ => ({ ty := narrowTy newtypes nd.ty } nd :: acc, sub, drp, pur, nid)
      else if nd.op == OpGuard then
        case (nd.arg, nd.src) of
          (ArgGuard GuardInBounds _ _, idxId :: _) =>
            (acc, SM.insert nd.nodeId idxId sub, SS.insert nd.nodeId drp, pur, nid)
          _ => ({ ty := narrowTy newtypes nd.ty } nd :: acc, sub, drp, pur, nid)
      else if isNamedExt "idris_rt_big_pred" nd then
        case nd.src of
          [xId] =>
            let oneNd = MkUOpNode nid OpConst 0 (TInt W64 Signed) nd.home [] (ArgConst (CBits W64 Signed 1))
                subNd = MkUOpNode nd.nodeId OpAlu 0 (TInt W64 Signed) nd.home [xId, nid] (ArgAlu AluSub)
            in (subNd :: oneNd :: acc, sub, drp, SS.insert nd.nodeId pur, S nid)
          _ => ({ ty := narrowTy newtypes nd.ty } nd :: acc, sub, drp, pur, nid)
      else if isNamedExt "idris_rt_big_cmp" nd then
        case nd.src of
          [aId, bId] =>
            let eqId = nid
                zId  = S nid
                oId  = S (S nid)
                eqNd = MkUOpNode eqId OpAlu 0 TBool nd.home [aId, bId] (ArgAlu AluEq)
                zNd  = MkUOpNode zId OpConst 0 (TInt W32 Signed) nd.home [] (ArgConst (CBits W32 Signed 0))
                oNd  = MkUOpNode oId OpConst 0 (TInt W32 Signed) nd.home [] (ArgConst (CBits W32 Signed 1))
                whNd = MkUOpNode nd.nodeId OpWhere 0 (TInt W32 Signed) nd.home [eqId, zId, oId] ArgNone
            in (whNd :: oNd :: zNd :: eqNd :: acc, sub, drp, SS.insert nd.nodeId pur, S (S (S nid)))
          _ => ({ ty := narrowTy newtypes nd.ty } nd :: acc, sub, drp, pur, nid)
      else case (nd.op, nd.arg) of
        (OpConst, ArgConst (CF64 bits)) =>
          let b32  : Integer = cast (f64BitsToF32Bits bits)
              cNd  = MkUOpNode nid OpConst 0 (TInt W32 Unsigned) nd.home [] (ArgConst (CBits W32 Unsigned b32))
              bcNd = MkUOpNode nd.nodeId OpCast 0 TF32 nd.home [nid] (ArgCast CastBitcast)
          in (bcNd :: cNd :: acc, sub, drp, pur, S nid)
        (OpConst, ArgConst (CBig v)) =>
          let iNd = MkUOpNode nd.nodeId OpConst 0 (TInt W64 Signed) nd.home [] (ArgConst (CBits W64 Signed v))
          in (iNd :: acc, sub, drp, pur, nid)
        _ =>
          ({ ty := narrowTy newtypes nd.ty } nd :: acc, sub, drp, pur, nid)

-- 3. Pass 2: Canonical Counted `OpLoop` -> Structured `OpRange` / `OpReduce`

isConstI64 : SM.SortedMap UOpId UOpNode -> Integer -> UOpId -> Bool
isConstI64 nm target uid =
  case SM.lookup uid nm of
    Just nd => case (nd.op, nd.arg) of
      (OpConst, ArgConst (CBits W64 Signed v)) => interpBits W64 Signed v == target
      _ => False
    Nothing => False

isSubOneOf : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> Bool
isSubOneOf nm lp uid =
  case SM.lookup uid nm of
    Just nd => case (nd.op, nd.arg, nd.src) of
      (OpAlu, ArgAlu AluSub, [a, b]) => a == lp && isConstI64 nm 1 b
      _ => False
    Nothing => False

isAddOneOf : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> Bool
isAddOneOf nm lp uid =
  case SM.lookup uid nm of
    Just nd => case (nd.op, nd.arg, nd.src) of
      (OpAlu, ArgAlu AluAdd, [a, b]) => (a == lp && isConstI64 nm 1 b) || (b == lp && isConstI64 nm 1 a)
      _ => False
    Nothing => False

matchFAddAcc : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> Maybe UOpId
matchFAddAcc nm lp uid =
  case SM.lookup uid nm of
    Just nd => case (nd.op, nd.arg, nd.src) of
      (OpAlu, ArgAlu AluFAdd, [a, b]) =>
        if a == lp then Just b else if b == lp then Just a else Nothing
      _ => Nothing
    Nothing => Nothing

data LoopParamRole
  = RoleInvariant UOpId
  | RoleCountdown UOpId UOpId -- initExt, deadSubNode
  | RoleInduction UOpId UOpId -- initBase, deadAddNode
  | RoleReduceAdd UOpId UOpId UOpId -- initAcc, stepVal, deadFAddNode

classifyLoopParam : SM.SortedMap UOpId UOpNode -> Maybe UOpId -> UOpId -> UOpId -> UOpId -> Either String LoopParamRole
classifyLoopParam nm exitRet lp initV nextV =
  if nextV == lp then Right (RoleInvariant initV)
  else if isSubOneOf nm lp nextV then Right (RoleCountdown initV nextV)
  else if isAddOneOf nm lp nextV then Right (RoleInduction initV nextV)
  else case (exitRet, matchFAddAcc nm lp nextV) of
    (Just r, Just stepV) =>
      if r == lp then Right (RoleReduceAdd initV stepV nextV)
      else Left ("unrecognized loop accumulator v" ++ show lp)
    _ => Left ("unrecognized loop parameter transition v" ++ show lp ++ " -> v" ++ show nextV)

findFirstOp : Op -> List UOpId -> SM.SortedMap UOpId UOpNode -> Maybe UOpNode
findFirstOp _ [] _ = Nothing
findFirstOp target (uid :: rest) nm =
  case SM.lookup uid nm of
    Just nd => if nd.op == target then Just nd else findFirstOp target rest nm
    Nothing => findFirstOp target rest nm

promoteCountedLoop : AxisKind -> FnGraph -> Either String FnGraph
promoteCountedLoop axis fg = do
  let nMap = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
      rMap = foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions
  rootR  <- maybe (Left "missing root region") Right (SM.lookup fg.root rMap)
  loopNd <- maybe (Left ("no OpLoop in " ++ fg.fnName)) Right (findFirstOp OpLoop rootR.stmts nMap)
  loopRId <- case loopNd.arg of ArgRegion r => Right r; _ => Left "malformed OpLoop"
  loopR  <- maybe (Left "missing loop region") Right (SM.lookup loopRId rMap)
  swNd   <- maybe (Left "missing loop terminator") Right (SM.lookup loopR.term nMap)
  (exitRId, stepRId) <- case (swNd.op, swNd.arg) of
    (OpSwitch, ArgSwitch [(1, er)] sr) => Right (er, sr)
    _ => Left ("unexpected loop switch shape in " ++ fg.fnName)
  exitR  <- maybe (Left "missing exit arm") Right (SM.lookup exitRId rMap)
  stepR  <- maybe (Left "missing step arm") Right (SM.lookup stepRId rMap)
  exitTerm <- maybe (Left "missing exit term") Right (SM.lookup exitR.term nMap)
  let exitRet = case (exitTerm.op, exitTerm.src) of (OpReturn, rv :: _) => Just rv; _ => Nothing
  stepTerm <- maybe (Left "missing step term") Right (SM.lookup stepR.term nMap)
  nextArgs <- case (stepTerm.op, stepTerm.arg) of
    (OpJump, ArgJump tr) => if tr == loopRId then Right stepTerm.src else Left "step jump targets wrong loop"
    _ => Left ("step arm does not jump back to loop in " ++ fg.fnName)
  roles <- traverse (\(lp, (iv, nv)) => map (\r => (lp, r)) (classifyLoopParam nMap exitRet lp iv nv))
             (zip loopR.params (zip loopNd.src nextArgs))
  let bodyRId = S (maxRgnId fg)
      nid0    = S (maxNodeId fg)
      ivId    = nid0
      ivNd    = MkUOpNode ivId OpParam 0 (TInt W64 Signed) bodyRId [] (ArgParamSlot 0 Owned)
  -- Partition classified loop params
  let (mExt, mRed, deadSet, sub0, extraBodyNodes, nid1) = buildRoles nMap bodyRId ivId (S nid0) roles
  extId <- maybe (Left ("no countdown param found in " ++ fg.fnName)) Right mExt
  let subst = resolveSubst (S (length fg.nodes)) sub0
      rootKeep = filter (\n => n.home == fg.root && n.nodeId /= loopNd.nodeId && n.nodeId /= rootR.term) fg.nodes
      stepKeep = map (\n => { home := bodyRId, src := map subst n.src } n)
                   (filter (\n => n.home == stepRId && n.nodeId /= stepR.term && not (SS.contains n.nodeId deadSet)) fg.nodes)
      stepStmts = map subst (filter (\sid => not (SS.contains sid deadSet)) stepR.stmts)
  case mRed of
    Just (initAcc, stepVal, accTy) =>
      let bodyRetId = nid1
          bodyRetNd = MkUOpNode bodyRetId OpReturn 0 TUnit bodyRId [subst stepVal] ArgNone
          bodyRgn   = MkRegionNode bodyRId (Just fg.root) RgnReduceBody [ivId] stepStmts bodyRetId
          redId     = S nid1
          redNd     = MkUOpNode redId OpReduce 0 accTy fg.root [extId, initAcc] (ArgReduce AcAdd bodyRId)
          rootRetId = S (S nid1)
          rootRetNd = MkUOpNode rootRetId OpReturn 0 TUnit fg.root [redId] ArgNone
          rootRgn   = MkRegionNode fg.root Nothing RgnFnBody rootR.params [redId] rootRetId
          allNodes  = rootKeep ++ [redNd, rootRetNd, ivNd] ++ extraBodyNodes ++ stepKeep ++ [bodyRetNd]
      in Right ({ nodes := allNodes, regions := [rootRgn, bodyRgn] } fg)
    Nothing =>
      let bodyUnitId = nid1
          bodyUnitNd = MkUOpNode bodyUnitId OpConst 0 TUnit bodyRId [] (ArgConst CUnit)
          bodyRetId  = S nid1
          bodyRetNd  = MkUOpNode bodyRetId OpReturn 0 TUnit bodyRId [bodyUnitId] ArgNone
          bodyRgn    = MkRegionNode bodyRId (Just fg.root) RgnRangeBody [ivId] stepStmts bodyRetId
          rngId      = S (S nid1)
          rngNd      = MkUOpNode rngId OpRange 0 TUnit fg.root [extId] (ArgRange axis bodyRId)
          rootUnitId = S (S (S nid1))
          rootUnitNd = MkUOpNode rootUnitId OpConst 0 TUnit fg.root [] (ArgConst CUnit)
          rootRetId  = S (S (S (S nid1)))
          rootRetNd  = MkUOpNode rootRetId OpReturn 0 TUnit fg.root [rootUnitId] ArgNone
          rootRgn    = MkRegionNode fg.root Nothing RgnFnBody rootR.params [rngId] rootRetId
          allNodes   = rootKeep ++ [rngNd, rootUnitNd, rootRetNd, ivNd] ++ extraBodyNodes ++ stepKeep ++ [bodyUnitNd, bodyRetNd]
      in Right ({ nodes := allNodes, regions := [rootRgn, bodyRgn] } fg)
  where
    buildRoles : SM.SortedMap UOpId UOpNode -> RegionId -> UOpId -> UOpId ->
                 List (UOpId, LoopParamRole) ->
                 (Maybe UOpId, Maybe (UOpId, UOpId, Ty), SS.SortedSet UOpId, SM.SortedMap UOpId UOpId, List UOpNode, UOpId)
    buildRoles _ _ _ nid [] = (Nothing, Nothing, SS.empty, SM.empty, [], nid)
    buildRoles nMap bR ivId nid ((lp, role) :: rest) =
      let (mE, mR, dead, sub, extra, nid') = buildRoles nMap bR ivId nid rest
      in case role of
           RoleInvariant initV =>
             (mE, mR, dead, SM.insert lp initV sub, extra, nid')
           RoleCountdown extV deadSub =>
             (Just extV, mR, SS.insert deadSub dead, sub, extra, nid')
           RoleInduction baseV deadAdd =>
             if isConstI64 nMap 0 baseV then
               (mE, mR, SS.insert deadAdd dead, SM.insert lp ivId sub, extra, nid')
             else
               let curNd = MkUOpNode nid' OpAlu 0 (TInt W64 Signed) bR [baseV, ivId] (ArgAlu AluAdd)
               in (mE, mR, SS.insert deadAdd dead, SM.insert lp nid' sub, curNd :: extra, S nid')
           RoleReduceAdd initAcc stepV deadFAdd =>
             let accTy = maybe TF32 (.ty) (SM.lookup lp nMap)
             in (mE, Just (initAcc, stepV, accTy), SS.insert deadFAdd dead, sub, extra, nid')

-- 4. Pass 3: Structured Single-Region Call Inliner

remapArgRgn : (RegionId -> RegionId) -> ArgPayload -> ArgPayload
remapArgRgn f (ArgRange ax r)      = ArgRange ax (f r)
remapArgRgn f (ArgReduce ac r)     = ArgReduce ac (f r)
remapArgRgn f (ArgRegion r)        = ArgRegion (f r)
remapArgRgn f (ArgJump r)          = ArgJump (f r)
remapArgRgn f (ArgSwitch arms d)   = ArgSwitch (map (\(k, r) => (k, f r)) arms) (f d)
remapArgRgn _ a                    = a

inlineOneCall : FnGraph -> FnGraph -> Either String FnGraph
inlineOneCall caller callee =
  case findCallNode caller.nodes of
    Nothing => Left ("no call to " ++ callee.fnName ++ " inside " ++ caller.fnName)
    Just callNd => do
      let nOff   = S (maxNodeId caller)
          rOff   = S (maxRgnId caller)
          cRgnMap = foldl (\m, r => SM.insert r.rgnId r m) SM.empty callee.regions
          cNodeMap = foldl (\m, n => SM.insert n.nodeId n m) SM.empty callee.nodes
      cRoot <- maybe (Left "callee missing root") Right (SM.lookup callee.root cRgnMap)
      cRetNd <- maybe (Left "callee missing root term") Right (SM.lookup cRoot.term cNodeMap)
      cRetVal <- case (cRetNd.op, cRetNd.src) of
        (OpReturn, rv :: _) => Right rv
        _ => Left "callee root does not terminate with OpReturn"
      let pMap : SM.SortedMap UOpId UOpId
          pMap = foldl (\m, (pid, arg) => SM.insert pid arg m) SM.empty (zip cRoot.params callNd.src)
          mapN : UOpId -> UOpId
          mapN u = fromMaybe (nOff + u) (SM.lookup u pMap)
          mapR : RegionId -> RegionId
          mapR r = if r == callee.root then callNd.home else rOff + r
          cRootParamSet = foldl (\s, p => SS.insert p s) SS.empty cRoot.params
          remappedCalleeNodes =
            map (\n =>
              MkUOpNode (nOff + n.nodeId) n.op n.flags n.ty (mapR n.home)
                (map mapN n.src) (remapArgRgn mapR n.arg))
              (filter (\n => n.nodeId /= cRoot.term && not (SS.contains n.nodeId cRootParamSet)) callee.nodes)
          remappedCalleeRgns =
            map (\r =>
              let p' = map mapR r.parent
              in MkRegionNode (mapR r.rgnId) p' r.kind (map mapN r.params) (map mapN r.stmts) (mapN r.term))
              (filter (\r => r.rgnId /= callee.root) callee.regions)
          inlinedStmts = map mapN cRoot.stmts
          retReplacement = mapN cRetVal
          substCall : UOpId -> UOpId
          substCall u = if u == callNd.nodeId then retReplacement else u
          callerNodes1 =
            map (\n => { src := map substCall n.src } n)
              (filter (\n => n.nodeId /= callNd.nodeId) caller.nodes)
          callerRgns1 =
            map (\r =>
              if r.rgnId == callNd.home then
                let stmts' = concatMap (\sid => if sid == callNd.nodeId then inlinedStmts else [substCall sid]) r.stmts
                in { stmts := stmts', term := substCall r.term } r
              else
                { stmts := map substCall r.stmts, term := substCall r.term } r) caller.regions
      Right ({ nodes := callerNodes1 ++ remappedCalleeNodes
             , regions := callerRgns1 ++ remappedCalleeRgns } caller)
  where
    findCallNode : List UOpNode -> Maybe UOpNode
    findCallNode [] = Nothing
    findCallNode (n :: ns) =
      case (n.op, n.arg) of
        (OpCall, ArgCall _ nm) => if nm == callee.fnName then Just n else findCallNode ns
        _ => findCallNode ns

-- 5. Pass 4: Range Axis Assignment + Static Shape Specialization (TPU)

setOuterRangeAxes : AxisKind -> FnGraph -> FnGraph
setOuterRangeAxes ax fg =
  { nodes := map (\n =>
      case (n.op, n.arg) of
        (OpRange, ArgRange _ br) => { arg := ArgRange ax br } n
        _ => n) fg.nodes } fg

specializeScalarParams : List (Nat, Integer) -> FnGraph -> FnGraph
specializeScalarParams specs fg =
  let rootParams = case lookupRegion fg.root fg.regions of
                     Nothing => []
                     Just rr => rr.params
      slotToNode = foldl (\m, n =>
                     if n.op == OpParam && elem n.nodeId rootParams then
                       case n.arg of ArgParamSlot sl _ => SM.insert sl n.nodeId m; _ => m
                     else m) SM.empty fg.nodes
      (sub, consts) = buildSpecs slotToNode fg.root specs SM.empty [] (S (maxNodeId fg))
      res : UOpId -> UOpId
      res u = fromMaybe u (SM.lookup u sub)
      nodes1 = map (\n => { src := map res n.src } n) fg.nodes ++ reverse consts
  in { nodes := nodes1 } fg
  where
    buildSpecs : SM.SortedMap Nat UOpId -> RegionId -> List (Nat, Integer) ->
                 SM.SortedMap UOpId UOpId -> List UOpNode -> UOpId ->
                 (SM.SortedMap UOpId UOpId, List UOpNode)
    buildSpecs _ _ [] s cs _ = (s, cs)
    buildSpecs slotMap rootR ((sl, val) :: rest) s cs nid =
      case SM.lookup sl slotMap of
        Just pid =>
          let cNd = MkUOpNode nid OpConst 0 (TInt W64 Signed) rootR [] (ArgConst (CBits W64 Signed val))
          in buildSpecs slotMap rootR rest (SM.insert pid nid s) (cNd :: cs) (S nid)
        Nothing => buildSpecs slotMap rootR rest s cs nid

mkGeneralGpuSpec : HwTarget -> FnGraph -> Either String GpuKernelSpec
mkGeneralGpuSpec target fg =
  case extractGpuKernelFromFn target Nothing fg of
    Nothing => Left ("kernel '" ++ fg.fnName ++ "' failed GPU admissibility gate")
    Just sp => Right ({ usesTensorMma := False, usesWarpReduce := False } sp)

-- 6. Binary File I/O Helpers

readBytesFile : String -> IO (Either String (List Bits8))
readBytesFile path = do
  Right buf <- createBufferFromFile path
    | Left err => pure (Left ("failed to read " ++ path ++ ": " ++ show err))
  sz <- rawSize buf
  let szNat : Nat = if sz <= 0 then 0 else cast sz
  bytes <- go buf 0 szNat []
  pure (Right (reverse bytes))
  where
    go : Buffer -> Int -> Nat -> List Bits8 -> IO (List Bits8)
    go _   _ Z     acc = pure acc
    go buf i (S k) acc = do
      b <- getBits8 buf i
      go buf (i + 1) k (b :: acc)

writeBytesFile : String -> List Bits8 -> IO (Either String ())
writeBytesFile path bs = do
  let n : Int = cast (length bs)
  Just buf <- newBuffer n
    | Nothing => pure (Left ("failed to allocate buffer for " ++ path))
  fillBuf buf 0 bs
  Right () <- writeBufferToFile path buf n
    | Left err => pure (Left ("failed to write " ++ path ++ ": " ++ show err))
  pure (Right ())
  where
    fillBuf : Buffer -> Int -> List Bits8 -> IO ()
    fillBuf _ _ [] = pure ()
    fillBuf buf i (b :: rest) = do
      setBits8 buf i b
      fillBuf buf (i + 1) rest

-- 7. Built-In UOp.Eval + EvalF32 Verification on Exact `.uirm` Graphs

runScanMaxEvalChecks : FnGraph -> Either String ()
runScanMaxEvalChecks scanFn = do
  -- Case 1: valid [1, 3] -> max = 3
  checkCase [1, 3] 2 3
  -- Case 2: duplicates [5, 5, 5, 5] -> max = 5
  checkCase [5, 5, 5, 5] 4 5
  -- Case 3: OOB 0xFFFFFFFF -> max = 4294967295
  checkCase [1, 4294967295, 2] 3 4294967295
  -- Case 4: empty M=0 -> max = 0
  checkCase [] 0 0
  where
    checkCase : List Integer -> Integer -> Integer -> Either String ()
    checkCase vals lenI expected =
      let elems = map (VBits W32 Unsigned) vals
          (addr, h1) = allocArray elems emptyHeap
          args = [VArray addr, VBits W64 Signed 0, VBits W64 Signed lenI, VBits W32 Unsigned 0]
      in case runFn 2048 [scanFn] scanFn args h1 of
           OutReturned (VBits W32 Unsigned got) _ =>
             if maskBits W32 got == maskBits W32 expected then Right ()
             else Left ("UOp.Eval scan_max mismatch: got " ++ show got ++ " expected " ++ show expected)
           OutReturned v _ => Left ("UOp.Eval scan_max unexpected return val: " ++ show v)
           OutExited c _ => Left ("UOp.Eval scan_max exited: " ++ show c)
           OutCrashed c _ _ => Left ("UOp.Eval scan_max crashed: " ++ show c)
           OutFault f _ => Left ("UOp.Eval scan_max fault: " ++ show f)

runF32EvalChecks : FnGraph -> FnGraph -> FnGraph -> Either String ()
runF32EvalChecks fusedFn dequantFn projFn = do
  -- Exact 2-row projection matching GemmaGather.idr main:
  -- V=4, M=2, N=3, H=16 (nWords=2, nBlks=1).
  -- Row 1: 0x76543210, 0xFEDCBA98 (all 16 E2M1 codes), ws = 1.5f (0x3FC00000)
  -- Row 3: 0x88888888, 0x88888888 (all -0.0),          ws = 1.0f (0x3F800000)
  -- P[0]: all +1.0 (0x22222222), ps = 1.0f (0x3F800000)
  -- P[1]: 0x97654321, 0x12345678, ps = -0.5f (0xBF000000)
  -- P[2]: all +1.0 (0x22222222), ps = 2.0f (0x40000000)
  let mem0 =
        setF32Array 6 (replicate 32 0) $
        setF32Array 5 (replicate 6 0) $
        setF32Array 4 [0x3F800000, 0xBF000000, 0x40000000] $
        setU32Array 3 [0x22222222, 0x22222222, 0x97654321, 0x12345678, 0x22222222, 0x22222222] $
        setU32Array 2 [1, 3] $
        setF32Array 1 [0x3F800000, 0x3FC00000, 0x3F800000, 0x3F800000] $
        setU32Array 0 [0, 0, 0x76543210, 0xFEDCBA98, 0, 0, 0x88888888, 0x88888888] $
        emptyF32Mem
      i64 : Integer -> F32Val
      i64 = FVBits W64 Signed
      fusedArgs = [FVArr 0, FVArr 1, FVArr 2, FVArr 3, FVArr 4, FVArr 5, i64 0, i64 2, i64 3, i64 3, i64 2, i64 2]
  (_, memF) <- runFnF32 fusedFn fusedArgs mem0
  let yFused = readF32Array 5 6 memF
      -- Expected bit-exact FP32 IEEE-754 patterns:
      -- y[0,0] = +0.0f (0x00000000)
      -- y[0,1] = -12.75f (0xC14C0000)
      -- y[0,2] = +0.0f (0x00000000)
      -- y[1,0] = -0.0f (0x80000000)  <-- exact negative zero!
      -- y[1,1] = +0.0f (0x00000000)  <-- P[1] has negative & positive nibbles with ps=-0.5 -> +0.0 & -0.0 -> +0.0!
      -- y[1,2] = -0.0f (0x80000000)  <-- exact negative zero!
      expected : List Bits32 = [0x00000000, 0xC14C0000, 0x00000000, 0x80000000, 0x00000000, 0x80000000]
  if yFused /= expected
    then Left ("EvalF32 fused 2-row bit mismatch: got " ++ show yFused ++ " expected " ++ show expected)
    else do
      let deqArgs  = [FVArr 0, FVArr 1, FVArr 2, FVArr 6, i64 0, i64 2, i64 2, i64 2]
          projArgs = [FVArr 6, FVArr 3, FVArr 4, FVArr 5, i64 0, i64 2, i64 3, i64 3, i64 2, i64 2]
      (_, memD) <- runFnF32 dequantFn deqArgs mem0
      (_, memU) <- runFnF32 projFn projArgs memD
      let yUnfus = readF32Array 5 6 memU
      if yUnfus /= yFused
        then Left ("EvalF32 fused != unfused: fused=" ++ show yFused ++ " unfused=" ++ show yUnfus)
        else Right ()

-- 8. End-to-End Driver Reading ONE `.uirm` -> All Targets

lowerAllFromUirm : UIRModule -> Either String (UIRModule, String, String, String, FnGraph, FnGraph, FnGraph, FnGraph)
lowerAllFromUirm mod = do
  rawScan   <- findFnByPrefix "idr_ValidatedIndices_scanMaxPrim" mod.fns
  rawDotF   <- findFnByPrefix "idr_GemmaGather_dotRowWordsFusedPrim" mod.fns
  rawColsF  <- findFnByPrefix "idr_GemmaGather_projectRowColsFusedPrim" mod.fns
  rawSliceF <- findFnByPrefix "idr_GemmaGather_gemmaGatherProjSlicePrim" mod.fns
  rawDeqW   <- findFnByPrefix "idr_GemmaGather_dequantWordsRowPrim" mod.fns
  rawDeqS   <- findFnByPrefix "idr_GemmaGather_gemmaDequantGatherSlicePrim" mod.fns
  rawDotT   <- findFnByPrefix "idr_GemmaGather_dotRowWordsFromTempPrim" mod.fns
  rawColsT  <- findFnByPrefix "idr_GemmaGather_projectFromTempColsPrim" mod.fns
  rawProjS  <- findFnByPrefix "idr_GemmaGather_gemmaProjectFromTempSlicePrim" mod.fns

  -- Pass 1: Narrow, unbox single-field newtypes (`ReadOnlyIndices`), & strip proven bounds guards
  let newtypes = collectNewtypes mod.sums
      nScan    = { fnName := "scan_max_u32" } (narrowKernelFn newtypes rawScan)
      nDotF    = narrowKernelFn newtypes rawDotF
      nColsF   = narrowKernelFn newtypes rawColsF
      nSliceF0 = narrowKernelFn newtypes rawSliceF
      nDeqW    = narrowKernelFn newtypes rawDeqW
      nDeqS0   = narrowKernelFn newtypes rawDeqS
      nDotT    = narrowKernelFn newtypes rawDotT
      nColsT   = narrowKernelFn newtypes rawColsT
      nProjS   = narrowKernelFn newtypes rawProjS
  (nSliceF, nDeqS) <- case findFnByPrefix "idr_ValidatedIndices_readOnlyIndexPrim" mod.fns of
    Right rawRo => do
      let nRo = narrowKernelFn newtypes rawRo
      s1 <- inlineOneCall nSliceF0 nRo
      s2 <- inlineOneCall nDeqS0 nRo
      Right (s1, s2)
    Left _ => Right (nSliceF0, nDeqS0)

  -- Pass 2: Promote canonical counted tail-loops into structured OpRange / OpReduce
  pDotF   <- promoteCountedLoop AxisLoop nDotF
  pColsF  <- promoteCountedLoop AxisLoop nColsF
  pSliceF <- promoteCountedLoop AxisLoop nSliceF
  pDeqW   <- promoteCountedLoop AxisLoop nDeqW
  pDeqS   <- promoteCountedLoop AxisLoop nDeqS
  pDotT   <- promoteCountedLoop AxisLoop nDotT
  pColsT  <- promoteCountedLoop AxisLoop nColsT
  pProjS  <- promoteCountedLoop AxisLoop nProjS

  -- Pass 3: Inline helpers into self-contained single-graph kernels
  cColsF   <- inlineOneCall pColsF pDotF
  fusedCpu <- map (\g => { fnName := "gemma_gather_proj_fused_slice" } g) (inlineOneCall pSliceF cColsF)
  deqCpu   <- map (\g => { fnName := "gemma_dequant_gather_slice" } g) (inlineOneCall pDeqS pDeqW)
  cColsT   <- inlineOneCall pColsT pDotT
  projCpu  <- map (\g => { fnName := "gemma_project_from_temp_slice" } g) (inlineOneCall pProjS cColsT)

  -- Pass 4: Verify CPU kernel module with `UOp.Pass.Pipeline.verifyModule PhPostFrames`
  let cpuMod = MkUIRModule "" [] [fusedCpu, deqCpu, projCpu, nScan]
  case UOp.Pass.Pipeline.verifyModule PhPostFrames cpuMod of
    Left err => Left ("CPU verifyModule failed: " ++ show err)
    Right _  => pure ()

  -- Pass 5: Promote outer 2D ranges to `AxisGlobal` for Metal MSL 3.2 & PTX sm_86
  let fusedGpu = { fnName := "gemma_gather_proj_fused_metal" } (setOuterRangeAxes AxisGlobal fusedCpu)
      deqGpu   = { fnName := "gemma_dequant_gather_metal" } (setOuterRangeAxes AxisGlobal deqCpu)
      projGpu  = { fnName := "gemma_project_from_temp_metal" } (setOuterRangeAxes AxisGlobal projCpu)
      gpuMod   = MkUIRModule "" [] [fusedGpu, deqGpu, projGpu]
  case UOp.Pass.Pipeline.verifyModule PhPostFrames gpuMod of
    Left err => Left ("GPU verifyModule failed: " ++ show err)
    Right _  => pure ()

  -- Emit live Apple M2 Max Metal 3.2 MSL from THAT EXACT GPU module
  mSpecs <- traverse (mkGeneralGpuSpec targetMetalM6) [fusedGpu, deqGpu, projGpu]
  mRes   <- emitMetal gpuMod mSpecs targetMetalM6

  -- Emit compile-only NVIDIA PTX sm_86 from THAT EXACT GPU module
  pSpecs <- traverse (mkGeneralGpuSpec targetPtxSm86) [fusedGpu, deqGpu, projGpu]
  pRes   <- emitPTX gpuMod pSpecs targetPtxSm86

  -- Emit compile-only TPU StableHLO specialized to diffusiongemma-26B-A4B-it [256, 704, 352]
  let tpuFn = { fnName := "gemma_gather_proj_diffusiongemma_256x704x2816" }
                (specializeScalarParams [(7, 256), (9, 704), (11, 352)] fusedGpu)
  tpuMlir <- case lowerUOpToStableHlo tpuFn [] of
               Left err => Left ("TPU StableHLO emit failed: " ++ show err)
               Right s  => Right s

  Right (cpuMod, mRes.mslSource, pRes.ptxSource, tpuMlir, fusedCpu, deqCpu, projCpu, nScan)

covering
main : IO ()
main = do
  args <- drop 1 <$> getArgs
  let (inPath, outDir) = case args of
        (i :: o :: _) => (i, o)
        _             => ("workloads/gemma_gather/build/gemma_gather.uirm", "workloads/gemma_gather/build")
  Right raw <- readBytesFile inPath
    | Left err => die err
  Right mod <- pure (decodeModule raw)
    | Left err => die ("decodeModule failed: " ++ err)
  putStrLn ("loaded_uirm path=" ++ inPath ++ " bytes=" ++ show (length raw) ++ " fns=" ++ show (length mod.fns))
  case lowerAllFromUirm mod of
    Left err => die ("lowerAllFromUirm failed: " ++ err)
    Right (cpuMod, metalSrc, ptxSrc, tpuMlir, fusedFn, deqFn, projFn, scanFn) => do
      -- Verify UOp.Eval + EvalF32 on the exact graphs decoded from gemma_gather.uirm
      case runScanMaxEvalChecks scanFn of
        Left err => die err
        Right () => putStrLn "uop_eval_scan_max=PASS (4/4 cases incl. duplicates, 0xFFFFFFFF, M=0)"
      case runF32EvalChecks fusedFn deqFn projFn of
        Left err => die err
        Right () => putStrLn "uop_eval_f32_two_row=PASS (bit-exact incl. -0.0f=0x80000000 & fused==unfused)"
      let cpuUirmPath = outDir ++ "/gemma_gather_kernels.uirm"
          metalPath   = outDir ++ "/gemma_gather_metal.metal"
          ptxPath     = outDir ++ "/gemma_gather_ptx.ptx"
          tpuPath     = outDir ++ "/gemma_gather_tpu_shlo.mlir"
      Right () <- writeBytesFile cpuUirmPath (encodeModule cpuMod)
        | Left err => die err
      Right () <- writeFile metalPath metalSrc
        | Left err => die ("writeFile metal failed: " ++ show err)
      Right () <- writeFile ptxPath ptxSrc
        | Left err => die ("writeFile ptx failed: " ++ show err)
      Right () <- writeFile tpuPath tpuMlir
        | Left err => die ("writeFile tpu failed: " ++ show err)
      putStrLn ("emitted_cpu_uirm=" ++ cpuUirmPath ++ " fns=" ++ show (length cpuMod.fns))
      putStrLn ("emitted_metal=" ++ metalPath ++ " bytes=" ++ show (length metalSrc))
      putStrLn ("emitted_ptx=" ++ ptxPath ++ " bytes=" ++ show (length ptxSrc))
      putStrLn ("emitted_tpu_shlo=" ++ tpuPath ++ " bytes=" ++ show (length tpuMlir))
  where
    die : String -> IO ()
    die msg = do
      ignore (fPutStr stderr ("gemma-lower: error: " ++ msg ++ "\n"))
      exitFailure
