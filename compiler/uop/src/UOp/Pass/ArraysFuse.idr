-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Producer-consumer pull-array fusion (`OpArrayBuild` -> `OpArrayIndex`),
||| `OpArrayBuild` materialization into `OpAlloc` + nested `OpRange` + `OpStore`
||| loops, and linear `TLArray` move verification.
module UOp.Pass.ArraysFuse

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.TailLoop

%default total

-- Arrays & Rangeify statistics

public export
record ArraysStats where
  constructor MkArraysStats
  arrayBuildsLowered  : Nat
  rangeLoopsTiled     : Nat
  larrayMovesVerified : Nat
  gpuKernelsExtracted : Nat

public export
Eq ArraysStats where
  a == b = a.arrayBuildsLowered  == b.arrayBuildsLowered
        && a.rangeLoopsTiled     == b.rangeLoopsTiled
        && a.larrayMovesVerified == b.larrayMovesVerified
        && a.gpuKernelsExtracted == b.gpuKernelsExtracted

public export
Show ArraysStats where
  show s = "ArraysStats{builds=" ++ show s.arrayBuildsLowered
        ++ ", tiled=" ++ show s.rangeLoopsTiled
        ++ ", larrayMoves=" ++ show s.larrayMovesVerified
        ++ ", gpuKernels=" ++ show s.gpuKernelsExtracted ++ "}"

public export
zeroArraysStats : ArraysStats
zeroArraysStats = MkArraysStats 0 0 0 0

-- Pure-DAG transitively-used stmt insertion & region re-homing helpers

stmtUsesPureTransitively : FnGraph -> RegionId -> UOpId -> UOpId -> Bool
stmtUsesPureTransitively fg rgnId startId targetId =
  go (S (length fg.nodes)) [startId] []
  where
    go : Nat -> List UOpId -> List UOpId -> Bool
    go _ [] _ = False
    go Z _ _ = False
    go (S fuel) (u :: work) seen =
      if u == targetId then True
      else if elem u seen then go fuel work seen
      else case lookupNode u fg.nodes of
        Nothing => go fuel work (u :: seen)
        Just nd =>
          if nd.home /= rgnId then go fuel work (u :: seen)
          else if elem targetId nd.src then True
          else let pureSrcs = filter (\s => case lookupNode s fg.nodes of
                                              Just sn => sn.home == rgnId && opRole sn.op == RolePure
                                              Nothing => False) nd.src
               in go fuel (pureSrcs ++ work) (u :: seen)

insertStmtsBeforeUse : FnGraph -> RegionNode -> UOpId -> List UOpId -> RegionNode
insertStmtsBeforeUse fg rgn anchorId extra =
  if isNil extra then rgn
  else { stmts := insertIn rgn.stmts } rgn
  where
    hasExact : Bool
    hasExact = elem anchorId rgn.stmts

    insertIn : List UOpId -> List UOpId
    insertIn [] = extra
    insertIn (s :: ss) =
      if hasExact
        then if s == anchorId then extra ++ (s :: ss) else s :: insertIn ss
        else if stmtUsesPureTransitively fg rgn.rgnId s anchorId
               then extra ++ (s :: ss)
               else s :: insertIn ss

insertAfterStmt : UOpId -> List UOpId -> List UOpId -> List UOpId
insertAfterStmt _ extra [] = extra
insertAfterStmt anchor extra (s :: ss) =
  if s == anchor then s :: (extra ++ ss) else s :: insertAfterStmt anchor extra ss

applySubst : List (UOpId, UOpId) -> UOpId -> UOpId
applySubst [] u = u
applySubst ((f, t) :: rest) u = if u == f then t else applySubst rest u

replaceAllUsesFn : UOpId -> UOpId -> FnGraph -> FnGraph
replaceAllUsesFn fromId toId fg =
  { nodes := map (\nd => { src := map (\s => if s == fromId then toId else s) nd.src } nd) fg.nodes } fg

rehomeBodyAndPrune : RegionNode -> RegionId -> List (UOpId, UOpId) -> List UOpId -> FnGraph -> FnGraph
rehomeBodyAndPrune oldBody newHome substs extraDead fg =
  let deadIds = oldBody.term :: (oldBody.params ++ extraDead)
      nodes1 = map (\nd =>
                      let h1 = if nd.home == oldBody.rgnId && nd.nodeId /= oldBody.term
                                  && not (elem nd.nodeId oldBody.params)
                                 then newHome else nd.home
                      in { home := h1, src := map (applySubst substs) nd.src } nd)
                   fg.nodes
      nodes2 = filter (\nd => not (elem nd.nodeId deadIds)) nodes1
      rgns1  = filter (\rn => rn.rgnId /= oldBody.rgnId) fg.regions
      rgns2  = map (\rn =>
                      let p1 = if rn.parent == Just oldBody.rgnId then Just newHome else rn.parent
                      in { parent := p1
                         , params := filter (\u => not (elem u deadIds)) rn.params
                         , stmts  := filter (\u => not (elem u deadIds)) rn.stmts } rn)
                   rgns1
  in { nodes := nodes2, regions := rgns2 } fg

i64TyA : Ty
i64TyA = TInt W64 Signed

emitFlatIndex : RegionId -> List UOpId -> List UOpId -> FnGraph -> (UOpId, FnGraph)
emitFlatIndex home [] _ fg =
  appendFreshNode OpConst 0 i64TyA home [] (ArgConst (CBits W64 Signed 0)) fg
emitFlatIndex home (i0 :: restIdxs) exts fg =
  case exts of
    []           => (i0, fg)
    (_ :: eRest) => go i0 restIdxs eRest fg
  where
    go : UOpId -> List UOpId -> List UOpId -> FnGraph -> (UOpId, FnGraph)
    go flat [] _ f = (flat, f)
    go flat _ [] f = (flat, f)
    go flat (i :: is) (e :: es) f =
      let (mulId, f1) = appendFreshNode OpAlu 0 i64TyA home [flat, e] (ArgAlu AluMul) f
          (addId, f2) = appendFreshNode OpAlu 0 i64TyA home [mulId, i] (ArgAlu AluAdd) f1
      in go addId is es f2

emitUnitRet : RegionId -> FnGraph -> (UOpId, FnGraph)
emitUnitRet r fg =
  let (uc, fg1) = appendFreshNode OpConst 0 TUnit r [] (ArgConst CUnit) fg
  in appendFreshNode OpReturn 0 TUnit r [uc] ArgNone fg1

-- 1. Single-use producer-consumer pull-array fusion (`ArrayBuild` -> `ArrayIndex`)

findFusiblePair : FnGraph -> List (UOpId, Nat) -> Maybe (UOpNode, UOpNode, RegionNode, UOpId)
findFusiblePair fg uses = go fg.nodes
  where
    go : List UOpNode -> Maybe (UOpNode, UOpNode, RegionNode, UOpId)
    go [] = Nothing
    go (n :: ns) =
      case (n.op, n.src) of
        (OpArrayIndex, prodId :: idxArgs) =>
          case lookupNode prodId fg.nodes of
            Just prod =>
              case (prod.op, prod.arg) of
                (OpArrayBuild, ArgArrayBuild rk bodyR) =>
                  if useCountOf prod.nodeId uses /= 1 || length idxArgs /= rk
                    then go ns
                    else case lookupRegion bodyR fg.regions of
                      Just body =>
                        if length body.params /= rk then go ns
                        else case lookupNode body.term fg.nodes of
                          Just termNd =>
                            case (termNd.op, termNd.src) of
                              (OpReturn, [retVal]) => Just (n, prod, body, retVal)
                              _ => go ns
                          Nothing => go ns
                      Nothing => go ns
                _ => go ns
            Nothing => go ns
        _ => go ns

public export
fuseOnePullArray : FnGraph -> Maybe FnGraph
fuseOnePullArray fg0 =
  if isNil fg0.nodes then Nothing
  else
    let uses = countNodeUses fg0
    in case findFusiblePair fg0 uses of
      Nothing => Nothing
      Just (idxNd, bldNd, bodyRn, retVal0) =>
        let idxArgs = case idxNd.src of (_ :: rs) => rs; [] => []
            substs  = zip bodyRn.params idxArgs
            retVal  = applySubst substs retVal0
            fg1 = case lookupRegion idxNd.home fg0.regions of
                    Just hr => updateRegionT (insertStmtsBeforeUse fg0 hr idxNd.nodeId bodyRn.stmts) fg0
                    Nothing => fg0
            fg2 = replaceAllUsesFn idxNd.nodeId retVal fg1
            fg3 = rehomeBodyAndPrune bodyRn idxNd.home substs [idxNd.nodeId, bldNd.nodeId] fg2
        in Just fg3

-- 2. Materialize remaining `OpArrayBuild` into `OpAlloc` + nested `OpRange` + `OpStore`

findFirstArrayBuild : List UOpNode -> Maybe UOpNode
findFirstArrayBuild [] = Nothing
findFirstArrayBuild (n :: ns) = if n.op == OpArrayBuild then Just n else findFirstArrayBuild ns

arrayElemTy : Ty -> Ty
arrayElemTy (TArray _ e)  = e
arrayElemTy (TLArray _ e) = e
arrayElemTy _             = TF64

arrayEscapes : FnGraph -> UOpId -> Bool
arrayEscapes fg bldId = any escapesIn fg.nodes
  where
    escapesIn : UOpNode -> Bool
    escapesIn n =
      case (n.op, n.src) of
        (OpArrayIndex, s0 :: rest) => elem bldId rest
        _                          => elem bldId n.src

emitExtentProduct : RegionId -> List UOpId -> FnGraph -> (UOpId, FnGraph)
emitExtentProduct home [] fg =
  appendFreshNode OpConst 0 i64TyA home [] (ArgConst (CBits W64 Signed 1)) fg
emitExtentProduct home (e0 :: es) fg = go e0 es fg
  where
    go : UOpId -> List UOpId -> FnGraph -> (UOpId, FnGraph)
    go acc [] f = (acc, f)
    go acc (e :: rest) f =
      let (mId, f1) = appendFreshNode OpAlu 0 i64TyA home [acc, e] (ArgAlu AluMul) f
      in go mId rest f1

buildNestedRanges : RegionId -> List UOpId -> FnGraph ->
                    (RegionId, Maybe UOpId, List UOpId, FnGraph)
buildNestedRanges home exts fg0 = go home Nothing [] exts fg0
  where
    go : RegionId -> Maybe UOpId -> List UOpId -> List UOpId -> FnGraph ->
         (RegionId, Maybe UOpId, List UOpId, FnGraph)
    go dstR outerR idxsRev [] f = (dstR, outerR, reverse idxsRev, f)
    go dstR outerR idxsRev (ext :: rest) f =
      let rId = nextRegionIdT f
          (pId, f1) = appendFreshNode OpParam 0 i64TyA rId [] (ArgParamSlot 0 Borrow) f
          newRgn = MkRegionNode rId (Just dstR) RgnRangeBody [pId] [] 0
          f2 = { regions := f1.regions ++ [newRgn] } f1
          (rngId, f3) = appendFreshNode OpRange 0 TUnit dstR [ext] (ArgRange AxisLoop rId) f2
          (outer1, f4) =
            case outerR of
              Nothing => (Just rngId, f3)
              Just o  =>
                let (retId, f3a) = emitUnitRet dstR f3
                    f3b = case lookupRegion dstR f3a.regions of
                            Just prev => updateRegionT ({ stmts := prev.stmts ++ [rngId], term := retId } prev) f3a
                            Nothing   => f3a
                in (Just o, f3b)
      in go rId outer1 (pId :: idxsRev) rest f4

rewriteIndexUsersToLoads : UOpId -> List UOpId -> FnGraph -> FnGraph
rewriteIndexUsersToLoads bldId exts fg0 =
  let idxIds = map (.nodeId) (filter isIdxUser fg0.nodes)
  in foldl rewriteOne fg0 idxIds
  where
    isIdxUser : UOpNode -> Bool
    isIdxUser n =
      case (n.op, n.src) of
        (OpArrayIndex, s0 :: _) => s0 == bldId
        _                       => False

    rewriteOne : FnGraph -> UOpId -> FnGraph
    rewriteOne fg uid =
      case lookupNode uid fg.nodes of
        Nothing => fg
        Just snap =>
          let idxs = case snap.src of (_ :: rs) => rs; [] => []
              (lf, fg1) = emitFlatIndex snap.home idxs exts fg
              nd1 = { op := OpLoad, arg := ArgLoad LoadBorrow, src := [bldId, lf] } snap
              fg2 = updateNodeT nd1 fg1
          in case lookupRegion snap.home fg2.regions of
               Nothing => fg2
               Just rn =>
                 if elem uid rn.stmts then fg2
                 else updateRegionT (insertStmtsBeforeUse fg2 rn uid [uid]) fg2

public export
lowerOneArrayBuild : FnGraph -> Maybe FnGraph
lowerOneArrayBuild fg0 =
  case findFirstArrayBuild fg0.nodes of
    Nothing => Nothing
    Just bldNd =>
      case bldNd.arg of
        ArgArrayBuild _ bodyR =>
          case lookupRegion bodyR fg0.regions of
            Nothing => Nothing
            Just bodyRn =>
              case lookupNode bodyRn.term fg0.nodes of
                Nothing => Nothing
                Just termNd =>
                  case termNd.src of
                    [] => Nothing
                    (elemVal0 :: _) =>
                      let home    = bldNd.home
                          exts    = bldNd.src
                          elemTy  = arrayElemTy bldNd.ty
                          escapes = arrayEscapes fg0 bldNd.nodeId
                          (totalId, fg1) = emitExtentProduct home exts fg0
                          allocTy = if escapes then bldNd.ty else TLArray 1 elemTy
                          allocNd = { op := OpAlloc, ty := allocTy
                                    , arg := ArgAlloc AllocHeapObject
                                    , src := [totalId] } bldNd
                          fg2 = updateNodeT allocNd fg1
                          (dstRgn, mOuterRng, loopIdxs, fg3) = buildNestedRanges home exts fg2
                          substs  = zip bodyRn.params loopIdxs
                          elemVal = applySubst substs elemVal0
                          (flatId, fg4) = emitFlatIndex dstRgn loopIdxs exts fg3
                          (stId,   fg5) = appendFreshNode OpStore 0 TUnit dstRgn
                                            [bldNd.nodeId, flatId, elemVal] (ArgStore StoreRaw) fg4
                          (toInsert, fg6) =
                            case mOuterRng of
                              Nothing => (bodyRn.stmts ++ [stId], fg5)
                              Just outerRng =>
                                let (retId, fg5a) = emitUnitRet dstRgn fg5
                                    fg5b = case lookupRegion dstRgn fg5a.regions of
                                             Just ir => updateRegionT
                                                          ({ stmts := ir.stmts ++ bodyRn.stmts ++ [stId]
                                                           , term  := retId } ir) fg5a
                                             Nothing => fg5a
                                in ([outerRng], fg5b)
                          fg7 = case lookupRegion home fg6.regions of
                                  Just hr => updateRegionT
                                               ({ stmts := insertAfterStmt bldNd.nodeId toInsert hr.stmts } hr) fg6
                                  Nothing => fg6
                          fg8 = rehomeBodyAndPrune bodyRn dstRgn substs [] fg7
                          fg9 = if escapes then fg8 else rewriteIndexUsersToLoads bldNd.nodeId exts fg8
                      in Just fg9
        _ => Nothing

-- 3. Linear `TLArray` move algebra verification

public export
verifyLinearMoves : FnGraph -> Nat
verifyLinearMoves fg =
  let duped = mapMaybe (\n => case (n.op, n.src) of (OpDup, x :: _) => Just x; _ => Nothing) fg.nodes
  in length (filter (isCleanMove duped) fg.nodes)
  where
    isCleanMove : List UOpId -> UOpNode -> Bool
    isCleanMove duped n =
      if n.op /= OpExchange && n.op /= OpSwap && n.op /= OpArrayUpdate then False
      else case n.src of
        [] => False
        (bufId :: restSrc) =>
          case lookupNode bufId fg.nodes of
            Nothing => False
            Just bufNd =>
              case bufNd.ty of
                TLArray _ _ =>
                  if elem bufId duped || elem bufId restSrc then False
                  else case (n.op, n.arg) of
                    (OpArrayUpdate, ArgArrayUpdate updR) =>
                      not (any (\inNd => inNd.home == updR && elem bufId inNd.src) fg.nodes)
                    _ => True
                _ => False
