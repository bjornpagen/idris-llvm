-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure, total, proof-carrying scoped UOp rewrite pass:
|||   - Algebraic & constant simplification (`UOp.Pass.RewritePure`)
|||   - Typed `BuiltinSym` constant folding (zero string comparisons)
|||   - Scoped forward CSE with memory-barrier heap-read eviction
|||   - Miné DBM Zone guard elimination & branch-condition refinement (`UOp.Pass.Zone`)
|||   - Constant `OpSwitch` folding, `OpStrConcat` flattening, constructor eta
|||   - Effect-gated reachability DCE & dense node/region compaction (`UOp.Pass.Dce`)
|||   - Cold-branch `OpCon` sinking to LCA `SwitchArm`/`Join` (`sinkConToUses`)
module UOp.Pass.Rewrite

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Props
import UOp.Typed
import UOp.Types
import UOp.Wire
import public UOp.Pass.Zone
import public UOp.Pass.RewritePure
import public UOp.Pass.Dce

%default total

-- Rewrite statistics

public export
record RewriteStats where
  constructor MkRewriteStats
  folded           : Nat
  csed             : Nat
  guardsEliminated : Nat
  switchesFolded   : Nat
  dced             : Nat

public export
Eq RewriteStats where
  a == b = a.folded == b.folded
        && a.csed == b.csed
        && a.guardsEliminated == b.guardsEliminated
        && a.switchesFolded == b.switchesFolded
        && a.dced == b.dced

public export
Show RewriteStats where
  show s = "RewriteStats{folded=" ++ show s.folded
        ++ ", csed=" ++ show s.csed
        ++ ", guards=" ++ show s.guardsEliminated
        ++ ", switches=" ++ show s.switchesFolded
        ++ ", dced=" ++ show s.dced ++ "}"

public export
zeroRewriteStats : RewriteStats
zeroRewriteStats = MkRewriteStats 0 0 0 0 0

public export
addRewriteStats : RewriteStats -> RewriteStats -> RewriteStats
addRewriteStats a b = MkRewriteStats
  (a.folded + b.folded)
  (a.csed + b.csed)
  (a.guardsEliminated + b.guardsEliminated)
  (a.switchesFolded + b.switchesFolded)
  (a.dced + b.dced)

-- Indexed rewriter state (O(log N) node/region/alias/done lookups & updates)

maxNodeId : List UOpNode -> Nat
maxNodeId [] = 0
maxNodeId (n :: ns) = max (S n.nodeId) (maxNodeId ns)

lookupCtorArity : TypeEnv -> Nat -> Nat -> Maybe Nat
lookupCtorArity tenv sid cid =
  case lookupCtorFields tenv sid cid of
    Nothing => Nothing
    Just fs => Just (length fs)

record RwState where
  constructor MkRwState
  tenv         : TypeEnv
  fnName       : String
  fnParams     : List (Ty, OwnershipMode)
  fnRetTy      : Ty
  fnRoot       : RegionId
  nodeMap      : SortedMap UOpId UOpNode
  rgnMap       : SortedMap RegionId RegionNode
  rgnCount     : Nat
  nextId       : UOpId
  aliases      : SortedMap UOpId UOpId
  resetTargets : SortedSet UOpId
  pureDone     : SortedSet UOpId
  stats        : RewriteStats

initRwState : TypeEnv -> FnGraph -> RwState
initRwState tenv fg =
  let nMap = foldl (\m, nd => insert nd.nodeId nd m) (the (SortedMap UOpId UOpNode) empty) fg.nodes
      rMap = foldl (\m, rn => insert rn.rgnId rn m) (the (SortedMap RegionId RegionNode) empty) fg.regions
      rts  = foldl collectReset (the (SortedSet UOpId) empty) fg.nodes
  in MkRwState tenv fg.fnName fg.params fg.retTy fg.root nMap rMap (length fg.regions)
       (maxNodeId fg.nodes) empty rts empty zeroRewriteStats
  where
    collectReset : SortedSet UOpId -> UOpNode -> SortedSet UOpId
    collectReset acc nd =
      case (nd.op, nd.src) of
        (OpReset, x :: _) => insert x acc
        _                 => acc

getNodeSt : RwState -> UOpId -> Maybe UOpNode
getNodeSt st u = lookup u st.nodeMap

putNodeSt : UOpNode -> RwState -> RwState
putNodeSt nd st = { nodeMap := insert nd.nodeId nd st.nodeMap } st

getRgnSt : RwState -> RegionId -> Maybe RegionNode
getRgnSt st r = lookup r st.rgnMap

putRgnSt : RegionNode -> RwState -> RwState
putRgnSt rn st = { rgnMap := insert rn.rgnId rn st.rgnMap } st

resolveAliasFuel : Nat -> SortedMap UOpId UOpId -> UOpId -> UOpId
resolveAliasFuel Z _ u = u
resolveAliasFuel (S k) als u =
  case lookup u als of
    Nothing => u
    Just v  => if v == u then u else resolveAliasFuel k als v

resolveSt : RwState -> UOpId -> UOpId
resolveSt st u = resolveAliasFuel (S st.nextId) st.aliases u

setAliasSt : UOpId -> UOpId -> RwState -> RwState
setAliasSt from to st =
  if from == to then st else { aliases := insert from to st.aliases } st

markPureDoneSt : UOpId -> RwState -> RwState
markPureDoneSt u st = { pureDone := insert u st.pureDone } st

allocConstSt : RegionId -> Ty -> ConstVal -> RwState -> (UOpId, RwState)
allocConstSt home ty cv st =
  let cid = st.nextId
      nd  = MkUOpNode cid OpConst 0 ty home [] (ArgConst cv)
  in (cid, { nodeMap := insert cid nd st.nodeMap, nextId := S cid } st)

bumpFolded : RwState -> RwState
bumpFolded st = { stats := { folded := S st.stats.folded } st.stats } st

bumpCsed : RwState -> RwState
bumpCsed st = { stats := { csed := S st.stats.csed } st.stats } st

bumpGuard : RwState -> RwState
bumpGuard st = { stats := { guardsEliminated := S st.stats.guardsEliminated } st.stats } st

bumpSwitch : RwState -> RwState
bumpSwitch st = { stats := { switchesFolded := S st.stats.switchesFolded } st.stats } st

-- Dominance-safe scope slicing: every layer in `sc` is an ancestor of `curR`
-- up to the nearest isolated boundary, so peeling to `targetHome` is O(depth).

dominatingScopesFor : RegionId -> ScopeStack -> ScopeStack
dominatingScopesFor _ [] = []
dominatingScopesFor targetHome (l :: ls) =
  if l.rgnId == targetHome then l :: ls
  else if l.isolated then []
  else dominatingScopesFor targetHome ls

lookupDominatingCse : RegionId -> ScopeStack ->
                      Op -> Ty -> List UOpId -> ArgPayload -> Maybe UOpId
lookupDominatingCse targetHome sc o t ss a =
  lookupCse (dominatingScopesFor targetHome sc) o t ss a

insertCseInLayer : RegionId -> CseEntry -> ScopeStack -> ScopeStack
insertCseInLayer _ _ [] = []
insertCseInLayer targetR e (l :: ls) =
  if l.rgnId == targetR
    then insertCseLayer e l :: ls
    else if l.isolated
           then l :: ls
           else l :: insertCseInLayer targetR e ls

insertConInLayer : RegionId -> ConInfo -> ScopeStack -> ScopeStack
insertConInLayer _ _ [] = []
insertConInLayer targetR ci (l :: ls) =
  if l.rgnId == targetR
    then ({ cons := insertOptMap ci.cellId ci l.cons } l) :: ls
    else if l.isolated
           then l :: ls
           else l :: insertConInLayer targetR ci ls

isPureExtNode : UOpNode -> Bool
isPureExtNode nd =
  case (nd.op, nd.arg) of
    (OpExtCall, ArgExtSym sid nm) =>
      case resolveBuiltinSym sid nm of
        Just bs => extCanHashCons (builtinExtSym bs)
        Nothing => False
    _ => False

collectConstVals : RwState -> List UOpId -> Maybe (List ConstVal)
collectConstVals _ [] = Just []
collectConstVals st (u :: us) =
  case getNodeSt st u of
    Just n =>
      case (n.op, n.arg) of
        (OpConst, ArgConst cv) =>
          case collectConstVals st us of
            Just rest => Just (cv :: rest)
            Nothing   => Nothing
        _ => Nothing
    Nothing => Nothing

tryFoldExtCallNode : RwState -> UOpNode -> Maybe ConstVal
tryFoldExtCallNode st nd =
  case nd.arg of
    ArgExtSym extId extNm =>
      case resolveBuiltinSym extId extNm of
        Nothing => Nothing
        Just bs =>
          case collectConstVals st nd.src of
            Nothing  => Nothing
            Just cvs => foldBuiltinExtCallWithTy bs nd.ty cvs
    _ => Nothing

-- Pure DAG topological resolution (bounded by node count, guaranteed total)

mutual
  resolvePureFuel : Nat -> ScopeStack -> ZoneState -> UOpId -> RwState ->
                    (UOpId, ScopeStack, ZoneState, RwState)
  resolvePureFuel Z sc z u st = (resolveSt st u, sc, z, st)
  resolvePureFuel (S fuel) sc z rawU st =
    let u = resolveSt st rawU
    in if contains u st.pureDone then (u, sc, z, st)
       else case getNodeSt st u of
         Nothing => (u, sc, z, st)
         Just nd =>
           if opRole nd.op /= RolePure && not (isPureExtNode nd)
             then (u, sc, z, st)
             else
               let (resolvedSrc, sc1, z1, st1) = resolvePureList fuel sc z nd.src st
                   nd1 = { src := resolvedSrc } nd
                   st2 = putNodeSt nd1 st1
                   domSc = dominatingScopesFor nd1.home sc1
                   simp = if isPureExtNode nd1
                            then case tryFoldExtCallNode st2 nd1 of
                                   Just cv => SimpConst nd1.ty cv
                                   Nothing => SimpNone
                            else trySimplifyPureWith (getNodeSt st2) (resolveSt st2) domSc nd1
               in case simp of
                    SimpAlias targetRaw =>
                      let target = resolveSt st2 targetRaw
                          st3 = bumpFolded (markPureDoneSt u (setAliasSt u target st2))
                          z2  = recordScalarFactsWith (getNodeSt st3) (resolveSt st3) target z1
                      in (target, sc1, z2, st3)
                    SimpConst ty cv =>
                      let (cid, st3) = allocConstSt nd1.home ty cv st2
                          st4 = bumpFolded (markPureDoneSt cid (markPureDoneSt u (setAliasSt u cid st3)))
                          z2  = recordScalarFactsWith (getNodeSt st4) (resolveSt st4) cid z1
                      in (cid, sc1, z2, st4)
                    SimpRewriteNode newOp newSrc newArg =>
                      let (rSrc2, sc2, z2, st3) = resolvePureList fuel sc1 z1 newSrc st2
                          nd2 = { op := newOp, src := rSrc2, arg := newArg } nd1
                          st4 = bumpFolded (markPureDoneSt u (putNodeSt nd2 st3))
                          z3  = recordScalarFactsWith (getNodeSt st4) (resolveSt st4) u z2
                          sc3 = if nd2.flags == 0
                                  then insertCseInLayer nd2.home (MkCseEntry nd2.op nd2.ty nd2.src nd2.arg u) sc2
                                  else sc2
                      in (u, sc3, z3, st4)
                    SimpNone =>
                      if nd1.flags /= 0
                        then let z2  = recordScalarFactsWith (getNodeSt st2) (resolveSt st2) u z1
                                 st3 = markPureDoneSt u st2
                             in (u, sc1, z2, st3)
                        else case lookupDominatingCse nd1.home sc1 nd1.op nd1.ty nd1.src nd1.arg of
                               Just hit =>
                                 if hit == u
                                   then let z2  = recordScalarFactsWith (getNodeSt st2) (resolveSt st2) u z1
                                            st3 = markPureDoneSt u st2
                                        in (u, sc1, z2, st3)
                                   else let st3 = bumpCsed (markPureDoneSt u (setAliasSt u hit st2))
                                        in (hit, sc1, z1, st3)
                               Nothing =>
                                 let sc2 = insertCseInLayer nd1.home (MkCseEntry nd1.op nd1.ty nd1.src nd1.arg u) sc1
                                     z2  = recordScalarFactsWith (getNodeSt st2) (resolveSt st2) u z1
                                     st3 = markPureDoneSt u st2
                                 in (u, sc2, z2, st3)

  resolvePureList : Nat -> ScopeStack -> ZoneState -> List UOpId -> RwState ->
                    (List UOpId, ScopeStack, ZoneState, RwState)
  resolvePureList _ sc z [] st = ([], sc, z, st)
  resolvePureList fuel sc z (u :: us) st =
    let (u1, sc1, z1, st1)   = resolvePureFuel fuel sc z u st
        (us1, sc2, z2, st2)  = resolvePureList fuel sc1 z1 us st1
    in (u1 :: us1, sc2, z2, st2)

-- OpStrConcat flattening & adjacent constant-string merging

flattenStrArgs : RwState -> List UOpId -> List UOpId
flattenStrArgs _ [] = []
flattenStrArgs st (u :: us) =
  let rest = flattenStrArgs st us
  in case getNodeSt st u of
       Just nd =>
         case (nd.op, nd.arg) of
           (OpConst, ArgConst (CStr "")) => rest
           (OpStrConcat, _)              => nd.src ++ rest
           _                             => u :: rest
       Nothing => u :: rest

mergeAdjStrs : RegionId -> List UOpId -> RwState -> (List UOpId, RwState)
mergeAdjStrs home us st = go us Nothing st
  where
    flush : Maybe (UOpId, String) -> RwState -> (List UOpId, RwState)
    flush Nothing st0 = ([], st0)
    flush (Just (uid, _)) st0 = ([uid], st0)

    go : List UOpId -> Maybe (UOpId, String) -> RwState -> (List UOpId, RwState)
    go [] acc st0 = flush acc st0
    go (u :: rest) acc st0 =
      case getNodeSt st0 u of
        Just nd =>
          case (nd.op, nd.arg) of
            (OpConst, ArgConst (CStr s)) =>
              case acc of
                Nothing => go rest (Just (u, s)) st0
                Just (_, sPrev) =>
                  let sMerged = sPrev ++ s
                      (cid, st1) = allocConstSt home TStr (CStr sMerged) st0
                  in go rest (Just (cid, sMerged)) st1
            _ =>
              let (pre, st1) = flush acc st0
                  (tailRes, st2) = go rest Nothing st1
              in (pre ++ (u :: tailRes), st2)
        Nothing =>
          let (pre, st1) = flush acc st0
              (tailRes, st2) = go rest Nothing st1
          in (pre ++ (u :: tailRes), st2)

-- Constructor eta: `Con(sid, cid, hmask=0, [Field(sid,cid,0,x), ..., Field(sid,cid,k-1,x)]) => x`

checkConEta : RwState -> UOpNode -> Maybe UOpId
checkConEta st nd =
  case nd.arg of
    ArgCon sid cid hmask =>
      if hmask /= 0 || nd.flags /= 0 || contains nd.nodeId st.resetTargets then Nothing
      else case lookupCtorArity st.tenv sid cid of
        Nothing => Nothing
        Just ar =>
          if ar == 0 || length nd.src /= ar then Nothing
          else case matchFields sid cid 0 Nothing nd.src of
                 Nothing   => Nothing
                 Just base =>
                   case getNodeSt st base of
                     Nothing => Nothing
                     Just bnd =>
                       let holedCon = case (bnd.op, bnd.arg) of
                                        (OpCon, ArgCon _ _ bm) => bm /= 0
                                        _                      => False
                       in if bnd.ty == nd.ty && not holedCon then Just base else Nothing
    _ => Nothing
  where
    matchFields : Nat -> Nat -> Nat -> Maybe UOpId -> List UOpId -> Maybe UOpId
    matchFields _ _ _ base [] = base
    matchFields sid cid idx base (f :: fs) =
      case getNodeSt st (resolveSt st f) of
        Just fnd =>
          case (fnd.op, fnd.arg, fnd.src) of
            (OpField, ArgField fsid fcid fidx, [cellRaw]) =>
              let cell = resolveSt st cellRaw
              in if fsid == sid && fcid == cid && fidx == idx
                   then case base of
                          Nothing =>
                            if contains cell st.resetTargets then Nothing
                            else matchFields sid cid (S idx) (Just cell) fs
                          Just b =>
                            if b == cell then matchFields sid cid (S idx) (Just b) fs else Nothing
                   else Nothing
            _ => Nothing
        Nothing => Nothing

-- Constant switch scrutinee key extraction (exact match with `UOp.Eval`)

switchConstKey : RwState -> UOpId -> Maybe Integer
switchConstKey st u =
  case getNodeSt st u of
    Just nd =>
      case (nd.op, nd.arg) of
        (OpConst, ArgConst (CBits w s raw)) => Just (interpBits w s raw)
        (OpConst, ArgConst (CBool b))       => Just (if b then 1 else 0)
        (OpConst, ArgConst (CChar c))       => Just (cast (ord c))
        _ => Nothing
    Nothing => Nothing

lookupSwitchTarget : Integer -> List (Integer, RegionId) -> RegionId -> RegionId
lookupSwitchTarget _ [] defR = defR
lookupSwitchTarget k ((ak, ar) :: rest) defR =
  if k == ak then ar else lookupSwitchTarget k rest defR

-- Re-home nodes & reparent child regions when folding a constant `OpSwitch` arm into `curR`

rehomeArmInto : RegionId -> RegionId -> RwState -> RwState
rehomeArmInto armR curR st =
  let nodes' = map (\n => if n.home == armR then { home := curR } n else n) st.nodeMap
      rgns'  = map (\r => if r.parent == Just armR then { parent := Just curR } r else r) st.rgnMap
  in { nodeMap := nodes', rgnMap := rgns' } st

-- Child region worklist extraction for statement ops

stmtChildRegions : UOpNode -> List (RegionId, Bool)
stmtChildRegions nd =
  case (nd.op, nd.arg) of
    (OpJoin,        ArgRegion r)       => [(r, False)]
    (OpLoop,        ArgRegion r)       => [(r, False)]
    (OpLambda,      ArgLambda _ r)     => [(r, True)]
    (OpMemoDelay,   ArgMemoDelay _ r)  => [(r, True)]
    (OpArrayBuild,  ArgArrayBuild _ r) => [(r, False)]
    (OpRange,       ArgRange _ r)      => [(r, False)]
    (OpReduce,      ArgReduce _ r)     => [(r, False)]
    (OpArrayUpdate, ArgArrayUpdate r)  => [(r, True)]
    _ => []

isBoolNode : RwState -> UOpId -> Bool
isBoolNode st u =
  case getNodeSt st u of
    Just nd => nd.ty == TBool
    Nothing => False

-- Scoped forward region walk (structurally bounded by region count, 100% total)

mutual
  rewriteStmt : Nat -> RegionId -> UOpId -> ScopeStack -> ZoneState -> RwState ->
                (Maybe UOpId, ScopeStack, ZoneState, RwState)
  rewriteStmt rgnFuel curR sid sc z st =
    case getNodeSt st sid of
      Nothing => (Nothing, sc, z, st)
      Just nd =>
        let pFuel = S st.nextId
            (rSrc, sc1, z1, st1) = resolvePureList pFuel sc z nd.src st
            nd1 = { src := rSrc } nd
            st2 = putNodeSt nd1 st1
        in case nd1.op of
             -- Heap-read anchored pure ops: algebraic fold + barrier-safe CSE
             OpField      => rewriteHeapRead curR sid nd1 sc1 z1 st2
             OpTag        => rewriteHeapRead curR sid nd1 sc1 z1 st2
             OpArrayIndex => rewriteHeapRead curR sid nd1 sc1 z1 st2

             -- Miné DBM Zone guard elimination & fact recording
             OpGuard =>
               case (nd1.arg, nd1.src) of
                 (ArgGuard _ _ _, v :: _) =>
                   if checkGuardRedundantWith (getNodeSt st2) (resolveSt st2) nd1 z1
                     then let st3 = bumpGuard (setAliasSt sid v st2)
                          in (Nothing, sc1, z1, st3)
                     else let z2 = recordGuardFacts nd1 z1
                          in (Just sid, sc1, z2, st2)
                 _ => (Just sid, sc1, z1, st2)

             -- String concatenation flattening & constant literal merging
             OpStrConcat =>
               let flat0 = flattenStrArgs st2 nd1.src
                   (flat1, st3) = mergeAdjStrs curR flat0 st2
               in case flat1 of
                    [] =>
                      let (cid, st4) = allocConstSt curR TStr (CStr "") st3
                          st5 = bumpFolded (setAliasSt sid cid st4)
                      in (Nothing, sc1, z1, st5)
                    [single] =>
                      let st4 = bumpFolded (setAliasSt sid single st3)
                      in (Nothing, sc1, z1, st4)
                    _ =>
                      if flat1 == nd1.src
                        then (Just sid, sc1, z1, st3)
                        else let nd2 = { src := flat1 } nd1
                                 st4 = bumpFolded (putNodeSt nd2 st3)
                             in (Just sid, sc1, z1, st4)

             -- Typed BuiltinSym constant folding + pure CSE + memory-barrier eviction (ZERO strings!)
             OpExtCall =>
               case tryFoldExtCallNode st2 nd1 of
                 Just cv =>
                   let (cid, st3) = allocConstSt curR nd1.ty cv st2
                       st4 = bumpFolded (markPureDoneSt cid (markPureDoneSt sid (setAliasSt sid cid st3)))
                       z2  = recordScalarFactsWith (getNodeSt st4) (resolveSt st4) cid z1
                   in (Nothing, sc1, z2, st4)
                 Nothing =>
                   if isPureExtNode nd1 && nd1.flags == 0
                     then case lookupDominatingCse curR sc1 nd1.op nd1.ty nd1.src nd1.arg of
                            Just hit =>
                              if hit == sid
                                then (Just sid, sc1, z1, markPureDoneSt sid st2)
                                else let st3 = bumpCsed (markPureDoneSt sid (setAliasSt sid hit st2))
                                     in (Nothing, sc1, z1, st3)
                            Nothing =>
                              let sc2 = insertCseInLayer curR (MkCseEntry nd1.op nd1.ty nd1.src nd1.arg sid) sc1
                              in (Just sid, sc2, z1, markPureDoneSt sid st2)
                     else let sc2 = if nodeIsMemoryBarrier nd1 then barrierHeapReads sc1 else sc1
                          in (Just sid, sc2, z1, st2)

             -- Constructor eta reduction & ConInfo recording
             OpCon =>
               case checkConEta st2 nd1 of
                 Just base =>
                   let st3 = bumpFolded (setAliasSt sid base st2)
                   in (Nothing, sc1, z1, st3)
                 Nothing =>
                   let sc2 = if contains sid st2.resetTargets
                               then sc1
                               else case nd1.arg of
                                      ArgCon sumId ctorId hmask =>
                                        insertConInLayer curR (MkConInfo sid sumId ctorId hmask nd1.src) sc1
                                      _ => sc1
                   in (Just sid, sc2, z1, st2)

             -- All other statements (including regions & memory barriers)
             _ =>
               let st3 = rewriteStmtChildren rgnFuel (stmtChildRegions nd1) sc1 z1 st2
                   sc2 = if nodeIsMemoryBarrier nd1 then barrierHeapReads sc1 else sc1
                   z2  = recordScalarFactsWith (getNodeSt st3) (resolveSt st3) sid z1
               in (Just sid, sc2, z2, st3)

  rewriteHeapRead : RegionId -> UOpId -> UOpNode -> ScopeStack -> ZoneState -> RwState ->
                    (Maybe UOpId, ScopeStack, ZoneState, RwState)
  rewriteHeapRead curR sid nd sc z st =
    case trySimplifyPureWith (getNodeSt st) (resolveSt st) sc nd of
      SimpAlias targetRaw =>
        let target = resolveSt st targetRaw
            st1 = bumpFolded (markPureDoneSt sid (setAliasSt sid target st))
            z1  = recordScalarFactsWith (getNodeSt st1) (resolveSt st1) target z
        in (Nothing, sc, z1, st1)
      SimpConst ty cv =>
        let (cid, st1) = allocConstSt curR ty cv st
            st2 = bumpFolded (markPureDoneSt cid (markPureDoneSt sid (setAliasSt sid cid st1)))
            z1  = recordScalarFactsWith (getNodeSt st2) (resolveSt st2) cid z
        in (Nothing, sc, z1, st2)
      _ =>
        if nd.flags /= 0
          then let z1 = recordScalarFactsWith (getNodeSt st) (resolveSt st) sid z
               in (Just sid, sc, z1, markPureDoneSt sid st)
          else case lookupDominatingCse curR sc nd.op nd.ty nd.src nd.arg of
                 Just hit =>
                   if hit == sid
                     then let z1 = recordScalarFactsWith (getNodeSt st) (resolveSt st) sid z
                          in (Just sid, sc, z1, markPureDoneSt sid st)
                     else let st1 = bumpCsed (markPureDoneSt sid (setAliasSt sid hit st))
                          in (Nothing, sc, z, st1)
                 Nothing =>
                   let sc1 = insertCseInLayer curR (MkCseEntry nd.op nd.ty nd.src nd.arg sid) sc
                       z1  = recordScalarFactsWith (getNodeSt st) (resolveSt st) sid z
                   in (Just sid, sc1, z1, markPureDoneSt sid st)

  rewriteStmtChildren : Nat -> List (RegionId, Bool) -> ScopeStack -> ZoneState -> RwState -> RwState
  rewriteStmtChildren _ [] _ _ st = st
  rewriteStmtChildren rgnFuel ((childR, isIso) :: rest) sc z st =
    let st1 = if isIso
                then rewriteRegion rgnFuel childR [] emptyZone st
                else rewriteRegion rgnFuel childR (barrierHeapReads sc) z st
    in rewriteStmtChildren rgnFuel rest sc z st1

  rewriteStmtList : Nat -> RegionId -> List UOpId -> ScopeStack -> ZoneState -> RwState ->
                    (List UOpId, ScopeStack, ZoneState, RwState)
  rewriteStmtList _ _ [] sc z st = ([], sc, z, st)
  rewriteStmtList rgnFuel curR (s :: ss) sc z st =
    let (kept, sc1, z1, st1)  = rewriteStmt rgnFuel curR s sc z st
        (rest, sc2, z2, st2)  = rewriteStmtList rgnFuel curR ss sc1 z1 st1
    in case kept of
         Nothing => (rest, sc2, z2, st2)
         Just s1 => (s1 :: rest, sc2, z2, st2)

  rewriteSwitchArms : Nat -> UOpId -> Bool -> List (Integer, RegionId) -> ScopeStack -> ZoneState -> RwState -> RwState
  rewriteSwitchArms _ _ _ [] _ _ st = st
  rewriteSwitchArms rgnFuel scrut scrutIsBool ((key, armR) :: rest) sc z st =
    let z1  = addEqConst scrut key z
        z2  = if scrutIsBool
                then refineBoolWith (S st.nextId) (getNodeSt st) (resolveSt st) scrut (key /= 0) z1
                else z1
        st1 = rewriteRegion rgnFuel armR sc z2 st
    in rewriteSwitchArms rgnFuel scrut scrutIsBool rest sc z st1

  hasZeroArm : List (Integer, RegionId) -> Bool
  hasZeroArm [] = False
  hasZeroArm ((k, _) :: rest) = k == 0 || hasZeroArm rest

  rewriteRegionTail : Nat -> RegionId -> List UOpId -> List UOpId -> UOpId ->
                      ScopeStack -> ZoneState -> RwState -> RwState
  rewriteRegionTail Z curR keptRev _ termId _ _ st =
    case getRgnSt st curR of
      Nothing => st
      Just rn => putRgnSt ({ stmts := reverse keptRev, term := termId } rn) st
  rewriteRegionTail (S rgnFuel) curR keptRev pendingStmts termId sc z st =
    let (newKept, sc1, z1, st1) = rewriteStmtList rgnFuel curR pendingStmts sc z st
        keptRev1 = reverse newKept ++ keptRev
        pFuel = S st1.nextId
    in case getNodeSt st1 termId of
         Nothing => st1
         Just tn =>
           let (rSrc, sc2, z2, st2) = resolvePureList pFuel sc1 z1 tn.src st1
               tn1 = { src := rSrc } tn
               st3 = putNodeSt tn1 st2
           in case (tn1.op, tn1.arg, tn1.src) of
                (OpSwitch, ArgSwitch arms defR, [scrut]) =>
                  case switchConstKey st3 scrut of
                    Just k =>
                      let targetArm = lookupSwitchTarget k arms defR
                      in case getRgnSt st3 targetArm of
                           Nothing => finalizeRegion curR keptRev1 termId st3
                           Just armRn =>
                             if not (null armRn.params)
                               then finalizeRegion curR keptRev1 termId st3
                               else let st4 = bumpSwitch (rehomeArmInto targetArm curR st3)
                                    in rewriteRegionTail rgnFuel curR keptRev1 armRn.stmts armRn.term sc2 z2 st4
                    Nothing =>
                      let st4 = finalizeRegion curR keptRev1 termId st3
                          scrutIsBool = isBoolNode st4 scrut
                          st5 = rewriteSwitchArms rgnFuel scrut scrutIsBool arms sc2 z2 st4
                          zDef0 = if hasZeroArm arms then addNonZero scrut z2 else z2
                          zDef  = if scrutIsBool
                                    then case arms of
                                           [(k, _)] => refineBoolWith (S st5.nextId) (getNodeSt st5) (resolveSt st5) scrut (k == 0) zDef0
                                           _        => zDef0
                                    else zDef0
                      in rewriteRegion rgnFuel defR sc2 zDef st5
                (OpWait, ArgWait resR canR, _) =>
                  let st4 = finalizeRegion curR keptRev1 termId st3
                      scB = barrierHeapReads sc2
                      st5 = rewriteRegion rgnFuel resR scB z2 st4
                  in rewriteRegion rgnFuel canR scB z2 st5
                _ => finalizeRegion curR keptRev1 termId st3
    where
      finalizeRegion : RegionId -> List UOpId -> UOpId -> RwState -> RwState
      finalizeRegion rid kRev tId s =
        case getRgnSt s rid of
          Nothing => s
          Just rn => putRgnSt ({ stmts := reverse kRev, term := tId } rn) s

  rewriteRegion : Nat -> RegionId -> ScopeStack -> ZoneState -> RwState -> RwState
  rewriteRegion Z _ _ _ st = st
  rewriteRegion (S rgnFuel) curR sc z st =
    case getRgnSt st curR of
      Nothing => st
      Just rn =>
        let iso = isIsolatedRgnKind rn.kind
            sc1 = pushScopeLayer curR iso sc
        in rewriteRegionTail (S rgnFuel) curR [] rn.stmts rn.term sc1 z st

-- Final alias substitution & materialization from indexed maps

materializeAliasesFn : RwState -> FnGraph
materializeAliasesFn st =
  let nodes' = map (\nd => { src := map (resolveSt st) nd.src } nd) (values st.nodeMap)
      rgns'  = values st.rgnMap
  in MkFnGraph st.fnName st.fnParams st.fnRetTy st.fnRoot nodes' rgns'

-- Cold-branch constructor sinking: sinks pure `OpCon` (hmask=0, flags=0) to the
-- lowest SwitchArm/Join ancestor dominating all its users (mirrors Rewrite.cpp).

isMemOrHoleOp : Op -> Bool
isMemOrHoleOp OpDup   = True
isMemOrHoleOp OpDrop  = True
isMemOrHoleOp OpReset = True
isMemOrHoleOp OpReuse = True
isMemOrHoleOp OpHole  = True
isMemOrHoleOp _       = False

||| Sink pure `OpCon` statements down into the deepest dominating `RgnSwitchArm`
||| or `RgnJoin` ancestor of all their uses, avoiding allocation on cold paths.
public export
sinkConToUses : FnGraph -> FnGraph
sinkConToUses fg =
  if length fg.regions < 2 || null fg.nodes || any (\nd => isMemOrHoleOp nd.op) fg.nodes
    then fg
    else
      let nodeMap0 = foldl (\m, nd => insert nd.nodeId nd m) (the (SortedMap UOpId UOpNode) empty) fg.nodes
          rgnMap0  = foldl (\m, rn => insert rn.rgnId rn m) (the (SortedMap RegionId RegionNode) empty) fg.regions
      in case lookup fg.root rgnMap0 of
           Nothing => fg
           Just _  =>
             let rFuel    = S (length fg.regions)
                 users    = buildUsers fg.nodes
                 children = buildChildren fg.regions
                 (orderBottomUp, seen, depth) = walkSubtree rFuel children [(fg.root, 0)] [] empty empty
                 (nodeMap1, rgnMap1) = sinkRegions rFuel orderBottomUp seen depth users (nodeMap0, rgnMap0)
             in { nodes := values nodeMap1, regions := values rgnMap1 } fg
  where
    buildUsers : List UOpNode -> SortedMap UOpId (List UOpId)
    buildUsers = foldl (\m, nd => foldl (\m1, s => insertWith (++) s [nd.nodeId] m1) m nd.src) empty

    buildChildren : List RegionNode -> SortedMap RegionId (List RegionId)
    buildChildren = foldl (\m, rn =>
      case rn.parent of
        Nothing => m
        Just p  => insertWith (++) p [rn.rgnId] m) empty

    walkSubtree : Nat -> SortedMap RegionId (List RegionId) ->
                  List (RegionId, Nat) -> List RegionId ->
                  SortedSet RegionId -> SortedMap RegionId Nat ->
                  (List RegionId, SortedSet RegionId, SortedMap RegionId Nat)
    walkSubtree Z _ _ ordRev seen depth = (ordRev, seen, depth)
    walkSubtree _ _ [] ordRev seen depth = (ordRev, seen, depth)
    walkSubtree (S k) children ((r, d) :: stk) ordRev seen depth =
      if contains r seen
        then walkSubtree k children stk ordRev seen depth
        else let seen1  = insert r seen
                 depth1 = insert r d depth
                 kids   = map (\c => (c, S d)) (fromMaybe [] (lookup r children))
             in walkSubtree k children (kids ++ stk) (r :: ordRev) seen1 depth1

    lcaR : Nat -> SortedMap RegionId RegionNode -> SortedMap RegionId Nat ->
           RegionId -> RegionId -> RegionId
    lcaR Z _ _ a _ = a
    lcaR (S k) rMap depth a b =
      if a == b then a
      else
        let da = fromMaybe 0 (lookup a depth)
            db = fromMaybe 0 (lookup b depth)
        in if da > db then
             case lookup a rMap >>= (.parent) of
               Just pa => lcaR k rMap depth pa b
               Nothing => a
           else if db > da then
             case lookup b rMap >>= (.parent) of
               Just pb => lcaR k rMap depth a pb
               Nothing => b
           else
             case (lookup a rMap >>= (.parent), lookup b rMap >>= (.parent)) of
               (Just pa, Just pb) => lcaR k rMap depth pa pb
               _ => a

    computeLca : Nat -> RegionId -> SortedSet RegionId -> SortedMap RegionId Nat ->
                 SortedMap UOpId UOpNode -> SortedMap RegionId RegionNode ->
                 List UOpId -> Maybe RegionId
    computeLca _ _ _ _ _ _ [] = Nothing
    computeLca rFuel r seen depth nMap rMap (u0 :: rest) =
      case lookup u0 nMap of
        Nothing => Nothing
        Just n0 =>
          if not (contains n0.home seen) then Nothing
          else Just (go rest n0.home)
      where
        go : List UOpId -> RegionId -> RegionId
        go [] acc = acc
        go (u :: us) acc =
          if acc == r then r
          else case lookup u nMap of
                 Nothing => r
                 Just nu =>
                   if contains nu.home seen
                     then go us (lcaR rFuel rMap depth acc nu.home)
                     else r

    pathDown : Nat -> SortedMap RegionId RegionNode -> RegionId -> RegionId ->
               List RegionId -> Maybe (List RegionId)
    pathDown Z _ _ _ _ = Nothing
    pathDown (S k) rMap rootR cur acc =
      if cur == rootR then Just acc
      else case lookup cur rMap >>= (.parent) of
             Just p  => pathDown k rMap rootR p (cur :: acc)
             Nothing => Nothing

    pickDest : SortedMap RegionId RegionNode -> RegionId -> List RegionId -> RegionId
    pickDest _ dst [] = dst
    pickDest rMap dst (p :: ps) =
      case lookup p rMap of
        Just rn =>
          if rn.kind == RgnSwitchArm || rn.kind == RgnJoin
            then pickDest rMap p ps
            else dst
        Nothing => dst

    sinkStmtsRev : Nat -> RegionId -> SortedSet RegionId -> SortedMap RegionId Nat ->
                   SortedMap UOpId (List UOpId) -> List UOpId ->
                   (List UOpId, SortedMap UOpId UOpNode, SortedMap RegionId RegionNode) ->
                   (List UOpId, SortedMap UOpId UOpNode, SortedMap RegionId RegionNode)
    sinkStmtsRev _ _ _ _ _ [] acc = acc
    sinkStmtsRev rFuel r seen depth users (cid :: rest) (kept, nMap, rMap) =
      let nextAcc =
            case lookup cid nMap of
              Just cnd =>
                case (cnd.op, cnd.arg) of
                  (OpCon, ArgCon _ _ 0) =>
                    if cnd.flags /= 0 then (cid :: kept, nMap, rMap)
                    else case lookup cid users of
                      Nothing => (cid :: kept, nMap, rMap)
                      Just us =>
                        case computeLca rFuel r seen depth nMap rMap us of
                          Nothing => (cid :: kept, nMap, rMap)
                          Just lca =>
                            if lca == r then (cid :: kept, nMap, rMap)
                            else case pathDown rFuel rMap r lca [] of
                              Nothing => (cid :: kept, nMap, rMap)
                              Just path =>
                                let dst = pickDest rMap r path
                                in if dst == r then (cid :: kept, nMap, rMap)
                                   else case lookup dst rMap of
                                     Nothing => (cid :: kept, nMap, rMap)
                                     Just drn =>
                                       let nMap1 = insert cid ({ home := dst } cnd) nMap
                                           rMap1 = insert dst ({ stmts := cid :: drn.stmts } drn) rMap
                                       in (kept, nMap1, rMap1)
                  _ => (cid :: kept, nMap, rMap)
              Nothing => (cid :: kept, nMap, rMap)
      in sinkStmtsRev rFuel r seen depth users rest nextAcc

    sinkRegions : Nat -> List RegionId -> SortedSet RegionId -> SortedMap RegionId Nat ->
                  SortedMap UOpId (List UOpId) ->
                  (SortedMap UOpId UOpNode, SortedMap RegionId RegionNode) ->
                  (SortedMap UOpId UOpNode, SortedMap RegionId RegionNode)
    sinkRegions _ [] _ _ _ st = st
    sinkRegions rFuel (r :: rs) seen depth users (nMap, rMap) =
      case lookup r rMap of
        Nothing => sinkRegions rFuel rs seen depth users (nMap, rMap)
        Just rn =>
          let (kept, nMap1, rMap1) = sinkStmtsRev rFuel r seen depth users (reverse rn.stmts) ([], nMap, rMap)
              rMap2 = case lookup r rMap1 of
                        Just rnNow => insert r ({ stmts := kept } rnNow) rMap1
                        Nothing    => rMap1
          in sinkRegions rFuel rs seen depth users (nMap1, rMap2)

-- Public entry points

public export
rewriteFnWithEffects : TypeEnv -> (String -> Effects) -> (String -> Bool) -> FnGraph ->
                       (FnGraph, RewriteStats)
rewriteFnWithEffects tenv fnEff fnWrites fg =
  let st0 = initRwState tenv fg
      rgnFuel = S (S st0.rgnCount)
      st1 = rewriteRegion rgnFuel fg.root [] emptyZone st0
      fg1 = materializeAliasesFn st1
      (fg2, dcedCnt) = dceAndCompactFn tenv fnEff fnWrites fg1
      fg3 = sinkConToUses fg2
      stats' = { dced := st1.stats.dced + dcedCnt } st1.stats
  in (fg3, stats')

public export
rewriteFn : TypeEnv -> FnGraph -> (FnGraph, RewriteStats)
rewriteFn tenv fg =
  let effMap = computeFnEffectsMap tenv [fg]
      wrMap  = computeFnWritesMemMap [fg]
  in rewriteFnWithEffects tenv
       (\nm => fromMaybe pureEff (lookup nm effMap))
       (\nm => fromMaybe True (lookup nm wrMap))
       fg

public export
moduleTypeEnv : UIRModule -> TypeEnv
moduleTypeEnv m = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums) []

public export
rewriteModuleWithStats : UIRModule -> (UIRModule, RewriteStats)
rewriteModuleWithStats m =
  let tenv   = moduleTypeEnv m
      effMap = computeFnEffectsMap tenv m.fns
      wrMap  = computeFnWritesMemMap m.fns
      fnEff  = \nm => fromMaybe pureEff (lookup nm effMap)
      fnWr   = \nm => fromMaybe True (lookup nm wrMap)
      (fns', st) = go tenv fnEff fnWr m.fns
  in ({ fns := fns' } m, st)
  where
    go : TypeEnv -> (String -> Effects) -> (String -> Bool) -> List FnGraph ->
         (List FnGraph, RewriteStats)
    go _ _ _ [] = ([], zeroRewriteStats)
    go tenv fnEff fnWr (fg :: rest) =
      let (fg1, s1)  = rewriteFnWithEffects tenv fnEff fnWr fg
          (rs1, s2)  = go tenv fnEff fnWr rest
      in (fg1 :: rs1, addRewriteStats s1 s2)

public export
rewriteModule : UIRModule -> UIRModule
rewriteModule m = Builtin.fst (rewriteModuleWithStats m)
