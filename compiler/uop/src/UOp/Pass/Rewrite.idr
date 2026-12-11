-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure, total, proof-carrying scoped UOp rewrite pass:
|||   - Algebraic & constant simplification (`UOp.Pass.RewritePure`)
|||   - Typed `BuiltinSym` constant folding (zero string comparisons)
|||   - Scoped forward CSE with memory-barrier heap-read eviction
|||   - Miné DBM Zone guard elimination & branch-condition refinement (`UOp.Pass.Zone`)
|||   - Constant `OpSwitch` folding, `OpStrConcat` flattening, constructor eta
|||   - Effect-gated reachability DCE & dense node/region compaction
module UOp.Pass.Rewrite

import Data.Bits
import Data.List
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

-- Small flat helpers (alias table, node/region lookup & update)

lookupAliasMap : UOpId -> List (UOpId, UOpId) -> Maybe UOpId
lookupAliasMap _ [] = Nothing
lookupAliasMap u ((k, v) :: rest) = if u == k then Just v else lookupAliasMap u rest

resolveAliasFuel : Nat -> List (UOpId, UOpId) -> UOpId -> UOpId
resolveAliasFuel Z _ u = u
resolveAliasFuel (S k) als u =
  case lookupAliasMap u als of
    Nothing => u
    Just v  => if v == u then u else resolveAliasFuel k als v

resolveId : List (UOpId, UOpId) -> Nat -> UOpId -> UOpId
resolveId als bound u = resolveAliasFuel bound als u

setAlias : UOpId -> UOpId -> List (UOpId, UOpId) -> List (UOpId, UOpId)
setAlias from to als = if from == to then als else (from, to) :: als

maxNodeId : List UOpNode -> Nat
maxNodeId [] = 0
maxNodeId (n :: ns) = max (S n.nodeId) (maxNodeId ns)

replaceNode : UOpNode -> List UOpNode -> List UOpNode
replaceNode nd [] = [nd]
replaceNode nd (x :: xs) = if x.nodeId == nd.nodeId then nd :: xs else x :: replaceNode nd xs

replaceRegion : RegionNode -> List RegionNode -> List RegionNode
replaceRegion rn [] = [rn]
replaceRegion rn (x :: xs) = if x.rgnId == rn.rgnId then rn :: xs else x :: replaceRegion rn xs

lookupCtorArity : TypeEnv -> Nat -> Nat -> Maybe Nat
lookupCtorArity tenv sid cid =
  case lookupCtorFields tenv sid cid of
    Nothing => Nothing
    Just fs => Just (length fs)

-- Rewriter state threaded structurally through region walks

record RwState where
  constructor MkRwState
  tenv         : TypeEnv
  fg           : FnGraph
  nextId       : UOpId
  aliases      : List (UOpId, UOpId)
  resetTargets : List UOpId
  pureDone     : List UOpId
  stats        : RewriteStats

initRwState : TypeEnv -> FnGraph -> RwState
initRwState tenv fg =
  let rts = collectResetTargets fg.nodes
  in MkRwState tenv fg (maxNodeId fg.nodes) [] rts [] zeroRewriteStats
  where
    collectResetTargets : List UOpNode -> List UOpId
    collectResetTargets [] = []
    collectResetTargets (n :: ns) =
      case (n.op, n.src) of
        (OpReset, x :: _) => x :: collectResetTargets ns
        _                 => collectResetTargets ns

resolveSt : RwState -> UOpId -> UOpId
resolveSt st u = resolveId st.aliases (S st.nextId) u

allocConstSt : RegionId -> Ty -> ConstVal -> RwState -> (UOpId, RwState)
allocConstSt home ty cv st =
  let cid = st.nextId
      nd  = MkUOpNode cid OpConst 0 ty home [] (ArgConst cv)
      fg1 = { nodes := st.fg.nodes ++ [nd] } st.fg
  in (cid, { fg := fg1, nextId := S cid } st)

bumpFolded : RwState -> RwState
bumpFolded st = { stats := { folded := S st.stats.folded } st.stats } st

bumpCsed : RwState -> RwState
bumpCsed st = { stats := { csed := S st.stats.csed } st.stats } st

bumpGuard : RwState -> RwState
bumpGuard st = { stats := { guardsEliminated := S st.stats.guardsEliminated } st.stats } st

bumpSwitch : RwState -> RwState
bumpSwitch st = { stats := { switchesFolded := S st.stats.switchesFolded } st.stats } st

-- Dominance-safe CSE & ConInfo lookup (never leaks across isolated or non-dominating scopes)

lookupDominatingCse : List RegionNode -> RegionId -> ScopeStack ->
                      Op -> Ty -> List UOpId -> ArgPayload -> Maybe UOpId
lookupDominatingCse _ _ [] _ _ _ _ = Nothing
lookupDominatingCse rgns targetHome (l :: ls) o t ss a =
  let okDom = dominates rgns l.rgnId targetHome
      okIso = case lookupRegion targetHome rgns of
                Just trn => not (isIsolatedRgnKind trn.kind) || l.rgnId == targetHome
                Nothing  => False
  in if okDom && okIso
       then case lookupCseList l.cse o t ss a of
              Just hit => Just hit
              Nothing  => if l.isolated then Nothing else lookupDominatingCse rgns targetHome ls o t ss a
       else if l.isolated then Nothing else lookupDominatingCse rgns targetHome ls o t ss a

insertCseInLayer : RegionId -> CseEntry -> ScopeStack -> ScopeStack
insertCseInLayer _ _ [] = []
insertCseInLayer targetR e (l :: ls) =
  if l.rgnId == targetR
    then MkScopeLayer l.rgnId l.isolated (e :: l.cse) l.cons :: ls
    else if l.isolated
           then l :: ls
           else l :: insertCseInLayer targetR e ls

insertConInLayer : RegionId -> ConInfo -> ScopeStack -> ScopeStack
insertConInLayer _ _ [] = []
insertConInLayer targetR ci (l :: ls) =
  if l.rgnId == targetR
    then MkScopeLayer l.rgnId l.isolated l.cse (ci :: l.cons) :: ls
    else if l.isolated
           then l :: ls
           else l :: insertConInLayer targetR ci ls

-- Filter scopes to only layers dominating `targetHome` so `trySimplifyPure`
-- never resolves a `ConInfo` from a non-dominating child scope.
dominatingScopesFor : List RegionNode -> RegionId -> ScopeStack -> ScopeStack
dominatingScopesFor _ _ [] = []
dominatingScopesFor rgns targetHome (l :: ls) =
  let okDom = dominates rgns l.rgnId targetHome
      okIso = case lookupRegion targetHome rgns of
                Just trn => not (isIsolatedRgnKind trn.kind) || l.rgnId == targetHome
                Nothing  => False
      rest = if l.isolated then [] else dominatingScopesFor rgns targetHome ls
  in if okDom && okIso then l :: rest else rest

isPureExtNode : UOpNode -> Bool
isPureExtNode nd =
  case (nd.op, nd.arg) of
    (OpExtCall, ArgExtSym sid nm) =>
      case resolveBuiltinSym sid nm of
        Just bs => extCanHashCons (builtinExtSym bs)
        Nothing => False
    _ => False

collectConstVals : FnGraph -> List UOpId -> Maybe (List ConstVal)
collectConstVals _ [] = Just []
collectConstVals fg (u :: us) =
  case lookupNode u fg.nodes of
    Just n =>
      case (n.op, n.arg) of
        (OpConst, ArgConst cv) =>
          case collectConstVals fg us of
            Just rest => Just (cv :: rest)
            Nothing   => Nothing
        _ => Nothing
    Nothing => Nothing

tryFoldExtCallNode : FnGraph -> UOpNode -> Maybe ConstVal
tryFoldExtCallNode fg nd =
  case nd.arg of
    ArgExtSym extId extNm =>
      case resolveBuiltinSym extId extNm of
        Nothing => Nothing
        Just bs =>
          case collectConstVals fg nd.src of
            Nothing  => Nothing
            Just cvs => foldBuiltinExtCall bs cvs
    _ => Nothing

-- Pure DAG topological resolution (bounded by node count, guaranteed total)

mutual
  resolvePureFuel : Nat -> ScopeStack -> ZoneState -> UOpId -> RwState ->
                    (UOpId, ScopeStack, ZoneState, RwState)
  resolvePureFuel Z sc z u st = (resolveSt st u, sc, z, st)
  resolvePureFuel (S fuel) sc z rawU st =
    let u = resolveSt st rawU
    in if elem u st.pureDone then (u, sc, z, st)
       else case lookupNode u st.fg.nodes of
         Nothing => (u, sc, z, st)
         Just nd =>
           if opRole nd.op /= RolePure && not (isPureExtNode nd)
             then (u, sc, z, st)
             else
               let (resolvedSrc, sc1, z1, st1) = resolvePureList fuel sc z nd.src st
                   nd1 = { src := resolvedSrc } nd
                   fg1 = { nodes := replaceNode nd1 st1.fg.nodes } st1.fg
                   st2 = { fg := fg1 } st1
                   domSc = dominatingScopesFor st2.fg.regions nd1.home sc1
                   simp = if isPureExtNode nd1
                            then case tryFoldExtCallNode st2.fg nd1 of
                                   Just cv => SimpConst nd1.ty cv
                                   Nothing => SimpNone
                            else trySimplifyPure st2.fg (resolveSt st2) domSc nd1
               in case simp of
                    SimpAlias targetRaw =>
                      let target = resolveSt st2 targetRaw
                          st3 = bumpFolded ({ aliases := setAlias u target st2.aliases
                                            , pureDone := u :: st2.pureDone } st2)
                      in (target, sc1, z1, st3)
                    SimpConst ty cv =>
                      let (cid, st3) = allocConstSt nd1.home ty cv st2
                          st4 = bumpFolded ({ aliases := setAlias u cid st3.aliases
                                            , pureDone := cid :: u :: st3.pureDone } st3)
                      in (cid, sc1, z1, st4)
                    SimpRewriteNode newOp newSrc newArg =>
                      let (rSrc2, sc2, z2, st3) = resolvePureList fuel sc1 z1 newSrc st2
                          nd2 = { op := newOp, src := rSrc2, arg := newArg } nd1
                          fg2 = { nodes := replaceNode nd2 st3.fg.nodes } st3.fg
                          st4 = bumpFolded ({ fg := fg2, pureDone := u :: st3.pureDone } st3)
                          z3  = recordScalarFacts st4.fg (resolveSt st4) u z2
                          sc3 = insertCseInLayer nd2.home (MkCseEntry nd2.op nd2.ty nd2.src nd2.arg u) sc2
                      in (u, sc3, z3, st4)
                    SimpNone =>
                      case lookupDominatingCse st2.fg.regions nd1.home sc1 nd1.op nd1.ty nd1.src nd1.arg of
                        Just hit =>
                          if hit == u
                            then let z2  = recordScalarFacts st2.fg (resolveSt st2) u z1
                                     st3 = { pureDone := u :: st2.pureDone } st2
                                 in (u, sc1, z2, st3)
                            else let st3 = bumpCsed ({ aliases := setAlias u hit st2.aliases
                                                     , pureDone := u :: st2.pureDone } st2)
                                 in (hit, sc1, z1, st3)
                        Nothing =>
                          let sc2 = insertCseInLayer nd1.home (MkCseEntry nd1.op nd1.ty nd1.src nd1.arg u) sc1
                              z2  = recordScalarFacts st2.fg (resolveSt st2) u z1
                              st3 = { pureDone := u :: st2.pureDone } st2
                          in (u, sc2, z2, st3)

  resolvePureList : Nat -> ScopeStack -> ZoneState -> List UOpId -> RwState ->
                    (List UOpId, ScopeStack, ZoneState, RwState)
  resolvePureList _ sc z [] st = ([], sc, z, st)
  resolvePureList fuel sc z (u :: us) st =
    let (u1, sc1, z1, st1)   = resolvePureFuel fuel sc z u st
        (us1, sc2, z2, st2)  = resolvePureList fuel sc1 z1 us st1
    in (u1 :: us1, sc2, z2, st2)

-- OpStrConcat flattening & adjacent constant-string merging

flattenStrArgs : FnGraph -> List UOpId -> List UOpId
flattenStrArgs _ [] = []
flattenStrArgs fg (u :: us) =
  let rest = flattenStrArgs fg us
  in case lookupNode u fg.nodes of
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
      case lookupNode u st0.fg.nodes of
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
      if hmask /= 0 || nd.flags /= 0 || elem nd.nodeId st.resetTargets then Nothing
      else case lookupCtorArity st.tenv sid cid of
        Nothing => Nothing
        Just ar =>
          if ar == 0 || length nd.src /= ar then Nothing
          else matchFields sid cid 0 Nothing nd.src
    _ => Nothing
  where
    matchFields : Nat -> Nat -> Nat -> Maybe UOpId -> List UOpId -> Maybe UOpId
    matchFields _ _ _ base [] = base
    matchFields sid cid idx base (f :: fs) =
      case lookupNode (resolveSt st f) st.fg.nodes of
        Just fnd =>
          case (fnd.op, fnd.arg, fnd.src) of
            (OpField, ArgField fsid fcid fidx, [cellRaw]) =>
              let cell = resolveSt st cellRaw
              in if fsid == sid && fcid == cid && fidx == idx
                   then case base of
                          Nothing =>
                            if elem cell st.resetTargets then Nothing
                            else matchFields sid cid (S idx) (Just cell) fs
                          Just b =>
                            if b == cell then matchFields sid cid (S idx) (Just b) fs else Nothing
                   else Nothing
            _ => Nothing
        Nothing => Nothing

-- Constant switch scrutinee key extraction (exact match with `UOp.Eval`)

switchConstKey : FnGraph -> UOpId -> Maybe Integer
switchConstKey fg u =
  case lookupNode u fg.nodes of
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

rehomeArmInto : RegionId -> RegionId -> FnGraph -> FnGraph
rehomeArmInto armR curR fg =
  let nodes' = map (\n => if n.home == armR then { home := curR } n else n) fg.nodes
      rgns'  = map (\r => if r.parent == Just armR then { parent := Just curR } r else r) fg.regions
  in { nodes := nodes', regions := rgns' } fg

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

-- Scoped forward region walk (structurally bounded by region count, 100% total)

mutual
  rewriteStmt : Nat -> RegionId -> UOpId -> ScopeStack -> ZoneState -> RwState ->
                (Maybe UOpId, ScopeStack, ZoneState, RwState)
  rewriteStmt rgnFuel curR sid sc z st =
    case lookupNode sid st.fg.nodes of
      Nothing => (Nothing, sc, z, st)
      Just nd =>
        let pFuel = S (length st.fg.nodes)
            (rSrc, sc1, z1, st1) = resolvePureList pFuel sc z nd.src st
            nd1 = { src := rSrc } nd
            fg1 = { nodes := replaceNode nd1 st1.fg.nodes } st1.fg
            st2 = { fg := fg1 } st1
        in case nd1.op of
             -- Heap-read anchored pure ops: algebraic fold + barrier-safe CSE
             OpField => rewriteHeapRead curR sid nd1 sc1 z1 st2
             OpTag   => rewriteHeapRead curR sid nd1 sc1 z1 st2
             OpArrayIndex => rewriteHeapRead curR sid nd1 sc1 z1 st2

             -- Miné DBM Zone guard elimination & fact recording
             OpGuard =>
               case (nd1.arg, nd1.src) of
                 (ArgGuard _ _ _, v :: _) =>
                   if checkGuardRedundant st2.fg (resolveSt st2) nd1 z1
                     then let st3 = bumpGuard ({ aliases := setAlias sid v st2.aliases } st2)
                          in (Nothing, sc1, z1, st3)
                     else let z2 = recordGuardFacts nd1 z1
                          in (Just sid, sc1, z2, st2)
                 _ => (Just sid, sc1, z1, st2)

             -- String concatenation flattening & constant literal merging
             OpStrConcat =>
               let flat0 = flattenStrArgs st2.fg nd1.src
                   (flat1, st3) = mergeAdjStrs curR flat0 st2
               in case flat1 of
                    [] =>
                      let (cid, st4) = allocConstSt curR TStr (CStr "") st3
                          st5 = bumpFolded ({ aliases := setAlias sid cid st4.aliases } st4)
                      in (Nothing, sc1, z1, st5)
                    [single] =>
                      let st4 = bumpFolded ({ aliases := setAlias sid single st3.aliases } st3)
                      in (Nothing, sc1, z1, st4)
                    _ =>
                      if flat1 == nd1.src
                        then (Just sid, sc1, z1, st3)
                        else let nd2 = { src := flat1 } nd1
                                 fg2 = { nodes := replaceNode nd2 st3.fg.nodes } st3.fg
                                 st4 = bumpFolded ({ fg := fg2 } st3)
                             in (Just sid, sc1, z1, st4)

             -- Typed BuiltinSym constant folding + pure CSE + memory-barrier eviction (ZERO strings!)
             OpExtCall =>
               case tryFoldExtCallNode st2.fg nd1 of
                 Just cv =>
                   let (cid, st3) = allocConstSt curR nd1.ty cv st2
                       st4 = bumpFolded ({ aliases := setAlias sid cid st3.aliases
                                         , pureDone := cid :: sid :: st3.pureDone } st3)
                   in (Nothing, sc1, z1, st4)
                 Nothing =>
                   if isPureExtNode nd1
                     then case lookupDominatingCse st2.fg.regions curR sc1 nd1.op nd1.ty nd1.src nd1.arg of
                            Just hit =>
                              if hit == sid
                                then (Just sid, sc1, z1, { pureDone := sid :: st2.pureDone } st2)
                                else let st3 = bumpCsed ({ aliases := setAlias sid hit st2.aliases
                                                         , pureDone := sid :: st2.pureDone } st2)
                                     in (Nothing, sc1, z1, st3)
                            Nothing =>
                              let sc2 = insertCseInLayer curR (MkCseEntry nd1.op nd1.ty nd1.src nd1.arg sid) sc1
                              in (Just sid, sc2, z1, { pureDone := sid :: st2.pureDone } st2)
                     else let sc2 = if nodeIsMemoryBarrier nd1 then barrierHeapReads sc1 else sc1
                          in (Just sid, sc2, z1, st2)

             -- Constructor eta reduction & ConInfo recording
             OpCon =>
               case checkConEta st2 nd1 of
                 Just base =>
                   let st3 = bumpFolded ({ aliases := setAlias sid base st2.aliases } st2)
                   in (Nothing, sc1, z1, st3)
                 Nothing =>
                   let sc2 = case nd1.arg of
                               ArgCon sumId ctorId hmask =>
                                 insertConInLayer curR (MkConInfo sid sumId ctorId hmask nd1.src) sc1
                               _ => sc1
                   in (Just sid, sc2, z1, st2)

             -- All other statements (including regions & memory barriers)
             _ =>
               let st3 = rewriteStmtChildren rgnFuel (stmtChildRegions nd1) sc1 z1 st2
                   sc2 = if nodeIsMemoryBarrier nd1 then barrierHeapReads sc1 else sc1
                   z2  = recordScalarFacts st3.fg (resolveSt st3) sid z1
               in (Just sid, sc2, z2, st3)

  rewriteHeapRead : RegionId -> UOpId -> UOpNode -> ScopeStack -> ZoneState -> RwState ->
                    (Maybe UOpId, ScopeStack, ZoneState, RwState)
  rewriteHeapRead curR sid nd sc z st =
    case trySimplifyPure st.fg (resolveSt st) sc nd of
      SimpAlias targetRaw =>
        let target = resolveSt st targetRaw
            st1 = bumpFolded ({ aliases := setAlias sid target st.aliases
                              , pureDone := sid :: st.pureDone } st)
        in (Nothing, sc, z, st1)
      SimpConst ty cv =>
        let (cid, st1) = allocConstSt curR ty cv st
            st2 = bumpFolded ({ aliases := setAlias sid cid st1.aliases
                              , pureDone := cid :: sid :: st1.pureDone } st1)
        in (Nothing, sc, z, st2)
      _ =>
        case lookupDominatingCse st.fg.regions curR sc nd.op nd.ty nd.src nd.arg of
          Just hit =>
            if hit == sid
              then let z1 = recordScalarFacts st.fg (resolveSt st) sid z
                   in (Just sid, sc, z1, { pureDone := sid :: st.pureDone } st)
              else let st1 = bumpCsed ({ aliases := setAlias sid hit st.aliases
                                       , pureDone := sid :: st.pureDone } st)
                   in (Nothing, sc, z, st1)
          Nothing =>
            let sc1 = insertCseInLayer curR (MkCseEntry nd.op nd.ty nd.src nd.arg sid) sc
                z1  = recordScalarFacts st.fg (resolveSt st) sid z
            in (Just sid, sc1, z1, { pureDone := sid :: st.pureDone } st)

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

  rewriteSwitchArms : Nat -> UOpId -> List (Integer, RegionId) -> ScopeStack -> ZoneState -> RwState -> RwState
  rewriteSwitchArms _ _ [] _ _ st = st
  rewriteSwitchArms rgnFuel scrut ((key, armR) :: rest) sc z st =
    let z1  = addEqConst scrut key z
        z2  = if key == 1 then refineBool st.fg (resolveSt st) scrut True z1
              else if key == 0 then refineBool st.fg (resolveSt st) scrut False z1
              else z1
        st1 = rewriteRegion rgnFuel armR sc z2 st
    in rewriteSwitchArms rgnFuel scrut rest sc z st1

  hasZeroArm : List (Integer, RegionId) -> Bool
  hasZeroArm [] = False
  hasZeroArm ((k, _) :: rest) = k == 0 || hasZeroArm rest

  rewriteRegionTail : Nat -> RegionId -> List UOpId -> List UOpId -> UOpId ->
                      ScopeStack -> ZoneState -> RwState -> RwState
  rewriteRegionTail Z curR keptRev _ termId _ _ st =
    case lookupRegion curR st.fg.regions of
      Nothing => st
      Just rn =>
        let rn1 = { stmts := reverse keptRev, term := termId } rn
        in { fg := { regions := replaceRegion rn1 st.fg.regions } st.fg } st
  rewriteRegionTail (S rgnFuel) curR keptRev pendingStmts termId sc z st =
    let (newKept, sc1, z1, st1) = rewriteStmtList rgnFuel curR pendingStmts sc z st
        keptRev1 = reverse newKept ++ keptRev
        pFuel = S (length st1.fg.nodes)
    in case lookupNode termId st1.fg.nodes of
         Nothing => st1
         Just tn =>
           let (rSrc, sc2, z2, st2) = resolvePureList pFuel sc1 z1 tn.src st1
               tn1 = { src := rSrc } tn
               fg1 = { nodes := replaceNode tn1 st2.fg.nodes } st2.fg
               st3 = { fg := fg1 } st2
           in case (tn1.op, tn1.arg, tn1.src) of
                (OpSwitch, ArgSwitch arms defR, [scrut]) =>
                  case switchConstKey st3.fg scrut of
                    Just k =>
                      let targetArm = lookupSwitchTarget k arms defR
                      in case lookupRegion targetArm st3.fg.regions of
                           Nothing => finalizeRegion curR keptRev1 termId st3
                           Just armRn =>
                             let fg2 = rehomeArmInto targetArm curR st3.fg
                                 st4 = bumpSwitch ({ fg := fg2 } st3)
                             in rewriteRegionTail rgnFuel curR keptRev1 armRn.stmts armRn.term sc2 z2 st4
                    Nothing =>
                      let st4 = finalizeRegion curR keptRev1 termId st3
                          st5 = rewriteSwitchArms rgnFuel scrut arms sc2 z2 st4
                          zDef0 = if hasZeroArm arms then addNonZero scrut z2 else z2
                          zDef  = case arms of
                                    [(1, _)] => refineBool st5.fg (resolveSt st5) scrut False zDef0
                                    [(0, _)] => refineBool st5.fg (resolveSt st5) scrut True zDef0
                                    _        => zDef0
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
        case lookupRegion rid s.fg.regions of
          Nothing => s
          Just rn =>
            let rn1 = { stmts := reverse kRev, term := tId } rn
            in { fg := { regions := replaceRegion rn1 s.fg.regions } s.fg } s

  rewriteRegion : Nat -> RegionId -> ScopeStack -> ZoneState -> RwState -> RwState
  rewriteRegion Z _ _ _ st = st
  rewriteRegion (S rgnFuel) curR sc z st =
    case lookupRegion curR st.fg.regions of
      Nothing => st
      Just rn =>
        let iso = isIsolatedRgnKind rn.kind
            sc1 = MkScopeLayer curR iso [] [] :: sc
        in rewriteRegionTail (S rgnFuel) curR [] rn.stmts rn.term sc1 z st

-- Final alias substitution over every surviving node's `src`

applyAliasesFn : RwState -> FnGraph
applyAliasesFn st =
  let nodes' = map (\nd => { src := map (resolveSt st) nd.src } nd) st.fg.nodes
  in { nodes := nodes' } st.fg

lookupEffPair : String -> List (String, Effects) -> Effects
lookupEffPair _ [] = pureEff
lookupEffPair nm ((k, e) :: rest) = if nm == k then e else lookupEffPair nm rest

-- Public entry points

public export
rewriteFnWithEffects : TypeEnv -> (String -> Effects) -> (String -> Bool) -> FnGraph ->
                       (FnGraph, RewriteStats)
rewriteFnWithEffects tenv fnEff fnWrites fg =
  let st0 = initRwState tenv fg
      rgnFuel = S (S (length fg.regions))
      st1 = rewriteRegion rgnFuel fg.root [] emptyZone st0
      fg1 = applyAliasesFn st1
      (fg2, dcedCnt) = dceAndCompactFn tenv fnEff fnWrites fg1
      stats' = { dced := st1.stats.dced + dcedCnt } st1.stats
  in (fg2, stats')

public export
rewriteFn : TypeEnv -> FnGraph -> (FnGraph, RewriteStats)
rewriteFn tenv fg =
  let effs = computeFnEffects tenv [fg]
      wrs  = computeFnWritesMem [fg]
  in rewriteFnWithEffects tenv (\nm => lookupEffPair nm effs) (\nm => lkpW nm wrs) fg
  where
    lkpW : String -> List (String, Bool) -> Bool
    lkpW _ [] = True
    lkpW nm ((k, v) :: rest) = if nm == k then v else lkpW nm rest

public export
moduleTypeEnv : UIRModule -> TypeEnv
moduleTypeEnv m = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums) []

public export
rewriteModuleWithStats : UIRModule -> (UIRModule, RewriteStats)
rewriteModuleWithStats m =
  let tenv = moduleTypeEnv m
      effs = computeFnEffects tenv m.fns
      wrs  = computeFnWritesMem m.fns
      (fns', st) = go tenv effs wrs m.fns
  in ({ fns := fns' } m, st)
  where
    lkpW : String -> List (String, Bool) -> Bool
    lkpW _ [] = True
    lkpW nm ((k, v) :: rest) = if nm == k then v else lkpW nm rest

    go : TypeEnv -> List (String, Effects) -> List (String, Bool) -> List FnGraph ->
         (List FnGraph, RewriteStats)
    go _ _ _ [] = ([], zeroRewriteStats)
    go tenv effs wrs (fg :: rest) =
      let (fg1, s1)  = rewriteFnWithEffects tenv
                         (\nm => lookupEffPair nm effs)
                         (\nm => lkpW nm wrs)
                         fg
          (rs1, s2)  = go tenv effs wrs rest
      in (fg1 :: rs1, addRewriteStats s1 s2)

public export
rewriteModule : UIRModule -> UIRModule
rewriteModule m = Builtin.fst (rewriteModuleWithStats m)
