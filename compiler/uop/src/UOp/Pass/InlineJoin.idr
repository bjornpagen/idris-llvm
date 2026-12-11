-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Join simplification (uniform-jump switch collapse, single-predecessor join
||| inlining, injective known-constructor join threading, uniform-arg &
||| product-constructor join unboxing) and subgraph/join splicing for
||| `UOp.Pass.Inline` (100% total, zero escape hatches).
module UOp.Pass.InlineJoin

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.InlineUtil
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

splitAtN : Nat -> List a -> (List a, List a)
splitAtN Z xs = ([], xs)
splitAtN _ [] = ([], [])
splitAtN (S k) (x :: xs) =
  let (l, r) = splitAtN k xs in (x :: l, r)

renumberParamSlotsMap : List UOpId -> NatMap Nat
renumberParamSlotsMap params = go 0 params nmEmpty
  where
    go : Nat -> List UOpId -> NatMap Nat -> NatMap Nat
    go _ [] acc = acc
    go idx (pid :: rest) acc = go (S idx) rest (nmInsert pid idx acc)

applyParamSlots : NatMap Nat -> List UOpNode -> List UOpNode
applyParamSlots slotMap nds =
  if nmIsEmpty slotMap then nds
  else map (\nd =>
         case nmLookup nd.nodeId slotMap of
           Nothing => nd
           Just idx =>
             case nd.arg of
               ArgParamSlot _ m => { arg := ArgParamSlot idx m } nd
               _ => nd) nds

applyBatchNodeEdits : Nat -> NatMap UOpId -> NatSet -> NatMap UOpNode ->
                      NatSet -> List UOpNode -> List RegionNode ->
                      (List UOpNode, List RegionNode)
applyBatchNodeEdits nLim subst killed upds erasedStmts nds rgs =
  let hasSub = not (nmIsEmpty subst)
      nds' = map (\nd =>
               if nsMember nd.nodeId killed then
                 MkUOpNode nd.nodeId OpConst 0 TUnit nd.home [] (ArgConst CUnit)
               else case nmLookup nd.nodeId upds of
                      Just rep => rep
                      Nothing =>
                        if hasSub then { src := map (resolveSubstM nLim subst) nd.src } nd
                        else nd) nds
      rgs' = if nsIsEmpty erasedStmts then rgs
             else map (\rn => { stmts := filter (\s => not (nsMember s erasedStmts)) rn.stmts } rn) rgs
  in (nds', rgs')

-- Rule 1: Uniform-jump switch collapse

tryCollapseUniformJumpSwitch : NatMap UOpNode -> NatMap RegionNode ->
                               List RegionId -> FnGraph -> Maybe FnGraph
tryCollapseUniformJumpSwitch _ _ [] _ = Nothing
tryCollapseUniformJumpSwitch nm rm (r :: rs) fg =
  case nmLookup r rm of
    Nothing => tryCollapseUniformJumpSwitch nm rm rs fg
    Just rn =>
      case nmLookup rn.term nm of
        Just sw =>
          case (sw.op, sw.arg) of
            (OpSwitch, ArgSwitch arms defR) =>
              let targets = map Builtin.snd arms ++ [defR]
              in case checkUniform targets Nothing of
                   Just (Just (tgt, args)) =>
                     let jmpNd = MkUOpNode rn.term OpJump 0 TUnit r args (ArgJump tgt)
                     in Just ({ nodes := replaceNode jmpNd fg.nodes } fg)
                   _ => tryCollapseUniformJumpSwitch nm rm rs fg
            _ => tryCollapseUniformJumpSwitch nm rm rs fg
        Nothing => tryCollapseUniformJumpSwitch nm rm rs fg
  where
    checkUniform : List RegionId -> Maybe (RegionId, List UOpId) -> Maybe (Maybe (RegionId, List UOpId))
    checkUniform [] acc = Just acc
    checkUniform (ar :: rest) acc =
      case nmLookup ar rm of
        Nothing => Nothing
        Just arn =>
          if not (null arn.params) || not (null arn.stmts) then Nothing
          else case nmLookup arn.term nm of
                 Nothing => Nothing
                 Just at =>
                   if at.op == OpUnreachable then checkUniform rest acc
                   else case (at.op, at.arg) of
                          (OpJump, ArgJump tgt) =>
                            case acc of
                              Nothing => checkUniform rest (Just (tgt, at.src))
                              Just (t0, a0) =>
                                if t0 == tgt && a0 == at.src then checkUniform rest acc else Nothing
                          _ => Nothing

-- Rule 2: Single-predecessor join inlining

trySinglePredJoin : Nat -> NatMap UOpNode -> NatMap RegionNode ->
                    RegionId -> Nat -> UOpId -> RegionId -> List RegionId ->
                    FnGraph -> Maybe FnGraph
trySinglePredJoin rLim nm rm ownerR si jStmt jr [jmpR] fg =
  if isRgnDescendantOfM rLim rm jmpR jr then Nothing
  else case (nmLookup jr rm, nmLookup jmpR rm, nmLookup ownerR rm) of
         (Just jrn, Just jmprn, Just orn) =>
           case nmLookup jmprn.term nm of
             Just jmpNd =>
               if length jmpNd.src /= length jrn.params then Nothing
               else
                 let (subst, killed0) = buildParamSub jrn.params jmpNd.src nmEmpty nsEmpty
                     killed = nsInsert jStmt (nsInsert jmprn.term killed0)
                     nLim   = S (length fg.nodes)
                     hasSub = not (nmIsEmpty subst)
                     nds'   = map (\nd =>
                                if nsMember nd.nodeId killed then
                                  MkUOpNode nd.nodeId OpConst 0 TUnit (if nd.home == jr then jmpR else nd.home) [] (ArgConst CUnit)
                                else
                                  let h' = if nd.home == jr then jmpR else nd.home
                                      s' = if hasSub then map (resolveSubstM nLim subst) nd.src else nd.src
                                  in { home := h', src := s' } nd) fg.nodes
                     deadJ  = MkRegionNode jr Nothing RgnJoin [] [] 0
                     rgs'   = map (\rn =>
                                if rn.rgnId == jr then deadJ
                                else
                                  let p' = if rn.parent == Just jr then Just jmpR else rn.parent
                                      rn1 = { parent := p' } rn
                                      rn2 = if rn1.rgnId == ownerR then { stmts := removeAt si rn1.stmts } rn1 else rn1
                                      rn3 = if rn2.rgnId == jmpR then { stmts := rn2.stmts ++ jrn.stmts, term := jrn.term } rn2 else rn2
                                  in rn3) fg.regions
                 in Just ({ nodes := nds', regions := rgs' } fg)
             Nothing => Nothing
         _ => Nothing
  where
    buildParamSub : List UOpId -> List UOpId -> NatMap UOpId -> NatSet -> (NatMap UOpId, NatSet)
    buildParamSub [] _ mp ks = (mp, ks)
    buildParamSub _ [] mp ks = (mp, ks)
    buildParamSub (p :: ps) (a :: as) mp ks =
      buildParamSub ps as (nmInsert p a mp) (nsInsert p ks)
trySinglePredJoin _ _ _ _ _ _ _ _ _ = Nothing

-- Rule 3: Injective known-Con join threading (zero code duplication)

record JMatch where
  constructor MkJMatch
  jmpR : RegionId
  armR : RegionId
  sid  : Nat
  cid  : Nat
  flds : List UOpId

tryThreadKnownConJoin : Nat -> NatMap UOpNode -> NatMap RegionNode -> NatSet ->
                        RegionId -> Nat -> UOpId -> RegionId -> List RegionId ->
                        FnGraph -> Maybe FnGraph
tryThreadKnownConJoin rLim nm rm reachSet ownerR si jStmt jr jrs fg =
  if length jrs < 2 then Nothing
  else case nmLookup jr rm of
         Nothing => Nothing
         Just jrn =>
           case jrn.params of
             [p0] =>
               case (nmLookup p0 nm, nmLookup jrn.term nm) of
                 (Just p0Nd, Just sw) =>
                   case (p0Nd.ty, sw.op, sw.arg, sw.src) of
                     (TSum _, OpSwitch, ArgSwitch _ _, [tagId]) =>
                       case nmLookup tagId nm of
                         Just tagNd =>
                           if tagNd.op /= OpTag || tagNd.src /= [p0]
                              || any (/= tagId) jrn.stmts
                              || any (\nd => nd.nodeId /= jrn.term && elem tagId nd.src) fg.nodes
                             then Nothing
                             else do
                               matches <- collectMatches sw jrs nsEmpty
                               let childMap = buildChildRgnMap False fg.regions
                                   ownerMap = buildOwnerMap childMap matches nmEmpty
                               fieldReps <- collectFieldReps tagId p0 ownerMap fg.nodes []
                               let repMap  = nmFromList fieldReps
                                   killSet0 = nsInsert jStmt (nsInsert p0 (nsInsert tagId (nsInsert jrn.term nsEmpty)))
                                   (killSet, eraseSet) = foldl (\(ks, es), (fid, _) => (nsInsert fid ks, nsInsert fid es))
                                                           (killSet0, nsEmpty) fieldReps
                                   reparentMap = foldl (\mp, m => nmInsert m.armR m.jmpR mp) nmEmpty matches
                                   jmpMap      = foldl (\mp, m => nmInsert m.jmpR m mp) nmEmpty matches
                                   deadArms    = foldl (\s, m => nsInsert m.armR s) nsEmpty matches
                                   killedTerms = foldl (\s, m =>
                                                   case nmLookup m.jmpR rm of
                                                     Just r  => nsInsert r.term s
                                                     Nothing => s) killSet matches
                                   nLim = S (length fg.nodes)
                                   hasSub = not (nmIsEmpty repMap)
                                   nds' = map (\nd =>
                                            let h' = fromMaybe nd.home (nmLookup nd.home reparentMap)
                                            in if nsMember nd.nodeId killedTerms then
                                                 MkUOpNode nd.nodeId OpConst 0 TUnit h' [] (ArgConst CUnit)
                                               else
                                                 let s' = if hasSub then map (resolveSubstM nLim repMap) nd.src else nd.src
                                                 in { home := h', src := s' } nd) fg.nodes
                                   deadJ = MkRegionNode jr Nothing RgnJoin [] [] 0
                                   rgs' = map (\rn =>
                                            if rn.rgnId == jr then deadJ
                                            else if nsMember rn.rgnId deadArms then MkRegionNode rn.rgnId Nothing RgnSwitchArm [] [] 0
                                            else
                                              let p'  = map (\p => fromMaybe p (nmLookup p reparentMap)) rn.parent
                                                  rn1 = { parent := p' } rn
                                                  rn2 = if rn1.rgnId == ownerR then { stmts := removeAt si rn1.stmts } rn1 else rn1
                                                  rn3 = case nmLookup rn2.rgnId jmpMap of
                                                          Nothing => rn2
                                                          Just m  =>
                                                            case nmLookup m.armR rm of
                                                              Just arn => { stmts := rn2.stmts ++ arn.stmts, term := arn.term } rn2
                                                              Nothing  => rn2
                                                  st' = if nsIsEmpty eraseSet then rn3.stmts
                                                        else filter (\s => not (nsMember s eraseSet)) rn3.stmts
                                              in { stmts := st' } rn3) fg.regions
                               Just ({ nodes := nds', regions := rgs' } fg)
                         Nothing => Nothing
                     _ => Nothing
                 _ => Nothing
             _ => Nothing
  where
    collectMatches : UOpNode -> List RegionId -> NatSet -> Maybe (List JMatch)
    collectMatches _ [] _ = Just []
    collectMatches sw (jmpR :: rest) usedArms =
      if isRgnDescendantOfM rLim rm jmpR jr then Nothing
      else case nmLookup jmpR rm >>= (\r => nmLookup r.term nm) of
             Just jmpNd =>
               case jmpNd.src of
                 [arg0] =>
                   case findKnownConM rLim nm rm jmpR arg0 of
                     Nothing => Nothing
                     Just (sid, cid, flds) =>
                       let armR = switchArmFor sw (cast cid)
                       in if nsMember armR usedArms then Nothing
                          else case nmLookup armR rm of
                                 Just arn =>
                                   if not (null arn.params) then Nothing
                                   else map (MkJMatch jmpR armR sid cid flds ::)
                                            (collectMatches sw rest (nsInsert armR usedArms))
                                 Nothing => Nothing
                 _ => Nothing
             Nothing => Nothing

    insertSubOwner : JMatch -> List RegionId -> NatMap JMatch -> NatMap JMatch
    insertSubOwner _ [] acc = acc
    insertSubOwner m (r :: rs) acc = insertSubOwner m rs (nmInsert r m acc)

    buildOwnerMap : NatMap (List RegionId) -> List JMatch -> NatMap JMatch -> NatMap JMatch
    buildOwnerMap _ [] acc = acc
    buildOwnerMap cMap (m :: ms) acc =
      let subs = collectSubtreeRegionsM rLim cMap m.armR
      in buildOwnerMap cMap ms (insertSubOwner m subs acc)

    collectFieldReps : UOpId -> UOpId -> NatMap JMatch -> List UOpNode ->
                       List (UOpId, UOpId) -> Maybe (List (UOpId, UOpId))
    collectFieldReps _ _ _ [] acc = Just acc
    collectFieldReps tagId p0 ownerMap (nd :: rest) acc =
      if nd.nodeId == tagId || not (nsMember nd.home reachSet) || not (elem p0 nd.src)
        then collectFieldReps tagId p0 ownerMap rest acc
        else case nmLookup nd.home ownerMap of
               Nothing => Nothing
               Just jm =>
                 case (nd.op, nd.arg, nd.src) of
                   (OpField, ArgField asid acid afi, [_]) =>
                     if asid == jm.sid && acid == jm.cid then
                       case nthList afi jm.flds of
                         Just rep => collectFieldReps tagId p0 ownerMap rest ((nd.nodeId, rep) :: acc)
                         Nothing  => Nothing
                     else Nothing
                   _ => Nothing

-- Rule 4: Uniform-arg & Product-Con join unboxing

tryUnboxJoinParam : Nat -> NatMap UOpNode -> NatMap RegionNode -> NatSet ->
                    RegionId -> List RegionId -> FnGraph -> Maybe FnGraph
tryUnboxJoinParam rLim nm rm reachSet jr jrs fg =
  if length jrs < 2 then Nothing
  else case nmLookup jr rm of
         Nothing => Nothing
         Just jrn => tryParams 0 jrn.params jrn
  where
    allSameArg : Nat -> List RegionId -> Maybe UOpId -> Maybe UOpId
    allSameArg _ [] acc = acc
    allSameArg pk (jmpR :: rest) acc =
      case nmLookup jmpR rm >>= (\r => nmLookup r.term nm) of
        Nothing => Nothing
        Just jn =>
          case nthList pk jn.src of
            Nothing => Nothing
            Just v  =>
              case acc of
                Nothing => allSameArg pk rest (Just v)
                Just v0 => if v0 == v then allSameArg pk rest acc else Nothing

    collectSameCtor : Nat -> List RegionId -> Maybe (Nat, Nat, Nat) ->
                      Maybe (Nat, Nat, Nat, List (List UOpId))
    collectSameCtor _ [] Nothing = Nothing
    collectSameCtor _ [] (Just (s, c, ar)) = Just (s, c, ar, [])
    collectSameCtor pk (jmpR :: rest) acc =
      case nmLookup jmpR rm >>= (\r => nmLookup r.term nm) of
        Nothing => Nothing
        Just jn =>
          case nthList pk jn.src >>= findKnownConM rLim nm rm jmpR of
            Nothing => Nothing
            Just (s, c, fs) =>
              let ar = length fs
              in case acc of
                   Nothing =>
                     do (s', c', ar', restFs) <- collectSameCtor pk rest (Just (s, c, ar))
                        Just (s', c', ar', fs :: restFs)
                   Just (s0, c0, ar0) =>
                     if s == s0 && c == c0 && ar == ar0
                       then do (s', c', ar', restFs) <- collectSameCtor pk rest acc
                               Just (s', c', ar', fs :: restFs)
                       else Nothing

    collectUnpackUses : UOpId -> Nat -> Nat -> Nat -> List UOpNode ->
                        List UOpId -> List UOpId -> Maybe (List UOpId, List UOpId)
    collectUnpackUses _ _ _ _ [] fs ts = Just (fs, ts)
    collectUnpackUses pId cSid cCid arity (nd :: rest) fs ts =
      if not (nsMember nd.home reachSet) || not (elem pId nd.src)
        then collectUnpackUses pId cSid cCid arity rest fs ts
        else case (nd.op, nd.arg, nd.src) of
               (OpField, ArgField s c f, [_]) =>
                 if s == cSid && c == cCid && f < arity
                   then collectUnpackUses pId cSid cCid arity rest (nd.nodeId :: fs) ts
                   else Nothing
               (OpTag, _, [_]) =>
                 collectUnpackUses pId cSid cCid arity rest fs (nd.nodeId :: ts)
               _ => Nothing

    mintParams : Nat -> List UOpId -> List UOpId -> List UOpNode -> (List UOpId, List UOpNode)
    mintParams _ [] idsRev ndsRev = (reverse idsRev, reverse ndsRev)
    mintParams nextId (f0 :: fs) idsRev ndsRev =
      let ty = maybe TUnit (.ty) (nmLookup f0 nm)
          nd = MkUOpNode nextId OpParam 0 ty jr [] (ArgParamSlot 0 Owned)
      in mintParams (S nextId) fs (nextId :: idsRev) (nd :: ndsRev)

    buildJumpRemUpdates : Nat -> List RegionId -> NatMap UOpNode -> NatMap UOpNode
    buildJumpRemUpdates _ [] acc = acc
    buildJumpRemUpdates pk (jmpR :: rs) acc =
      let acc1 = case nmLookup jmpR rm >>= (\r => nmLookup r.term nm) of
                   Just jn => nmInsert jn.nodeId ({ src := removeAt pk jn.src } jn) acc
                   Nothing => acc
      in buildJumpRemUpdates pk rs acc1

    buildJumpSpliceUpdates : Nat -> List RegionId -> List (List UOpId) -> NatMap UOpNode -> NatMap UOpNode
    buildJumpSpliceUpdates _ [] _ acc = acc
    buildJumpSpliceUpdates _ _ [] acc = acc
    buildJumpSpliceUpdates pk (jmpR :: rs) (flds :: fss) acc =
      let acc1 = case nmLookup jmpR rm >>= (\r => nmLookup r.term nm) of
                   Just jn => nmInsert jn.nodeId ({ src := spliceReplace pk flds jn.src } jn) acc
                   Nothing => acc
      in buildJumpSpliceUpdates pk rs fss acc1

    tryParams : Nat -> List UOpId -> RegionNode -> Maybe FnGraph
    tryParams _ [] _ = Nothing
    tryParams pk (pId :: rest) jrn =
      -- 4a: uniform dominating argument across all jumps
      case allSameArg pk jrs Nothing of
        Just sameV =>
          case nmLookup sameV nm of
            Just svNd =>
              if isRgnDescendantOfM rLim rm jr svNd.home then
                let newPs   = removeAt pk jrn.params
                    slotMap = renumberParamSlotsMap newPs
                    jmpUpds = buildJumpRemUpdates pk jrs nmEmpty
                    subst   = nmInsert pId sameV nmEmpty
                    killed  = nsInsert pId nsEmpty
                    nLim    = S (length fg.nodes)
                    (nds1, rgs1) = applyBatchNodeEdits nLim subst killed jmpUpds nsEmpty fg.nodes fg.regions
                    nds2    = applyParamSlots slotMap nds1
                    rgs2    = replaceRegion ({ params := newPs } jrn) rgs1
                in Just ({ nodes := nds2, regions := rgs2 } fg)
              else tryUnbox4b pk pId rest jrn
            Nothing => tryUnbox4b pk pId rest jrn
        Nothing => tryUnbox4b pk pId rest jrn
      where
        tryUnbox4b : Nat -> UOpId -> List UOpId -> RegionNode -> Maybe FnGraph
        tryUnbox4b pk' pId' rest' jrn' =
          case nmLookup pId' nm of
            Nothing => tryParams (S pk') rest' jrn'
            Just pNd =>
              case pNd.ty of
                TSum _ =>
                  case collectSameCtor pk' jrs Nothing of
                    Nothing => tryParams (S pk') rest' jrn'
                    Just (cSid, cCid, arity, jFlds) =>
                      if arity == 0 || arity > 4 || length jrn'.params + arity > 9
                        then tryParams (S pk') rest' jrn'
                        else case collectUnpackUses pId' cSid cCid arity fg.nodes [] [] of
                               Nothing => tryParams (S pk') rest' jrn'
                               Just (fieldNodes, tagNodes) =>
                                 if null fieldNodes && null tagNodes
                                   then tryParams (S pk') rest' jrn'
                                   else case jFlds of
                                          (flds0 :: _) =>
                                            let baseId = length fg.nodes
                                                (newPs, mintedNds) = mintParams baseId flds0 [] []
                                                (subst, killed0, erased0) =
                                                  foldl (\(sb, ks, es), fid =>
                                                    case nmLookup fid nm of
                                                      Just fnd =>
                                                        case fnd.arg of
                                                          ArgField _ _ fi =>
                                                            case nthList fi newPs of
                                                              Just rep => (nmInsert fid rep sb, nsInsert fid ks, nsInsert fid es)
                                                              Nothing  => (sb, ks, es)
                                                          _ => (sb, ks, es)
                                                      Nothing => (sb, ks, es))
                                                    (nmEmpty, nsInsert pId' nsEmpty, nsEmpty) fieldNodes
                                                (tagUpds, erased1) =
                                                  foldl (\(us, es), tid =>
                                                    case nmLookup tid nm of
                                                      Just tnd =>
                                                        let cNd = MkUOpNode tid OpConst 0 (TInt W32 Unsigned) tnd.home []
                                                                    (ArgConst (CBits W32 Unsigned (cast cCid)))
                                                        in (nmInsert tid cNd us, nsInsert tid es)
                                                      Nothing => (us, es))
                                                    (nmEmpty, erased0) tagNodes
                                                allUpds = buildJumpSpliceUpdates pk' jrs jFlds tagUpds
                                                allPs   = spliceReplace pk' newPs jrn'.params
                                                slotMap = renumberParamSlotsMap allPs
                                                nLim    = S (baseId + length mintedNds)
                                                (nds1, rgs1) = applyBatchNodeEdits nLim subst killed0 allUpds erased1 (fg.nodes ++ mintedNds) fg.regions
                                                nds2    = applyParamSlots slotMap nds1
                                                rgs2    = map (\r => if r.rgnId == jr then { params := allPs } r else r) rgs1
                                            in Just ({ nodes := nds2, regions := rgs2 } fg)
                                          [] => tryParams (S pk') rest' jrn'
                _ => tryParams (S pk') rest' jrn'

||| Simplify joins to fixpoint: (1) uniform-jump switch collapse,
||| (2) single-predecessor join inlining, (3) injective known-constructor join
||| threading, and (4) uniform-arg & product-constructor join unboxing.
public export
simplifyJoins : FnGraph -> (FnGraph, Nat)
simplifyJoins fg0 =
  if any (\nd => nd.op == OpDup || nd.op == OpDrop || nd.op == OpReset
                 || nd.op == OpReuse || nd.op == OpHole) fg0.nodes
    then (fg0, 0)
    else if not (any (\nd => nd.op == OpJump || nd.op == OpJoin) fg0.nodes)
      then (fg0, 0)
      else go (S (length fg0.regions + length fg0.nodes)) fg0 0
  where
    buildJumpsToMap : NatMap UOpNode -> NatMap RegionNode -> List RegionId -> NatMap (List RegionId)
    buildJumpsToMap nm rm rq = step (reverse rq) nmEmpty
      where
        step : List RegionId -> NatMap (List RegionId) -> NatMap (List RegionId)
        step [] acc = acc
        step (r :: rs) acc =
          let acc1 = case nmLookup r rm >>= (\rn => nmLookup rn.term nm) of
                       Just tn => case (tn.op, tn.arg) of
                                    (OpJump, ArgJump j) => nmCons j r acc
                                    _ => acc
                       Nothing => acc
          in step rs acc1

    tryJoinsInStmts : Nat -> NatMap UOpNode -> NatMap RegionNode -> NatSet ->
                      NatMap (List RegionId) -> RegionId -> Nat -> List UOpId ->
                      FnGraph -> Maybe FnGraph
    tryJoinsInStmts _ _ _ _ _ _ _ [] _ = Nothing
    tryJoinsInStmts rLim nm rm reachSet jMap ownerR si (jStmt :: rest) g =
      case nmLookup jStmt nm of
        Just jnd =>
          case (jnd.op, jnd.arg) of
            (OpJoin, ArgRegion jr) =>
              let jrs = fromMaybe [] (nmLookup jr jMap)
              in case trySinglePredJoin rLim nm rm ownerR si jStmt jr jrs g of
                   Just g1 => Just g1
                   Nothing =>
                     case tryThreadKnownConJoin rLim nm rm reachSet ownerR si jStmt jr jrs g of
                       Just g2 => Just g2
                       Nothing =>
                         case tryUnboxJoinParam rLim nm rm reachSet jr jrs g of
                           Just g3 => Just g3
                           Nothing => tryJoinsInStmts rLim nm rm reachSet jMap ownerR (S si) rest g
            _ => tryJoinsInStmts rLim nm rm reachSet jMap ownerR (S si) rest g
        Nothing => tryJoinsInStmts rLim nm rm reachSet jMap ownerR (S si) rest g

    tryJoinsAcrossRgns : Nat -> NatMap UOpNode -> NatMap RegionNode -> NatSet ->
                         NatMap (List RegionId) -> List RegionId -> FnGraph -> Maybe FnGraph
    tryJoinsAcrossRgns _ _ _ _ _ [] _ = Nothing
    tryJoinsAcrossRgns rLim nm rm reachSet jMap (ownerR :: rest) g =
      case nmLookup ownerR rm of
        Nothing => tryJoinsAcrossRgns rLim nm rm reachSet jMap rest g
        Just rn =>
          case tryJoinsInStmts rLim nm rm reachSet jMap ownerR 0 rn.stmts g of
            Just g1 => Just g1
            Nothing => tryJoinsAcrossRgns rLim nm rm reachSet jMap rest g

    go : Nat -> FnGraph -> Nat -> (FnGraph, Nat)
    go Z g cnt = (g, cnt)
    go (S fuel) g cnt =
      let nm       = buildNodeMap g
          rm       = buildRgnMap g
          rLim     = S (length g.regions)
          rq       = collectReachableRegionsM rLim nm rm g.root
      in case tryCollapseUniformJumpSwitch nm rm rq g of
           Just g1 => go fuel g1 (S cnt)
           Nothing =>
             let reachSet = nsFromList rq
                 jMap     = buildJumpsToMap nm rm rq
             in case tryJoinsAcrossRgns rLim nm rm reachSet jMap rq g of
                  Just g2 => go fuel g2 (S cnt)
                  Nothing => (g, cnt)

-- Peeling check & subgraph/join splicing

collectNodesInRgns : List RegionId -> NatMap (List UOpNode) -> List UOpNode
collectNodesInRgns rs byRgn = go rs []
  where
    appendRev : List UOpNode -> List UOpNode -> List UOpNode
    appendRev [] acc = acc
    appendRev (x :: xs) acc = appendRev xs (x :: acc)

    go : List RegionId -> List UOpNode -> List UOpNode
    go [] acc = reverse acc
    go (r :: rest) acc = go rest (appendRev (fromMaybe [] (nmLookup r byRgn)) acc)

public export
canPeelArm : FnGraph -> RegionId -> Nat -> Nat -> Nat -> List UOpId -> Bool -> Bool ->
             Maybe (List (UOpId, UOpId))
canPeelArm callee armR swParamIdx sid cid fields isCall forbidP0Use =
  let rm = buildRgnMap callee
  in case (nmLookup armR rm, nmLookup callee.root rm) of
       (Just _, Just cRoot) =>
         let rLim    = S (length callee.regions)
             cMap    = buildChildRgnMap False callee.regions
             subRgns = collectSubtreeRegionsM rLim cMap armR
             maxRgns : Nat
             maxRgns = if isCall then 8 else 12
             maxNodes : Nat
             maxNodes = if isCall then 40 else 48
         in if length subRgns > maxRgns then Nothing
            else case nthList swParamIdx cRoot.params of
                   Nothing => Nothing
                   Just p0 =>
                     let nm = buildNodeMap callee
                         exitOk = not isCall || any (\sr =>
                               case nmLookup sr rm >>= (\r => nmLookup r.term nm) of
                                 Just tn => (tn.op == OpReturn && length tn.src == 1)
                                            || (tn.op == OpTailCall && isCallNode tn)
                                 Nothing => False) subRgns
                     in if not exitOk then Nothing
                        else
                          let subSet   = nsFromList subRgns
                              rootPSet = nsFromList cRoot.params
                              byRgn    = buildNodesByRgnMap callee.nodes
                              subNodes = collectNodesInRgns subRgns byRgn
                          in checkNodes nm subSet rootPSet p0 maxNodes 0 [] subNodes
       _ => Nothing
  where
    srcAllowed : NatMap UOpNode -> NatSet -> NatSet -> UOpId -> UOpId -> Bool
    srcAllowed nm subSet rootPSet p0 s =
      if forbidP0Use && s == p0 then False
      else case nmLookup s nm of
             Nothing => False
             Just sn =>
               nsMember sn.home subSet || nsMember s rootPSet || (sn.home == callee.root && sn.op == OpConst)

    checkNodes : NatMap UOpNode -> NatSet -> NatSet -> UOpId -> Nat -> Nat ->
                 List (UOpId, UOpId) -> List UOpNode -> Maybe (List (UOpId, UOpId))
    checkNodes _ _ _ _ _ _ acc [] = Just acc
    checkNodes nm subSet rootPSet p0 maxN cnt acc (nd :: rest) =
      let cnt1 = S cnt
      in if cnt1 > maxN || isBlockOp nd.op || isNoClauseCrash nd then Nothing
         else case (nd.op, nd.arg, nd.src) of
                (OpField, ArgField asid acid afi, [src0]) =>
                  if src0 == p0 && asid == sid && acid == cid then
                    case nthList afi fields of
                      Just fv => checkNodes nm subSet rootPSet p0 maxN cnt1 ((nd.nodeId, fv) :: acc) rest
                      Nothing => Nothing
                  else if all (srcAllowed nm subSet rootPSet p0) nd.src
                    then checkNodes nm subSet rootPSet p0 maxN cnt1 acc rest
                    else Nothing
                _ =>
                  if all (srcAllowed nm subSet rootPSet p0) nd.src
                    then checkNodes nm subSet rootPSet p0 maxN cnt1 acc rest
                    else Nothing

||| Splice `callee`'s region subtree rooted at `entryR` into `caller` at `curR`.
||| When `isCall == True`, replaces statement at `stmtPos` and rewrites all uses
||| of the call node to the spliced return value. When `isCall == False`, splices
||| into the terminator of `curR` (optionally killing the previous terminator).
public export
spliceSubgraph : FnGraph -> FnGraph -> RegionId -> RegionId -> List UOpId ->
                 List (UOpId, UOpId) -> Bool -> Nat -> Bool -> FnGraph
spliceSubgraph caller callee curR entryR args fieldSubst isCall stmtPos killOldTerm =
  let cRM = buildRgnMap callee
      callerRM = buildRgnMap caller
  in case (nmLookup callee.root cRM, nmLookup entryR cRM, nmLookup curR callerRM) of
       (Just cRoot, Just cEntry, Just callerR) =>
         let cNM       = buildNodeMap callee
             cChildren = buildChildRgnMap False callee.regions
             subRgns   = collectSubtreeRegionsM (S (length callee.regions)) cChildren entryR
             childRgns = filter (/= entryR) subRgns
             rgnBase   = length caller.regions
             (rMap, addedRgnsRev) = allocChildRgns cRM rgnBase childRgns (nmInsert entryR curR nmEmpty) []
             addedRgns = reverse addedRgnsRev
             mapR = \r : RegionId => fromMaybe r (nmLookup r rMap)
             fSubstMap = nmFromList fieldSubst
             nMap0 = foldl (\mp, (k, v) => nmInsert k v mp) fSubstMap (zip cRoot.params args)
             cByRgn = buildNodesByRgnMap callee.nodes
             subNodeList = collectNodesInRgns subRgns cByRgn
             cloneCSet =
               if entryR == callee.root then nsEmpty
               else collectCloneConsts cNM nMap0 subNodeList nsEmpty
             cloneConstNodes =
               if nsIsEmpty cloneCSet then []
               else mapMaybe (\u => nmLookup u cNM) (map Builtin.fst (nmToList cloneCSet))
             candNodes = cloneConstNodes ++ subNodeList
             entryTermId = cEntry.term
             callId      = fromMaybe 0 (nthList stmtPos callerR.stmts)
             dropRet     = isCall && maybe False (\tn => tn.op == OpReturn && length tn.src == 1) (nmLookup entryTermId cNM)
             callTy      = if isCall then maybe TUnit (.ty) (lookupNode callId caller.nodes) else TUnit
             nodeBase    = length caller.nodes
             (nMap, addedRawRev) = allocNodes nodeBase candNodes nMap0 rMap cloneCSet entryTermId dropRet callTy []
             mapN = \u : UOpId => fromMaybe u (nmLookup u nMap)
             addedNodes = map (\nd => { src := map mapN nd.src } nd) (reverse addedRawRev)
             hasFSubst  = not (nmIsEmpty fSubstMap)
             fixedRgns  = map (\rn =>
               let st0 = if hasFSubst then filter (\s => isNothing (nmLookup s fSubstMap)) rn.stmts else rn.stmts
               in MkRegionNode rn.rgnId (map mapR rn.parent) rn.kind (map mapN rn.params) (map mapN st0) (mapN rn.term)) addedRgns
             estRaw = if hasFSubst then filter (\s => isNothing (nmLookup s fSubstMap)) cEntry.stmts else cEntry.stmts
             est0   = map mapN estRaw
         in if not isCall then
              let oldTerm = callerR.term
                  callerNodes1 =
                    if killOldTerm then
                      map (\nd => if nd.nodeId == oldTerm
                                    then MkUOpNode oldTerm OpConst 0 TUnit curR [] (ArgConst CUnit)
                                    else nd) caller.nodes
                    else caller.nodes
                  rgs' = map (\rn => if rn.rgnId == curR
                                       then { stmts := rn.stmts ++ est0, term := mapN entryTermId } rn
                                       else rn) caller.regions ++ fixedRgns
              in { nodes := callerNodes1 ++ addedNodes, regions := rgs' } caller
            else
              let mappedRet =
                    if dropRet then
                      case nmLookup entryTermId cNM of
                        Just tn => case tn.src of
                                     (v :: _) => mapN v
                                     []       => mapN entryTermId
                        Nothing => mapN entryTermId
                    else mapN entryTermId
                  est = if dropRet then est0 else est0 ++ [mappedRet]
                  rewriteNode = \nd : UOpNode =>
                    if nd.nodeId == callId then
                      MkUOpNode callId OpConst 0 TUnit curR [] (ArgConst CUnit)
                    else
                      { src := map (\s => if s == callId then mappedRet else s) nd.src } nd
                  nds' = map rewriteNode caller.nodes ++ map rewriteNode addedNodes
                  rgs' = map (\rn => if rn.rgnId == curR
                                       then { stmts := spliceReplace stmtPos est rn.stmts } rn
                                       else rn) caller.regions ++ fixedRgns
              in { nodes := nds', regions := rgs' } caller
       _ => caller
  where
    collectCloneConsts : NatMap UOpNode -> NatMap UOpId -> List UOpNode -> NatSet -> NatSet
    collectCloneConsts _ _ [] acc = acc
    collectCloneConsts cNM nMap0 (nd :: rest) acc =
      if isJust (nmLookup nd.nodeId nMap0)
        then collectCloneConsts cNM nMap0 rest acc
        else
          let acc1 = foldl (\a, s =>
                       if isNothing (nmLookup s nMap0)
                          && maybe False (\sn => sn.home == callee.root && sn.op == OpConst) (nmLookup s cNM)
                         then nsInsert s a else a) acc nd.src
          in collectCloneConsts cNM nMap0 rest acc1

    allocChildRgns : NatMap RegionNode -> Nat -> List RegionId ->
                     NatMap RegionId -> List RegionNode ->
                     (NatMap RegionId, List RegionNode)
    allocChildRgns _ _ [] mp acc = (mp, acc)
    allocChildRgns cRM nextR (cr :: rest) mp acc =
      case nmLookup cr cRM of
        Nothing => allocChildRgns cRM nextR rest mp acc
        Just rn =>
          allocChildRgns cRM (S nextR) rest (nmInsert cr nextR mp) (({ rgnId := nextR } rn) :: acc)

    allocNodes : Nat -> List UOpNode -> NatMap UOpId -> NatMap RegionId ->
                 NatSet -> UOpId -> Bool -> Ty -> List UOpNode ->
                 (NatMap UOpId, List UOpNode)
    allocNodes _ [] mp _ _ _ _ _ acc = (mp, acc)
    allocNodes nextN (cn :: rest) mp rMap cloneC entryTermId dropRet callTy acc =
      if isJust (nmLookup cn.nodeId mp) || (dropRet && cn.nodeId == entryTermId)
        then allocNodes nextN rest mp rMap cloneC entryTermId dropRet callTy acc
        else
          let isCloneC = nsMember cn.nodeId cloneC
              mapR     = \r => fromMaybe r (nmLookup r rMap)
              newHome  = if isCloneC then curR else mapR cn.home
              newArg   = remapArgPayload mapR cn.arg
              (newOp, newTy, newFl) =
                if isCall && cn.nodeId == entryTermId && cn.op == OpTailCall
                  then (OpCall, callTy, cn.flags .&. complement nfMustTailBit)
                  else (cn.op, cn.ty, cn.flags)
              cp = MkUOpNode nextN newOp newFl newTy newHome cn.src newArg
          in allocNodes (S nextN) rest (nmInsert cn.nodeId nextN mp) rMap cloneC entryTermId dropRet callTy (cp :: acc)

||| Splice a multi-region non-tail call by moving post-call statements and
||| dependent pure nodes into a fresh `RgnJoin` and rewriting spliced callee
||| `OpReturn` / `OpTailCall` terminators into `OpJump -> joinR`.
public export
spliceCallWithJoin : FnGraph -> FnGraph -> RegionId -> Nat -> List UOpId ->
                     RegionId -> List (UOpId, UOpId) -> FnGraph
spliceCallWithJoin caller callee curR stmtPos args entryR fieldSubst =
  case lookupRegion curR caller.regions of
    Nothing => caller
    Just callerR =>
      case nthList stmtPos callerR.stmts of
        Nothing => caller
        Just callId =>
          let callTy = maybe TUnit (.ty) (lookupNode callId caller.nodes)
              joinR  = length caller.regions
              (beforeSt, afterAll) = splitAtN stmtPos callerR.stmts
              postSt = case afterAll of
                         (_ :: xs) => xs
                         []        => []
              jParam = length caller.nodes
              jParamNd = MkUOpNode jParam OpParam 0 callTy joinR [] (ArgParamSlot 0 Owned)
              jInit  = MkRegionNode joinR (Just curR) RgnJoin [jParam] postSt callerR.term
              nds4   = map (\nd =>
                         if nd.nodeId == callId then
                           MkUOpNode callId OpConst 0 TUnit curR [] (ArgConst CUnit)
                         else
                           { src := map (\s => if s == callId then jParam else s) nd.src } nd) caller.nodes
                       ++ [jParamNd]
              curRNodes = filter (\nd => nd.home == curR) nds4
              moved0 = nsInsert jParam (nsInsert callerR.term (nsFromList postSt))
              moved  = closeMoved (S (length curRNodes)) curRNodes moved0
              childKids = collectChildKids moved curRNodes nsEmpty
              joinNdId = S jParam
              joinNd   = MkUOpNode joinNdId OpJoin 0 TUnit curR [] (ArgRegion joinR)
              nds5   = map (\nd => if nsMember nd.nodeId moved then { home := joinR } nd else nd) nds4
                       ++ [joinNd]
              rgs5   = map (\rn =>
                         if rn.rgnId == curR then { stmts := beforeSt ++ [joinNdId] } rn
                         else if nsMember rn.rgnId childKids && rn.parent == Just curR
                           then { parent := Just joinR } rn
                         else rn) caller.regions ++ [jInit]
              fg7    = { nodes := nds5, regions := rgs5 } caller
              spliceBase = length fg7.nodes
              fg8    = spliceSubgraph fg7 callee curR entryR args fieldSubst False 0 False
              splicedNds = drop spliceBase fg8.nodes
          in rewriteExits spliceBase splicedNds joinR callTy fg8
  where
    anyInSet : NatSet -> List UOpId -> Bool
    anyInSet _ [] = False
    anyInSet s (x :: xs) = nsMember x s || anyInSet s xs

    stepMoved : List UOpNode -> NatSet -> Bool -> (NatSet, Bool)
    stepMoved [] cur ch = (cur, ch)
    stepMoved (nd :: rest) cur ch =
      if not (nsMember nd.nodeId cur) && anyInSet cur nd.src
        then stepMoved rest (nsInsert nd.nodeId cur) True
        else stepMoved rest cur ch

    closeMoved : Nat -> List UOpNode -> NatSet -> NatSet
    closeMoved Z _ cur = cur
    closeMoved (S fuel) rNds cur =
      let (nxt, ch) = stepMoved rNds cur False
      in if ch then closeMoved fuel rNds nxt else cur

    insertListSet : List RegionId -> NatSet -> NatSet
    insertListSet [] s = s
    insertListSet (r :: rs) s = insertListSet rs (nsInsert r s)

    collectChildKids : NatSet -> List UOpNode -> NatSet -> NatSet
    collectChildKids _ [] acc = acc
    collectChildKids mv (nd :: rest) acc =
      if nsMember nd.nodeId mv
        then collectChildKids mv rest (insertListSet (argChildRegions nd.arg) acc)
        else collectChildKids mv rest acc

    rewriteExits : Nat -> List UOpNode -> RegionId -> Ty -> FnGraph -> FnGraph
    rewriteExits _ spliced jR callTy g =
      let (nodeUpds, extraCallsRev, rgnAdds, changed) =
            scanExits spliced (length g.nodes) nmEmpty [] nmEmpty False
      in if not changed then g
         else
           let nds' = map (\nd => fromMaybe nd (nmLookup nd.nodeId nodeUpds)) g.nodes
                      ++ reverse extraCallsRev
               rgs' = if nmIsEmpty rgnAdds then g.regions
                      else map (\rn =>
                             case nmLookup rn.rgnId rgnAdds of
                               Nothing   => rn
                               Just adds => { stmts := rn.stmts ++ reverse adds } rn) g.regions
           in { nodes := nds', regions := rgs' } g
      where
        scanExits : List UOpNode -> Nat -> NatMap UOpNode -> List UOpNode ->
                    NatMap (List UOpId) -> Bool ->
                    (NatMap UOpNode, List UOpNode, NatMap (List UOpId), Bool)
        scanExits [] _ upds callsRev rAdds ch = (upds, callsRev, rAdds, ch)
        scanExits (nd :: rest) nextId upds callsRev rAdds ch =
          if nd.op == OpReturn && length nd.src == 1 then
            let jmp = MkUOpNode nd.nodeId OpJump 0 TUnit nd.home nd.src (ArgJump jR)
            in scanExits rest nextId (nmInsert nd.nodeId jmp upds) callsRev rAdds True
          else if nd.op == OpTailCall && isCallNode nd then
            let cFlags = nd.flags .&. complement nfMustTailBit
                callNd = MkUOpNode nextId OpCall cFlags callTy nd.home nd.src nd.arg
                jmpNd  = MkUOpNode nd.nodeId OpJump 0 TUnit nd.home [nextId] (ArgJump jR)
            in scanExits rest (S nextId) (nmInsert nd.nodeId jmpNd upds)
                 (callNd :: callsRev) (nmCons nd.home nextId rAdds) True
          else scanExits rest nextId upds callsRev rAdds ch
