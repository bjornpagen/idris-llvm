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
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.InlineUtil

%default total

eraseStmtAll : UOpId -> List RegionNode -> List RegionNode
eraseStmtAll uid = map (\rn => { stmts := filter (/= uid) rn.stmts } rn)

renumberParamSlots : List UOpId -> List UOpNode -> List UOpNode
renumberParamSlots params nodes = go 0 params nodes
  where
    go : Nat -> List UOpId -> List UOpNode -> List UOpNode
    go _ [] nds = nds
    go idx (pid :: rest) nds =
      let nds' = case lookupNode pid nds of
                   Just nd =>
                     case nd.arg of
                       ArgParamSlot _ m => replaceNode ({ arg := ArgParamSlot idx m } nd) nds
                       _ => nds
                   Nothing => nds
      in go (S idx) rest nds'

splitAtN : Nat -> List a -> (List a, List a)
splitAtN Z xs = ([], xs)
splitAtN _ [] = ([], [])
splitAtN (S k) (x :: xs) =
  let (l, r) = splitAtN k xs in (x :: l, r)

-- Rule 1: Uniform-jump switch collapse

tryCollapseUniformJumpSwitch : List RegionId -> FnGraph -> Maybe FnGraph
tryCollapseUniformJumpSwitch [] _ = Nothing
tryCollapseUniformJumpSwitch (r :: rs) fg =
  case lookupRegion r fg.regions of
    Nothing => tryCollapseUniformJumpSwitch rs fg
    Just rn =>
      case lookupNode rn.term fg.nodes of
        Just sw =>
          case (sw.op, sw.arg) of
            (OpSwitch, ArgSwitch arms defR) =>
              let targets = map Builtin.snd arms ++ [defR]
              in case checkUniform targets Nothing of
                   Just (Just (tgt, args)) =>
                     let jmpNd = MkUOpNode rn.term OpJump 0 TUnit r args (ArgJump tgt)
                     in Just ({ nodes := replaceNode jmpNd fg.nodes } fg)
                   _ => tryCollapseUniformJumpSwitch rs fg
            _ => tryCollapseUniformJumpSwitch rs fg
        Nothing => tryCollapseUniformJumpSwitch rs fg
  where
    checkUniform : List RegionId -> Maybe (RegionId, List UOpId) -> Maybe (Maybe (RegionId, List UOpId))
    checkUniform [] acc = Just acc
    checkUniform (ar :: rest) acc =
      case lookupRegion ar fg.regions of
        Nothing => Nothing
        Just arn =>
          if not (null arn.params) || not (null arn.stmts) then Nothing
          else case lookupNode arn.term fg.nodes of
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

trySinglePredJoin : RegionId -> Nat -> UOpId -> RegionId -> List RegionId -> FnGraph -> Maybe FnGraph
trySinglePredJoin ownerR si jStmt jr [jmpR] fg =
  if isRgnDescendantOf fg jmpR jr then Nothing
  else case (lookupRegion jr fg.regions, lookupRegion jmpR fg.regions, lookupRegion ownerR fg.regions) of
         (Just jrn, Just jmprn, Just orn) =>
           case lookupNode jmprn.term fg.nodes of
             Just jmpNd =>
               if length jmpNd.src /= length jrn.params then Nothing
               else
                 let fg1   = subParams jrn.params jmpNd.src fg
                     fg2   = reparentRegion jr jmpR fg1
                     jmprn' = case lookupRegion jmpR fg2.regions of
                                Just x  => { stmts := x.stmts ++ jrn.stmts, term := jrn.term } x
                                Nothing => jmprn
                     fg3   = { regions := replaceRegion jmprn' fg2.regions } fg2
                     fg4   = killNode jmprn.term jmpR fg3
                     orn'  = case lookupRegion ownerR fg4.regions of
                               Just x  => { stmts := removeAt si x.stmts } x
                               Nothing => orn
                     deadJ = MkRegionNode jr Nothing RgnJoin [] [] 0
                     fg5   = { regions := replaceRegion deadJ (replaceRegion orn' fg4.regions) } fg4
                 in Just (killNode jStmt ownerR fg5)
             Nothing => Nothing
         _ => Nothing
  where
    subParams : List UOpId -> List UOpId -> FnGraph -> FnGraph
    subParams [] _ g = g
    subParams _ [] g = g
    subParams (p :: ps) (a :: as) g = subParams ps as (killNode p jr (replaceAllUses p a g))
trySinglePredJoin _ _ _ _ _ _ = Nothing

-- Rule 3: Injective known-Con join threading (zero code duplication)

record JMatch where
  constructor MkJMatch
  jmpR : RegionId
  armR : RegionId
  sid  : Nat
  cid  : Nat
  flds : List UOpId

tryThreadKnownConJoin : List RegionId -> RegionId -> Nat -> UOpId -> RegionId -> List RegionId -> FnGraph -> Maybe FnGraph
tryThreadKnownConJoin reach ownerR si jStmt jr jrs fg =
  if length jrs < 2 then Nothing
  else case lookupRegion jr fg.regions of
         Nothing => Nothing
         Just jrn =>
           case jrn.params of
             [p0] =>
               case (lookupNode p0 fg.nodes, lookupNode jrn.term fg.nodes) of
                 (Just p0Nd, Just sw) =>
                   case (p0Nd.ty, sw.op, sw.arg, sw.src) of
                     (TSum _, OpSwitch, ArgSwitch _ _, [tagId]) =>
                       case lookupNode tagId fg.nodes of
                         Just tagNd =>
                           if tagNd.op /= OpTag || tagNd.src /= [p0]
                              || any (/= tagId) jrn.stmts
                              || any (\nd => nd.nodeId /= jrn.term && elem tagId nd.src) fg.nodes
                             then Nothing
                             else do
                               matches <- collectMatches sw jrs []
                               fieldReps <- collectFieldReps tagId p0 matches
                               let fg1 = applyFieldReps fieldReps fg
                                   fg2 = foldl spliceMatch fg1 matches
                                   orn' = case lookupRegion ownerR fg2.regions of
                                            Just orn => { stmts := removeAt si orn.stmts } orn
                                            Nothing  => MkRegionNode ownerR Nothing RgnFnBody [] [] 0
                                   deadJ = MkRegionNode jr Nothing RgnJoin [] [] 0
                                   fg3 = { regions := replaceRegion deadJ (replaceRegion orn' fg2.regions) } fg2
                                   fg4 = killNode jStmt ownerR (killNode p0 jr (killNode tagId jr (killNode jrn.term jr fg3)))
                               Just fg4
                         Nothing => Nothing
                     _ => Nothing
                 _ => Nothing
             _ => Nothing
  where
    collectMatches : UOpNode -> List RegionId -> List RegionId -> Maybe (List JMatch)
    collectMatches _ [] _ = Just []
    collectMatches sw (jmpR :: rest) usedArms =
      if isRgnDescendantOf fg jmpR jr then Nothing
      else case lookupRegion jmpR fg.regions >>= (\r => lookupNode r.term fg.nodes) of
             Just jmpNd =>
               case jmpNd.src of
                 [arg0] =>
                   case findKnownCon fg jmpR arg0 of
                     Nothing => Nothing
                     Just (sid, cid, flds) =>
                       let armR = switchArmFor sw (cast cid)
                       in if elem armR usedArms then Nothing
                          else case lookupRegion armR fg.regions of
                                 Just arn =>
                                   if not (null arn.params) then Nothing
                                   else map (MkJMatch jmpR armR sid cid flds ::)
                                            (collectMatches sw rest (armR :: usedArms))
                                 Nothing => Nothing
                 _ => Nothing
             Nothing => Nothing

    findOwnerMatch : RegionId -> List (JMatch, List RegionId) -> Maybe JMatch
    findOwnerMatch _ [] = Nothing
    findOwnerMatch h ((jm, subs) :: rest) =
      if elem h subs then Just jm else findOwnerMatch h rest

    collectFieldReps : UOpId -> UOpId -> List JMatch -> Maybe (List (UOpId, UOpId))
    collectFieldReps tagId p0 matches =
      let owners = map (\m => (m, collectSubtreeRegions False fg m.armR)) matches
      in go fg.nodes owners
      where
        go : List UOpNode -> List (JMatch, List RegionId) -> Maybe (List (UOpId, UOpId))
        go [] _ = Just []
        go (nd :: rest) owners =
          if nd.nodeId == tagId || not (elem nd.home reach) || not (elem p0 nd.src)
            then go rest owners
            else case findOwnerMatch nd.home owners of
                   Nothing => Nothing
                   Just jm =>
                     case (nd.op, nd.arg, nd.src) of
                       (OpField, ArgField asid acid afi, [_]) =>
                         if asid == jm.sid && acid == jm.cid then
                           case nthList afi jm.flds of
                             Just rep => map ((nd.nodeId, rep) ::) (go rest owners)
                             Nothing  => Nothing
                         else Nothing
                       _ => Nothing

    applyFieldReps : List (UOpId, UOpId) -> FnGraph -> FnGraph
    applyFieldReps [] g = g
    applyFieldReps ((fid, rep) :: rest) g =
      let home = maybe jr (.home) (lookupNode fid g.nodes)
          g1   = replaceAllUses fid rep g
          g2   = killNode fid home g1
          g3   = { regions := eraseStmtAll fid g2.regions } g2
      in applyFieldReps rest g3

    spliceMatch : FnGraph -> JMatch -> FnGraph
    spliceMatch g m =
      case (lookupRegion m.jmpR g.regions, lookupRegion m.armR g.regions) of
        (Just jrn, Just arn) =>
          let g1   = reparentRegion m.armR m.jmpR g
              jrn' = { stmts := jrn.stmts ++ arn.stmts, term := arn.term } jrn
              deadA = MkRegionNode m.armR Nothing RgnSwitchArm [] [] 0
              g2   = { regions := replaceRegion deadA (replaceRegion jrn' g1.regions) } g1
          in killNode jrn.term m.jmpR g2
        _ => g

-- Rule 4: Uniform-arg & Product-Con join unboxing

tryUnboxJoinParam : List RegionId -> RegionId -> List RegionId -> FnGraph -> Maybe FnGraph
tryUnboxJoinParam reach jr jrs fg =
  if length jrs < 2 then Nothing
  else case lookupRegion jr fg.regions of
         Nothing => Nothing
         Just jrn => tryParams 0 jrn.params jrn
  where
    allSameArg : Nat -> List RegionId -> Maybe UOpId -> Maybe UOpId
    allSameArg _ [] acc = acc
    allSameArg pk (jmpR :: rest) acc =
      case lookupRegion jmpR fg.regions >>= (\r => lookupNode r.term fg.nodes) of
        Nothing => Nothing
        Just jn =>
          case nthList pk jn.src of
            Nothing => Nothing
            Just v  =>
              case acc of
                Nothing => allSameArg pk rest (Just v)
                Just v0 => if v0 == v then allSameArg pk rest acc else Nothing

    collectSameCtor : Nat -> List RegionId -> Maybe (Nat, Nat, Nat) -> Maybe (Nat, Nat, Nat, List (List UOpId))
    collectSameCtor _ [] Nothing = Nothing
    collectSameCtor _ [] (Just (s, c, ar)) = Just (s, c, ar, [])
    collectSameCtor pk (jmpR :: rest) acc =
      case lookupRegion jmpR fg.regions >>= (\r => lookupNode r.term fg.nodes) of
        Nothing => Nothing
        Just jn =>
          case nthList pk jn.src >>= findKnownCon fg jmpR of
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

    collectUnpackUses : UOpId -> Nat -> Nat -> Nat -> List UOpNode -> Maybe (List UOpId, List UOpId)
    collectUnpackUses _ _ _ _ [] = Just ([], [])
    collectUnpackUses pId cSid cCid arity (nd :: rest) =
      if not (elem nd.home reach) || not (elem pId nd.src)
        then collectUnpackUses pId cSid cCid arity rest
        else case (nd.op, nd.arg, nd.src) of
               (OpField, ArgField s c f, [_]) =>
                 if s == cSid && c == cCid && f < arity
                   then do (fs, ts) <- collectUnpackUses pId cSid cCid arity rest
                           Just (nd.nodeId :: fs, ts)
                   else Nothing
               (OpTag, _, [_]) =>
                 do (fs, ts) <- collectUnpackUses pId cSid cCid arity rest
                    Just (fs, nd.nodeId :: ts)
               _ => Nothing

    mintParams : List UOpId -> FnGraph -> (List UOpId, FnGraph)
    mintParams [] g = ([], g)
    mintParams (f0 :: fs) g =
      let ty = maybe TUnit (.ty) (lookupNode f0 g.nodes)
          (np, g1) = addDenseNode OpParam 0 ty jr [] (ArgParamSlot 0 Owned) g
          (nps, g2) = mintParams fs g1
      in (np :: nps, g2)

    rewriteFields : List UOpId -> List UOpId -> FnGraph -> FnGraph
    rewriteFields [] _ g = g
    rewriteFields (fid :: rest) newPs g =
      case lookupNode fid g.nodes of
        Just fnd =>
          case fnd.arg of
            ArgField _ _ fi =>
              case nthList fi newPs of
                Just rep =>
                  let g1 = replaceAllUses fid rep g
                      g2 = killNode fid fnd.home g1
                      g3 = { regions := eraseStmtAll fid g2.regions } g2
                  in rewriteFields rest newPs g3
                Nothing => rewriteFields rest newPs g
            _ => rewriteFields rest newPs g
        Nothing => rewriteFields rest newPs g

    rewriteTags : Nat -> List UOpId -> FnGraph -> FnGraph
    rewriteTags _ [] g = g
    rewriteTags cCid (tid :: rest) g =
      case lookupNode tid g.nodes of
        Just tnd =>
          let cNd = MkUOpNode tid OpConst 0 (TInt W32 Unsigned) tnd.home []
                      (ArgConst (CBits W32 Unsigned (cast cCid)))
              g1  = { nodes := replaceNode cNd g.nodes
                    , regions := eraseStmtAll tid g.regions } g
          in rewriteTags cCid rest g1
        Nothing => rewriteTags cCid rest g

    spliceJumpArgs : Nat -> List RegionId -> List (List UOpId) -> FnGraph -> FnGraph
    spliceJumpArgs _ [] _ g = g
    spliceJumpArgs _ _ [] g = g
    spliceJumpArgs pk (jmpR :: rs) (flds :: fss) g =
      let g1 = case lookupRegion jmpR g.regions >>= (\r => lookupNode r.term g.nodes) of
                 Just jn =>
                   let jn' = { src := spliceReplace pk flds jn.src } jn
                   in { nodes := replaceNode jn' g.nodes } g
                 Nothing => g
      in spliceJumpArgs pk rs fss g1

    removeJumpArg : Nat -> List RegionId -> FnGraph -> FnGraph
    removeJumpArg _ [] g = g
    removeJumpArg pk (jmpR :: rs) g =
      let g1 = case lookupRegion jmpR g.regions >>= (\r => lookupNode r.term g.nodes) of
                 Just jn =>
                   let jn' = { src := removeAt pk jn.src } jn
                   in { nodes := replaceNode jn' g.nodes } g
                 Nothing => g
      in removeJumpArg pk rs g1

    tryParams : Nat -> List UOpId -> RegionNode -> Maybe FnGraph
    tryParams _ [] _ = Nothing
    tryParams pk (pId :: rest) jrn =
      -- 4a: uniform dominating argument across all jumps
      case allSameArg pk jrs Nothing of
        Just sameV =>
          case lookupNode sameV fg.nodes of
            Just svNd =>
              if isRgnDescendantOf fg jr svNd.home then
                let newPs = removeAt pk jrn.params
                    fg1   = replaceAllUses pId sameV fg
                    fg2   = killNode pId jr fg1
                    fg3   = { nodes := renumberParamSlots newPs fg2.nodes
                            , regions := replaceRegion ({ params := newPs } jrn) fg2.regions } fg2
                in Just (removeJumpArg pk jrs fg3)
              else tryUnbox4b pk pId rest jrn
            Nothing => tryUnbox4b pk pId rest jrn
        Nothing => tryUnbox4b pk pId rest jrn
      where
        tryUnbox4b : Nat -> UOpId -> List UOpId -> RegionNode -> Maybe FnGraph
        tryUnbox4b pk' pId' rest' jrn' =
          case lookupNode pId' fg.nodes of
            Nothing => tryParams (S pk') rest' jrn'
            Just pNd =>
              case pNd.ty of
                TSum _ =>
                  case collectSameCtor pk' jrs Nothing of
                    Nothing => tryParams (S pk') rest' jrn'
                    Just (cSid, cCid, arity, jFlds) =>
                      if arity == 0 || arity > 4 || length jrn'.params + arity > 9
                        then tryParams (S pk') rest' jrn'
                        else case collectUnpackUses pId' cSid cCid arity fg.nodes of
                               Nothing => tryParams (S pk') rest' jrn'
                               Just (fieldNodes, tagNodes) =>
                                 if null fieldNodes && null tagNodes
                                   then tryParams (S pk') rest' jrn'
                                   else case jFlds of
                                          (flds0 :: _) =>
                                            let (newPs, fg1) = mintParams flds0 fg
                                                fg2 = rewriteFields fieldNodes newPs fg1
                                                fg3 = rewriteTags cCid tagNodes fg2
                                                fg4 = killNode pId' jr fg3
                                                allPs = spliceReplace pk' newPs jrn'.params
                                                jrnNew = case lookupRegion jr fg4.regions of
                                                           Just r  => { params := allPs } r
                                                           Nothing => { params := allPs } jrn'
                                                fg5 = { nodes := renumberParamSlots allPs fg4.nodes
                                                      , regions := replaceRegion jrnNew fg4.regions } fg4
                                            in Just (spliceJumpArgs pk' jrs jFlds fg5)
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
    else go (S (length fg0.regions + length fg0.nodes)) fg0 0
  where
    jumpsToOf : List RegionId -> FnGraph -> RegionId -> List RegionId
    jumpsToOf rq g tgt =
      filter (\r => case lookupRegion r g.regions >>= (\rn => lookupNode rn.term g.nodes) of
                      Just tn => case (tn.op, tn.arg) of
                                   (OpJump, ArgJump j) => j == tgt
                                   _ => False
                      Nothing => False) rq

    tryJoinsInStmts : List RegionId -> RegionId -> Nat -> List UOpId -> FnGraph -> Maybe FnGraph
    tryJoinsInStmts _ _ _ [] _ = Nothing
    tryJoinsInStmts rq ownerR si (jStmt :: rest) g =
      case lookupNode jStmt g.nodes of
        Just jnd =>
          case (jnd.op, jnd.arg) of
            (OpJoin, ArgRegion jr) =>
              let jrs = jumpsToOf rq g jr
              in case trySinglePredJoin ownerR si jStmt jr jrs g of
                   Just g1 => Just g1
                   Nothing =>
                     case tryThreadKnownConJoin rq ownerR si jStmt jr jrs g of
                       Just g2 => Just g2
                       Nothing =>
                         case tryUnboxJoinParam rq jr jrs g of
                           Just g3 => Just g3
                           Nothing => tryJoinsInStmts rq ownerR (S si) rest g
            _ => tryJoinsInStmts rq ownerR (S si) rest g
        Nothing => tryJoinsInStmts rq ownerR (S si) rest g

    tryJoinsAcrossRgns : List RegionId -> List RegionId -> FnGraph -> Maybe FnGraph
    tryJoinsAcrossRgns _ [] _ = Nothing
    tryJoinsAcrossRgns rq (ownerR :: rest) g =
      case lookupRegion ownerR g.regions of
        Nothing => tryJoinsAcrossRgns rq rest g
        Just rn =>
          case tryJoinsInStmts rq ownerR 0 rn.stmts g of
            Just g1 => Just g1
            Nothing => tryJoinsAcrossRgns rq rest g

    go : Nat -> FnGraph -> Nat -> (FnGraph, Nat)
    go Z g cnt = (g, cnt)
    go (S fuel) g cnt =
      let rq = collectReachableRegions g
      in case tryCollapseUniformJumpSwitch rq g of
           Just g1 => go fuel g1 (S cnt)
           Nothing =>
             case tryJoinsAcrossRgns rq rq g of
               Just g2 => go fuel g2 (S cnt)
               Nothing => (g, cnt)

-- Peeling check & subgraph/join splicing

public export
canPeelArm : FnGraph -> RegionId -> Nat -> Nat -> Nat -> List UOpId -> Bool -> Bool ->
             Maybe (List (UOpId, UOpId))
canPeelArm callee armR swParamIdx sid cid fields isCall forbidP0Use =
  case (lookupRegion armR callee.regions, lookupRegion callee.root callee.regions) of
    (Just _, Just cRoot) =>
      let subRgns = collectSubtreeRegions False callee armR
          maxRgns : Nat
          maxRgns = if isCall then 8 else 12
          maxNodes : Nat
          maxNodes = if isCall then 40 else 48
      in if length subRgns > maxRgns then Nothing
         else case nthList swParamIdx cRoot.params of
                Nothing => Nothing
                Just p0 =>
                  let exitOk = not isCall || any (\sr =>
                        case lookupRegion sr callee.regions >>= (\r => lookupNode r.term callee.nodes) of
                          Just tn => (tn.op == OpReturn && length tn.src == 1)
                                     || (tn.op == OpTailCall && isCallNode tn)
                          Nothing => False) subRgns
                  in if not exitOk then Nothing
                     else checkNodes subRgns cRoot.params p0 maxNodes 0 [] callee.nodes
    _ => Nothing
  where
    srcAllowed : List RegionId -> List UOpId -> UOpId -> UOpId -> Bool
    srcAllowed subRgns rootPs p0 s =
      if forbidP0Use && s == p0 then False
      else case lookupNode s callee.nodes of
             Nothing => False
             Just sn =>
               elem sn.home subRgns || elem s rootPs || (sn.home == callee.root && sn.op == OpConst)

    checkNodes : List RegionId -> List UOpId -> UOpId -> Nat -> Nat ->
                 List (UOpId, UOpId) -> List UOpNode -> Maybe (List (UOpId, UOpId))
    checkNodes _ _ _ _ _ acc [] = Just acc
    checkNodes subRgns rootPs p0 maxN cnt acc (nd :: rest) =
      if not (elem nd.home subRgns) then checkNodes subRgns rootPs p0 maxN cnt acc rest
      else let cnt1 = S cnt
           in if cnt1 > maxN || isBlockOp nd.op || isNoClauseCrash nd then Nothing
              else case (nd.op, nd.arg, nd.src) of
                     (OpField, ArgField asid acid afi, [src0]) =>
                       if src0 == p0 && asid == sid && acid == cid then
                         case nthList afi fields of
                           Just fv => checkNodes subRgns rootPs p0 maxN cnt1 ((nd.nodeId, fv) :: acc) rest
                           Nothing => Nothing
                       else if all (srcAllowed subRgns rootPs p0) nd.src
                         then checkNodes subRgns rootPs p0 maxN cnt1 acc rest
                         else Nothing
                     _ =>
                       if all (srcAllowed subRgns rootPs p0) nd.src
                         then checkNodes subRgns rootPs p0 maxN cnt1 acc rest
                         else Nothing

||| Splice `callee`'s region subtree rooted at `entryR` into `caller` at `curR`.
||| When `isCall == True`, replaces statement at `stmtPos` and rewrites all uses
||| of the call node to the spliced return value. When `isCall == False`, splices
||| into the terminator of `curR` (optionally killing the previous terminator).
public export
spliceSubgraph : FnGraph -> FnGraph -> RegionId -> RegionId -> List UOpId ->
                 List (UOpId, UOpId) -> Bool -> Nat -> Bool -> FnGraph
spliceSubgraph caller callee curR entryR args fieldSubst isCall stmtPos killOldTerm =
  case (lookupRegion callee.root callee.regions, lookupRegion entryR callee.regions, lookupRegion curR caller.regions) of
    (Just cRoot, Just cEntry, Just callerR) =>
      let subRgns   = collectSubtreeRegions False callee entryR
          childRgns = filter (/= entryR) subRgns
          rgnBase   = length caller.regions
          (rMap, addedRgns) = allocChildRgns rgnBase childRgns [(entryR, curR)]
          mapR = \r : RegionId => fromMaybe r (lookupAssoc r rMap)
          nMap0 = zip cRoot.params args ++ fieldSubst
          cloneConsts =
            if entryR == callee.root then []
            else foldl (\acc, nd =>
                   if isJust (lookupAssoc nd.home rMap) && isNothing (lookupAssoc nd.nodeId nMap0)
                     then foldl (\a, s =>
                            if isNothing (lookupAssoc s nMap0)
                               && maybe False (\sn => sn.home == callee.root && sn.op == OpConst) (lookupNode s callee.nodes)
                              then addUniq s a else a) acc nd.src
                     else acc) [] callee.nodes
          entryTermId = cEntry.term
          callId      = fromMaybe 0 (nthList stmtPos callerR.stmts)
          dropRet     = isCall && maybe False (\tn => tn.op == OpReturn && length tn.src == 1) (lookupNode entryTermId callee.nodes)
          callTy      = if isCall then maybe TUnit (.ty) (lookupNode callId caller.nodes) else TUnit
          nodeBase    = length caller.nodes
          (nMap, addedRaw) = allocNodes nodeBase callee.nodes nMap0 rMap cloneConsts entryTermId dropRet callTy
          mapN = \u : UOpId => fromMaybe u (lookupAssoc u nMap)
          addedNodes = map (\nd => { src := map mapN nd.src } nd) addedRaw
          fixedRgns  = map (\rn =>
            let st' = map mapN (filter (\s => isNothing (lookupAssoc s fieldSubst)) rn.stmts)
            in MkRegionNode rn.rgnId (map mapR rn.parent) rn.kind (map mapN rn.params) st' (mapN rn.term)) addedRgns
          fg1 = { nodes := caller.nodes ++ addedNodes
                , regions := caller.regions ++ fixedRgns } caller
          est0 = map mapN (filter (\s => isNothing (lookupAssoc s fieldSubst)) cEntry.stmts)
      in if not isCall then
           let oldTerm = callerR.term
               rn' = case lookupRegion curR fg1.regions of
                       Just x  => { stmts := x.stmts ++ est0, term := mapN entryTermId } x
                       Nothing => callerR
               fg2 = { regions := replaceRegion rn' fg1.regions } fg1
           in if killOldTerm then killNode oldTerm curR fg2 else fg2
         else
           let mappedRet =
                 if dropRet then
                   case lookupNode entryTermId callee.nodes of
                     Just tn => case tn.src of
                                  (v :: _) => mapN v
                                  []       => mapN entryTermId
                     Nothing => mapN entryTermId
                 else mapN entryTermId
               est = if dropRet then est0 else est0 ++ [mappedRet]
               rn' = case lookupRegion curR fg1.regions of
                       Just x  => { stmts := spliceReplace stmtPos est x.stmts } x
                       Nothing => callerR
               fg2 = { regions := replaceRegion rn' fg1.regions } fg1
               fg3 = replaceAllUses callId mappedRet fg2
           in killNode callId curR fg3
    _ => caller
  where
    allocChildRgns : Nat -> List RegionId -> List (RegionId, RegionId) ->
                     (List (RegionId, RegionId), List RegionNode)
    allocChildRgns _ [] mp = (mp, [])
    allocChildRgns nextR (cr :: rest) mp =
      case lookupRegion cr callee.regions of
        Nothing => allocChildRgns nextR rest mp
        Just rn =>
          let (mp', rns') = allocChildRgns (S nextR) rest ((cr, nextR) :: mp)
          in (mp', ({ rgnId := nextR } rn) :: rns')

    allocNodes : Nat -> List UOpNode -> List (UOpId, UOpId) -> List (RegionId, RegionId) ->
                 List UOpId -> UOpId -> Bool -> Ty -> (List (UOpId, UOpId), List UOpNode)
    allocNodes _ [] mp _ _ _ _ _ = (mp, [])
    allocNodes nextN (cn :: rest) mp rMap cloneC entryTermId dropRet callTy =
      let isCloneC = elem cn.nodeId cloneC
          inSub    = isJust (lookupAssoc cn.home rMap)
      in if isJust (lookupAssoc cn.nodeId mp) || (dropRet && cn.nodeId == entryTermId) || (not inSub && not isCloneC)
           then allocNodes nextN rest mp rMap cloneC entryTermId dropRet callTy
           else
             let mapR = \r => fromMaybe r (lookupAssoc r rMap)
                 newHome = if isCloneC then curR else mapR cn.home
                 newArg  = remapArgPayload mapR cn.arg
                 (newOp, newTy, newFl) =
                   if isCall && cn.nodeId == entryTermId && cn.op == OpTailCall
                     then (OpCall, callTy, cn.flags .&. complement nfMustTailBit)
                     else (cn.op, cn.ty, cn.flags)
                 cp = MkUOpNode nextN newOp newFl newTy newHome cn.src newArg
                 (mp', nds') = allocNodes (S nextN) rest ((cn.nodeId, nextN) :: mp) rMap cloneC entryTermId dropRet callTy
             in (mp', cp :: nds')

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
              jInit  = MkRegionNode joinR (Just curR) RgnJoin [] postSt callerR.term
              fg1    = { regions := caller.regions ++ [jInit] } caller
              (jParam, fg2) = addDenseNode OpParam 0 callTy joinR [] (ArgParamSlot 0 Owned) fg1
              fg3    = { regions := replaceRegion ({ params := [jParam] } jInit)
                                      (replaceRegion ({ stmts := beforeSt } callerR) fg2.regions) } fg2
              fg4    = killNode callId curR (replaceAllUses callId jParam fg3)
              moved0 = jParam :: callerR.term :: postSt
              moved  = closeMoved (S (length fg4.nodes)) curR fg4.nodes moved0
              fg5    = moveToJoin curR joinR moved fg4
              (joinNd, fg6) = addDenseNode OpJoin 0 TUnit curR [] (ArgRegion joinR) fg5
              fg7    = case lookupRegion curR fg6.regions of
                         Just r  => { regions := replaceRegion ({ stmts := r.stmts ++ [joinNd] } r) fg6.regions } fg6
                         Nothing => fg6
              spliceBase = length fg7.nodes
              fg8    = spliceSubgraph fg7 callee curR entryR args fieldSubst False 0 False
              splicedIds = map (.nodeId) (drop spliceBase fg8.nodes)
          in rewriteExits spliceBase splicedIds joinR callTy fg8
  where
    closeMoved : Nat -> RegionId -> List UOpNode -> List UOpId -> List UOpId
    closeMoved Z _ _ cur = cur
    closeMoved (S fuel) r nds cur =
      let nxt = foldl (\acc, nd =>
                  if nd.home == r && not (elem nd.nodeId acc) && any (\s => elem s acc) nd.src
                    then nd.nodeId :: acc
                    else acc) cur nds
      in if length nxt == length cur then cur else closeMoved fuel r nds nxt

    moveToJoin : RegionId -> RegionId -> List UOpId -> FnGraph -> FnGraph
    moveToJoin oldR jR moved g =
      let childKids = concatMap (\nd => if elem nd.nodeId moved then argChildRegions nd.arg else []) g.nodes
          nds' = map (\nd => if elem nd.nodeId moved then { home := jR } nd else nd) g.nodes
          rgs' = map (\rn => if elem rn.rgnId childKids && rn.parent == Just oldR
                               then { parent := Just jR } rn
                               else rn) g.regions
      in { nodes := nds', regions := rgs' } g

    rewriteExits : Nat -> List UOpId -> RegionId -> Ty -> FnGraph -> FnGraph
    rewriteExits _ [] _ _ g = g
    rewriteExits base (nid :: rest) jR callTy g =
      case lookupNode nid g.nodes of
        Nothing => rewriteExits base rest jR callTy g
        Just nd =>
          if nd.op == OpReturn && length nd.src == 1 then
            let jmp = MkUOpNode nid OpJump 0 TUnit nd.home nd.src (ArgJump jR)
            in rewriteExits base rest jR callTy ({ nodes := replaceNode jmp g.nodes } g)
          else if nd.op == OpTailCall && isCallNode nd then
            let g1 = demoteTailCall nid nd.home callTy OpJump (ArgJump jR) g
            in rewriteExits base rest jR callTy g1
          else rewriteExits base rest jR callTy g
