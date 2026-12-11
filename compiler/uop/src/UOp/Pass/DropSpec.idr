-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| IR-level Perceus Drop Specialization (`specializeDrops`) over the closed
||| 45-op Scoped-Region UOp IR (zero new opcodes) plus shared known-tag
||| inference, barrier-safe absorbed-dup analysis, and region-splitting helpers.
module UOp.Pass.DropSpec

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Borrow

%default total

-- 1. Node Flags (0 new opcodes) & Parsed Boundary Representations

||| `OpReset` on a proven-unique known-tag cell (children handled inline; 0 child drops).
public export nfShallowReset : Bits16; nfShallowReset = 512
||| `OpReuse` on a proven non-null token (skips `tok != null` branch; keeps launder.invariant.group).
public export nfReuseKnownNonNull : Bits16; nfReuseKnownNonNull = 1024
||| `OpReuse` with `reuseCtor == resetCtor` (skips tag write & masked unchanged field stores).
public export nfReuseSameCtor : Bits16; nfReuseSameCtor = 2048

public export hasFlagBit : Bits16 -> Bits16 -> Bool
hasFlagBit fl bit = (fl .&. bit) /= 0

||| Non-atom heap constructor proof: atoms and pure-atom enums are unrepresentable.
public export
record KnownTag where
  constructor MkKnownTag
  sumId, ctorId   : Nat
  sumInfo         : SumLayoutInfo
  ctor            : CtorLayout
  0 heapPayloadOk : not (ctorIsAtom ctor) = True

public export
mkKnownTag : LayoutTable -> Nat -> Nat -> Maybe KnownTag
mkKnownTag layouts sid cid = do
  si <- findSum sid layouts
  if si.maxCellBytes == 0 then Nothing else do
    cl <- findCtor cid si
    if ctorTotalBytes cl < cellHeaderBytes then Nothing else checkPayload si cl
  where
    checkPayload : SumLayoutInfo -> CtorLayout -> Maybe KnownTag
    checkPayload si cl with (ctorIsAtom cl) proof eq
      _ | True  = Nothing
      _ | False = Just (MkKnownTag sid cid si cl (rewrite eq in Refl))

||| Absorbed `OpDup [OpField x]` entries grouped by logical field index.
public export
record FieldDupGroup where
  constructor MkFieldDupGroup
  fieldIdx : Nat; fieldTy : Ty; entries : List (UOpId, UOpId)

public export
record DropSpecStats where
  constructor MkDropSpecStats
  dropsSpecialized, dupsEliminatedOnUnique, deadFieldDropsInlined, tokenDropsEmitted, unsharesEmitted : Nat

public export
Eq DropSpecStats where
  a == b = [a.dropsSpecialized, a.dupsEliminatedOnUnique, a.deadFieldDropsInlined, a.tokenDropsEmitted, a.unsharesEmitted]
        == [b.dropsSpecialized, b.dupsEliminatedOnUnique, b.deadFieldDropsInlined, b.tokenDropsEmitted, b.unsharesEmitted]

public export
Show DropSpecStats where
  show s = "DropSpec{drops=" ++ show s.dropsSpecialized ++ ", dupsSaved=" ++ show s.dupsEliminatedOnUnique
        ++ ", deadDrops=" ++ show s.deadFieldDropsInlined ++ ", tokDrops=" ++ show s.tokenDropsEmitted
        ++ ", unshares=" ++ show s.unsharesEmitted ++ "}"

public export zeroDropSpecStats : DropSpecStats
zeroDropSpecStats = MkDropSpecStats 0 0 0 0 0

public export addDropSpecStats : DropSpecStats -> DropSpecStats -> DropSpecStats
addDropSpecStats a b = MkDropSpecStats
  (a.dropsSpecialized + b.dropsSpecialized) (a.dupsEliminatedOnUnique + b.dupsEliminatedOnUnique)
  (a.deadFieldDropsInlined + b.deadFieldDropsInlined) (a.tokenDropsEmitted + b.tokenDropsEmitted)
  (a.unsharesEmitted + b.unsharesEmitted)

-- 2. Flat Arena Edit State & Known-Tag Inference

public export
record EditState where
  constructor MkEditState
  nextNode : UOpId; nextRgn : RegionId; nodeMap : NatMap UOpNode; rgnMap : NatMap RegionNode

public export initEdit : FnGraph -> EditState
initEdit fg = MkEditState (maxNodeCap fg.nodes 0) (maxRgnCap fg.regions 0)
  (nmFromList (map (\n => (n.nodeId, n)) fg.nodes)) (nmFromList (map (\r => (r.rgnId, r)) fg.regions))

public export
freshNode : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> EditState -> (UOpId, EditState)
freshNode op fl ty home srcs arg st =
  let nid = st.nextNode
  in (nid, { nextNode := S nid, nodeMap := nmInsert nid (MkUOpNode nid op fl ty home srcs arg) st.nodeMap } st)

public export putNode : UOpNode -> EditState -> EditState
putNode nd st = { nodeMap := nmInsert nd.nodeId nd st.nodeMap } st
public export putRgn : RegionNode -> EditState -> EditState
putRgn rn st = { rgnMap := nmInsert rn.rgnId rn st.rgnMap } st
public export delNodes : NatSet -> EditState -> EditState
delNodes dead st = { nodeMap := nmFromList (filter (\(k, _) => not (nsMember k dead)) (nmToList st.nodeMap)) } st
public export delRgns : NatSet -> EditState -> EditState
delRgns dead st = { rgnMap := nmFromList (filter (\(k, _) => not (nsMember k dead)) (nmToList st.rgnMap)) } st
public export materializeFn : FnGraph -> EditState -> FnGraph
materializeFn fg st = { nodes := nmValues st.nodeMap, regions := nmValues st.rgnMap } fg
public export remapIds : NatMap UOpId -> List UOpId -> List UOpId
remapIds nm = map (\u => fromMaybe u (nmLookup u nm))

public export childRegionsOfNode : UOpNode -> List RegionId
childRegionsOfNode nd = case nd.arg of
  ArgRegion r => [r]; ArgSwitch arms d => d :: map Builtin.snd arms; ArgWait r c => [r, c]
  ArgLambda _ r => [r]; ArgMemoDelay _ r => [r]; ArgArrayBuild _ r => [r]
  ArgRange _ r => [r]; ArgReduce _ r => [r]; ArgArrayUpdate r => [r]; _ => []

public export remapArgRgns : NatMap RegionId -> ArgPayload -> ArgPayload
remapArgRgns rm arg = let lu : RegionId -> RegionId; lu r = fromMaybe r (nmLookup r rm) in case arg of
  ArgRegion r => ArgRegion (lu r); ArgJump r => ArgJump (lu r)
  ArgSwitch arms d => ArgSwitch (map (\(k, r) => (k, lu r)) arms) (lu d)
  ArgWait r c => ArgWait (lu r) (lu c); ArgLambda c r => ArgLambda c (lu r)
  ArgMemoDelay b r => ArgMemoDelay b (lu r); ArgArrayBuild k r => ArgArrayBuild k (lu r)
  ArgRange ax r => ArgRange ax (lu r); ArgReduce ac r => ArgReduce ac (lu r)
  ArgArrayUpdate r => ArgArrayUpdate (lu r); other => other

public export collectSubtreeRgns : List RegionNode -> NatSet -> NatSet
collectSubtreeRgns rs = go rs
  where
    go : List RegionNode -> NatSet -> NatSet
    go [] s = s
    go (_ :: f) s = go f (foldl (\a, r => maybe a (\p => if nsMember p a then nsInsert r.rgnId a else a) r.parent) s rs)

||| Infer proven non-atom heap constructor tag for `xId` inside `rgnId` via
||| direct producers, single-ctor sums, explicit switch arms, and sole default arms.
public export
inferKnownTag : LayoutTable -> NatMap UOpNode -> NatMap RegionNode ->
                List RegionNode -> RegionId -> UOpId -> Maybe KnownTag
inferKnownTag layouts nMap rMap bound rgnId xId = do
  xNd <- nmLookup xId nMap
  if isImmortalVal xNd then Nothing else case xNd.ty of
    TSum sid => case (xNd.op, xNd.arg) of
      (OpCon, ArgCon _ cid _)     => mkKnownTag layouts sid cid
      (OpReuse, ArgReuse _ cid _) => mkKnownTag layouts sid cid
      _ => do
        si <- findSum sid layouts
        if sumKind si == Single then mkKnownTag layouts sid 0 else walkAnc bound sid si rgnId
    _ => Nothing
  where
    matchArm : RegionId -> List (Integer, RegionId) -> Maybe Nat
    matchArm _ [] = Nothing
    matchArm r ((k, tgt) :: rest) = if tgt == r && k >= 0 then Just (cast k) else matchArm r rest
    soleUncovered : List Integer -> List CtorLayout -> Maybe Nat
    soleUncovered cov cls = case filter (\cl => not (elem (cast cl.ctorId) cov)) cls of [sole] => Just sole.ctorId; _ => Nothing
    armCid : SumLayoutInfo -> RegionId -> RegionId -> Maybe Nat
    armCid si pr cur = do
      prn <- nmLookup pr rMap; pt <- nmLookup prn.term nMap
      case (pt.op, pt.arg, pt.src) of
        (OpSwitch, ArgSwitch arms defR, [scId]) => do
          sc <- nmLookup scId nMap
          case (sc.op, sc.src) of
            (OpTag, [tVal]) => if tVal /= xId then Nothing
              else maybe (if cur == defR then soleUncovered (map Builtin.fst arms) si.ctors else Nothing) Just (matchArm cur arms)
            _ => Nothing
        _ => Nothing
    walkAnc : List RegionNode -> Nat -> SumLayoutInfo -> RegionId -> Maybe KnownTag
    walkAnc [] _ _ _ = Nothing
    walkAnc (_ :: step) sid si cur = nmLookup cur rMap >>= (.parent) >>= (\pr =>
      maybe (walkAnc step sid si pr) (mkKnownTag layouts sid) (armCid si pr cur))

-- 3. Soundness Barriers, Absorbed Dup Collection & Shared Unpack Emitters

public export isFieldConsumeOp : UOpNode -> Bool
isFieldConsumeOp nd = case nd.op of
  OpWait => True; OpDrop => True; OpReset => True; OpReuse => True; OpCon => True
  OpCall => True; OpTailCall => True; OpExtCall => True; OpApply => True
  OpIsUnique => True; OpLambda => True; OpMemoDelay => True; OpStore => True
  OpExchange => True; OpSwap => True; OpArrayUpdate => True; OpStrWrite => True
  OpHole => case nd.arg of ArgHole HoleFill => True; _ => False
  _ => False

public export isCellBarrier : UOpId -> UOpNode -> Bool
isCellBarrier xId nd = nd.op == OpWait || (elem xId nd.src && (nd.op == OpDup || isFieldConsumeOp nd))

public export fieldIdxOfCell : NatMap UOpNode -> UOpId -> KnownTag -> UOpId -> Maybe (Nat, Ty)
fieldIdxOfCell nMap xId kt uid = nmLookup uid nMap >>= (\nd => case (nd.op, nd.arg, nd.src) of
  (OpField, ArgField sid cid fi, [c]) => if c == xId && sid == kt.sumId && cid == kt.ctorId then Just (fi, nd.ty) else Nothing
  _ => Nothing)

||| Walk `preStmts` backwards from `DropFull`/`Reset` of `xId`, absorbing every
||| `OpDup [OpField xId]` with zero intervening cell or logical-slot barriers.
public export
collectAbsorbedDups : LayoutTable -> NatMap UOpNode -> UOpId -> KnownTag ->
                      List UOpId -> (List FieldDupGroup, NatSet)
collectAbsorbedDups layouts nMap xId kt preStmts = go (reverse preStmts) nsEmpty [] nsEmpty
  where
    addEntry : Nat -> Ty -> UOpId -> UOpId -> List FieldDupGroup -> List FieldDupGroup
    addEntry fi ft fid did [] = [MkFieldDupGroup fi ft [(fid, did)]]
    addEntry fi ft fid did (g :: gs) =
      if g.fieldIdx == fi then ({ entries := (fid, did) :: g.entries } g) :: gs else g :: addEntry fi ft fid did gs
    blockSlots : List UOpId -> NatSet -> NatSet
    blockSlots us bs = foldl (\a, u => maybe a (\(fi, _) => nsInsert fi a) (fieldIdxOfCell nMap xId kt u)) bs us
    go : List UOpId -> NatSet -> List FieldDupGroup -> NatSet -> (List FieldDupGroup, NatSet)
    go [] _ acc ids = (acc, ids)
    go (sid :: rest) blocked acc ids = case nmLookup sid nMap of
      Nothing => go rest blocked acc ids
      Just nd => if isCellBarrier xId nd then (acc, ids) else case (nd.op, nd.src) of
        (OpDup, [fId]) => case fieldIdxOfCell nMap xId kt fId of
          Just (fi, fty) =>
            if not (nsMember fi blocked) && isTrackedLayoutTy fty layouts
              then go rest blocked (addEntry fi fty fId sid acc) (nsInsert sid ids)
              else go rest blocked acc ids
          Nothing => go rest blocked acc ids
        _ => go rest (if isFieldConsumeOp nd then blockSlots nd.src blocked else blocked) acc ids

public export lookupDupGroup : Nat -> List FieldDupGroup -> Maybe FieldDupGroup
lookupDupGroup _ [] = Nothing
lookupDupGroup fi (g :: gs) = if g.fieldIdx == fi then Just g else lookupDupGroup fi gs

public export anchoredFieldsOfCell : NatMap UOpNode -> UOpId -> KnownTag -> List UOpId -> NatMap UOpId
anchoredFieldsOfCell nMap xId kt = foldl (\acc, s => maybe acc (\(fi, _) => nmInsert fi s acc) (fieldIdxOfCell nMap xId kt s)) nmEmpty

||| Anchor every `OpField [xId]` in `curR` before `OpIsUnique` so no floating
||| field read can evaluate after `OpReset [xId]` or `OpDrop [xId]`.
public export
anchorCellFields : NatMap UOpNode -> RegionId -> UOpId -> KnownTag -> List UOpId -> List UOpId
anchorCellFields nMap curR xId kt preStmts =
  let sc = nsFromList preStmts
  in preStmts ++ map (.nodeId) (filter (\nd => nd.home == curR && not (nsMember nd.nodeId sc)
                                            && isJust (fieldIdxOfCell nMap xId kt nd.nodeId)) (nmValues nMap))

||| 64-bit `ArgReuse` unchanged-field bitmask when `rSid == xSid && rCid == xCid`.
public export
computeUnchangedMask : NatMap UOpNode -> UOpId -> KnownTag -> Nat -> Nat -> List UOpId -> Bits64
computeUnchangedMask nMap xId kt rSid rCid fs =
  if rSid /= kt.sumId || rCid /= kt.ctorId then 0 else go 0 fs 0
  where
    go : Nat -> List UOpId -> Bits64 -> Bits64
    go _ [] acc = acc
    go idx (u :: us) acc = if idx >= 64 then acc else
      let bit : Bits64 = case fieldIdxOfCell nMap xId kt u of
            Just (fi, _) => if fi == idx then prim__shl_Bits64 1 (cast (cast {to = Integer} idx)) else 0
            Nothing      => 0
      in go (S idx) us (prim__or_Bits64 acc bit)

||| Unique fast-path unpack prefix in `hotR`:
|||   1. Anchor unprojected dead managed `OpField` reads BEFORE `OpReset` (`x` still live).
|||   2. Emit `tok = OpReset [x]` (`nfShallowReset`), transferring managed field ownership.
|||   3. Drop dead managed fields (`c_i == 0`), skip 1st dup (`c_i >= 1`), emit `c_i - 1` extra dups.
public export
emitHotUnpackPrefix : LayoutTable -> UOpId -> KnownTag -> List FieldDupGroup ->
                      NatMap UOpId -> RegionId -> EditState -> (UOpId, List UOpId, Nat, Nat, EditState)
emitHotUnpackPrefix layouts xId kt absorbed existing hotR st0 =
  let (loadsRev, postRev, deadCnt, savedCnt, st1) = goFields (ctorFields kt.ctor) [] [] 0 0 st0
      (tokId, st2) = freshNode OpReset nfShallowReset TReuseTok hotR [xId] ArgNone st1
  in (tokId, reverse loadsRev ++ (tokId :: reverse postRev), deadCnt, savedCnt, st2)
  where
    emitExtra : List (UOpId, UOpId) -> List UOpId -> EditState -> (List UOpId, EditState)
    emitExtra [] rev st = (rev, st)
    emitExtra ((fid, _) :: rest) rev st = let (dId, st1) = freshNode OpDup 0 TUnit hotR [fid] ArgNone st in emitExtra rest (dId :: rev) st1
    goFields : List FieldSlot -> List UOpId -> List UOpId -> Nat -> Nat -> EditState -> (List UOpId, List UOpId, Nat, Nat, EditState)
    goFields [] lRev pRev dc sc st = (lRev, pRev, dc, sc, st)
    goFields (sl :: sls) lRev pRev dc sc st =
      if not (isTrackedLayoutTy sl.ty layouts) then goFields sls lRev pRev dc sc st
      else case lookupDupGroup sl.logicalIdx absorbed of
        Nothing =>
          let (fId, lRev1, st1) = case nmLookup sl.logicalIdx existing of
                Just ex => (ex, lRev, st)
                Nothing => let (nf, s1) = freshNode OpField 0 sl.ty hotR [xId] (ArgField kt.sumId kt.ctorId sl.logicalIdx) st in (nf, nf :: lRev, s1)
              (drId, st2) = freshNode OpDrop 0 TUnit hotR [fId] (ArgDrop DropFull) st1
          in goFields sls lRev1 (drId :: pRev) (S dc) sc st2
        Just grp => case grp.entries of
          [] => goFields sls lRev pRev dc sc st
          (_ :: extra) => let (pRev1, st1) = emitExtra extra pRev st in goFields sls lRev pRev1 dc (S sc) st1

||| Shared slow-path prefix in `coldR`: re-emit absorbed `OpDup`s + `OpDrop DropUnshare [xId]`.
public export
emitColdUnsharePrefix : UOpId -> List FieldDupGroup -> RegionId -> EditState -> (List UOpId, EditState)
emitColdUnsharePrefix xId absorbed coldR st0 =
  let (rev1, st1) = foldl (\(r, s), g => goE g.entries r s) ([], st0) absorbed
      (unshId, st2) = freshNode OpDrop 0 TUnit coldR [xId] (ArgDrop DropUnshare) st1
  in (reverse (unshId :: rev1), st2)
  where
    goE : List (UOpId, UOpId) -> List UOpId -> EditState -> (List UOpId, EditState)
    goE [] rev st = (rev, st)
    goE ((fid, _) :: rest) rev st = let (d, s1) = freshNode OpDup 0 TUnit coldR [fid] ArgNone st in goE rest (d :: rev) s1

||| Move `postStmts`, `oldTerm`, dependent floating pure nodes in `curR`, and owned
||| child regions into `joinR`, applying `subst` across `joinR`'s subtree.
public export
moveTailToJoin : RegionId -> RegionId -> List UOpId -> List UOpId -> UOpId ->
                 NatMap UOpId -> EditState -> EditState
moveTailToJoin curR joinR joinParams postStmts oldTerm subst st0 =
  let curPures = filter (\nd => nd.home == curR && opRole nd.op == RolePure) (nmValues st0.nodeMap)
      seed = foldl (\s, u => nsInsert u s) (foldl (\s, k => nsInsert k s) (nsInsert oldTerm nsEmpty) (map Builtin.fst (nmToList subst))) postStmts
      movedPures = fixPures curPures curPures seed
      directKids = concatMap (\u => maybe [] childRegionsOfNode (nmLookup u st0.nodeMap)) (oldTerm :: postStmts)
      st1 = foldl (\st, rid => maybe st (\cr => putRgn ({ parent := Just joinR } cr) st) (nmLookup rid st.rgnMap)) st0 directKids
      subRgns = collectSubtreeRgns (nmValues st1.rgnMap) (nsInsert joinR (nsFromList directKids))
      hasSub = not (nmIsEmpty subst)
      st2 = foldl (\st, nd =>
              let mv = nsMember nd.nodeId movedPures || elem nd.nodeId postStmts || nd.nodeId == oldTerm
                  h1 = if mv then joinR else nd.home; inS = mv || nsMember h1 subRgns
              in if mv || (hasSub && inS)
                   then putNode ({ home := h1, src := if hasSub && inS then remapIds subst nd.src else nd.src } nd) st
                   else st) st1 (nmValues st1.nodeMap)
  in putRgn (MkRegionNode joinR (Just curR) RgnJoin joinParams postStmts oldTerm) st2
  where
    fixPures : List UOpNode -> List UOpNode -> NatSet -> NatSet
    fixPures [] _ s = s
    fixPures (_ :: f) ps s = fixPures f ps (foldl (\a, n => if any (\u => nsMember u a) n.src then nsInsert n.nodeId a else a) s ps)

-- 4. Pass 1: IR-Level Drop Specialization (`specializeDrops`)

record DropSpecPlan where
  constructor MkDropSpecPlan
  dropNodeId, cellId : UOpId; knownTag : KnownTag; preStmts, postStmts : List UOpId
  absorbed : List FieldDupGroup; absorbedIds : NatSet

findDropSpecInRegion : LayoutTable -> EditState -> RegionNode -> Maybe DropSpecPlan
findDropSpecInRegion layouts st rn = go [] rn.stmts
  where
    allRgns : List RegionNode; allRgns = nmValues st.rgnMap
    go : List UOpId -> List UOpId -> Maybe DropSpecPlan
    go _ [] = Nothing
    go preRev (sid :: rest) = case nmLookup sid st.nodeMap of
      Just nd => case (nd.op, nd.arg, nd.src) of
        (OpDrop, ArgDrop DropFull, [xId]) => case inferKnownTag layouts st.nodeMap st.rgnMap allRgns rn.rgnId xId of
          Nothing => go (sid :: preRev) rest
          Just kt =>
            let pre = reverse preRev; (absGrps, absIds) = collectAbsorbedDups layouts st.nodeMap xId kt pre
                hasManaged = any (\sl => isTrackedLayoutTy sl.ty layouts) (ctorFields kt.ctor)
                hasSelf = any (\sl => sl.ty == TSum kt.sumId) (ctorFields kt.ctor)
            in if hasManaged && (not (isNil absGrps) || (not hasSelf && sumKind kt.sumInfo /= Single))
                 then Just (MkDropSpecPlan sid xId kt pre rest absGrps absIds) else go (sid :: preRev) rest
        _ => go (sid :: preRev) rest
      Nothing => go (sid :: preRev) rest

applyDropSpecPlan : LayoutTable -> RegionNode -> DropSpecPlan -> EditState -> (EditState, DropSpecStats)
applyDropSpecPlan layouts rn plan st0 =
  let curR = rn.rgnId
      preAnc = anchorCellFields st0.nodeMap curR plan.cellId plan.knownTag (filter (\u => not (nsMember u plan.absorbedIds)) plan.preStmts)
      existingF = anchoredFieldsOfCell st0.nodeMap plan.cellId plan.knownTag preAnc
      joinR = st0.nextRgn; uniqR = S joinR; sharedR = S uniqR; st1 = { nextRgn := S sharedR } st0
      (joinNd, st2) = freshNode OpJoin 0 TUnit curR [] (ArgRegion joinR) st1
      (uniqNd, st3) = freshNode OpIsUnique 0 TBool curR [plan.cellId] ArgNone st2
      (tokId, hotPfx, deadCnt, savedCnt, st4) = emitHotUnpackPrefix layouts plan.cellId plan.knownTag plan.absorbed existingF uniqR st3
      (tokDrop, st5) = freshNode OpDrop 0 TUnit uniqR [tokId] (ArgDrop DropToken) st4
      (jmpU, st6) = freshNode OpJump 0 TUnit uniqR [] (ArgJump joinR) st5
      st7 = putRgn (MkRegionNode uniqR (Just curR) RgnSwitchArm [] (hotPfx ++ [tokDrop]) jmpU) st6
      (coldPfx, st8) = emitColdUnsharePrefix plan.cellId plan.absorbed sharedR st7
      (jmpS, st9) = freshNode OpJump 0 TUnit sharedR [] (ArgJump joinR) st8
      st10 = putRgn (MkRegionNode sharedR (Just curR) RgnSwitchArm [] coldPfx jmpS) st9
      (swId, st11) = freshNode OpSwitch 0 TUnit curR [uniqNd] (ArgSwitch [(1, uniqR)] sharedR) st10
      st12 = moveTailToJoin curR joinR [] plan.postStmts rn.term nmEmpty st11
      st13 = putRgn ({ stmts := preAnc ++ [joinNd, uniqNd], term := swId } rn) st12
  in (delNodes (nsInsert plan.dropNodeId plan.absorbedIds) st13, MkDropSpecStats 1 savedCnt deadCnt 1 1)

public export
specializeDropsFnWithStats : LayoutTable -> FnGraph -> (FnGraph, DropSpecStats)
specializeDropsFnWithStats layouts fg =
  if isNil fg.nodes || isNil fg.regions then (fg, zeroDropSpecStats)
  else let (stF, stats) = iterate (S (length (filter (\n => n.op == OpDrop && n.arg == ArgDrop DropFull) fg.nodes))) (initEdit fg) zeroDropSpecStats
       in if stats.dropsSpecialized == 0 then (fg, stats) else (materializeFn fg stF, stats)
  where
    findAny : EditState -> List RegionNode -> Maybe (RegionNode, DropSpecPlan)
    findAny _ [] = Nothing
    findAny st (rn :: rs) = maybe (findAny st rs) (\pl => Just (rn, pl)) (findDropSpecInRegion layouts st rn)
    iterate : Nat -> EditState -> DropSpecStats -> (EditState, DropSpecStats)
    iterate Z st acc = (st, acc)
    iterate (S f) st acc = case findAny st (nmValues st.rgnMap) of
      Nothing => (st, acc)
      Just (rn, pl) => let (st1, ds) = applyDropSpecPlan layouts rn pl st in iterate f st1 (addDropSpecStats acc ds)

public export specializeDropsWithStats : LayoutTable -> UIRModule -> (UIRModule, DropSpecStats)
specializeDropsWithStats layouts mod =
  let (fns', st) = foldl (\(fs, acc), fg => let (fg', ds) = specializeDropsFnWithStats layouts fg in (fg' :: fs, addDropSpecStats acc ds)) ([], zeroDropSpecStats) mod.fns
  in ({ fns := reverse fns' } mod, st)

public export specializeDrops : LayoutTable -> UIRModule -> UIRModule
specializeDrops layouts mod = Builtin.fst (specializeDropsWithStats layouts mod)
