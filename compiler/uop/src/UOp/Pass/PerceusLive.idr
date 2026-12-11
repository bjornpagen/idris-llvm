-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Floating heap-read anchoring, operand borrow/consume classification,
||| cross-region extracted-field ownership promotion, and fuel-free
||| Knaster-Tarski backward liveness fixpoint for Perceus.
module UOp.Pass.PerceusLive

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Borrow

%default total

-- Monomorphic total 64-bit chunked Red-Black BitSet keyed by unboxed `Bits64`.
-- Zero interface dictionary overhead, zero `Fin 64` allocation, 64 IDs per word.

public export
data BitSet : Type where
  BSE : BitSet
  BST : RBColor -> BitSet -> Bits64 -> Bits64 -> BitSet -> BitSet

natToB64 : Nat -> Bits64
natToB64 n = cast (cast {to = Integer} n)

b64ToNat : Bits64 -> Nat
b64ToNat b = cast (cast {to = Integer} b)

chunkOf : Nat -> Bits64
chunkOf n = prim__shr_Bits64 (natToB64 n) 6

bitOf : Nat -> Bits64
bitOf n = prim__shl_Bits64 1 (prim__and_Bits64 (natToB64 n) 63)

allBits64 : Bits64
allBits64 = 0xffffffffffffffff

public export
bsEmpty : BitSet
bsEmpty = BSE

public export
bsIsEmpty : BitSet -> Bool
bsIsEmpty BSE = True
bsIsEmpty (BST _ l _ m r) = m == 0 && bsIsEmpty l && bsIsEmpty r

public export
bsMember : Nat -> BitSet -> Bool
bsMember n t = go (chunkOf n) (bitOf n) t
  where
    go : Bits64 -> Bits64 -> BitSet -> Bool
    go _ _ BSE = False
    go c b (BST _ l nc nm r) =
      if c < nc then go c b l
      else if c > nc then go c b r
      else prim__and_Bits64 nm b /= 0

bsBalance : RBColor -> BitSet -> Bits64 -> Bits64 -> BitSet -> BitSet
bsBalance RBBlack (BST RBRed (BST RBRed a x vx b) y vy c) z vz d =
  BST RBRed (BST RBBlack a x vx b) y vy (BST RBBlack c z vz d)
bsBalance RBBlack (BST RBRed a x vx (BST RBRed b y vy c)) z vz d =
  BST RBRed (BST RBBlack a x vx b) y vy (BST RBBlack c z vz d)
bsBalance RBBlack a x vx (BST RBRed (BST RBRed b y vy c) z vz d) =
  BST RBRed (BST RBBlack a x vx b) y vy (BST RBBlack c z vz d)
bsBalance RBBlack a x vx (BST RBRed b y vy (BST RBRed c z vz d)) =
  BST RBRed (BST RBBlack a x vx b) y vy (BST RBBlack c z vz d)
bsBalance col l c m r = BST col l c m r

bsBlacken : BitSet -> BitSet
bsBlacken (BST _ l c m r) = BST RBBlack l c m r
bsBlacken BSE             = BSE

bsOrChunkGo : Bits64 -> Bits64 -> BitSet -> BitSet
bsOrChunkGo c m BSE = BST RBRed BSE c m BSE
bsOrChunkGo c m (BST col l nc nm r) =
  if c < nc then bsBalance col (bsOrChunkGo c m l) nc nm r
  else if c > nc then bsBalance col l nc nm (bsOrChunkGo c m r)
  else BST col l nc (prim__or_Bits64 nm m) r

bsOrChunk : Bits64 -> Bits64 -> BitSet -> BitSet
bsOrChunk c m t = if m == 0 then t else bsBlacken (bsOrChunkGo c m t)

public export
bsInsert : Nat -> BitSet -> BitSet
bsInsert n t = bsOrChunk (chunkOf n) (bitOf n) t

bsClearChunk : Bits64 -> Bits64 -> BitSet -> BitSet
bsClearChunk _ _ BSE = BSE
bsClearChunk c m (BST col l nc nm r) =
  if c < nc then BST col (bsClearChunk c m l) nc nm r
  else if c > nc then BST col l nc nm (bsClearChunk c m r)
  else BST col l nc (prim__and_Bits64 nm (prim__xor_Bits64 m allBits64)) r

public export
bsDelete : Nat -> BitSet -> BitSet
bsDelete n t = bsClearChunk (chunkOf n) (bitOf n) t

public export
bsFromList : List Nat -> BitSet
bsFromList xs = go xs BSE
  where
    go : List Nat -> BitSet -> BitSet
    go [] acc = acc
    go (x :: rest) acc = go rest (bsInsert x acc)

public export
bsRemoveList : List Nat -> BitSet -> BitSet
bsRemoveList [] t = t
bsRemoveList (x :: rest) t = bsRemoveList rest (bsDelete x t)

public export
bsUnion : BitSet -> BitSet -> BitSet
bsUnion BSE b = b
bsUnion a BSE = a
bsUnion a b = go a b
  where
    go : BitSet -> BitSet -> BitSet
    go BSE acc = acc
    go (BST _ l c m r) acc = go r (bsOrChunk c m (go l acc))

public export
bsDiff : BitSet -> BitSet -> BitSet
bsDiff BSE _ = BSE
bsDiff a BSE = a
bsDiff a b = go b a
  where
    go : BitSet -> BitSet -> BitSet
    go BSE acc = acc
    go (BST _ l c m r) acc =
      let acc1 = go l acc
          acc2 = if m == 0 then acc1 else bsClearChunk c m acc1
      in go r acc2

bsToChunks : BitSet -> List (Bits64, Bits64)
bsToChunks t = go t []
  where
    go : BitSet -> List (Bits64, Bits64) -> List (Bits64, Bits64)
    go BSE acc = acc
    go (BST _ l c m r) acc =
      let acc1 = go r acc
          acc2 = if m == 0 then acc1 else (c, m) :: acc1
      in go l acc2

public export
bsInter : BitSet -> BitSet -> BitSet
bsInter BSE _ = BSE
bsInter _ BSE = BSE
bsInter a b = mergeChunks (bsToChunks a) (bsToChunks b) BSE
  where
    mergeChunks : List (Bits64, Bits64) -> List (Bits64, Bits64) -> BitSet -> BitSet
    mergeChunks [] _ acc = acc
    mergeChunks _ [] acc = acc
    mergeChunks xs@((c1, m1) :: r1) ys@((c2, m2) :: r2) acc =
      if c1 < c2 then mergeChunks r1 ys acc
      else if c1 > c2 then mergeChunks xs r2 acc
      else mergeChunks r1 r2 (bsOrChunk c1 (prim__and_Bits64 m1 m2) acc)

public export
bsIntersects : BitSet -> BitSet -> Bool
bsIntersects BSE _ = False
bsIntersects _ BSE = False
bsIntersects a b = scan (bsToChunks a) (bsToChunks b)
  where
    scan : List (Bits64, Bits64) -> List (Bits64, Bits64) -> Bool
    scan [] _ = False
    scan _ [] = False
    scan xs@((c1, m1) :: r1) ys@((c2, m2) :: r2) =
      if c1 < c2 then scan r1 ys
      else if c1 > c2 then scan xs r2
      else if prim__and_Bits64 m1 m2 /= 0 then True
      else scan r1 r2

public export
bsEq : BitSet -> BitSet -> Bool
bsEq a b = eqChunks (bsToChunks a) (bsToChunks b)
  where
    eqChunks : List (Bits64, Bits64) -> List (Bits64, Bits64) -> Bool
    eqChunks [] [] = True
    eqChunks ((c1, m1) :: r1) ((c2, m2) :: r2) = c1 == c2 && m1 == m2 && eqChunks r1 r2
    eqChunks _ _ = False

extractWord : Nat -> Bits64 -> Bits64 -> List Nat -> List Nat
extractWord Z _ _ acc = acc
extractWord (S k) bitNum w acc =
  if w == 0 then acc
  else if prim__and_Bits64 w 0xff == 0 then
    extractWord k (bitNum + 8) (prim__shr_Bits64 w 8) acc
  else
    let rest = extractWord k (bitNum + 1) (prim__shr_Bits64 w 1) acc
    in if prim__and_Bits64 w 1 /= 0 then b64ToNat bitNum :: rest else rest

||| Return all members of `t` in strictly ascending `Nat` order.
public export
bsToList : BitSet -> List Nat
bsToList t = go t []
  where
    go : BitSet -> List Nat -> List Nat
    go BSE acc = acc
    go (BST _ l c m r) acc =
      let acc1 = go r acc
          acc2 = if m == 0 then acc1 else extractWord 64 (prim__shl_Bits64 c 6) m acc1
      in go l acc2

public export
bsAnyMember : List Nat -> BitSet -> Bool
bsAnyMember [] _ = False
bsAnyMember (x :: xs) s = bsMember x s || bsAnyMember xs s

-- Indexed O(log N) view over a `FnGraph`, built once per function / scope.

public export
record FnIndex where
  constructor MkFnIndex
  nodeMap            : NatMap UOpNode
  rgnMap             : NatMap RegionNode
  nodesByRgn         : NatMap (List UOpNode)
  scopeChildren      : NatMap (List RegionId)
  trackedNodes       : BitSet
  trackedNonIm       : BitSet
  baseOwnKind        : NatMap ValOwnKind
  baseViewContainers : NatMap (List UOpId)
  basePromotedLoads  : BitSet
  nextNodeId         : Nat
  nodeCount          : Nat
  rgnCount           : Nat

public export
buildFnParamsMap : UIRModule -> StrMap (List (Ty, OwnershipMode))
buildFnParamsMap mod = go mod.fns smEmpty
  where
    go : List FnGraph -> StrMap (List (Ty, OwnershipMode)) -> StrMap (List (Ty, OwnershipMode))
    go [] acc = acc
    go (fg :: rest) acc = go rest (smInsert fg.fnName fg.params acc)

public export
buildFnIndex : LayoutTable -> FnGraph -> FnIndex
buildFnIndex layouts fg =
  let (nMap, byRgn, trk, trkNI, ok0, vc0, pr0, nxt, nCnt) =
        indexNodes fg.nodes nmEmpty nmEmpty bsEmpty bsEmpty nmEmpty nmEmpty bsEmpty 0 0
      (rMap, rCnt) = indexRgns fg.regions nmEmpty 0
      sCh          = indexChildren (reverse fg.regions) nmEmpty
  in MkFnIndex nMap rMap byRgn sCh trk trkNI ok0 vc0 pr0 nxt nCnt rCnt
  where
    indexNodes : List UOpNode -> NatMap UOpNode -> NatMap (List UOpNode) ->
                 BitSet -> BitSet -> NatMap ValOwnKind -> NatMap (List UOpId) ->
                 BitSet -> Nat -> Nat ->
                 (NatMap UOpNode, NatMap (List UOpNode), BitSet, BitSet,
                  NatMap ValOwnKind, NatMap (List UOpId), BitSet, Nat, Nat)
    indexNodes [] nm byR trk trkNI ok vc pr nxt cnt =
      (nm, byR, trk, trkNI, ok, vc, pr, nxt, cnt)
    indexNodes (nd :: rest) nm byR trk trkNI ok vc pr nxt cnt =
      let nm1    = nmInsert nd.nodeId nd nm
          byR1   = nmCons nd.home nd byR
          isTrk  = isTrackedLayoutTy nd.ty layouts
          trk1   = if isTrk then bsInsert nd.nodeId trk else trk
          trkNI1 = if isTrk && not (isImmortalVal nd) then bsInsert nd.nodeId trkNI else trkNI
          nxt1   = max nxt (S nd.nodeId)
          (ok1, vc1, pr1) =
            if not isTrk || isImmortalVal nd
              then (ok, vc, pr)
              else if nd.op == OpLoad && not (isStrictlyLinearTy nd.ty)
                then (nmInsert nd.nodeId VOOwned ok, vc, bsInsert nd.nodeId pr)
                else case classifyValue nd layouts of
                  VOUnmanaged => (ok, vc, pr)
                  VOBorrowedView =>
                    let vcs = case (nd.op, nd.src) of
                                (OpField,      s :: _)    => [s]
                                (OpArrayIndex, s :: _)    => [s]
                                (OpArrayView,  s :: _)    => [s]
                                (OpGuard,      s :: _)    => [s]
                                (OpCast,       s :: _)    => [s]
                                (OpWhere,      [_, t, f]) => [t, f]
                                _                         => []
                        vc' = if isNil vcs then vc else nmInsert nd.nodeId vcs vc
                    in (nmInsert nd.nodeId VOBorrowedView ok, vc', pr)
                  k => (nmInsert nd.nodeId k ok, vc, pr)
      in indexNodes rest nm1 byR1 trk1 trkNI1 ok1 vc1 pr1 nxt1 (S cnt)

    indexRgns : List RegionNode -> NatMap RegionNode -> Nat -> (NatMap RegionNode, Nat)
    indexRgns [] rm cnt = (rm, cnt)
    indexRgns (rn :: rest) rm cnt = indexRgns rest (nmInsert rn.rgnId rn rm) (S cnt)

    indexChildren : List RegionNode -> NatMap (List RegionId) -> NatMap (List RegionId)
    indexChildren [] ch = ch
    indexChildren (rn :: rest) ch =
      let ch1 = if isIsolatedMemRegion rn.kind then ch
                else case rn.parent of
                  Just p  => nmCons p rn.rgnId ch
                  Nothing => ch
      in indexChildren rest ch1

-- 1. Floating heap-read & tracked-pure anchoring (O(N log N))

insertAtPos : Nat -> a -> List a -> List a
insertAtPos _ x [] = [x]
insertAtPos Z x ys = x :: ys
insertAtPos (S k) x (y :: ys) = y :: insertAtPos k x ys

findPosInList : UOpId -> Nat -> List UOpId -> Maybe Nat
findPosInList _ _ [] = Nothing
findPosInList u idx (x :: xs) = if u == x then Just idx else findPosInList u (S idx) xs

sortNatsFast : List Nat -> List Nat
sortNatsFast xs = map Builtin.fst (nmToList (go xs nmEmpty))
  where
    go : List Nat -> NatMap () -> NatMap ()
    go [] acc = acc
    go (x :: rest) acc = go rest (nmInsert x () acc)

needsAnchoringFast : NatMap UOpNode -> BitSet -> BitSet -> UOpNode -> Bool
needsAnchoringFast nodeMap trackedNodes scheduled nd =
  if bsMember nd.nodeId scheduled then False
  else nd.op == OpField
    || nd.op == OpTag
    || nd.op == OpArrayIndex
    || (nd.op == OpCast && nd.ty == TBig)
    || (opRole nd.op == RolePure && nd.op /= OpConst && bsAnyMember nd.src trackedNodes)

computeAnchorPosFast : Nat -> NatMap UOpNode -> BitSet -> List UOpId -> UOpNode -> Nat
computeAnchorPosFast nodeCount nodeMap inRgnStmts stmts fnd = go (S nodeCount) fnd.src bsEmpty 0
  where
    go : Nat -> List UOpId -> BitSet -> Nat -> Nat
    go _ [] _ pos = pos
    go Z _ _ pos = pos
    go (S fuel) (s :: work) vis pos =
      if bsMember s vis then go fuel work vis pos
      else
        let vis1 = bsInsert s vis
        in if bsMember s inRgnStmts
             then case findPosInList s 0 stmts of
                    Just idx => go fuel work vis1 (max pos (S idx))
                    Nothing  => go fuel work vis1 pos
             else case nmLookup s nodeMap of
                    Just sn =>
                      if opRole sn.op == RolePure
                        then go fuel (sn.src ++ work) vis1 pos
                        else go fuel work vis1 pos
                    Nothing => go fuel work vis1 pos

||| Anchor unscheduled heap-reading pure ops (`OpField`, `OpTag`, `OpArrayIndex`),
||| `TBig` casts, and pure ops with tracked operands into their home region's `stmts`
||| in causal order so Perceus drops containers only after every read completes.
public export
anchorFloatingHeapReads : FnGraph -> LayoutTable -> FnGraph
anchorFloatingHeapReads fg layouts =
  let scheduled = foldl (\acc, rn => foldl (\s, u => bsInsert u s) acc rn.stmts) bsEmpty fg.regions
      (nodeMap, tracked, nCnt) = indexQuick fg.nodes nmEmpty bsEmpty 0
      floatingByRgn = collectFloating nodeMap tracked scheduled fg.nodes nmEmpty
  in if nmIsEmpty floatingByRgn then fg
     else { regions := map (anchorRegion nCnt nodeMap floatingByRgn) fg.regions } fg
  where
    indexQuick : List UOpNode -> NatMap UOpNode -> BitSet -> Nat -> (NatMap UOpNode, BitSet, Nat)
    indexQuick [] nm trk cnt = (nm, trk, cnt)
    indexQuick (nd :: rest) nm trk cnt =
      let nm1  = nmInsert nd.nodeId nd nm
          trk1 = if isTrackedLayoutTy nd.ty layouts then bsInsert nd.nodeId trk else trk
      in indexQuick rest nm1 trk1 (S cnt)

    collectFloating : NatMap UOpNode -> BitSet -> BitSet -> List UOpNode ->
                      NatMap (List UOpId) -> NatMap (List UOpId)
    collectFloating _ _ _ [] acc = acc
    collectFloating nm trk sched (nd :: rest) acc =
      let acc1 = if needsAnchoringFast nm trk sched nd
                   then nmCons nd.home nd.nodeId acc
                   else acc
      in collectFloating nm trk sched rest acc1

    insertAll : Nat -> NatMap UOpNode -> List UOpId -> BitSet -> List UOpId -> List UOpId
    insertAll _ _ [] _ stmts = stmts
    insertAll nCnt nm (fid :: rest) inRgn stmts =
      case nmLookup fid nm of
        Nothing  => insertAll nCnt nm rest inRgn stmts
        Just fnd =>
          let pos = computeAnchorPosFast nCnt nm inRgn stmts fnd
          in insertAll nCnt nm rest (bsInsert fid inRgn) (insertAtPos pos fid stmts)

    anchorRegion : Nat -> NatMap UOpNode -> NatMap (List UOpId) -> RegionNode -> RegionNode
    anchorRegion nCnt nm fltMap rn =
      case nmLookup rn.rgnId fltMap of
        Nothing  => rn
        Just raw =>
          let flt   = sortNatsFast raw
              inRgn = bsFromList rn.stmts
          in { stmts := insertAll nCnt nm flt inRgn rn.stmts } rn

-- 2. Operand borrow/consume classification (ZERO string comparisons for ExtSym!)

public export
record OperandRoles where
  constructor MkOperandRoles
  consumed : List UOpId
  borrowed : List UOpId

collectFloatingPureDepsFast : FnIndex -> BitSet -> UOpId -> List UOpId -> List UOpId
collectFloatingPureDepsFast idx scheduled rootVal acc0 =
  go (S idx.nodeCount) [rootVal] bsEmpty acc0
  where
    pushTracked : List UOpId -> List UOpId -> List UOpId
    pushTracked [] acc = acc
    pushTracked (s :: ss) acc =
      let acc1 = if bsMember s idx.trackedNonIm then s :: acc else acc
      in pushTracked ss acc1

    go : Nat -> List UOpId -> BitSet -> List UOpId -> List UOpId
    go _ [] _ acc = acc
    go Z _ _ acc = acc
    go (S fuel) (cur :: work) seen acc =
      if bsMember cur seen then go fuel work seen acc
      else
        let seen1 = bsInsert cur seen
        in case nmLookup cur idx.nodeMap of
          Nothing => go fuel work seen1 acc
          Just nd =>
            if nd.op == OpParam || bsMember cur scheduled || opRole nd.op /= RolePure
              then go fuel work seen1 acc
              else go fuel (nd.src ++ work) seen1 (pushTracked nd.src acc)

paramModeAt : Nat -> List (Ty, OwnershipMode) -> OwnershipMode
paramModeAt _ [] = Owned
paramModeAt Z ((_, m) :: _) = m
paramModeAt (S k) (_ :: ps) = paramModeAt k ps

public export
classifyNodeOperandsFast : StrMap (List (Ty, OwnershipMode)) -> FnIndex -> BitSet ->
                           UOpNode -> OperandRoles
classifyNodeOperandsFast fnParamsMap idx scheduled nd =
  let (consRev, borRev) =
        case nd.op of
          OpCon       => addAll False nd.src ([], [])
          OpMemoDelay => addAll False nd.src ([], [])
          OpReuse     => case nd.src of
                           (_ :: fs) => addAll False fs ([], [])
                           []        => ([], [])
          OpReset     => addFirst False nd.src ([], [])
          OpDrop      => addFirst False nd.src ([], [])
          OpReturn    => addFirst False nd.src ([], [])
          OpMemoForce =>
            let isBorrow = case nd.arg of ArgMemoForce MemoConsume _ => False; _ => True
            in addFirst isBorrow nd.src ([], [])
          OpHole =>
            case nd.arg of
              ArgHole HoleFill =>
                case nd.src of
                  (_ :: val :: _) => addRole False val ([], [])
                  _               => ([], [])
              _ => addAll True nd.src ([], [])
          OpExchange =>
            case nd.src of
              [a, b, c] => addRole False c (addRole True b (addRole True a ([], [])))
              [a, b]    => addRole True b (addRole True a ([], []))
              _         => addAll True nd.src ([], [])
          OpStrWrite =>
            case nd.src of
              (b :: rest) => addAll True rest (addRole False b ([], []))
              []          => ([], [])
          OpCall =>
            case nd.arg of
              ArgCall _ nm => addByModes (smLookup nm fnParamsMap) 0 nd.src ([], [])
              _            => addAll False nd.src ([], [])
          OpTailCall =>
            case nd.arg of
              ArgCall _ nm => addByModes (smLookup nm fnParamsMap) 0 nd.src ([], [])
              _            => addAll False nd.src ([], [])
          OpExtCall =>
            case nd.arg of
              ArgExtSym sid nm =>
                let mps = case resolveBuiltinSym sid nm of
                            Just bs => Just (builtinExtSym bs).params
                            Nothing => Nothing
                in addByModes mps 0 nd.src ([], [])
              _ => addAll False nd.src ([], [])
          OpJump =>
            case nd.arg of
              ArgJump targetR =>
                let targetModes = case nmLookup targetR idx.rgnMap of
                                    Nothing => []
                                    Just trn => map (\p => case nmLookup p idx.nodeMap of
                                                             Just pn => case pn.arg of
                                                               ArgParamSlot _ m => (pn.ty, m)
                                                               _                => (pn.ty, Owned)
                                                             Nothing => (TUnit, Owned)) trn.params
                in addByModes (Just targetModes) 0 nd.src ([], [])
              _ => ([], [])
          OpLoop => ([], [])
          _      => addAll True nd.src ([], [])
  in MkOperandRoles (reverse consRev) (reverse borRev)
  where
    addRole : Bool -> UOpId -> (List UOpId, List UOpId) -> (List UOpId, List UOpId)
    addRole isBorrow u (cRev, bRev) =
      let (c1, b1) = if bsMember u idx.trackedNonIm
                       then if isBorrow then (cRev, u :: bRev) else (u :: cRev, bRev)
                       else (cRev, bRev)
          b2 = collectFloatingPureDepsFast idx scheduled u b1
      in (c1, b2)

    addAll : Bool -> List UOpId -> (List UOpId, List UOpId) -> (List UOpId, List UOpId)
    addAll _ [] acc = acc
    addAll b (u :: us) acc = addAll b us (addRole b u acc)

    addFirst : Bool -> List UOpId -> (List UOpId, List UOpId) -> (List UOpId, List UOpId)
    addFirst _ [] acc = acc
    addFirst b (u :: _) acc = addRole b u acc

    addByModes : Maybe (List (Ty, OwnershipMode)) -> Nat -> List UOpId ->
                 (List UOpId, List UOpId) -> (List UOpId, List UOpId)
    addByModes _ _ [] acc = acc
    addByModes mps slot (u :: us) acc =
      let isBorrow = case mps of
                       Just ps => paramModeAt slot ps == Borrow
                       Nothing => False
      in addByModes mps (S slot) us (addRole isBorrow u acc)

-- 3. Scope region discovery, ancestor helpers, field promotion & backward liveness

public export
anyScopeAncestorMap : Nat -> NatMap RegionNode -> RegionId -> Bool -> (RegionNode -> Bool) -> Bool
anyScopeAncestorMap rgnCount rgnMap startR includeSelf pred = go (S rgnCount) startR True
  where
    go : Nat -> RegionId -> Bool -> Bool
    go Z _ _ = False
    go (S k) cur first =
      case nmLookup cur rgnMap of
        Nothing => False
        Just rn =>
          if (includeSelf || not first) && pred rn then True
          else if isIsolatedMemRegion rn.kind then False
          else case rn.parent of
            Nothing => False
            Just p  => go k p False

scopeAncestorsSet : Nat -> NatMap RegionNode -> RegionId -> BitSet
scopeAncestorsSet rgnCount rgnMap startR = go (S rgnCount) startR bsEmpty
  where
    go : Nat -> RegionId -> BitSet -> BitSet
    go Z _ acc = acc
    go (S k) cur acc =
      case nmLookup cur rgnMap of
        Nothing => acc
        Just rn =>
          let acc1 = bsInsert cur acc
          in if isIsolatedMemRegion rn.kind then acc1
             else case rn.parent of
               Nothing => acc1
               Just p  => go k p acc1

hasScopeAncestor : Nat -> NatMap RegionNode -> RegionId -> RegionId -> Bool
hasScopeAncestor rgnCount rgnMap startR target =
  anyScopeAncestorMap rgnCount rgnMap startR True (\a => a.rgnId == target)

public export
record PerceusScope where
  constructor MkPerceusScope
  scopeRoot          : RegionId
  scopeRgns          : List RegionId
  scopeSet           : BitSet
  nodeCount          : Nat
  ownKindMap         : NatMap ValOwnKind
  viewContainersMap  : NatMap (List UOpId)
  promotedFieldOwned : BitSet
  scheduled          : BitSet
  rolesMap           : NatMap OperandRoles
  liveInMap          : NatMap BitSet

public export
scopeOwnKind : PerceusScope -> UOpId -> ValOwnKind
scopeOwnKind sc u = fromMaybe VOUnmanaged (nmLookup u sc.ownKindMap)

public export
scopeViewContainers : PerceusScope -> UOpId -> List UOpId
scopeViewContainers sc u = fromMaybe [] (nmLookup u sc.viewContainersMap)

public export
scopeLiveIn : PerceusScope -> RegionId -> BitSet
scopeLiveIn sc r = fromMaybe bsEmpty (nmLookup r sc.liveInMap)

public export
scopeRoles : PerceusScope -> UOpId -> OperandRoles
scopeRoles sc u = fromMaybe (MkOperandRoles [] []) (nmLookup u sc.rolesMap)

public export
markLive : PerceusScope -> BitSet -> UOpId -> BitSet
markLive sc live0 rootVal = go (S sc.nodeCount) [rootVal] live0
  where
    go : Nat -> List UOpId -> BitSet -> BitSet
    go _ [] live = live
    go Z _ live = live
    go (S fuel) (cur :: work) live =
      if scopeOwnKind sc cur == VOUnmanaged || bsMember cur live
        then go fuel work live
        else go fuel (scopeViewContainers sc cur ++ work) (bsInsert cur live)

public export
markRoles : PerceusScope -> OperandRoles -> BitSet -> BitSet
markRoles sc roles live0 =
  let l1 = foldl (markLive sc) live0 roles.consumed
  in foldl (markLive sc) l1 roles.borrowed

public export
unionChildMinusParams : NatMap RegionNode -> PerceusScope -> RegionId -> BitSet -> BitSet
unionChildMinusParams rgnMap sc childR live0 =
  if not (bsMember childR sc.scopeSet) then live0
  else let u1 = bsUnion (scopeLiveIn sc childR) live0
       in case nmLookup childR rgnMap of
            Nothing  => u1
            Just crn => bsRemoveList crn.params u1

public export
stepBackwardStmt : NatMap UOpNode -> NatMap RegionNode -> PerceusScope -> UOpId ->
                   BitSet -> BitSet
stepBackwardStmt nodeMap rgnMap sc sid live0 =
  let live1 = bsDelete sid live0
  in case nmLookup sid nodeMap of
       Nothing => live1
       Just sn =>
         let live2 = case (sn.op, sn.arg) of
                       (OpArrayBuild, ArgArrayBuild _ bR) => unionChildMinusParams rgnMap sc bR live1
                       (OpRange,      ArgRange _ bR)      => unionChildMinusParams rgnMap sc bR live1
                       (OpReduce,     ArgReduce _ bR)     => unionChildMinusParams rgnMap sc bR live1
                       _                                  => live1
             roles = scopeRoles sc sid
         in markRoles sc roles live2

public export
computeTermLive : NatMap UOpNode -> NatMap RegionNode -> PerceusScope -> RegionNode -> BitSet
computeTermLive nodeMap rgnMap sc rn =
  case nmLookup rn.term nodeMap of
    Nothing => bsEmpty
    Just tn =>
      let live0 = case (tn.op, tn.arg) of
                    (OpSwitch, ArgSwitch arms defR) =>
                      foldl (\acc, r => if bsMember r sc.scopeSet then bsUnion (scopeLiveIn sc r) acc else acc)
                            bsEmpty (defR :: map Builtin.snd arms)
                    (OpWait, ArgWait resR canR) =>
                      foldl (\acc, r => if bsMember r sc.scopeSet then bsUnion (scopeLiveIn sc r) acc else acc)
                            bsEmpty [resR, canR]
                    (OpJump, ArgJump targetR) =>
                      unionChildMinusParams rgnMap sc targetR bsEmpty
                    _ => bsEmpty
          roles = scopeRoles sc rn.term
      in markRoles sc roles live0

-- Discover all non-isolated regions inside `scopeRoot` in O(|scope| log R)

discoverScopeRgnsFast : FnIndex -> RegionId -> (List RegionId, BitSet)
discoverScopeRgnsFast idx rootR = go (S idx.rgnCount) [rootR] [] bsEmpty
  where
    go : Nat -> List RegionId -> List RegionId -> BitSet -> (List RegionId, BitSet)
    go _ [] accRev seen = (reverse accRev, seen)
    go Z _ accRev seen = (reverse accRev, seen)
    go (S fuel) (r :: work) accRev seen =
      if bsMember r seen then go fuel work accRev seen
      else
        let children = fromMaybe [] (nmLookup r idx.scopeChildren)
        in go fuel (children ++ work) (r :: accRev) (bsInsert r seen)

-- Reusable constructor predicate for field promotion

reusableConSumId : UOpNode -> Maybe Nat
reusableConSumId nd =
  case (nd.op, nd.arg) of
    (OpCon, ArgCon sid _ 0) => if not (isStaticCellFlag nd.flags) then Just sid else Nothing
    _                       => Nothing

-- Precomputed per-scope region summaries for O((N+R) log N) field promotion

record ScopePromoteInfo where
  constructor MkScopePromoteInfo
  rgnHasCall   : BitSet
  rgnConSums   : NatMap (List Nat)
  useRgnsByVal : NatMap BitSet
  rgnOutTgts   : NatMap (List RegionId)

regionOutTargetsFast : NatMap UOpNode -> RegionNode -> List RegionId
regionOutTargetsFast nodeMap rn =
  let stmtTgts = goStmts rn.stmts []
      termTgts = case nmLookup rn.term nodeMap of
                   Just tn => case (tn.op, tn.arg) of
                     (OpJump,   ArgJump tR)          => [tR]
                     (OpSwitch, ArgSwitch arms defR) => defR :: map Builtin.snd arms
                     (OpWait,   ArgWait resR canR)   => [resR, canR]
                     (OpLoop,   ArgRegion bR)        => [bR]
                     _ => []
                   Nothing => []
  in stmtTgts ++ termTgts
  where
    goStmts : List UOpId -> List RegionId -> List RegionId
    goStmts [] acc = reverse acc
    goStmts (s :: ss) acc =
      let acc1 = case nmLookup s nodeMap of
                   Just sn => case (sn.op, sn.arg) of
                     (OpArrayBuild, ArgArrayBuild _ bR) => bR :: acc
                     (OpRange,      ArgRange _ bR)      => bR :: acc
                     (OpReduce,     ArgReduce _ bR)     => bR :: acc
                     _ => acc
                   Nothing => acc
      in goStmts ss acc1

insertUseRgn : RegionId -> UOpId -> NatMap BitSet -> NatMap BitSet
insertUseRgn hr u m =
  let prev = fromMaybe bsEmpty (nmLookup u m)
  in nmInsert u (bsInsert hr prev) m

buildScopePromoteInfo : FnIndex -> List RegionId -> ScopePromoteInfo
buildScopePromoteInfo idx scopeRgns =
  let (hasCall, conSums, useRgns, outTgts) = scanRgns scopeRgns bsEmpty nmEmpty nmEmpty nmEmpty
  in MkScopePromoteInfo hasCall conSums useRgns outTgts
  where
    addSrcUses : RegionId -> List UOpId -> NatMap BitSet -> NatMap BitSet
    addSrcUses _ [] acc = acc
    addSrcUses hr (s :: ss) acc = addSrcUses hr ss (insertUseRgn hr s acc)

    scanNodes : List UOpNode -> BitSet -> NatMap (List Nat) -> NatMap BitSet ->
                (BitSet, NatMap (List Nat), NatMap BitSet)
    scanNodes [] hc cs ur = (hc, cs, ur)
    scanNodes (nd :: rest) hc cs ur =
      let hc1 = if nd.op == OpCall then bsInsert nd.home hc else hc
          cs1 = case reusableConSumId nd of
                  Just sid => nmCons nd.home sid cs
                  Nothing  => cs
          ur1 = addSrcUses nd.home nd.src ur
      in scanNodes rest hc1 cs1 ur1

    scanRgns : List RegionId -> BitSet -> NatMap (List Nat) -> NatMap BitSet ->
               NatMap (List RegionId) ->
               (BitSet, NatMap (List Nat), NatMap BitSet, NatMap (List RegionId))
    scanRgns [] hc cs ur ot = (hc, cs, ur, ot)
    scanRgns (r :: rs) hc cs ur ot =
      let rNodes = fromMaybe [] (nmLookup r idx.nodesByRgn)
          (hc1, cs1, ur1) = scanNodes rNodes hc cs ur
          ot1 = case nmLookup r idx.rgnMap of
                  Just rn => nmInsert r (regionOutTargetsFast idx.nodeMap rn) ot
                  Nothing => ot
      in scanRgns rs hc1 cs1 ur1 ot1

collectDescRgns : FnIndex -> RegionId -> (List RegionId, BitSet)
collectDescRgns idx r =
  let initCh = fromMaybe [] (nmLookup r idx.scopeChildren)
  in go (S idx.rgnCount) initCh [] bsEmpty
  where
    go : Nat -> List RegionId -> List RegionId -> BitSet -> (List RegionId, BitSet)
    go _ [] accRev seen = (reverse accRev, seen)
    go Z _ accRev seen = (reverse accRev, seen)
    go (S fuel) (cur :: work) accRev seen =
      if cur == r || bsMember cur seen then go fuel work accRev seen
      else
        let ch = fromMaybe [] (nmLookup cur idx.scopeChildren)
        in go fuel (ch ++ work) (cur :: accRev) (bsInsert cur seen)

collectForwardAndLoopsFast : FnIndex -> ScopePromoteInfo -> BitSet -> RegionId ->
                             (List RegionId, BitSet, List RegionId)
collectForwardAndLoopsFast idx pInfo scopeSet r =
  let ancOfR = scopeAncestorsSet idx.rgnCount idx.rgnMap r
      (descRgns, descSet) = collectDescRgns idx r
      initTgts = fromMaybe [] (nmLookup r pInfo.rgnOutTgts)
      (work0, fwd0, loops0) = classifyTgts ancOfR initTgts descRgns descSet bsEmpty
      (fwdAll, loopsAll) = expand (S idx.rgnCount) ancOfR work0 fwd0 loops0
  in (descRgns, fwdAll, bsToList loopsAll)
  where
    classifyTgts : BitSet -> List RegionId -> List RegionId -> BitSet -> BitSet ->
                   (List RegionId, BitSet, BitSet)
    classifyTgts _ [] work fwd loops = (work, fwd, loops)
    classifyTgts ancOfR (t :: ts) work fwd loops =
      if not (bsMember t scopeSet) || t == r || bsMember t fwd
        then classifyTgts ancOfR ts work fwd loops
        else case nmLookup t idx.rgnMap of
          Nothing  => classifyTgts ancOfR ts work fwd loops
          Just trn =>
            if trn.kind == RgnLoop && bsMember t ancOfR
              then classifyTgts ancOfR ts work fwd (bsInsert t loops)
              else classifyTgts ancOfR ts (t :: work) (bsInsert t fwd) loops

    expand : Nat -> BitSet -> List RegionId -> BitSet -> BitSet -> (BitSet, BitSet)
    expand _ _ [] fwd loops = (fwd, loops)
    expand Z _ _ fwd loops = (fwd, loops)
    expand (S fuel) ancOfR (cur :: work) fwd loops =
      let tgts = fromMaybe [] (nmLookup cur pInfo.rgnOutTgts)
          (work1, fwd1, loops1) = classifyTgts ancOfR tgts work fwd loops
      in expand fuel ancOfR work1 fwd1 loops1

-- Promote extracted fields of owned containers when a same-sum Con or Call follows

promoteFieldsInScope : FnIndex -> List RegionId -> BitSet ->
                       (NatMap ValOwnKind, NatMap (List UOpId), BitSet) ->
                       (NatMap ValOwnKind, NatMap (List UOpId), BitSet)
promoteFieldsInScope idx scopeRgns scopeSet initSt =
  let pInfo = buildScopePromoteInfo idx scopeRgns
  in foldl (promoteInRegion pInfo) initSt scopeRgns
  where
    hasCandidateField : NatMap ValOwnKind -> List UOpId -> Bool
    hasCandidateField _ [] = False
    hasCandidateField okMap (s :: ss) =
      if fromMaybe VOUnmanaged (nmLookup s okMap) == VOBorrowedView
        then case nmLookup s idx.nodeMap of
               Just sn =>
                 if sn.op == OpField && not (isStrictlyLinearTy sn.ty)
                   then True
                   else hasCandidateField okMap ss
               Nothing => hasCandidateField okMap ss
        else hasCandidateField okMap ss

    -- One backward scan over `rn.stmts` builds ascending call indices, ascending
    -- per-sum reusable Con indices, and max statement-index use per operand.
    scanStmtsBack : Nat -> List UOpId -> NatMap Nat -> List Nat -> NatMap (List Nat) ->
                    (NatMap Nat, List Nat, NatMap (List Nat))
    scanStmtsBack _ [] lastUse calls cons = (lastUse, calls, cons)
    scanStmtsBack j (sid :: revRest) lastUse calls cons =
      let (lu1, calls1, cons1) =
            case nmLookup sid idx.nodeMap of
              Nothing => (lastUse, calls, cons)
              Just nd =>
                let lu'    = recordSrcs j nd.src lastUse
                    calls' = if nd.op == OpCall then j :: calls else calls
                    cons'  = case reusableConSumId nd of
                               Just sumId => nmCons sumId j cons
                               Nothing    => cons
                in (lu', calls', cons')
      in case j of
           Z    => (lu1, calls1, cons1)
           S j' => scanStmtsBack j' revRest lu1 calls1 cons1
      where
        recordSrcs : Nat -> List UOpId -> NatMap Nat -> NatMap Nat
        recordSrcs _ [] m = m
        recordSrcs curJ (u :: us) m =
          let m1 = case nmLookup u m of
                     Just _  => m
                     Nothing => nmInsert u curJ m
          in recordSrcs curJ us m1

    dropLE : Nat -> List Nat -> List Nat
    dropLE _ [] = []
    dropLE bound (x :: xs) = if x <= bound then dropLE bound xs else x :: xs

    promoteInRegion : ScopePromoteInfo ->
                      (NatMap ValOwnKind, NatMap (List UOpId), BitSet) ->
                      RegionId ->
                      (NatMap ValOwnKind, NatMap (List UOpId), BitSet)
    promoteInRegion pInfo st0@(okMap0, _, _) r =
      case nmLookup r idx.rgnMap of
        Nothing => st0
        Just rn =>
          if isNil rn.stmts || not (hasCandidateField okMap0 rn.stmts) then st0
          else
            let (descRgns, fwdSet, backLoops) = collectForwardAndLoopsFast idx pInfo scopeSet r
                descHasCall = any (\cr => bsMember cr pInfo.rgnHasCall) descRgns
                descConSums = foldl (\acc, cr => foldl (\s, sid => bsInsert sid s) acc (fromMaybe [] (nmLookup cr pInfo.rgnConSums)))
                                    bsEmpty descRgns
                stmtLen = length rn.stmts
                (lastUse, callsAsc, consAsc) =
                  case stmtLen of
                    Z    => (nmEmpty, [], nmEmpty)
                    S k  => scanStmtsBack k (reverse rn.stmts) nmEmpty [] nmEmpty
                termUses = case nmLookup rn.term idx.nodeMap of
                             Just tn => bsFromList tn.src
                             Nothing => bsEmpty
                usedAtOrAfter : Nat -> UOpId -> Bool
                usedAtOrAfter startIdx val =
                  let inStmts = case nmLookup val lastUse of
                                  Just maxJ => maxJ >= startIdx
                                  Nothing   => False
                  in if inStmts then True
                     else if bsMember val termUses then True
                     else
                       let uRgns = fromMaybe bsEmpty (nmLookup val pInfo.useRgnsByVal)
                       in if bsIntersects uRgns fwdSet then True
                          else if isNil backLoops then False
                          else
                            let uRgnList = bsToList uRgns
                            in any (\lp =>
                                      case nmLookup val idx.nodeMap of
                                        Just vnd =>
                                          if hasScopeAncestor idx.rgnCount idx.rgnMap vnd.home lp then False
                                          else any (\cr => hasScopeAncestor idx.rgnCount idx.rgnMap cr lp) uRgnList
                                        Nothing => False) backLoops
            in stepStmts stmtLen descHasCall descConSums usedAtOrAfter 0 callsAsc consAsc rn.stmts st0
      where
        stepStmts : Nat -> Bool -> BitSet -> (Nat -> UOpId -> Bool) ->
                    Nat -> List Nat -> NatMap (List Nat) -> List UOpId ->
                    (NatMap ValOwnKind, NatMap (List UOpId), BitSet) ->
                    (NatMap ValOwnKind, NatMap (List UOpId), BitSet)
        stepStmts _ _ _ _ _ _ _ [] st = st
        stepStmts stmtLen dCall dConSums usedAfter curIdx callsCur consMap (fid :: rest) (okMap, vcMap, prom) =
          let callsNext = dropLE curIdx callsCur
              (nextSt, consMap1) =
                if fromMaybe VOUnmanaged (nmLookup fid okMap) /= VOBorrowedView
                  then ((okMap, vcMap, prom), consMap)
                  else case nmLookup fid idx.nodeMap of
                    Just fnd =>
                      case (fnd.op, fnd.src) of
                        (OpField, cid :: _) =>
                          if isStrictlyLinearTy fnd.ty ||
                             fromMaybe VOUnmanaged (nmLookup cid okMap) /= VOOwned
                            then ((okMap, vcMap, prom), consMap)
                            else
                              let cSum = case nmLookup cid idx.nodeMap of
                                           Just cnd => case cnd.ty of TSum s => Just s; _ => Nothing
                                           Nothing  => Nothing
                                  (mFirstCon, consMap') =
                                    case cSum of
                                      Nothing  => (Nothing, consMap)
                                      Just sid =>
                                        let trimmed = dropLE curIdx (fromMaybe [] (nmLookup sid consMap))
                                            mHit = case trimmed of
                                                     (x :: _) => Just x
                                                     []       => Nothing
                                        in (mHit, nmInsert sid trimmed consMap)
                                  mFirstCall = case callsNext of
                                                 (x :: _) => Just x
                                                 []       => Nothing
                                  pCon = case mFirstCon of
                                           Just fc => usedAfter fc fid && not (usedAfter fc cid)
                                           Nothing => False
                                  pCall = case mFirstCall of
                                            Just fcl =>
                                              (usedAfter fcl fid && not (usedAfter fcl cid)) ||
                                              (usedAfter (S fcl) fid && not (usedAfter (S fcl) cid))
                                            Nothing => False
                                  dCon = case cSum of
                                           Just sid => bsMember sid dConSums
                                           Nothing  => False
                                  pDesc = (dCall || dCon) &&
                                          usedAfter stmtLen fid &&
                                          not (usedAfter stmtLen cid)
                              in if pCon || pCall || pDesc
                                   then ((nmInsert fid VOOwned okMap, nmInsert fid [] vcMap, bsInsert fid prom), consMap')
                                   else ((okMap, vcMap, prom), consMap')
                        _ => ((okMap, vcMap, prom), consMap)
                    Nothing => ((okMap, vcMap, prom), consMap)
          in stepStmts stmtLen dCall dConSums usedAfter (S curIdx) callsNext consMap1 rest nextSt

-- Precompute `OperandRoles` once per statement & terminator in scope

buildScopeRolesMap : StrMap (List (Ty, OwnershipMode)) -> FnIndex -> BitSet ->
                     List RegionId -> NatMap OperandRoles
buildScopeRolesMap fnParamsMap idx scheduled scopeRgns = foldl addRegion nmEmpty scopeRgns
  where
    addNode : NatMap OperandRoles -> UOpId -> NatMap OperandRoles
    addNode acc u =
      case nmLookup u idx.nodeMap of
        Nothing => acc
        Just nd => nmInsert u (classifyNodeOperandsFast fnParamsMap idx scheduled nd) acc

    addRegion : NatMap OperandRoles -> RegionId -> NatMap OperandRoles
    addRegion acc r =
      case nmLookup r idx.rgnMap of
        Nothing => acc
        Just rn => addNode (foldl addNode acc rn.stmts) rn.term

-- Fuel-free Knaster-Tarski backward liveness fixpoint (bottom-up over BitSet)

computeLiveInFixpoint : FnIndex -> PerceusScope -> PerceusScope
computeLiveInFixpoint idx sc0 =
  let revRgns = reverse sc0.scopeRgns
      bound   = S (length sc0.scopeRgns * S idx.nodeCount)
  in iter bound revRgns sc0
  where
    stepOneRegion : PerceusScope -> RegionId -> (PerceusScope, Bool)
    stepOneRegion sc r =
      case nmLookup r idx.rgnMap of
        Nothing => (sc, False)
        Just rn =>
          let live0 = computeTermLive idx.nodeMap idx.rgnMap sc rn
              live1 = foldl (\acc, sid => stepBackwardStmt idx.nodeMap idx.rgnMap sc sid acc) live0 (reverse rn.stmts)
              live2 = bsRemoveList rn.params live1
              prev  = scopeLiveIn sc r
          in if bsEq live2 prev
               then (sc, False)
               else ({ liveInMap := nmInsert r live2 sc.liveInMap } sc, True)

    stepAll : PerceusScope -> List RegionId -> Bool -> (PerceusScope, Bool)
    stepAll sc [] ch = (sc, ch)
    stepAll sc (r :: rs) ch =
      let (sc1, ch1) = stepOneRegion sc r
      in stepAll sc1 rs (ch || ch1)

    iter : Nat -> List RegionId -> PerceusScope -> PerceusScope
    iter Z _ sc = sc
    iter (S k) rgns sc =
      let (sc1, changed) = stepAll sc rgns False
      in if changed then iter k rgns sc1 else sc1

||| Full scope analysis using prebuilt `FnIndex` and `fnParamsMap`:
||| scope region discovery, `OpLoad` + cross-region `OpField` ownership promotion,
||| view-container tracking, cached operand roles, and backward liveness fixpoint.
public export
analyzePerceusScopeFast : StrMap (List (Ty, OwnershipMode)) -> FnIndex ->
                          RegionId -> PerceusScope
analyzePerceusScopeFast fnParamsMap idx scopeRoot =
  let (scopeRgns, scopeSet) = discoverScopeRgnsFast idx scopeRoot
      scheduled = foldl (\acc, r => case nmLookup r idx.rgnMap of
                                      Just rn => foldl (\s, u => bsInsert u s) acc rn.stmts
                                      Nothing => acc) bsEmpty scopeRgns
      (ok1, vc1, prom1) = promoteFieldsInScope idx scopeRgns scopeSet
                            (idx.baseOwnKind, idx.baseViewContainers, idx.basePromotedLoads)
      rMap = buildScopeRolesMap fnParamsMap idx scheduled scopeRgns
      scInit = MkPerceusScope scopeRoot scopeRgns scopeSet idx.nodeCount ok1 vc1 prom1 scheduled rMap nmEmpty
  in computeLiveInFixpoint idx scInit
