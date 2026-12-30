-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared flat O(1) `Linear.ST` graph tables, cycle-detecting chain/region
||| resolvers, dense ID packing, call-graph SCC/reachability, and detached
||| function partitioning.
module UOp.Pass.Graph

import Array
import public Control.Monad.Identity
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.STTables
import UOp.Props
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- ---------------------------------------------------------------------------
-- Capture classification, list, region, and node helpers
-- ---------------------------------------------------------------------------

public export data CaptureClass = PureCap | ManagedCap | LinearCap

public export
Eq CaptureClass where
  PureCap == PureCap = True
  ManagedCap == ManagedCap = True
  LinearCap == LinearCap = True
  _ == _ = False

public export
classifyCapture : (Ty, OwnershipMode) -> CaptureClass
classifyCapture (ty, mode) =
  if mode == Unique || isStrictlyLinearTy ty then LinearCap
  else if isManagedTy ty then ManagedCap
  else PureCap

public export
anyList, allList : (a -> Bool) -> List a -> Bool
anyList _ [] = False
anyList p (x :: xs) = p x || anyList p xs
allList _ [] = True
allList p (x :: xs) = p x && allList p xs

public export
allListST : (a -> ST s Bool) -> List a -> ST s Bool
allListST _ [] = pure True
allListST p (x :: xs) = p x >>= \ok => ifST ok (allListST p xs) (pure False)

public export
anyListST : (a -> ST s Bool) -> List a -> ST s Bool
anyListST _ [] = pure False
anyListST p (x :: xs) = p x >>= \found => ifST found (pure True) (anyListST p xs)

public export
filterListST : (a -> ST s Bool) -> List a -> ST s (List a)
filterListST p xs = map reverse $ foldListST
  (\acc, x => map (\k => if k then x :: acc else acc) (p x)) [] xs

finishMapST : (List b -> c) -> (a -> ST s (Maybe b)) -> List b -> List a -> ST s (Maybe c)
finishMapST done _ rev [] = pure (Just (done rev))
finishMapST done f rev (x :: xs) = do
  Just y <- f x | Nothing => pure Nothing
  finishMapST done f (y :: rev) xs

public export
mapStrictST : (a -> ST s (Maybe b)) -> List a -> ST s (Maybe (List b))
mapStrictST f = finishMapST reverse f []

revCheckedST : (a -> ST s (Either e b)) -> List b -> List a -> ST s (Either e (List b))
revCheckedST _ out [] = pure (Right out)
revCheckedST f out (x :: xs) = do
  Right y <- f x | Left err => pure (Left err)
  revCheckedST f (y :: out) xs

export
mapCheckedST : (a -> ST s (Either e b)) -> List a -> ST s (Either e (List b))
mapCheckedST f xs = map (map reverse) (revCheckedST f [] xs)

export
orMissing : (k -> e) -> (k -> ST s (Maybe a)) -> k -> ST s (Either e a)
orMissing missing find key = map (maybe (Left (missing key)) Right) (find key)

public export setNth : Nat -> a -> List a -> List a
setNth _ _ [] = []
setNth Z v (_ :: xs) = v :: xs
setNth (S k) v (x :: xs) = x :: setNth k v xs

public export removeAt : Nat -> List a -> List a
removeAt _ [] = []
removeAt Z (_ :: xs) = xs
removeAt (S k) (x :: xs) = x :: removeAt k xs

public export findStmtIdx : UOpId -> List UOpId -> Maybe Nat
findStmtIdx target = go 0 where
  go : Nat -> List UOpId -> Maybe Nat
  go _ [] = Nothing
  go i (x :: rest) = if x == target then Just i else go (S i) rest

public export replaceNode : UOpNode -> List UOpNode -> List UOpNode
replaceNode nd = map (\x => if x.nodeId == nd.nodeId then nd else x)

public export replaceRegion : RegionNode -> List RegionNode -> List RegionNode
replaceRegion rn = map (\x => if x.rgnId == rn.rgnId then rn else x)

public export freshArgs : Bound Definitions -> List (Ty, OwnershipMode) -> List BlockArg
freshArgs _ [] = []
freshArgs end ((t, m) :: rest) =
  let (u, next) = allot end in MkBlockArg u t m :: freshArgs next rest

public export extentLiteralVal : UOpNode -> Maybe Integer
extentLiteralVal nd = case nd.instr of
  InstConst (CBits W64 Signed raw) => Just (interpBits W64 Signed raw)
  _ => Nothing

public export allNonNegExtentsM : Monad m => (UOpId -> m (Maybe Integer)) -> List UOpId -> m Bool
allNonNegExtentsM _ [] = pure True
allNonNegExtentsM upper (u :: us) = do
  Just k <- upper u | Nothing => pure False
  if k < 0 then pure False else allNonNegExtentsM upper us

public export fitsExtentsM : Monad m => (UOpId -> m (Maybe Integer)) -> Integer -> List UOpId -> m Bool
fitsExtentsM _ capacity [] = pure (capacity > 0)
fitsExtentsM upper capacity (u :: us) = do
  Just k <- upper u | Nothing => pure False
  if k < 0 then pure False
    else if k == 0 then allNonNegExtentsM upper us
    else if k > capacity then pure False
    else fitsExtentsM upper (capacity `div` k) us

public export fitsExtents : (UOpId -> Maybe Integer) -> Integer -> List UOpId -> Bool
fitsExtents upper capacity exts = runIdentity (fitsExtentsM (Id . upper) capacity exts)

export appendRegion : RegionNode -> RegionNode -> RegionNode
appendRegion a b =
  let shift = length a.stmts
  in { stmts := a.stmts ++ b.stmts, decls := a.decls ++ map (\(i, k) => (shift + i, k)) b.decls, term := b.term } a

export splitAtStatement : Nat -> RegionNode -> (RegionNode, RegionNode)
splitAtStatement i r =
  let (before, rest) = splitAt i r.stmts
      (left, right) = span (\(j, _) => j <= i) r.decls
  in ({ stmts := before, decls := left } r,
      { stmts := drop 1 rest, decls := map (\(j, k) => (minus j (S i), k)) right } r)

export spliceRegion : Nat -> RegionNode -> RegionNode -> RegionNode
spliceRegion i middle r = let (before, after) = splitAtStatement i r in appendRegion before (appendRegion middle after)

public export isNoClauseCrash : UOpNode -> Bool
isNoClauseCrash nd = case nd.instr of InstCrash CrashNoClauseMatched _ => True; _ => False

public export isBlockOp : Op -> Bool
isBlockOp op = elem op
  [ OpRange, OpReduce, OpAlloc, OpArrayBuild, OpArrayUpdate, OpLambda, OpApply
  , OpMemoDelay, OpHole, OpFrameOp, OpDup, OpDrop, OpReset, OpReuse, OpIsUnique, OpSync ]

public export isCallNode : UOpNode -> Bool
isCallNode = isJust . directCall

public export matchConOrAtom : UOpNode -> Maybe (Nat, Nat)
matchConOrAtom nd = case nd.instr of
  InstCon _ _ (OpenFields _ _) => Nothing
  InstCon sid cid _ => Just (sid, cid)
  InstConst (CAtom sid cid) => Just (sid, cid)
  _ => Nothing

export independentValue : Ty -> Bool
independentValue ty = not (isManagedTy ty || isStrictlyLinearTy ty)

export switchConstKey : UOpNode -> Maybe Integer
switchConstKey nd = case nd.instr of InstConst c => switchKey c; _ => Nothing

public export mkUnitTombstoneNode : UOpId -> RegionId -> UOpNode
mkUnitTombstoneNode nid home = (mkPureNode nid TUnit home [] (InstConst CUnit)).node

public export mkConstNode : UOpId -> RegionId -> ConstVal -> UOpNode
mkConstNode nid home cv = (mkPureNode nid (constTy cv) home [] (InstConst cv)).node

export knownTag : UOpNode -> Nat -> UOpNode
knownTag nd cid = mkConstNode nd.nodeId nd.home (CBits W32 Unsigned (cast cid))

export reparentRegion : Maybe RegionId -> RegionNode -> RegionNode
reparentRegion par r = { parent := par } r

export movedHome : STMap RegionId s RegionId -> RegionId -> ST s RegionId
movedHome moves r = lookupNatMapOr moves r r

export movedParent : STMap RegionId s RegionId -> RegionNode -> ST s RegionNode
movedParent moves rn = do
  let Just p = rn.parent | Nothing => pure rn
  Just owner <- lookupST moves p | Nothing => pure rn
  pure (reparentRegion (Just owner) rn)

export spliceArm : STMap RegionId s RegionId -> STMap RegionId s RegionNode ->
                   RegionId -> RegionId -> ST s (Maybe (List SpineItem, UOpId))
spliceArm moves regions into arm = do
  Just r <- lookupST regions arm | Nothing => pure Nothing
  let Just p = r.parent | Nothing => pure Nothing
  owner <- movedHome moves p
  let True = arm /= into && null r.args && owner == into | False => pure Nothing
  let Right body = orderedSpine r | Left _ => pure Nothing
  insertST moves arm into
  deleteST regions arm
  pure (Just (body, r.term))

export exposedRoot : List1 FnId -> FnGraph -> Bool
exposedRoot roots f = elem f.fnId roots

export indexFnsST : UIRModule -> ST s (STMap FnId s FnGraph)
indexFnsST m = fromListNatMap m.nextFn (map (\f => (f.fnId, f)) m.fns)

export targetsST : List UOpNode -> (FnId -> ST s ()) -> ST s ()
targetsST ns visit = forEachST ns (\n => whenJustST (directCall n) (visit . (.callee)))

export moduleLabels : UIRModule -> SortedSet String
moduleLabels m = fromList (map (.fnName) m.fns)

export freshLabel : SortedSet String -> String -> String
freshLabel used stem = if contains stem used then pick (length (SortedSet.toList used)) 1 else stem where
  pick : Nat -> Nat -> String
  pick Z k = stem ++ "_" ++ show k
  pick (S rest) k = let label = stem ++ "_" ++ show k in if contains label used then pick rest (S k) else label

-- ---------------------------------------------------------------------------
-- Cycle-detecting path-compressing representative/substitution resolver
-- ---------------------------------------------------------------------------

export
resolveChainST : Bound space -> STMap (Id space) s (Id space) -> STSet (Id space) s ->
                 (Id space -> ST s Bool) -> Id space -> ST s (Either (Id space) (Id space))
resolveChainST cap substs vis survives start = go cap.size [] start where
  finishRoot : List (Id space) -> Id space -> ST s (Either (Id space) (Id space))
  finishRoot path root = do
    alive <- survives root
    whenST alive (forEachST path (\x => insertNatMap substs x root))
    forEachST (root :: path) (clearBitST vis)
    pure (if alive then Right root else Left root)
  go : Nat -> List (Id space) -> Id space -> ST s (Either (Id space) (Id space))
  go Z path cur = forEachST path (clearBitST vis) >> pure (Left cur)
  go (S k) path u = do
    False <- testBitST vis u | True => forEachST path (clearBitST vis) >> pure (Left u)
    setBitST vis u
    case !(lookupNatMap substs u) of
      Nothing => finishRoot path u
      Just v => ifST (v == u) (finishRoot path u) (go k (u :: path) v)

export resolveSubstCapST : Bound Definitions -> STMap UOpId s UOpId -> STSet UOpId s ->
                         (UOpId -> ST s Bool) -> UOpId -> ST s (Maybe UOpId)
resolveSubstCapST cap substs vis survives start = map (either (const Nothing) Just) (resolveChainST cap substs vis survives start)

export resolveRemapCapST : Bound Definitions -> STMap UOpId s UOpId -> STSet UOpId s ->
                         (UOpId -> ST s Bool) -> (xs : List UOpId) -> ST s (Either UOpId (Remap xs))
resolveRemapCapST _ _ _ _ [] = pure (Right (sameSrc []))
resolveRemapCapST cap subst vis alive (x :: xs) = do
  Just rx <- resolveSubstCapST cap subst vis alive x | Nothing => pure (Left x)
  Right (Remapped rxs same) <- resolveRemapCapST cap subst vis alive xs | Left bad => pure (Left bad)
  pure (Right (Remapped (rx :: rxs) (cong S same)))

-- ---------------------------------------------------------------------------
-- Compact slots, constructor rows, and flat O(1) graph tables/traversals
-- ---------------------------------------------------------------------------

export data Slots : Type -> Type where BoundSlots : (width : Nat) -> Vector width a -> Slots a
export slotCount : Slots a -> Nat
slotCount (BoundSlots n _) = n
export slotsOf : List a -> Slots a
slotsOf xs = BoundSlots (length xs) (Array.fromList xs)
export slotAt : Nat -> Slots a -> Maybe a
slotAt k (BoundSlots n xs) = map (index1 xs) (checkIndex n k)

public export ConstructorRows : Type
ConstructorRows = SM.SortedMap Nat (Slots (List Ty))
export constructorRows : List (Nat, List (List Ty)) -> ConstructorRows
constructorRows = foldl (\rows, (sid, cs) => SM.insert sid (slotsOf cs) rows) SM.empty
export fieldsAt : ConstructorRows -> Nat -> Nat -> Maybe (List Ty)
fieldsAt rows sid cid = SM.lookup sid rows >>= slotAt cid

export selectInput : Nat -> List UOpId -> (Nat, Maybe UOpId)
selectInput k = go k where
  go : Nat -> List UOpId -> (Nat, Maybe UOpId)
  go i [] = (minus k i, Nothing)
  go 0 (u :: us) = (S k + length us, Just u)
  go (S i) (_ :: us) = go i us

public export loadNodeTblST : List UOpNode -> ST s (STMap UOpId s UOpNode)
loadNodeTblST nds = do
  tbl <- newSTTable (spanning (.nodeId) emptyBound nds)
  forEachST nds (\nd => insertST tbl nd.nodeId nd)
  pure tbl

public export loadRgnTblST : List RegionNode -> ST s (STMap RegionId s RegionNode)
loadRgnTblST rgns = do
  tbl <- newSTTable (spanning (.rgnId) emptyBound rgns)
  forEachST rgns (\rn => insertST tbl rn.rgnId rn)
  pure tbl

public export buildChildRgnTblST : Bool -> List RegionNode -> ST s (STMap RegionId s (List RegionId))
buildChildRgnTblST stopAtNested rgns = do
  tbl <- newSTTable (spanning (.rgnId) emptyBound rgns)
  forEachST (reverse rgns) (\rn =>
    unlessST (stopAtNested && isValueSubRgnKind rn.kind)
      (whenJustST rn.parent (\p => modifyST tbl p (\cur => Just (rn.rgnId :: fromMaybe [] cur)))))
  pure tbl

public export buildNodesByRgnTblST : List UOpNode -> Bound Regions -> ST s (STMap RegionId s (List UOpNode))
buildNodesByRgnTblST nds rCap = do
  tbl <- newSTTable rCap
  forEachST (reverse nds) (\nd => modifyST tbl nd.home (\cur => Just (nd :: fromMaybe [] cur)))
  pure tbl

export
walkParentST : Nat -> STSet RegionId s -> (RegionId -> ST s (Maybe RegionNode)) ->
               (RegionId -> ST s (Either e RegionId)) -> (RegionId -> e) -> (RegionId -> e) ->
               RegionId -> RegionId -> ST s (Either e Bool)
walkParentST fuel vis lookupRgn resolve errMissing errCycle start target = go fuel [] start where
  finish : List RegionId -> Either e Bool -> ST s (Either e Bool)
  finish trail res = forEachST trail (clearBitST vis) $> res
  go : Nat -> List RegionId -> RegionId -> ST s (Either e Bool)
  go Z trail cur = finish trail (Left (errCycle cur))
  go (S k) trail cur = do
    Right r <- resolve cur | Left err => finish trail (Left err)
    False <- pure (r == target) | True => finish trail (Right True)
    Just rn <- lookupRgn r | Nothing => finish trail (Left (errMissing r))
    False <- testBitST vis r | True => finish trail (Left (errCycle r))
    Just p <- pure rn.parent | Nothing => finish trail (Right False)
    setBitST vis r >> go k (r :: trail) p

public export
collectSubtreeRegionsST : Bound Regions -> STMap RegionId s (List RegionId) -> RegionId -> ST s (List RegionId)
collectSubtreeRegionsST rCap childTbl start = do
  let bound = widen rCap start
  out <- newSTVec 16
  _ <- visitOnceCheckedST bound [start] (\r => do
    ignore (pushSTVec out r)
    map (filter (within bound) . reverse) (lookupNatMapOr childTbl r []))
  toListSTVec out

export
inheritST : (Maybe a -> RegionNode -> ST s a) -> STMap RegionId s RegionNode ->
            List RegionNode -> Bound Regions -> ST s (STMap RegionId s a)
inheritST step rgnMap rgns rCap = do
  inner <- buildChildRgnTblST False rgns
  taken <- newSTTable rCap
  roots <- newSTVec 8
  forEachST rgns (\r => whenST (isNothing r.parent) $ do
    insertST taken r.rgnId !(step Nothing r)
    whenST (within rCap r.rgnId) (ignore (pushSTVec roots r.rgnId)))
  _ <- visitOnceCheckedST rCap !(toListSTVec roots) (\r => do
    here <- lookupST taken r
    next <- newSTVec 4
    forEachST !(lookupNatMapOr inner r []) (\k => whenJustST !(lookupST rgnMap k) (\rn => do
      insertST taken rn.rgnId !(step here rn)
      whenST (within rCap rn.rgnId) (ignore (pushSTVec next rn.rgnId))))
    toListSTVec next)
  pure taken

export
regionsWhereST : (Maybe Bool -> RegionNode -> Bool) -> STMap RegionId s RegionNode ->
                 List RegionNode -> Bound Regions -> ST s (STSet RegionId s)
regionsWhereST step rgnMap rgns rCap = do
  taken <- inheritST (\outer, r => pure (step outer r)) rgnMap rgns rCap
  out <- newSTBitSet rCap
  forEachST rgns (\r => whenST !(lookupNatMapOr taken r.rgnId False) (setBitST out r.rgnId))
  pure out

public export
collectReachableRegionsST : (UOpNode -> List RegionId) -> Bound Regions -> STMap UOpId s UOpNode ->
                            STMap RegionId s RegionNode -> RegionId -> ST s (List RegionId)
collectReachableRegionsST edges rCap nm rm rootR = do
  let bound = widen rCap rootR
  out <- newSTVec 16
  _ <- visitOnceCheckedST bound [rootR] (\r => case !(lookupST rm r) of
    Nothing => pure []
    Just rn => do
      ignore (pushSTVec out r)
      next <- newSTVec 8
      forEachST (reverse (map snd rn.decls)) (\k => whenST (within bound k) (ignore (pushSTVec next k)))
      forEachST (rn.term :: reverse rn.stmts) (\u => whenJustST !(lookupST nm u) (\nd =>
        forEachST (reverse (edges nd)) (\k => whenST (within bound k) (ignore (pushSTVec next k)))))
      toListSTVec next)
  toListSTVec out

public export
findKnownConST : Bound Regions -> STSet RegionId s -> STMap UOpId s UOpNode ->
                 STMap RegionId s RegionNode -> RegionId -> UOpId -> ST s (Maybe (Nat, Nat, List UOpId))
findKnownConST rCap vis nm rm curR val = do
  Just nd <- lookupST nm val | Nothing => pure Nothing
  Right True <- walkParentST rCap.size vis (lookupST rm) (pure . Right) (const ()) (const ()) curR nd.home
    | _ => pure Nothing
  let Just (sid, cid) = matchConOrAtom nd | Nothing => pure Nothing
  pure (Just (sid, cid, if nd.op == OpCon then nd.src else []))

-- ---------------------------------------------------------------------------
-- Relocation, dense ID normalization, and `packWithSites` (HQ linear-string fix)
-- ---------------------------------------------------------------------------

Rename : IdSpace -> Type -> Type
Rename space s = Id space -> ST s (Either VerifyError (Id space))

record ErrST (0 s : Type) (a : Type) where { constructor MkE; runE : ST s (Either VerifyError a) }
Functor (ErrST s) where map f (MkE m) = MkE (map (map f) m)
Applicative (ErrST s) where
  pure x = MkE (pure (Right x))
  MkE mf <*> MkE mx = MkE $ do
    Right f <- mf | Left e => pure (Left e)
    map (map f) mx
Monad (ErrST s) where
  MkE m >>= f = MkE $ do
    Right x <- m | Left e => pure (Left e)
    runE (f x)

renameNode : Rename Definitions s -> Rename Regions s -> UOpNode -> ST s (Either VerifyError UOpNode)
renameNode value label n = runE $ do
  u <- MkE (value n.nodeId); h <- MkE (label n.home)
  inputs <- remapSrcM (MkE . value) n.src
  traverseNodeRegions (MkE . label) (relabelNode u h n inputs)

renameRegion : Rename Definitions s -> Rename Regions s -> RegionNode -> ST s (Either VerifyError RegionNode)
renameRegion value label r = do
  Right i <- label r.rgnId | Left e => pure (Left e)
  Right p <- runE (traverse (MkE . label) r.parent) | Left e => pure (Left e)
  Right args <- mapCheckedST (\a => map (map (\u => {argId := u} a)) (value a.argId)) r.args | Left e => pure (Left e)
  Right ds <- mapCheckedST (\(j, x) => map (map (j,)) (label x)) r.decls | Left e => pure (Left e)
  Right ss <- mapCheckedST value r.stmts | Left e => pure (Left e)
  Right t <- value r.term | Left e => pure (Left e)
  pure (Right (MkRegionNode i p r.kind args ds ss t))

export relocateNodeST : STMap UOpId s UOpId -> STMap RegionId s RegionId -> UOpNode -> ST s (Either VerifyError UOpNode)
relocateNodeST ns rs = renameNode (orMissing ErrMissingNode (lookupST ns)) (orMissing ErrMissingRegion (lookupST rs))

export relocateRegionST : STMap UOpId s UOpId -> STMap RegionId s RegionId -> RegionNode -> ST s (Either VerifyError RegionNode)
relocateRegionST ns rs = renameRegion (orMissing ErrMissingNode (lookupST ns)) (orMissing ErrMissingRegion (lookupST rs))

export definitionsOf : FnGraph -> List Definition
definitionsOf fg = foldr (\n, rest => Result n :: rest) (concatMap (\r => map (Argument r.rgnId) r.args) fg.regions) fg.nodes

rebuildST : FnGraph -> (UOpId -> ST s (Maybe UOpId)) -> (RegionId -> ST s (Maybe RegionId)) ->
            List Definition -> List RegionNode -> (RegionNode -> ST s RegionNode) -> ST s (Either VerifyError FnGraph)
rebuildST fg findNode findRegion ns rs trim = map (mapFst (ErrInFunction fg.fnName)) $ do
  let value = orMissing ErrMissingNode findNode; label = orMissing ErrMissingRegion findRegion
  Right root <- label fg.root | Left err => pure (Left err)
  Right nodes <- move value label [] ns | Left err => pure (Left err)
  map (map (MkFnGraph fg.fnId fg.fnName fg.retTy root nodes)) (revCheckedST (\r => trim r >>= renameRegion value label) [] rs)
  where
    move : Rename Definitions s -> Rename Regions s -> List UOpNode -> List Definition -> ST s (Either VerifyError (List UOpNode))
    move _ _ out [] = pure (Right out)
    move v l out (Argument _ _ :: rest) = move v l out rest
    move v l out (Result n :: rest) = do
      Right m <- renameNode v l n | Left err => pure (Left err)
      move v l (m :: out) rest

export packGraphST : FnGraph -> Survivors s UOpId Definition -> Survivors s RegionId RegionNode ->
                     (RegionNode -> ST s RegionNode) -> ST s (Either VerifyError FnGraph)
packGraphST fg ns rs = rebuildST fg (relocate ns.ranks) (relocate rs.ranks) ns.newest rs.newest

record Rank (space : IdSpace) (0 rows : List a) where
  constructor SourceOrdinal
  name : Id space
  0 row : a
  0 rest : List a
  0 here : SuffixAt rows name.ordinal (row :: rest)

sourceRanks : (key : a -> Id space) -> (rows : List a) -> Id space -> ST s (Maybe (Id space))
sourceRanks key rows = let table = number emptyBound rows Start SM.empty in \u => pure (map (.name) (SM.lookup u table)) where
  number : (end : Bound space) -> (xs : List a) -> (0 at : SuffixAt rows end.size xs) ->
           SM.SortedMap (Id space) (Rank space rows) -> SM.SortedMap (Id space) (Rank space rows)
  number _ [] _ m = m
  number end (x :: xs) at m = number (snd (allot end)) xs (Next at) (SM.insert (key x) (SourceOrdinal (fst (allot end)) x xs at) m)

export packedSource : FnGraph -> Bool
packedSource g =
  (definitionCapacity g).size == foldl (\n, r => n + length r.args) (length g.nodes) g.regions &&
  (regionCapacity g).size == length g.regions

export packSourceST : FnGraph -> ST s (Either VerifyError FnGraph)
packSourceST fg = let ds = definitionsOf fg in rebuildST fg (sourceRanks defId ds) (sourceRanks (.rgnId) fg.regions) (reverse ds) (reverse fg.regions) pure

public export isDense : FnGraph -> Bool
isDense fg = go 0 fg.nodes where
  isDenseR : Nat -> Nat -> List RegionNode -> Bool
  isDenseR i _ [] = fg.root.ordinal < i
  isDenseR i j (r :: rs) = r.rgnId.ordinal == i && args j r.args where
    args : Nat -> List BlockArg -> Bool
    args k [] = isDenseR (S i) k rs
    args k (a :: as) = a.argId.ordinal == k && args (S k) as
  go : Nat -> List UOpNode -> Bool
  go i [] = isDenseR 0 i fg.regions
  go i (n :: ns) = n.nodeId.ordinal == i && go (S i) ns

export relocateIdsST : STIdTable UOpId s Nat -> List UOpId -> ST s (Either UOpId (List UOpId))
relocateIdsST _ [] = pure (Right [])
relocateIdsST ranks (u :: rest) = do
  Just v <- relocate ranks u | Nothing => pure (Left u)
  map (map (v ::)) (relocateIdsST ranks rest)

||| Single dense-pack producer that packs `preNorm` and relocates `sites` in the
||| same `ST` pass without materializing a full renaming table.
public export
packWithSites : (preNorm : FnGraph) -> (sites : List UOpId) -> Either (Either VerifyError UOpId) (FnGraph, List UOpId)
packWithSites preNorm sites = runST (\s => do
  let ds = definitionsOf preNorm
  ns <- rankLive {s} defId ds (idExtent defId ds emptyBound) (\_ => pure True)
  rs <- rankLive (.rgnId) preNorm.regions (idExtent (.rgnId) preNorm.regions emptyBound) (\_ => pure True)
  Right packed <- packGraphST preNorm ns rs pure | Left err => pure (Left (Left err))
  map (mapFst Right . map (packed,)) (relocateIdsST ns.ranks sites))

public export normalizeDenseIds : FnGraph -> FnGraph
normalizeDenseIds fg = if isDense fg then fg else either (const fg) fst (packWithSites fg [])

-- ---------------------------------------------------------------------------
-- Call graph, SCCs, carriers, reachability, and detached partition
-- ---------------------------------------------------------------------------

export data CallEdges : (0 s : Type) -> (0 m : UIRModule) -> Type where Calls : STIdTable FnId s (List FnId) -> CallEdges s m

export callEdgesST : (m : UIRModule) -> ST s (CallEdges s m)
callEdgesST m = do
  edges <- newSTIdTable m.nextFn (the (List FnId) [])
  forEachST m.fns (\f => targetsST f.nodes (\fn => modifyIdTable edges f.fnId (fn ::)))
  pure (Calls edges)

export calleesST : CallEdges s m -> FnId -> ST s (List FnId)
calleesST (Calls edges) fn = map (fromMaybe []) (readIdTable edges fn)

export callComponentsST : CallEdges s m -> ST s (List (List FnId))
callComponentsST (Calls edges) = idComponentsST edges

export forRecursiveST : CallEdges s m -> List (List FnId) -> (FnId -> ST s ()) -> ST s ()
forRecursiveST edges components visit = forEachST components $ \case
  [u] => whenST (elem u !(calleesST edges u)) (visit u)
  comp => forEachST comp visit

export carriersST : (FnGraph -> Bool) -> (m : UIRModule) -> CallEdges s m -> ST s (VisitedView FnId s)
carriersST asks m edges = case filter asks m.fns of
  [] => emptyVisitedView m.nextFn
  fns => do
    callers <- newSTIdTable m.nextFn (the (List FnId) [])
    forEachST m.fns (\f => forEachST !(calleesST edges f.fnId) (\fn => modifyIdTable callers fn (f.fnId ::)))
    res <- visitOnceCheckedST m.nextFn (filter (within m.nextFn) (map (.fnId) fns))
             (\fn => map (filter (within m.nextFn) . fromMaybe []) (readIdTable callers fn))
    case res of
      Right view => pure view
      Left _ => do
        fallback <- visitOnceCheckedST m.nextFn (filter (within m.nextFn) (map (.fnId) m.fns)) (\_ => pure [])
        either (const (emptyVisitedView m.nextFn)) pure fallback

export staticDependencies : (UOpId -> ST s (Maybe UOpNode)) -> STSet UOpId s -> List UOpId -> ST s (List UOpNode)
staticDependencies nodeAt needed spine = do
  cells <- newSTRef []
  forEachST (reverse spine) (\u => whenST !(testBitST needed u) $ whenJustST !(nodeAt u) (\n =>
    whenST (n.op == OpCon && isImmortalVal n) (forEachST n.src (setBitST needed) >> modifySTRef cells (n ::))))
  readSTRef cells

export discardInputs : UOpNode -> Maybe (List UOpId)
discardInputs n = if nodeDroppable n then Just n.src else Nothing

export discardableST : Bound Definitions -> List UOpId -> (UOpId -> ST s (Maybe (List UOpId))) -> ST s Bool
discardableST _ [] _ = pure True
discardableST bound roots dependencies = do
  safe <- newSTRef True
  Right _ <- visitOnceCheckedST bound roots (\u => do
    Just deps <- dependencies u | Nothing => writeSTRef safe False $> []
    pure deps)
    | Left _ => pure False
  readSTRef safe

liveFnsST : (a -> FnGraph) -> Bound Functions -> List FnId -> STMap FnId s a -> ST s (Either FnId (VisitedView FnId s))
liveFnsST graph cap seeds table =
  visitOnceCheckedST cap (filter (within cap) seeds) (\fn => case !(lookupST table fn) of
    Nothing => pure []
    Just f => do
      ns <- newSTVec 4
      targetsST (graph f).nodes (\callee => whenST (within cap callee) (ignore (pushSTVec ns callee)))
      toListSTVec ns)

export reachableST : (a -> FnGraph) -> Bound Functions -> List FnId -> List FnId -> STMap FnId s a -> ST s (List a)
reachableST graph cap seeds order table = do
  Right live <- liveFnsST graph cap seeds table | Left _ => pure []
  map reverse $ foldListST (\k, fn => ifST !(memberVisited live fn) (pure (maybe k (:: k) !(lookupST table fn))) (pure k)) [] order

public export
data FnPartition : (0 input, kept : List FnGraph) -> (0 retired : List FnId) -> Type where
  FPNil    : FnPartition [] [] []
  FPKeep   : (0 f : FnGraph) -> FnPartition fs ks rs -> FnPartition (f :: fs) (f :: ks) rs
  FPRetire : (0 f : FnGraph) -> FnPartition fs ks rs -> FnPartition (f :: fs) ks (f.fnId :: rs)

0 fnPartRevOnto : FnPartition xs ks rs -> FnPartition ys ksAcc rsAcc ->
                  FnPartition (reverseOnto ys xs) (reverseOnto ksAcc ks) (reverseOnto rsAcc rs)
fnPartRevOnto FPNil pAcc = pAcc
fnPartRevOnto (FPKeep f rest) pAcc = fnPartRevOnto rest (FPKeep f pAcc)
fnPartRevOnto (FPRetire f rest) pAcc = fnPartRevOnto rest (FPRetire f pAcc)

export 0 fnPartAllKeep : (0 fs : List FnGraph) -> FnPartition fs fs []
fnPartAllKeep [] = FPNil
fnPartAllKeep (f :: fs) = FPKeep f (fnPartAllKeep fs)

public export
record DetachedPartition (0 input : List FnGraph) where
  constructor MkDetachedPartition
  kept    : List FnGraph
  retired : List FnId
  delta   : DeltaRow input kept
  0 part  : FnPartition input kept retired

export
retireDetachedPartitionWith : (isPrivate : FnId -> Bool) -> (candidate : FnId -> Bool) -> (m : UIRModule) -> DetachedPartition m.fns
retireDetachedPartitionWith isPrivate candidate m = runST (\s => do
  let seeds = map (.fnId) (filter (\f => not (candidate f.fnId && isPrivate f.fnId)) m.fns)
  table <- indexFnsST {s} m
  Right live <- liveFnsST id m.nextFn seeds table
    | Left _ => pure (MkDetachedPartition m.fns [] (identityDelta m.fns) (fnPartAllKeep m.fns))
  go live m.fns [] [] [] FPNil Refl (\_, d => d))
  where
    go : VisitedView FnId s -> (rem : List FnGraph) -> (0 doneRev : List FnGraph) ->
         (keptRev : List FnGraph) -> (retRev : List FnId) -> (0 pRev : FnPartition doneRev keptRev retRev) ->
         (0 eqRev : reverseOnto doneRev rem = reverse m.fns) ->
         (resume : (ks : List FnGraph) -> DeltaRow rem ks -> DeltaRow m.fns (reverseOnto ks keptRev)) ->
         ST s (DetachedPartition m.fns)
    go _ [] doneRev keptRev retRev pRev eqRev resume =
      pure (MkDetachedPartition (reverse keptRev) (reverse retRev) (resume [] DeltaNil)
              (replace {p = \xs => FnPartition xs (reverse keptRev) (reverse retRev)}
                       (trans (cong reverse eqRev) (reverseInvolutive m.fns)) (fnPartRevOnto pRev FPNil)))
    go live (f :: fs) doneRev keptRev retRev pRev eqRev resume = do
      True <- memberVisited live f.fnId
        | False => go live fs (f :: doneRev) keptRev (f.fnId :: retRev) (FPRetire f pRev) eqRev (\ks, d => resume ks (DeltaDrop d))
      go live fs (f :: doneRev) (f :: keptRev) retRev (FPKeep f pRev) eqRev (\ks, d => resume (f :: ks) (DeltaKeep d))
