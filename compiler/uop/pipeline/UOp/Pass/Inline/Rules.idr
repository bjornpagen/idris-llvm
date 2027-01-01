-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Inlining admissibility classification, constructor payload matching,
||| join opening/merging, and non-escaping local delay inlining.
module UOp.Pass.Inline.Rules

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Graph
import UOp.Pass.Rewrite.Engine
import UOp.Pass.Rewrite.Rules
import UOp.Literal
import UOp.Types

%hide Prelude.(>>)
%default total

-- ---------------------------------------------------------------------------
-- 1. Whole-body and switch-peel admissibility classification (Score)
-- ---------------------------------------------------------------------------

public export data SwitchInput = OtherSwitch | FormalSwitch | TagOf Nat UOpId
public export data OpClass = HardBlocked | SoftBlocked | Clean
public export data UniqueUse = NoUnique | Preserved | ConsumesUnique

public export
record FnInlineInfo where
  constructor MkFnInlineInfo
  opClass : OpClass
  uniqueUse : UniqueUse
  hasExitVal : Bool
  size : Nat
  switchInput : SwitchInput

||| The largest body that a call takes a copy of. Up to here a program gets
||| faster and its code does not grow.
export copyLimit : Nat
copyLimit = 8

||| What a copy adds: a constant is shared, and the end of a body becomes the
||| end of the call.
export bodySize : List UOpNode -> Nat
bodySize = foldl (\n, nd => if elem nd.op [OpConst, OpReturn, OpJump] then n else S n) 0

combineUnique : UniqueUse -> UniqueUse -> UniqueUse
combineUnique NoUnique x = x; combineUnique x NoUnique = x
combineUnique Preserved Preserved = Preserved; combineUnique _ _ = ConsumesUnique

classifySwitch : STMap UOpId s UOpNode -> RegionNode -> Maybe UOpNode -> ST s SwitchInput
classifySwitch nm root (Just term) = do
  let ([sc], InstSwitch _ _) = (term.src, term.instr) | _ => pure OtherSwitch
  True <- pure (null root.decls) | False => pure OtherSwitch
  case root.stmts of
    [] => pure (if any (\a => a.argId == sc) root.args then FormalSwitch else OtherSwitch)
    [u] => ifST (u /= sc) (pure OtherSwitch) $ do
      Just cand <- lookupST nm sc | Nothing => pure OtherSwitch
      let (_, [p], InstTag) = viewNode cand | _ => pure OtherSwitch
      pure (maybe OtherSwitch (\(k, _) => TagOf k p) (parameterAt root p))
    _ => pure OtherSwitch
classifySwitch _ _ Nothing = pure OtherSwitch

data RegionScan = Scopes (Maybe RegionNode) OpClass Bool
data ScanSt = MkScan OpClass Bool (Bound Definitions)

regionStep : RegionId -> RegionScan -> RegionNode -> RegionScan
regionStep root (Scopes found op unique) r =
  let child = r.rgnId /= root
  in Scopes (if child then found else found <|> Just r) (if r.kind == RgnLoop then SoftBlocked else op)
            (unique || (child && any (isJust . uniqueSumId) r.args))

stepScan : ScanSt -> UOpNode -> ScanSt
stepScan (MkScan cur ex end) nd =
  let op = nd.op
      next = case (cur, nd.instr) of
        (HardBlocked, _) => HardBlocked
        (_, InstCrash CrashPremiseFalse _) => cur
        _ => if op == OpSync || isNoClauseCrash nd then HardBlocked
             else if isBlockOp op then SoftBlocked
             else if op == OpCall || op == OpTailCall || op == OpCrash then
               case cur of Clean => Clean; _ => SoftBlocked
             else cur
  in MkScan next (ex || op == OpReturn || op == OpTailCall) (widen end nd.nodeId)

data OwnershipSite = Detached | InOwner

forwards : (FnId -> ST s (Maybe FnGraph)) -> OwnershipSite -> UOpId -> UOpNode -> ST s Bool
forwards bodies site u n = do
  Just call <- pure (directCall n) | Nothing => pure (case site of Detached => n.op == OpReturn; InOwner => n.op == OpReturn || n.op == OpCon)
  Just f <- bodies call.callee | Nothing => pure False
  Just args <- pure f.rootArgs | Nothing => pure False
  pure (length n.src == length args && all (\(v, a) => v /= u || a.argMode == Unique) (zip n.src args))

export isSelfCall : FnId -> UOpNode -> Bool
isSelfCall nm n = maybe False ((== nm) . (.callee)) (directCall n)

classify : (FnId -> ST s (Maybe FnGraph)) -> OwnershipSite -> FnGraph -> ST s FnInlineInfo
classify bodies site fg = case foldl (regionStep fg.root) (Scopes Nothing Clean False) fg.regions of
  Scopes Nothing _ _ => pure (MkFnInlineInfo HardBlocked ConsumesUnique False 0 OtherSwitch)
  Scopes (Just root) seed nested => do
    let MkScan sop hasExit end = foldl stepScan (MkScan seed False emptyBound) fg.nodes
        rootUniques = if nested then [] else filter (isJust . uniqueSumId) root.args
    nm <- newSTTable end
    indexed <- ifST (null rootUniques)
      (forEachST fg.nodes (\n => insertST nm n.nodeId n) >> pure Nothing)
      (do readers <- newSTTable end; forEachST fg.nodes (\nd => insertST nm nd.nodeId nd >> indexReaders readers nd); pure (Just readers))
    rt <- lookupST nm root.term
    uUse <- case indexed of
      Nothing => pure (if nested then ConsumesUnique else NoUnique)
      Just readers => foldListST (\cur, a => case cur of
        ConsumesUnique => pure ConsumesUnique
        _ => do ok <- allListST (\u => lookupST nm u >>= maybe (pure False) (forwards bodies site a.argId)) !(lookupNatMapOr readers a.argId [])
                pure (combineUnique cur (if ok then Preserved else ConsumesUnique))) NoUnique rootUniques
    let size = bodySize fg.nodes
    cls <- case (sop, root.args, fg.retTy, rt) of
      -- A closed application can hide an entire recursive build behind
      -- one tail call. Keep it available for the later CAF check.
      (Clean, [], TSum _, Just n) => do
        InstTailCall k _ <- pure n.instr | _ => pure sop
        Just g <- bodies k | Nothing => pure sop
        pure (if anyList (isSelfCall k) g.nodes then SoftBlocked else sop)
      -- Opening a fresh suspension around an evaluated argument lets
      -- the existing demand analysis see its caller's force.
      (SoftBlocked, args, TMemo _, Just t) => do
        (Clean, 1, [u], InstReturn) <- pure (seed, size, root.stmts, t.instr) | _ => pure sop
        Just n <- lookupST nm u | Nothing => pure sop
        (InstMemoDelay False _, [x]) <- pure (n.instr, n.src) | _ => pure sop
        pure (if t.src == [u] && anyList (\a => a.argId == x) args then Clean else sop)
      _ => pure sop
    pure (MkFnInlineInfo cls uUse hasExit size !(classifySwitch nm root rt))

public export classifyFnST : (FnId -> ST s (Maybe FnGraph)) -> FnGraph -> ST s FnInlineInfo
classifyFnST bodies = classify bodies Detached

export classifyCaseST : STMap FnId s FnGraph -> (UOpId -> ST s (Maybe UOpNode)) -> List BlockArg ->
                        UOpNode -> FnGraph -> RegionNode -> ST s (Maybe FnInlineInfo)
classifyCaseST bodies read owners call cal root = do
  True <- pure (null root.stmts && null root.decls && length call.src == length root.args) | False => pure Nothing
  projected <- newSTRef False
  True <- allListST (\(a, v) => do
    let other = pure (a.argMode /= Unique)
    True <- pure (a.argTy == cal.retTy) | False => other
    Just n <- read v | Nothing => other
    (InstField sid _ _, [base]) <- pure (n.instr, n.src) | _ => other
    True <- pure (any (\p => p.argId == base && uniqueSumId p == Just sid) owners) | False => other
    writeSTRef projected True; pure True) (zip root.args call.src) | False => pure Nothing
  True <- readSTRef projected | False => pure Nothing
  info <- classify (lookupST bodies) InOwner cal
  pure (case info.switchInput of FormalSwitch => Just info; _ => Nothing)

-- ---------------------------------------------------------------------------
-- 2. Constructor payloads, join opening, and join merging (Fold + Joins)
-- ---------------------------------------------------------------------------

public export
record ConstructorPayload where
  constructor MkPayload
  ctorId : Nat
  fields : List (Ty, UOpId)

pairTys : List Ty -> List UOpId -> Maybe (List (Ty, UOpId))
pairTys [] [] = Just []
pairTys (t :: ts) (u :: us) = map ((t, u) ::) (pairTys ts us)
pairTys _ _ = Nothing

export matchPayload : ConstructorRows -> Nat -> UOpNode -> Maybe ConstructorPayload
matchPayload rows sid n = case n.instr of
  InstConst (CAtom s c) => if s == sid && fieldsAt rows sid c == Just [] && null n.src then Just (MkPayload c []) else Nothing
  InstCon s c FreshCell => if s /= sid then Nothing else do ts <- fieldsAt rows sid c; fs <- pairTys ts n.src; Just (MkPayload c fs)
  _ => Nothing

data Receiver = Direct RegionId | SelectTag UOpId (List (Integer, RegionId)) RegionId
record Transfer where { constructor SendFields; jump : UOpNode; target : RegionId; tag : Nat; fields : List (Ty, UOpId) }

record JoinState (0 s : Type) where
  constructor MkJoinState
  nm : STMap UOpId s UOpNode
  ps : STMap UOpId s BlockArg
  rm : STMap RegionId s RegionNode
  subst : STMap UOpId s UOpId
  split : STSet RegionId s
  nCapRef : STRef s (Bound Definitions)
  readers : STMap UOpId s (List UOpId)
  incoming : STMap RegionId s (List UOpNode)
  sizes : STMap RegionId s Nat

openJoinsInPlaceST : ConstructorRows -> STMap UOpId s UOpNode -> STMap UOpId s BlockArg ->
                     STMap RegionId s RegionNode -> STMap UOpId s UOpId -> STSet RegionId s ->
                     STRef s (Bound Definitions) -> FnGraph -> ST s Nat
openJoinsInPlaceST rows nm ps rm subst split nCapRef g = do
  let candidates = mapMaybe (\r => case (r.kind, r.args) of
        (RgnJoin, [a@(MkBlockArg _ (TSum sid) mode)]) => if mode == Unique then Nothing else Just (r, a, sid)
        _ => Nothing) g.regions
  False <- pure (null candidates) | True => pure 0
  nCap <- readSTRef nCapRef
  let rCap = regionCapacity g
  st <- pure (MkJoinState nm ps rm subst split nCapRef !(newSTTable nCap) !(newSTTable rCap) !(newSTTable rCap))
  forEachST g.nodes (\n => do
    indexReaders st.readers n; modifyST st.sizes n.home (Just . S . fromMaybe 0)
    case n.instr of InstJump j => consNatMap st.incoming j n; _ => pure ())
  foldListST (openInput st) 0 candidates
  where
    receiver : JoinState s -> RegionNode -> UOpId -> ST s Receiver
    receiver st r arg = do
      let ([t], []) = (r.stmts, r.decls) | _ => pure (Direct r.rgnId)
      Just 2 <- lookupST st.sizes r.rgnId | _ => pure (Direct r.rgnId)
      Just tag <- lookupST st.nm t | _ => pure (Direct r.rgnId)
      True <- pure (tag.instr == InstTag && tag.src == [arg]) | False => pure (Direct r.rgnId)
      Just [u] <- lookupST st.readers t | _ => pure (Direct r.rgnId)
      True <- pure (u == r.term) | False => pure (Direct r.rgnId)
      Just term <- lookupST st.nm u | _ => pure (Direct r.rgnId)
      let InstSwitch arms d = term.instr | _ => pure (Direct r.rgnId)
      pure (SelectTag t arms d)
    resolveField : JoinState s -> UOpId -> ST s (Maybe UOpId)
    resolveField st u = ifST !(containsST st.subst u)
      (do cap <- readSTRef st.nCapRef; vis <- newSTBitSet cap; map (either (const Nothing) Just) (resolveChainST cap st.subst vis (const (pure True)) u))
      (pure (Just u))
    transfer : JoinState s -> Nat -> Receiver -> UOpNode -> ST s (Maybe Transfer)
    transfer st sid dest jump = do
      let [u] = jump.src | _ => pure Nothing
      Just n <- lookupST st.nm u | _ => pure Nothing
      Just [use] <- lookupST st.readers u | _ => pure Nothing
      True <- pure (use == jump.nodeId && n.home == jump.home) | False => pure Nothing
      let Just (MkPayload c fs) = matchPayload rows sid n | Nothing => pure Nothing
      Just resolved <- mapStrictST (\(t, v0) => do
        True <- pure (independentValue t) | False => pure Nothing
        Just v <- resolveField st v0 | Nothing => pure Nothing
        Just ty <- lookupValueTyST st.nm st.ps v | Nothing => pure Nothing
        okMode <- map (maybe True (\a => a.argMode /= Unique)) (lookupST st.ps v)
        pure (if ty == t && okMode then Just (t, v) else Nothing)) fs | Nothing => pure Nothing
      pure (Just (SendFields jump (case dest of Direct r => r; SelectTag _ arms d => dispatch (cast c) arms d) c resolved))
    openInput : JoinState s -> Nat -> (RegionNode, BlockArg, Nat) -> ST s Nat
    openInput st count (r, a, sid) = do
      Just js@(_ :: _ :: _) <- lookupST st.incoming r.rgnId | _ => pure count
      Just uses <- lookupST st.readers a.argId | Nothing => pure count
      dest <- receiver st r a.argId
      Just edges <- mapStrictST (transfer st sid dest) js | Nothing => pure count
      let shapes = SM.fromList (map (\e => (e.target, e)) edges)
          (targets, projections) = case dest of Direct j => ([j], uses); SelectTag t arms d => (switchTargets arms d, filter (/= t) uses)
      True <- pure (allList (\e => map (.tag) (SM.lookup e.target shapes) == Just e.tag) edges) | False => pure count
      next <- newSTRef !(readSTRef st.nCapRef)
      Just forms <- mapStrictST (\j => do
        let Just edge = SM.lookup j shapes | Nothing => pure Nothing
        Just b <- lookupST st.rm j | Nothing => pure Nothing
        True <- pure (case dest of Direct _ => True; SelectTag _ _ _ => b.kind == RgnSwitchArm && null b.args && b.parent == Just r.rgnId) | False => pure Nothing
        start <- readSTRef next
        let args = freshArgs start (map (\(t, _) => (t, a.argMode)) edge.fields)
        writeSTRef next (spanning (.argId) start args)
        pure (Just ({kind := RgnJoin, parent := r.parent, args := args} b, edge.tag))) targets | Nothing => pure count
      let params = SM.fromList (map (\(b, c) => (b.rgnId, (c, slotsOf b.args))) forms)
      Just fields <- mapStrictST (\u => do
        Just n <- lookupST st.nm u | _ => pure Nothing
        let InstField s0 c i = n.instr | _ => pure Nothing
        let Just (k, args) = SM.lookup n.home params | Nothing => pure Nothing
        let Just p = slotAt i args | Nothing => pure Nothing
        pure (if s0 == sid && c == k && p.argTy == n.ty then Just (u, p.argId) else Nothing)) projections | Nothing => pure count
      writeSTRef st.nCapRef !(readSTRef next)
      forEachST fields (\(u, v) => insertST st.subst u v >> whenJustST !(lookupST st.readers u) (\rs =>
        modifyST st.readers v (\old => Just (rs ++ fromMaybe [] old)) >> deleteST st.readers u))
      forEachST forms (\(b, _) => do
        ss <- filterListST (map not . containsST st.subst) b.stmts
        whenST (length ss < length b.stmts) (modifyST st.sizes b.rgnId (map (\n => minus n (minus (length b.stmts) (length ss)))))
        insertST st.rm b.rgnId (retainBindings b ss)
        forEachST b.args (\arg => insertST st.ps arg.argId arg))
      deleteST st.incoming r.rgnId
      forEachST edges (\e => do
        let newJump = (mkTermNode e.jump.nodeId e.jump.home (map Builtin.snd e.fields) (InstJump e.target)).node
        insertST st.nm e.jump.nodeId newJump; consNatMap st.incoming e.target newJump
        case e.jump.src of
          [oldCon] => forEachST e.fields (\(_, v) => modifyST st.readers v (\old => Just (e.jump.nodeId :: filter (/= oldCon) (fromMaybe [] old))))
          _ => forEachST e.fields (\(_, v) => consNatMap st.readers v e.jump.nodeId))
      case dest of
        Direct _ => pure ()
        SelectTag _ _ _ => setBitST st.split r.rgnId >> whenJustST r.parent (\pId => whenJustST !(lookupST st.rm pId) (\parent =>
          map concat (mapListST (\(at, j) => pure (if j == r.rgnId then map (at,) targets else [(at, j)])) parent.decls) >>= \ds => insertST st.rm pId ({ decls := ds } parent)))
      pure (S count)

data JoinRope = JLeaf (List UOpId) (List (Nat, RegionId)) | JCat Nat JoinRope JoinRope
record LiveRgn where { constructor MkLiveRgn; stmtLen : Nat; rope : JoinRope; term : UOpId }

initLiveRgn : RegionNode -> LiveRgn; initLiveRgn rn = MkLiveRgn (length rn.stmts) (JLeaf rn.stmts rn.decls) rn.term
spliceRope : LiveRgn -> LiveRgn -> LiveRgn; spliceRope (MkLiveRgn a l _) (MkLiveRgn b r t) = MkLiveRgn (a + b) (JCat a l r) t

flattenJoin : LiveRgn -> (List UOpId, List (Nat, RegionId))
flattenJoin (MkLiveRgn _ root _) = let (ss, ds) = go 0 root ([], []) in (reverse ss, reverse ds) where
  go : Nat -> JoinRope -> (List UOpId, List (Nat, RegionId)) -> (List UOpId, List (Nat, RegionId))
  go base (JLeaf xs ys) (sAcc, dAcc) = (reverseOnto sAcc xs, foldl (\a, (i, k) => (base + i, k) :: a) dAcc ys)
  go base (JCat lenL l r) acc = go (base + lenL) r (go base l acc)

data MergeOutcome = NoMerge | Merged Bool

simplifyJoinsST : ConstructorRows -> FnGraph -> ST s (Either RewriteError (FnGraph, Nat))
simplifyJoinsST rows original =
  if not (anyList (\nd => nd.op == OpJump) original.nodes) then pure (Right (original, 0)) else do
    let rCap = regionCapacity original
        nCap0 = definitionCapacity original
    nm <- loadNodeTblST original.nodes; ps <- argumentTableST nCap0 original.regions; rm <- loadRgnTblST original.regions
    subst <- newSTTable nCap0; split <- newSTBitSet rCap; nCapRef <- newSTRef nCap0
    opened <- openJoinsInPlaceST rows nm ps rm subst split nCapRef original
    nCap <- readSTRef nCapRef
    rq <- collectReachableRegionsST childRegionsOfNode rCap nm rm original.root
    liveBufs <- newSTTable rCap; anchors <- newSTBitSet nCap; predOne <- newSTTable {a=Maybe RegionId} rCap
    homeMap <- newSTTable rCap; homeVis <- newSTBitSet rCap; ancVis <- newSTBitSet rCap
    deadTerms <- newSTBitSet nCap; substVis <- newSTBitSet nCap; queued <- newSTBitSet rCap
    candQueue <- newSTVec (max 4 (length original.regions)); liveJoinsRef <- newSTRef (the Nat 0)
    forEachST original.regions (\r0 => unlessST !(testBitST split r0.rgnId) $ do
      rn <- lookupNatMapOr rm r0.rgnId r0
      whenJustST !(lookupST nm rn.term) (\tn => case tn.instr of InstJump j => modifyST predOne j (\prev => Just (if isJust prev then Nothing else Just rn.rgnId)); _ => pure ()))
    let hOf : RegionId -> ST s (Either RewriteError RegionId)
        hOf h = map (mapFst ErrRegionCycle) (resolveChainST rCap homeMap homeVis (const (pure True)) h)
        enqueue : RegionId -> ST s Bool
        enqueue jr = do
          False <- testBitST split jr | True => pure False
          Just r <- lookupST rm jr | Nothing => pure False
          True <- pure (r.kind == RgnJoin && jr /= original.root) | False => pure False
          False <- containsST homeMap jr | True => pure False
          False <- testBitST queued jr | True => pure False
          setBitST queued jr >> ignore (pushSTVec candQueue jr) >> pure True
    seedCount <- foldListST (\count, r => do
      Just rn <- lookupST rm r | Nothing => pure count
      whenST (rn.kind == RgnJoin && r /= original.root) (modifySTRef liveJoinsRef S)
      insertST liveBufs r (initLiveRgn rn); forEachST rn.stmts (setBitST anchors)
      foldListST (\n, (_, jr) => map (\p => if p then S n else n) (enqueue jr)) count rn.decls) Z rq
    let ready = readyValuesST nm ps nCap (map (\seen => if seen then Just True else Nothing) . testBitST anchors)
        tryMerge : RegionId -> ST s (Either RewriteError MergeOutcome)
        tryMerge jr = do
          False <- containsST homeMap jr | True => pure (Right NoMerge)
          Just target <- lookupST rm jr | Nothing => pure (Right NoMerge)
          Just (Just rawPred) <- lookupST predOne jr | _ => pure (Right NoMerge)
          Right predId <- hOf rawPred | Left err => pure (Left err)
          False <- pure (predId == jr) | True => pure (Right NoMerge)
          Right isDesc <- walkParentST (S rCap.size) ancVis (lookupST rm) hOf ErrMissingRegion ErrRegionCycle predId jr | Left err => pure (Left err)
          False <- pure isDesc | True => pure (Right NoMerge)
          (Just predBuf, Just bodyBuf) <- pure (!(lookupST liveBufs predId), !(lookupST liveBufs jr)) | _ => pure (Right NoMerge)
          Just jmp <- lookupST nm predBuf.term | Nothing => pure (Right NoMerge)
          let (InstJump jTgt) = jmp.instr | _ => pure (Right NoMerge)
          True <- pure (jTgt == jr && length jmp.src == length target.args) | False => pure (Right NoMerge)
          True <- ready jmp.src | False => pure (Right NoMerge)
          forEachST (zip target.params jmp.src) (uncurry (insertST subst))
          setBitST deadTerms predBuf.term; insertST homeMap jr predId; insertST liveBufs predId (spliceRope predBuf bodyBuf)
          case !(lookupST nm bodyBuf.term) of
            Just term => case term.instr of InstJump next => map (Right . Merged) (enqueue next); _ => pure (Right (Merged False))
            Nothing => pure (Right (Merged False))
        drainQueue : Nat -> Nat -> Nat -> ST s (Either RewriteError Nat)
        drainQueue liveLeft Z _ = pure (Right liveLeft)
        drainQueue liveLeft (S pend) qIdx = do
          Just jr <- readSTVec candQueue qIdx | Nothing => pure (Left (ErrMalformedSpine original.root))
          clearBitST queued jr; Right outcome <- tryMerge jr | Left err => pure (Left err)
          case outcome of
            NoMerge => drainQueue liveLeft pend (S qIdx)
            Merged pushed => case liveLeft of Z => pure (Left (ErrRegionCycle jr)); S l => drainQueue l (if pushed then S pend else pend) (S qIdx)
    liveInit <- readSTRef liveJoinsRef; qLen <- lenSTVec candQueue
    if qLen /= seedCount then pure (Left (ErrMalformedSpine original.root)) else do
      Right left <- drainQueue liveInit seedCount 0 | Left err => pure (Left err)
      let merges = minus liveInit left
      if opened + merges == 0 then pure (Right (original, 0)) else do
        let alive = map not . containsST subst
            relabel : UOpNode -> ST s (Either RewriteError (Maybe UOpNode))
            relabel nd0 = do
              if !(testBitST split nd0.home) || !(containsST subst nd0.nodeId) then pure (Right Nothing) else do
                nd <- lookupNatMapOr nm nd0.nodeId nd0; Right h <- hOf nd.home | Left err => pure (Left err)
                False <- testBitST deadTerms nd.nodeId | True => pure (Right (Just (mkUnitTombstoneNode nd.nodeId h)))
                Right src <- resolveRemapCapST nCap subst substVis alive nd.src | Left u => pure (Left (ErrPureDepCycle u))
                pure (Right (Just (relabelNode nd.nodeId h nd src)))
            rebuildRgns : List RegionNode -> List RegionNode -> ST s (Either RewriteError (List RegionNode))
            rebuildRgns [] acc = pure (Right (reverse acc))
            rebuildRgns (r0 :: rest) acc = do
              if !(testBitST split r0.rgnId) || !(containsST homeMap r0.rgnId) then rebuildRgns rest acc else do
                r <- lookupNatMapOr rm r0.rgnId r0
                Right p' <- (case r.parent of Nothing => pure (Right Nothing); Just p => map (map Just) (hOf p)) | Left err => pure (Left err)
                let (flatS, flatD) = flattenJoin !(lookupNatMapOr liveBufs r.rgnId (initLiveRgn r))
                ds <- filterListST (\(_, k) => map not (containsST homeMap k)) flatD
                rebuildRgns rest (MkRegionNode r.rgnId p' r.kind r.args ds flatS (bufTerm r.term !(lookupNatMap liveBufs r.rgnId)) :: acc)
              where bufTerm : UOpId -> Maybe LiveRgn -> UOpId; bufTerm d = maybe d (.term)
        Right ndsOpt <- mapCheckedST relabel original.nodes | Left err => pure (Left err)
        Right rgs' <- rebuildRgns original.regions [] | Left err => pure (Left err)
        pure (Right ({ nodes := catMaybes ndsOpt, regions := rgs' } original, opened + merges))

-- ---------------------------------------------------------------------------
-- 3. Local non-escaping delay inlining (Memo)
-- ---------------------------------------------------------------------------

record MemoSites (0 s : Type) where { constructor MIndexed; graph : FnGraph; nodes : STMap UOpId s UOpNode; blocks : STMap RegionId s RegionNode; uses : STMap UOpId s (List UOpId); dag : Lazy Bool }
record MemoDemand where { constructor ForceAt; force : UOpNode; region : RegionNode; position : Nat; exit : Maybe Instruction }

memoPath : MemoSites s -> RegionId -> Bool -> List RegionNode -> RegionId -> ST s Bool
memoPath _ owner _ [] r = pure (owner == r)
memoPath ix owner terminal (_ :: more) r = if owner == r then pure True else do
  Just rn <- lookupST ix.blocks r | Nothing => pure False
  Just p <- pure rn.parent | Nothing => pure False
  if rn.kind == RgnSwitchArm || (rn.kind == RgnJoin && (terminal || ix.dag)) then memoPath ix owner terminal more p else pure False

memoSite : MemoSites s -> UOpNode -> UOpId -> ST s (Maybe MemoDemand)
memoSite ix delay u = do
  Just n <- lookupST ix.nodes u | Nothing => pure Nothing
  True <- pure (n.op == OpMemoForce && n.src == [delay.nodeId]) | False => pure Nothing
  Just r <- lookupST ix.blocks n.home | Nothing => pure Nothing
  Just i <- pure (findStmtIdx u r.stmts) | Nothing => pure Nothing
  Just t <- lookupST ix.nodes r.term | Nothing => pure Nothing
  let exit = if S i == length r.stmts && !(lookupST ix.uses u) == Just [r.term] && t.src == [u] then Just t.instr else Nothing
  True <- memoPath ix delay.home (exit == Just InstReturn) ix.graph.regions n.home | False => pure Nothing
  pure (Just (ForceAt n r i exit))

capturesSafe : MemoSites s -> UOpNode -> RegionNode -> MemoDemand -> ST s Bool
capturesSafe ix delay body d = do
  Just owner <- lookupST ix.blocks delay.home | Nothing => pure False
  Just i <- pure (findStmtIdx delay.nodeId owner.stmts) | Nothing => pure False
  let hostId = d.region.rgnId
      stmtSafe = \v, stmts => allListST (\u => map (maybe False (\n => not (elem v n.src) && null (childRegionsOfNode n))) (lookupST ix.nodes u)) stmts
      chainSafe : UOpId -> Nat -> RegionId -> ST s Bool
      chainSafe _ Z _ = pure False
      chainSafe v (S k) cur = if cur == owner.rgnId
        then stmtSafe v (if hostId == owner.rgnId then take (minus d.position (S i)) (drop (S i) owner.stmts) else drop (S i) owner.stmts)
        else do
          Just rn <- lookupST ix.blocks cur | Nothing => pure False
          True <- pure (rn.kind == RgnSwitchArm) | False => pure False
          ifST !(stmtSafe v (if cur == hostId then take d.position rn.stmts else rn.stmts)) (maybe (pure False) (chainSafe v k) rn.parent) (pure False)
  allListST (\(a, v) =>
    if independentValue a.argTy then pure True
    else ifST !(map (== Just [delay.nodeId]) (lookupST ix.uses v)) (pure True) (chainSafe v (S (length ix.graph.regions)) hostId)) (zip body.args delay.src)

tryDelay : MemoSites s -> UOpNode -> ST s (Maybe FnGraph)
tryDelay ix delay = do
  InstMemoDelay False r <- pure delay.instr | _ => pure Nothing
  Just body <- lookupST ix.blocks r | Nothing => pure Nothing
  True <- pure (length body.args == length delay.src && not (any (\a => classifyCapture (a.argTy, a.argMode) == LinearCap) body.args)) | False => pure Nothing
  Just users <- lookupST ix.uses delay.nodeId | Nothing => pure Nothing
  Just ds <- mapStrictST (memoSite ix delay) users | Nothing => pure Nothing
  if all (\d => d.exit == Just InstReturn) ds then returnJoin body ds
    else case ds of [one] => spliceOne body one; _ => pure Nothing
  where
    returnJoin : RegionNode -> List MemoDemand -> ST s (Maybe FnGraph)
    returnJoin body demands = do
      True <- pure (body.parent == Just delay.home) | False => pure Nothing
      True <- allListST (capturesSafe ix delay body) demands | False => pure Nothing
      Just owner <- lookupST ix.blocks delay.home | Nothing => pure Nothing
      Right items <- pure (orderedSpine owner) | Left _ => pure Nothing
      let declared = withSpine owner (map (\case Execute u => if u == delay.nodeId then Declare body.rgnId else Execute u; x => x) items)
      exits <- newSTBitSet (regionCapacity ix.graph); killed <- newSTBitSet (definitionCapacity ix.graph)
      setBitST killed delay.nodeId
      forEachST demands (\d => setBitST exits d.region.rgnId >> setBitST killed d.force.nodeId)
      kept <- filterListST (\n => map not (testBitST killed n.nodeId)) ix.graph.nodes
      nodes <- mapListST (\n => if n.op == OpReturn && !(testBitST exits n.home) then pure (mkTermNode n.nodeId n.home delay.src (InstJump body.rgnId)).node else pure n) kept
      regions <- mapListST (\rg => let here = if rg.rgnId == delay.home then declared else rg in
        if !(testBitST exits rg.rgnId) then pure (retainBindings here (take (minus (length here.stmts) 1) here.stmts))
        else pure (if rg.rgnId == body.rgnId then {kind := RgnJoin} rg else here)) ix.graph.regions
      pure (Just ({nodes := nodes, regions := regions} ix.graph))
    spliceOne : RegionNode -> MemoDemand -> ST s (Maybe FnGraph)
    spliceOne body d = do
      let g = ix.graph
          host = d.region
          cap = regionCapacity g
      True <- capturesSafe ix delay body d | False => pure Nothing
      sub <- buildChildRgnTblST False g.regions >>= \kids => collectSubtreeRegionsST cap kids body.rgnId
      inside <- newSTBitSet cap; forEachST sub (setBitST inside)
      False <- anyListST (\n => if n.op == OpTailCall then testBitST inside n.home else pure False) g.nodes | True => pure Nothing
      subst <- newSTTable (definitionCapacity g); forEachST (zip body.args delay.src) (\(a, v) => insertST subst a.argId v)
      Just t <- lookupST ix.nodes body.term | Nothing => pure Nothing
      let result = case (sub, t.instr, t.src) of { ([_], InstReturn, [v]) => Just v; _ => Nothing }
          target = case d.exit of Just (InstJump j) => Just j; _ => Nothing
      returns <- newSTBitSet cap
      case result of
        Just v => insertST subst d.force.nodeId !(lookupNatMapOr subst v v)
        Nothing => do inner <- buildChildRgnTblST True g.regions; rs <- collectSubtreeRegionsST cap inner body.rgnId; forEachST rs (setBitST returns)
      True <- pure (isJust result || isJust target) | False => pure Nothing
      let killed = [delay.nodeId, d.force.nodeId, if isJust result then body.term else host.term]
          replace = \rg => if rg == body.rgnId then host.rgnId else rg
      nodes <- mapListST (\n => do
        inputs <- remapSrcM (\u => lookupNatMapOr subst u u) n.src
        let updated = relabelNode n.nodeId (replace n.home) n inputs
        Just j <- pure target | Nothing => pure updated
        if !(testBitST returns n.home) && n.op == OpReturn then pure (mkTermNode n.nodeId updated.home updated.src (InstJump j)).node else pure updated) (filter (\n => not (elem n.nodeId killed)) g.nodes)
      let regions = map (\rg =>
            let moved = {parent $= map replace} rg
                linked = if rg.rgnId == host.rgnId then spliceRegion d.position body moved else moved
                done = if rg.rgnId == host.rgnId && isNothing result then {term := body.term} linked else linked
            in if rg.rgnId == delay.home then retainBindings done (filter (/= delay.nodeId) done.stmts) else done) (filter (\rg => rg.rgnId /= body.rgnId) g.regions)
      pure (Just ({nodes := nodes, regions := regions} g))

inlineNonEscapingMemosST : FnGraph -> ST s (FnGraph, Nat)
inlineNonEscapingMemosST g0 = go (filter localDelay g0.nodes) g0 0 where
  localDelay : UOpNode -> Bool; localDelay n = case n.instr of InstMemoDelay False _ => True; _ => False
  first : MemoSites s -> List UOpNode -> ST s (Maybe FnGraph)
  first _ [] = pure Nothing
  first ix (n :: ns) = do
    Nothing <- tryDelay ix n | Just changed => pure (Just changed)
    first ix ns
  go : List UOpNode -> FnGraph -> Nat -> ST s (FnGraph, Nat)
  go [] f k = pure (f, k)
  go (_ :: rest) f k = do
    nm <- loadNodeTblST f.nodes; rm <- loadRgnTblST f.regions; uses <- newSTTable (definitionCapacity f)
    forEachST f.nodes (indexReaders uses)
    Just changed <- first (MIndexed f nm rm uses (delay (acyclicTransfers f))) (filter localDelay f.nodes) | Nothing => pure (f, k)
    go rest changed (S k)

public export
data LocalCleanup = SimplifyJoins ConstructorRows | InlineMemos

export
cleanLocalST : LocalCleanup -> FnGraph -> ST s (Either RewriteError (FnGraph, Nat))
cleanLocalST (SimplifyJoins rows) = simplifyJoinsST rows
cleanLocalST InlineMemos = map Right . inlineNonEscapingMemosST
