-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String-writer lowering in `Linear.ST` (`STNatMap`, `STIdTable`, `STBitSet`,
||| `STWorklist`, `STVec`): transforms tail-recursive `TStr` accumulators and
||| self-recursive `SymStrConcat` builders into linear `SymStrPut*` + `TBuilder`
||| workers with tail-call promotion and canonical `SymStrFreeze` wrappers.
module UOp.Pass.StrWriter

import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Rewrite
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

public export
record StrWriterStats where
  constructor MkStrWriterStats
  tailAccLowered, selfRecLowered : Nat

public export Eq StrWriterStats where a == b = a.tailAccLowered == b.tailAccLowered && a.selfRecLowered == b.selfRecLowered
public export Show StrWriterStats where show s = "strWriter(tailAcc=" ++ show s.tailAccLowered ++ ",selfRec=" ++ show s.selfRecLowered ++ ")"
public export 0 strFreezeSymIdOk : (builtinExtSym SymStrFreeze).symId = 7; strFreezeSymIdOk = Refl
public export 0 strFreezeRetTyOk : (builtinExtSym SymStrFreeze).ret = TStr; strFreezeRetTyOk = Refl

-- Mutable `Linear.ST` graph state & helpers

record SwST (0 s : Type) where
  constructor MkSwST
  fnName : String; params : List (Ty, OwnershipMode); retTy : Ty; root : RegionId
  nextId : STRef s UOpId; rgnCap : Nat; nodes : STNatMap s UOpNode; rgns : STNatMap s RegionNode

loadSwST : FnGraph -> ST s (SwST s)
loadSwST fg = do
  let nCap = foldl (\m, nd => max m (S nd.nodeId)) (length fg.nodes) fg.nodes
      rCap = foldl (\m, rn => max m (S rn.rgnId)) (S fg.root) fg.regions
  nodes <- newSTNatMap nCap; rgns <- newSTNatMap rCap; nextRef <- newSTRef nCap
  forEachST fg.nodes (\nd => insertNatMap nodes nd.nodeId nd)
  forEachST fg.regions (\rn => insertNatMap rgns rn.rgnId rn)
  pure (MkSwST fg.fnName fg.params fg.retTy fg.root nextRef rCap nodes rgns)

allocSwIdST : SwST s -> ST s UOpId
allocSwIdST g = do nid <- readSTRef g.nextId; writeSTRef g.nextId (S nid); pure nid

addSwParamST : SwST s -> Ty -> RegionId -> Nat -> OwnershipMode -> ST s UOpId
addSwParamST g ty home slot mode = do
  nid <- allocSwIdST g
  insertNatMap g.nodes nid (mkParamNode nid ty home slot mode).node
  pure nid

addSwStmtST : SwST s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
              {auto 0 ok : opRole (instructionOp ins) = RoleStmt} -> ST s UOpId
addSwStmtST g fl ty home src ins {ok} = do
  nid <- allocSwIdST g
  insertNatMap g.nodes nid (mkStmtNode nid fl ty home src ins {ok}).node
  pure nid

killSwNodeST : SwST s -> UOpId -> RegionId -> ST s ()
killSwNodeST g uid home = insertNatMap g.nodes uid (mkPureNode uid 0 TUnit home [] (InstConst CUnit)).node

isEmptyStrST : STNatMap s UOpNode -> UOpId -> ST s Bool
isEmptyStrST nodes uid = map (\m => case m of Just nd => nd.instr == InstConst (CStr ""); Nothing => False) (lookupNatMap nodes uid)

filterNonEmptyST : STNatMap s UOpNode -> List UOpId -> ST s (List UOpId)
filterNonEmptyST _ [] = pure []; filterNonEmptyST nodes (p :: ps) = do e <- isEmptyStrST nodes p; r <- filterNonEmptyST nodes ps; pure (if e then r else p :: r)
anyInBitsST : STBitSet s -> List UOpId -> ST s Bool
anyInBitsST _ [] = pure False; anyInBitsST bs (u :: us) = do b <- testBitST bs u; ifST b (pure True) (anyInBitsST bs us)

resolveSwAliasST : Nat -> STNatMap s UOpId -> UOpId -> ST s UOpId
resolveSwAliasST Z     _  u = pure u
resolveSwAliasST (S k) mp u = do
  mn <- lookupNatMap mp u
  case mn of
    Nothing => pure u
    Just u' => ifST (u' == u) (pure u) (resolveSwAliasST k mp u')

remapListST : Nat -> STNatMap s UOpId -> List UOpId -> ST s (List UOpId)
remapListST _ _ [] = pure []; remapListST fuel mp (u :: us) = do u' <- resolveSwAliasST fuel mp u; map (u' ::) (remapListST fuel mp us)

parseStrConcat : UOpNode -> Maybe (Nat, String)
parseStrConcat nd = case nd.instr of
  InstExtCall sid nm => if resolveBuiltinSym sid nm == Just SymStrConcat then Just (sid, nm) else Nothing
  _                  => Nothing

isStrConcatNode : UOpNode -> Bool
isStrConcatNode nd = isJust (parseStrConcat nd)

strPutSymForNodeST : STNatMap s UOpNode -> UOpId -> ST s ExtSym
strPutSymForNodeST nodes pid = do
  mp <- lookupNatMap nodes pid
  pure (builtinExtSym (fromMaybe SymStrPutS (mp >>= (\p => strPutSymForTy p.ty))))

||| Emit a chain of fixed-arity `OpExtCall SymStrPut* [bld, piece]` statements.
||| If `mReuseUid` is `Just uid` and `parts` is non-empty, the final node reuses `uid`
||| so downstream references stay intact without remapping.
emitStrPutChainST : SwST s -> RegionId -> Bits16 -> UOpId -> List UOpId -> Maybe UOpId -> ST s (UOpId, List UOpId)
emitStrPutChainST _ _ _ bIn [] _ = pure (bIn, [])
emitStrPutChainST g rid fl bIn [p] (Just uid) = do
  sym <- strPutSymForNodeST g.nodes p
  insertNatMap g.nodes uid (mkStmtNode uid fl TBuilder rid [bIn, p] (InstExtCall sym.symId sym.name)).node
  pure (uid, [uid])
emitStrPutChainST g rid fl bIn [p] Nothing = do
  sym <- strPutSymForNodeST g.nodes p
  nid <- addSwStmtST g 0 TBuilder rid [bIn, p] (InstExtCall sym.symId sym.name)
  pure (nid, [nid])
emitStrPutChainST g rid fl bIn (p :: ps) mReuse = do
  sym <- strPutSymForNodeST g.nodes p
  nid <- addSwStmtST g 0 TBuilder rid [bIn, p] (InstExtCall sym.symId sym.name)
  (lastId, restIds) <- emitStrPutChainST g rid fl nid ps mReuse
  pure (lastId, nid :: restIds)

spliceStmt : UOpId -> List UOpId -> List UOpId -> List UOpId
spliceStmt _ _ [] = []
spliceStmt target repl (s :: ss) = if s == target then repl ++ ss else s :: spliceStmt target repl ss

effectsCanEliminate : Effects -> Bool; effectsCanEliminate e = not e.io && not e.crash && not e.diverge && not e.exit && not e.wait
nthList : Nat -> List a -> Maybe a; nthList _ [] = Nothing; nthList Z (x :: _) = Just x; nthList (S k) (_ :: xs) = nthList k xs
setNth : Nat -> a -> List a -> List a; setNth _ _ [] = []; setNth Z v (_ :: xs) = v :: xs; setNth (S k) v (x :: xs) = x :: setNth k v xs
splitAtList : Nat -> List a -> (List a, List a); splitAtList Z xs = ([], xs); splitAtList _ [] = ([], []); splitAtList (S k) (x :: xs) = let (l, r) = splitAtList k xs in (x :: l, r)
isNamedCall : Op -> String -> UOpNode -> Bool; isNamedCall op nm nd = nd.op == op && case nd.arg of ArgCall _ cn => cn == nm; _ => False
switchTargets : ArgPayload -> List RegionId; switchTargets (ArgSwitch arms d) = map Builtin.snd arms ++ [d]; switchTargets _ = []

uniqueFnNameSet : SortedSet String -> Nat -> String -> String
uniqueFnNameSet used bound base = if not (contains base used) then base else go (S bound) 1 where
  go : Nat -> Nat -> String; go Z k = base ++ "_" ++ show k
  go (S fuel) k = let c = base ++ "_" ++ show k in if not (contains c used) then c else go fuel (S k)

isSimpleSwitchTree : FnGraph -> Bool
isSimpleSwitchTree fg =
  fg.retTy == TStr && not (null fg.regions) && chkN 0 fg.nodes && chkR 0 fg.regions && fg.root < length fg.regions
  && all (\rn => (rn.kind == RgnFnBody || rn.kind == RgnSwitchArm) && (rn.rgnId == fg.root || null rn.params)) fg.regions
  && all (\nd => elem nd.op [ OpConst, OpParam, OpAlu, OpCast, OpWhere, OpSwitch, OpReturn, OpCall, OpTailCall, OpGuard
                            , OpCrash, OpUnreachable, OpCon, OpField, OpTag, OpExtCall, OpMemoForce, OpArrayIndex, OpArrayView ]) fg.nodes
  where
    chkN : Nat -> List UOpNode -> Bool; chkN _ [] = True; chkN i (n :: ns) = n.nodeId == i && chkN (S i) ns
    chkR : Nat -> List RegionNode -> Bool; chkR _ [] = True; chkR i (r :: rs) = r.rgnId == i && chkR (S i) rs

isSafeToHoistST : (String -> Bool) -> STNatMap s UOpNode -> UOpId -> ST s Bool
isSafeToHoistST isPureCallee nodes uid = do
  Just nd <- lookupNatMap nodes uid | Nothing => pure False
  pure (case nd.op of
    OpCall    => case nd.arg of ArgCall _ nm => isPureCallee nm; _ => False
    OpExtCall => case nd.arg of
      ArgExtSym sid nm => case resolveBuiltinSym sid nm of
        Just bs => let sym = builtinExtSym bs
                   in effectsCanEliminate sym.effects && (sym.mem /= MemWrite || sym.flags.foldable) && not sym.flags.writesRc && not sym.flags.isFork
        Nothing => False
      _ => False
    o => elem o [OpConst, OpParam, OpAlu, OpCast, OpWhere, OpField, OpTag, OpArrayIndex, OpArrayView, OpCon])

buildWrapper : String -> List (Ty, OwnershipMode) -> Nat -> String -> Maybe Nat -> FnGraph
buildWrapper origName origParams swIdx swName accIdx =
  let (pIds, nodesP) = mkParams 0 origParams
      b0Id = length nodesP; b0 = (mkPureNode b0Id 0 TBuilder 0 [] (InstConst CEmptyBuilder)).node
      putS = builtinExtSym SymStrPutS
      (stmts0, args, nodes1) =
        case accIdx >>= (\ai => map (ai,) (nthList ai pIds)) of
          Just (ai, pAcc) => let b1Id = S b0Id in ([b1Id], setNth ai b1Id pIds, nodesP ++ [b0, (mkStmtNode b1Id 0 TBuilder 0 [b0Id, pAcc] (InstExtCall putS.symId putS.name)).node])
          Nothing => ([], b0Id :: pIds, nodesP ++ [b0])
      bOutId = length nodes1; frz = builtinExtSym SymStrFreeze; sId = S bOutId; retId = S sId
      tailN = [ (mkStmtNode bOutId 0 TBuilder 0 args (InstCall swIdx swName)).node
              , (mkStmtNode sId 0 TStr 0 [bOutId] (InstExtCall frz.symId frz.name)).node
              , (mkTermNode retId 0 TUnit 0 [sId] InstReturn).node ]
  in MkFnGraph origName origParams TStr 0 (nodes1 ++ tailN) [mkRootRegion 0 pIds (stmts0 ++ [bOutId, sId]) retId]
  where
    mkParams : Nat -> List (Ty, OwnershipMode) -> (List UOpId, List UOpNode)
    mkParams _ [] = ([], [])
    mkParams i ((t, m) :: rest) = let (ids, nds) = mkParams (S i) rest in (i :: ids, (mkParamNode i t 0 i m).node :: nds)

-- Pass 1: Tail-recursive String accumulator lowering (`STBitSet` + `STVec`)

checkTailAccST : SwST s -> STBitSet s -> Nat -> UOpId -> ST s (Maybe (STBitSet s))
checkTailAccST g inSt accIdx accId = do
  nCap <- readSTRef g.nextId; chain <- newSTBitSet nCap; cats <- newSTBitSet nCap; stk <- newSTVec g.rgnCap
  cntRef <- newSTRef (the Nat 0); okRef <- newSTRef True; curBRef <- newSTRef accId
  setBitST chain accId; _ <- pushSTVec stk (g.root, accId)
  whileFuelST (S g.rgnCap) (do
    True <- readSTRef okRef | False => pure False
    Just (rid, curB0) <- popSTVec stk | Nothing => pure False
    Just rn <- lookupNatMap g.rgns rid | Nothing => do writeSTRef okRef False; pure False
    writeSTRef curBRef curB0
    forEachST rn.stmts (\sid => do
      True <- readSTRef okRef | False => pure ()
      Just nd <- lookupNatMap g.nodes sid | Nothing => writeSTRef okRef False
      curB <- readSTRef curBRef
      ifST (isStrConcatNode nd)
        (case nd.src of
          (s0 :: parts) =>
            ifST (s0 == curB)
              (do bad <- anyInBitsST chain parts
                  ifST bad (writeSTRef okRef False) (do setBitST chain sid; setBitST cats sid; modifySTRef cntRef S; writeSTRef curBRef sid))
              (do bad <- anyInBitsST chain nd.src; whenST bad (writeSTRef okRef False))
          [] => pure ())
        (do bad <- anyInBitsST chain nd.src; whenST bad (writeSTRef okRef False)))
    True <- readSTRef okRef | False => pure False
    Just tn <- lookupNatMap g.nodes rn.term | Nothing => do writeSTRef okRef False; pure False
    curB <- readSTRef curBRef
    case tn.op of
      OpReturn => whenST (tn.src /= [curB]) (writeSTRef okRef False)
      OpTailCall => do
        ob <- otherUses 0 tn.src chain
        whenST (not (isNamedCall OpTailCall g.fnName tn && length tn.src == length g.params && nthList accIdx tn.src == Just curB && not ob)) (writeSTRef okRef False)
      OpSwitch => case tn.src of
        [scrut] => do bad <- testBitST chain scrut
                      ifST bad (writeSTRef okRef False) (forEachST (switchTargets tn.arg) (\ar => do _ <- pushSTVec stk (ar, curB); pure ()))
        _ => writeSTRef okRef False
      OpCrash       => do bad <- anyInBitsST chain tn.src; whenST bad (writeSTRef okRef False)
      OpUnreachable => do bad <- anyInBitsST chain tn.src; whenST bad (writeSTRef okRef False)
      _             => writeSTRef okRef False
    pure True)
  ok <- readSTRef okRef; rem <- lenSTVec stk; cnt <- readSTRef cntRef
  let True = ok && rem == 0 && cnt > 0 | False => pure Nothing
  allNodes <- valuesNatMap g.nodes
  forEachST allNodes (\nd => do
    True <- readSTRef okRef | False => pure ()
    False <- testBitST inSt nd.nodeId | True => pure ()
    bad <- anyInBitsST chain nd.src; whenST bad (writeSTRef okRef False))
  ok2 <- readSTRef okRef; pure (if ok2 then Just cats else Nothing)
  where
    otherUses : Nat -> List UOpId -> STBitSet s -> ST s Bool
    otherUses _ [] _ = pure False; otherUses idx (s :: ss) ch = ifST (idx == accIdx) (otherUses (S idx) ss ch) (do h <- testBitST ch s; ifST h (pure True) (otherUses (S idx) ss ch))

tryLowerTailAcc : SortedSet String -> Nat -> Nat -> FnGraph -> Maybe (FnGraph, FnGraph, String)
tryLowerTailAcc usedNames nameBound swIdx fg =
  if any (isNamedCall OpCall fg.fnName) fg.nodes || not (any (isNamedCall OpTailCall fg.fnName) fg.nodes) then Nothing
  else runST (\s => do
    g <- loadSwST {s} fg; nCap <- readSTRef g.nextId
    Just rootR <- lookupNatMap g.rgns g.root | Nothing => pure Nothing
    inSt <- newSTBitSet nCap
    forEachST fg.regions (\rn => do setBitST inSt rn.term; forEachST rn.stmts (setBitST inSt))
    tryParams g inSt 0 fg.params rootR.params)
  where
    rewriteTailAccStmts : SwST s -> STBitSet s -> STNatMap s UOpId -> RegionId -> List UOpId -> ST s (List UOpId)
    rewriteTailAccStmts _ _ _ _ [] = pure []
    rewriteTailAccStmts g cats aliasMap rid (sid :: rest) = do
      isCat <- testBitST cats sid
      ifST isCat
        (do Just nd <- lookupNatMap g.nodes sid | Nothing => rewriteTailAccStmts g cats aliasMap rid rest
            case nd.src of
              (bIn0 :: parts) => do
                bIn <- lookupNatMapOr aliasMap bIn0 bIn0
                cl  <- filterNonEmptyST g.nodes parts
                ifST (null cl)
                  (do killSwNodeST g sid rid; insertNatMap aliasMap sid bIn; rewriteTailAccStmts g cats aliasMap rid rest)
                  (do (_, chainIds) <- emitStrPutChainST g rid nd.flags bIn cl (Just sid)
                      more <- rewriteTailAccStmts g cats aliasMap rid rest
                      pure (chainIds ++ more))
              [] => map (sid ::) (rewriteTailAccStmts g cats aliasMap rid rest))
        (map (sid ::) (rewriteTailAccStmts g cats aliasMap rid rest))

    tryParams : SwST s -> STBitSet s -> Nat -> List (Ty, OwnershipMode) -> List UOpId -> ST s (Maybe (FnGraph, FnGraph, String))
    tryParams g inSt accIdx ((pty, _) :: ps) (accId :: rps) =
      ifST (pty /= TStr) (tryParams g inSt (S accIdx) ps rps) (do
        Just cats <- checkTailAccST g inSt accIdx accId | Nothing => tryParams g inSt (S accIdx) ps rps
        let swName = uniqueFnNameSet usedNames nameBound (fg.fnName ++ "__sw")
        nCap <- readSTRef g.nextId
        aliasMap <- newSTNatMap nCap
        Just accNd <- lookupNatMap g.nodes accId | Nothing => pure Nothing
        insertNatMap g.nodes accId ({ ty := TBuilder, instr := InstParam accIdx Owned } accNd)
        forEachST fg.regions (\rn => do
          newStmts <- rewriteTailAccStmts g cats aliasMap rn.rgnId rn.stmts
          insertNatMap g.rgns rn.rgnId ({ stmts := newStmts } rn))
        allN <- valuesNatMap g.nodes
        forEachST allN (\nd => do
          src' <- remapListST nCap aliasMap nd.src
          let nd1 = { src := src' } nd
          let nd2 = if isNamedCall OpTailCall fg.fnName nd1 then { instr := InstTailCall swIdx swName } nd1 else nd1
          insertNatMap g.nodes nd.nodeId nd2)
        cleanNodes <- valuesNatMap g.nodes
        cleanRgns  <- valuesNatMap g.rgns
        let sw = MkFnGraph swName (setNth accIdx (TBuilder, Owned) fg.params) TBuilder g.root cleanNodes cleanRgns
        pure (Just (buildWrapper fg.fnName fg.params swIdx swName (Just accIdx), sw, swName)))
    tryParams _ _ _ _ _ = pure Nothing

-- Pass 2a: Sink self-calls into switch arms (`STWorklist VisitOnce` + `STBitSet`)

isDeadArmST : SwST s -> RegionId -> ST s Bool
isDeadArmST g rid = do
  Just rn <- lookupNatMap g.rgns rid | Nothing => pure False
  let True = null rn.stmts | False => pure False
  Just tn <- lookupNatMap g.nodes rn.term | Nothing => pure False
  pure (tn.op == OpUnreachable || case (tn.op, tn.arg) of (OpCrash, ArgCrash CrashPremiseFalse _) => True; _ => False)

data SinkSuffixInst = SufCall Nat String | SufConcat Nat String

sinkOneSelfCallST : String -> (String -> Bool) -> SwST s -> ST s Bool
sinkOneSelfCallST origName isPureCallee g = do
  allRgns <- valuesNatMap g.rgns; allNodes <- valuesNatMap g.nodes; nCap <- readSTRef g.nextId
  children <- newSTNatMap g.rgnCap
  forEachST allRgns (\rn => whenJustST rn.parent (\p => consNatMap children p rn.rgnId))
  tryRgns children allNodes nCap allRgns
  where
    findSelfIdx : Nat -> List UOpId -> ST s (Maybe (Nat, SinkSuffixInst))
    findSelfIdx _ [] = pure Nothing
    findSelfIdx i (s :: ss) = do
      mnd <- lookupNatMap g.nodes s
      case mnd of
        Just nd => case nd.instr of
          InstCall fid cn => ifST (cn == origName) (pure (Just (i, SufCall fid cn))) (findSelfIdx (S i) ss)
          _               => findSelfIdx (S i) ss
        Nothing => findSelfIdx (S i) ss

    tryOneRgn : STNatMap s (List RegionId) -> List UOpNode -> Nat -> RegionNode -> ST s Bool
    tryOneRgn children allNodes nCap rn = do
      Just tn <- lookupNatMap g.nodes rn.term | Nothing => pure False
      let True = tn.op == OpSwitch | False => pure False
      Just (ci, selfInst) <- findSelfIdx 0 rn.stmts | Nothing => pure False
      let (before, selfU :: tailSt) = splitAtList ci rn.stmts | (_, []) => pure False
      sufBits <- newSTBitSet nCap; sufVec <- newSTVec (S (length tailSt)); stayVec <- newSTVec (length tailSt)
      okPart <- newSTRef True; setBitST sufBits selfU; _ <- pushSTVec sufVec (selfU, selfInst)
      forEachST tailSt (\u => do
        True <- readSTRef okPart | False => pure ()
        Just nd <- lookupNatMap g.nodes u | Nothing => writeSTRef okPart False
        usesSuf <- anyInBitsST sufBits nd.src
        ifST usesSuf
          (case parseStrConcat nd of
            Just (sid, nm) => do setBitST sufBits u; _ <- pushSTVec sufVec (u, SufConcat sid nm); pure ()
            Nothing        => writeSTRef okPart False)
          (do safe <- isSafeToHoistST isPureCallee g.nodes u
              ifST (isNamedCall OpCall origName nd || not safe) (writeSTRef okPart False) (do _ <- pushSTVec stayVec u; pure ())))
      True <- readSTRef okPart | False => pure False
      badCur <- newSTRef False
      forEachST allNodes (\nd => whenST (nd.home == rn.rgnId) (do
        False <- testBitST sufBits nd.nodeId | True => pure ()
        uses <- anyInBitsST sufBits nd.src; whenST uses (writeSTRef badCur True)))
      False <- readSTRef badCur | True => pure False
      suffix <- toListSTVec sufVec; stay <- toListSTVec stayVec
      let arms = switchTargets tn.arg
      armPlan <- newSTVec (length arms); anyUses <- newSTRef False; allOk <- newSTRef True
      forEachST arms (\ar => do
        wl <- newVisitWorklist g.rgnCap; _ <- pushWorklist wl ar
        drainVisitOnce wl (\r => do ks <- lookupNatMapOr children r []; pushAllWorklist wl ks)
        let subBits = visitedSet wl
        needBits <- newSTBitSet nCap
        forEachST allNodes (\nd => do
          True <- testBitST subBits nd.home | False => pure ()
          forEachST nd.src (\s => do inSuf <- testBitST sufBits s; whenST inSuf (setBitST needBits s)))
        forEachST (reverse suffix) (\(u, _) => do
          True <- testBitST needBits u | False => pure ()
          Just nd <- lookupNatMap g.nodes u | Nothing => pure ()
          forEachST nd.src (\s => do inSuf <- testBitST sufBits s; whenST inSuf (setBitST needBits s)))
        emp <- isEmptyST needBits
        ifST (not emp) (writeSTRef anyUses True) (do dead <- isDeadArmST g ar; unlessST dead (writeSTRef allOk False))
        _ <- pushSTVec armPlan (ar, subBits, needBits); pure ())
      au <- readSTRef anyUses; ao <- readSTRef allOk
      let True = au && ao | False => pure False
      plans <- toListSTVec armPlan
      forEachST plans (\(ar, subBits, needBits) => do
        False <- isEmptyST needBits | True => pure ()
        sMap <- newSTNatMap nCap; cloned <- newSTVec (length suffix)
        forEachST suffix (\(u, sInst) => do
          True <- testBitST needBits u | False => pure ()
          Just nd <- lookupNatMap g.nodes u | Nothing => pure ()
          newSrc <- remapListST 1 sMap nd.src
          nid <- case sInst of
            SufCall fid cn   => addSwStmtST g 0 nd.ty ar newSrc (InstCall fid cn)
            SufConcat sid nm => addSwStmtST g 0 nd.ty ar newSrc (InstExtCall sid nm)
          insertNatMap sMap u nid; _ <- pushSTVec cloned nid; pure ())
        forEachST allNodes (\nd => do
          True <- testBitST subBits nd.home | False => pure ()
          Just curNd <- lookupNatMap g.nodes nd.nodeId | Nothing => pure ()
          newSrc <- remapListST 1 sMap curNd.src; insertNatMap g.nodes nd.nodeId ({ src := newSrc } curNd))
        cIds <- toListSTVec cloned; Just arn <- lookupNatMap g.rgns ar | Nothing => pure ()
        insertNatMap g.rgns ar ({ stmts := cIds ++ arn.stmts } arn))
      insertNatMap g.rgns rn.rgnId ({ stmts := before ++ stay } rn)
      forEachST suffix (\(u, _) => killSwNodeST g u rn.rgnId); pure True

    tryRgns : STNatMap s (List RegionId) -> List UOpNode -> Nat -> List RegionNode -> ST s Bool
    tryRgns _ _ _ [] = pure False; tryRgns ch allN nCap (rn :: rest) = do hit <- tryOneRgn ch allN nCap rn; ifST hit (pure True) (tryRgns ch allN nCap rest)

-- Pass 2b: Self-recursive `SymStrConcat` lowering (`STIdTable` + `STWorklist VisitOnce`)

splitOnSelfST : STNatMap s UOpNode -> UOpId -> List UOpId -> ST s (Maybe (List UOpId, List UOpId))
splitOnSelfST nodes selfId srcs = go srcs [] where
  go : List UOpId -> List UOpId -> ST s (Maybe (List UOpId, List UOpId))
  go [] _ = pure Nothing
  go (x :: xs) preRev =
    ifST (x == selfId)
      (ifST (elem selfId xs) (pure Nothing) (do pre <- filterNonEmptyST nodes (reverse preRev); post <- filterNonEmptyST nodes xs; pure (Just (pre, post))))
      (go xs (x :: preRev))

collectHoistST : (String -> Bool) -> SwST s -> RegionId -> STNatMap s Nat -> Nat -> Nat -> Nat -> List UOpId -> ST s (Maybe (STBitSet s))
collectHoistST isPureCallee g rid stmtIdx nStmts sp catPos pre = do
  nCap <- readSTRef g.nextId; wl <- newVisitWorklist nCap; hoist <- newSTBitSet nStmts; okRef <- newSTRef True
  pushAllWorklist wl pre
  drainVisitOnce wl (\u => do
    True <- readSTRef okRef | False => pure ()
    Just nd <- lookupNatMap g.nodes u | Nothing => pure ()
    unlessST (nd.home /= rid || nd.op == OpParam || nd.op == OpConst) (do
      mi <- lookupNatMap stmtIdx u
      case mi of
        Just idx => whenST (idx >= sp) (do
          safe <- isSafeToHoistST isPureCallee g.nodes u
          ifST (idx == sp || idx >= catPos || not safe) (writeSTRef okRef False) (do setBitST hoist idx; pushAllWorklist wl nd.src))
        Nothing => pushAllWorklist wl nd.src))
  ok <- readSTRef okRef; pure (if ok then Just hoist else Nothing)

tryLowerSelfRec : TypeEnv -> (String -> Effects) -> (String -> Bool) -> (String -> Bool) ->
                  SortedSet String -> Nat -> Nat -> FnGraph -> Maybe (FnGraph, FnGraph, String)
tryLowerSelfRec tenv fnEff fnWrites isPureCallee usedNames nameBound swIdx fg0 =
  let origName = fg0.fnName; origParams = fg0.params; arity = length origParams
      swName = uniqueFnNameSet usedNames nameBound (origName ++ "__sw")
  in if not (any (\nd => isNamedCall OpCall origName nd && length nd.src == arity) fg0.nodes) then Nothing
     else case runST (\s => do
            g <- loadSwST {s} fg0; whileFuelST (S g.rgnCap) (sinkOneSelfCallST origName isPureCallee g)
            nCap <- readSTRef g.nextId; uses <- newSTIdTable nCap (the Nat 0); allN <- valuesNatMap g.nodes
            forEachST allN (\nd => forEachST nd.src (\u => modifyIdTable uses u S))
            Just rootR <- lookupNatMap g.rgns g.root | Nothing => pure Nothing
            forEachST rootR.params (\pid => do
              Just pnd <- lookupNatMap g.nodes pid | Nothing => pure ()
              case pnd.instr of InstParam idx m => insertNatMap g.nodes pid ({ instr := InstParam (S idx) m } pnd); _ => pure ())
            bParam <- addSwParamST g TBuilder g.root 0 Owned
            insertNatMap g.rgns g.root ({ params := bParam :: rootR.params } rootR)
            allRgns <- valuesNatMap g.rgns; anyRecRef <- newSTRef False
            ok <- transformAll origName arity swName bParam uses anyRecRef g allRgns
            anyRec <- readSTRef anyRecRef
            let True = ok && anyRec | False => pure Nothing
            ns <- valuesNatMap g.nodes; rs <- valuesNatMap g.rgns
            pure (Just (MkFnGraph swName ((TBuilder, Owned) :: origParams) TBuilder g.root ns rs))) of
          Nothing => Nothing
          Just swRaw => let (swOpt, _) = dceAndCompactFn tenv fnEff fnWrites swRaw
                        in Just (buildWrapper origName origParams swIdx swName Nothing, swOpt, swName)
  where
    selfPosST : String -> Nat -> STNatMap s UOpNode -> Nat -> List UOpId -> ST s (Maybe (List Nat))
    selfPosST _ _ _ _ [] = pure (Just [])
    selfPosST oN ar nodes idx (u :: us) = do
      Just nd <- lookupNatMap nodes u | Nothing => pure Nothing
      ifST (isNamedCall OpCall oN nd)
        (ifST (length nd.src /= ar) (pure Nothing) (map (map (idx ::)) (selfPosST oN ar nodes (S idx) us)))
        (selfPosST oN ar nodes (S idx) us)

    filterIdxST : (Nat -> UOpId -> ST s Bool) -> Nat -> List UOpId -> ST s (List UOpId)
    filterIdxST _ _ [] = pure []; filterIdxST p i (x :: xs) = do k <- p i x; r <- filterIdxST p (S i) xs; pure (if k then x :: r else r)

    rewritePostST : SwST s -> RegionId -> UOpId -> UOpId -> List UOpId -> UOpId -> List UOpId -> ST s (List UOpId)
    rewritePostST _ _ _ _ _ _ [] = pure []
    rewritePostST g rid selfId retV post termId (sid :: rest) =
      ifST (sid == retV && retV /= selfId)
        (ifST (not (null post))
          (do mnd <- lookupNatMap g.nodes sid
              let fl = maybe 0 (.flags) mnd
              (_, chainIds) <- emitStrPutChainST g rid fl selfId post (Just sid)
              more <- rewritePostST g rid selfId retV post termId rest
              pure (chainIds ++ more))
          (do killSwNodeST g sid rid
              mtn <- lookupNatMap g.nodes termId; whenJustST mtn (\tn => insertNatMap g.nodes termId ({ src := [selfId] } tn))
              rewritePostST g rid selfId retV post termId rest))
        (map (sid ::) (rewritePostST g rid selfId retV post termId rest))

    transformOne : String -> Nat -> String -> UOpId -> STIdTable s Nat -> STRef s Bool -> SwST s -> RegionNode -> ST s Bool
    transformOne oN ar swN bP uses anyRecRef g rn = do
      let rid = rn.rgnId; oldSt = rn.stmts; termId = rn.term
      Just selfPos <- selfPosST oN ar g.nodes 0 oldSt | Nothing => pure False
      Just tn <- lookupNatMap g.nodes termId | Nothing => pure False
      case tn.instr of
        InstSwitch _ _ => pure (null selfPos); InstCrash _ _ => pure (null selfPos); InstUnreachable _ => pure (null selfPos)
        InstTailCall fn cn => do
          let True = null selfPos | False => pure False
          ifST (cn == oN)
            (ifST (length tn.src /= ar) (pure False) (do insertNatMap g.nodes termId ({ src := bP :: tn.src, instr := InstTailCall swIdx swN } tn); pure True))
            (do let putS = builtinExtSym SymStrPutS
                cId <- addSwStmtST g 0 TStr rid tn.src (InstCall fn cn)
                bwId <- addSwStmtST g 0 TBuilder rid [bP, cId] (InstExtCall putS.symId putS.name)
                insertNatMap g.nodes termId (mkTermNode termId 0 TUnit rid [bwId] InstReturn).node
                insertNatMap g.rgns rid ({ stmts := oldSt ++ [cId, bwId] } rn); pure True)
        InstReturn => do
          let [retV] = tn.src | _ => pure False
          case selfPos of
            [] => do
              emp <- isEmptyStrST g.nodes retV
              ifST emp (do insertNatMap g.nodes termId ({ src := [bP] } tn); pure True) (do
                Just rv <- lookupNatMap g.nodes retV | Nothing => pure False
                uCnt <- readIdTableOr uses retV 0
                ifST (isStrConcatNode rv && rv.home == rid && uCnt == 1)
                  (do cl <- filterNonEmptyST g.nodes rv.src
                      ifST (null cl)
                        (do killSwNodeST g retV rid
                            insertNatMap g.nodes termId ({ src := [bP] } tn)
                            insertNatMap g.rgns rid ({ stmts := spliceStmt retV [] oldSt } rn); pure True)
                        (do (_, chainIds) <- emitStrPutChainST g rid rv.flags bP cl (Just retV)
                            insertNatMap g.rgns rid ({ stmts := spliceStmt retV chainIds oldSt } rn); pure True))
                  (do sym <- strPutSymForNodeST g.nodes retV
                      bwId <- addSwStmtST g 0 TBuilder rid [bP, retV] (InstExtCall sym.symId sym.name)
                      insertNatMap g.nodes termId ({ src := [bwId] } tn); insertNatMap g.rgns rid ({ stmts := oldSt ++ [bwId] } rn); pure True))
            [sp] => do
              let Just selfId = nthList sp oldSt | Nothing => pure False
              1 <- readIdTableOr uses selfId 0 | _ => pure False
              stmtIdx <- newSTNatMap (length oldSt); iRef <- newSTRef (the Nat 0)
              forEachST oldSt (\u => do i <- readSTRef iRef; writeSTRef iRef (S i); insertNatMap stmtIdx u i)
              Just (catPos, pre, post, didRec) <-
                (ifST (retV == selfId) (pure (Just (sp, the (List UOpId) [], the (List UOpId) [], False))) (do
                  Just rv <- lookupNatMap g.nodes retV | Nothing => pure Nothing
                  1 <- readIdTableOr uses retV 0 | _ => pure Nothing
                  let True = isStrConcatNode rv && rv.home == rid | False => pure Nothing
                  Just cPos <- lookupNatMap stmtIdx retV | Nothing => pure Nothing
                  let True = cPos > sp | False => pure Nothing
                  Just (pre, post) <- splitOnSelfST g.nodes selfId rv.src | Nothing => pure Nothing
                  pure (Just (cPos, pre, post, not (null pre) || not (null post))))) | Nothing => pure False
              Just hoist <- collectHoistST isPureCallee g rid stmtIdx (length oldSt) sp catPos pre | Nothing => pure False
              whenST didRec (writeSTRef anyRecRef True)
              let beforeSp = Builtin.fst (splitAtList sp oldSt)
              hoisted <- filterIdxST (\i, _ => ifST (i > sp) (testBitST hoist i) (pure False)) 0 oldSt
              (bIn, newStPre) <- ifST (null pre) (pure (bP, beforeSp ++ hoisted)) (do
                (wId, preIds) <- emitStrPutChainST g rid 0 bP pre Nothing; pure (wId, beforeSp ++ hoisted ++ preIds))
              trailing <- filterIdxST (\i, s => ifST (i > sp && s /= retV) (map not (testBitST hoist i)) (pure False)) 0 oldSt
              Just selfNd <- lookupNatMap g.nodes selfId | Nothing => pure False
              ifST (null post && null trailing)
                (do killSwNodeST g selfId rid; whenST (retV /= selfId) (killSwNodeST g retV rid)
                    insertNatMap g.nodes termId (mkTermNode termId 0 TUnit rid (bIn :: selfNd.src) (InstTailCall swIdx swN)).node
                    insertNatMap g.rgns rid ({ stmts := newStPre } rn); pure True)
                (do insertNatMap g.nodes selfId ({ ty := TBuilder, src := bIn :: selfNd.src, instr := InstCall swIdx swN } selfNd)
                    remSt <- filterIdxST (\i, _ => ifST (i > sp) (map not (testBitST hoist i)) (pure False)) 0 oldSt
                    finalTail <- rewritePostST g rid selfId retV post termId remSt
                    insertNatMap g.rgns rid ({ stmts := newStPre ++ (selfId :: finalTail) } rn); pure True)
            _ => pure False
        _ => pure False

    transformAll : String -> Nat -> String -> UOpId -> STIdTable s Nat -> STRef s Bool -> SwST s -> List RegionNode -> ST s Bool
    transformAll _ _ _ _ _ _ _ [] = pure True; transformAll oN ar swN bP us rec g (rn :: rest) = do ok <- transformOne oN ar swN bP us rec g rn; ifST ok (transformAll oN ar swN bP us rec g rest) (pure False)

-- Module entry point

public export
lowerStringWritersWithStats : UIRModule -> (UIRModule, StrWriterStats)
lowerStringWritersWithStats mod =
  let origN = length mod.fns; tenv = UOp.Pass.Rewrite.moduleTypeEnv mod
      effMap = computeFnEffectsMap tenv mod.fns; wrMap = computeFnWritesMemMap mod.fns
      fnEff = \nm => fromMaybe (MkEffects True True True True True) (lookup nm effMap)
      fnWr = \nm => fromMaybe True (lookup nm wrMap); isPure = \nm => effectsCanEliminate (fnEff nm) && not (fnWr nm)
      (_, _, _, rewRev, addRev, st) = foldl (step tenv fnEff fnWr isPure) (fromList (map (.fnName) mod.fns), origN, origN, [], [], MkStrWriterStats 0 0) mod.fns
  in ({ fns := reverse rewRev ++ reverse addRev } mod, st)
  where
    step : TypeEnv -> (String -> Effects) -> (String -> Bool) -> (String -> Bool) ->
           (SortedSet String, Nat, Nat, List FnGraph, List FnGraph, StrWriterStats) -> FnGraph ->
           (SortedSet String, Nat, Nat, List FnGraph, List FnGraph, StrWriterStats)
    step tenv fnEff fnWr isPure (used, bnd, idx, rew, add, st) fg =
      if not (isSimpleSwitchTree fg) then (used, bnd, idx, fg :: rew, add, st)
      else case tryLowerTailAcc used bnd idx fg of
        Just (w, sw, swN) => (insert swN used, S bnd, S idx, w :: rew, sw :: add, { tailAccLowered $= S } st)
        Nothing => case tryLowerSelfRec tenv fnEff fnWr isPure used bnd idx fg of
          Just (w, sw, swN) => (insert swN used, S bnd, S idx, w :: rew, sw :: add, { selfRecLowered $= S } st)
          Nothing => (used, bnd, idx, fg :: rew, add, st)

public export lowerStringWriters : UIRModule -> UIRModule; lowerStringWriters = Builtin.fst . lowerStringWritersWithStats
