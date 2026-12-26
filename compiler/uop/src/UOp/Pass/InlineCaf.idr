-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| O(V + E) SCC cycle detection and pure CAF memoization
||| (`memoizePureCafs`) backed by flat O(1) `Linear.ST` tables and bitsets.
module UOp.Pass.InlineCaf

import Data.List
import Data.Maybe
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Both the module inventory and each CAF's reachable subset are keyed
-- by logical sum names, which need not be declaration ordinals.
CafSums : Type
CafSums = KeyIndex (Nat, List (List Ty))

-- Only cache tables whose element reads cannot expose a shared owner.
tableElement : CafSums -> Ty -> Bool
tableElement sums (TSum sid) = case map (classifySum . snd) (lookupKey sid sums) of
  Just (SLPureEnum _) => True
  _ => False
tableElement _ el = isPrimScalarTy el || el == TChar || case el of TFin _ => True; _ => False

isPureCafRetTyST : CafSums -> Nat -> Bool -> Ty -> ST s Bool
isPureCafRetTyST sumTbl bound readOnly rootTy = do
  seen <- newSTRef (the (SS.SortedSet Nat) SS.empty)
  stk  <- newSTVec 16
  _    <- pushSTVec stk rootTy
  okRef <- newSTRef True
  whileFuelST bound (do
    ok <- readSTRef okRef
    ifST (not ok) (pure False) (do
      mt <- popSTVec stk
      case mt of
        Nothing => pure False
        Just t  =>
          case t of
            TSum sid => do
              case lookupKey sid sumTbl of
                Nothing    => do writeSTRef okRef False; pure False
                Just (_, ctors) => do
                  visited <- readSTRef seen
                  unlessST (SS.contains sid visited) (do
                    writeSTRef seen (SS.insert sid visited)
                    forEachST ctors (\fs => forEachST fs (\ft => do _ <- pushSTVec stk ft; pure ())))
                  pure True
            TIOArray el => ifST (readOnly && tableElement sumTbl el)
                                (pure True) (do writeSTRef okRef False; pure False)
            TProd es => do forEachST es (\et => do _ <- pushSTVec stk et; pure ()); pure True
            TMemo a  => do _ <- pushSTVec stk a; pure True
            TBool    => pure True
            TInt _ _ => pure True
            TF32     => pure True
            TF64     => pure True
            TChar    => pure True
            TFin _   => pure True
            TBig     => pure True
            TStr     => pure True
            TUnit    => pure True
            _        => do writeSTRef okRef False; pure False))
  left <- lenSTVec stk
  ok   <- readSTRef okRef
  pure (ok && left == 0)

buildsTable : UOpNode -> Bool
buildsTable nd = case (nd.instr, nd.ty) of
  (InstArrayBuild 1 _, TIOArray _) => True
  _ => False

-- A closed builder has no input heap. Restrict the entire call graph to
-- value computation and initialization of freshly allocated storage.
tableBuilderNode : UOpNode -> Bool
tableBuilderNode nd = case nd.instr of
  InstArrayBuild _ _ => buildsTable nd
  InstCon _ _ form => holeMask form == 0
  _ => elem nd.op [OpConst, OpAlu, OpCast, OpWhere, OpField, OpTag,
                   OpJump, OpSwitch, OpCall, OpTailCall, OpReturn, OpStore]

-- Only tag inspection and projection followed by indexing or length are
-- observations. A tail call, a forwarded alias or any other use disqualifies
-- the producer globally, including when it has another read-only caller.
checkTableUses : STSet FnId s -> List (FnId, UOpId) -> FnGraph -> ST s ()
checkTableUses _ [] _ = pure ()
checkTableUses escaped calls fg = do
  let cap = definitionCapacity fg
      nodes = fg.nodes
  badSlots <- newSTBitSet cap
  badRoots <- newSTBitSet cap
  forEachST nodes (\nd => unlessST (readsSlot nd) (forEachST nd.src (setBitST badSlots)))
  forEachST nodes (\nd => do
    ok <- case (nd.instr, nd.ty) of
      (InstTag, _) => pure True
      (InstField _ _ _, TIOArray _) => map not (testBitST badSlots nd.nodeId)
      _ => pure False
    unlessST ok (forEachST nd.src (setBitST badRoots)))
  forEachST calls (\(callee, uid) => do
    bad <- testBitST badRoots uid
    whenST bad (setBitST escaped callee))
  where
    readsSlot : UOpNode -> Bool
    readsSlot nd = case nd.instr of
      InstLoad => True
      _ => False

isLoopKind : RegionKind -> Bool
isLoopKind RgnLoop       = True
isLoopKind RgnRangeBody  = True
isLoopKind RgnReduceBody = True
isLoopKind RgnArrayBody  = True
isLoopKind _             = False

buildInLoopRgnBitsST : FnGraph -> ST s (STSet RegionId s)
buildInLoopRgnBitsST fg = do
  let rCap = regionCapacity fg
      rLim = S (length fg.regions)
  rm     <- loadRgnTblST fg.regions
  inLoop <- newSTBitSet rCap
  forEachST fg.regions (\rn0 => do
    curRef <- newSTRef (Just rn0.rgnId)
    hitRef <- newSTRef False
    whileFuelST rLim (do
      mc <- readSTRef curRef
      case mc of
        Nothing => pure False
        Just r  => do
          mrn <- lookupST rm r
          case mrn of
            Nothing => do writeSTRef curRef Nothing; pure False
            Just rn =>
              ifST (isLoopKind rn.kind)
                (do writeSTRef hitRef True; writeSTRef curRef Nothing; pure False)
                (do writeSTRef curRef rn.parent; pure (isJust rn.parent)))
    hit <- readSTRef hitRef
    whenST hit (setBitST inLoop rn0.rgnId))
  pure inLoop

-- Use all direct calls, including those in memo bodies. Tail-loop
-- planning builds a narrower graph, but shares the same SCC traversal.
computeInCycleBitsST : Bound Functions -> STIdTable FnId s (List FnId) -> ST s (STSet FnId s)
computeInCycleBitsST end edges = do
  inCycle <- newSTBitSet end
  components <- idComponentsST edges
  forEachST components (\component =>
    case component of
      [u] => do
        whenST (maybe False (elem u) !(readIdTable edges u)) (setBitST inCycle u)
      _ => forEachST component (setBitST inCycle))
  pure inCycle

freshNullary : FnGraph -> Bool
freshNullary fg = case fastRootRegion fg of
  Nothing => False
  Just rr => null rr.args && case rr.stmts of
    [s0, s1] => case (lookupNode s0 fg.nodes, lookupNode s1 fg.nodes) of
      (Just n0, Just n1) => case (n0.instr, n1.op) of
        (InstMemoDelay True _, OpMemoForce) => False
        _ => True
      _ => True
    _ => True

cafBodyOk : Bool -> FnGraph -> Bool
cafBodyOk table fg =
  let bad = isGpuKernelFn fg || any (\nd =>
              (isBlockOp nd.op && nd.op /= OpMemoDelay
                && not (table && buildsTable nd)) ||
              nd.op == OpLoad || nd.op == OpStore || nd.op == OpExchange ||
              nd.op == OpSync || nd.op == OpShuffle) fg.nodes
      work = any (\r => r.kind == RgnLoop) fg.regions ||
             any (\nd => isCallNode nd || nd.op == OpExtCall) fg.nodes
  in not bad && work

fnHasLocalImpure : FnGraph -> Bool
fnHasLocalImpure fg = any nodeImpure fg.nodes
  where
    nodeImpure : UOpNode -> Bool
    nodeImpure nd = case nd.instr of
      InstApply => True
      InstExtCall (RustCall _) => True
      InstExtCall (BuiltinCall bs) => let e = (builtinExtSym bs).effects in e.io || e.exit || e.wait
      _ => False

wrapCaf : FnGraph -> FnGraph
wrapCaf fg0 =
  let fg1     = normalizeDenseIds fg0
      oldRoot = fg1.root
      sub     = collectSubtreeRegions True fg1 oldRoot
      fg2     = foldl (\g, r =>
                  case lookupRegion r g.regions >>= (\rn => lookupNode rn.term g.nodes) of
                    Just tn => demoteTailCall tn r g
                    Nothing => g) fg1 sub
      (newRoot, _) = allot (regionCapacity fg2)
      (mId, afterDelay) = allot (definitionCapacity fg2)
      (fId, afterForce) = allot afterDelay
      (rId, _) = allot afterForce
      mNd     = (mkStmtNode mId (TMemo fg2.retTy) newRoot [] (InstMemoDelay True oldRoot)).node
      fNd     = (mkStmtNode fId fg2.retTy newRoot [mId] (InstMemoForce (MkLoc "" 0 0)) {result = Refl}).node
      rNd     = (mkTermNode rId newRoot [fId] InstReturn).node
      rootRgn = MkRegionNode newRoot Nothing RgnFnBody [] [] [mId, fId] rId
      rgs'    = map (\rn => if rn.rgnId == oldRoot
                              then { parent := Just newRoot, kind := RgnMemo } rn
                              else rn) fg2.regions ++ [rootRgn]
  in { root := newRoot, nodes := fg2.nodes ++ [mNd, fNd, rNd], regions := rgs' } fg2

||| Wrap pure multi-call / in-loop 0-parameter work-doing CAFs in a shared
||| `OpMemoDelay True` + `OpMemoForce` thunk.
public export
memoizePureCafs : UIRModule -> (UIRModule, Nat)
memoizePureCafs mod =
  if not (any candidate mod.fns) then (mod, 0)
     else runST (\s => do
       let end       = mod.nextFn
           sumCap    = foldl (\m, (sid, _) => max m (S sid)) 0 mod.sums
           sumBound  = S (length mod.sums * 8 + 32)
       uniqSums  <- newSTBitSet sumCap
       uniqOtherRef <- newSTRef (the (List Ty) [])
       forEachST mod.fns (\fg =>
         forEachST (fromMaybe [] fg.rootArgs) (\a =>
           whenST (a.argMode == Unique) $ case a.argTy of
             TSum sid =>
               ifST (sid < sumCap) (setBitST uniqSums sid)
                 (modifySTRef uniqOtherRef (\xs => if elem (TSum sid) xs then xs else TSum sid :: xs))
             otherTy =>
               modifySTRef uniqOtherRef (\xs => if elem otherTy xs then xs else otherTy :: xs)))
       uniqOther <- readSTRef uniqOtherRef
       edges     <- newSTIdTable {s} end (the (List FnId) [])
       callSites <- newSTIdTable end (the Nat 0)
       inLoop    <- newSTBitSet end
       tableRoots <- newSTBitSet end
       escaped <- newSTBitSet end
       forEachST mod.fns (\fg => case fg.retTy of
           TSum _ => whenST (maybe False isNil fg.rootArgs && any buildsTable fg.nodes)
                       (setBitST tableRoots fg.fnId)
           _ => pure ())
       forEachST mod.fns (\fg => do
         loopRgns <- buildInLoopRgnBitsST fg
         tgtsVec  <- newSTVec 8
         tableCalls <- newSTRef (the (List (FnId, UOpId)) [])
         forEachST fg.nodes (\nd =>
           whenST (isCallNode nd) (
             case directCall nd of
               Just ct => do
                   let ci = ct.callee
                   _ <- pushSTVec tgtsVec ci
                   modifyIdTable callSites ci S
                   whenST (isNil nd.src) $ do
                     candidate <- testBitST tableRoots ci
                     whenST candidate $
                       ifST (nd.op == OpTailCall) (setBitST escaped ci)
                         (modifySTRef tableCalls ((ci, nd.nodeId) ::))
                   inL <- testBitST loopRgns nd.home
                   whenST inL (setBitST inLoop ci)
               _ => pure ()))
         calls <- readSTRef tableCalls
         checkTableUses escaped calls fg
         tgts <- toListSTVec tgtsVec
         writeIdTable edges fg.fnId tgts)
       inCycle  <- computeInCycleBitsST end edges
       -- Both worklists mark before pushing. Each pops at most one
       -- entry per function, followed by the final empty pop.
       mayMulti <- newSTBitSet end
       wl       <- newSTVec end.size
       forIdsST end (\u => do
         ic <- testBitST inCycle u
         cs <- readIdTable callSites u
         il <- testBitST inLoop u
         whenST (ic || fromMaybe 0 cs >= 2 || il) (do setBitST mayMulti u; _ <- pushSTVec wl u; pure ()))
       whileFuelST (S end.size) (do
         mu <- popSTVec wl
         case mu of
           Nothing => pure False
           Just u  => do
             whenJustST !(readIdTable edges u) (\nbrs => forEachST nbrs (\v => do
               seen <- testBitST mayMulti v
               unlessST seen (do setBitST mayMulti v; _ <- pushSTVec wl v; pure ())))
             pure True)
       let sumTbl = keyIndex fst mod.sums
           isUniqueRetTy : Ty -> ST s Bool
           isUniqueRetTy (TSum sid) =
             ifST (sid < sumCap) (testBitST uniqSums sid) (pure (elem (TSum sid) uniqOther))
           isUniqueRetTy t = pure (elem t uniqOther)

           syntacticCafOk : FnGraph -> ST s Bool
           syntacticCafOk fg = let fi = fg.fnId in
             ifST (not (freshNullary fg) || fg.fnId == mod.entry || fg.retTy == TUnit)
               (pure False) $ do
                 isUniq <- isUniqueRetTy fg.retTy
                 ifST isUniq (pure False) $ do
                   table <- testBitST tableRoots fi
                   bad <- testBitST escaped fi
                   ic <- testBitST inCycle fi
                   mm <- testBitST mayMulti fi
                   ifST (ic || not mm || bad || not (cafBodyOk table fg)) (pure False)
                        (isPureCafRetTyST sumTbl sumBound table fg.retTy)
       eligSet <- newSTBitSet end
       eligRef <- newSTRef False
       forEachST mod.fns (\fg => do
         ok <- syntacticCafOk fg
         whenST ok (do setBitST eligSet fg.fnId; writeSTRef eligRef True))
       hasElig <- readSTRef eligRef
       ifST (not hasElig) (pure (mod, 0)) (do
         localImp <- newSTBitSet end
         notBuilder <- newSTBitSet end
         forEachST mod.fns (\fg => do
           unlessST (all tableBuilderNode fg.nodes) (setBitST notBuilder fg.fnId)
           whenST (fnHasLocalImpure fg) (setBitST localImp fg.fnId))
         vis <- newSTBitSet end
         stk <- newSTVec end.size
         let reachesImpure : FnId -> ST s Bool
             reachesImpure start = do
               table <- testBitST tableRoots start
               clearAllST vis; clearSTVec stk
               setBitST vis start; _ <- pushSTVec stk start
               impRef <- newSTRef False
               whileFuelST (S end.size) (do
                 hit <- readSTRef impRef
                 ifST hit (pure False) (do
                   mu <- popSTVec stk
                   case mu of
                     Nothing => pure False
                     Just u  => do
                       imp <- testBitST localImp u
                       unsafeBody <- testBitST notBuilder u
                       ifST (imp || (table && unsafeBody)) (do writeSTRef impRef True; pure False) (do
                         whenJustST !(readIdTable edges u) (\nbrs => forEachST nbrs (\v => do
                           seen <- testBitST vis v
                           unlessST seen (do setBitST vis v; _ <- pushSTVec stk v; pure ())))
                         pure True)))
               readSTRef impRef
         outFns <- newSTVec end.size
         cntRef <- newSTRef (the Nat 0)
         forEachST mod.fns (\fg => do
           sOk <- testBitST eligSet fg.fnId
           canCaf <- ifST (not sOk) (pure False) (do
                       imp <- reachesImpure fg.fnId; pure (not imp))
           ifST canCaf
             (do _ <- pushSTVec outFns (wrapCaf fg); modifySTRef cntRef S)
             (do _ <- pushSTVec outFns fg; pure ()))
         fns' <- toListSTVec outFns
         cnt  <- readSTRef cntRef
         pure ({ fns := fns' } mod, cnt)))
  where
    candidate : FnGraph -> Bool
    candidate fg = fg.fnId /= mod.entry && fg.retTy /= TUnit && maybe False null fg.rootArgs
