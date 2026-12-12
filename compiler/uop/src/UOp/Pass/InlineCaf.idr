-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| O(V + E) Kosaraju SCC cycle detection and pure CAF memoization
||| (`memoizePureCafs`) backed by flat O(1) `Linear.ST` tables and bitsets.
module UOp.Pass.InlineCaf

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Props
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

isPureCafRetTyST : STTable s (List (List Ty)) -> Nat -> Ty -> ST s Bool
isPureCafRetTyST sumTbl bound rootTy = do
  seen <- newSTTable 16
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
              mcs <- lookupST sumTbl sid
              case mcs of
                Nothing    => do writeSTRef okRef False; pure False
                Just ctors => do
                  was <- containsST seen sid
                  unlessST was (do
                    insertST seen sid ()
                    forEachST ctors (\fs => forEachST fs (\ft => do _ <- pushSTVec stk ft; pure ())))
                  pure True
            TProd es => do forEachST es (\et => do _ <- pushSTVec stk et; pure ()); pure True
            TMemo a  => do _ <- pushSTVec stk a; pure True
            TBool    => pure True
            TInt _ _ => pure True
            TF32     => pure True
            TF64     => pure True
            TChar    => pure True
            TBig     => pure True
            TStr     => pure True
            TUnit    => pure True
            _        => do writeSTRef okRef False; pure False))
  left <- lenSTVec stk
  ok   <- readSTRef okRef
  pure (ok && left == 0)

isLoopKind : RegionKind -> Bool
isLoopKind RgnLoop       = True
isLoopKind RgnRangeBody  = True
isLoopKind RgnReduceBody = True
isLoopKind RgnArrayBody  = True
isLoopKind _             = False

buildInLoopRgnBitsST : FnGraph -> ST s (STBitSet s)
buildInLoopRgnBitsST fg = do
  let rCap = maxRgnCapI fg.regions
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

||| Kosaraju's O(V + E) SCC cycle membership bitset in `Linear.ST`.
public export
computeInCycleBitsST : Nat -> STTable s (List Nat) -> ST s (STBitSet s)
computeInCycleBitsST nFns edges = do
  vis     <- newSTBitSet nFns
  postVec <- newSTVec nFns
  fwdStk  <- newSTVec (max 16 nFns)
  let dfsFuel = S (nFns * 4 + 16)
  forRangeST 0 nFns (\i => do
    seen <- testBitST vis i
    unlessST seen (do
      _ <- pushSTVec fwdStk (False, i)
      whileFuelST dfsFuel (do
        mTop <- popSTVec fwdStk
        case mTop of
          Nothing        => pure False
          Just (True, u) => do _ <- pushSTVec postVec u; pure True
          Just (False, u) => do
            sU <- testBitST vis u
            unlessST sU (do
              setBitST vis u
              _ <- pushSTVec fwdStk (True, u)
              nbrs <- lookupOrST edges u []
              forEachST (reverse nbrs) (\v => do
                sV <- testBitST vis v
                unlessST sV (do _ <- pushSTVec fwdStk (False, v); pure ())))
            pure True)))
  revEdges <- newSTTable nFns
  forRangeST 0 nFns (\u => do
    nbrs <- lookupOrST edges u []
    forEachST nbrs (\v => modifyST revEdges v (\cur => Just (u :: fromMaybe [] cur))))
  clearAllST vis
  inCycle <- newSTBitSet nFns
  revStk  <- newSTVec (max 16 nFns)
  compVec <- newSTVec 16
  postLen <- lenSTVec postVec
  forDownST postLen (\pi => do
    mu <- readSTVec postVec pi
    whenJustST mu (\u => do
      seen <- testBitST vis u
      unlessST seen (do
        clearSTVec compVec
        setBitST vis u
        _ <- pushSTVec revStk u
        whileFuelST dfsFuel (do
          mx <- popSTVec revStk
          case mx of
            Nothing => pure False
            Just x  => do
              _ <- pushSTVec compVec x
              rnbrs <- lookupOrST revEdges x []
              forEachST rnbrs (\y => do
                sY <- testBitST vis y
                unlessST sY (do setBitST vis y; _ <- pushSTVec revStk y; pure ()))
              pure True)
        comp <- toListSTVec compVec
        case comp of
          []       => pure ()
          [single] => do
            nbrs <- lookupOrST edges single []
            whenST (elem single nbrs) (setBitST inCycle single)
          _ => forEachST comp (setBitST inCycle))))
  pure inCycle

isWaitOrFork : UOpNode -> Bool
isWaitOrFork nd =
  nd.op == OpWait ||
  case (nd.op, nd.arg) of
    (OpExtCall, ArgExtSym sid nm) =>
      case resolveBuiltinSym sid nm of
        Just bs => (builtinExtSym bs).flags.isFork
        Nothing => False
    _ => False

alreadyMemoized : FnGraph -> Bool
alreadyMemoized fg =
  case fastRootRegion fg of
    Just rr =>
      case rr.stmts of
        [s0, s1] =>
          case (lookupNode s0 fg.nodes, lookupNode s1 fg.nodes) of
            (Just n0, Just n1) =>
              case (n0.op, n0.arg, n1.op) of
                (OpMemoDelay, ArgMemoDelay True _, OpMemoForce) => True
                _ => False
            _ => False
        _ => False
    Nothing => False

cafBodyOk : FnGraph -> Bool
cafBodyOk fg =
  let bad = any (\nd =>
              (nd.flags .&. nfGpuKernelBit) /= 0 ||
              (isBlockOp nd.op && nd.op /= OpMemoDelay && nd.op /= OpLoop) ||
              nd.op == OpLoad || nd.op == OpStore || nd.op == OpExchange ||
              nd.op == OpBarrier || nd.op == OpMma || nd.op == OpShuffle || nd.op == OpAsyncCopy) fg.nodes
      work = any (\nd =>
              nd.op == OpCall || nd.op == OpTailCall || nd.op == OpLoop ||
              nd.op == OpExtCall) fg.nodes
  in not bad && work

fnHasLocalImpure : TypeEnv -> FnGraph -> Bool
fnHasLocalImpure tenv fg = any nodeImpure fg.nodes
  where
    nodeImpure : UOpNode -> Bool
    nodeImpure nd =
      case nd.op of
        OpWait     => True
        OpApply    => True
        OpDrop     => hasEffectfulDrop tenv nd.ty
        OpCall     => case nd.arg of ArgCall _ _ => False; _ => True
        OpTailCall => case nd.arg of ArgCall _ _ => False; _ => True
        OpExtCall  =>
          case nd.arg of
            ArgExtSym sid nm =>
              case resolveBuiltinSym sid nm of
                Just bs => let e = (builtinExtSym bs).effects in e.io || e.exit || e.wait
                Nothing => True
            _ => True
        _ => False

wrapCaf : FnGraph -> FnGraph
wrapCaf fg0 =
  let fg1     = normalizeDenseIds fg0
      oldRoot = fg1.root
      sub     = collectSubtreeRegions True fg1 oldRoot
      fg2     = foldl (\g, r =>
                  case lookupRegion r g.regions >>= (\rn => lookupNode rn.term g.nodes) of
                    Just tn =>
                      if tn.op == OpTailCall && isCallNode tn
                        then demoteTailCall tn.nodeId r g.retTy OpReturn ArgNone g
                        else g
                    Nothing => g) fg1 sub
      newRoot = length fg2.regions
      mId     = length fg2.nodes
      fId     = S mId
      rId     = S fId
      mNd     = MkUOpNode mId OpMemoDelay 0 (TMemo fg2.retTy) newRoot [] (ArgMemoDelay True oldRoot)
      fNd     = MkUOpNode fId OpMemoForce 0 fg2.retTy newRoot [mId] (ArgMemoForce MemoShared (MkLoc "" 0 0))
      rNd     = MkUOpNode rId OpReturn 0 TUnit newRoot [fId] ArgNone
      rootRgn = MkRegionNode newRoot Nothing RgnFnBody [] [mId, fId] rId
      rgs'    = map (\rn => if rn.rgnId == oldRoot
                              then { kind := RgnMemo, parent := Just newRoot } rn
                              else rn) fg2.regions ++ [rootRgn]
  in { root := newRoot, nodes := fg2.nodes ++ [mNd, fNd, rNd], regions := rgs' } fg2

||| Wrap pure multi-call / in-loop 0-parameter work-doing CAFs in a shared
||| `OpMemoDelay True` + `OpMemoForce MemoShared` thunk.
public export
memoizePureCafs : TypeEnv -> UIRModule -> (UIRModule, Nat)
memoizePureCafs tenv mod =
  let (hasForkOrWait, hasCand) = scanQuick mod.fns False False
  in if null mod.fns || hasForkOrWait || not hasCand then (mod, 0)
     else runST (\s => do
       let nFns      = length mod.fns
           fnNameMap = buildNameIdx 0 mod.fns smEmpty
           uniqTys   : List Ty
           uniqTys   = concatMap (\fg => mapMaybe (\(t, m) => if m == Unique then Just t else Nothing) fg.params) mod.fns
           sumBound  = S (length mod.sums * 8 + 32)
       edges     <- newSTTable {s} nFns
       callSites <- newSTArray nFns (the Nat 0)
       inLoop    <- newSTBitSet nFns
       uIdxRef   <- newSTRef (the Nat 0)
       forEachST mod.fns (\fg => do
         u <- readSTRef uIdxRef; writeSTRef uIdxRef (S u)
         loopRgns <- buildInLoopRgnBitsST fg
         tgtsVec  <- newSTVec 8
         forEachST fg.nodes (\nd =>
           whenST (isCallNode nd) (
             case nd.arg of
               ArgCall _ nm =>
                 whenJustST (smLookup nm fnNameMap) (\ci => do
                   _ <- pushSTVec tgtsVec ci
                   modifySTArrayNat callSites ci S
                   inL <- testBitST loopRgns nd.home
                   whenST inL (setBitST inLoop ci))
               _ => pure ()))
         tgts <- toListSTVec tgtsVec
         insertST edges u tgts)
       inCycle  <- computeInCycleBitsST nFns edges
       mayMulti <- newSTBitSet nFns
       wl       <- newSTVec nFns
       forRangeST 0 nFns (\u => do
         ic <- testBitST inCycle u
         cs <- readSTArrayNat callSites u
         il <- testBitST inLoop u
         whenST (ic || fromMaybe 0 cs >= 2 || il) (do setBitST mayMulti u; _ <- pushSTVec wl u; pure ()))
       whileFuelST (S (nFns * 4 + 16)) (do
         mu <- popSTVec wl
         case mu of
           Nothing => pure False
           Just u  => do
             nbrs <- lookupOrST edges u []
             forEachST nbrs (\v => do
               seen <- testBitST mayMulti v
               unlessST seen (do setBitST mayMulti v; _ <- pushSTVec wl v; pure ()))
             pure True)
       sumTbl <- buildSumCtorsTblST mod.sums
       let syntacticCafOk : Nat -> FnGraph -> ST s Bool
           syntacticCafOk fi fg =
             ifST (not (null fg.params) || fg.fnName == mod.entryName || fg.retTy == TUnit
                   || null fg.regions || alreadyMemoized fg || not (cafBodyOk fg) || elem fg.retTy uniqTys)
               (pure False)
               (do ic <- testBitST inCycle fi
                   mm <- testBitST mayMulti fi
                   ifST (ic || not mm) (pure False) (isPureCafRetTyST sumTbl sumBound fg.retTy))
       eligRef <- newSTRef False
       eiRef   <- newSTRef (the Nat 0)
       forEachST mod.fns (\fg => do
         fi <- readSTRef eiRef; writeSTRef eiRef (S fi)
         el <- readSTRef eligRef
         unlessST el (do ok <- syntacticCafOk fi fg; whenST ok (writeSTRef eligRef True)))
       hasElig <- readSTRef eligRef
       ifST (not hasElig) (pure (mod, 0)) (do
         localImp <- newSTBitSet nFns
         liRef    <- newSTRef (the Nat 0)
         forEachST mod.fns (\fg => do
           i <- readSTRef liRef; writeSTRef liRef (S i)
           whenST (fnHasLocalImpure tenv fg) (setBitST localImp i))
         vis <- newSTBitSet nFns
         stk <- newSTVec nFns
         let reachesImpure : Nat -> ST s Bool
             reachesImpure start = do
               clearAllST vis; clearSTVec stk
               setBitST vis start; _ <- pushSTVec stk start
               impRef <- newSTRef False
               whileFuelST (S (nFns * 4 + 16)) (do
                 hit <- readSTRef impRef
                 ifST hit (pure False) (do
                   mu <- popSTVec stk
                   case mu of
                     Nothing => pure False
                     Just u  => do
                       imp <- testBitST localImp u
                       ifST imp (do writeSTRef impRef True; pure False) (do
                         nbrs <- lookupOrST edges u []
                         forEachST nbrs (\v => do
                           seen <- testBitST vis v
                           unlessST seen (do setBitST vis v; _ <- pushSTVec stk v; pure ()))
                         pure True)))
               readSTRef impRef
         outFns <- newSTVec nFns
         cntRef <- newSTRef (the Nat 0)
         fiRef  <- newSTRef (the Nat 0)
         forEachST mod.fns (\fg => do
           fi <- readSTRef fiRef; writeSTRef fiRef (S fi)
           sOk <- syntacticCafOk fi fg
           canCaf <- ifST (not sOk || hasEffectfulDrop tenv fg.retTy) (pure False) (do
                       imp <- reachesImpure fi; pure (not imp))
           ifST canCaf
             (do _ <- pushSTVec outFns (wrapCaf fg); modifySTRef cntRef S)
             (do _ <- pushSTVec outFns fg; pure ()))
         fns' <- toListSTVec outFns
         cnt  <- readSTRef cntRef
         pure ({ fns := fns' } mod, cnt)))
  where
    scanQuick : List FnGraph -> Bool -> Bool -> (Bool, Bool)
    scanQuick [] fw cand = (fw, cand)
    scanQuick (fg :: rest) fw cand =
      let fw1   = fw || any isWaitOrFork fg.nodes
          cand1 = cand || (null fg.params && fg.fnName /= mod.entryName && fg.retTy /= TUnit && not (null fg.regions))
      in if fw1 then (True, cand1) else scanQuick rest fw1 cand1

    buildNameIdx : Nat -> List FnGraph -> StrMap Nat -> StrMap Nat
    buildNameIdx _ [] acc = acc
    buildNameIdx i (f :: fs) acc = buildNameIdx (S i) fs (smInsert f.fnName i acc)
