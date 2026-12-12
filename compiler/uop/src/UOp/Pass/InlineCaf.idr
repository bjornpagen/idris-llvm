-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| O(V + E) SCC cycle detection and pure CAF memoization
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
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.Props
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- Fresh array storage is zero-filled. A scalar or a compact enumeration
-- has a valid zero value even before a builder initializes the slot.
tableElement : STTable s (List (List Ty)) -> Ty -> ST s Bool
tableElement sums (TSum sid) = do
  Just ctors <- lookupST sums sid | Nothing => pure False
  case (computeSumLayout sid ctors).repr of
    SLPureEnum _ => pure True
    _ => pure False
tableElement _ el = pure (isPrimScalarTy el || el == TChar)

isPureCafRetTyST : STTable s (List (List Ty)) -> Nat -> Bool -> Ty -> ST s Bool
isPureCafRetTyST sumTbl bound readOnly rootTy = do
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
            TIOArray el => do
              scalar <- ifST readOnly (tableElement sumTbl el) (pure False)
              ifST scalar (pure True) (do writeSTRef okRef False; pure False)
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

-- A closed builder has no input heap. Restrict the entire call graph to
-- value computation and initialization of freshly allocated storage.
tableBuilderNode : UOpNode -> Bool
tableBuilderNode nd = case nd.instr of
  InstAlloc AllocIOArray => case nd.ty of TIOArray _ => True; _ => False
  InstCon _ _ holes => holes == 0
  _ => elem nd.op [OpParam, OpConst, OpAlu, OpCast, OpWhere, OpField, OpTag,
                   OpJoin, OpLoop, OpJump, OpSwitch, OpCall, OpTailCall, OpReturn, OpStore]

-- Only tag inspection and projection followed by indexing or length are
-- observations. A tail call, a forwarded alias or any other use disqualifies
-- the producer globally, including when it has another read-only caller.
checkTableUses : STBitSet s -> List (Nat, UOpId) -> List UOpNode -> ST s ()
checkTableUses _ [] _ = pure ()
checkTableUses escaped calls nodes = do
  let cap = maxNodeCapI nodes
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
      InstLoad _ => True
      InstExtCall sid nm => case resolveBuiltinSym sid nm of Just SymIoArrayLen => True; _ => False
      _ => False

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

-- Use all direct calls, including those in memo bodies. Tail-loop
-- planning builds a narrower graph, but shares the same SCC traversal.
computeInCycleBitsST : STIdTable s (List Nat) -> ST s (STBitSet s)
computeInCycleBitsST edges = do
  inCycle <- newSTBitSet (idTableCap edges)
  components <- strongComponentsST edges
  forEachST components (\component =>
    case component of
      [u] => do
        targets <- readIdTableOr edges u []
        whenST (elem u targets) (setBitST inCycle u)
      _ => forEachST component (setBitST inCycle))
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

cafBodyOk : Bool -> FnGraph -> Bool
cafBodyOk table fg =
  let bad = any (\nd =>
              (nd.flags .&. nfGpuKernelBit) /= 0 ||
              (isBlockOp nd.op && nd.op /= OpMemoDelay && nd.op /= OpLoop
                && not (table && nd.instr == InstAlloc AllocIOArray)) ||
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
                    Just tn => demoteTailCall tn r g
                    Nothing => g) fg1 sub
      newRoot = maxRgnCapI fg2.regions
      mId     = maxNodeCapI fg2.nodes
      fId     = S mId
      rId     = S fId
      mNd     = (mkStmtNode mId 0 (TMemo fg2.retTy) newRoot [] (InstMemoDelay True oldRoot)).node
      fNd     = (mkStmtNode fId 0 fg2.retTy newRoot [mId] (InstMemoForce MemoShared (MkLoc "" 0 0))).node
      rNd     = (mkTermNode rId 0 TUnit newRoot [fId] InstReturn).node
      rootRgn = mkRootRegion newRoot [] [mId, fId] rId
      rgs'    = map (\rn => if rn.rgnId == oldRoot
                              then mkChildRegion rn.rgnId newRoot RgnMemo rn.params rn.stmts rn.term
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
       edges     <- newSTIdTable {s} nFns (the (List Nat) [])
       callSites <- newSTArray nFns (the Nat 0)
       inLoop    <- newSTBitSet nFns
       tableRoots <- newSTBitSet nFns
       escaped <- newSTBitSet nFns
       uIdxRef   <- newSTRef (the Nat 0)
       forEachST mod.fns (\fg => do
         u <- readSTRef uIdxRef; writeSTRef uIdxRef (S u)
         case fg.retTy of
           TSum _ => whenST (isNil fg.params && any (\nd => nd.instr == InstAlloc AllocIOArray) fg.nodes)
                       (setBitST tableRoots u)
           _ => pure ())
       writeSTRef uIdxRef 0
       forEachST mod.fns (\fg => do
         u <- readSTRef uIdxRef; writeSTRef uIdxRef (S u)
         loopRgns <- buildInLoopRgnBitsST fg
         tgtsVec  <- newSTVec 8
         tableCalls <- newSTRef (the (List (Nat, UOpId)) [])
         forEachST fg.nodes (\nd =>
           whenST (isCallNode nd) (
             case nd.arg of
               ArgCall _ nm =>
                 whenJustST (smLookup nm fnNameMap) (\ci => do
                   _ <- pushSTVec tgtsVec ci
                   modifySTArrayNat callSites ci S
                   whenST (isNil nd.src) $ do
                     candidate <- testBitST tableRoots ci
                     whenST candidate $
                       ifST (nd.op == OpTailCall) (setBitST escaped ci)
                         (modifySTRef tableCalls ((ci, nd.nodeId) ::))
                   inL <- testBitST loopRgns nd.home
                   whenST inL (setBitST inLoop ci))
               _ => pure ()))
         calls <- readSTRef tableCalls
         checkTableUses escaped calls fg.nodes
         tgts <- toListSTVec tgtsVec
         writeIdTable edges u tgts)
       inCycle  <- computeInCycleBitsST edges
       -- Both worklists mark before pushing. Each pops at most one
       -- entry per function, followed by the final empty pop.
       mayMulti <- newSTBitSet nFns
       wl       <- newSTVec nFns
       forRangeST 0 nFns (\u => do
         ic <- testBitST inCycle u
         cs <- readSTArrayNat callSites u
         il <- testBitST inLoop u
         whenST (ic || fromMaybe 0 cs >= 2 || il) (do setBitST mayMulti u; _ <- pushSTVec wl u; pure ()))
       whileFuelST (S nFns) (do
         mu <- popSTVec wl
         case mu of
           Nothing => pure False
           Just u  => do
             nbrs <- readIdTableOr edges u []
             forEachST nbrs (\v => do
               seen <- testBitST mayMulti v
               unlessST seen (do setBitST mayMulti v; _ <- pushSTVec wl v; pure ()))
             pure True)
       sumTbl <- buildSumCtorsTblST mod.sums
       let syntacticCafOk : Nat -> FnGraph -> ST s Bool
           syntacticCafOk fi fg =
             ifST (not (null fg.params) || fg.fnName == mod.entryName || fg.retTy == TUnit
                   || null fg.regions || alreadyMemoized fg || elem fg.retTy uniqTys)
               (pure False) $ do
                 table <- testBitST tableRoots fi
                 bad <- testBitST escaped fi
                 ic <- testBitST inCycle fi
                 mm <- testBitST mayMulti fi
                 ifST (ic || not mm || bad || not (cafBodyOk table fg)) (pure False)
                      (isPureCafRetTyST sumTbl sumBound table fg.retTy)
       eligRef <- newSTRef False
       eiRef   <- newSTRef (the Nat 0)
       forEachST mod.fns (\fg => do
         fi <- readSTRef eiRef; writeSTRef eiRef (S fi)
         el <- readSTRef eligRef
         unlessST el (do ok <- syntacticCafOk fi fg; whenST ok (writeSTRef eligRef True)))
       hasElig <- readSTRef eligRef
       ifST (not hasElig) (pure (mod, 0)) (do
         localImp <- newSTBitSet nFns
         notBuilder <- newSTBitSet nFns
         liRef    <- newSTRef (the Nat 0)
         forEachST mod.fns (\fg => do
           i <- readSTRef liRef; writeSTRef liRef (S i)
           unlessST (all tableBuilderNode fg.nodes) (setBitST notBuilder i)
           whenST (fnHasLocalImpure tenv fg) (setBitST localImp i))
         vis <- newSTBitSet nFns
         stk <- newSTVec nFns
         let reachesImpure : Nat -> ST s Bool
             reachesImpure start = do
               table <- testBitST tableRoots start
               clearAllST vis; clearSTVec stk
               setBitST vis start; _ <- pushSTVec stk start
               impRef <- newSTRef False
               whileFuelST (S nFns) (do
                 hit <- readSTRef impRef
                 ifST hit (pure False) (do
                   mu <- popSTVec stk
                   case mu of
                     Nothing => pure False
                     Just u  => do
                       imp <- testBitST localImp u
                       unsafeBody <- testBitST notBuilder u
                       ifST (imp || (table && unsafeBody)) (do writeSTRef impRef True; pure False) (do
                         nbrs <- readIdTableOr edges u []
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
