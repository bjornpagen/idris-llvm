-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-arm boolean switch if-conversion (`Switch -> OpWhere`) and boolean
||| switch collapse (`CBits`, `TBool`, `Where`, `Tag(Con/Atom/Where)`) backed
||| by flat O(1) `Linear.ST` tables.
module UOp.Pass.InlineSwitch

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- 1. Pure-arm boolean switch if-conversion (`Switch -> OpWhere`)

isSpeculatablePure : UOpNode -> Bool
isSpeculatablePure nd =
  case (nd.op, nd.arg) of
    (OpConst, _) => True
    (OpWhere, _) => True
    (OpCast, ArgCast cop) => cop /= CastNumWiden && cop /= CastNumNarrow
    (OpAlu, ArgAlu aop) =>
      case aop of
        AluUDiv      => False; AluURem      => False; AluEuclidDiv => False; AluEuclidMod => False
        AluFDiv      => False; AluRecip     => False; AluFPow      => False; AluSqrt      => False
        AluSin       => False; AluCos       => False; AluTan       => False; AluASin      => False
        AluACos      => False; AluATan      => False; AluExp       => False; AluLog       => False
        _            => True
    _ => False

isPremiseCrash : UOpNode -> Bool
isPremiseCrash ot =
  case (ot.op, ot.arg) of
    (OpCrash, ArgCrash CrashPremiseFalse _) => True
    _ => False

record ConvMatch where
  constructor MkConvMatch
  rgn     : RegionNode
  cond    : UOpId
  rT      : RegionNode
  rF      : RegionNode
  tnT     : UOpNode
  tnF     : UOpNode
  bothRet : Bool

otherArmDeadST : STTable s UOpNode -> STTable s RegionNode -> RegionId -> RegionId -> RegionId -> ST s Bool
otherArmDeadST nm rm armT armF ar =
  ifST (ar == armT || ar == armF) (pure True) (do
    mar <- lookupST rm ar
    case mar of
      Nothing  => pure False
      Just arn => do
        mot <- lookupST nm arn.term
        pure (case mot of Just ot => ot.op == OpUnreachable || isPremiseCrash ot; Nothing => False))

checkConvertibleRgnST : STTable s UOpNode -> STTable s RegionNode -> STBitSet s ->
                        STTable s (List UOpNode) -> RegionNode -> ST s (Maybe ConvMatch)
checkConvertibleRgnST nm rm hasChild byRgn rn = do
  mt <- lookupST nm rn.term
  case mt of
    Nothing => pure Nothing
    Just sw =>
      case (sw.op, sw.arg, sw.src) of
        (OpSwitch, ArgSwitch arms defR, [cond]) => do
          mcnd <- lookupST nm cond
          case mcnd of
            Nothing => pure Nothing
            Just cnd =>
              ifST (cnd.ty /= TBool) (pure Nothing) (do
                let armT = switchArmFor sw 1; armF = switchArmFor sw 0
                hcT <- testBitST hasChild armT; hcF <- testBitST hasChild armF
                ifST (armT == armF || armT == rn.rgnId || armF == rn.rgnId || hcT || hcF)
                  (pure Nothing)
                  (do mrT <- lookupST rm armT; mrF <- lookupST rm armF
                      case (mrT, mrF) of
                        (Just rT, Just rF) =>
                          ifST (not (null rT.params) || not (null rF.params) || not (null rT.stmts) || not (null rF.stmts))
                            (pure Nothing)
                            (do mtT <- lookupST nm rT.term; mtF <- lookupST nm rF.term
                                case (mtT, mtF) of
                                  (Just tnT, Just tnF) => do
                                    let bothRet = tnT.op == OpReturn && tnF.op == OpReturn
                                                  && length tnT.src == 1 && length tnF.src == 1
                                        bothJmp = case (tnT.op, tnT.arg, tnF.op, tnF.arg) of
                                                    (OpJump, ArgJump j1, OpJump, ArgJump j2) =>
                                                      j1 == j2 && length tnT.src == length tnF.src
                                                    _ => False
                                    ifST (not (bothRet || bothJmp)) (pure Nothing) (do
                                      defOk <- allListST (otherArmDeadST nm rm armT armF) (defR :: map Builtin.snd arms)
                                      ifST (not defOk || length tnT.src /= length tnF.src) (pure Nothing) (do
                                        aOk <- allListST (\(a, b) => do
                                                 mna <- lookupST nm a; mnb <- lookupST nm b
                                                 pure (case (mna, mnb) of
                                                         (Just na, Just nb) => na.ty == nb.ty && (a == b || not (isManagedValueTy na.ty))
                                                         _ => False)) (zip tnT.src tnF.src)
                                        ifST (not aOk) (pure Nothing) (do
                                          nsT <- lookupOrST byRgn armT []
                                          nsF <- lookupOrST byRgn armF []
                                          let armNodesT = filter (\nd => nd.nodeId /= rT.term) nsT
                                              armNodesF = filter (\nd => nd.nodeId /= rF.term) nsF
                                          pure (if length armNodesT <= 6 && length armNodesF <= 6
                                                   && all isSpeculatablePure armNodesT
                                                   && all isSpeculatablePure armNodesF
                                                  then Just (MkConvMatch rn cond rT rF tnT tnF bothRet)
                                                  else Nothing))))
                                  _ => pure Nothing)
                        _ => pure Nothing))
        _ => pure Nothing

||| If-convert pure-arm boolean `OpSwitch` terminators (<= 6 speculatable pure
||| ops per arm, non-managed results) into branchless `OpWhere`.
public export
ifConvertPureSwitchesST : FnGraph -> ST s (FnGraph, Bool)
ifConvertPureSwitchesST fg0 =
  ifST (any (\nd => nd.op == OpDup || nd.op == OpDrop || nd.op == OpReset
                    || nd.op == OpReuse || nd.op == OpHole) fg0.nodes
        || not (any (\nd => nd.op == OpSwitch) fg0.nodes))
    (pure (fg0, False))
    (do gRef    <- newSTRef fg0
        anyCRef <- newSTRef False
        let rCap = maxRgnCapI fg0.regions
        nm       <- newSTTable (maxNodeCapI fg0.nodes)
        rm       <- newSTTable rCap
        hasChild <- newSTBitSet rCap
        byRgn    <- newSTTable rCap
        whileFuelST (S (length fg0.regions)) (do
          g <- readSTRef gRef
          clearST nm; clearST rm; clearAllST hasChild; clearST byRgn
          forEachST g.nodes (\nd => insertST nm nd.nodeId nd)
          forEachST (reverse g.nodes) (\nd => modifyST byRgn nd.home (\cur => Just (nd :: fromMaybe [] cur)))
          forEachST g.regions (\rn => do insertST rm rn.rgnId rn; whenJustST rn.parent (setBitST hasChild))
          foundRef <- newSTRef (the (Maybe ConvMatch) Nothing)
          forEachST g.regions (\rn => do
            f <- readSTRef foundRef
            whenST (isNothing f) (do
              mc <- checkConvertibleRgnST nm rm hasChild byRgn rn
              whenJustST mc (\m => writeSTRef foundRef (Just m))))
          mf <- readSTRef foundRef
          case mf of
            Nothing => pure False
            Just m => do
              let armT = m.rT.rgnId; armF = m.rF.rgnId
              nextIdRef <- newSTRef (length g.nodes)
              addedVec  <- newSTVec 4
              merged <- mapListST (\(a, b) =>
                ifST (a == b) (pure a) (do
                  nid <- readSTRef nextIdRef; writeSTRef nextIdRef (S nid)
                  mna <- lookupST nm a
                  _ <- pushSTVec addedVec (MkUOpNode nid OpWhere 0 (maybe TUnit (.ty) mna) m.rgn.rgnId [m.cond, a, b] ArgNone)
                  pure nid)) (zip m.tnT.src m.tnF.src)
              added <- toListSTVec addedVec
              let newTerm = if m.bothRet
                              then MkUOpNode m.rgn.term OpReturn 0 TUnit m.rgn.rgnId merged ArgNone
                              else MkUOpNode m.rgn.term OpJump 0 TUnit m.rgn.rgnId merged m.tnT.arg
                  nds' = map (\nd =>
                           if nd.nodeId == m.rgn.term then newTerm
                           else if nd.nodeId == m.rT.term then MkUOpNode m.rT.term OpConst 0 TUnit armT [] (ArgConst CUnit)
                           else if nd.nodeId == m.rF.term then MkUOpNode m.rF.term OpConst 0 TUnit armF [] (ArgConst CUnit)
                           else if nd.home == armT || nd.home == armF then { home := m.rgn.rgnId } nd
                           else nd) g.nodes ++ added
                  rgs' = map (\r =>
                           if r.rgnId == armT then MkRegionNode armT Nothing RgnSwitchArm [] [] 0
                           else if r.rgnId == armF then MkRegionNode armF Nothing RgnSwitchArm [] [] 0
                           else r) g.regions
              writeSTRef gRef ({ nodes := nds', regions := rgs' } g)
              writeSTRef anyCRef True
              pure True)
        gOut <- readSTRef gRef; anyC <- readSTRef anyCRef
        pure (gOut, anyC))

public export
ifConvertPureSwitches : FnGraph -> (FnGraph, Bool)
ifConvertPureSwitches fg = runST (\s => ifConvertPureSwitchesST {s} fg)

-- 2. Boolean switch collapse (CBits, TBool, Where, Tag(Con/Atom/Where))

nodeConstBool : Maybe UOpNode -> Maybe Bool
nodeConstBool (Just nd) =
  case (nd.op, nd.arg) of
    (OpConst, ArgConst (CBool bv)) => Just bv
    _ => Nothing
nodeConstBool Nothing = Nothing

public export
collapseBoolSwitchesST : FnGraph -> ST s (FnGraph, Bool)
collapseBoolSwitchesST fg =
  ifST (not (any (\nd => nd.op == OpSwitch) fg.nodes)) (pure (fg, False)) (do
    nm       <- loadNodeTblST fg.nodes
    rm       <- loadRgnTblST fg.regions
    nextRef  <- newSTRef (length fg.nodes)
    addedVec <- newSTVec 8
    upds     <- newSTTable (maxNodeCapI fg.nodes)
    anyCRef  <- newSTRef False
    let addNd : Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> ST s UOpId
        addNd op ty r src arg = do
          nid <- readSTRef nextRef; writeSTRef nextRef (S nid)
          let nd = MkUOpNode nid op 0 ty r src arg
          insertST nm nid nd; _ <- pushSTVec addedVec nd; pure nid
        pureBoolRet : RegionId -> ST s (Maybe Bool)
        pureBoolRet ar = do
          mar <- lookupST rm ar
          case mar of
            Nothing => pure Nothing
            Just arn =>
              ifST (not (null arn.params) || not (null arn.stmts)) (pure Nothing) (do
                mat <- lookupST nm arn.term
                case mat of
                  Just at => case (at.op, at.src) of
                    (OpReturn, [rv]) => do mrv <- lookupST nm rv; pure (nodeConstBool mrv)
                    _ => pure Nothing
                  Nothing => pure Nothing)
        constBool : UOpId -> ST s (Maybe Bool)
        constBool u = do mnd <- lookupST nm u; pure (nodeConstBool mnd)
        mkBool : RegionId -> Bool -> ST s UOpId
        mkBool r bv = addNd OpConst TBool r [] (ArgConst (CBool bv))
        combineWhere : RegionId -> UOpId -> UOpId -> UOpId -> ST s UOpId
        combineWhere r cond vt vf =
          ifST (vt == vf) (pure vt) (do
            bt <- constBool vt; bf <- constBool vf
            case (bt, bf) of
              (Just t, Just f) =>
                ifST (t == f) (mkBool r t) (ifST t (pure cond) (addNd OpAlu TBool r [cond] (ArgAlu AluNot)))
              _ => addNd OpWhere TBool r [cond, vt, vf] ArgNone)
    let evalTag : Nat -> RegionId -> UOpNode -> UOpId -> ST s (Maybe UOpId)
        evalTag Z _ _ _ = pure Nothing
        evalTag (S d) r sw u = do
          mun <- lookupST nm u
          case mun of
            Nothing => pure Nothing
            Just un =>
              case matchConOrAtom un of
                Just (_, cid) => do
                  mb <- pureBoolRet (switchArmFor sw (cast cid))
                  case mb of
                    Just bv => do id <- mkBool r bv; pure (Just id)
                    Nothing => pure Nothing
                Nothing =>
                  case (un.op, un.src) of
                    (OpWhere, [c, x, y]) => do
                      mc <- lookupST nm c
                      case mc of
                        Just cnd =>
                          ifST (cnd.ty /= TBool) (pure Nothing) (do
                            ma <- evalTag d r sw x
                            case ma of
                              Nothing => pure Nothing
                              Just va => do
                                mb <- evalTag d r sw y
                                case mb of
                                  Nothing => pure Nothing
                                  Just vb => do w <- combineWhere r c va vb; pure (Just w))
                        Nothing => pure Nothing
                    _ => pure Nothing
    let evalInt : Nat -> RegionId -> UOpNode -> UOpId -> ST s (Maybe UOpId)
        evalInt Z _ _ _ = pure Nothing
        evalInt (S d) r sw u = do
          mun <- lookupST nm u
          case mun of
            Nothing => pure Nothing
            Just un =>
              case (un.op, un.arg) of
                (OpConst, ArgConst (CBits w s raw)) => do
                  let k = if s == Signed then toSigned w raw else raw
                  mb <- pureBoolRet (switchArmFor sw k)
                  case mb of
                    Just bv => do id <- mkBool r bv; pure (Just id)
                    Nothing => pure Nothing
                _ =>
                  ifST (un.ty == TBool) (do
                    mT <- pureBoolRet (switchArmFor sw 1); mF <- pureBoolRet (switchArmFor sw 0)
                    case (mT, mF) of
                      (Just bT, Just bF) => do
                        vT <- mkBool r bT; vF <- mkBool r bF; w <- combineWhere r u vT vF; pure (Just w)
                      _ => pure Nothing) (
                    case (un.op, un.src) of
                      (OpWhere, [c, x, y]) => do
                        mc <- lookupST nm c
                        case mc of
                          Just cnd =>
                            ifST (cnd.ty /= TBool) (pure Nothing) (do
                              ma <- evalInt d r sw x
                              case ma of
                                Nothing => pure Nothing
                                Just va => do
                                  mb <- evalInt d r sw y
                                  case mb of
                                    Nothing => pure Nothing
                                    Just vb => do w <- combineWhere r c va vb; pure (Just w))
                          Nothing => pure Nothing
                      (OpTag, [x]) => evalTag (S d) r sw x
                      _ => pure Nothing)
    forEachST fg.regions (\rn => do
      mt <- lookupST nm rn.term
      whenJustST mt (\sw =>
        case (sw.op, sw.arg, sw.src) of
          (OpSwitch, ArgSwitch _ _, [sc]) => do
            savedN   <- readSTRef nextRef
            savedLen <- lenSTVec addedVec
            mRes     <- evalInt 5 rn.rgnId sw sc
            case mRes of
              Just resId => do
                let retNd = MkUOpNode rn.term OpReturn 0 TUnit rn.rgnId [resId] ArgNone
                insertST nm rn.term retNd; insertST upds rn.term retNd; writeSTRef anyCRef True
              Nothing => do
                curLen <- lenSTVec addedVec
                forRangeST savedLen curLen (\_ => do
                  mp <- popSTVec addedVec
                  whenJustST mp (\nd => deleteST nm nd.nodeId))
                writeSTRef nextRef savedN
          _ => pure ()))
    anyC <- readSTRef anyCRef
    ifST (not anyC) (pure (fg, False)) (do
      added <- toListSTVec addedVec
      nds' <- mapListST (\nd => do mu <- lookupST upds nd.nodeId; pure (fromMaybe nd mu)) fg.nodes
      pure ({ nodes := nds' ++ added } fg, True)))

public export
collapseBoolSwitches : FnGraph -> (FnGraph, Bool)
collapseBoolSwitches fg = runST (\s => collapseBoolSwitchesST {s} fg)
