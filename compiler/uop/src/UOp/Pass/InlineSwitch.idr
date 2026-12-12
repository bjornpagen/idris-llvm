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

data ConvTerm = ConvReturn | ConvJump RegionId

record ConvMatch where
  constructor MkConvMatch
  rgn      : RegionNode
  cond     : UOpId
  rT       : RegionNode
  rF       : RegionNode
  termKind : ConvTerm
  argSpecs : List (UOpId, UOpId, Ty)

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
      case (sw.instr, sw.src) of
        (InstSwitch arms defR, [cond]) => do
          mcnd <- lookupST nm cond
          case mcnd of
            Nothing => pure Nothing
            Just cnd =>
              ifST (cnd.ty /= TBool) (pure Nothing) (do
                let armT = lookupSwitchArm arms defR 1; armF = lookupSwitchArm arms defR 0
                hcT <- testBitST hasChild armT; hcF <- testBitST hasChild armF
                ifST (armT == armF || armT == rn.rgnId || armF == rn.rgnId || hcT || hcF)
                  (pure Nothing)
                  (do mrT <- lookupST rm armT; mrF <- lookupST rm armF
                      case (mrT, mrF) of
                        (Just rT, Just rF) =>
                          ifST (rT.parent /= Just rn.rgnId || rF.parent /= Just rn.rgnId
                                || not (null rT.params) || not (null rF.params)
                                || not (null rT.stmts) || not (null rF.stmts))
                            (pure Nothing)
                            (do mtT <- lookupST nm rT.term; mtF <- lookupST nm rF.term
                                case (mtT, mtF) of
                                  (Just tnT, Just tnF) => do
                                    let mTermKind : Maybe ConvTerm
                                        mTermKind = case (tnT.instr, tnF.instr) of
                                          (InstReturn, InstReturn)   => if length tnT.src == 1 then Just ConvReturn else Nothing
                                          (InstJump j1, InstJump j2) => if j1 == j2 then Just (ConvJump j1) else Nothing
                                          _                          => Nothing
                                    case mTermKind of
                                      Nothing => pure Nothing
                                      Just termKind =>
                                        ifST (length tnT.src /= length tnF.src) (pure Nothing) (do
                                          defOk <- allListST (otherArmDeadST nm rm armT armF) (defR :: map Builtin.snd arms)
                                          ifST (not defOk) (pure Nothing) (do
                                            mArgs <- mapStrictST (\(a, b) => do
                                                       mna <- lookupST nm a; mnb <- lookupST nm b
                                                       pure (case (mna, mnb) of
                                                               (Just na, Just nb) =>
                                                                 if na.ty == nb.ty && (a == b || not (isManagedValueTy na.ty))
                                                                   then Just (a, b, na.ty)
                                                                   else Nothing
                                                               _ => Nothing)) (zip tnT.src tnF.src)
                                            case mArgs of
                                              Nothing => pure Nothing
                                              Just argSpecs => do
                                                nsT <- lookupOrST byRgn armT []
                                                nsF <- lookupOrST byRgn armF []
                                                let armNodesT = filter (\nd => nd.nodeId /= rT.term) nsT
                                                    armNodesF = filter (\nd => nd.nodeId /= rF.term) nsF
                                                pure (if length armNodesT <= 6 && length armNodesF <= 6
                                                         && all isSpeculatablePure armNodesT
                                                         && all isSpeculatablePure armNodesF
                                                        then Just (MkConvMatch rn cond rT rF termKind argSpecs)
                                                        else Nothing)))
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
              nextIdRef <- newSTRef (maxNodeCapI g.nodes)
              addedVec  <- newSTVec 4
              merged <- mapListST (\(a, b, ty) =>
                ifST (a == b) (pure a) (do
                  nid <- readSTRef nextIdRef; writeSTRef nextIdRef (S nid)
                  _ <- pushSTVec addedVec (mkPureNode nid 0 ty m.rgn.rgnId [m.cond, a, b] InstWhere).node
                  pure nid)) m.argSpecs
              added <- toListSTVec addedVec
              let newTerm = case m.termKind of
                              ConvReturn   => (mkTermNode m.rgn.term 0 TUnit m.rgn.rgnId merged InstReturn).node
                              ConvJump tgt => (mkTermNode m.rgn.term 0 TUnit m.rgn.rgnId merged (InstJump tgt)).node
                  nds' = map (\nd =>
                           if nd.nodeId == m.rgn.term then newTerm
                           else if nd.nodeId == m.rT.term then mkUnitTombstoneNode m.rT.term m.rgn.rgnId
                           else if nd.nodeId == m.rF.term then mkUnitTombstoneNode m.rF.term m.rgn.rgnId
                           else if nd.home == armT || nd.home == armF then { home := m.rgn.rgnId } nd
                           else nd) g.nodes ++ added
                  rgs' = filter (\r => r.rgnId /= armT && r.rgnId /= armF) g.regions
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
    nextRef  <- newSTRef (maxNodeCapI fg.nodes)
    addedVec <- newSTVec 8
    upds     <- newSTTable (maxNodeCapI fg.nodes)
    anyCRef  <- newSTRef False
    let addPureNd : Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                    {auto 0 ok : opRole (instructionOp ins) = RolePure} -> ST s UOpId
        addPureNd ty r src ins {ok} = do
          nid <- readSTRef nextRef; writeSTRef nextRef (S nid)
          let nd = (mkPureNode nid 0 ty r src ins {ok}).node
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
        mkBool r bv = addPureNd TBool r [] (InstConst (CBool bv))
        combineWhere : RegionId -> UOpId -> UOpId -> UOpId -> ST s UOpId
        combineWhere r cond vt vf =
          ifST (vt == vf) (pure vt) (do
            bt <- constBool vt; bf <- constBool vf
            case (bt, bf) of
              (Just t, Just f) =>
                ifST (t == f) (mkBool r t) (ifST t (pure cond) (addPureNd TBool r [cond] (InstAlu AluNot)))
              _ => addPureNd TBool r [cond, vt, vf] InstWhere)
    let evalTag : Nat -> RegionId -> List (Integer, RegionId) -> RegionId -> UOpId -> ST s (Maybe UOpId)
        evalTag Z _ _ _ _ = pure Nothing
        evalTag (S d) r arms defR u = do
          mun <- lookupST nm u
          case mun of
            Nothing => pure Nothing
            Just un =>
              case matchConOrAtom un of
                Just (_, cid) => do
                  mb <- pureBoolRet (lookupSwitchArm arms defR (cast cid))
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
                            ma <- evalTag d r arms defR x
                            case ma of
                              Nothing => pure Nothing
                              Just va => do
                                mb <- evalTag d r arms defR y
                                case mb of
                                  Nothing => pure Nothing
                                  Just vb => do w <- combineWhere r c va vb; pure (Just w))
                        Nothing => pure Nothing
                    _ => pure Nothing
    let evalInt : Nat -> RegionId -> List (Integer, RegionId) -> RegionId -> UOpId -> ST s (Maybe UOpId)
        evalInt Z _ _ _ _ = pure Nothing
        evalInt (S d) r arms defR u = do
          mun <- lookupST nm u
          case mun of
            Nothing => pure Nothing
            Just un =>
              case (un.op, un.arg) of
                (OpConst, ArgConst (CBits w s raw)) => do
                  let k = if s == Signed then toSigned w raw else raw
                  mb <- pureBoolRet (lookupSwitchArm arms defR k)
                  case mb of
                    Just bv => do id <- mkBool r bv; pure (Just id)
                    Nothing => pure Nothing
                _ =>
                  ifST (un.ty == TBool) (do
                    mT <- pureBoolRet (lookupSwitchArm arms defR 1); mF <- pureBoolRet (lookupSwitchArm arms defR 0)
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
                              ma <- evalInt d r arms defR x
                              case ma of
                                Nothing => pure Nothing
                                Just va => do
                                  mb <- evalInt d r arms defR y
                                  case mb of
                                    Nothing => pure Nothing
                                    Just vb => do w <- combineWhere r c va vb; pure (Just w))
                          Nothing => pure Nothing
                      (OpTag, [x]) => evalTag (S d) r arms defR x
                      _ => pure Nothing)
    forEachST fg.regions (\rn => do
      mt <- lookupST nm rn.term
      whenJustST mt (\sw =>
        case (sw.instr, sw.src) of
          (InstSwitch arms defR, [sc]) => do
            savedN   <- readSTRef nextRef
            savedLen <- lenSTVec addedVec
            mRes     <- evalInt 5 rn.rgnId arms defR sc
            case mRes of
              Just resId => do
                let retNd = (mkTermNode rn.term 0 TUnit rn.rgnId [resId] InstReturn).node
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
