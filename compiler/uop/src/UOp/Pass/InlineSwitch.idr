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
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Pass.RewritePure
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- 1. Pure-arm boolean switch if-conversion (`Switch -> OpWhere`)

data ConvTerm = ConvReturn | ConvJump RegionId

record ConvMatch where
  constructor MkConvMatch
  rgn      : RegionNode
  cond     : UOpId
  rT       : RegionNode
  rF       : RegionNode
  termKind : ConvTerm
  argSpecs : List (UOpId, UOpId, Ty)

-- A branchless select demands both operands. An existing statement before
-- this terminator is already evaluated, and the new select keeps its use.
-- When no select remains, the condition must itself be safe to discard.
readySelectST : STTable s UOpNode -> STTable s BlockArg -> STTable s RegionId -> Nat -> RegionNode -> UOpId ->
                List (UOpId, UOpId, Ty) -> ST s Bool
readySelectST nm ps anchors cap rn cond args = case foldr changed [] args of
  [] => readyValuesST nm ps cap (\_ => pure Nothing) [cond]
  operands => readyValuesST nm ps cap scheduled (cond :: operands)
  where
    changed : (UOpId, UOpId, Ty) -> List UOpId -> List UOpId
    changed (a, b, _) rest = if a == b then rest else a :: b :: rest

    scheduled : UOpId -> ST s (Maybe Bool)
    scheduled u = do
      owner <- lookupST anchors u
      pure (if owner == Just rn.rgnId then Just True else Nothing)

checkConvertibleRgnST : STTable s UOpNode -> STTable s BlockArg -> STTable s RegionNode -> STBitSet s ->
                        STTable s Nat -> STTable s RegionId -> Nat -> RegionNode -> ST s (Maybe ConvMatch)
checkConvertibleRgnST nm ps rm hasChild sizes anchors cap rn = do
  Just sw <- lookupST nm rn.term | Nothing => pure Nothing
  (InstSwitch arms defR, [cond]) <- pure (sw.instr, sw.src) | _ => pure Nothing
  Just TBool <- lookupValueTyST nm ps cond | _ => pure Nothing
  -- Move exactly the two selected leaves. Leave any distinct default
  -- subtree attached, and never import captures into an isolated root.
  let armT = dispatch 1 arms defR
      armF = dispatch 0 arms defR
  True <- pure (armT /= armF && (defR == armT || defR == armF) && not (isIsolatedKind rn.kind))
    | False => pure Nothing
  Just (rT, tnT) <- leaf armT | Nothing => pure Nothing
  Just (rF, tnF) <- leaf armF | Nothing => pure Nothing
  Just kind <- pure (commonTerm tnT tnF) | Nothing => pure Nothing
  True <- pure (length tnT.src == length tnF.src) | False => pure Nothing
  Just args <- mapStrictST pair (zip tnT.src tnF.src) | Nothing => pure Nothing
  True <- readySelectST nm ps anchors cap rn cond args | False => pure Nothing
  pure (Just (MkConvMatch rn cond rT rF kind args))
  where
    leaf : RegionId -> ST s (Maybe (RegionNode, UOpNode))
    leaf ar = do
      False <- testBitST hasChild ar | True => pure Nothing
      Just r <- lookupST rm ar | Nothing => pure Nothing
      True <- pure (r.parent == Just rn.rgnId && null r.args && null r.stmts)
        | False => pure Nothing
      size <- lookupOrST sizes ar 0
      True <- pure (size <= S 6) | False => pure Nothing -- includes the terminator
      Just term <- lookupST nm r.term | Nothing => pure Nothing
      pure (Just (r, term))

    commonTerm : UOpNode -> UOpNode -> Maybe ConvTerm
    commonTerm t f = case (t.instr, f.instr) of
      (InstReturn, InstReturn) => if length t.src == 1 then Just ConvReturn else Nothing
      (InstJump i, InstJump j) => if i == j then Just (ConvJump i) else Nothing
      _ => Nothing

    pair : (UOpId, UOpId) -> ST s (Maybe (UOpId, UOpId, Ty))
    pair (a, b) = do
      Just x <- lookupValueTyST nm ps a | Nothing => pure Nothing
      Just y <- lookupValueTyST nm ps b | Nothing => pure Nothing
      pure (if x == y && (a == b || independentValue x)
             then Just (a, b, x) else Nothing)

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
        let rCap = regionCapacity fg0
        let nCap = definitionCapacity fg0
        ps       <- argumentTableST nCap fg0.regions
        nm       <- newSTTable nCap
        rm       <- newSTTable rCap
        hasChild <- newSTBitSet rCap
        sizes    <- newSTTable rCap
        -- Every converted arm has an empty schedule. Its replacement adds
        -- only pure nodes, so this index survives the whole fixpoint.
        anchors  <- newSTTable nCap
        forEachST fg0.regions (\r => forEachST r.stmts (\u => insertST anchors u r.rgnId))
        whileFuelST (S (length fg0.regions)) (do
          g <- readSTRef gRef
          clearST nm; clearST rm; clearAllST hasChild; clearST sizes
          let cap = definitionCapacity g
          forEachST g.nodes (\nd => do
            insertST nm nd.nodeId nd
            modifyST sizes nd.home (\cur => Just (S (fromMaybe 0 cur))))
          forEachST g.regions (\rn => do insertST rm rn.rgnId rn; whenJustST rn.parent (setBitST hasChild))
          foundRef <- newSTRef (the (Maybe ConvMatch) Nothing)
          forEachST g.regions (\rn => do
            f <- readSTRef foundRef
            whenST (isNothing f) (do
              mc <- checkConvertibleRgnST nm ps rm hasChild sizes anchors cap rn
              whenJustST mc (\m => writeSTRef foundRef (Just m))))
          mf <- readSTRef foundRef
          case mf of
            Nothing => pure False
            Just m => do
              let armT = m.rT.rgnId; armF = m.rF.rgnId
              nextIdRef <- newSTRef cap
              addedVec  <- newSTVec 4
              merged <- mapListST (\(a, b, ty) =>
                ifST (a == b) (pure a) (do
                  nid <- readSTRef nextIdRef; writeSTRef nextIdRef (S nid)
                  _ <- pushSTVec addedVec (mkPureNode nid ty m.rgn.rgnId [m.cond, a, b] InstWhere).node
                  pure nid)) m.argSpecs
              added <- toListSTVec addedVec
              let newTerm = case m.termKind of
                              ConvReturn   => (mkTermNode m.rgn.term m.rgn.rgnId merged InstReturn).node
                              ConvJump tgt => (mkTermNode m.rgn.term m.rgn.rgnId merged (InstJump tgt)).node
                  nds' = map (\nd =>
                           if nd.nodeId == m.rgn.term then newTerm
                           else if nd.nodeId == m.rT.term then mkUnitTombstoneNode m.rT.term m.rgn.rgnId
                           else if nd.nodeId == m.rF.term then mkUnitTombstoneNode m.rF.term m.rgn.rgnId
                           else if nd.home == armT || nd.home == armF then rehomeNode m.rgn.rgnId nd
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
  case nd.instr of
    InstConst (CBool bv) => Just bv
    _ => Nothing
nodeConstBool Nothing = Nothing

data BoolExit = BoolExitRet | BoolExitJump RegionId

Eq BoolExit where
  BoolExitRet    == BoolExitRet    = True
  BoolExitJump a == BoolExitJump b = a == b
  _              == _              = False

public export
collapseBoolSwitchesST : FnGraph -> ST s (FnGraph, Bool)
collapseBoolSwitchesST fg =
  ifST (not (any (\nd => nd.op == OpSwitch) fg.nodes)) (pure (fg, False)) (do
    nm       <- loadNodeTblST fg.nodes
    rm       <- loadRgnTblST fg.regions
    let cap = definitionCapacity fg
    ps <- argumentTableST cap fg.regions
    nextRef  <- newSTRef cap
    addedVec <- newSTVec 8
    upds     <- newSTTable cap
    anyCRef  <- newSTRef False
    let addPureNd : (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                    {auto 0 ok : opRole (instructionOp ins) = RolePure} ->
                    {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
        addPureNd ty r src ins {ok} = do
          nid <- readSTRef nextRef; writeSTRef nextRef (S nid)
          let nd = (mkPureNode nid ty r src ins {ok}).node
          insertST nm nid nd; _ <- pushSTVec addedVec nd; pure nid
        pureBoolExit : RegionId -> ST s (Maybe (BoolExit, Bool))
        pureBoolExit ar = do
          mar <- lookupST rm ar
          case mar of
            Nothing => pure Nothing
            Just arn =>
              ifST (not (null arn.args) || not (null arn.stmts) || not (null arn.decls)) (pure Nothing) (do
                mat <- lookupST nm arn.term
                case mat of
                  Just at => case (at.instr, at.src) of
                    (InstReturn, [rv]) => do
                      mrv <- lookupST nm rv
                      pure (map (\b => (BoolExitRet, b)) (nodeConstBool mrv))
                    (InstJump j, [rv]) => do
                      mrv <- lookupST nm rv
                      pure (map (\b => (BoolExitJump j, b)) (nodeConstBool mrv))
                    _ => pure Nothing
                  Nothing => pure Nothing)
        pureBoolFor : BoolExit -> RegionId -> ST s (Maybe Bool)
        pureBoolFor expected ar = do
          me <- pureBoolExit ar
          pure (case me of
            Just (ex, bv) => if ex == expected then Just bv else Nothing
            Nothing => Nothing)
        constBool : UOpId -> ST s (Maybe Bool)
        constBool u = do mnd <- lookupST nm u; pure (nodeConstBool mnd)
        mkBool : RegionId -> Bool -> ST s UOpId
        mkBool r bv = addPureNd TBool r [] (InstConst (CBool bv))
        discard : List UOpId -> ST s Bool
        discard = readyValuesST nm ps cap (\_ => pure Nothing)
        combineWhere : RegionId -> UOpId -> UOpId -> UOpId -> ST s (Maybe UOpId)
        combineWhere r cond vt vf = do
          bt <- constBool vt
          bf <- constBool vf
          if vt == vf || (isJust bt && bt == bf)
            then ifST !(discard [cond]) (pure (Just vt)) (pure Nothing)
            else case (bt, bf) of
              (Just t, Just _) =>
                if t then pure (Just cond) else map Just (addPureNd TBool r [cond] (InstAlu AluNot))
              _ => map Just (addPureNd TBool r [cond, vt, vf] InstWhere)
    let evalTag : Nat -> BoolExit -> RegionId -> List (Integer, RegionId) -> RegionId -> UOpId -> ST s (Maybe UOpId)
        evalTag Z _ _ _ _ _ = pure Nothing
        evalTag (S d) ex r arms defR u = do
          mun <- lookupST nm u
          case mun of
            Nothing => pure Nothing
            Just un =>
              case matchConOrAtom un of
                Just (_, cid) => do
                  -- Folding a tag can also remove the final use of its constructor.
                  True <- discard un.src | False => pure Nothing
                  mb <- pureBoolFor ex (dispatch (cast cid) arms defR)
                  case mb of
                    Just bv => do id <- mkBool r bv; pure (Just id)
                    Nothing => pure Nothing
                Nothing =>
                  case (un.op, un.src) of
                    (OpWhere, [c, x, y]) => do
                      Just TBool <- lookupValueTyST nm ps c | _ => pure Nothing
                      Just va <- evalTag d ex r arms defR x | Nothing => pure Nothing
                      Just vb <- evalTag d ex r arms defR y | Nothing => pure Nothing
                      combineWhere r c va vb
                    _ => pure Nothing
    let evalInt : Nat -> BoolExit -> RegionId -> List (Integer, RegionId) -> RegionId -> UOpId -> ST s (Maybe UOpId)
        evalInt Z _ _ _ _ _ = pure Nothing
        evalInt (S d) ex r arms defR u = do
          mun <- lookupST nm u
          case mun >>= switchConstKey of
            Just k => do
              Just bv <- pureBoolFor ex (dispatch k arms defR) | Nothing => pure Nothing
              map Just (mkBool r bv)
            Nothing => do
              ty <- lookupValueTyST nm ps u
              ifST (ty == Just TBool) (do
                Just bT <- pureBoolFor ex (dispatch 1 arms defR) | Nothing => pure Nothing
                Just bF <- pureBoolFor ex (dispatch 0 arms defR) | Nothing => pure Nothing
                vT <- mkBool r bT
                vF <- mkBool r bF
                combineWhere r u vT vF) $ do
                  Just un <- pure mun | Nothing => pure Nothing
                  case (un.op, un.src) of
                    (OpWhere, [c, x, y]) => do
                      Just TBool <- lookupValueTyST nm ps c | _ => pure Nothing
                      Just va <- evalInt d ex r arms defR x | Nothing => pure Nothing
                      Just vb <- evalInt d ex r arms defR y | Nothing => pure Nothing
                      combineWhere r c va vb
                    (OpTag, [x]) => evalTag (S d) ex r arms defR x
                    _ => pure Nothing
    forEachST fg.regions (\rn => do
      mt <- lookupST nm rn.term
      whenJustST mt (\sw =>
        case (sw.instr, sw.src) of
          (InstSwitch arms defR, [sc]) => do
            mDefExit <- pureBoolExit defR
            whenJustST mDefExit (\(ex, _) => do
              savedN   <- readSTRef nextRef
              savedLen <- lenSTVec addedVec
              mRes     <- evalInt 5 ex rn.rgnId arms defR sc
              case mRes of
                Just resId => do
                  let newTerm = case ex of
                        BoolExitRet    => (mkTermNode rn.term rn.rgnId [resId] InstReturn).node
                        BoolExitJump j => (mkTermNode rn.term rn.rgnId [resId] (InstJump j)).node
                  insertST nm rn.term newTerm; insertST upds rn.term newTerm; writeSTRef anyCRef True
                Nothing => do
                  curLen <- lenSTVec addedVec
                  forRangeST savedLen curLen (\_ => do
                    mp <- popSTVec addedVec
                    whenJustST mp (\nd => deleteST nm nd.nodeId))
                  writeSTRef nextRef savedN)
          _ => pure ()))
    anyC <- readSTRef anyCRef
    ifST (not anyC) (pure (fg, False)) (do
      added <- toListSTVec addedVec
      nds' <- mapListST (\nd => do mu <- lookupST upds nd.nodeId; pure (fromMaybe nd mu)) fg.nodes
      pure ({ nodes := nds' ++ added } fg, True)))

public export
collapseBoolSwitches : FnGraph -> (FnGraph, Bool)
collapseBoolSwitches fg = runST (\s => collapseBoolSwitchesST {s} fg)
