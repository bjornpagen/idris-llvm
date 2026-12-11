-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tail-call marking (`NF_MUST_TAIL`), Tail Recursion Modulo Cons (TRMC via
||| `OpHole` + `OpLoop`), associative/commutative accumulator loop lowering
||| (`AccumLoop` over closed `AccumOp` + `BuiltinSym`, zero string comparisons),
||| and self-recursive `OpTailCall` -> `OpLoop` + `OpJump` promotion.
module UOp.Pass.Tail

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Borrow
import public UOp.Pass.TailLoop

%default total

-- Tail pass statistics

public export
record TailStats where
  constructor MkTailStats
  tailCallsMarked   : Nat
  selfLoopsLowered  : Nat
  trmcLoopsLowered  : Nat
  accumLoopsLowered : Nat

public export
Eq TailStats where
  a == b = a.tailCallsMarked   == b.tailCallsMarked
        && a.selfLoopsLowered  == b.selfLoopsLowered
        && a.trmcLoopsLowered  == b.trmcLoopsLowered
        && a.accumLoopsLowered == b.accumLoopsLowered

public export
Show TailStats where
  show s = "TailStats{musttail=" ++ show s.tailCallsMarked
        ++ ", selfLoops=" ++ show s.selfLoopsLowered
        ++ ", trmc=" ++ show s.trmcLoopsLowered
        ++ ", accum=" ++ show s.accumLoopsLowered ++ "}"

public export
zeroTailStats : TailStats
zeroTailStats = MkTailStats 0 0 0 0

-- 1. Trailing `Call + Return` -> `OpTailCall` promotion & `NF_MUST_TAIL` marking

lookupFnInMod : String -> List FnGraph -> Maybe FnGraph
lookupFnInMod _ [] = Nothing
lookupFnInMod nm (f :: fs) = if f.fnName == nm then Just f else lookupFnInMod nm fs

calleeCompatible : List FnGraph -> Ty -> UOpNode -> Bool
calleeCompatible fns callerRet callNd =
  case callNd.arg of
    ArgCall _ nm =>
      case lookupFnInMod nm fns of
        Just callee => callee.retTy == callerRet && length callNd.src == length callee.params
        Nothing     => False
    _ => False

lastElem : List a -> Maybe a
lastElem [] = Nothing
lastElem [x] = Just x
lastElem (_ :: xs) = lastElem xs

initList : List a -> List a
initList [] = []
initList [_] = []
initList (x :: xs) = x :: initList xs

markTailCallsInFn : List FnGraph -> FnGraph -> (FnGraph, Nat)
markTailCallsInFn allFns fg0 =
  if isNil fg0.nodes then (fg0, 0)
  else
    let uses = countNodeUses fg0
        rgnIds = map (.rgnId) fg0.regions
        (fg1, removed, marked) = foldl (stepRgn uses) (fg0, [], 0) rgnIds
        fg2 = if isNil removed then fg1 else compactRemovedNodes removed fg1
    in (fg2, marked)
  where
    stepRgn : List (UOpId, Nat) -> (FnGraph, List UOpId, Nat) -> RegionId -> (FnGraph, List UOpId, Nat)
    stepRgn uses (fg, rem, cnt) rid =
      if not (isFnReturningRegion fg rid) then (fg, rem, cnt)
      else case lookupRegion rid fg.regions of
        Nothing => (fg, rem, cnt)
        Just rn =>
          case lookupNode rn.term fg.nodes of
            Nothing => (fg, rem, cnt)
            Just termNd =>
              case (termNd.op, termNd.src) of
                (OpReturn, [retVal]) =>
                  if lastElem rn.stmts == Just retVal && useCountOf retVal uses == 1
                    then case lookupNode retVal fg.nodes of
                      Just callNd =>
                        if callNd.op == OpCall && calleeCompatible allFns fg.retTy callNd
                          then
                            let term' = { op := OpTailCall
                                        , ty := TUnit
                                        , src := callNd.src
                                        , arg := callNd.arg
                                        , flags := termNd.flags .|. nfMustTail } termNd
                                rn'   = { stmts := initList rn.stmts } rn
                                fg1   = updateRegionT rn' (updateNodeT term' fg)
                            in (fg1, retVal :: rem, S cnt)
                          else (fg, rem, cnt)
                      Nothing => (fg, rem, cnt)
                    else (fg, rem, cnt)
                (OpTailCall, _) =>
                  if not (hasFlag termNd.flags nfMustTail) && calleeCompatible allFns fg.retTy termNd
                    then let term' = { flags := termNd.flags .|. nfMustTail } termNd
                         in (updateNodeT term' fg, rem, S cnt)
                    else (fg, rem, cnt)
                _ => (fg, rem, cnt)

public export
runTailCallMarking : UIRModule -> (UIRModule, Nat)
runTailCallMarking mod =
  let (fns', cnt) = go mod.fns
  in ({ fns := fns' } mod, cnt)
  where
    go : List FnGraph -> (List FnGraph, Nat)
    go [] = ([], 0)
    go (fg :: rest) =
      let (fg1, c1) = markTailCallsInFn mod.fns fg
          (rs1, c2) = go rest
      in (fg1 :: rs1, c1 + c2)

-- 2. TRMC destination-passing hole transformation (`OpHole` + `OpLoop`)

lookupSumCtorsMod : Nat -> List (Nat, List (List Ty)) -> Maybe (List (List Ty))
lookupSumCtorsMod _ [] = Nothing
lookupSumCtorsMod sid ((s, cs) :: rest) = if sid == s then Just cs else lookupSumCtorsMod sid rest

listAtT : Nat -> List a -> Maybe a
listAtT _ [] = Nothing
listAtT Z (x :: _) = Just x
listAtT (S k) (_ :: xs) = listAtT k xs

isTrmcCtorNode : UIRModule -> LayoutTable -> UOpNode -> Bool
isTrmcCtorNode mod layouts nd =
  case (nd.op, nd.arg) of
    (OpCon, ArgCon sid cid hmask) =>
      hmask == 0 && not (isStaticCellFlag nd.flags) && ctorValid sid cid
    (OpReuse, ArgReuse sid cid _) =>
      not (isNil nd.src) && ctorValid sid cid
    _ => False
  where
    ctorValid : Nat -> Nat -> Bool
    ctorValid sid cid =
      let hasDecl = case lookupSumCtorsMod sid mod.sums of
                      Just cs => cid < length cs
                      Nothing => False
          okLayout = case findSum sid layouts of
                       Nothing => True
                       Just sl =>
                         sumKind sl /= ZeroWord &&
                         case findCtor cid sl of
                           Just cl => not (ctorIsAtom cl)
                           Nothing => True
      in hasDecl && okLayout

record TrmcArm where
  constructor MkTrmcArm
  rgnId        : RegionId
  callId       : UOpId
  topId        : UOpId
  botId        : UOpId
  holeFieldIdx : Nat
  botIsReuse   : Bool

findTrmcArmInRegion : UIRModule -> LayoutTable -> FnGraph -> List (UOpId, Nat) ->
                      RegionNode -> Maybe TrmcArm
findTrmcArmInRegion mod layouts fg uses rn =
  if not (isFnReturningRegion fg rn.rgnId) || length rn.stmts < 2 then Nothing
  else case lookupNode rn.term fg.nodes of
    Just termNd =>
      case (termNd.op, termNd.src) of
        (OpReturn, [topId]) =>
          case lookupNode topId fg.nodes of
            Just topNd =>
              if topNd.home /= rn.rgnId || topNd.ty /= fg.retTy || useCountOf topId uses /= 1
                 || isNothing (findStmtIdx rn topId) || not (isTrmcCtorNode mod layouts topNd)
                then Nothing
                else walkChain 8 [topId] topId
            Nothing => Nothing
        _ => Nothing
    Nothing => Nothing
  where
    ctorSidCid : UOpNode -> Maybe (Nat, Nat, Bool, List UOpId)
    ctorSidCid nd =
      case (nd.op, nd.arg, nd.src) of
        (OpCon,   ArgCon sid cid _,   fs)      => Just (sid, cid, False, fs)
        (OpReuse, ArgReuse sid cid _, _ :: fs) => Just (sid, cid, True, fs)
        _ => Nothing

    findBestSelfField : List Ty -> Nat -> List UOpId -> Maybe (Nat, Nat, UOpId) -> Maybe (Nat, Nat, UOpId)
    findBestSelfField _ _ [] best = best
    findBestSelfField ctorFieldTys fi (fid :: rest) best =
      let cand =
            if fi >= 64 then Nothing
            else case listAtT fi ctorFieldTys of
              Just fty =>
                if fty /= fg.retTy then Nothing
                else case lookupNode fid fg.nodes of
                  Just fNd =>
                    case (fNd.op, fNd.arg) of
                      (OpCall, ArgCall _ nm) =>
                        if nm == fg.fnName && length fNd.src == length fg.params
                           && fNd.home == rn.rgnId && useCountOf fid uses == 1
                          then map (\cIdx => (cIdx, fi, fid)) (findStmtIdx rn fid)
                          else Nothing
                      _ => Nothing
                  Nothing => Nothing
              Nothing => Nothing
          best1 = case (cand, best) of
                    (Just (cIdx, hIdx, cId), Just (bIdx, _, _)) =>
                      if cIdx > bIdx then Just (cIdx, hIdx, cId) else best
                    (Just x, Nothing) => Just x
                    (Nothing, _) => best
      in findBestSelfField ctorFieldTys (S fi) rest best1

    findBestNextCtor : List UOpId -> Nat -> List UOpId -> Maybe (Nat, UOpId) -> Maybe (Nat, UOpId)
    findBestNextCtor _ _ [] best = best
    findBestNextCtor chain curIdx (fid :: rest) best =
      let cand =
            if elem fid chain then Nothing
            else case lookupNode fid fg.nodes of
              Just fNd =>
                if fNd.home == rn.rgnId && useCountOf fid uses == 1 && isTrmcCtorNode mod layouts fNd
                  then case findStmtIdx rn fid of
                    Just nIdx => if nIdx < curIdx then Just (nIdx, fid) else Nothing
                    Nothing   => Nothing
                  else Nothing
              Nothing => Nothing
          best1 = case (cand, best) of
                    (Just (nIdx, nId), Just (bIdx, _)) =>
                      if nIdx > bIdx then Just (nIdx, nId) else best
                    (Just x, Nothing) => Just x
                    (Nothing, _) => best
      in findBestNextCtor chain curIdx rest best1

    walkChain : Nat -> List UOpId -> UOpId -> Maybe TrmcArm
    walkChain Z _ _ = Nothing
    walkChain (S depth) chain curId =
      case lookupNode curId fg.nodes >>= ctorSidCid of
        Nothing => Nothing
        Just (sid, cid, isReuse, fieldIds) =>
          case lookupSumCtorsMod sid mod.sums >>= listAtT cid of
            Nothing => Nothing
            Just ctorFieldTys =>
              case findBestSelfField ctorFieldTys 0 fieldIds Nothing of
                Just (callIdx, holeIdx, callId) =>
                  if hasCleanTrailingGap fg rn callIdx callId (\s => elem s chain)
                    then case chain of
                      [] => Nothing
                      _  => Just (MkTrmcArm rn.rgnId callId (fromMaybe curId (lastElem (reverse chain))) curId holeIdx isReuse)
                    else Nothing
                Nothing =>
                  case findStmtIdx rn curId of
                    Nothing => Nothing
                    Just curIdx =>
                      case findBestNextCtor chain curIdx fieldIds Nothing of
                        Nothing => Nothing
                        Just (_, nextId) => walkChain depth (nextId :: chain) nextId

||| Lower self-recursive constructor-chain functions into destination-passing
||| `OpHole` (`HoleRoot`/`HoleField`/`HoleFill`/`HoleTake`) + `OpLoop` loops.
public export
lowerTrmcInFn : UIRModule -> LayoutTable -> FnGraph -> Maybe FnGraph
lowerTrmcInFn mod layouts fg0 =
  case fg0.retTy of
    TSum retSid =>
      if isNil fg0.nodes || isNil fg0.regions || hasLoopBlockingOps fg0 then Nothing
      else
        let uses = countNodeUses fg0
            arms = mapMaybe (findTrmcArmInRegion mod layouts fg0 uses) fg0.regions
        in if isNil arms then Nothing
           else
             let hasOtherSelfCall =
                   any (\nd => case (nd.op, nd.arg) of
                                 (OpCall, ArgCall _ nm) =>
                                   nm == fg0.fnName && isFnReturningRegion fg0 nd.home &&
                                   not (any (\a => a.callId == nd.nodeId) arms)
                                 _ => False) fg0.nodes
             in if hasOtherSelfCall then Nothing
                else
                  let holeTy = THolePtr fg0.retTy
                      (lp, fg1) = wrapFnBodyInStateLoop holeTy Owned OpHole (ArgHole HoleRoot) True fg0
                      (fg2, removed) = foldl (rewriteArm retSid holeTy lp) (fg1, []) arms
                      fg3 = rewriteStateLoopExits lp
                              (\rid => any (\a => a.rgnId == rid) arms)
                              (\rid, val, _ => finishBaseExit lp rid val)
                              fg2
                  in Just (compactRemovedNodes removed fg3)
    _ => Nothing
  where
    rewriteArm : Nat -> Ty -> StateLoopInfo -> (FnGraph, List UOpId) -> TrmcArm -> (FnGraph, List UOpId)
    rewriteArm retSid holeTy lp (fg, rem) arm =
      let callArgs = case lookupNode arm.callId fg.nodes of
                       Just cn => cn.src
                       Nothing => []
          bitMask : Bits64 = shiftL 1 (restrict 63 (cast arm.holeFieldIdx))
          fg1 = if arm.botIsReuse
                  then let (phId, f0) = appendFreshNode OpConst 0 fg.retTy arm.rgnId [] (ArgConst (CAtom retSid 0)) fg
                       in case lookupNode arm.botId f0.nodes of
                            Just bNd =>
                              case bNd.arg of
                                ArgReuse sid cid mask =>
                                  let bNd' = { src := replaceAtIdx (S arm.holeFieldIdx) phId bNd.src
                                             , arg := ArgReuse sid cid (mask .&. complement bitMask) } bNd
                                  in updateNodeT bNd' f0
                                _ => f0
                            Nothing => f0
                  else case lookupNode arm.botId fg.nodes of
                         Just bNd =>
                           case bNd.arg of
                             ArgCon sid cid _ =>
                               let bNd' = { src := removeAtIdx arm.holeFieldIdx bNd.src
                                          , arg := ArgCon sid cid bitMask } bNd
                               in updateNodeT bNd' fg
                             _ => fg
                         Nothing => fg
          (fillId, fg2) = appendFreshNode OpHole 0 TUnit arm.rgnId [lp.loopStateId, arm.topId] (ArgHole HoleFill) fg1
          (nextHoleId, fg3) = appendFreshNode OpHole 0 holeTy arm.rgnId [arm.botId] (ArgHole (HoleField arm.holeFieldIdx)) fg2
          fg4 = case lookupRegion arm.rgnId fg3.regions of
                  Nothing  => fg3
                  Just arn =>
                    let stmts1 = case findStmtIdx arn arm.callId of
                                   Just cPos => removeAtIdx cPos arn.stmts
                                   Nothing   => arn.stmts
                        arn' = { stmts := stmts1 ++ [fillId, nextHoleId] } arn
                    in rewriteTermToJump arn.term nextHoleId callArgs lp.loopR (updateRegionT arn' fg3)
      in (fg4, arm.callId :: rem)

    finishBaseExit : StateLoopInfo -> RegionId -> UOpId -> FnGraph -> (UOpId, FnGraph)
    finishBaseExit lp rid val fg =
      let (fillId, fg1) = appendFreshNode OpHole 0 TUnit rid [lp.loopStateId, val] (ArgHole HoleFill) fg
          (takeId, fg2) = appendFreshNode OpHole 0 fg1.retTy rid [lp.initStateId] (ArgHole HoleTake) fg1
          fg3 = case lookupRegion rid fg2.regions of
                  Just rn => updateRegionT ({ stmts := rn.stmts ++ [fillId, takeId] } rn) fg2
                  Nothing => fg2
      in (takeId, fg3)

-- 3. Associative + commutative accumulator loop lowering (`AccumLoop`, ZERO strings!)

public export
data AccumOp = AccAdd | AccMul | AccAnd | AccOr | AccXor | AccBigAdd | AccBigMul

public export
Eq AccumOp where
  AccAdd    == AccAdd    = True
  AccMul    == AccMul    = True
  AccAnd    == AccAnd    = True
  AccOr     == AccOr     = True
  AccXor    == AccXor    = True
  AccBigAdd == AccBigAdd = True
  AccBigMul == AccBigMul = True
  _         == _         = False

public export
isBigAccum : AccumOp -> Bool
isBigAccum AccBigAdd = True
isBigAccum AccBigMul = True
isBigAccum _         = False

public export
accumBuiltinSym : AccumOp -> Maybe BuiltinSym
accumBuiltinSym AccBigAdd = Just SymBigAdd
accumBuiltinSym AccBigMul = Just SymBigMul
accumBuiltinSym _         = Nothing

public export
accumAluOp : AccumOp -> Maybe AluOp
accumAluOp AccAdd = Just AluAdd
accumAluOp AccMul = Just AluMul
accumAluOp AccAnd = Just AluAnd
accumAluOp AccOr  = Just AluOr
accumAluOp AccXor = Just AluXor
accumAluOp _      = Nothing

public export
accumIdentityConst : AccumOp -> Ty -> ConstVal
accumIdentityConst AccBigAdd _ = CBig 0
accumIdentityConst AccBigMul _ = CBig 1
accumIdentityConst op (TInt w s) =
  let raw : Integer = case op of
                        AccMul => 1
                        AccAnd => maskBits w (-1)
                        _      => 0
  in CBits w s raw
accumIdentityConst _ _ = CUnit

||| Machine-checked invariant: every big-integer accumulator op dispatches strictly
||| through closed `BuiltinSym` (`SymBigAdd` / `SymBigMul`), never string names.
public export
accumBigUsesBuiltinSym : (op : AccumOp) -> isBigAccum op = True ->
                         Either (accumBuiltinSym op = Just SymBigAdd)
                                (accumBuiltinSym op = Just SymBigMul)
accumBigUsesBuiltinSym AccBigAdd _ = Left Refl
accumBigUsesBuiltinSym AccBigMul _ = Right Refl
accumBigUsesBuiltinSym AccAdd    h = absurd h
accumBigUsesBuiltinSym AccMul    h = absurd h
accumBigUsesBuiltinSym AccAnd    h = absurd h
accumBigUsesBuiltinSym AccOr     h = absurd h
accumBigUsesBuiltinSym AccXor    h = absurd h

||| Machine-checked invariant: integer accumulator identity constants always match `TInt w s`.
public export
accumIntIdentityTy : (op : AccumOp) -> (w : Width) -> (s : Signedness) ->
                     isBigAccum op = False ->
                     constTy (accumIdentityConst op (TInt w s)) = TInt w s
accumIntIdentityTy AccAdd    _ _ _ = Refl
accumIntIdentityTy AccMul    _ _ _ = Refl
accumIntIdentityTy AccAnd    _ _ _ = Refl
accumIntIdentityTy AccOr     _ _ _ = Refl
accumIntIdentityTy AccXor    _ _ _ = Refl
accumIntIdentityTy AccBigAdd _ _ h = absurd h
accumIntIdentityTy AccBigMul _ _ h = absurd h

||| Machine-checked invariant: big-integer accumulator identity constants always have type `TBig`.
public export
accumBigIdentityTy : (op : AccumOp) -> isBigAccum op = True ->
                     constTy (accumIdentityConst op TBig) = TBig
accumBigIdentityTy AccBigAdd _ = Refl
accumBigIdentityTy AccBigMul _ = Refl
accumBigIdentityTy AccAdd    h = absurd h
accumBigIdentityTy AccMul    h = absurd h
accumBigIdentityTy AccAnd    h = absurd h
accumBigIdentityTy AccOr     h = absurd h
accumBigIdentityTy AccXor    h = absurd h

classifyAccumComb : UOpNode -> Ty -> Maybe AccumOp
classifyAccumComb nd retTy =
  if nd.ty /= retTy || length nd.src /= 2 then Nothing
  else case (retTy, nd.op, nd.arg) of
    (TInt _ _, OpAlu, ArgAlu AluAdd) => Just AccAdd
    (TInt _ _, OpAlu, ArgAlu AluMul) => Just AccMul
    (TInt _ _, OpAlu, ArgAlu AluAnd) => Just AccAnd
    (TInt _ _, OpAlu, ArgAlu AluOr)  => Just AccOr
    (TInt _ _, OpAlu, ArgAlu AluXor) => Just AccXor
    (TBig, OpExtCall, ArgExtSym sid nm) =>
      case resolveBuiltinSym sid nm of
        Just SymBigAdd => Just AccBigAdd
        Just SymBigMul => Just AccBigMul
        _              => Nothing
    _ => Nothing

emitAccumCombine : AccumOp -> Ty -> RegionId -> UOpId -> UOpId -> FnGraph -> (UOpId, FnGraph)
emitAccumCombine op retTy rid lhs rhs fg =
  case accumBuiltinSym op of
    Just bs => appendFreshNode OpExtCall 0 retTy rid [lhs, rhs] (ArgExtSym (symId bs) (symName bs)) fg
    Nothing =>
      let aop = fromMaybe AluAdd (accumAluOp op)
      in appendFreshNode OpAlu 0 retTy rid [lhs, rhs] (ArgAlu aop) fg

record AccumArm where
  constructor MkAccumArm
  rgnId      : RegionId
  callId     : UOpId
  combId     : UOpId
  stepId     : UOpId
  dropCallId : Maybe UOpId

findDropAfter : FnGraph -> UOpId -> List UOpId -> Maybe UOpId
findDropAfter _ _ [] = Nothing
findDropAfter fg target (s :: ss) =
  case lookupNode s fg.nodes of
    Just dn =>
      case (dn.op, dn.src) of
        (OpDrop, [x]) => if x == target then Just dn.nodeId else findDropAfter fg target ss
        _             => findDropAfter fg target ss
    Nothing => findDropAfter fg target ss

findAccumArms : FnGraph -> List (UOpId, Nat) -> Maybe (AccumOp, List AccumArm)
findAccumArms fg uses = go fg.regions Nothing []
  where
    selfCallIdx : RegionNode -> UOpId -> Maybe Nat
    selfCallIdx rn candId =
      case lookupNode candId fg.nodes of
        Just cn =>
          case (cn.op, cn.arg) of
            (OpCall, ArgCall _ nm) =>
              if nm == fg.fnName && length cn.src == length fg.params && cn.home == rn.rgnId
                then findStmtIdx rn candId
                else Nothing
            _ => Nothing
        Nothing => Nothing

    checkOne : RegionNode -> Maybe (AccumOp, AccumArm)
    checkOne rn =
      if not (isFnReturningRegion fg rn.rgnId) || isNil rn.stmts then Nothing
      else case lookupNode rn.term fg.nodes of
        Just termNd =>
          case (termNd.op, termNd.src) of
            (OpReturn, [combId]) =>
              case lookupNode combId fg.nodes of
                Just combNd =>
                  if combNd.home /= rn.rgnId || useCountOf combId uses /= 1 then Nothing
                  else case (classifyAccumComb combNd fg.retTy, combNd.src) of
                    (Just aop, [lhs, rhs]) =>
                      if lhs == rhs then Nothing
                      else
                        let lIdx = selfCallIdx rn lhs
                            rIdx = selfCallIdx rn rhs
                            picked : Maybe (UOpId, UOpId, Nat) =
                              case (lIdx, rIdx) of
                                (Just li, Just ri) => if li > ri then Just (lhs, rhs, li) else Just (rhs, lhs, ri)
                                (Just li, Nothing) => Just (lhs, rhs, li)
                                (Nothing, Just ri) => Just (rhs, lhs, ri)
                                (Nothing, Nothing) => Nothing
                        in case picked of
                          Nothing => Nothing
                          Just (callId, stepId, callStmtIdx) =>
                            let big = isBigAccum aop
                                uCnt = useCountOf callId uses
                                okAndDrop : Maybe (Maybe UOpId) =
                                  if not big
                                    then if uCnt == 1 then Just Nothing else Nothing
                                    else case findStmtIdx rn combId of
                                      Nothing => Nothing
                                      Just cIdx =>
                                        if cIdx <= callStmtIdx then Nothing
                                        else if uCnt == 1 then Just Nothing
                                        else if uCnt == 2
                                          then map Just (findDropAfter fg callId (dropPrefixN (S cIdx) rn.stmts))
                                          else Nothing
                            in case okAndDrop of
                              Nothing => Nothing
                              Just mDrop =>
                                if hasCleanTrailingGap fg rn callStmtIdx callId
                                     (\sid => sid == combId || Just sid == mDrop)
                                  then Just (aop, MkAccumArm rn.rgnId callId combId stepId mDrop)
                                  else Nothing
                    _ => Nothing
                Nothing => Nothing
            _ => Nothing
        Nothing => Nothing

    go : List RegionNode -> Maybe AccumOp -> List AccumArm -> Maybe (AccumOp, List AccumArm)
    go [] Nothing _ = Nothing
    go [] (Just k) acc = if isNil acc then Nothing else Just (k, reverse acc)
    go (rn :: rest) mKind acc =
      case checkOne rn of
        Nothing => go rest mKind acc
        Just (k, arm) =>
          case mKind of
            Nothing => go rest (Just k) (arm :: acc)
            Just k0 => if k0 == k then go rest (Just k0) (arm :: acc) else Nothing

||| Lower self-recursive associative/commutative integer or `TBig` functions
||| (e.g., `sumList`, `lenList`, `prodList`) into constant-stack accumulator loops.
public export
lowerAccumInFn : FnGraph -> Maybe FnGraph
lowerAccumInFn fg0 =
  let retOk = case fg0.retTy of TInt _ _ => True; TBig => True; _ => False
  in if not retOk || isNil fg0.nodes || isNil fg0.regions || hasLoopBlockingOps fg0 then Nothing
     else
       let uses = countNodeUses fg0
       in case findAccumArms fg0 uses of
            Nothing => Nothing
            Just (aop, arms) =>
              let big = isBigAccum aop
                  idConst = accumIdentityConst aop fg0.retTy
                  (lp, fg1) = wrapFnBodyInStateLoop fg0.retTy (if big then Owned else Borrow)
                                OpConst (ArgConst idConst) False fg0
                  (fg2, removed) = foldl (rewriteAccumArm big lp) (fg1, []) arms
                  fg3 = rewriteStateLoopExits lp
                          (\rid => any (\a => a.rgnId == rid) arms)
                          (\rid, val, fromCall => finishAccumExit aop big lp rid val fromCall)
                          fg2
              in Just (compactRemovedNodes removed fg3)
  where
    rewriteAccumArm : Bool -> StateLoopInfo -> (FnGraph, List UOpId) -> AccumArm -> (FnGraph, List UOpId)
    rewriteAccumArm big lp (fg, rem) arm =
      let callArgs = case lookupNode arm.callId fg.nodes of
                       Just cn => cn.src
                       Nothing => []
          fg1 = case lookupNode arm.combId fg.nodes of
                  Just cNd => updateNodeT ({ src := [lp.loopStateId, arm.stepId] } cNd) fg
                  Nothing  => fg
          fg2 = if not big then fg1
                else case arm.dropCallId of
                  Just dId =>
                    case lookupNode dId fg1.nodes of
                      Just dNd => updateNodeT ({ src := [lp.loopStateId] } dNd) fg1
                      Nothing  => fg1
                  Nothing =>
                    let (dropAcc, f0) = appendFreshNode OpDrop 0 TUnit arm.rgnId [lp.loopStateId] (ArgDrop DropFull) fg1
                    in case lookupRegion arm.rgnId f0.regions of
                         Nothing  => f0
                         Just arn =>
                           let stmts1 = case findStmtIdx arn arm.combId of
                                          Just cPos => insertAfterIdx cPos dropAcc arn.stmts
                                          Nothing   => arn.stmts ++ [dropAcc]
                           in updateRegionT ({ stmts := stmts1 } arn) f0
          fg3 = case lookupRegion arm.rgnId fg2.regions of
                  Nothing  => fg2
                  Just arn =>
                    let stmts1 = case findStmtIdx arn arm.callId of
                                   Just pos => removeAtIdx pos arn.stmts
                                   Nothing  => arn.stmts
                        arn' = { stmts := stmts1 } arn
                    in rewriteTermToJump arn.term arm.combId callArgs lp.loopR (updateRegionT arn' fg2)
      in (fg3, arm.callId :: rem)

    finishAccumExit : AccumOp -> Bool -> StateLoopInfo -> RegionId -> UOpId -> Bool -> FnGraph -> (UOpId, FnGraph)
    finishAccumExit aop big lp rid val fromCall fg =
      let (finalId, fg1) = emitAccumCombine aop fg.retTy rid lp.loopStateId val fg
      in if not big then (finalId, fg1)
         else
           let (dropAcc, fg2) = appendFreshNode OpDrop 0 TUnit rid [lp.loopStateId] (ArgDrop DropFull) fg1
               needDropVal = fromCall || case lookupNode val fg2.nodes of
                                           Just vn => vn.op /= OpConst
                                           Nothing => False
               (extraDrops, fg3) =
                 if needDropVal
                   then let (dv, f') = appendFreshNode OpDrop 0 TUnit rid [val] (ArgDrop DropFull) fg2
                        in ([dv], f')
                   else ([], fg2)
               fg4 = case lookupRegion rid fg3.regions of
                       Just rn => updateRegionT ({ stmts := rn.stmts ++ (finalId :: dropAcc :: extraDrops) } rn) fg3
                       Nothing => fg3
           in (finalId, fg4)

-- 4. Top-level Tail pass orchestration

public export
runTailPassWithStats : UIRModule -> LayoutTable -> (UIRModule, TailStats)
runTailPassWithStats mod0 layouts =
  let (mod1, marked) = runTailCallMarking mod0
      multiScc = computeMultiFnSccNames mod1
      (fns', selfCnt, trmcCnt, accCnt) = go mod1 multiScc mod1.fns
  in ({ fns := fns' } mod1, MkTailStats marked selfCnt trmcCnt accCnt)
  where
    stepOne : UIRModule -> List String -> FnGraph -> (FnGraph, Nat, Nat, Nat)
    stepOne m multiScc fg =
      if elem fg.fnName multiScc
        then (fg, 0, 0, 0)
        else case lowerTrmcInFn m layouts fg of
          Just fgT => (fgT, 0, 1, 0)
          Nothing  => case lowerAccumInFn fg of
            Just fgA => (fgA, 0, 0, 1)
            Nothing  => case lowerSelfTailLoopInFn fg of
              Just fgS => (fgS, 1, 0, 0)
              Nothing  => (fg, 0, 0, 0)

    go : UIRModule -> List String -> List FnGraph -> (List FnGraph, Nat, Nat, Nat)
    go _ _ [] = ([], 0, 0, 0)
    go m multiScc (fg :: rest) =
      let (fg1, ds, dt, da) = stepOne m multiScc fg
          (rs1, s1, t1, a1) = go m multiScc rest
      in (fg1 :: rs1, ds + s1, dt + t1, da + a1)

public export
runTailPass : UIRModule -> LayoutTable -> UIRModule
runTailPass mod layouts = Builtin.fst (runTailPassWithStats mod layouts)
