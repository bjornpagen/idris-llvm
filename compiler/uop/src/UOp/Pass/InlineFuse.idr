-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Sealed constructor-opening witnesses, tail-fold analysis, and direct worker
||| lowering for closed monomorphic calls and single-use producer-to-fold pipelines.
module UOp.Pass.InlineFuse

import Control.WellFounded
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Dce
import UOp.Pass.InlineClone
import UOp.Pass.InlineFold
import UOp.Pass.InlineGraph
import UOp.Pass.OptNotes
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

UMap : Type -> Type
UMap = SM.SortedMap UOpId
dceFn : FnGraph -> FnGraph
dceFn fg = Builtin.fst (dceAndCompactFn noCallPermissions fg)
pureStepInstr : Instruction -> Bool
pureStepInstr (InstCon _ _ FreshCell) = True
pureStepInstr (InstAlu op) = not (aluRequiresNonZero op)
pureStepInstr (InstCast op) = not (castNeedsFinite op)
pureStepInstr (InstExtCall (BuiltinCall bs)) =
  let sym = builtinExtSym bs in canEliminate sym.effects && not (extSymInvalidatesHeapReads sym)
pureStepInstr ins = elem (instructionOp ins) [OpConst, OpField, OpTag, OpWhere, OpSwitch, OpJump, OpReturn]
fieldAllowed : TypeEnv -> OwnershipMode -> Ty -> Bool
fieldAllowed _ Owned t = not (isStrictlyLinearTy t)
fieldAllowed env Borrow t = isUnboxedScalar t && isSendTy env t
fieldAllowed _ Unique _ = False
zipExactFst : (ts : List Ty) -> List UOpId -> Maybe (fs : List (Ty, UOpId) ** map Builtin.fst fs = ts)
zipExactFst [] [] = Just ([] ** Refl)
zipExactFst (t :: ts) (u :: us) = map (\(fs ** eq) => ((t, u) :: fs ** cong (t ::) eq)) (zipExactFst ts us)
zipExactFst _ _ = Nothing

||| Sealed constructor payload verified against schema, mode, sum ID, and node.
export
data CheckedPayload : (0 rows : ConstructorRows) -> (0 env : TypeEnv) ->
                      (0 mode : OwnershipMode) -> (0 sid : Nat) -> (0 nd : UOpNode) -> Type where
  MkPayload : (ctorId : Nat) -> (fields : List (Ty, UOpId)) ->
              (0 ctorOk : fieldsAt rows sid ctorId = Just (map Builtin.fst fields)) -> CheckedPayload rows env mode sid nd

export checkPayload : (rows : ConstructorRows) -> (env : TypeEnv) -> (mode : OwnershipMode) ->
                      (sid : Nat) -> (n : UOpNode) -> Nat -> Either (Maybe OptDeclineReason) (CheckedPayload rows env mode sid n)
checkPayload rows env mode sid n uses = case matchConOrAtom n of
  Just (s, c) => if isStaticCell n || s /= sid || n.ty /= TSum sid then Left Nothing else checkRow c
  Nothing => Left Nothing
  where
    checkRow : (c : Nat) -> Either (Maybe OptDeclineReason) (CheckedPayload rows env mode sid n)
    checkRow c with (fieldsAt rows sid c) proof rowEq
      _ | Just ts = case zipExactFst ts n.src of
        Just (fs ** fstEq) => if not (uses == 1 || null ts) then Left (Just DeclClosMultiUseVal)
          else if not (all (fieldAllowed env mode) ts) then Left (Just DeclClosFieldNotAllowed)
          else Right (MkPayload c fs (rewrite fstEq in rowEq))
        Nothing => Left Nothing
      _ | Nothing = Left Nothing
payloadVals : CheckedPayload rows env mode sid nd -> List UOpId
payloadVals (MkPayload _ fs _) = map Builtin.snd fs
export payloadParts : CheckedPayload rows env mode sid nd -> (Nat, List UOpId)
payloadParts (MkPayload c fs _) = (c, map Builtin.snd fs)

||| Sealed formal-to-actual binding. Opening checks sum family and non-Unique mode.
export
data ParamArg : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> Type where
  PassArg : (formal : BlockArg) -> UOpId -> ParamArg rows env
  OpenArg : (formal : BlockArg) -> (sid : Nat) -> {0 nd : UOpNode} -> CheckedPayload rows env formal.argMode sid nd ->
            (0 sumOk : formal.argTy = TSum sid) -> (0 notUniq : Not (formal.argMode = Unique)) -> ParamArg rows env

ownedNotUnique : Owned = Unique -> Void
ownedNotUnique Refl impossible
notUnique : (m : OwnershipMode) -> Maybe (Not (m = Unique))
notUnique Owned = Just ownedNotUnique
notUnique Borrow = Just (\case Refl impossible)
notUnique Unique = Nothing
export passArg : BlockArg -> UOpId -> ParamArg rows env
passArg = PassArg
export openArg : (a : BlockArg) -> (sid : Nat) -> {0 nd : UOpNode} ->
                 CheckedPayload rows env a.argMode sid nd -> Maybe (ParamArg rows env)
openArg a s p = case (decEqTy a.argTy (TSum s), notUnique a.argMode) of
  (Yes eq, Just nu) => Just (OpenArg a s p eq nu)
  _ => Nothing
argFormal : ParamArg rows env -> BlockArg
argFormal (PassArg a _) = a
argFormal (OpenArg a _ _ _ _) = a
export argShape : ParamArg rows env -> Maybe (Nat, Nat)
argShape (PassArg _ _) = Nothing
argShape (OpenArg _ sid (MkPayload c _ _) _ _) = Just (sid, c)
export actuals : List (ParamArg rows env) -> List UOpId
actuals [] = []
actuals (PassArg _ u :: ps) = u :: actuals ps
actuals (OpenArg _ _ pay _ _ :: ps) = payloadVals pay ++ actuals ps
fieldSpec : OwnershipMode -> (Ty, UOpId) -> (Ty, OwnershipMode)
fieldSpec m (t, _) = (t, m)
workerSpecs : List (ParamArg rows env) -> List (Ty, OwnershipMode)
workerSpecs [] = []
workerSpecs (PassArg a _ :: ps) = argSpec a :: workerSpecs ps
workerSpecs (OpenArg a _ (MkPayload _ fs _) _ _ :: ps) = map (fieldSpec a.argMode) fs ++ workerSpecs ps
carryOk : ParamArg rows env -> Bool
carryOk p = let a = argFormal p in a.argMode == Owned && not (isStrictlyLinearTy a.argTy)

public export
record Worker where
  constructor AtWorker
  index : Nat
  name  : String

||| Sealed partition of consumer formals around one owned `TSum sid` slot.
export
data CallSplit : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> (sid : Nat) -> Type where
  SplitAt : List (ParamArg rows env) -> UOpId -> (slotTy : Ty) -> (0 eqTy : slotTy = TSum sid) ->
            List (ParamArg rows env) -> CallSplit rows env sid

export splitOn : {0 p : Nat -> Type} -> UOpId -> List (BlockArg, Maybe (sid : Nat ** p sid)) ->
                 List (ParamArg rows env) -> Maybe (sid : Nat ** (p sid, CallSplit rows env sid))
splitOn target = go []
  where
    go : List (ParamArg rows env) -> List (BlockArg, Maybe (sid : Nat ** p sid)) ->
         List (ParamArg rows env) -> Maybe (sid : Nat ** (p sid, CallSplit rows env sid))
    go rev ((_, Just (sid ** k)) :: ss) (q@(PassArg (MkBlockArg aid aty Owned) u) :: ps) =
      if u == target then case decEqTy aty (TSum sid) of
        Yes eq => if all carryOk ps then Just (sid ** (k, SplitAt (reverse rev) aid aty eq ps)) else Nothing
        No _ => Nothing
      else if carryOk q then go (q :: rev) ss ps else Nothing
    go rev (_ :: ss) (q :: ps) = if carryOk q then go (q :: rev) ss ps else Nothing
    go _ _ _ = Nothing
export splitMeta : CallSplit rows env sid -> (Nat, List (Maybe (Nat, Nat)), List UOpId)
splitMeta (SplitAt bs _ _ _ as) = (length bs, map argShape (bs ++ as), actuals (bs ++ as))
plugList : {sid : Nat} -> CallSplit rows env sid -> {0 nd : UOpNode} ->
           CheckedPayload rows env Owned sid nd -> List (ParamArg rows env)
plugList {sid} (SplitAt bs slotId slotTy eqTy as) pay =
  bs ++ OpenArg (MkBlockArg slotId slotTy Owned) sid pay eqTy ownedNotUnique :: as

-- Erased arity alignment: every routed exit matches its specialized worker ABI.
0 lengthMapEq : (f : a -> b) -> (xs : List a) -> length (map f xs) = length xs
lengthMapEq _ [] = Refl
lengthMapEq f (_ :: xs) = cong S (lengthMapEq f xs)
0 lengthApp : (xs, ys : List a) -> length (xs ++ ys) = length xs + length ys
lengthApp [] _ = Refl
lengthApp (_ :: xs) ys = cong S (lengthApp xs ys)
0 workerSpecsApp : (xs, ys : List (ParamArg rows env)) -> workerSpecs (xs ++ ys) = workerSpecs xs ++ workerSpecs ys
workerSpecsApp [] _ = Refl
workerSpecsApp (PassArg a _ :: xs) ys = cong (argSpec a ::) (workerSpecsApp xs ys)
workerSpecsApp (OpenArg a _ (MkPayload _ fs _) _ _ :: xs) ys =
  rewrite workerSpecsApp xs ys in appendAssociative (map (fieldSpec a.argMode) fs) (workerSpecs xs) (workerSpecs ys)
0 exitMatchesWorker : {sid : Nat} -> (bs, as : List (ParamArg rows env)) -> (slotId : UOpId) -> (slotTy : Ty) ->
                      (0 eqTy : slotTy = TSum sid) -> (pay : CheckedPayload rows env Owned sid nd) -> (bIds, aIds : List UOpId) ->
                      length bIds = length (workerSpecs bs) -> length aIds = length (workerSpecs as) ->
                      length (bIds ++ payloadVals pay ++ aIds) = length (workerSpecs (plugList (SplitAt bs slotId slotTy eqTy as) pay))
exitMatchesWorker {sid} bs as slotId slotTy eqTy pay bIds aIds bEq aEq =
  rewrite workerSpecsApp bs (OpenArg (MkBlockArg slotId slotTy Owned) sid pay eqTy ownedNotUnique :: as) in
  case pay of
    MkPayload _ fs _ =>
      rewrite lengthApp bIds (map Builtin.snd fs ++ aIds) in rewrite lengthApp (map Builtin.snd fs) aIds in
      rewrite lengthApp (workerSpecs bs) (map (fieldSpec Owned) fs ++ workerSpecs as) in
      rewrite lengthApp (map (fieldSpec Owned) fs) (workerSpecs as) in
      rewrite bEq in rewrite aEq in rewrite lengthMapEq Builtin.snd fs in rewrite lengthMapEq (fieldSpec Owned) fs in Refl

bindFormals : UOpId -> List BlockArg -> List (ParamArg rows env) -> Maybe (List BlockArg, List (UOpId, Nat, Nat, List UOpId))
bindFormals _ [] [] = Just ([], [])
bindFormals fresh (ra :: ras) (p :: rest) =
  let fa = argFormal p in if fa.argId /= ra.argId || argSpec fa /= argSpec ra then Nothing else case p of
    PassArg a _ => map (\(fs, os) => (a :: fs, os)) (bindFormals fresh ras rest)
    OpenArg a sid (MkPayload cid pfs _) _ _ =>
      let fs = freshArgs fresh (map (fieldSpec a.argMode) pfs)
      in map (\(mfs, mos) => (fs ++ mfs, (a.argId, sid, cid, map argId fs) :: mos)) (bindFormals (fresh + length fs) ras rest)
bindFormals _ _ _ = Nothing

||| Specialize a consumer directly from checked argument choices.
export specializeST : Worker -> FnGraph -> List (ParamArg rows env) -> Bool -> ST s (Maybe FnGraph)
specializeST w f args retargetSelf = do
  Just (formals, opened) <- pure (fastRootRegion f >>= (\r => bindFormals (definitionCapacity f) r.args args)) | Nothing => pure Nothing
  let om = SM.fromList (map (\o@(u, _, _, _) => (u, o)) opened)
      (sub, tags) = foldl (\st@(sb, tg), n => case (n.instr, n.src) of
        (InstTag, [p]) => (sb, maybe tg (\(_, _, c, _) => SM.insert n.nodeId c tg) (SM.lookup p om))
        (InstField s c fi, [p]) => maybe st (\fv => (SM.insert n.nodeId fv sb, tg))
          (SM.lookup p om >>= (\(_, os, oc, fs) => if os == s && oc == c then nthList fi fs else Nothing))
        _ => st) (the (UMap UOpId, UMap Nat) (SM.empty, SM.empty)) f.nodes
      nodes1 = mapMaybe (\n => case SM.lookup n.nodeId tags of
        Just c => Just (knownTag n c)
        Nothing => if isJust (SM.lookup n.nodeId sub) then Nothing
          else let n1 = withNodeSrc n (remapSrc (\u => fromMaybe u (SM.lookup u sub)) n.src)
               in Just $ if retargetSelf && maybe False ((== f.fnName) . (.callee)) (directCall n1)
                    then retargetCall n1 w.name (concatMap (\u => maybe [u] (\(_, _, _, fs) => fs) (SM.lookup u om)) n1.src) else n1) f.nodes
      rgns1 = map (\r =>
        let r1 = retainBindings r (filter (\u => isNothing (SM.lookup u sub) && isNothing (SM.lookup u tags)) r.stmts)
        in if r1.rgnId == f.root then { args := formals } r1 else r1) f.regions
  (g2, _) <- foldConstSwitchesST (MkFnGraph w.name f.retTy f.root nodes1 rgns1)
  pure . Just . dceFn $ case (filter (\(u, _, _, _) => any (\n => elem u n.src) g2.nodes) opened, fastRootRegion g2) of
    (need@(_ :: _), Just r0) =>
      let built = map (\(u, s, c, fs) => if null fs
            then ((mkPureNode u (TSum s) g2.root [] (InstConst (CAtom s c))).node, Nothing)
            else ((mkStmtNode u (TSum s) g2.root fs (InstCon s c FreshCell)).node, Just u)) need
      in { nodes := map Builtin.fst built ++ g2.nodes
         , regions := replaceRegion (insertBindings r0 (mapMaybe Builtin.snd built ++ r0.stmts)) g2.regions } g2
    _ => g2

-- Fuel-free well-founded `InstField` descent and private progress/order witnesses.
takeNode : UOpId -> (xs : List UOpNode) -> Maybe (UOpNode, Subset (List UOpNode) (\ys => LT (length ys) (length xs)))
takeNode _ [] = Nothing
takeNode u (n :: ns) = if n.nodeId == u then Just (n, Element ns reflexive)
  else map (\(hit, Element rest lt) => (hit, Element (n :: rest) (LTESucc lt))) (takeNode u ns)
fieldDescends : List UOpNode -> UOpId -> UOpId -> Bool
fieldDescends ns tgt = go ns (sizeAccessible ns)
  where
    go : (rem : List UOpNode) -> (0 _ : SizeAccessible rem) -> UOpId -> Bool
    go rem (Access rec) cur = case takeNode cur rem of
      Just (nd, Element rest lt) => case (nd.instr, nd.src) of
        (InstField _ _ _, [p]) => p == tgt || go rest (rec rest lt) p
        _ => False
      Nothing => False

data ProducerCert : (0 f : FnGraph) -> (0 isPure : Bool) -> Type where
  DescendsOnly : ProducerCert f False
  PureTotal    : ProducerCert f True
data StepPure : (0 cnm : String) -> (0 ns : List UOpNode) -> Type where
  MkStepPure : StepPure cnm ns
data OrderLaw : (0 prod : FnGraph) -> (0 cnm : String) -> (0 ns : List UOpNode) -> Type where
  ByPureProducer : ProducerCert prod True -> OrderLaw prod cnm ns
  ByPureStep     : ProducerCert prod p -> StepPure cnm ns -> OrderLaw prod cnm ns
orderLaw : ProducerCert prod p -> Maybe (StepPure cnm ns) -> Maybe (OrderLaw prod cnm ns)
orderLaw PureTotal _ = Just (ByPureProducer PureTotal)
orderLaw cert (Just sp) = Just (ByPureStep cert sp)
orderLaw _ _ = Nothing
checkProducerCert : (f : FnGraph) -> RegionNode -> Maybe (p : Bool ** ProducerCert f p)
checkProducerCert f root =
  let isSelf = \n => maybe False ((== f.fnName) . (.callee)) (directCall n)
      selfs = filter isSelf f.nodes
      okArg : (Nat, BlockArg) -> Bool
      okArg (k, MkBlockArg aid (TSum _) _) = all (\sc => maybe False (fieldDescends f.nodes aid) (nthList k sc.src)) selfs
      okArg _ = False
  in if acyclicTransfers f && not (null selfs) && any okArg (zip [0 .. length root.args] root.args)
       then Just $ if all (\n => isSelf n || pureStepInstr n.instr) f.nodes then (True ** PureTotal) else (False ** DescendsOnly)
       else Nothing

||| Sealed recursive fold arm for one constructor of `TSum sid` in `cnm`.
export
data StepArm : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 cnm : String) -> Type where
  MkStepArm : (ctorId, recField : Nat) -> RegionId -> (plan : PeelPlan) -> Maybe (StepPure cnm plan.armNodes) -> StepArm rows sid cnm
stepArmNodes : StepArm rows sid cnm -> List UOpNode
stepArmNodes (MkStepArm _ _ _ pl _) = pl.armNodes

||| Recognize a closed monomorphic tail-fold over one owned sum parameter `x`.
export foldSlotST : (rows : ConstructorRows) -> TypeEnv -> (f : FnGraph) -> RegionNode -> List UOpNode ->
                    ST s (Maybe (Nat, (sid : Nat ** SM.SortedMap Nat (StepArm rows sid f.fnName))))
foldSlotST rows env f root allSelfs = do
  Just (slotIdx, x, sid, arms, defR, ctors) <- pure rootSwitch | Nothing => pure Nothing
  Just built <- mapStrictST (classifyArm sid x slotIdx arms defR) (zip [0 .. length ctors] ctors) | Nothing => pure Nothing
  let stepArms = mapMaybe id built
  pure (if null stepArms then Nothing else Just (slotIdx, (sid ** SM.fromList stepArms)))
  where
    rootSwitch : Maybe (Nat, UOpId, Nat, List (Integer, RegionId), RegionId, List (List Ty))
    rootSwitch = do
      [tagId] <- pure root.stmts | _ => Nothing
      (tagN, swN) <- (,) <$> lookupNode tagId f.nodes <*> lookupNode root.term f.nodes
      (InstTag, [x], InstSwitch arms defR, [sc]) <- pure (tagN.instr, tagN.src, swN.instr, swN.src) | _ => Nothing
      (slotIdx, MkBlockArg _ (TSum sid) Owned) <- parameterAt root x | _ => Nothing
      sm <- lookupSum sid env.sums
      if null root.decls && acyclicTransfers f && sc == tagId && count (\n => elem tagId n.src) f.nodes == 1 &&
         all (\a => a.argMode == Owned && not (isStrictlyLinearTy a.argTy)) root.args &&
         all (\r => elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) f.regions &&
         all (\n => n.home /= f.root || n.nodeId == tagId || not (elem x n.src)) f.nodes
        then Just (slotIdx, x, sid, arms, defR, sm.ctors) else Nothing
    classifyArm : (sid : Nat) -> UOpId -> Nat -> List (Integer, RegionId) -> RegionId ->
                  (Nat, List Ty) -> ST s (Maybe (Maybe (Nat, StepArm rows sid f.fnName)))
    classifyArm sid x slotIdx arms defR (cid, ctorTys) = do
      let armR = dispatch (cast cid) arms defR
      True <- pure (armR /= f.root && maybe False (null . (.args)) (lookupRegion armR f.regions)) | False => pure Nothing
      let selfs = filter (\sc => elem sc.home (collectSubtreeRegions False f armR)) allSelfs
      ifST (null selfs) (pure (Just Nothing)) $ do
        Just plan <- canPeelArmST f armR x sid cid (Just (take (length ctorTys) [0 .. length ctorTys])) False True | Nothing => pure Nothing
        let fMap = SM.fromList plan.substitutions
        Just (rf :: moreRf) <- pure (traverse (\sc => nthList slotIdx sc.src >>= (\u => SM.lookup u fMap)) selfs) | _ => pure Nothing
        let okNode = \n => case n.instr of
              InstReturn => False
              InstTailCall nm => nm == f.fnName && length n.src == length root.args &&
                all (\(k, u) => k == slotIdx || SM.lookup u fMap /= Just rf) (zip [0 .. length n.src] n.src)
              _ => not (any (\u => SM.lookup u fMap == Just rf) n.src)
            mPure = if all (\n => n.instr == InstTailCall f.fnName || pureStepInstr n.instr) plan.armNodes then Just MkStepPure else Nothing
        pure (if all (== rf) moreRf && nthList rf ctorTys == Just (TSum sid) && isJust (fieldsAt rows sid cid) && all okNode plan.armNodes
                then Just (Just (cid, MkStepArm cid rf armR plan mPure)) else Nothing)

data RoutedExit : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> (0 sid : Nat) ->
                  (0 prod : FnGraph) -> (0 cnm : String) -> Type where
  ToWorker : UOpNode -> {0 nd : UOpNode} -> CheckedPayload rows env Owned sid nd -> Worker -> RoutedExit rows env sid prod cnm
  ToSelf   : UOpNode -> List UOpId -> ProducerCert prod p -> RoutedExit rows env sid prod cnm
  ToStep   : UOpNode -> UOpId -> List UOpId -> UOpId -> {0 nd : UOpNode} -> CheckedPayload rows env Owned sid nd ->
             (arm : StepArm rows sid cnm) -> OrderLaw prod cnm (stepArmNodes arm) -> RoutedExit rows env sid prod cnm
dropSlot : List a -> List UOpId -> List UOpId
dropSlot [] (_ :: rest) = rest
dropSlot (_ :: bs) (x :: xs) = x :: dropSlot bs xs
dropSlot _ xs = xs

||| Classify every producer exit under `ProducerCert` + `OrderLaw` before
||| materializing any worker, then lower directly via `InlineClone.spliceAt`.
export fuseExitsST : {0 rows : ConstructorRows} -> {0 env : TypeEnv} -> {sid : Nat} ->
                     (prod : FnGraph) -> (consumer : FnGraph) -> Nat ->
                     Maybe (SM.SortedMap Nat (StepArm rows sid consumer.fnName)) -> CallSplit rows env sid ->
                     ((n : UOpNode) -> Nat -> ST s (Maybe (CheckedPayload rows env Owned sid n))) ->
                     (UOpNode -> Maybe UOpNode) -> (List (ParamArg rows env) -> Bool -> ST s (Maybe Worker)) ->
                     ((Worker -> ST s (Maybe FnGraph)) -> ST s (Maybe (Worker, FnGraph))) -> ST s (Maybe (Worker, FnGraph))
fuseExitsST {sid} prod consumer maxExits mArms sp@(SplitAt bs _ _ _ as) openPay tailBox needWorker regWorker = do
  Just pRoot <- pure (fastRootRegion prod) | Nothing => pure Nothing
  let ends = filter (\n => n.op == OpReturn || n.op == OpTailCall) prod.nodes
      nMap = SM.fromList (map (\n => (n.nodeId, n)) prod.nodes)
      uMap = foldl (\m, nd => foldl (\m', u => SM.insert u (S (fromMaybe 0 (SM.lookup u m'))) m') m nd.src) (the (UMap Nat) SM.empty) prod.nodes
  True <- pure (prod.retTy == TSum sid && length ends >= 2 && length ends <= maxExits &&
                all (\a => not (isStrictlyLinearTy a.argTy) && (isNothing mArms || a.argMode /= Unique)) pRoot.args &&
                all (\r => elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) prod.regions) | False => pure Nothing
  Just pending <- mapStrictST (classify pRoot nMap uMap (if isJust mArms then checkProducerCert prod pRoot else Nothing)) ends
    | Nothing => pure Nothing
  Just exits <- mapStrictST (\case
    Right r => pure (Just r)
    Left (t, (_ ** pay)) => map (map (ToWorker t pay)) (needWorker (plugList sp pay) (isNothing mArms))) pending | Nothing => pure Nothing
  regWorker (\w => lower w pRoot exits)
  where
    classify : RegionNode -> UMap UOpNode -> UMap Nat -> Maybe (p : Bool ** ProducerCert prod p) -> UOpNode ->
               ST s (Maybe (Either (UOpNode, (nd : UOpNode ** CheckedPayload rows env Owned sid nd)) (RoutedExit rows env sid prod consumer.fnName)))
    classify pRoot nMap uMap mCert ret = case (ret.instr, ret.src) of
      (InstTailCall nm, args) =>
        if isJust mArms && nm == prod.fnName
          then pure (mCert >>= \(_ ** cert) => if length args == length pRoot.args then Just (Right (ToSelf ret args cert)) else Nothing)
          else maybe (pure Nothing) (\box => map (map (\pay => Left (ret, (box ** pay)))) (openPay box 1)) (tailBox ret)
      (InstReturn, [v]) => do
        Just n <- pure (SM.lookup v nMap) | Nothing => pure Nothing
        Just pay <- openPay n (fromMaybe 0 (SM.lookup v uMap)) | Nothing => pure Nothing
        let vals = payloadVals pay
            recHits = mapMaybe (\(i, u) => SM.lookup u nMap >>= (\nd => if nd.instr == InstCall prod.fnName then Just (i, nd) else Nothing))
                               (zip [0 .. length vals] vals)
        case (mArms, recHits) of
          (Just arms, [(recIdx, rc)]) => pure $ do
            (_ ** cert) <- mCert
            MkStepArm acid arf armR pl mStep <- SM.lookup (fst (payloadParts pay)) arms
            InstCon s c FreshCell <- pure n.instr | _ => Nothing
            homeR <- lookupRegion n.home prod.regions
            (_, _ :: tailStmts) <- pure (break (== rc.nodeId) homeR.stmts) | _ => Nothing
            let soleSelf = count (\u => map (.instr) (SM.lookup u nMap) == Just (InstCall prod.fnName)) homeR.stmts == 1
                postPure = elem n.nodeId tailStmts && all (\u => u == n.nodeId || maybe False (pureStepInstr . (.instr)) (SM.lookup u nMap)) tailStmts
            if s == sid && c == acid && arf == recIdx && fromMaybe 0 (SM.lookup rc.nodeId uMap) == 1 &&
               n.home == ret.home && rc.home == n.home && length rc.src == length pRoot.args && soleSelf && postPure
              then map (Right . ToStep ret rc.nodeId rc.src n.nodeId pay (MkStepArm acid arf armR pl mStep)) (orderLaw cert mStep) else Nothing
          (Just _, _ :: _ :: _) => pure Nothing
          _ => pure (Just (Left (ret, (n ** pay))))
      _ => pure Nothing
    lower : Worker -> RegionNode -> List (RoutedExit rows env sid prod consumer.fnName) -> ST s (Maybe FnGraph)
    lower w pRoot exits = do
      let bArgs = freshArgs (definitionCapacity prod) (workerSpecs bs)
          aArgs = freshArgs (definitionCapacity prod + length bArgs) (workerSpecs as)
          (bIds, aIds) = (map argId bArgs, map argId aArgs)
          put = \ed, tm, dst, argv => SM.insert tm.nodeId (mkTermNode tm.nodeId tm.home argv (InstTailCall dst)).node ed
          (edits, recMap, drops) = foldl (\(ed, rm, dp), ex => case ex of
            ToWorker tm pay tgt => (put ed tm tgt.name (bIds ++ payloadVals pay ++ aIds), rm, dp)
            ToSelf tm ra _ => (put ed tm w.name (ra ++ bIds ++ aIds), rm, dp)
            ToStep tm rc ra c _ _ _ => (put ed tm consumer.fnName (bIds ++ [c] ++ aIds), SM.insert rc ra rm, SM.insert rc () (SM.insert c () dp)))
            (the (UMap UOpNode, UMap (List UOpId), UMap ()) (SM.empty, SM.empty, SM.empty)) exits
          g0 = MkFnGraph w.name consumer.retTy prod.root (map (\n => fromMaybe n (SM.lookup n.nodeId edits)) prod.nodes)
                 (replaceRegion ({ args $= (++ (bArgs ++ aArgs)) } pRoot) prod.regions)
      ifST (null recMap) (pure (Just (dceFn g0))) $ do
        True <- pure (length bIds == length bs && length aIds == length as) | False => pure Nothing
        ix <- indexBody g0
        Just _ <- mapStrictST (\case
          ToStep tm _ _ _ pay (MkStepArm _ _ armR pl _) _ => do
            Just subs <- pure (traverse (\(nid, fi) => map (nid,) (nthList fi (payloadVals pay))) pl.substitutions) | Nothing => pure Nothing
            Just site <- indexedNode ix tm.nodeId | Nothing => pure Nothing
            Just edit <- spliceAt ix consumer site armR (Just (MkPeelPlan subs pl.armNodes pl.armRegions)) | Nothing => pure Nothing
            publish ix edit >> pure (Just ())
          _ => pure (Just ())) exits | Nothing => pure Nothing
        g1 <- readBody ix g0
        let fixN = \nd => if isJust (SM.lookup nd.nodeId drops) then Just Nothing
              else if nd.instr == InstTailCall consumer.fnName
                then map (\ra => Just (mkTermNode nd.nodeId nd.home (ra ++ dropSlot bs nd.src) (InstTailCall w.name)).node)
                         (nthList (length bs) nd.src >>= (\rc => SM.lookup rc recMap))
                else Just (Just nd)
        Just ns <- pure (map (mapMaybe id) (traverse fixN g1.nodes)) | Nothing => pure Nothing
        pure (Just (dceFn ({ nodes := ns, regions := map (\r => retainBindings r (filter (\u => isNothing (SM.lookup u drops)) r.stmts)) g1.regions } g1)))
