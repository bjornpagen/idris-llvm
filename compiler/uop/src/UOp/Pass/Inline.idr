-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural inlining and arm peeling over the selected constructor
||| workers. Function names and signatures are fixed throughout this stage.
module UOp.Pass.Inline

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Dce
import UOp.Pass
import UOp.Pass.Demand
import UOp.Pass.InlineClone
import public UOp.Pass.InlineUtil
import public UOp.Pass.InlineGraph
import public UOp.Pass.InlineScore
import UOp.Pass.InlineFold
import UOp.Pass.InlineMemo
import public UOp.Pass.InlineCaf
import public UOp.Pass.InlineEnv
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.ProfileHints
import UOp.Pass.Rewrite
import UOp.Pass.RewritePure
import UOp.Pass.Sweep
import UOp.Rust
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
data InlineFailure = DemandFailure VerifyError | PlanFailure VerifyError | InlineFailureAtLink VerifyError

public export
Show InlineFailure where
  show (DemandFailure e) = "cannot plan constructor demand: " ++ show e
  show (PlanFailure e) = "verify failed at constructor-plan(PostDefunc): " ++ show e
  show (InlineFailureAtLink e) = "verify failed at inline(PostDefunc): " ++ show e

UMap : Type -> Type
UMap = SM.SortedMap UOpId
isSelfCall : FnId -> UOpNode -> Bool
isSelfCall nm n = maybe False ((== nm) . (.callee)) (directCall n)
decMaybe : Dec a -> Maybe a
decMaybe (Yes x) = Just x
decMaybe (No _) = Nothing
eqJust : ((x, y : a) -> Dec (x = y)) -> (m : Maybe a) -> (v : a) -> Maybe (m = Just v)
eqJust d (Just x) v with (d x v)
  eqJust d (Just x) x | Yes Refl = Just Refl
  eqJust d (Just x) v | No _     = Nothing
eqJust _ Nothing  _ = Nothing
andDec : BoolDec a -> BoolDec b -> BoolDec (a && b)
andDec (IsTrue Refl) y = y
andDec (IsFalse Refl) _ = IsFalse Refl
pureStepInstr : Instruction -> Bool
pureStepInstr (InstCon _ _ FreshCell) = True
pureStepInstr (InstAlu op) = not (aluRequiresNonZero op)
pureStepInstr (InstCast op) = not (castNeedsFinite op)
pureStepInstr (InstExtCall (BuiltinCall bs)) = let sym = builtinExtSym bs in canEliminate sym.effects && sym.mem == MemNone
pureStepInstr ins = elem (instructionOp ins) [OpConst, OpField, OpTag, OpWhere, OpSwitch, OpJump, OpReturn]

||| Non-Unique ownership modes and sealed constructor payloads.
data OpenMode : OwnershipMode -> Type where
  ModeOwned  : OpenMode Owned
  ModeBorrow : OpenMode Borrow
openMode : (m : OwnershipMode) -> Maybe (OpenMode m)
openMode Owned  = Just ModeOwned
openMode Borrow = Just ModeBorrow
openMode Unique = Nothing
fieldAllowed : TypeEnv -> {0 m : OwnershipMode} -> OpenMode m -> Ty -> Bool
fieldAllowed _ ModeOwned t = not (isStrictlyLinearTy t)
fieldAllowed env ModeBorrow t = isUnboxedScalar t && isSendTy env t
zipExactFst : (ts : List Ty) -> List UOpId -> Maybe (fs : List (Ty, UOpId) ** map Builtin.fst fs = ts)
zipExactFst [] [] = Just ([] ** Refl)
zipExactFst (t :: ts) (u :: us) = map (\(fs ** eq) => ((t, u) :: fs ** cong (t ::) eq)) (zipExactFst ts us)
zipExactFst _ _ = Nothing
0 FreshIf : List a -> UOpNode -> Nat -> Nat -> Type
FreshIf [] _ _ _ = Unit
FreshIf (_ :: _) nd sid cid = nd.instr = InstCon sid cid FreshCell
data CheckedPayload : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> (0 mode : OwnershipMode) -> (0 sid : Nat) -> (0 nd : UOpNode) -> Type where
  MkPayload : (ctorId : Nat) -> (fields : List (Ty, UOpId)) -> (0 _ : fieldsAt rows sid ctorId = Just (map Builtin.fst fields)) -> (0 _ : FreshIf fields nd sid ctorId) -> CheckedPayload rows env mode sid nd
payloadParts : CheckedPayload rows env mode sid nd -> (Nat, List UOpId)
payloadParts (MkPayload c fs _ _) = (c, map Builtin.snd fs)
checkFresh : (rows : ConstructorRows) -> (env : TypeEnv) -> {0 m : OwnershipMode} -> OpenMode m -> (sid, c : Nat) -> (n : UOpNode) -> Nat -> (0 _ : n.instr = InstCon sid c FreshCell) -> Either (Maybe OptDeclineReason) (CheckedPayload rows env m sid n)
checkFresh rows env om sid c n uses ok with (fieldsAt rows sid c) proof rEq
  _ | Just ts = case zipExactFst ts n.src of
    Just ([] ** fe) => Right (MkPayload c [] (replace {p = \u => fieldsAt rows sid c = Just u} (sym fe) rEq) ())
    Just ((x :: xs) ** fe) => if uses /= 1 then Left (Just DeclClosMultiUseVal) else if not (all (fieldAllowed env om) ts) then Left (Just DeclClosFieldNotAllowed)
      else Right (MkPayload c (x :: xs) (replace {p = \u => fieldsAt rows sid c = Just u} (sym fe) rEq) ok)
    Nothing => Left Nothing
  _ | Nothing = Left Nothing
checkPayload : (rows : ConstructorRows) -> (env : TypeEnv) -> {0 mode : OwnershipMode} -> OpenMode mode -> (sid : Nat) -> (n : UOpNode) -> Nat -> Either (Maybe OptDeclineReason) (CheckedPayload rows env mode sid n)
checkPayload rows env om sid n uses with (n.instr) proof insEq
  _ | InstConst (CAtom s c) = case decNat s sid of
    Yes Refl => maybe (Left Nothing) (\rOk => Right (MkPayload c [] rOk ())) (eqJust decEqTyList (fieldsAt rows sid c) [])
    No _ => Left Nothing
  _ | InstCon s c FreshCell = case decNat s sid of
    Yes Refl => checkFresh rows env om sid c n uses insEq
    No _ => Left Nothing
  _ | _ = Left Nothing

||| Sealed formal-to-actual binding. Opening forbids Unique mode by type.
data ParamArg : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> Type where
  PassArg : (formal : BlockArg) -> UOpId -> ParamArg rows env
  OpenArg : (formal : BlockArg) -> (sid : Nat) -> {0 nd : UOpNode} -> (0 _ : OpenMode formal.argMode) -> CheckedPayload rows env formal.argMode sid nd -> (0 _ : formal.argTy = TSum sid) -> ParamArg rows env
argFormal : ParamArg rows env -> BlockArg
argFormal (PassArg a _) = a
argFormal (OpenArg a _ _ _ _) = a
argShape : ParamArg rows env -> Maybe (Nat, Nat)
argShape (PassArg _ _) = Nothing
argShape (OpenArg _ sid _ (MkPayload c _ _ _) _) = Just (sid, c)
actuals : List (ParamArg rows env) -> List UOpId
actuals [] = []
actuals (PassArg _ u :: ps) = u :: actuals ps
actuals (OpenArg _ _ _ (MkPayload _ fs _ _) _ :: ps) = map Builtin.snd fs ++ actuals ps
fieldSpec : OwnershipMode -> (Ty, UOpId) -> (Ty, OwnershipMode)
fieldSpec m (t, _) = (t, m)
workerSpecs : List (ParamArg rows env) -> List (Ty, OwnershipMode)
workerSpecs [] = []
workerSpecs (PassArg a _ :: ps) = argSpec a :: workerSpecs ps
workerSpecs (OpenArg a _ _ (MkPayload _ fs _ _) _ :: ps) = map (fieldSpec a.argMode) fs ++ workerSpecs ps
carryOk : ParamArg rows env -> Bool
carryOk p = let a = argFormal p in a.argMode == Owned && not (isStrictlyLinearTy a.argTy)

record Worker where
  constructor AtWorker
  self : FnId
  name : String
bindFormals : Bound Definitions -> List BlockArg -> List (ParamArg rows env) -> Maybe (List BlockArg, List (UOpId, Nat, Nat, List UOpId))
bindFormals _ [] [] = Just ([], [])
bindFormals fresh (ra :: ras) (p :: rest) = let fa = argFormal p in if fa.argId /= ra.argId || argSpec fa /= argSpec ra then Nothing else case p of
  PassArg a _ => map (\(fs, os) => (a :: fs, os)) (bindFormals fresh ras rest)
  OpenArg a sid _ (MkPayload cid pfs _ _) _ => let fs = freshArgs fresh (map (fieldSpec a.argMode) pfs) in
    map (\(mfs, mos) => (fs ++ mfs, (a.argId, sid, cid, map argId fs) :: mos)) (bindFormals (spanning (.argId) fresh fs) ras rest)
bindFormals _ _ _ = Nothing

data LocalFold : InlineTask -> Type where
  LocalFields : ConstructorRows -> LocalFold FoldFields
  LocalSwitches : LocalFold FoldSwitches

foldLocalST : LocalFold task -> (1 edit : InlineEdit task) -> ST s (FnGraph, Bool)
foldLocalST choice edit = finishInline edit $ \g => do
  change <- case choice of
    LocalFields rows => projectFieldsST rows g
    LocalSwitches => foldConstSwitchesST g
  case the (Edit g) change of
    Keep => pure (g, False)
    Replace root ns rs => pure (MkFnGraph g.fnId g.fnName g.retTy root ns rs, True)

||| Specialize a consumer directly from checked argument choices.
specializeST : Worker -> FnGraph -> List (ParamArg rows env) -> Bool -> ST s (Either VerifyError FnGraph)
specializeST w f args retargetSelf = do
  Just (formals, opened) <- pure (fastRootRegion f >>= (\r => bindFormals (definitionCapacity f) r.args args))
    | Nothing => pure (Left (ErrBadRootRegion f.root))
  let om = SM.fromList (map (\o@(u, _, _, _) => (u, o)) opened)
      (sub, tags) = foldl (\st@(sb, tg), n => case (n.instr, n.src) of
        (InstTag, [p]) => maybe st (\(_, _, c, _) => (sb, SM.insert n.nodeId c tg)) (SM.lookup p om)
        (InstField s c fi, [p]) => maybe st (\fv => (SM.insert n.nodeId fv sb, tg)) (SM.lookup p om >>= (\(_, os, oc0, fs) => if os == s && oc0 == c then nthList fi fs else Nothing))
        _ => st) (the (UMap UOpId, UMap Nat) (SM.empty, SM.empty)) f.nodes
      nodes1 = mapMaybe (\n => case SM.lookup n.nodeId tags of
        Just c => Just (knownTag n c)
        Nothing => if isJust (SM.lookup n.nodeId sub) then Nothing else let n1 = withNodeSrc n (remapSrc (\u => fromMaybe u (SM.lookup u sub)) n.src) in
          Just $ if retargetSelf && isSelfCall f.fnId n1 then retargetCall n1 w.self (concatMap (\u => maybe [u] (\(_, _, _, fs) => fs) (SM.lookup u om)) n1.src) else n1) f.nodes
      rgns1 = map (\r => let r1 = retainBindings r (filter (\u => isNothing (SM.lookup u sub) && isNothing (SM.lookup u tags)) r.stmts) in if r1.rgnId == f.root then { args := formals } r1 else r1) f.regions
  (g2, _) <- foldLocalST LocalSwitches (InlinedBody (MkFnGraph w.self w.name f.retTy f.root nodes1 rgns1) ())
  -- Only uses surviving the switch fold need a rebuilt constructor.
  -- Subtract their ids in one walk and emit in original formal order.
  let unused = if null opened then om else foldl (\m, n => foldl (flip SM.delete) m n.src) om g2.nodes
  pure . Right $ case (filter (\(u, _, _, _) => isNothing (SM.lookup u unused)) opened, fastRootRegion g2) of
    (need@(_ :: _), Just r0) => let built = map (\(u, s, c, fs) => if null fs then ((mkPureNode u (TSum s) g2.root [] (InstConst (CAtom s c))).node, Nothing) else ((mkStmtNode u (TSum s) g2.root fs (InstCon s c FreshCell)).node, Just u)) need in
      { nodes := map Builtin.fst built ++ g2.nodes, regions := replaceRegion (insertBindings r0 (mapMaybe Builtin.snd built ++ r0.stmts)) g2.regions } g2
    _ => g2

-- Each declaration has at most one parent. A longer path must revisit
-- the same key and can never reach a different endpoint.
climb : Ord k => SM.SortedMap k a -> List a -> (a -> Maybe (Either b k)) -> k -> Maybe b
climb _ [] _ _ = Nothing
climb rows (_ :: rest) step k = do
  row <- SM.lookup k rows
  step row >>= either Just (climb rows rest step)
safeRegion : RegionNode -> Bool
safeRegion r = elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin] && all (\a => a.argMode /= Unique && not (isStrictlyLinearTy a.argTy)) r.args

-- Ordering law, bounded field projection, and complete constructor coverage witnesses.
data OrderLaw : (0 prod : FnGraph) -> (0 cnm : FnId) -> (0 ns : List UOpNode) -> Type where
  ByPureProd : (0 _ : acyclicTransfers prod = True) -> (0 _ : allList (\n => isSelfCall prod.fnId n || pureStepInstr n.instr) prod.nodes = True) -> OrderLaw prod cnm ns
  ByPureStep : (0 _ : acyclicTransfers prod = True) -> (0 _ : allList (\n => n.instr == InstTailCall cnm || pureStepInstr n.instr) ns = True) -> OrderLaw prod cnm ns
toSub : (n : Nat) -> (UOpId, Nat) -> Maybe (UOpId, Subset Nat (\i => LT i n))
toSub n (u, i) = map (\lt => (u, Element i lt)) (decMaybe (isLT i n))
indexLT : (xs : List a) -> (k : Nat) -> (0 _ : LT k (length xs)) -> a
indexLT []        _     _           impossible
indexLT (x :: _)  Z     _           = x
indexLT (_ :: xs) (S k) (LTESucc p) = indexLT xs k p
data StepArm : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 cnm : FnId) -> (0 cid : Nat) -> (0 ts : List Ty) -> Type where
  MkStep : (armR : RegionId) -> (recField : Nat) -> (0 _ : nthList recField ts = Just (TSum sid)) -> (0 _ : fieldsAt rows sid cid = Just ts) -> List (UOpId, Subset Nat (\i => LT i (length ts))) -> (ns : List UOpNode) -> List RegionId -> BoolDec (allList (\n => n.instr == InstTailCall cnm || pureStepInstr n.instr) ns) -> StepArm rows sid cnm cid ts
data CoveredCtors : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 cnm : FnId) -> (0 cid : Nat) -> (0 hasRec : Bool) -> (0 cs : List (List Ty)) -> Type where
  CovNil  : CoveredCtors rows sid cnm cid False []
  CovBase : {0 ts : List Ty} -> (0 _ : fieldsAt rows sid cid = Just ts) -> CoveredCtors rows sid cnm (S cid) h rem -> CoveredCtors rows sid cnm cid h (ts :: rem)
  CovRec  : {0 ts : List Ty} -> StepArm rows sid cnm cid ts -> CoveredCtors rows sid cnm (S cid) h rem -> CoveredCtors rows sid cnm cid True (ts :: rem)
data FoundStep : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 cnm : FnId) -> (0 cid : Nat) -> Type where
  AtStep : {0 ts : List Ty} -> StepArm rows sid cnm cid ts -> FoundStep rows sid cnm cid
lookupRec : (cur, cid : Nat) -> CoveredCtors rows sid cnm cur h cs -> Maybe (FoundStep rows sid cnm cid)
lookupRec _ _ CovNil = Nothing
lookupRec cur cid (CovBase _ rest) = lookupRec (S cur) cid rest
lookupRec cur cid (CovRec arm rest) = case decNat cur cid of
  Yes Refl => Just (AtStep arm)
  No _ => lookupRec (S cur) cid rest
data FoldWitness : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 cnm : FnId) -> Type where
  MkFoldWitness : (slotIdx : Nat) -> {0 cs : List (List Ty)} -> CoveredCtors rows sid cnm 0 True cs -> FoldWitness rows sid cnm

||| Recognize a closed monomorphic tail-fold over one owned sum parameter, proving
||| complete constructor coverage and schema agreement once.
foldSlotST : (rows : ConstructorRows) -> (f : FnGraph) -> RegionNode -> List UOpNode -> ST s (Maybe (sid : Nat ** FoldWitness rows sid f.fnId))
foldSlotST rows f root allSelfs = do
  [tagId] <- pure root.stmts | _ => pure Nothing
  True <- pure (null root.decls && all (\a => a.argMode == Owned) root.args && all safeRegion f.regions) | False => pure Nothing
  let (mTag, mSw, tUses, rSrcs) = foldl (\(mt, ms, tu, rs), n => (if n.nodeId == tagId then Just n else mt, if n.nodeId == root.term then Just n else ms, if elem tagId n.src then S tu else tu, if n.home == f.root && n.nodeId /= tagId then n.src :: rs else rs)) (the (Maybe UOpNode, Maybe UOpNode, Nat, List (List UOpId)) (Nothing, Nothing, 0, [])) f.nodes
  (Just tagN, Just swN) <- pure (mTag, mSw) | _ => pure Nothing
  (InstTag, [x], InstSwitch arms defR, [sc]) <- pure (tagN.instr, tagN.src, swN.instr, swN.src) | _ => pure Nothing
  Just (slotIdx, MkBlockArg _ (TSum sid) Owned) <- pure (parameterAt root x) | _ => pure Nothing
  Just ctors <- pure (SM.lookup sid rows) | Nothing => pure Nothing
  True <- pure (sc == tagId && tUses == 1 && not (any (elem x) rSrcs) && acyclicTransfers f) | False => pure Nothing
  let rMap = SM.fromList (map (\r => (r.rgnId, r)) f.regions)
      arm = climb rMap f.regions (\r => map (\p => if p == f.root then Left r.rgnId else Right p) r.parent)
  Just selfsByArm <- pure (foldlM (\m, c => do
    ar <- arm c.home
    pure (SM.insert ar (c :: fromMaybe [] (SM.lookup ar m)) m)) SM.empty allSelfs) | Nothing => pure Nothing
  let build : (cid : Nat) -> (cs : List (List Ty)) -> ST s (Maybe (h : Bool ** CoveredCtors rows sid f.fnId cid h cs))
      build _ [] = pure (Just (False ** CovNil))
      build cid (ts :: rest) = do
        let armR = dispatch (cast cid) arms defR
        Just rowOk <- pure (eqJust decEqTyList (fieldsAt rows sid cid) ts) | Nothing => pure Nothing
        True <- pure (armR /= f.root && maybe False (\rn => rn.parent == Just f.root && null rn.args) (SM.lookup armR rMap)) | False => pure Nothing
        case SM.lookup armR selfsByArm of
          Nothing => map (map (\(h ** more) => (h ** CovBase rowOk more))) (build (S cid) rest)
          Just armSelfs => do
            Just plan <- canPeelArmST f armR x sid cid (Just (take (length ts) [0 .. length ts])) False True | Nothing => pure Nothing
            Just subs <- pure (traverse (toSub (length ts)) plan.substitutions) | Nothing => pure Nothing
            let fMap = SM.fromList (map (\(u, Element fi _) => (u, fi)) subs)
            Just (rf :: moreRf) <- pure (traverse (\c => if c.instr == InstTailCall f.fnId then nthList slotIdx c.src >>= (\u => SM.lookup u fMap) else Nothing) armSelfs) | _ => pure Nothing
            Just recOk <- pure (eqJust decEqTy (nthList rf ts) (TSum sid)) | Nothing => pure Nothing
            let okN = \n => if n.instr == InstTailCall f.fnId then length n.src == length root.args && all (\(k, u) => k == slotIdx || SM.lookup u fMap /= Just rf) (zip [0 .. length n.src] n.src) else n.op /= OpReturn && n.op /= OpTailCall && not (any (\u => SM.lookup u fMap == Just rf) n.src)
            ifST (all (== rf) moreRf && all okN plan.armNodes)
              (map (map (\(_ ** more) => (True ** CovRec (MkStep armR rf recOk rowOk subs plan.armNodes plan.armRegions (decideBool (allList (\n => n.instr == InstTailCall f.fnId || pureStepInstr n.instr) plan.armNodes))) more))) (build (S cid) rest)) (pure Nothing)
  Just (True ** cov) <- build 0 (slotsList ctors) | _ => pure Nothing
  pure (Just (sid ** MkFoldWitness slotIdx cov))

||| The same typed slot drives specialization and the producer partition.
data ConsumerSlot : (0 rows : ConstructorRows) -> (0 cnm : FnId) -> (fwd : Type) -> Type where
  PlainSlot    : BlockArg -> ConsumerSlot rows cnm fwd
  ObservedSlot : (a : BlockArg) -> (sid : Nat) -> OpenMode a.argMode -> (0 _ : a.argTy = TSum sid) -> fwd -> ConsumerSlot rows cnm fwd
  FoldingSlot  : (a : BlockArg) -> (sid : Nat) -> (0 _ : a.argTy = TSum sid) -> FoldWitness rows sid cnm -> ConsumerSlot rows cnm fwd
matchFoldSlot : (k : Nat) -> (a : BlockArg) -> (sid : Nat) -> FoldWitness rows sid cnm -> Maybe (ConsumerSlot rows cnm fwd)
matchFoldSlot k (MkBlockArg aid aty Owned) sid wit@(MkFoldWitness idx _) = if k == idx then map (\eq => FoldingSlot (MkBlockArg aid aty Owned) sid eq wit) (decMaybe (decEqTy aty (TSum sid))) else Nothing
matchFoldSlot _ _ _ _ = Nothing
foldCarry : ParamArg rows env -> Maybe (BlockArg, UOpId)
foldCarry (PassArg a@(MkBlockArg _ t Owned) u) = if isStrictlyLinearTy t then Nothing else Just (a, u)
foldCarry _ = Nothing
data FuseSplit : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> (0 cnm : FnId) -> (sid : Nat) -> Type where
  DispatchSplit : List (ParamArg rows env) -> UOpId -> (slotTy : Ty) -> (0 _ : slotTy = TSum sid) -> List (ParamArg rows env) -> FuseSplit rows env cnm sid
  FoldSplit     : List (BlockArg, UOpId) -> UOpId -> (slotTy : Ty) -> (0 _ : slotTy = TSum sid) -> List (BlockArg, UOpId) -> FoldWitness rows sid cnm -> FuseSplit rows env cnm sid
splitFuse : UOpId -> List (ConsumerSlot rows cnm fwd) -> List (ParamArg rows env) -> Maybe (sid : Nat ** (Maybe fwd, FuseSplit rows env cnm sid))
splitFuse target = go [] where
  go : List (ParamArg rows env) -> List (ConsumerSlot rows cnm fwd) -> List (ParamArg rows env) -> Maybe (sid : Nat ** (Maybe fwd, FuseSplit rows env cnm sid))
  go rev (s :: ss) (q@(PassArg (MkBlockArg aid aty Owned) u) :: ps) =
    if u /= target then if carryOk q then go (q :: rev) ss ps else Nothing else case s of
      ObservedSlot _ sid _ _ fwds => decMaybe (decEqTy aty (TSum sid)) >>= (\eq => if all carryOk ps then Just (sid ** (Just fwds, DispatchSplit (reverse rev) aid aty eq ps)) else Nothing)
      FoldingSlot _ sid _ wit@(MkFoldWitness idx _) => if length rev /= idx then Nothing else (\eq, bs, as => (sid ** (Nothing, FoldSplit bs aid aty eq as wit))) <$> decMaybe (decEqTy aty (TSum sid)) <*> traverse foldCarry (reverse rev) <*> traverse foldCarry ps
      PlainSlot _ => Nothing
  go rev (_ :: ss) (q :: ps) = if carryOk q then go (q :: rev) ss ps else Nothing
  go _ _ _ = Nothing
splitMeta : FuseSplit rows env cnm sid -> (Nat, List (Maybe (Nat, Nat)), List UOpId)
splitMeta (DispatchSplit bs _ _ _ as) = let args = bs ++ as in (length bs, map argShape args, actuals args)
splitMeta (FoldSplit bs _ _ _ as _) = let k = length bs in (k, replicate (k + length as) Nothing, map Builtin.snd bs ++ map Builtin.snd as)
plugSplit : {sid : Nat} -> FuseSplit rows env cnm sid -> {0 nd : UOpNode} -> CheckedPayload rows env Owned sid nd -> List (ParamArg rows env)
plugSplit {sid} (DispatchSplit bs sId sTy eq as) pay = bs ++ OpenArg (MkBlockArg sId sTy Owned) sid ModeOwned pay eq :: as
plugSplit {sid} (FoldSplit bs sId sTy eq as _) pay = map (uncurry PassArg) bs ++ OpenArg (MkBlockArg sId sTy Owned) sid ModeOwned pay eq :: map (uncurry PassArg) as

-- Erased ABI arity and payload-schema alignment proofs.
0 lengthMapEq : (f : a -> b) -> (xs : List a) -> length (map f xs) = length xs
lengthMapEq _ [] = Refl
lengthMapEq f (_ :: xs) = cong S (lengthMapEq f xs)
0 lengthApp : (xs, ys : List a) -> length (xs ++ ys) = length xs + length ys
lengthApp [] _ = Refl
lengthApp (_ :: xs) ys = cong S (lengthApp xs ys)
0 freshLenEq : {0 rows : ConstructorRows} -> {0 sid, c : Nat} -> {0 ts : List Ty} -> (fs : List (Ty, UOpId)) -> (0 _ : fieldsAt rows sid c = Just (map Builtin.fst fs)) -> (0 _ : fieldsAt rows sid c = Just ts) -> length (map Builtin.snd fs) = length ts
freshLenEq fs cOk rOk = case trans (sym cOk) rOk of Refl => trans (lengthMapEq Builtin.snd fs) (sym (lengthMapEq Builtin.fst fs))
0 workerSpecsApp : (xs, ys : List (ParamArg rows env)) -> workerSpecs (xs ++ ys) = workerSpecs xs ++ workerSpecs ys
workerSpecsApp [] _ = Refl
workerSpecsApp (PassArg a _ :: xs) ys = cong (argSpec a ::) (workerSpecsApp xs ys)
workerSpecsApp (OpenArg a _ _ (MkPayload _ fs _ _) _ :: xs) ys = rewrite workerSpecsApp xs ys in appendAssociative (map (fieldSpec a.argMode) fs) (workerSpecs xs) (workerSpecs ys)
0 passSpecsEq : {0 rows : ConstructorRows} -> {0 env : TypeEnv} -> (cs : List (BlockArg, UOpId)) -> workerSpecs (map (uncurry (PassArg {rows} {env})) cs) = map (UOp.Arena.argSpec . Builtin.fst) cs
passSpecsEq [] = Refl
passSpecsEq ((a, _) :: cs) = cong (UOp.Arena.argSpec a ::) (passSpecsEq cs)
0 exitMatchesWorker : {sid : Nat} -> (bs, as : List (ParamArg rows env)) -> (sId : UOpId) -> (sTy : Ty) -> (0 eq : sTy = TSum sid) -> (pay : CheckedPayload rows env Owned sid nd) -> (bIds, aIds : List UOpId) -> length bIds = length (workerSpecs bs) -> length aIds = length (workerSpecs as) -> length (bIds ++ Builtin.snd (payloadParts pay) ++ aIds) = length (workerSpecs (bs ++ OpenArg (MkBlockArg sId sTy Owned) sid ModeOwned pay eq :: as))
exitMatchesWorker {sid} bs as sId sTy eq pay bIds aIds bEq aEq = rewrite workerSpecsApp bs (OpenArg (MkBlockArg sId sTy Owned) sid ModeOwned pay eq :: as) in case pay of
  MkPayload _ fs _ _ => rewrite lengthApp bIds (map Builtin.snd fs ++ aIds) in rewrite lengthApp (map Builtin.snd fs) aIds in
    rewrite lengthApp (workerSpecs bs) (map (fieldSpec Owned) fs ++ workerSpecs as) in rewrite lengthApp (map (fieldSpec Owned) fs) (workerSpecs as) in
    rewrite bEq in rewrite aEq in rewrite lengthMapEq Builtin.snd fs in rewrite lengthMapEq (fieldSpec Owned) fs in Refl

-- Single-pass producer scan carrying erased purity witness, plus post-self check.
data ProdScan : FnId -> List UOpNode -> Type where
  MkScan : BoolDec (allList (\n => isSelfCall nm n || pureStepInstr n.instr) ns) -> List UOpNode -> List UOpNode -> UMap UOpNode -> UMap Nat -> ProdScan nm ns
scanProd : (nm : FnId) -> (ns : List UOpNode) -> ProdScan nm ns
scanProd _ [] = MkScan (IsTrue Refl) [] [] SM.empty SM.empty
scanProd nm (n :: ns) = let MkScan p es ss nM uM = scanProd nm ns in
  MkScan (andDec (decideBool (isSelfCall nm n || pureStepInstr n.instr)) p) (if n.op == OpReturn || n.op == OpTailCall then n :: es else es) (if isSelfCall nm n then n :: ss else ss) (SM.insert n.nodeId n nM) (foldl (\m, u => SM.insert u (S (fromMaybe 0 (SM.lookup u m))) m) uM n.src)
postSelfOk : FnId -> UMap UOpNode -> UOpId -> UOpId -> Bool -> Bool -> List UOpId -> Bool
postSelfOk _ _ _ _ _ sc [] = sc
postSelfOk nm m rc c False _ (u :: us) = if u == rc then postSelfOk nm m rc c True False us else map (.instr) (SM.lookup u m) /= Just (InstCall nm) && postSelfOk nm m rc c False False us
postSelfOk nm m rc c True sc (u :: us) = if u == c then postSelfOk nm m rc c True True us else maybe False (\nd => nd.instr /= InstCall nm && pureStepInstr nd.instr) (SM.lookup u m) && postSelfOk nm m rc c True sc us
data RoutedExit : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> (0 sid : Nat) -> (0 prod : FnGraph) -> (0 cnm : FnId) -> Type where
  ToWorker : UOpNode -> {0 nd : UOpNode} -> CheckedPayload rows env Owned sid nd -> RoutedExit rows env sid prod cnm
  ToSelf   : UOpNode -> List UOpId -> RoutedExit rows env sid prod cnm
  ToStep   : UOpNode -> UOpId -> List UOpId -> UOpId -> RegionId -> {0 nd : UOpNode} -> {0 cid : Nat} -> (0 _ : nd.instr = InstCon sid cid FreshCell) -> (pl : PeelPlan UOpId) -> (0 _ : OrderLaw prod cnm pl.armNodes) -> RoutedExit rows env sid prod cnm
data FusionKind = FusedSpine | RoutedExits

-- The original prefix carries source obligations. Appended workers may have no caller.
record ConstructorPlan (0 imports : RustRegistry) where
  constructor Planned
  program : Program PhPostDefunc imports
  0 linked : LinkedProof PhPostDefunc imports (programModule program)
  rows : ConstructorRows
  stats : InlineStats
  originals : Bound Functions
  fixed : List FnId

passesToUniqueParam : (Ty -> UOpId -> Bool) -> List (Ty, OwnershipMode) -> List UOpId -> Bool
passesToUniqueParam pick ((t, m) :: ps) (u :: us) = (m == Unique && pick t u) || passesToUniqueParam pick ps us
passesToUniqueParam _ _ _ = False

data Survival = Retires | Survives
data Rec = Acyclic | SelfRec
data Work = MkWork Nat Nat Nat
data SpecReq = RouteTarget Bool | DirectSpec (Nat, Nat, Nat)
data Consumer : (0 rows : ConstructorRows) -> Type where
  Reads : (body : FnGraph) -> Survival -> Work -> Rec -> List (ConsumerSlot rows body.fnId (List (UOpNode, Nat))) -> Consumer rows
record Planner (0 s : Type) (rows : ConstructorRows) (env : TypeEnv) where
  constructor Search
  nameFor   : FnId -> String
  originals : FnFacts (Maybe (FnGraph, Maybe Survival, Work))
  promised  : STSet FnId s
  consumers : STMap FnId s (Maybe (Consumer rows))
  heads     : STMap FnId s (Slots BlockArg, SwitchInput, Instruction, Nat)
  emit      : STRef s (SM.SortedMap (FnId, List (Maybe (Nat, Nat))) (Maybe (Worker, Work)), List FnGraph, Bound Functions, InlineStats)
  routes    : STRef s (SM.SortedMap (FnId, Nat, (FnId, List (Maybe (Nat, Nat)))) (Maybe (Worker, Maybe (Consumer rows))))
  optNotes  : OptNoteLog s
  error     : STRef s (Maybe VerifyError)
measure : FnGraph -> Work
measure f = foldl (\(MkWork ft st cn), n => MkWork (S ft) (st + if n.op == OpSwitch then 8 else if n.op == OpCall || n.op == OpTailCall then 6 else if n.op == OpTag || n.op == OpField then 2 else 0)
  (if n.op == OpCon && not (isStaticCell n) then S cn else cn)) (MkWork (2 * length f.regions) 0 0) f.nodes
netAdded : Survival -> Nat -> Nat -> Nat
netAdded Retires orig new = minus new orig
netAdded Survives _ new = new
isSumTy : Ty -> Bool
isSumTy (TSum _) = True
isSumTy _ = False
isActiveSlot : ConsumerSlot rows cnm fwd -> Bool
isActiveSlot (PlainSlot _) = False
isActiveSlot _ = True
worthSpec : Survival -> Rec -> Work -> (Nat, Nat, Nat) -> Work -> Bool
worthSpec surv rec (MkWork ofo ost ocn) (opened, fStep, fDead) (MkWork sfo sst scn) =
  let elim = minus ost sst + fStep
      cells = if fStep > 0 then opened else minus opened (minus scn ocn)
      mult = case rec of
        Acyclic => 1
        SelfRec => if elim >= 8 then 4 else 2
  in (elim > 0 || cells > 0) && mult * elim + 12 * cells + minus ofo sfo + fDead >= netAdded surv ofo sfo
worthRoute : Survival -> Survival -> Work -> Work -> Work -> Nat -> List Work -> Bool
worthRoute _ _ _ _ _ _ [] = False
worthRoute ps cs (MkWork pfo _ pcn) (MkWork cfo cst _) (MkWork bfo _ bcn) pf ts =
  foldl (\a, (MkWork tfo tst _) => a + minus cst tst + minus cfo tfo) 0 ts + length ts * 6 + 12 * minus pcn bcn >= length ts * (netAdded ps pfo bfo + netAdded cs cfo pf)
consumerST : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> Survival -> FnGraph -> Work -> ST s (Maybe (Consumer rows))
consumerST {rows} {env} st surv f work = do
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  let (selfs, other) = partition (\n => maybe False ((== f.fnId) . (.callee)) (directCall n)) f.nodes
  mFold <- ifST (null selfs) (pure Nothing) (foldSlotST rows f root selfs)
  let slots = map (\(k, a) => fromMaybe (PlainSlot a) (invariantSlot selfs other k a <|> (mFold >>= \(sid ** wit) => matchFoldSlot k a sid wit))) (zip [0 .. length root.args] root.args)
  pure (if any isActiveSlot slots then Just (Reads f surv work (if null selfs then Acyclic else SelfRec) slots) else Nothing)
  where
    invariantSlot : List UOpNode -> List UOpNode -> Nat -> BlockArg -> Maybe (ConsumerSlot rows f.fnId (List (UOpNode, Nat)))
    invariantSlot selfs other k (MkBlockArg aid (TSum sid) am) = do
      om <- openMode am
      True <- pure (all (\sc => nthList k sc.src == Just aid && count (== aid) sc.src == 1) selfs) | False => Nothing
      (True, fwds) <- foldlM (\(seen, fs), n => if not (elem aid n.src) then pure (seen, fs) else case n.instr of
          InstTag => pure (True, fs)
          InstField s _ _ => if s == sid then pure (True, fs) else Nothing
          _ => if isCallNode n && count (== aid) n.src == 1 then map (\pos => (True, (n, pos) :: fs)) (findStmtIdx aid n.src) else Nothing) (False, []) other | _ => Nothing
      pure (ObservedSlot (MkBlockArg aid (TSum sid) am) sid om Refl fwds)
    invariantSlot _ _ _ _ = Nothing
-- Workers have no row: only a source body is specialized.
original : Planner s rows env -> UOpNode -> Maybe (FnGraph, Maybe Survival, Work)
original st n = directCall n >>= factAt st.originals . (.callee)
consumerAt : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> UOpNode -> ST s (Maybe (Consumer rows))
consumerAt st n = case original st n of
  Just (f, Just surv, fw) => lookupST st.consumers f.fnId >>= maybe (consumerST st surv f fw >>= (\c => insertST st.consumers f.fnId c >> pure c)) pure
  _ => pure Nothing
observesParts : Planner s rows env -> Nat -> OwnershipMode -> Nat -> List UOpId -> (UOpNode, Nat) -> ST s (Maybe (Nat, Nat))
observesParts st sumId mode cid fields (site, k) = do
  Just (f, Just _, MkWork fFoot _ _) <- pure (original st site) | _ => pure Nothing
  Just (formals, input, term, rgns) <- lookupST st.heads f.fnId >>= maybe (maybe (pure Nothing) (\(r, sw) => classifyFnST f >>= (\info => let h = (slotsOf r.args, info.switchInput, sw.instr, info.rgnCount) in insertST st.heads f.fnId h >> pure (Just h)))
    (fastRootRegion f >>= (\r => map (r,) (lookupNode r.term f.nodes)))) (pure . Just) | Nothing => pure Nothing
  Just (p, tgt) <- pure (do
      p@(MkBlockArg _ (TSum s) pm) <- slotAt k formals | _ => Nothing
      if s /= sumId || pm == Unique then Nothing else case (input, term) of
        (TagOf j _, InstSwitch arms fall) => if j == k then Just (p, Left (dispatch (cast cid) arms fall)) else Nothing
        (OtherSwitch, InstTailCall _) => if mode == Borrow && rgns == 1 then Just (p, Right f.root) else Nothing
        _ => Nothing) | Nothing => pure Nothing
  Just plan <- canPeelArmST f (either id id tgt) p.argId sumId cid (Just fields) (site.op == OpCall) True | Nothing => pure Nothing
  pure $ if null plan.substitutions || all (\n => maybe (not (isCallNode n)) (\(tgtFn, _, _) => not (passesToUniqueParam
    (\ty, u => (isSumTy ty || mode == Borrow) && any ((== u) . Builtin.fst) plan.substitutions) tgtFn.params n.src)) (original st n)) plan.armNodes
    then Just (let sg = 2 * length plan.substitutions in either (const (16 + sg, minus fFoot (length plan.armNodes + 2 * length plan.armRegions))) (const (6 + sg, 0)) tgt) else Nothing
openPayload : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> (sid : Nat) ->
              {mode : OwnershipMode} -> OpenMode mode -> List (UOpNode, Nat) -> (n : UOpNode) -> Nat -> ST s (Maybe (CheckedPayload rows env mode sid n, (Nat, Nat, Nat)))
openPayload {rows} {env} {mode} st callerNm sid om fwds n uses = case checkPayload rows env om sid n uses of
  Left mWhy => maybe (pure Nothing) (\why => emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjNode n.nodeId) (OptDeclined why) >> pure Nothing) mWhy
  Right pay => let (cid, vs) = payloadParts pay in mapStrictST (observesParts st sid mode cid vs) fwds >>= maybe
    (emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjNode n.nodeId) (OptDeclined DeclClosMultiHopForward) >> pure Nothing)
    (\gs => let (stG, dead) = foldl (\(a, b), (x, y) => (a + x, b + y)) (the (Nat, Nat) (0, 0)) gs in pure (Just (pay, (if null vs then 0 else 1, stG, dead))))
argument : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> CallScope s ->
           (ConsumerSlot rows cnm (List (UOpNode, Nat)), UOpId) -> ST s (ParamArg rows env, (Nat, Nat, Nat))
argument st callerNm scope (ObservedSlot a sid om eq fwds, u) = do
  let pass = (PassArg a u, (0, 0, 0))
  Just n <- lookupST scope.nodes u | Nothing => pure pass
  Just uses <- readIdTable scope.uses u | Nothing => pure pass
  maybe pass (\(pay, g) => (OpenArg a sid om pay eq, g)) <$> openPayload st callerNm sid om fwds n uses
argument _ _ _ (PlainSlot a, u) = pure (PassArg a u, (0, 0, 0))
argument _ _ _ (FoldingSlot a _ _ _, u) = pure (PassArg a u, (0, 0, 0))
register : Planner s rows env -> (Worker -> ST s (Either VerifyError FnGraph)) -> ST s (Maybe (Worker, FnGraph))
register st build = do
  (sel, ws, end, sts) <- readSTRef st.emit
  let (fn, next) = allot end
      w = AtWorker fn (st.nameFor fn)
  Right made <- build w | Left err => writeSTRef st.error (Just (ErrInFunction w.name err)) >> pure Nothing
  let f = settleInline (InlinedBody made ())
  writeSTRef st.emit (sel, f :: ws, next, sts)
  pure (Just (w, f))
hasUniqueRgn : FnGraph -> Bool
hasUniqueRgn f = any (\r => any (\a => a.argMode == Unique) r.args) f.regions
keepsPromises : Planner s rows env -> FnGraph -> FnGraph -> ST s Bool
keepsPromises st orig spec = do
  needed <- foldListST (\acc, n => do
    Just ct <- pure (directCall n) | Nothing => pure acc
    True <- testBitST st.promised ct.callee | False => pure acc
    pure (SM.insert ct.callee () acc)) SM.empty orig.nodes
  pure (null needed || null (foldl (\acc, n => maybe acc (\ct => SM.delete ct.callee acc) (directCall n)) needed spec.nodes))
request : Planner s rows env -> Consumer rows -> List (ParamArg rows env) -> SpecReq -> ST s (Maybe (Worker, Work, Nat))
request st (Reads body surv origW rec _) args req = readSTRef st.emit >>= (\(sel0, ws0, ni0, sts0) =>
  let key = (body.fnId, map argShape args)
      (ret, okW) = case req of
        RouteTarget r => (r, const True)
        DirectSpec g => (True, worthSpec surv rec origW g)
  in case (req, SM.lookup key sel0) of
    (_, Just (Just (w, tw))) => pure (Just (w, tw, 0))
    (DirectSpec _, Just Nothing) => pure Nothing
    _ => register st (\w => specializeST w body args ret) >>= maybe (pure Nothing) (\(w, f) =>
      let sw@(MkWork sfo _ _) = measure f in (if okW sw then keepsPromises st body f else pure False) >>= \ok => ifST ok
        (modifySTRef st.emit (\(sel, ws, ni, sts) => (SM.insert key (Just (w, sw)) sel, ws, ni, { specsCreated $= S } sts)) >> pure (Just (w, sw, sfo)))
        (writeSTRef st.emit (SM.insert key Nothing sel0, ws0, ni0, sts0) >> pure Nothing)))
tailResult : Planner s rows env -> UOpNode -> Maybe UOpNode
tailResult st site = do
  True <- pure (site.op == OpTailCall) | False => Nothing
  (g, Just _, _) <- original st site | _ => Nothing
  [r] <- pure g.regions | _ => Nothing
  [v] <- pure r.stmts | _ => Nothing
  (ret, box) <- (,) <$> lookupNode r.term g.nodes <*> lookupNode v g.nodes
  InstCon s c FreshCell <- pure box.instr | _ => Nothing
  if r.rgnId == g.root && ret.instr == InstReturn && ret.src == [v] && length site.src == length r.args && length box.src == length r.args &&
     all (\(MkBlockArg aid aty mode, u) => aid == u && mode == Owned && not (isStrictlyLinearTy aty)) (zip r.args box.src)
    then Just (mkStmtNode box.nodeId (TSum s) box.home site.src (InstCon s c FreshCell)).node else Nothing
||| Verify every producer exit under `OrderLaw` and complete constructor coverage,
||| then materialize workers and lower recursive steps via `spliceAt`.
fuseExitsST : {rows : ConstructorRows} -> {env : TypeEnv} -> {sid : Nat} -> Planner s rows env ->
              (prod, consumer : FnGraph) -> FuseSplit rows env consumer.fnId sid -> List (UOpNode, Nat) ->
              (List (ParamArg rows env) -> Bool -> ST s (Maybe Worker)) -> ST s (Maybe (Worker, FnGraph, FusionKind))
fuseExitsST {rows} {env} {sid} planner prod consumer sp fwds needWorker = do
  Just pRoot <- pure (fastRootRegion prod) | Nothing => pure Nothing
  let (rt, bSpecs, aSpecs, slotIdx) = case sp of
        DispatchSplit bs _ _ _ as => (True, workerSpecs bs, workerSpecs as, length bs)
        FoldSplit bs _ _ _ as _ => (False, map (argSpec . Builtin.fst) bs, map (argSpec . Builtin.fst) as, length bs)
      MkScan pPure ends selfs nMap uMap = scanProd prod.fnId prod.nodes
  True <- pure (prod.retTy == TSum sid && length ends >= 2 && all safeRegion prod.regions) | False => pure Nothing
  let rMap = SM.fromList (map (\r => (r.rgnId, r)) prod.regions)
      desc : (Nat, BlockArg) -> Bool
      desc (k, MkBlockArg aid (TSum _) _) =
        let path = climb nMap prod.nodes (\nd => case (nd.instr, nd.src) of
              (InstField _ _ _, [u]) => Just (if u == aid then Left () else Right u)
              _ => Nothing)
        in all (\c => isJust (nthList k c.src >>= path)) selfs
      desc _ = False
      prodDesc = not rt && not (null selfs) && any desc (zip [0 .. length pRoot.args] pRoot.args)
      acycDec = decideBool (acyclicTransfers prod)
      openPay : (n : UOpNode) -> Nat -> ST s (Maybe (CheckedPayload rows env Owned sid n))
      openPay n uses = map (map Builtin.fst) (openPayload planner prod.fnName sid ModeOwned fwds n uses)
      classify : UOpNode -> ST s (Maybe (RoutedExit rows env sid prod consumer.fnId))
      classify ret = case (ret.instr, ret.src) of
        (InstTailCall nm, args) => if nm == prod.fnId then pure (case acycDec of
            IsTrue _ => if prodDesc && length args == length pRoot.args then Just (ToSelf ret args) else Nothing
            IsFalse _ => Nothing)
          else maybe (pure Nothing) (\box => map (map (ToWorker ret)) (openPay box 1)) (tailResult planner ret)
        (InstReturn, [v]) => do
          Just n <- pure (SM.lookup v nMap) | Nothing => pure Nothing
          Just pay <- openPay n (fromMaybe 0 (SM.lookup v uMap)) | Nothing => pure Nothing
          pure $ case (sp, pay) of
            (FoldSplit _ _ _ _ _ (MkFoldWitness _ cov), MkPayload cid (f0 :: frest) cOk conOk) =>
              case mapMaybe (\(i, u) => SM.lookup u nMap >>= (\nd => if nd.instr == InstCall prod.fnId then Just (i, nd) else Nothing)) (zip [0 .. length (f0 :: frest)] (map Builtin.snd (f0 :: frest))) of
                [] => Just (ToWorker ret pay)
                [(recIdx, rc)] => do
                  AtStep (MkStep armR arf _ rowOk subs ns rgns stDec) <- lookupRec 0 cid cov
                  homeR <- SM.lookup n.home rMap
                  law <- case (prodDesc, acycDec, pPure, stDec) of
                    (True, IsTrue ac, IsTrue pOk, _) => Just (ByPureProd ac pOk)
                    (True, IsTrue ac, _, IsTrue sOk) => Just (ByPureStep ac sOk)
                    _ => Nothing
                  if arf == recIdx && fromMaybe 0 (SM.lookup rc.nodeId uMap) == 1 && n.home == ret.home && rc.home == n.home && length rc.src == length pRoot.args && postSelfOk prod.fnId nMap rc.nodeId n.nodeId False False homeR.stmts
                    then Just (ToStep ret rc.nodeId rc.src n.nodeId armR conOk (MkPeelPlan (map (\(u, Element fi inB) => (u, indexLT (map Builtin.snd (f0 :: frest)) fi (replace {p = LT fi} (sym (freshLenEq (f0 :: frest) cOk rowOk)) inB))) subs) ns rgns) law) else Nothing
                _ => Nothing
            _ => Just (ToWorker ret pay)
        _ => pure Nothing
  Just exits <- mapStrictST classify ends | Nothing => pure Nothing
  let (st, sf, wk) = foldl (\(st, sf, w), ex => case ex of
        ToWorker _ _ => (st, sf, S w)
        ToSelf _ _ => (st, S sf, w)
        ToStep _ _ _ _ _ _ _ _ => (S st, sf, w)) (the (Nat, Nat, Nat) (0, 0, 0)) exits
  True <- pure ((wk > 0 || st > 0) && (st == 0 || length selfs == st + sf)) | False => pure Nothing
  let cap = definitionCapacity prod
      bArgs = freshArgs cap bSpecs
      aArgs = freshArgs (spanning (.argId) cap bArgs) aSpecs
      (bIds, aIds) = (map argId bArgs, map argId aArgs)
      mkCall = \tm, dst, argv => (mkTermNode tm.nodeId tm.home argv (InstTailCall dst)).node
  Just wRows <- mapStrictST (\case
    ToWorker tm pay => map (map (\tgt => Just (tm.nodeId, mkCall tm tgt.self (bIds ++ Builtin.snd (payloadParts pay) ++ aIds)))) (needWorker (plugSplit sp pay) rt)
    _ => pure (Just Nothing)) exits | Nothing => pure Nothing
  map (map (\(w, body) => (w, body, if st > 0 then FusedSpine else RoutedExits))) . register planner $ \w => do
    let (edits, drops) = foldl (\(ed, dp), ex => case ex of
          ToWorker _ _ => (ed, dp)
          ToSelf tm ra => (SM.insert tm.nodeId (mkCall tm w.self (ra ++ bIds ++ aIds)) ed, dp)
          ToStep tm rc _ c _ _ _ _ => (SM.insert tm.nodeId (mkCall tm consumer.fnId (bIds ++ [c] ++ aIds)) ed, SM.insert rc () (SM.insert c () dp))) (SM.fromList (mapMaybe id wRows), the (UMap ()) SM.empty) exits
        g0 = MkFnGraph w.self w.name consumer.retTy prod.root (map (\n => fromMaybe n (SM.lookup n.nodeId edits)) prod.nodes) (replaceRegion ({ args $= (++ (bArgs ++ aArgs)) } pRoot) prod.regions)
    ifST (st == 0) (pure (Right g0)) $ do
      ix <- indexBody (InlinedBody g0 ())
      Right rts <- mapCheckedST (\case
        ToStep tm _ ra _ armR _ pl _ => do
          Just site <- indexedNode ix tm.nodeId | Nothing => pure (Left (ErrMissingNode tm.nodeId))
          Just edit <- spliceAt ix consumer site armR (Just pl) | Nothing => pure (Left (ErrBadJumpTarget site.home armR))
          publish ix edit >> pure (Right (mapMaybe (\n => if n.instr == InstTailCall consumer.fnId then Just (n.nodeId, ra) else Nothing) (additions edit)))
        _ => pure (Right [])) exits | Left err => pure (Left err)
      g1 <- readBody ix g0
      let retarget = SM.fromList (concat rts)
      pure (Right ({ nodes := mapMaybe (\nd => if isJust (SM.lookup nd.nodeId drops) then Nothing else Just (maybe nd (\ra => mkCall nd w.self (ra ++ removeAt slotIdx nd.src)) (SM.lookup nd.nodeId retarget))) g1.nodes, regions := map (\r => retainBindings r (filter (\u => isNothing (SM.lookup u drops)) r.stmts)) g1.regions } g1))

fuseProducer : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> CallScope s ->
               Consumer rows -> UOpNode -> List (ParamArg rows env) -> UOpId -> ST s (Maybe (UOpNode, Maybe (Consumer rows)))
fuseProducer st scope cal@(Reads calBody calSurv calW@(MkWork cfo _ _) _ calSlots) site args prev = do
  Just (first, producer) <- singleProducer scope site prev | Nothing => pure Nothing
  Just (srcFn, Just prodSurv, srcW@(MkWork pfo _ pcn)) <- pure (if producer == calBody.fnId then Nothing else factAt st.originals producer) | _ => pure Nothing
  False <- testBitST st.promised producer | True => pure Nothing
  Just (sid ** (mFwds, sp)) <- pure (splitFuse prev calSlots args) | Nothing => pure Nothing
  let (pos, shapes, carry) = splitMeta sp
      key = (producer, pos, (calBody.fnId, shapes))
  known <- readSTRef st.routes
  Just (target, next) <- maybe (readSTRef st.emit >>= (\snap => newSTRef (the (Nat, List Work) (0, [])) >>= (\staged => do
      let need = \sArgs, ret => request st cal sArgs (RouteTarget ret) >>= maybe (pure Nothing) (\(w, tw, addF) => modifySTRef staged (\(pf, ts) => (pf + addF, tw :: ts)) >> pure (Just w))
      fresh <- fuseExitsST st srcFn calBody sp (fromMaybe [] mFwds) need
        >>= maybe (writeSTRef st.emit snap >> pure Nothing) (\(w, body, fk) => readSTRef staged >>= (\(pf, targets) =>
          let bw@(MkWork bfo _ bcn) = measure body
              ok = case fk of
                FusedSpine => if pcn > bcn then netAdded prodSurv pfo bfo + netAdded calSurv cfo pf <= pfo + cfo + 12 * minus pcn bcn else worthRoute prodSurv calSurv srcW calW bw pf targets
                RoutedExits => worthRoute prodSurv calSurv srcW calW bw pf targets
          in ifST ok (map (\mc => Just (w, mc)) (consumerST st Retires body bw)) (writeSTRef st.emit snap >> pure Nothing)))
      writeSTRef st.routes (SM.insert key fresh known) >> pure fresh)))
    (\hit => pure (map (\(w, mc) => (w, map (\(Reads b _ bw r sl) => Reads b Survives bw r sl) mc)) hit)) (SM.lookup key known) | Nothing => pure Nothing
  modifySTRef st.emit (\(sel, ws, ni, sts) => (sel, ws, ni, { dispatchesFused $= S } sts))
  pure (Just (retargetCall site target.self (first.src ++ carry), next))
specializeSite : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> CallScope s ->
        CallEdits s -> UOpNode -> Consumer rows -> List UOpId -> ST s ()
specializeSite st callerNm scope edits site cal@(Reads calBody _ _ _ calSlots) previous = whenST (length site.src == length calSlots) $ do
  pairs <- mapListST (argument st callerNm scope) (zip calSlots site.src)
  let args = map Builtin.fst pairs
      gain = foldl (\(a, b, c), (_, x, y, z) => (a + x, b + y, c + z)) (the (Nat, Nat, Nat) (0, 0, 0)) pairs
      direct = whenST (any (isJust . argShape) args) (request st cal args (DirectSpec gain) >>= maybe (pure ()) (\(w, _, _) =>
        emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjCallee calBody.fnName) (OptApplied AppClosureSpecialized) >> replaceCall edits (retargetCall site w.self (actuals args))))
  case previous of
    [] => direct
    p :: rest => fuseProducer st scope cal site args p >>= maybe direct (\(fresh, next) =>
      setBitST edits.removed p >> replaceCall edits fresh >> whenJustST next (\c => specializeSite st callerNm scope edits fresh c rest))

planBody : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> CallEdges s m ->
           {ds : Declarations} -> Function PhPostDefunc ds -> ST s (Function PhPostDefunc ds)
planBody st edges held = do
  let f = held.graph
  False <- pure (null !(calleesST edges f.fnId) || isGpuKernelFn f) | True => pure held
  (scope, edits) <- (,) <$> indexScope f <*> callEdits f
  visitCalls scope f (\site, rest => testBitST edits.removed site.nodeId >>= (\rem => unlessST rem (consumerAt st site >>= maybe (pure ()) (\cal => specializeSite st f.fnName scope edits site cal rest))))
  map (maybe held (\g => fresh (settleInline (InlinedBody g ())))) (editedCalls edits f)

planWorkers : OptNotesConfig -> (imports : RustRegistry) -> (input : Program PhPostDefunc imports) ->
              (0 ok : LinkedProof PhPostDefunc imports (programModule input)) ->
              Either InlineFailure (p : ConstructorPlan imports **
                (LinkedProof PhPostDefunc imports (programModule p.program), List OptNote))
planWorkers cfg imports input valid = do
  -- Fresh ids have distinct decimal stems. An underscore suffix can
  -- only be needed for a label already present in the input.
  let used = moduleLabels (programModule input)
      label : FnId -> String
      label fn = freshLabel used ("__idris_demand_" ++ show fn.ordinal)
  (p, demands) <- mapFst DemandFailure (discoverDemands imports label input valid)
  runST (\s => do
    let m = programModule p
        rows = constructorRows m.sums
    edges <- callEdgesST {s} m
    promised <- carriersST hasUniqueRgn m edges
    (targets, fixed) <- foldListST (\(ts, roots), f => do
      carries <- testBitST promised f.fnId
      let local = privateBoundary demands f.fnId
          surv = if local && not (hasUniqueRgn f) then Just (if externalCalls demands f.fnId <= 1 && not carries then Retires else Survives) else Nothing
      pure ((f.fnId, Just (f, surv, measure f)) :: ts, if local then roots else f.fnId :: roots)) ([], []) m.fns
    err <- newSTRef (the (Maybe VerifyError) Nothing)
    st <- the (ST s (Planner s rows (moduleTypeEnv m))) (pure (Search label (factsFrom Nothing m.nextFn targets) promised !(newSTTable m.nextFn) !(newSTTable m.nextFn)
      !(newSTRef (SM.empty, [], m.nextFn, emptyInlineStats)) !(newSTRef SM.empty) !(newOptNoteLog cfg) err))
    bodies <- mapListST (planBody st edges) p.bodies
    Nothing <- readSTRef err | Just e => pure (Left (DemandFailure e))
    (_, ws, end, stats) <- readSTRef st.emit
    let made = withBodies p end (bodies ++ map fresh (reverse ws))
    Right ok <- pure (linkProgram made) | Left e => pure (Left (PlanFailure e))
    pure (Right (Planned made ok rows stats m.nextFn fixed ** (ok, !(readOptNotesST st.optNotes)))))

-- Caller and callee ids survive replanning. Node and region ids do not.
History : Type
History = SM.SortedMap (FnId, Maybe Nat) ()

Reentries : Type
Reentries = SM.SortedMap FnId History

record STInlineEnv (0 s : Type) where
  constructor MkSTInlineEnv
  entry         : FnId
  end           : Bound Functions
  sums          : List (Nat, List (List Ty))
  sumTbl        : ConstructorRows
  declared      : Declarations
  fnsTbl        : STMap FnId s (Function PhPostDefunc declared)
  fixed         : STSet FnId s
  retained      : STSet FnId s
  callCountTbl  : STMap FnId s Nat
  infoTbl       : STMap FnId s FnInlineInfo
  statsRef      : STRef s InlineStats
  optNotes       : OptNoteLog s
  profile        : ProfileHints
  allowRetained  : Bool
  copiedRetained : STRef s Bool
  reentries      : STRef s Reentries

graphAt : STInlineEnv s -> FnId -> ST s (Maybe FnGraph)
graphAt env fn = map (map (.graph)) (lookupST env.fnsTbl fn)

incCallCountST : STInlineEnv s -> FnId -> ST s ()
incCallCountST env ci = modifyST env.callCountTbl ci (\cur => Just (S (fromMaybe 0 cur)))

decCallCountST : STInlineEnv s -> FnId -> ST s ()
decCallCountST env ci = modifyST env.callCountTbl ci (\cur => Just (minus (fromMaybe 0 cur) 1))

callInputs : SwitchInput -> List UOpId -> (Nat, Maybe UOpId)
callInputs OtherSwitch xs = (length xs, Nothing)
callInputs (ForwardTo k _) xs = selectInput k xs
callInputs (TagOf k _) xs = selectInput k xs

-- Both the visited call and a producer inspected on its behalf must
-- resolve against this sweep's current body and classifier.
calleeAt : STInlineEnv s -> FnGraph -> UOpNode -> (String -> OptDeclineReason -> ST s ()) ->
           ST s (Maybe (FnGraph, RegionNode, FnInlineInfo, Maybe UOpId))
calleeAt env caller n decline = do
  Just ct <- pure (directCall n) | Nothing => pure Nothing
  Just cal <- graphAt env ct.callee | Nothing => pure Nothing
  False <- pure (ct.callee == caller.fnId) | True => decline cal.fnName DeclInlineSelfRec >> pure Nothing
  False <- testBitST env.fixed ct.callee | True => decline cal.fnName DeclInlineFixed >> pure Nothing
  Just info <- lookupST env.infoTbl ct.callee | Nothing => pure Nothing
  Just root <- pure (fastRootRegion cal) | Nothing => pure Nothing
  let (width, key) = callInputs info.switchInput n.src
  pure (if cal.retTy == (if n.op == OpTailCall then caller.retTy else n.ty) && length root.args == width
          then Just (cal, root, info, key) else Nothing)

-- Query candidates in program order. A successful match owns the edit
-- and no later candidate sees a partially rewritten graph.
firstEdit : (a -> ST s (Maybe b)) -> List a -> ST s (Maybe b)
firstEdit _ [] = pure Nothing
firstEdit probe (x :: xs) = do
  Nothing <- probe x | Just edit => pure (Just edit)
  firstEdit probe xs

data ConvTerm = ConvReturn | ConvJump RegionId

Eq ConvTerm where
  ConvReturn == ConvReturn = True
  ConvJump a == ConvJump b = a == b
  _ == _ = False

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
readySelectST : STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> STMap UOpId s RegionId -> Bound Definitions -> RegionNode -> UOpId ->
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

checkConvertibleRgnST : STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> STMap RegionId s RegionNode -> STSet RegionId s ->
                        STMap RegionId s Nat -> STMap UOpId s RegionId -> Bound Definitions -> RegionNode -> ST s (Maybe ConvMatch)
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
ifConvertPureSwitchesST : FnGraph -> ST s (FnGraph, Bool)
ifConvertPureSwitchesST fg0 =
  ifST (not (anyList (\nd => nd.op == OpSwitch) fg0.nodes))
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
          mf <- firstEdit (checkConvertibleRgnST nm ps rm hasChild sizes anchors cap) g.regions
          case mf of
            Nothing => pure False
            Just m => do
              let armT = m.rT.rgnId; armF = m.rF.rgnId
              nextIdRef <- newSTRef cap
              addedVec  <- newSTVec 4
              merged <- mapListST (\(a, b, ty) =>
                ifST (a == b) (pure a) (do
                  nid <- allotST nextIdRef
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

-- 2. Boolean switch collapse (CBits, TBool, Where, Tag(Con/Atom/Where))

collapseBoolSwitchesST : FnGraph -> ST s (FnGraph, Bool)
collapseBoolSwitchesST fg =
  ifST (not (anyList (\nd => nd.op == OpSwitch) fg.nodes)) (pure (fg, False)) (do
    nm       <- loadNodeTblST fg.nodes
    rm       <- loadRgnTblST fg.regions
    let cap = definitionCapacity fg
    ps <- argumentTableST cap fg.regions
    nextRef  <- newSTRef cap
    addedVec <- newSTVec 8
    anyCRef  <- newSTRef False
    let addPureNd : (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                    {auto 0 ok : opRole (instructionOp ins) = RolePure} ->
                    {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
        addPureNd ty r src ins {ok} = do
          nid <- allotST nextRef
          let nd = (mkPureNode nid ty r src ins {ok}).node
          insertST nm nid nd; _ <- pushSTVec addedVec nd; pure nid
        constBool : UOpId -> ST s (Maybe Bool)
        constBool u = do
          Just n <- lookupST nm u | Nothing => pure Nothing
          pure (case n.instr of InstConst (CBool b) => Just b; _ => Nothing)
        pureBoolExit : RegionId -> ST s (Maybe (ConvTerm, Bool))
        pureBoolExit ar = do
          Just arm <- lookupST rm ar | Nothing => pure Nothing
          True <- pure (null arm.args && null arm.stmts && null arm.decls) | False => pure Nothing
          Just term <- lookupST nm arm.term | Nothing => pure Nothing
          [rv] <- pure term.src | _ => pure Nothing
          Just kind <- pure (case term.instr of
            InstReturn => Just ConvReturn
            InstJump j => Just (ConvJump j)
            _ => Nothing) | Nothing => pure Nothing
          map (map (kind,)) (constBool rv)
        pureBoolFor : ConvTerm -> RegionId -> ST s (Maybe Bool)
        pureBoolFor expected ar = do
          Just (ex, bv) <- pureBoolExit ar | Nothing => pure Nothing
          pure (if ex == expected then Just bv else Nothing)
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
    let selected : ConvTerm -> RegionId -> List (Integer, RegionId) -> RegionId -> Integer -> ST s (Maybe UOpId)
        selected ex r arms defR k = do
          Just bv <- pureBoolFor ex (dispatch k arms defR) | Nothing => pure Nothing
          map Just (mkBool r bv)
        evalTag : Nat -> ConvTerm -> RegionId -> List (Integer, RegionId) -> RegionId -> UOpId -> ST s (Maybe UOpId)
        evalTag Z _ _ _ _ _ = pure Nothing
        evalTag (S d) ex r arms defR u = do
          Just un <- lookupST nm u | Nothing => pure Nothing
          let Nothing = matchConOrAtom un | Just (_, cid) => do
            -- Folding a tag can also remove the final use of its constructor.
            True <- discard un.src | False => pure Nothing
            selected ex r arms defR (cast cid)
          let (OpWhere, [c, x, y]) = (un.op, un.src) | _ => pure Nothing
          Just TBool <- lookupValueTyST nm ps c | _ => pure Nothing
          Just va <- evalTag d ex r arms defR x | Nothing => pure Nothing
          Just vb <- evalTag d ex r arms defR y | Nothing => pure Nothing
          combineWhere r c va vb
    let evalInt : Nat -> ConvTerm -> RegionId -> List (Integer, RegionId) -> RegionId -> UOpId -> ST s (Maybe UOpId)
        evalInt Z _ _ _ _ _ = pure Nothing
        evalInt (S d) ex r arms defR u = do
          mun <- lookupST nm u
          case mun >>= switchConstKey of
            Just k => selected ex r arms defR k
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
                        ConvReturn => (mkTermNode rn.term rn.rgnId [resId] InstReturn).node
                        ConvJump j => (mkTermNode rn.term rn.rgnId [resId] (InstJump j)).node
                  insertST nm rn.term newTerm
                  writeSTRef anyCRef True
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
      nds' <- mapListST (\nd => lookupOrST nm nd.nodeId nd) fg.nodes
      pure ({ nodes := nds' ++ added } fg, True)))

-- Distinct keys can share a body. Even a single live arm can own a pure
-- argument without scheduling any statements. A jump out of the arm
-- can move up one level only if its target and arguments are still in scope.
commonJump : STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> RegionNode ->
             List RegionId -> Maybe (RegionId, List UOpId) ->
             ST s (Maybe (RegionId, List UOpId))
commonJump _ _ _ [] found = pure found
commonJump nm rm owner (ar :: rest) found = do
  Just arm <- lookupST rm ar | Nothing => pure Nothing
  True <- pure (null arm.args && null arm.decls && null arm.stmts) | False => pure Nothing
  Just term <- lookupST nm arm.term | Nothing => pure Nothing
  case term.instr of
    InstJump target => case found of
      Just (r, args) =>
        if target == r && term.src == args then commonJump nm rm owner rest found else pure Nothing
      Nothing => do
        Just dest <- lookupST rm target | Nothing => pure Nothing
        False <- pure (dest.parent == Just ar) | True => pure Nothing
        True <- allListST visible term.src | False => pure Nothing
        commonJump nm rm owner rest (Just (target, term.src))
    _ => pure Nothing
  where
    visible : UOpId -> ST s Bool
    visible u = do
      Just nd <- lookupST nm u
        | Nothing => pure (not (isIsolatedKind owner.kind) || isJust (parameterAt owner u))
      pure (if isIsolatedKind owner.kind then nd.home == owner.rgnId else nd.home /= ar)

tryCollapseUniformJumpSwitchST : Bound Definitions -> STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> STMap RegionId s RegionNode ->
                                 List RegionId -> FnGraph -> ST s (Maybe FnGraph)
tryCollapseUniformJumpSwitchST cap nm ps rm rq fg = firstEdit (\r => do
  Just rn <- lookupST rm r | Nothing => pure Nothing
  Just sw <- lookupST nm rn.term | Nothing => pure Nothing
  InstSwitch arms defR <- pure sw.instr | _ => pure Nothing
  Just (tgt, args) <- commonJump nm rm rn (switchTargets arms defR) Nothing | Nothing => pure Nothing
  -- Removing the switch also removes a use of its strict scrutinee.
  True <- readyValuesST nm ps cap (\_ => pure Nothing) sw.src | False => pure Nothing
  let jmpNd = (mkTermNode rn.term r args (InstJump tgt)).node
  pure (Just ({ nodes := replaceNode jmpNd fg.nodes } fg))) rq

-- Both sibling motion and argument elimination read this schedule. The
-- owner alone cannot distinguish a binding before a declaration from
-- one paid only by the caller's later continuation.
anchorsAt : STMap UOpId s (RegionId, Nat) -> RegionId -> Nat -> List UOpId -> ST s ()
anchorsAt _ _ _ [] = pure ()
anchorsAt table r pos (u :: us) = do
  insertST table u (r, pos)
  anchorsAt table r (S pos) us


-- A join moves to its sole predecessor. Sibling moves on disjoint
-- regions commute, so their edits share one SSA substitution walk.
record JoinMove where
  constructor MoveJoin
  owner, body, predR : RegionNode
  args : List UOpId

withoutLabel : RegionId -> RegionNode -> RegionNode
withoutLabel jr r = { decls $= filter (\(_, k) => k /= jr) } r

siblings : JoinMove -> Bool
siblings m = m.predR.parent == Just m.owner.rgnId && m.body.parent == Just m.owner.rgnId

data JoinStep = Searching | Moving JoinMove (List JoinMove) | Rewritten FnGraph

-- Nonlocal moves can change another candidate's ancestry. Commit them alone.
canContinue : JoinStep -> Bool
canContinue Searching = True
canContinue (Moving m _) = siblings m
canContinue (Rewritten _) = False

planMoveST : Nat -> STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> STSet RegionId s ->
             (List UOpId -> ST s Bool) ->
             RegionNode -> RegionNode -> RegionId -> RegionId -> JoinStep -> ST s JoinStep
planMoveST rLim nm rm used ready owner jrn jmpR root step = do
  let jr = jrn.rgnId
  Just jmprn <- lookupST rm jmpR | Nothing => pure step
  usedOwner <- testBitST used owner.rgnId
  usedBody <- testBitST used jr
  usedPred <- testBitST used jmpR
  ifST (jr == root || usedOwner || usedBody || usedPred) (pure step) (do
    Just jmp <- lookupST nm jmprn.term | Nothing => pure step
    -- Substitution can defer an argument past the body's first effect
    -- or erase it completely when the corresponding parameter is unused.
    True <- ready jmp.src | False => pure step
    desc <- isRgnDescendantST rLim rm jmpR jr
    let move = MoveJoin owner jrn jmprn jmp.src
        reserve = do setBitST used owner.rgnId; setBitST used jr; setBitST used jmpR
    ifST (desc || length jmp.src /= length jrn.args) (pure step) (case step of
      Searching => do reserve; pure (Moving move [])
      Moving first ms => ifST (siblings move) (do reserve; pure (Moving first (move :: ms))) (pure step)
      Rewritten _ => pure step))

-- A moved block and a threaded arm use the same simultaneous transfer.
-- Killed ids stay occupied until compaction, including in the new owner.
transferNodes : Nat -> STMap RegionId s RegionId -> STSet UOpId s -> STMap UOpId s UOpId ->
                Bool -> List UOpNode -> ST s (List UOpNode)
transferNodes nLim dest killed subst hasSub = mapListST (\nd => do
  h' <- lookupOrST dest nd.home nd.home
  False <- testBitST killed nd.nodeId | True => pure (mkUnitTombstoneNode nd.nodeId h')
  src <- ifST hasSub (remapSrcM (resolveSubstST nLim subst) nd.src) (pure (sameSrc nd.src))
  pure (relabelNode nd.nodeId h' nd src))

applyMovesST : Bound Definitions -> Bound Regions -> STMap RegionId s RegionNode -> List JoinMove -> FnGraph -> ST s FnGraph
applyMovesST nCap rCap rm moves fg = do
  let hasSub = anyList (\m => not (null m.body.args)) moves
  subst <- newSTTable nCap
  killed <- newSTBitSet nCap
  dest <- newSTTable rCap
  forEachST moves (\m => do
    let owner = withoutLabel m.body.rgnId m.owner
        predR = if owner.rgnId == m.predR.rgnId then owner else m.predR
    setBitST killed predR.term
    forEachST (zip m.body.params m.args) (\(p, a) => insertST subst p a)
    insertST dest m.body.rgnId predR.rgnId
    deleteST rm m.body.rgnId
    insertST rm owner.rgnId owner
    insertST rm predR.rgnId (appendRegion predR m.body))
  nds' <- transferNodes (S nCap.size) dest killed subst hasSub fg.nodes
  rs <- newSTVec (length fg.regions)
  forEachST fg.regions (\orig => do
    Just rn <- lookupST rm orig.rgnId | Nothing => pure ()
    parent <- case rn.parent of
      Nothing => pure Nothing
      Just p => map Just (lookupOrST dest p p)
    _ <- pushSTVec rs ({ parent := parent } rn)
    pure ())
  rgs' <- toListSTVec rs
  pure ({ nodes := nds', regions := rgs' } fg)

-- A selected arm must belong to just one predecessor. Keep both rows
-- from that match, so committing it cannot select a different exit.
record JMatch where
  constructor MkJMatch
  incoming, selected : RegionNode
  sid, cid : Nat
  flds : Slots UOpId

tryThreadKnownConJoinST : Nat -> Bound Definitions -> Bound Regions -> STMap UOpId s UOpNode ->
                          STMap RegionId s RegionNode -> STSet RegionId s ->
                          RegionId -> RegionNode -> List RegionId -> FnGraph -> ST s (Maybe FnGraph)
tryThreadKnownConJoinST rLim nCap rCap nm rm reachBits ownerR body jrs fg = do
  let jr = body.rgnId
  False <- pure (jr == fg.root) | True => pure Nothing
  ([arg], []) <- pure (body.args, body.decls) | _ => pure Nothing
  Just sw <- lookupST nm body.term | Nothing => pure Nothing
  (TSum _, InstSwitch arms defR, [tagId]) <- pure (arg.argTy, sw.instr, sw.src) | _ => pure Nothing
  Just tag <- lookupST nm tagId | Nothing => pure Nothing
  True <- pure (tag.op == OpTag && tag.src == [arg.argId] && body.stmts == [tagId]
              && not (anyList (\nd => nd.nodeId /= body.term && elem tagId nd.src) fg.nodes))
    | False => pure Nothing
  used <- newSTBitSet rCap
  Just matches <- mapStrictST (\pred => do
    False <- isRgnDescendantST rLim rm pred jr | True => pure Nothing
    Just incoming <- lookupST rm pred | Nothing => pure Nothing
    Just jump <- lookupST nm incoming.term | Nothing => pure Nothing
    [u] <- pure jump.src | _ => pure Nothing
    Just (sid, cid, fields) <- findKnownConST rLim nm rm pred u | Nothing => pure Nothing
    let arm = dispatch (cast cid) arms defR
    False <- testBitST used arm | True => pure Nothing
    Just selected <- lookupST rm arm | Nothing => pure Nothing
    True <- pure (arm /= fg.root && null selected.args) | False => pure Nothing
    setBitST used arm
    pure (Just (MkJMatch incoming selected sid cid (slotsOf fields)))) jrs | Nothing => pure Nothing
  children <- buildChildRgnTblST False fg.regions
  owners <- newSTTable rCap
  forEachST matches (\m => do
    subs <- collectSubtreeRegionsST rCap children m.selected.rgnId
    forEachST subs (\sr => insertST owners sr m))
  subst <- newSTTable nCap
  killed <- newSTBitSet nCap
  changed <- newSTRef False
  True <- allListST (\nd => do
    True <- pure (nd.nodeId /= tagId && elem arg.argId nd.src) | False => pure True
    True <- testBitST reachBits nd.home | False => pure True
    Just m <- lookupST owners nd.home | Nothing => pure False
    (InstField sid cid k, [_]) <- pure (nd.instr, nd.src) | _ => pure False
    True <- pure (sid == m.sid && cid == m.cid) | False => pure False
    Just rep <- pure (slotAt k m.flds) | Nothing => pure False
    insertST subst nd.nodeId rep
    setBitST killed nd.nodeId
    writeSTRef changed True
    pure True) fg.nodes | False => pure Nothing
  setBitST killed tagId
  setBitST killed body.term
  dest <- newSTTable rCap
  merged <- newSTTable rCap
  insertST dest jr ownerR
  forEachST matches (\m => do
    insertST dest m.selected.rgnId m.incoming.rgnId
    insertST merged m.incoming.rgnId m.selected
    setBitST killed m.incoming.term)
  hasSub <- readSTRef changed
  nodes <- transferNodes (S (length fg.nodes)) dest killed subst hasSub fg.nodes
  regions <- newSTVec (length fg.regions)
  forEachST fg.regions (\r => do
    False <- pure (r.rgnId == jr) | True => pure ()
    False <- testBitST used r.rgnId | True => pure ()
    parent <- traverse (\p => lookupOrST dest p p) r.parent
    let rn = { parent := parent } r
        owner = if r.rgnId == ownerR then withoutLabel jr rn else rn
    arm <- lookupST merged r.rgnId
    let joined = maybe owner (appendRegion owner) arm
    stmts <- ifST hasSub (filterListST (\u => map not (containsST subst u)) joined.stmts) (pure joined.stmts)
    ignore (pushSTVec regions (retainBindings joined stmts)))
  pure (Just ({ nodes := nodes, regions := !(toListSTVec regions) } fg))


-- Only a binding visible in the strict parent may replace a join argument
-- across all incoming transfers. A jump never proves its own scope.
visibleAtJoin : STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> List RegionNode ->
                UOpId -> Maybe RegionId -> ST s Bool
visibleAtJoin nm rm path u start = do
  n <- lookupST nm u
  let go : List RegionNode -> Maybe RegionId -> ST s Bool
      go [] _ = pure False
      go _ Nothing = pure False
      go (_ :: rest) (Just k) = do
        Just r <- lookupST rm k | Nothing => pure False
        let here = case n of
              Nothing => isJust (parameterAt r u)
              Just nd => nd.home == k
        if here then pure True else if isIsolatedKind r.kind then pure False else go rest r.parent
  go path start

-- Forward the same actual or split a known product. Only the edited
-- argument changes. Every surviving argument keeps its mode.
tryUnboxJoinParamST : Nat -> Bound Definitions -> STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> STMap RegionId s RegionNode ->
                      STSet RegionId s -> STMap UOpId s (RegionId, Nat) -> Nat -> RegionNode ->
                      List RegionId -> FnGraph -> ST s (Maybe FnGraph)
tryUnboxJoinParamST rLim cap nm ps rm reachBits anchors cut body jrs fg = do
  let jr = body.rgnId
  Just jumps <- mapStrictST jump jrs | Nothing => pure Nothing
  True <- pure (length jumps >= 2) | False => pure Nothing
  result <- newSTRef (the (Maybe FnGraph) Nothing)
  slot <- newSTRef (the Nat 0)
  rows <- newSTRef (map (.src) jumps)
  forEachST body.args (\a => do
    Nothing <- readSTRef result | Just _ => pure ()
    k <- readSTRef slot
    writeSTRef slot (S k)
    Just column <- map (traverse next) (readSTRef rows) | Nothing => pure ()
    let (actuals, rest) = unzip column
    writeSTRef rows rest
    x :: xs <- pure actuals | [] => pure ()
    same <- ifST (all (== x) xs) (visibleAtJoin nm rm fg.regions x body.parent) (pure False)
    ifST same (do
      -- Ancestors of the owner supply the same environment on all
      -- incoming jumps. Its own statement prefix stops at declaration,
      -- even for an anchored scalar buried in a larger recipe.
      ready <- readyValuesST nm ps cap (\u => do
        Just (r, pos) <- lookupST anchors u | Nothing => pure Nothing
        pure (Just (Just r /= body.parent || pos < cut))) [x]
      whenST ready (do
        let rename = \u => if u == a.argId then x else u
            change = \n => if n.instr == InstJump jr
                           then (mkTermNode n.nodeId n.home (map rename (removeAt k n.src)) (InstJump jr)).node
                           else withNodeSrc n (remapSrc rename n.src)
            next = { args $= removeAt k } body
        writeSTRef result (Just ({ nodes $= map change, regions $= replaceRegion next } fg))))
      (do TSum sid <- pure a.argTy | _ => pure ()
          False <- pure (a.argMode == Unique) | True => pure ()
          Just cells <- mapStrictST (\(r,u) => findKnownConST rLim nm rm r u) (zip jrs actuals)
            | Nothing => pure ()
          (_, cid, fields) :: _ <- pure cells | [] => pure ()
          let width = length fields
          True <- pure (width > 0 && width <= 4 && length body.args + width <= 9 &&
                        all (\(s,c,fs) => s == sid && c == cid && length fs == width) cells)
            | False => pure ()
          Just tys <- mapStrictST (lookupValueTyST nm ps) fields | Nothing => pure ()
          let args = freshArgs cap (map (\t => (t, Owned)) tys)
          refs <- filterListST (\n => ifST (elem a.argId n.src) (testBitST reachBits n.home) (pure False)) fg.nodes
          True <- pure (not (null refs) && all (projection sid cid width) refs) | False => pure ()
          -- This candidate has committed. The next iteration rebuilds
          -- the index, so the current one can hold the rewritten rows.
          subst <- newSTTable cap
          erased <- newSTBitSet cap
          forEachST refs (\n => do
            setBitST erased n.nodeId
            case n.instr of
              -- Every projection was checked against the width of `args`.
              InstField _ _ i => whenJustST (nthList i args) (insertST subst n.nodeId . argId)
              _ => insertST nm n.nodeId (knownTag n cid))
          forEachST (zip jumps cells) (\(n, (_, _, fs)) =>
            insertST nm n.nodeId (mkTermNode n.nodeId n.home (spliceReplace k fs n.src) (InstJump jr)).node)
          nodes <- mapListST (\n => do
            Nothing <- lookupST subst n.nodeId | Just _ => pure (mkUnitTombstoneNode n.nodeId n.home)
            next <- lookupOrST nm n.nodeId n
            ss <- remapSrcM (\u => lookupOrST subst u u) next.src
            pure (withNodeSrc next ss)) fg.nodes
          regions <- mapListST (\r => do
            ss <- filterListST (\u => map not (testBitST erased u)) r.stmts
            let next = retainBindings r ss
            pure (if r.rgnId == jr then { args $= spliceReplace k args } next else next)) fg.regions
          writeSTRef result (Just ({ nodes := nodes, regions := regions } fg))))
  readSTRef result
  where
    next : List UOpId -> Maybe (UOpId, List UOpId)
    next [] = Nothing
    next (x :: xs) = Just (x, xs)

    jump : RegionId -> ST s (Maybe UOpNode)
    jump k = do
      Just r <- lookupST rm k | Nothing => pure Nothing
      lookupST nm r.term

    projection : Nat -> Nat -> Nat -> UOpNode -> Bool
    projection sid cid width n = case (n.instr, n.src) of
      (InstTag, [_]) => True
      (InstField s c i, [_]) => sid == s && cid == c && i < width
      _ => False

||| Simplify joins to fixpoint: (1) uniform-jump switch collapse,
||| (2) single-predecessor join inlining, (3) injective known-constructor join
||| threading, and (4) uniform-arg & product-constructor join unboxing.
simplifyJoinsST : FnGraph -> ST s (FnGraph, Nat)
simplifyJoinsST fg0 =
  ifST (not (anyList (\nd => nd.op == OpJump) fg0.nodes))
    (pure (fg0, 0))
    (do gRef   <- newSTRef fg0
        cntRef <- newSTRef (the Nat 0)
        let work = foldl (\n, r => S (n + length r.args)) (length fg0.nodes) fg0.regions
        whileFuelST (S work) (do
          g <- readSTRef gRef
          let rLim = S (length g.regions)
              rCap = regionCapacity g
              nCap = definitionCapacity g
          nm <- loadNodeTblST g.nodes
          ps <- argumentTableST nCap g.regions
          rm <- loadRgnTblST g.regions
          rq <- collectReachableRegionsST rCap nm rm g.root
          m1 <- tryCollapseUniformJumpSwitchST nCap nm ps rm rq g
          case m1 of
            Just g1 => do writeSTRef gRef g1; modifySTRef cntRef S; pure True
            Nothing => do
              reachBits <- newSTBitSet rCap
              forEachST rq (setBitST reachBits)
              anchors <- newSTTable nCap
              jMap <- newSTTable rCap
              forEachST (reverse rq) (\r => do
                mr <- lookupST rm r
                whenJustST mr (\rn => do
                  anchorsAt anchors r 0 rn.stmts
                  mt <- lookupST nm rn.term
                  whenJustST mt (\tn =>
                    case tn.instr of
                      InstJump j => modifyST jMap j (\cur => Just (r :: fromMaybe [] cur))
                      _ => pure ())))
              stepRef <- newSTRef Searching
              used <- newSTBitSet rCap
              -- A single predecessor absorbs the body at its own terminator.
              -- Every scheduled input visible to that jump has already run,
              -- including bindings inherited from the enclosing scope.
              let ready = readyValuesST nm ps nCap (\u => do
                    home <- lookupST anchors u
                    pure (map (const True) home))
              forEachST rq (\ownerR => do
                step <- readSTRef stepRef
                whenST (canContinue step) (do
                  Just rn <- lookupST rm ownerR | Nothing => pure ()
                  forEachST rn.decls (\(cut, jr) => do
                    cur <- readSTRef stepRef
                    whenST (canContinue cur) (do
                      Just target <- lookupST rm jr | Nothing => pure ()
                      RgnJoin <- pure target.kind | _ => pure ()
                      jrs <- lookupOrST jMap jr []
                      case (jrs, cur) of
                        ([jmpR], _) => do
                          next <- planMoveST rLim nm rm used ready rn target jmpR g.root cur
                          writeSTRef stepRef next
                        (_ :: _ :: _, Searching) => do
                          m3 <- tryThreadKnownConJoinST rLim nCap rCap nm rm reachBits ownerR target jrs g
                          case m3 of
                            Just g3 => writeSTRef stepRef (Rewritten g3)
                            Nothing => do
                              m4 <- tryUnboxJoinParamST rLim nCap nm ps rm reachBits anchors cut target jrs g
                              whenJustST m4 (\g4 => writeSTRef stepRef (Rewritten g4))
                        _ => pure ()))))
              case !(readSTRef stepRef) of
                Searching => pure False
                Rewritten g2 => do writeSTRef gRef g2; modifySTRef cntRef S; pure True
                Moving first ms => do
                  g2 <- applyMovesST nCap rCap rm (first :: ms) g
                  writeSTRef gRef g2; modifySTRef cntRef (+ S (length ms)); pure True)
        gOut <- readSTRef gRef; cnt <- readSTRef cntRef
        pure (gOut, cnt))

cleanupAfterInlineST : STInlineEnv s -> FnGraph -> ST s (FnGraph, Nat, Nat)
cleanupAfterInlineST env fg = do
  (g1, mCnt) <- inlineNonEscapingMemosST (InlinedBody fg ())
  (g1b, _)   <- ifConvertPureSwitchesST g1
  (g2, j1)   <- simplifyJoinsST g1b
  (g3, _)    <- foldLocalST (LocalFields env.sumTbl) (InlinedBody g2 ())
  (g4, _)    <- foldLocalST LocalSwitches (InlinedBody g3 ())
  (g4b, _)   <- ifConvertPureSwitchesST g4
  (g5, j2)   <- simplifyJoinsST g4b
  (g6, _)    <- collapseBoolSwitchesST g5
  pure (settleInline (InlinedBody g6 ()), mCnt, j1 + j2)

-- A retained constructor keeps its fields shared. Substituting a field
-- into a remaining unique call would hide the parent from ownership analysis.
preserveFieldOwners : STInlineEnv s -> BodyIndex s -> UOpNode -> UOpId ->
                      Maybe (PeelPlan UOpId) -> ST s (Maybe (PeelPlan UOpId))
preserveFieldOwners env caller site arg plan@(Just (MkPeelPlan fields@(_ :: _) nodes _)) = do
  let exposed : Ty -> UOpId -> Bool
      exposed (TSum _) u = any ((== u) . fst) fields
      exposed _ _ = False
  forwards <- anyListST (\nd => case directCall nd of
    Just ct => do
      Just target <- graphAt env ct.callee | Nothing => pure True
      pure (passesToUniqueParam exposed target.params nd.src)
    _ => pure False) nodes
  ifST forwards (do
    unique <- onlyReader caller arg site.nodeId
    pure (if unique then plan else Nothing)) (pure plan)
preserveFieldOwners _ _ _ _ plan = pure plan

data Expansion = Body Bool | Arm Nat RegionId (PeelPlan UOpId)

bound : BodyIndex s -> RegionNode -> UOpId -> ST s Bool
bound scope root u = do
  Just v <- indexedNode scope u | Nothing => pure (isJust (parameterAt root u))
  pure (not (floatingRecipe v))

-- Only the discriminant may be pending. In a verified graph every other
-- non-recipe at this tail site is an already executed binding. Replacing
-- the call by the switch demands the same closure at the same point.
closesCycle : BodyIndex s -> FnGraph -> FnGraph -> UOpNode ->
              SwitchInput -> Maybe UOpId -> ST s Bool
closesCycle scope caller cal n (ForwardTo _ fn) (Just key) = do
  True <- pure (n.op == OpTailCall && fn == caller.fnId) | False => pure False
  True <- pure (count (== key) n.src == 1) | False => pure False
  Just root <- indexedRegion scope caller.root | Nothing => pure False
  True <- onlyCallerSite scope cal.fnId | False => pure False
  allListST (\u => if u == key then pure True else bound scope root u) n.src
closesCycle _ _ _ _ _ _ = pure False

-- A permutation can close a recursive edge even when several arms use
-- the same forwarding body. Every operand must already be bound, since
-- reordering a pending recipe could change the first strict demand.
forwardsArgs : BodyIndex s -> FnGraph -> FnGraph -> UOpNode -> ST s Bool
forwardsArgs scope caller cal site = do
  [r] <- pure cal.regions | _ => pure False
  False <- pure (case r.stmts of _ :: _ :: _ => True; _ => False) | True => pure False
  Just term <- pure (lookupNode r.term cal.nodes) | Nothing => pure False
  True <- pure (term.instr == InstTailCall caller.fnId && null r.decls &&
                caller.retTy == cal.retTy && all (\a => a.argMode /= Unique) r.args)
    | False => pure False
  Just root <- indexedRegion scope caller.root | Nothing => pure False
  Just from <- pure (forward r.stmts (SM.fromList (map (\a => (a.argId,argSpec a)) r.args)))
    | Nothing => pure False
  True <- pure (bijection from term.src root.args) | False => pure False
  allListST (bound scope root) site.src
  where
    -- An immutable update and its literal operands stay at this exact
    -- tail site. It replaces one input slot and must itself be used once.
    forward : List UOpId -> SM.SortedMap UOpId (Ty, OwnershipMode) ->
              Maybe (SM.SortedMap UOpId (Ty, OwnershipMode))
    forward [] slots = Just slots
    forward [u] slots = do
      n <- lookupNode u cal.nodes
      InstExtCall (BuiltinCall sym) <- pure n.instr | _ => Nothing
      let s = builtinExtSym sym
      True <- pure (immutableLeaf n.ty && canEliminate s.effects && all ((== Borrow) . snd) s.params)
        | False => Nothing
      let literal = \v => case map (.instr) (lookupNode v cal.nodes) of
            Just (InstConst _) => True
            _ => False
      [x] <- pure (filter (not . literal) n.src) | _ => Nothing
      True <- pure (SM.lookup x slots == Just (n.ty, Owned)) | False => Nothing
      pure (SM.insert u (n.ty, Owned) (SM.delete x slots))
    forward _ _ = Nothing

    bijection : SM.SortedMap UOpId (Ty, OwnershipMode) -> List UOpId -> List BlockArg -> Bool
    bijection rest [] [] = null rest
    bijection rest (u :: us) (a :: args) =
      SM.lookup u rest == Just (argSpec a) && bijection (SM.delete u rest) us args
    bijection _ _ _ = False

-- A projection followed by construction can expose a copy of an intact
-- record. Each exclusive input must be fresh here and have exactly one
-- use, including duplicate occurrences at this site. Keep the original
-- proof root and move no pending computation into the consumer.
unpackFresh : BodyIndex s -> FnGraph -> FnGraph -> UOpNode -> ST s Bool
unpackFresh scope caller cal site = do
  [r] <- pure cal.regions | _ => pure False
  True <- pure (any uniqueSumArg r.args && all recordStep cal.nodes) | False => pure False
  Just root <- indexedRegion scope caller.root | Nothing => pure False
  allListST (input root) (zip r.args site.src)
  where
    recordStep : UOpNode -> Bool
    recordStep n = case n.instr of
      InstField _ _ _ => True
      InstCon _ _ FreshCell => True
      InstReturn => True
      _ => False

    input : RegionNode -> (BlockArg, UOpId) -> ST s Bool
    input root (p,u) = case p.argMode of
      Unique => do
        Just n <- indexedNode scope u | Nothing => pure False
        InstCon _ _ FreshCell <- pure n.instr | _ => pure False
        True <- pure (n.home == site.home) | False => pure False
        onlyReader scope u site.nodeId
      _ => bound scope root u

-- Expose an immediate consumer only when it observes the components of
-- one fresh result. Its original proof root stays in the environment.
unpackResult : STInlineEnv s -> BodyIndex s -> FnGraph -> FnGraph -> RegionNode -> UOpNode -> ST s Bool
unpackResult env scope caller cal r site = do
  True <- pure (all (\b => elem b.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) cal.regions)
    | False => pure False
  [(p, u)] <- pure (filter (\(p,_) => p.argMode == Unique) (zip r.args site.src)) | _ => pure False
  Just producer <- indexedNode scope u | Nothing => pure False
  InstCall _ <- pure producer.instr | _ => pure False
  True <- pure (producer.home == site.home) | False => pure False
  Just (_, _, info, _) <- calleeAt env caller producer (\_, _ => pure ()) | Nothing => pure False
  Just key <- pure (carriedProduct info) | Nothing => pure False
  Just body <- indexedRegion scope site.home | Nothing => pure False
  True <- pure (take 1 (reverse body.stmts) == [u]) | False => pure False
  True <- onlyCallerSite scope cal.fnId | False => pure False
  True <- onlyReader scope u site.nodeId | False => pure False
  Just root <- indexedRegion scope caller.root | Nothing => pure False
  let established = \v => if isJust (parameterAt body v) then pure True else bound scope root v
  True <- allListST established (producer.src ++ site.src) | False => pure False
  let uses = filter (\n => elem p.argId n.src) cal.nodes
      projection = \n => case n.instr of
        InstField s c _ => n.home == r.rgnId && key == (s,c)
        _ => False
  pure (not (null uses) && all projection uses)

-- Whole-body admissibility (legality) is checked once purely from body,
-- effect, scope, ownership, and use facts — never from spelling, profile, or
-- size. Erased 0-quantity proofs make illegal transitions unrepresentable
-- with zero runtime traversal or wrapper overhead.
0 LegalOp : OpClass -> Type
LegalOp HardBlocked = Void
LegalOp _           = ()

0 LegalUse : UniqueUse -> Type
LegalUse ConsumesUnique = Void
LegalUse _              = ()

data Admitted : (0 op : OpClass) -> (0 u : UniqueUse) -> (0 ex : Bool) ->
                (0 ret : Bool) -> (0 cnt : Nat) -> Type where
  AdmitRetire : (0 _ : LegalOp op) -> (0 _ : LegalUse u) -> (0 _ : ex = True) ->
                (softTail : Bool) -> Admitted op u ex False 1
  AdmitCopy   : (0 _ : LegalOp op) -> (0 _ : LegalUse u) -> (0 _ : ex = True) ->
                Admitted op u ex ret cnt

0 admittedSound : Admitted op u ex ret cnt -> (LegalOp op, LegalUse u, ex = True)
admittedSound (AdmitRetire o u e _) = (o, u, e)
admittedSound (AdmitCopy o u e)     = (o, u, e)

admitClean : (0 _ : LegalOp op) -> (0 _ : LegalUse u) -> Bool ->
             ScopeShape -> (tail, ret : Bool) -> (cnt : Nat) ->
             Either OptDeclineReason (Admitted op u True ret cnt)
admitClean _   _   _     HasScopedArgs False _     _ = Left DeclInlineHasJoin
admitClean _   _   _     HasJoins      False True  _ = Left DeclInlineRetained
admitClean okO okU _     HasJoins      False False _ = Right (AdmitCopy okO okU Refl)
admitClean okO okU _     _             _     False 1 = Right (AdmitRetire okO okU Refl False)
admitClean okO okU _     _             _     False _ = Right (AdmitCopy okO okU Refl)
admitClean okO okU True  _             _     True  _ = Right (AdmitCopy okO okU Refl)
admitClean okO okU False _             True  True  _ = Right (AdmitCopy okO okU Refl)
admitClean _   _   False _             False True  _ = Left DeclInlineRetained

admitOp : (op : OpClass) -> (0 _ : LegalUse u) -> (ex : Bool) ->
          ScopeShape -> (tail, ret : Bool) -> (cnt : Nat) ->
          Either OptDeclineReason (Admitted op u ex ret cnt)
admitOp HardBlocked  _   _     _  _    _     _ = Left DeclInlineSingleUseBlock
admitOp _            _   False _  _    _     _ = Left DeclInlineNoExitVal
admitOp SoftBlocked  okU True  _  True False 1 = Right (AdmitRetire () okU Refl True)
admitOp SoftBlocked  _   True  _  _    _     _ = Left DeclInlineHasBlockOp
admitOp SingleDelay  okU True  _  _    False _ = Right (AdmitCopy () okU Refl)
admitOp SingleDelay  _   True  _  _    True  _ = Left DeclInlineRetained
admitOp NonLeafClean okU True  sc tail ret   c = admitClean () okU False sc tail ret c
admitOp LeafClean    okU True  sc tail ret   c = admitClean () okU True  sc tail ret c

admitWholeBody : (info : FnInlineInfo) -> (tail, ret : Bool) -> (cnt : Nat) ->
                 Either OptDeclineReason (Admitted info.opClass info.uniqueUse info.hasExitVal ret cnt)
admitWholeBody (MkFnInlineInfo HardBlocked _ _ _ _ _ _ _ _ _ _) _ _ _ = Left DeclInlineSingleUseBlock
admitWholeBody (MkFnInlineInfo _ _ ConsumesUnique _ _ _ _ _ _ _ _) _ _ _ = Left DeclInlineRetained
admitWholeBody (MkFnInlineInfo op sc NoUnique _ ex _ _ _ _ _ _) t r c = admitOp op () ex sc t r c
admitWholeBody (MkFnInlineInfo op sc Preserved _ ex _ _ _ _ _ _) t r c = admitOp op () ex sc t r c
admitWholeBody (MkFnInlineInfo op sc (Carries _ _) _ ex _ _ _ _ _ _) t r c = admitOp op () ex sc t r c
admitWholeBody (MkFnInlineInfo op sc WrapsSelf _ ex _ _ _ _ _ _) t r c = admitOp op () ex sc t r c
admitWholeBody (MkFnInlineInfo op sc Forwarded _ ex _ _ _ _ _ _) t r c = admitOp op () ex sc t r c

-- Profitability / cost over an already-checked `Admitted` witness.
priceWholeBody : (info : FnInlineInfo) -> (tail, ret : Bool) ->
                 (cnt, cNodes, cRgns : Nat) -> (hotCaller, hotEdge : Bool) ->
                 Admitted info.opClass info.uniqueUse info.hasExitVal ret cnt ->
                 Either OptDeclineReason (Expansion, Bool)
-- The retained tail must expose the same ownership transfer to Perceus
-- regardless of unrelated uses and caller profile.
priceWholeBody (MkFnInlineInfo LeafClean SingleRegion WrapsSelf RootReturn True _ _ _ _ _ _)
               True True _ _ _ _ _ (AdmitCopy _ _ _) = Right (Body False, False)
priceWholeBody info tail ret cnt cNodes cRgns hotCaller hotEdge adm =
  let fits = (cNodes <= 256 && cRgns <= 16) || (tail && hotCaller && cNodes <= 384 && cRgns <= 32)
      small = info.nodeCount <= 48 && info.rgnCount <= 4
      retTailOk = ret && tail && fits && info.rgnCount <= 8 && info.nodeCount <= 48
                  && (cnt == 1 || (case info.uniqueUse of
                       Forwarded => cnt <= 4
                       _ => False))
      copyOk = (info.isLeafTiny1Rgn && (tail || info.rootStmts <= 16 || cnt <= 16)) || retTailOk
               || (case (info.opClass, info.scopeShape, info.rootShape) of
                    (LeafClean, TreeRegions, _) =>
                      isLeafPreserved info.uniqueUse && info.rgnCount >= 2 && info.rgnCount <= 8
                      && info.nodeCount <= 40 && (tail || info.hasMemoForce || cnt <= 16 || info.nodeCount <= 32)
                    (SingleDelay, _, _) => info.nodeCount <= 12
                    (_, _, RootTrivialTail) => info.nodeCount <= 8 && (not ret || (tail && fits))
                    (_, SingleRegion, RootReturn) =>
                      not ret && info.rootStmts <= 2 && info.nodeCount <= 8 && cnt <= 4 && (tail || fits)
                    _ => False)
      hotOk = hotEdge && cNodes <= 384 && cRgns <= 24 && info.rgnCount <= 20 && info.nodeCount <= 128 && (not ret || tail)
      tooBig = Left (case (tail, info.scopeShape) of
        (False, HasJoins) => DeclInlineHasJoin
        _ => DeclInlineMultiUseTooLarge cnt info.rgnCount info.nodeCount)
      tryCopy = \ok => if ok && copyOk then Right (Body False, False)
                       else if hotOk then Right (Body False, True) else tooBig
  in case adm of
    AdmitRetire _ _ _ True => if small || fits then Right (Body True, False) else tooBig
    AdmitRetire _ _ _ False =>
      let retireOk = if tail then small || fits else case info.scopeShape of
            SingleRegion => info.nodeCount <= 80 || fits
            TreeRegions  => info.rgnCount <= 16 && info.nodeCount <= 80
                            && ((info.nodeCount <= 24 && info.rgnCount <= 4) || fits)
            _            => False
      in if retireOk then Right (Body True, False) else tryCopy True
    AdmitCopy _ _ _ => tryCopy (case (tail, info.scopeShape) of
      (False, HasJoins) => False
      _ => True)

-- Payloads here are immutable observations of constructors, never SSA ids.
-- A join preserves a tag on unanimous arrivals. Keep all of their producer
-- rows so a later projection can ask the same question at one exact slot.
data Value = Unknown | Cells Nat Nat (List Nat)

agree : List Value -> Value
agree [] = Unknown
agree [x] = x
agree (Unknown :: _) = Unknown
agree (Cells sid cid rows :: xs) =
  case traverse compatible xs of
    Nothing => Unknown
    Just more => Cells sid cid (map fst (SM.toList (foldl add SM.empty (rows :: more))))
  where
    compatible : Value -> Maybe (List Nat)
    compatible (Cells s c rs) = if sid == s && cid == c then Just rs else Nothing
    compatible Unknown = Nothing
    add : SM.SortedMap Nat () -> List Nat -> SM.SortedMap Nat ()
    add = foldl (\seen, i => SM.insert i () seen)

record KnownArm where
  constructor DispatchAt
  site : UOpId
  operand : UOpId
  sumId : Nat
  ctorId : Nat

-- A second visit can consume only the observations just proved on this
-- snapshot. An empty list of proved calls never means "scan all calls".
data Sites = LocalCalls | Inherited (List KnownArm) (SM.SortedMap UOpId Nat)

-- Splicing can reveal further observations of the same value. Record the
-- value's tag once and discharge all reads before cleanup renumbers ids.
applyTags : Sites -> FnGraph -> (FnGraph, Bool)
applyTags LocalCalls g = (g, False)
applyTags (Inherited _ facts) g =
  let tags = SM.fromList (mapMaybe readTag g.nodes)
      live = \u => isNothing (SM.lookup u tags)
      replace = \n => maybe n (knownTag n) (SM.lookup n.nodeId tags)
  in if null tags then (g, False) else
       ({ nodes $= map replace, regions $= map (\r => retainBindings r (filter live r.stmts)) } g, True)
  where
    readTag : UOpNode -> Maybe (UOpId, Nat)
    readTag n = case (n.instr, n.src) of
      (InstTag, [v]) => map (\c => (n.nodeId, c)) (SM.lookup v facts)
      _ => Nothing

peel : STInlineEnv s -> BodyIndex s -> Maybe UOpId -> FnGraph -> RegionNode -> FnInlineInfo ->
       UOpNode -> Maybe KnownArm -> ST s (Maybe Expansion)
peel env scope key cal root info site known = do
  TagOf _ p <- pure info.switchInput | _ => pure Nothing
  Just arg <- pure key | Nothing => pure Nothing
  Just (sid, cid, fields) <- case known of
    Just arm => do
      live <- originalSite scope arg
      pure (if live && arg == arm.operand then Just (arm.sumId, arm.ctorId, Nothing) else Nothing)
    Nothing => do
      local <- indexedConstructor scope site.home arg
      pure (map (\(s,c,fields) => (s,c,Just fields)) local)
    | Nothing => pure Nothing
  Just sw <- pure (lookupNode root.term cal.nodes) | Nothing => pure Nothing
  InstSwitch arms fall <- pure sw.instr | _ => pure Nothing
  let r = dispatch (cast cid) arms fall
  candidate <- canPeelArmST cal r p sid cid fields (site.op == OpCall) False
  plan <- preserveFieldOwners env scope site arg candidate
  pure (map (Arm cid r) plan)

-- A leaf removes a direct call without adding one. It can reappear when
-- inlining another case block exposes an independent call to the same leaf.
data Progress = Stable | FewerCalls | Expanded

record Sweep (0 s : Type) where
  constructor Scanning
  scope : BodyIndex s
  source : FnGraph
  curNodes : STRef s Nat
  curRgns : STRef s Nat
  prior : History
  history : STRef s History
  changed : STRef s Progress

visit : STInlineEnv s -> Sweep s -> Maybe KnownArm -> UOpId -> ST s ()
visit env sweep arm u = do
  Just n <- indexedNode sweep.scope u | Nothing => pure ()
  let caller = sweep.source
      tail = n.op == OpTailCall
      recordAt = \nm => emitOptNoteST env.optNotes PassInline caller.fnName (SubjCallee nm)
  Just (cal, root, info, key) <- calleeAt env caller n (\nm => recordAt nm . OptDeclined) | Nothing => pure ()
  let ci = cal.fnId
      note = recordAt cal.fnName
  True <- originalSite sweep.scope u | False => pure ()
  count <- lookupOrST env.callCountTbl ci 0
  retained <- testBitST env.retained ci
  cNodes <- readSTRef sweep.curNodes
  cRgns  <- readSTRef sweep.curRgns
  let wholeRes = admitWholeBody info tail retained count
                 >>= priceWholeBody info tail retained count cNodes cRgns
                       (fnHotness env.profile caller.fnName == HotHint)
                       (isHotCallEdge env.profile caller.fnName cal.fnName)
      notHard = case info.opClass of
        HardBlocked => False
        _ => True
  (mChoice, hotBoosted) <- ifST (retained && not env.allowRetained) (pure (Nothing, False)) $ case arm of
    Just _ => map (\x => (x, False)) (peel env sweep.scope key cal root info n arm)
    Nothing =>
      case wholeRes of
        Right (w, False) => pure (Just w, False)
        _ => do
          forward <- ifST (tail && not retained) (do
            True <- closesCycle sweep.scope caller cal n info.switchInput key
              | False => forwardsArgs sweep.scope caller cal n
            pure True) (pure False)
          rebuild <- ifST (tail && retained && count == 1)
                       (unpackFresh sweep.scope caller cal n) (pure False)
          unpack <- ifST (tail && retained && not rebuild && notHard)
                     (unpackResult env sweep.scope caller cal root n) (pure False)
          split <- case (tail, carriedProduct info) of
            (False, Just ctor) => do
              Just root <- indexedRegion sweep.scope caller.root | Nothing => pure False
              True <- allListST (bound sweep.scope root) n.src | False => pure False
              onlyFields sweep.scope n ctor
            _ => pure False
          ifST (forward || rebuild || unpack || split) (pure (Just (Body False), False)) $
            map (maybe (case wholeRes of
                          Right (hp, True) => (Just hp, True)
                          _ => (Nothing, False)) (\p => (Just p, False)))
                (peel env sweep.scope key cal root info n Nothing)
  Just choice <- pure mChoice
    | Nothing => note (OptDeclined (if retained && not env.allowRetained then DeclInlineRetained
                   else either id (const (DeclInlineMultiUseTooLarge count info.rgnCount info.nodeCount)) wholeRes))
  let label = (ci, case choice of
        Body _ => Nothing
        Arm c _ _ => Just c)
      leaf = case (choice, info.opClass) of
        (Body _, LeafClean) => True
        _ => False
  -- Every sibling in the snapshot sees the same history. Only a descendant
  -- exposed by this expansion can re-enter the action on a later sweep.
  ifST (leaf || isNothing (SM.lookup label sweep.prior)) (do
    mEdit <- case choice of
      Body _ => spliceAt sweep.scope cal n cal.root Nothing
      Arm _ entry plan => spliceAt sweep.scope cal n entry (Just plan)
    Just edit <- pure mEdit | Nothing => note (OptDeclined DeclInlineSpliceFailed)
    whenST retained (writeSTRef env.copiedRetained True)
    -- Moving a sole-use body preserves outgoing counts. Copies add occurrences.
    case (choice, retained) of
      (Body True, False) => do
        deleteST env.fnsTbl ci
        deleteST env.callCountTbl ci
        deleteST env.infoTbl ci
      _ => do
        decCallCountST env ci
        -- Remember a peel across plans only if it put its own callee back.
        targetsST (additions edit) (\j => do
          incCallCountST env j
          whenST (j == ci) (modifySTRef env.reentries (\m =>
            SM.insert caller.fnId (SM.insert label () (fromMaybe SM.empty (SM.lookup caller.fnId m))) m)))
    -- Once the cycle closes, do not copy the same switch into its
    -- non-recursive entry. Its call count and graph remain authoritative.
    case (info.switchInput, choice) of
      (ForwardTo _ _, Body False) => deleteST env.infoTbl ci
      _ => pure ()
    note (OptApplied (if hotBoosted then AppInlineHotBoost else case choice of
      Arm _ _ _ => AppInlinePeel
      Body _ => if tail then AppInlineTail else AppInlineCall))
    modifySTRef env.statsRef (\a => case choice of
      Arm _ _ _ => { armsPeeled $= S } a
      Body _ => if tail then { tailCallsInlined $= S } a else { callsInlined $= S } a)
    ifST leaf
      (modifySTRef sweep.changed (\p => case p of
        Stable => FewerCalls
        _ => p))
      (modifySTRef sweep.history (SM.insert label ()) >> writeSTRef sweep.changed Expanded)
    modifySTRef sweep.curNodes (+ length cal.nodes)
    modifySTRef sweep.curRgns (+ info.rgnCount)
    publish sweep.scope edit)
    (note (OptDeclined DeclInlineHistorySeen))

-- Inherited tags can fold even when there is no call to splice.
finishSweep : STInlineEnv s -> FnId -> Progress -> Sites -> FnGraph -> ST s Progress
finishSweep _ _ Stable LocalCalls _ = pure Stable
finishSweep env i progress sites f = do
  let (body, tagged) = applyTags sites f
  ifST (case progress of Stable => tagged; _ => True) (do
    targetsST body.nodes (decCallCountST env)
    (clean, m, j) <- cleanupAfterInlineST env body
    targetsST clean.nodes (incCallCountST env)
    insertST env.fnsTbl i (fresh clean)
    insertST env.infoTbl i !(classifyFnST clean)
    modifySTRef env.statsRef (\a => { memosInlined $= (+ m), joinsSimplified $= (+ j) } a)
    pure progress) (pure Stable)

-- Process every site in the snapshot, even when an earlier splice moves
-- it to a join. Only a new action can expose another set of sites.
sweepCaller : STInlineEnv s -> FnId -> STRef s History -> Sites -> ST s Progress
sweepCaller env i history sites = do
  Just f <- graphAt env i | Nothing => pure Stable
  True <- pure (case sites of LocalCalls => anyList isCallNode f.nodes; Inherited xs _ => not (null xs))
    | False => finishSweep env i Stable sites f
  scope <- indexBody (InlinedBody f ())
  curNodes <- newSTRef (length f.nodes)
  curRgns  <- newSTRef (length f.regions)
  prior <- readSTRef history
  changed <- newSTRef Stable
  let sweep = Scanning scope f curNodes curRgns prior history changed
  case sites of
    LocalCalls => forEachST f.regions (\r => do
      forEachST r.stmts (visit env sweep Nothing)
      visit env sweep Nothing r.term)
    Inherited atoms _ => forEachST atoms (\a => visit env sweep (Just a) a.site)
  progress <- readSTRef changed
  case progress of
    Stable => finishSweep env i Stable sites f
    _ => do
      after <- readBody scope f
      live <- case sites of
        Inherited _ facts => map (Inherited [] . SM.fromList) (filterListST (originalSite scope . fst) (SM.toList facts))
        LocalCalls => pure LocalCalls
      finishSweep env i progress live after

record Supply (0 s : Type) where
  constructor Origins
  nodes : STMap UOpId s UOpNode
  values : STMap UOpId s Value
  payloads : STVec s (Slots Value)
  arrivals : STMap UOpId s (List UOpId)

-- The inlet of a join is the simultaneous assignment on every jump,
-- including repeated uses of the same actual. Loop entry is different.
-- An unrecognised or cyclic arrival contributes Unknown, never a seed.
arrivalsAt : FnGraph -> ST s (STMap UOpId s (List UOpId))
arrivalsAt g = do
  incoming <- newSTTable emptyBound
  whenST (any (\r => r.kind == RgnJoin && not (null r.args)) g.regions) (do
    joins <- newSTTable (regionCapacity g)
    forEachST g.regions (\r => whenST (r.kind == RgnJoin) (insertST joins r.rgnId r.args))
    forEachST g.nodes (\n => do
      InstJump r <- pure n.instr | _ => pure ()
      Just args <- lookupST joins r | Nothing => pure ()
      forEachST (zip args n.src) (\(a, v) => case a.argTy of
        TSum _ => consNatMap incoming a.argId v
        _ => pure ())))
  pure incoming

-- A producer is stored once, even in a shared DAG. Projection follows
-- direct slots of that producer set without expanding other subtrees.
resolve : Supply s -> Nat -> UOpId -> ST s Value
resolve _ Z _ = pure Unknown
resolve ix (S depth) u = do
  Nothing <- lookupST ix.values u | Just v => pure v
  insertST ix.values u Unknown
  let child = resolve ix depth
  v <- case !(lookupST ix.nodes u) of
    Nothing => do
      Just inputs <- lookupST ix.arrivals u | Nothing => pure Unknown
      map agree (mapListST child inputs)
    Just n => case (matchConOrAtom n, n.instr, n.src) of
      (Just (s, c), _, []) => pure (Cells s c [])
      (Just (s, c), _, xs) => do
        fields <- mapListST child xs
        row <- pushSTVec ix.payloads (slotsOf fields)
        pure (Cells s c [row])
      (_, InstField s c k, [p]) => do
        Cells a b rows <- child p | _ => pure Unknown
        True <- pure (s == a && c == b) | False => pure Unknown
        Just projections <- mapStrictST (\i => do
          row <- readSTVec ix.payloads i
          pure (row >>= slotAt k)) rows | Nothing => pure Unknown
        pure (agree projections)
      _ => pure Unknown
  insertST ix.values u v
  pure v

-- Inlining exposes the actual environment of a recursive consumer. A
-- single outside edge establishes its initial values. The induction step
-- keeps precisely the formals preserved by every self edge, including
-- ordinary non-tail recursion. A changed slot is unknown from the outset.
inherit : FnGraph -> List Value -> STMap UOpId s Value -> ST s ()
inherit g args vs = do
  Just root <- pure (fastRootRegion g) | Nothing => pure ()
  forEachST (zip root.params args) (\(u, v) => insertST vs u v)
  forEachST g.nodes (\n => whenJustST (directCall n) (\ct => whenST (ct.callee == g.fnId) $
    forEachST (zip root.params n.src) (\(u, x) => unlessST (u == x) (deleteST vs u))))

-- Walk callers first over a frozen graph. A missing input (including a
-- backedge in a mutual component) conveys no information. Compute all
-- evidence before the first splice can change a call or renumber a node.
supplies : STInlineEnv s -> List (List FnId) -> ST s (List (FnId, Sites))
supplies env components = do
  bodies <- map (map (.graph)) (valuesNatMap env.fnsTbl)
  let d = observeCalls (MkUIRModule env.entry env.end env.sums [] bodies)
  inputs <- newSTTable env.end
  payloads <- newSTVec 0
  work <- newSTRef (the (List (FnId, Sites)) [])
  forEachST (reverse components) (\group => forEachST group (\i => do
    Just g <- graphAt env i | Nothing => pure ()
    incoming <- lookupST inputs i
    whenST (isJust incoming || anyList (isJust . matchConOrAtom) g.nodes) (do
      ns <- loadNodeTblST g.nodes
      let capacity = definitionCapacity g
      vs <- newSTTable capacity
      arrivals <- arrivalsAt g
      whenJustST incoming (\args => inherit g args vs)
      atoms <- newSTRef (the (List KnownArm) [])
      tags <- newSTRef (the (SM.SortedMap UOpId Nat) SM.empty)
      let value = resolve (Origins ns vs payloads arrivals) (S capacity.size)
          observe : UOpId -> ST s ()
          observe u = value u >>= \v => case v of
            Cells _ c _ => modifySTRef tags (SM.insert u c)
            Unknown => pure ()
      forEachST g.regions (\r => forEachST (r.stmts ++ [r.term]) (\id => do
        Just n <- lookupST ns id | Nothing => pure ()
        whenST (n.op == OpTag) (forEachST n.src observe)
        Just ct <- pure (directCall n) | _ => pure ()
        let j = ct.callee
        True <- pure (j /= g.fnId) | False => pure ()
        whenST (externalCalls d j == 1 && privateBoundary d j) (do
          pinned <- testBitST env.retained j
          unlessST pinned (do
            args <- mapListST value n.src
            whenST (any known args) (insertST inputs j args)))
        Just info <- lookupST env.infoTbl j | Nothing => pure ()
        TagOf _ _ <- pure info.switchInput | _ => pure ()
        (_, Just u) <- pure (callInputs info.switchInput n.src) | _ => pure ()
        -- A direct producer already went through the local ownership
        -- check. Never retry a rejected field substitution through tags.
        a <- lookupST ns u
        Nothing <- pure (a >>= matchConOrAtom) | Just _ => pure ()
        Cells sid cid rows <- value u | _ => pure ()
        False <- ifST (null rows) (pure False) (testBitST env.retained j) | True => pure ()
        modifySTRef tags (SM.insert u cid)
        modifySTRef atoms (DispatchAt n.nodeId u sid cid ::)))
      found <- readSTRef atoms
      -- A selected arm may read another argument that was only forwarded
      -- at the original site. Carry all invariant formals into that splice.
      unlessST (null found) (do
        Just root <- pure (fastRootRegion g) | Nothing => pure ()
        forEachST root.params observe)
      folded <- readSTRef tags
      unlessST (null found && null folded)
        (modifySTRef work ((i, Inherited (reverse found) folded) ::)))))
  readSTRef work
  where
    known : Value -> Bool
    known Unknown = False
    known _ = True

runInlinePeelST : STInlineEnv s -> List (List FnId) -> ST s ()
runInlinePeelST env components = do
  -- At most one body and one action per constructor per callee.
  let width = foldl (\n, (_, ctors) => max n (length ctors)) 0 env.sums
      actions = env.end.size * S width
      resume : FnId -> ST s (STRef s History)
      resume i = newSTRef (fromMaybe SM.empty (SM.lookup i !(readSTRef env.reentries)))
  forEachST components (\component => do
    hs <- mapListST (\i => map (i,) (resume i)) component
    -- Another member can expose a call. Each revisit spends a new action.
    whileFuelST (case hs of [_] => 1; _ => S (length hs * actions))
      (foldListST (drain (S actions)) False hs))
  forEachST !(supplies env components) (\(i, atoms) => do
    h <- resume i
    _ <- sweepCaller env i h atoms
    ignore (drain (S actions) False (i, h)))
  where
    -- A leaf sweep removes a call and adds none. Expansion resets that
    -- measure but consumes an action, even when cleanup renumbers the body.
    expand : FnId -> STRef s History -> List UOpNode -> ST s Bool
    expand _ _ [] = pure False
    expand i history (_ :: rest) = do
      case !(sweepCaller env i history LocalCalls) of
        Stable => pure False
        Expanded => pure True
        FewerCalls => expand i history rest

    drain : Nat -> Bool -> (FnId, STRef s History) -> ST s Bool
    drain Z changed _ = pure changed
    drain (S k) changed member@(i, h) = do
      Just g <- graphAt env i | Nothing => pure changed
      True <- expand i h g.nodes | False => pure changed
      drain k True member

-- Prepare every definition against the same constructor rows. Cleanup
-- changes the call graph, so only its result can supply edges to peeling.
inlineRound : OptNotesConfig -> ProfileHints -> Bool -> ConstructorPlan reg -> (List FnId, Reentries) ->
              (Program PhPostDefunc reg, InlineStats, (List FnId, Reentries), List OptNote, Bool)
inlineRound noteCfg prof allowRet plan (pinned, reentries) = runST (\s => do
  let p0 = plan.program
      order = map (.graph.fnId) p0.bodies
  j0Ref <- newSTRef {s} (the Nat 0)
  prepared <- mapListST (\f => do
    let start = maybe f fresh (denseReplacement f.graph)
    (g2, c2)  <- foldLocalST (LocalFields plan.rows) (InlinedBody start.graph ())
    (g3, j)   <- simplifyJoinsST g2
    (g3b, c3) <- ifConvertPureSwitchesST g3
    (g4, c4)  <- collapseBoolSwitchesST g3b
    modifySTRef j0Ref (+ j)
    pure (if c2 || j > 0 || c3 || c4 then fresh (settleInline (InlinedBody g4 ())) else start)) p0.bodies
  let mod = programModule (withBodies p0 p0.nextFn prepared)
  table <- the (ST s (STMap FnId s (Function PhPostDefunc p0.declared))) (newSTTable mod.nextFn)
  fixed <- newSTBitSet mod.nextFn
  edges <- callEdgesST mod
  retained <- carriersST hasUniqueSumParam mod edges
  components <- callComponentsST edges
  stats <- newSTRef ({ joinsSimplified := !(readSTRef j0Ref) } plan.stats)
  let env = MkSTInlineEnv mod.entry mod.nextFn mod.sums plan.rows p0.declared table fixed retained
              !(newSTTable mod.nextFn) !(newSTTable mod.nextFn) stats !(newOptNoteLog noteCfg) prof allowRet !(newSTRef False) !(newSTRef reentries)
  forEachST plan.fixed (\i => setBitST fixed i >> setBitST retained i)
  forEachST pinned (setBitST retained)
  -- Only originals independently root the graph. Count every occurrence
  -- from a reached body, including edges through generated workers.
  active <- newVisitWorklist mod.nextFn
  forEachST prepared (\f => do
    let i = f.graph.fnId
    insertST table i f
    whenST (within plan.originals i && !(testBitST retained i)) (ignore (pushWorklist active i)))
  drainVisitOnce active (\i => whenJustST !(graphAt env i) (\g => do
    insertST env.infoTbl i !(classifyFnST g)
    forEachST !(calleesST edges i) (\j => ignore (pushWorklist active j) >> incCallCountST env j)))
  promised <- filterListST (\i => ifST !(isVisited active i) (testBitST retained i)
    (do clearBitST retained i; deleteST table i; pure False)) order
  runInlinePeelST env components
  roots <- newVisitWorklist mod.nextFn
  pushAllWorklist roots promised
  live <- reachableST (.graph) order table roots
  mFinalRef <- newSTRef (the Nat 0)
  final <- mapListST (\f => do
    (fg1, m1) <- inlineNonEscapingMemosST (InlinedBody f.graph ())
    modifySTRef mFinalRef (+ m1)
    pure (if m1 > 0 then fresh (settleInline (InlinedBody fg1 ())) else f)) live
  mFinal <- readSTRef mFinalRef
  pure (withBodies p0 p0.nextFn final, { memosInlined $= (+ mFinal) } !(readSTRef env.statsRef),
        (promised, !(readSTRef env.reentries)), !(readOptNotesST env.optNotes), !(readSTRef env.copiedRetained)))

-- Demand discovery can change a body without specializing a constructor.
-- Always keep that linked result. Only new constructor workers need a round.
refine : OptNotesConfig -> ProfileHints -> (imports : RustRegistry) -> Bool -> Nat ->
         (List FnId, Reentries) -> ConstructorPlan imports ->
         Either InlineFailure ((m : UIRModule ** LinkedProof PhPostDefunc imports m), InlineStats, List OptNote, Bool)
refine cfg prof imports allowRet rounds pinned plan = do
  let (m, stats, next, notes, copied) = inlineRound cfg prof allowRet plan pinned
  ok <- mapFst InlineFailureAtLink (linkProgram m)
  case rounds of
    Z => Right ((programModule m ** ok), stats, notes, copied)
    S k => do
      (q ** (linked, more)) <- planWorkers cfg imports m ok
      if q.program.nextFn.size == q.originals.size
        then Right ((programModule q.program ** linked), stats, notes ++ more, copied)
        else do
          (out, later, ns, again) <- refine cfg prof imports allowRet k next q
          Right (out, combineInlineStats stats later, notes ++ more ++ ns, copied || again)

export
record Inlined (0 imports : RustRegistry) (0 cfg : OptNotesConfig) (0 prof : ProfileHints)
               (0 input : Program PhPostDefunc imports) where
  constructor Selected
  result : (m : UIRModule ** LinkedProof PhPostDefunc imports m)
  counts : InlineStats
  notes : List OptNote
  saved : Maybe (ConstructorPlan imports)

export (.inlinedModule) : Inlined imports cfg prof input -> (m : UIRModule ** LinkedProof PhPostDefunc imports m)
(.inlinedModule) = (.result)
export (.inlinedStats) : Inlined imports cfg prof input -> InlineStats
(.inlinedStats) = (.counts)
export (.inlinedNotes) : Inlined imports cfg prof input -> List OptNote
(.inlinedNotes) = (.notes)

export
runInlining : (cfg : OptNotesConfig) -> (prof : ProfileHints) -> (imports : RustRegistry) ->
              {0 p : Program PhPostDefunc imports} -> (1 job : Pipeline.Start StartInline (cfg, prof) p) ->
              (0 ok : LinkedProof PhPostDefunc imports (programModule p)) ->
              Either InlineFailure (Inlined imports cfg prof p)
runInlining cfg prof imports job ok = takeInput job (\(Given program) => do
    (plan ** (_, prior)) <- planWorkers cfg imports program ok
    (out, counts, ns, copied) <- refine cfg prof imports True 4 ([], SM.empty) plan
    let save = copied && any (hasUniqueSumParam . (.graph)) plan.program.bodies
    Right (Selected out counts (prior ++ ns) (if save then Just plan else Nothing)))

-- The selected branch must pass transition and array admission first.
-- Pinning starts afresh from the original plan under the same profile.
export
beforeRetained : {prof : ProfileHints} -> (imports : RustRegistry) ->
                 {0 input : Program PhPostDefunc imports} -> {0 done : Inlined imports cfg prof input} ->
                 (1 job : Pipeline.Start PinOriginal () done) ->
                 Either InlineFailure (Maybe (m : UIRModule ** LinkedProof PhPostDefunc imports m))
beforeRetained {prof} imports job = takeInput job (\(Given result) =>
  traverse (map Builtin.fst . refine OptNotesOff prof imports False 4 ([], SM.empty)) result.saved)
