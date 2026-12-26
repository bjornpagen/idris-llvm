-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Sealed constructor-opening witnesses, complete tail-fold coverage, and
||| verified worker lowering for closed monomorphic pipelines.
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
isSelfCall : String -> UOpNode -> Bool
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
public export
data OpenMode : OwnershipMode -> Type where
  ModeOwned  : OpenMode Owned
  ModeBorrow : OpenMode Borrow
export openMode : (m : OwnershipMode) -> Maybe (OpenMode m)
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
export
data CheckedPayload : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> (0 mode : OwnershipMode) -> (0 sid : Nat) -> (0 nd : UOpNode) -> Type where
  MkPayload : (ctorId : Nat) -> (fields : List (Ty, UOpId)) -> (0 _ : fieldsAt rows sid ctorId = Just (map Builtin.fst fields)) -> (0 _ : FreshIf fields nd sid ctorId) -> CheckedPayload rows env mode sid nd
export payloadParts : CheckedPayload rows env mode sid nd -> (Nat, List UOpId)
payloadParts (MkPayload c fs _ _) = (c, map Builtin.snd fs)
checkFresh : (rows : ConstructorRows) -> (env : TypeEnv) -> {0 m : OwnershipMode} -> OpenMode m -> (sid, c : Nat) -> (n : UOpNode) -> Nat -> (0 _ : n.instr = InstCon sid c FreshCell) -> Either (Maybe OptDeclineReason) (CheckedPayload rows env m sid n)
checkFresh rows env om sid c n uses ok with (fieldsAt rows sid c) proof rEq
  _ | Just ts = case zipExactFst ts n.src of
    Just ([] ** fe) => Right (MkPayload c [] (replace {p = \u => fieldsAt rows sid c = Just u} (sym fe) rEq) ())
    Just ((x :: xs) ** fe) => if uses /= 1 then Left (Just DeclClosMultiUseVal) else if not (all (fieldAllowed env om) ts) then Left (Just DeclClosFieldNotAllowed)
      else Right (MkPayload c (x :: xs) (replace {p = \u => fieldsAt rows sid c = Just u} (sym fe) rEq) ok)
    Nothing => Left Nothing
  _ | Nothing = Left Nothing
export checkPayload : (rows : ConstructorRows) -> (env : TypeEnv) -> {0 mode : OwnershipMode} -> OpenMode mode -> (sid : Nat) -> (n : UOpNode) -> Nat -> Either (Maybe OptDeclineReason) (CheckedPayload rows env mode sid n)
checkPayload rows env om sid n uses with (n.instr) proof insEq
  _ | InstConst (CAtom s c) = case decNat s sid of
    Yes Refl => maybe (Left Nothing) (\rOk => Right (MkPayload c [] rOk ())) (eqJust decEqTyList (fieldsAt rows sid c) [])
    No _ => Left Nothing
  _ | InstCon s c FreshCell = case decNat s sid of
    Yes Refl => checkFresh rows env om sid c n uses insEq
    No _ => Left Nothing
  _ | _ = Left Nothing

||| Sealed formal-to-actual binding. Opening forbids Unique mode by type.
public export
data ParamArg : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> Type where
  PassArg : (formal : BlockArg) -> UOpId -> ParamArg rows env
  OpenArg : (formal : BlockArg) -> (sid : Nat) -> {0 nd : UOpNode} -> (0 _ : OpenMode formal.argMode) -> CheckedPayload rows env formal.argMode sid nd -> (0 _ : formal.argTy = TSum sid) -> ParamArg rows env
argFormal : ParamArg rows env -> BlockArg
argFormal (PassArg a _) = a
argFormal (OpenArg a _ _ _ _) = a
export argShape : ParamArg rows env -> Maybe (Nat, Nat)
argShape (PassArg _ _) = Nothing
argShape (OpenArg _ sid _ (MkPayload c _ _ _) _) = Just (sid, c)
export actuals : List (ParamArg rows env) -> List UOpId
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

public export
record Worker where
  constructor AtWorker
  index : Nat
  name  : String
bindFormals : Bound Definitions -> List BlockArg -> List (ParamArg rows env) -> Maybe (List BlockArg, List (UOpId, Nat, Nat, List UOpId))
bindFormals _ [] [] = Just ([], [])
bindFormals fresh (ra :: ras) (p :: rest) = let fa = argFormal p in if fa.argId /= ra.argId || argSpec fa /= argSpec ra then Nothing else case p of
  PassArg a _ => map (\(fs, os) => (a :: fs, os)) (bindFormals fresh ras rest)
  OpenArg a sid _ (MkPayload cid pfs _ _) _ => let fs = freshArgs fresh (map (fieldSpec a.argMode) pfs) in
    map (\(mfs, mos) => (fs ++ mfs, (a.argId, sid, cid, map argId fs) :: mos)) (bindFormals (spanning (.argId) fresh fs) ras rest)
bindFormals _ _ _ = Nothing

||| Specialize a consumer directly from checked argument choices.
export specializeST : Worker -> FnGraph -> List (ParamArg rows env) -> Bool -> ST s (Either VerifyError FnGraph)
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
          Just $ if retargetSelf && isSelfCall f.fnName n1 then retargetCall n1 w.name (concatMap (\u => maybe [u] (\(_, _, _, fs) => fs) (SM.lookup u om)) n1.src) else n1) f.nodes
      rgns1 = map (\r => let r1 = retainBindings r (filter (\u => isNothing (SM.lookup u sub) && isNothing (SM.lookup u tags)) r.stmts) in if r1.rgnId == f.root then { args := formals } r1 else r1) f.regions
  (g2, _) <- foldConstSwitchesST (MkFnGraph w.name f.retTy f.root nodes1 rgns1)
  pure . Right . dceFn $ case (filter (\(u, _, _, _) => any (\n => elem u n.src) g2.nodes) opened, fastRootRegion g2) of
    (need@(_ :: _), Just r0) => let built = map (\(u, s, c, fs) => if null fs then ((mkPureNode u (TSum s) g2.root [] (InstConst (CAtom s c))).node, Nothing) else ((mkStmtNode u (TSum s) g2.root fs (InstCon s c FreshCell)).node, Just u)) need in
      { nodes := map Builtin.fst built ++ g2.nodes, regions := replaceRegion (insertBindings r0 (mapMaybe Builtin.snd built ++ r0.stmts)) g2.regions } g2
    _ => g2

-- Fuel-free well-founded key climb powering InstField descent and switch-arm lookup.
takeBy : Eq k => (a -> k) -> k -> (xs : List a) -> Maybe (a, Subset (List a) (\ys => LT (length ys) (length xs)))
takeBy _ _ [] = Nothing
takeBy key u (x :: xs) = if key x == u then Just (x, Element xs reflexive) else map (\(hit, Element rest lt) => (hit, Element (x :: rest) (LTESucc lt))) (takeBy key u xs)
climbWF : Eq k => (a -> k) -> (a -> Maybe (Either b k)) -> List a -> k -> Maybe b
climbWF key step xs = go xs (sizeAccessible xs) where
  go : (rem : List a) -> (0 _ : SizeAccessible rem) -> k -> Maybe b
  go rem (Access rec) cur = case takeBy key cur rem of
    Nothing => Nothing
    Just (hit, Element rest lt) => step hit >>= either Just (go rest (rec rest lt))
fieldDescends : List UOpNode -> UOpId -> UOpId -> Bool
fieldDescends fs tgt = isJust . climbWF (.nodeId) (\nd => if nd.op == OpField then map (\p => if p == tgt then Left () else Right p) (nthList 0 nd.src) else Nothing) fs
topArmOf : RegionId -> List RegionNode -> RegionId -> Maybe RegionId
topArmOf rootR = climbWF (.rgnId) (\rn => map (\p => if p == rootR then Left rn.rgnId else Right p) rn.parent)
safeRegion : RegionNode -> Bool
safeRegion r = elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin] && all (\a => a.argMode /= Unique && not (isStrictlyLinearTy a.argTy)) r.args

-- Ordering law, bounded field projection, and complete constructor coverage witnesses.
data OrderLaw : (0 prod : FnGraph) -> (0 cnm : String) -> (0 ns : List UOpNode) -> Type where
  ByPureProd : (0 _ : acyclicTransfers prod = True) -> (0 _ : allList (\n => isSelfCall prod.fnName n || pureStepInstr n.instr) prod.nodes = True) -> OrderLaw prod cnm ns
  ByPureStep : (0 _ : acyclicTransfers prod = True) -> (0 _ : allList (\n => n.instr == InstTailCall cnm || pureStepInstr n.instr) ns = True) -> OrderLaw prod cnm ns
toSub : (n : Nat) -> (UOpId, Nat) -> Maybe (UOpId, Subset Nat (\i => LT i n))
toSub n (u, i) = map (\lt => (u, Element i lt)) (decMaybe (isLT i n))
indexLT : (xs : List a) -> (k : Nat) -> (0 _ : LT k (length xs)) -> a
indexLT []        _     _           impossible
indexLT (x :: _)  Z     _           = x
indexLT (_ :: xs) (S k) (LTESucc p) = indexLT xs k p
data StepArm : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 cnm : String) -> (0 cid : Nat) -> (0 ts : List Ty) -> Type where
  MkStep : (armR : RegionId) -> (recField : Nat) -> (0 _ : nthList recField ts = Just (TSum sid)) -> (0 _ : fieldsAt rows sid cid = Just ts) -> List (UOpId, Subset Nat (\i => LT i (length ts))) -> (ns : List UOpNode) -> List RegionId -> BoolDec (allList (\n => n.instr == InstTailCall cnm || pureStepInstr n.instr) ns) -> StepArm rows sid cnm cid ts
data CoveredCtors : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 cnm : String) -> (0 cid : Nat) -> (0 hasRec : Bool) -> (0 cs : List (List Ty)) -> Type where
  CovNil  : CoveredCtors rows sid cnm cid False []
  CovBase : {0 ts : List Ty} -> (0 _ : fieldsAt rows sid cid = Just ts) -> CoveredCtors rows sid cnm (S cid) h rem -> CoveredCtors rows sid cnm cid h (ts :: rem)
  CovRec  : {0 ts : List Ty} -> StepArm rows sid cnm cid ts -> CoveredCtors rows sid cnm (S cid) h rem -> CoveredCtors rows sid cnm cid True (ts :: rem)
data FoundStep : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 cnm : String) -> (0 cid : Nat) -> Type where
  AtStep : {0 ts : List Ty} -> StepArm rows sid cnm cid ts -> FoundStep rows sid cnm cid
lookupRec : (cur, cid : Nat) -> CoveredCtors rows sid cnm cur h cs -> Maybe (FoundStep rows sid cnm cid)
lookupRec _ _ CovNil = Nothing
lookupRec cur cid (CovBase _ rest) = lookupRec (S cur) cid rest
lookupRec cur cid (CovRec arm rest) = case decNat cur cid of
  Yes Refl => Just (AtStep arm)
  No _ => lookupRec (S cur) cid rest
export
data FoldWitness : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 cnm : String) -> Type where
  MkFoldWitness : (slotIdx : Nat) -> {0 cs : List (List Ty)} -> CoveredCtors rows sid cnm 0 True cs -> FoldWitness rows sid cnm

||| Recognize a closed monomorphic tail-fold over one owned sum parameter, proving
||| complete constructor coverage and schema agreement once.
export foldSlotST : (rows : ConstructorRows) -> (f : FnGraph) -> RegionNode -> List UOpNode -> ST s (Maybe (sid : Nat ** FoldWitness rows sid f.fnName))
foldSlotST rows f root allSelfs = do
  [tagId] <- pure root.stmts | _ => pure Nothing
  True <- pure (null root.decls && all (\a => a.argMode == Owned) root.args && all safeRegion f.regions) | False => pure Nothing
  let (mTag, mSw, tUses, rSrcs) = foldl (\(mt, ms, tu, rs), n => (if n.nodeId == tagId then Just n else mt, if n.nodeId == root.term then Just n else ms, if elem tagId n.src then S tu else tu, if n.home == f.root && n.nodeId /= tagId then n.src :: rs else rs)) (the (Maybe UOpNode, Maybe UOpNode, Nat, List (List UOpId)) (Nothing, Nothing, 0, [])) f.nodes
  (Just tagN, Just swN) <- pure (mTag, mSw) | _ => pure Nothing
  (InstTag, [x], InstSwitch arms defR, [sc]) <- pure (tagN.instr, tagN.src, swN.instr, swN.src) | _ => pure Nothing
  Just (slotIdx, MkBlockArg _ (TSum sid) Owned) <- pure (parameterAt root x) | _ => pure Nothing
  Just ctors <- pure (SM.lookup sid rows) | Nothing => pure Nothing
  True <- pure (sc == tagId && tUses == 1 && not (any (elem x) rSrcs) && acyclicTransfers f) | False => pure Nothing
  Just grouped <- pure (traverse (\c => map (\ar => (ar, c)) (topArmOf f.root f.regions c.home)) allSelfs) | Nothing => pure Nothing
  let rMap = SM.fromList (map (\r => (r.rgnId, r)) f.regions)
      selfsByArm = foldl (\m, (ar, c) => SM.insert ar (c :: fromMaybe [] (SM.lookup ar m)) m) (the (SM.SortedMap RegionId (List UOpNode)) SM.empty) grouped
      build : (cid : Nat) -> (cs : List (List Ty)) -> ST s (Maybe (h : Bool ** CoveredCtors rows sid f.fnName cid h cs))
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
            Just (rf :: moreRf) <- pure (traverse (\c => if c.instr == InstTailCall f.fnName then nthList slotIdx c.src >>= (\u => SM.lookup u fMap) else Nothing) armSelfs) | _ => pure Nothing
            Just recOk <- pure (eqJust decEqTy (nthList rf ts) (TSum sid)) | Nothing => pure Nothing
            let okN = \n => if n.instr == InstTailCall f.fnName then length n.src == length root.args && all (\(k, u) => k == slotIdx || SM.lookup u fMap /= Just rf) (zip [0 .. length n.src] n.src) else n.op /= OpReturn && n.op /= OpTailCall && not (any (\u => SM.lookup u fMap == Just rf) n.src)
            ifST (all (== rf) moreRf && all okN plan.armNodes)
              (map (map (\(_ ** more) => (True ** CovRec (MkStep armR rf recOk rowOk subs plan.armNodes plan.armRegions (decideBool (allList (\n => n.instr == InstTailCall f.fnName || pureStepInstr n.instr) plan.armNodes))) more))) (build (S cid) rest)) (pure Nothing)
  Just (True ** cov) <- build 0 (slotsList ctors) | _ => pure Nothing
  pure (Just (sid ** MkFoldWitness slotIdx cov))

||| Typed consumer slot classification and formal partition shared with `InlineSpec`.
public export
data ConsumerSlot : (0 rows : ConstructorRows) -> (0 cnm : String) -> (fwd : Type) -> Type where
  PlainSlot    : BlockArg -> ConsumerSlot rows cnm fwd
  ObservedSlot : (a : BlockArg) -> (sid : Nat) -> OpenMode a.argMode -> (0 _ : a.argTy = TSum sid) -> fwd -> ConsumerSlot rows cnm fwd
  FoldingSlot  : (a : BlockArg) -> (sid : Nat) -> (0 _ : a.argTy = TSum sid) -> FoldWitness rows sid cnm -> ConsumerSlot rows cnm fwd
export matchFoldSlot : (k : Nat) -> (a : BlockArg) -> (sid : Nat) -> FoldWitness rows sid cnm -> Maybe (ConsumerSlot rows cnm fwd)
matchFoldSlot k (MkBlockArg aid aty Owned) sid wit@(MkFoldWitness idx _) = if k == idx then map (\eq => FoldingSlot (MkBlockArg aid aty Owned) sid eq wit) (decMaybe (decEqTy aty (TSum sid))) else Nothing
matchFoldSlot _ _ _ _ = Nothing
foldCarry : ParamArg rows env -> Maybe (BlockArg, UOpId)
foldCarry (PassArg a@(MkBlockArg _ t Owned) u) = if isStrictlyLinearTy t then Nothing else Just (a, u)
foldCarry _ = Nothing
export
data FuseSplit : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> (0 cnm : String) -> (sid : Nat) -> Type where
  DispatchSplit : List (ParamArg rows env) -> UOpId -> (slotTy : Ty) -> (0 _ : slotTy = TSum sid) -> List (ParamArg rows env) -> FuseSplit rows env cnm sid
  FoldSplit     : List (BlockArg, UOpId) -> UOpId -> (slotTy : Ty) -> (0 _ : slotTy = TSum sid) -> List (BlockArg, UOpId) -> FoldWitness rows sid cnm -> FuseSplit rows env cnm sid
export splitFuse : UOpId -> List (ConsumerSlot rows cnm fwd) -> List (ParamArg rows env) -> Maybe (sid : Nat ** (Maybe fwd, FuseSplit rows env cnm sid))
splitFuse target = go [] where
  go : List (ParamArg rows env) -> List (ConsumerSlot rows cnm fwd) -> List (ParamArg rows env) -> Maybe (sid : Nat ** (Maybe fwd, FuseSplit rows env cnm sid))
  go rev (s :: ss) (q@(PassArg (MkBlockArg aid aty Owned) u) :: ps) =
    if u /= target then if carryOk q then go (q :: rev) ss ps else Nothing else case s of
      ObservedSlot _ sid _ _ fwds => decMaybe (decEqTy aty (TSum sid)) >>= (\eq => if all carryOk ps then Just (sid ** (Just fwds, DispatchSplit (reverse rev) aid aty eq ps)) else Nothing)
      FoldingSlot _ sid _ wit@(MkFoldWitness idx _) => if length rev /= idx then Nothing else (\eq, bs, as => (sid ** (Nothing, FoldSplit bs aid aty eq as wit))) <$> decMaybe (decEqTy aty (TSum sid)) <*> traverse foldCarry (reverse rev) <*> traverse foldCarry ps
      PlainSlot _ => Nothing
  go rev (_ :: ss) (q :: ps) = if carryOk q then go (q :: rev) ss ps else Nothing
  go _ _ _ = Nothing
export splitMeta : FuseSplit rows env cnm sid -> (Nat, List (Maybe (Nat, Nat)), List UOpId)
splitMeta (DispatchSplit bs _ _ _ as) = (length bs, map argShape (bs ++ as), actuals (bs ++ as))
splitMeta (FoldSplit bs _ _ _ as _) = (length bs, replicate (length bs + length as) Nothing, map Builtin.snd bs ++ map Builtin.snd as)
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
data ProdScan : String -> List UOpNode -> Type where
  MkScan : BoolDec (allList (\n => isSelfCall nm n || pureStepInstr n.instr) ns) -> List UOpNode -> List UOpNode -> List UOpNode -> UMap UOpNode -> UMap Nat -> ProdScan nm ns
scanProd : (nm : String) -> (ns : List UOpNode) -> ProdScan nm ns
scanProd _ [] = MkScan (IsTrue Refl) [] [] [] SM.empty SM.empty
scanProd nm (n :: ns) = let MkScan p es ss fs nM uM = scanProd nm ns in
  MkScan (andDec (decideBool (isSelfCall nm n || pureStepInstr n.instr)) p) (if n.op == OpReturn || n.op == OpTailCall then n :: es else es) (if isSelfCall nm n then n :: ss else ss) (if n.op == OpField then n :: fs else fs) (SM.insert n.nodeId n nM) (foldl (\m, u => SM.insert u (S (fromMaybe 0 (SM.lookup u m))) m) uM n.src)
postSelfOk : String -> UMap UOpNode -> UOpId -> UOpId -> Bool -> Bool -> List UOpId -> Bool
postSelfOk _ _ _ _ _ sc [] = sc
postSelfOk nm m rc c False _ (u :: us) = if u == rc then postSelfOk nm m rc c True False us else map (.instr) (SM.lookup u m) /= Just (InstCall nm) && postSelfOk nm m rc c False False us
postSelfOk nm m rc c True sc (u :: us) = if u == c then postSelfOk nm m rc c True True us else maybe False (\nd => nd.instr /= InstCall nm && pureStepInstr nd.instr) (SM.lookup u m) && postSelfOk nm m rc c True sc us
data RoutedExit : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> (0 sid : Nat) -> (0 prod : FnGraph) -> (0 cnm : String) -> Type where
  ToWorker : UOpNode -> {0 nd : UOpNode} -> CheckedPayload rows env Owned sid nd -> RoutedExit rows env sid prod cnm
  ToSelf   : UOpNode -> List UOpId -> RoutedExit rows env sid prod cnm
  ToStep   : UOpNode -> UOpId -> List UOpId -> UOpId -> RegionId -> {0 nd : UOpNode} -> {0 cid : Nat} -> (0 _ : nd.instr = InstCon sid cid FreshCell) -> (pl : PeelPlan UOpId) -> (0 _ : OrderLaw prod cnm pl.armNodes) -> RoutedExit rows env sid prod cnm
public export data FusionKind = FusedSpine | RoutedExits

||| Verify every producer exit under `OrderLaw` and complete constructor coverage,
||| then materialize workers and lower recursive steps via `spliceAt`.
export fuseExitsST : {0 rows : ConstructorRows} -> {0 env : TypeEnv} -> {sid : Nat} -> (prod, consumer : FnGraph) -> FuseSplit rows env consumer.fnName sid -> ((n : UOpNode) -> Nat -> ST s (Maybe (CheckedPayload rows env Owned sid n))) -> (UOpNode -> Maybe UOpNode) -> (List (ParamArg rows env) -> Bool -> ST s (Maybe Worker)) -> ((Worker -> ST s (Either VerifyError FnGraph)) -> ST s (Maybe (Worker, FnGraph))) -> ST s (Maybe (Worker, FnGraph, FusionKind))
fuseExitsST {sid} prod consumer sp openPay tailBox needWorker regWorker = do
  Just pRoot <- pure (fastRootRegion prod) | Nothing => pure Nothing
  let (rt, bSpecs, aSpecs, slotIdx) = case sp of
        DispatchSplit bs _ _ _ as => (True, workerSpecs bs, workerSpecs as, length bs)
        FoldSplit bs _ _ _ as _ => (False, map (argSpec . Builtin.fst) bs, map (argSpec . Builtin.fst) as, length bs)
      MkScan pPure ends selfs fields nMap uMap = scanProd prod.fnName prod.nodes
  True <- pure (prod.retTy == TSum sid && length ends >= 2 && all safeRegion prod.regions) | False => pure Nothing
  let rMap = SM.fromList (map (\r => (r.rgnId, r)) prod.regions)
      desc : (Nat, BlockArg) -> Bool
      desc (k, MkBlockArg aid (TSum _) _) = all (\c => maybe False (fieldDescends fields aid) (nthList k c.src)) selfs
      desc _ = False
      prodDesc = not rt && not (null selfs) && any desc (zip [0 .. length pRoot.args] pRoot.args)
      acycDec = decideBool (acyclicTransfers prod)
      classify : UOpNode -> ST s (Maybe (RoutedExit rows env sid prod consumer.fnName))
      classify ret = case (ret.instr, ret.src) of
        (InstTailCall nm, args) => if nm == prod.fnName then pure (case acycDec of
            IsTrue _ => if prodDesc && length args == length pRoot.args then Just (ToSelf ret args) else Nothing
            IsFalse _ => Nothing)
          else maybe (pure Nothing) (\box => map (map (ToWorker ret)) (openPay box 1)) (tailBox ret)
        (InstReturn, [v]) => do
          Just n <- pure (SM.lookup v nMap) | Nothing => pure Nothing
          Just pay <- openPay n (fromMaybe 0 (SM.lookup v uMap)) | Nothing => pure Nothing
          pure $ case (sp, pay) of
            (FoldSplit _ _ _ _ _ (MkFoldWitness _ cov), MkPayload cid (f0 :: frest) cOk conOk) =>
              case mapMaybe (\(i, u) => SM.lookup u nMap >>= (\nd => if nd.instr == InstCall prod.fnName then Just (i, nd) else Nothing)) (zip [0 .. length (f0 :: frest)] (map Builtin.snd (f0 :: frest))) of
                [] => Just (ToWorker ret pay)
                [(recIdx, rc)] => do
                  AtStep (MkStep armR arf _ rowOk subs ns rgns stDec) <- lookupRec 0 cid cov
                  homeR <- SM.lookup n.home rMap
                  law <- case (prodDesc, acycDec, pPure, stDec) of
                    (True, IsTrue ac, IsTrue pOk, _) => Just (ByPureProd ac pOk)
                    (True, IsTrue ac, _, IsTrue sOk) => Just (ByPureStep ac sOk)
                    _ => Nothing
                  if arf == recIdx && fromMaybe 0 (SM.lookup rc.nodeId uMap) == 1 && n.home == ret.home && rc.home == n.home && length rc.src == length pRoot.args && postSelfOk prod.fnName nMap rc.nodeId n.nodeId False False homeR.stmts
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
  let bArgs = freshArgs (definitionCapacity prod) bSpecs
      aArgs = freshArgs (spanning (.argId) (definitionCapacity prod) bArgs) aSpecs
      (bIds, aIds) = (map argId bArgs, map argId aArgs)
      mkCall = \tm, dst, argv => (mkTermNode tm.nodeId tm.home argv (InstTailCall dst)).node
  Just wRows <- mapStrictST (\case
    ToWorker tm pay => map (map (\tgt => Just (tm.nodeId, mkCall tm tgt.name (bIds ++ Builtin.snd (payloadParts pay) ++ aIds)))) (needWorker (plugSplit sp pay) rt)
    _ => pure (Just Nothing)) exits | Nothing => pure Nothing
  map (map (\(w, body) => (w, body, if st > 0 then FusedSpine else RoutedExits))) . regWorker $ \w => do
    let (edits, drops) = foldl (\(ed, dp), ex => case ex of
          ToWorker _ _ => (ed, dp)
          ToSelf tm ra => (SM.insert tm.nodeId (mkCall tm w.name (ra ++ bIds ++ aIds)) ed, dp)
          ToStep tm rc _ c _ _ _ _ => (SM.insert tm.nodeId (mkCall tm consumer.fnName (bIds ++ [c] ++ aIds)) ed, SM.insert rc () (SM.insert c () dp))) (SM.fromList (mapMaybe id wRows), the (UMap ()) SM.empty) exits
        g0 = MkFnGraph w.name consumer.retTy prod.root (map (\n => fromMaybe n (SM.lookup n.nodeId edits)) prod.nodes) (replaceRegion ({ args $= (++ (bArgs ++ aArgs)) } pRoot) prod.regions)
    ifST (st == 0) (pure (Right (dceFn g0))) $ do
      ix <- indexBody g0
      Right rts <- mapCheckedST (\case
        ToStep tm _ ra _ armR _ pl _ => do
          Just site <- indexedNode ix tm.nodeId | Nothing => pure (Left (ErrMissingNode tm.nodeId))
          Just edit <- spliceAt ix consumer site armR (Just pl) | Nothing => pure (Left (ErrBadJumpTarget site.home armR))
          publish ix edit >> pure (Right (mapMaybe (\n => if n.instr == InstTailCall consumer.fnName then Just (n.nodeId, ra) else Nothing) (additions edit)))
        _ => pure (Right [])) exits | Left err => pure (Left err)
      g1 <- readBody ix g0
      let retarget = SM.fromList (concat rts)
      pure (Right (dceFn ({ nodes := mapMaybe (\nd => if isJust (SM.lookup nd.nodeId drops) then Nothing else Just (maybe nd (\ra => mkCall nd w.name (ra ++ removeAt slotIdx nd.src)) (SM.lookup nd.nodeId retarget))) g1.nodes, regions := map (\r => retainBindings r (filter (\u => isNothing (SM.lookup u drops)) r.stmts)) g1.regions } g1)))
