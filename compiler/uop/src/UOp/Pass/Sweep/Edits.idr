-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep.Edits

import Data.List
import Concurrent.Parallel
import Data.List.Elem
import Data.List.Quantifiers
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.Pass.Body
import UOp.Props
import UOp.Typed
import UOp.Types
import Linear.ST
import UOp.Proofs.Pass.Sweep
import public UOp.Pass.Sweep.Pull
import public UOp.Pass.Sweep.Definitions
import UOp.Pass.Layout
import UOp.TargetProofs
import UOp.Pass.Inline.Graph

%hide Prelude.(>>)
%hide UOp.Arena.before
%default total

-- Compact typed occurrence chain with private constructors: no raw list forgery,
-- no dangling intermediates, both old (formals + nodes) and introduced sites
-- tracked non-lossily to endpoints.
export
data Group : (0 before, after : FnGraph) -> Type where
  GStep  : (0 sameId : after.fnId = before.fnId) ->
           (0 sameName : after.fnName = before.fnName) ->
           (0 fate : (u : UOpId) -> DefIn before u -> FateOut after) ->
           (0 intros : List (DefSite after, IntroReason)) ->
           Group before after
  GChain : {0 mid : FnGraph} ->
           (0 first : Group before mid) ->
           (0 second : Group mid after) ->
           Group before after

export
0 composeGroup : {0 a, b, c : FnGraph} -> (0 _ : Group a b) -> (0 _ : Group b c) -> Group a c
composeGroup = GChain

mutual
  public export
  0 resolveFate : Group before after -> (u : UOpId) -> DefIn before u -> FateOut after
  resolveFate (GStep _ _ fate _) u el = fate u el
  resolveFate (GChain g1 g2) u el = stepFate g2 (resolveFate g1 u el)

  public export
  0 stepOneFate : Group mid after -> SiteOutcome mid -> FateOut after
  stepOneFate _ (Erased r) = singleton (Erased r)
  stepOneFate g2 (Survives (MkDefSite w el)) = resolveFate g2 w el

  public export
  0 stepFate : Group mid after -> FateOut mid -> FateOut after
  stepFate g2 outs = outs >>= stepOneFate g2

pullRemapNode : PullEditTable -> UOpNode -> UOpNode
pullRemapNode tbl nd = relabelNode nd.nodeId (pullMove tbl nd.home) nd (remapSrc (pullResolve tbl) nd.src)

pullRemapRegion : PullEditTable -> RegionNode -> RegionNode
pullRemapRegion tbl rn =
  let stmts' = filter (\u => not (isRemNode tbl u)) rn.stmts
  in MkRegionNode rn.rgnId rn.parent rn.kind rn.args (retainBindings rn stmts').decls stmts' rn.term

survivors : (a -> Bool) -> (a -> a) -> List a -> List a
survivors _ _ [] = []
survivors removed move (x :: xs) =
  if removed x then survivors removed move xs else move x :: survivors removed move xs

0 surviving : (removed : a -> Bool) -> (move : a -> a) -> {0 x : a} -> {0 xs : List a} ->
              Elem x xs -> removed x = False -> Elem (move x) (survivors removed move xs)
surviving removed move {x} Here keep with (removed x)
  _ | False = Here
  _ | True = absurd keep
surviving removed move {xs = y :: ys} (There el) keep with (removed y)
  _ | False = There (surviving removed move el keep)
  _ | True = surviving removed move el keep

pullApplyGraph : PullEditTable -> FnGraph -> FnGraph
pullApplyGraph tbl fg =
  MkFnGraph fg.fnId fg.fnName fg.retTy fg.root
    (survivors (isRemNode tbl . (.nodeId)) (pullRemapNode tbl) fg.nodes)
    (survivors (isRemRgn tbl . (.rgnId)) (pullRemapRegion tbl) fg.regions)

0 retiredFate : {0 fg : FnGraph} -> (0 tbl : PullEditTable) ->
                MapAll (\_, u => DefIn fg u) tbl.substMap ->
                UOpId -> EraseReason -> FateOut fg
retiredFate tbl sites u why with (stLookup u.ordinal tbl.substMap) proof eq
  _ | Nothing = singleton (Erased why)
  _ | Just v = singleton (Survives (MkDefSite v (nmAt u.ordinal v tbl.substMap sites eq)))

export
0 pullExactFate : (0 before : FnGraph) -> {0 cands : List PullCandidate} -> (0 tbl : PullEditTable) ->
                  (0 valid : ValidPullTable before (pullApplyGraph tbl before) cands tbl) ->
                  (u : UOpId) -> DefIn before u -> FateOut (pullApplyGraph tbl before)
pullExactFate fg tbl valid u (InNode nd nIn eq) with (isRemNode tbl nd.nodeId) proof rem
  _ | False =
        let 0 el' = surviving (isRemNode tbl . (.nodeId)) (pullRemapNode tbl) nIn rem
        in singleton (Survives (MkDefSite u (InNode (pullRemapNode tbl nd) el' eq)))
  _ | True = retiredFate tbl valid.substTargetsDef u EraseLoweredOp
pullExactFate fg tbl valid u (InFormal r rIn a aIn eq) with (isRemRgn tbl r.rgnId) proof rem
  _ | False =
        let 0 rEl' = surviving (isRemRgn tbl . (.rgnId)) (pullRemapRegion tbl) rIn rem
        in singleton (Survives (MkDefSite u (InFormal (pullRemapRegion tbl r) rEl' a aIn eq)))
  _ | True = retiredFate tbl valid.substTargetsDef u EraseDroppedFormal

-- All three wires come from one scan of the definition supply.
cafIds : FnGraph -> (UOpId, UOpId, UOpId)
cafIds fg =
  let (m, next) = allot (definitionCapacity fg)
      (f, last) = allot next
  in (m, f, fst (allot last))

cafNodes : FnGraph -> RegionId -> UOpId -> UOpId -> UOpId -> List UOpNode
cafNodes fg root m f r =
  [ (mkStmtNode m (TMemo fg.retTy) root [] (InstMemoDelay True fg.root)).node
  , (mkStmtNode f fg.retTy root [m] (InstMemoForce (MkLoc "" 0 0)) {result = Refl}).node
  , (mkTermNode r root [f] InstReturn).node ]

cafWrapNewRoot : FnGraph -> RegionId
cafWrapNewRoot fg = fst (allot (regionCapacity fg))

cafWrapRgn : RegionId -> RegionId -> RegionNode -> RegionNode
cafWrapRgn oldRoot newRoot rn =
  if rn.rgnId == oldRoot then { parent := Just newRoot, kind := RgnMemo } rn else rn

0 cafWrapRgnArgs : (oldRoot, newRoot : RegionId) -> (rn : RegionNode) ->
                   (cafWrapRgn oldRoot newRoot rn).args = rn.args
cafWrapRgnArgs oldRoot newRoot (MkRegionNode rid par knd args ds ss trm) with (rid == oldRoot)
  _ | True  = Refl
  _ | False = Refl

cafWrapGraph : FnGraph -> FnGraph
cafWrapGraph fg =
  let newRoot = cafWrapNewRoot fg
      (mId, fId, rId) = cafIds fg
      rootRgn = MkRegionNode newRoot Nothing RgnFnBody [] [] [mId, fId] rId
      rgs' = map (cafWrapRgn fg.root newRoot) fg.regions ++ [rootRgn]
  in MkFnGraph fg.fnId fg.fnName fg.retTy newRoot (fg.nodes ++ cafNodes fg newRoot mId fId rId) rgs'

0 cafWrapFate : (0 fg : FnGraph) -> (u : UOpId) -> DefIn fg u -> FateOut (cafWrapGraph fg)
cafWrapFate fg u (InNode nd nIn eq) =
  singleton (Survives (MkDefSite u (InNode nd (elemAppendLeft nIn) eq)))
cafWrapFate fg u (InFormal r rIn a aIn eq) =
  let 0 rIn' = elemAppendLeft (elemMap (cafWrapRgn fg.root (cafWrapNewRoot fg)) rIn)
      0 aIn' = replace {p = Elem a} (sym (cafWrapRgnArgs fg.root (cafWrapNewRoot fg) r)) aIn
  in singleton (Survives (MkDefSite u (InFormal (cafWrapRgn fg.root (cafWrapNewRoot fg) r) rIn' a aIn' eq)))

0 introduced : {0 fg : FnGraph} -> (0 ns : List UOpNode) ->
               (0 lift : {0 n : UOpNode} -> Elem n ns -> Elem n fg.nodes) ->
               List (DefSite fg, IntroReason)
introduced [] _ = []
introduced (n :: ns) lift =
  (MkDefSite n.nodeId (InNode n (lift Here) Refl), IntroRewrite) :: introduced ns (\el => lift (There el))

0 cafWrapIntros : (0 fg : FnGraph) -> List (DefSite (cafWrapGraph fg), IntroReason)
cafWrapIntros fg =
  introduced (let (m, f, r) = cafIds fg in cafNodes fg (cafWrapNewRoot fg) m f r)
             (\el => elemAppendRight fg.nodes el)

public export
record TailCallEdit where
  constructor MkTailCallEdit
  rgnId  : RegionId
  termId : UOpId
  callee : FnId
  callId : UOpId
  args   : List UOpId

tailToCallNode : SumTree TailCallEdit -> UOpNode -> UOpNode
tailToCallNode byTerm nd = case stLookup nd.nodeId.ordinal byTerm of
  Just e  => (mkTermNode nd.nodeId e.rgnId [e.callId] InstReturn).node
  Nothing => nd

0 tailToCallNodeId : (byTerm : SumTree TailCallEdit) -> (nd : UOpNode) ->
                     (tailToCallNode byTerm nd).nodeId = nd.nodeId
tailToCallNodeId byTerm nd with (stLookup nd.nodeId.ordinal byTerm)
  _ | Just _  = Refl
  _ | Nothing = Refl

tailToCallRgn : SumTree TailCallEdit -> RegionNode -> RegionNode
tailToCallRgn byRgn rn = case stLookup rn.rgnId.ordinal byRgn of
  Just e  => { stmts := rn.stmts ++ [e.callId] } rn
  Nothing => rn

0 tailToCallRgnArgs : (byRgn : SumTree TailCallEdit) -> (rn : RegionNode) ->
                      (tailToCallRgn byRgn rn).args = rn.args
tailToCallRgnArgs byRgn (MkRegionNode rid par knd args ds ss trm) with (stLookup rid.ordinal byRgn)
  _ | Just _  = Refl
  _ | Nothing = Refl

tailToCallAddedNode : Ty -> TailCallEdit -> UOpNode
tailToCallAddedNode retTy e = (mkStmtNode e.callId retTy e.rgnId e.args (InstCall e.callee) {result = Refl}).node

tailToCallGraph : SumTree TailCallEdit -> SumTree TailCallEdit -> List TailCallEdit -> FnGraph -> FnGraph
tailToCallGraph byTerm byRgn edits fg =
  MkFnGraph fg.fnId fg.fnName fg.retTy fg.root
    (map (tailToCallNode byTerm) fg.nodes ++ map (tailToCallAddedNode fg.retTy) edits)
    (map (tailToCallRgn byRgn) fg.regions)

0 tailToCallFate : (0 byTerm, byRgn : SumTree TailCallEdit) -> (0 edits : List TailCallEdit) -> (0 fg : FnGraph) ->
                   (u : UOpId) -> DefIn fg u -> FateOut (tailToCallGraph byTerm byRgn edits fg)
tailToCallFate byTerm byRgn edits fg u (InNode nd nIn eq) =
  let 0 el' = elemAppendLeft (elemMap (tailToCallNode byTerm) nIn)
      0 idEq = trans (tailToCallNodeId byTerm nd) eq
  in singleton (Survives (MkDefSite u (InNode (tailToCallNode byTerm nd) el' idEq)))
tailToCallFate byTerm byRgn edits fg u (InFormal r rIn a aIn eq) =
  let 0 rIn' = elemMap (tailToCallRgn byRgn) rIn
      0 aIn' = replace {p = Elem a} (sym (tailToCallRgnArgs byRgn r)) aIn
  in singleton (Survives (MkDefSite u (InFormal (tailToCallRgn byRgn r) rIn' a aIn' eq)))

0 tailToCallIntros : (0 byTerm, byRgn : SumTree TailCallEdit) -> (0 edits : List TailCallEdit) -> (0 fg : FnGraph) ->
                     List (DefSite (tailToCallGraph byTerm byRgn edits fg), IntroReason)
tailToCallIntros byTerm byRgn edits fg =
  introduced (map (tailToCallAddedNode fg.retTy) edits)
             (\el => elemAppendRight (map (tailToCallNode byTerm) fg.nodes) el)

public export
0 TailOrigin : FnGraph -> TailCallEdit -> Type
TailOrigin before e = Exists (\tn => (Elem tn before.nodes, tn.nodeId = e.termId, tn.home = e.rgnId,
                                      tn.instr = InstTailCall e.callee, tn.src = e.args))

public export
0 TailEditValid : SumTree TailCallEdit -> SumTree TailCallEdit -> FnGraph -> TailCallEdit -> Type
TailEditValid byTerm byRgn before e =
  ( stLookup e.termId.ordinal byTerm = Just e
  , stLookup e.rgnId.ordinal byRgn = Just e
  , TailOrigin before e )

public export
0 ValidTailCallEdits : SumTree TailCallEdit -> SumTree TailCallEdit -> List TailCallEdit -> FnGraph -> Type
ValidTailCallEdits byTerm byRgn edits before = All (TailEditValid byTerm byRgn before) edits

0 allTailLaws : (retTy : Ty) -> (edits : List TailCallEdit) ->
                All (\e => TailToCallSteps retTy e.rgnId e.termId e.callId e.callee e.args) edits
allTailLaws _ [] = []
allTailLaws retTy (e :: es) = tailToCallSteps retTy e.rgnId e.termId e.callId e.callee e.args :: allTailLaws retTy es

public export
plainAt : Maybe LayoutTable -> HwTarget -> UIRModule -> List Nat
plainAt place hw m = mapMaybe (\s => if s.needsRC then Nothing else Just s.sumId) (fromMaybe (computeLayouts m hw) place).sums

-- Transitive-effect CAF purity certificate preventing CafWrapStep / wrapPureCaf
-- from memoizing impure, crashing, diverging, memory-observing, uniqueness-
-- sensitive, or impure-callee nullary functions even if selection is bypassed.
public export
isPureFnMember : SumTree () -> FnId -> Bool
isPureFnMember tbl fn = isJust (stLookup fn.ordinal tbl)

public export
0 isJustUnit : (m : Maybe ()) -> isJust m = True -> m = Just ()
isJustUnit (Just ()) _ = Refl
isJustUnit Nothing   h = absurd h

public export
cafNodePureWith : (FnId -> Bool) -> UOpNode -> Bool
cafNodePureWith calleeOk nd =
  not (isBlockOp nd.op && nd.op /= OpMemoDelay) &&
  not (elem nd.op
    [ OpLoad, OpStore, OpExchange, OpShuffle, OpCrash, OpGuard, OpMemoForce
    , OpIsUnique, OpAlloc, OpReset, OpReuse, OpDup, OpDrop, OpHole, OpFrameOp
    , OpArrayBuild, OpArrayIndex, OpArrayUpdate, OpSync, OpApply ]) &&
  case nd.instr of
    InstExtCall (BuiltinCall bs) =>
      canEliminate (builtinExtSym bs).effects && not (elem bs
        [ SymHandleFileTimeAtimeSec, SymHandleFileTimeAtimeNsec
        , SymHandleFileTimeMtimeSec, SymHandleFileTimeMtimeNsec
        , SymHandleFileTimeCtimeSec, SymHandleFileTimeCtimeNsec
        , SymHandleHoldsString, SymStrFreeze
        , SymStrPutS, SymStrPutC, SymStrPutI, SymStrPutU, SymStrPutD, SymStrPutB ])
    InstExtCall (RustCall _) => False
    InstCall callee => calleeOk callee
    InstTailCall callee => calleeOk callee
    InstReturn => True
    InstJump _ => True
    InstSwitch _ _ => True
    _ => nodeDroppable nd

public export
cafNodePureIn : SumTree () -> UOpNode -> Bool
cafNodePureIn pureFns = cafNodePureWith (isPureFnMember pureFns)

public export
cafNodeLocalPure : UOpNode -> Bool
cafNodeLocalPure = cafNodePureWith (const True)

public export
0 FnCafPureClosed : (0 pureFns : SumTree ()) -> (0 mod : UIRModule) -> (0 ord : Nat) -> Type
FnCafPureClosed pureFns mod ord =
  (g : FnGraph ** (Elem g mod.fns, g.fnId.ordinal = ord, All (\nd => cafNodePureIn pureFns nd = True) g.nodes))

public export
0 ClosedCafPureEnv : (0 mod : UIRModule) -> (0 pureFns : SumTree ()) -> Type
ClosedCafPureEnv mod pureFns = MapAll (\ord, _ => FnCafPureClosed pureFns mod ord) pureFns

public export
record CafAdmissible (0 mod : UIRModule) (0 fg : FnGraph) where
  constructor MkCafAdmissible
  pureFns     : SumTree ()
  0 envClosed : ClosedCafPureEnv mod pureFns
  0 nodesPure : All (\nd => cafNodePureIn pureFns nd = True) fg.nodes
  0 nonUnit   : (fg.retTy /= TUnit) = True
  0 nullary   : fg.rootArgs = Just []

checkBoolTrue : (b : Bool) -> Maybe (Subset () (\_ => b = True))
checkBoolTrue b = case decideBool b of
  IsTrue ok => Just (Element () ok)
  IsFalse _ => Nothing

matchJustNil : {0 x : Maybe (List a)} -> (m : Maybe (List a)) -> (0 eq : x = m) ->
               Maybe (Subset () (\_ => x = Just []))
matchJustNil (Just []) eq = Just (Element () eq)
matchJustNil _         _  = Nothing

export
checkClosedCafPureEnv : (mod : UIRModule) -> (pureFns : SumTree ()) ->
                        Maybe (Subset () (\_ => ClosedCafPureEnv mod pureFns))
checkClosedCafPureEnv mod pureFns =
  let byOrd = indexElemMap mod.fns (\g => g.fnId.ordinal)
  in checkMap0 (\ord, _ => case stLookup ord byOrd of
       Nothing => Nothing
       Just (Element g gIn) => case decNat g.fnId.ordinal ord of
         No _ => Nothing
         Yes ordEq => case checkAll0 (\nd => checkBoolTrue (cafNodePureIn pureFns nd)) g.nodes of
           Nothing => Nothing
           Just (Element () nodesOk) =>
             Just (Element () (g ** (gIn, ordEq, nodesOk)))) pureFns

export
checkCafAdmissible : (0 mod : UIRModule) -> (pureFns : SumTree ()) ->
                     (0 envClosed : ClosedCafPureEnv mod pureFns) ->
                     (fg : FnGraph) -> Maybe (CafAdmissible mod fg)
checkCafAdmissible mod pureFns envClosed fg = do
  Element () nonUnit <- checkBoolTrue (fg.retTy /= TUnit)
  Element () nullary <- matchJustNil fg.rootArgs Refl
  Element () nodesOk <- checkAll0 (\nd => checkBoolTrue (cafNodePureIn pureFns nd)) fg.nodes
  Just (MkCafAdmissible pureFns envClosed nodesOk nonUnit nullary)

-- Closed semantic rule algebra over checked graph edits.
export
data Rule : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) ->
            (0 before, after : FnGraph) -> (0 sites : Group before after) -> Type where
  RSeq : (0 first : Rule place p plain f mid g1) ->
         (0 second : Rule place p plain mid h g2) ->
         Rule place p plain f h (GChain g1 g2)
  PullStep : {0 ps : List PullCandidate} -> {0 tbl : PullEditTable} ->
             (0 sig : graphSignature (pullApplyGraph tbl before) = graphSignature before) ->
             (0 cands : All (VerifiedPull before (buildPullIndex before)) ps) ->
             (0 nonEmpty : NonEmpty ps) ->
             (0 valid : ValidPullTable before (pullApplyGraph tbl before) ps tbl) ->
             (0 shrinks : LT (countBuilds (pullApplyGraph tbl before)) (countBuilds before)) ->
             (0 denseLaw : PullDenseLaw) ->
             Rule Nothing PhPostDefunc plain before (pullApplyGraph tbl before)
               (GStep (cong (.fnId) sig) Refl (pullExactFate before tbl valid) [])
  CafWrapStep : {0 mod : UIRModule} -> {0 before : FnGraph} ->
                (0 sig : graphSignature (cafWrapGraph before) = graphSignature before) ->
                (0 noTails : anyList ((== OpTailCall) . (.op)) before.nodes = False) ->
                (0 wit : CafAdmissible mod before) ->
                (0 law : let (m, f, r) = cafIds before in
                         CafWrapSteps before.retTy before.root (cafWrapNewRoot before) m f r) ->
                Rule Nothing PhPostArrays plain before (cafWrapGraph before)
                  (GStep (cong (.fnId) sig) Refl (cafWrapFate before) (cafWrapIntros before))
  TailToCallStep : {0 before : FnGraph} -> {0 byTerm, byRgn : SumTree TailCallEdit} ->
                   {0 edits : List TailCallEdit} ->
                   (0 sig : graphSignature (tailToCallGraph byTerm byRgn edits before) = graphSignature before) ->
                   (0 nonEmpty : NonEmpty edits) ->
                   (0 valid : ValidTailCallEdits byTerm byRgn edits before) ->
                   (0 laws : All (\e => TailToCallSteps before.retTy e.rgnId e.termId e.callId e.callee e.args) edits) ->
                   Rule Nothing PhPostArrays plain before (tailToCallGraph byTerm byRgn edits before)
                     (GStep (cong (.fnId) sig) Refl
                            (tailToCallFate byTerm byRgn edits before) (tailToCallIntros byTerm byRgn edits before))

export
data Edit : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  Same : Edit place p plain f
  Used : (g : FnGraph) -> {0 group : Group f g} -> (0 paid : Rule place p plain f g group) -> Edit place p plain f

export
keep : Edit place p plain f
keep = Same

public export
0 ruleGroup : {0 grp : Group before after} -> Rule place p plain before after grp -> Group before after
ruleGroup _ = grp

public export
0 chainRule : (0 _ : Rule place p plain f mid g1) -> (0 _ : Rule place p plain mid h g2) ->
              Rule place p plain f h (GChain g1 g2)
chainRule = RSeq

export
chainEdit : {0 f, g : FnGraph} -> {0 g1 : Group f g} ->
            (gLive : FnGraph) -> {0 eqG : gLive = g} ->
            (0 first : Rule place p plain f g g1) ->
            Edit place p plain g -> Edit place p plain f
chainEdit gLive {eqG = Refl} first Same = Used gLive first
chainEdit _ first (Used h second) = Used h (RSeq first second)

public export
data PullRoundResult : (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  NoPullCandidates : (0 complete : CompleteArrayFn f) -> PullRoundResult plain f
  FusedPullStep    : (after : FnGraph) -> {0 g : FnGraph} -> (0 same : after = g) ->
                     {0 grp : Group f g} -> (0 rule : Rule Nothing PhPostDefunc plain f g grp) ->
                     (fusedCount, remaining : Nat) -> (0 counted : countBuilds after = remaining) ->
                     (0 shrinks : LT (countBuilds g) (countBuilds f)) ->
                     PullRoundResult plain f
  FuseStepFailed   : (err : PullLookupError) -> PullRoundResult plain f

finishPullRound : {0 plain : List Nat} -> (fg0 : FnGraph) ->
                  (live : Nat) -> (0 exact : countBuilds fg0 = live) ->
                  (fusable : List PullCandidate) ->
                  (0 cands : All (VerifiedPull fg0 (buildPullIndex fg0)) fusable) ->
                  (0 ne : NonEmpty fusable) ->
                  (tbl : PullEditTable) ->
                  PullRoundResult plain fg0
finishPullRound {plain} fg0 live exact fusable cands ne tbl =
  go (pullApplyGraph tbl fg0) Refl
  where
    go : (after : FnGraph) -> (0 eqAfter : after = pullApplyGraph tbl fg0) -> PullRoundResult plain fg0
    go after eqAfter with (countBuilds after) proof counted
      _ | remaining = case checkValidPullTableAt fg0 fusable tbl after of
        Left err => FuseStepFailed err
        Right (Element () checked) => case sameSignatureDec after fg0 of
          No _ => FuseStepFailed (ErrPullSignatureChanged fg0.fnId)
          Yes sigEq => case decLTE (S remaining) live of
            ENo _ => FuseStepFailed (ErrPullNoDecrease remaining live)
            EYes lt =>
              let 0 valid = replace {p = \g => ValidPullTable fg0 g fusable tbl} eqAfter checked
                  0 sigP = replace {p = \g => graphSignature g = graphSignature fg0} eqAfter sigEq
                  0 lower = replace {p = \n => LT n live} (sym counted) lt
                  0 drops = replace {p = \n => LT (countBuilds after) n} (sym exact) lower
                  0 smaller = replace {p = \g => LT (countBuilds g) (countBuilds fg0)} eqAfter drops
                  0 rule = PullStep {plain} {before = fg0} {tbl} sigP cands ne valid smaller pullDenseSound
              in FusedPullStep after eqAfter rule (length fusable) remaining counted smaller

export
fusePullRoundST : {0 plain : List Nat} -> (fg0 : FnGraph) ->
                  (live : Nat) -> (0 exact : countBuilds fg0 = live) -> ST s (PullRoundResult plain fg0)
fusePullRoundST fg0 live exact = do
  case scanNodes fg0 (buildPullIndex fg0) fg0.nodes (allElemSelf fg0.nodes) of
    ScanErr err => pure (FuseStepFailed err)
    ScanKeep kept => pure (NoPullCandidates (kept, mutationSites fg0.nodes))
    ScanFuse fusable cands ne => do
      Right tbl <- buildPullTable fg0 fusable | Left err => pure (FuseStepFailed err)
      pure (finishPullRound fg0 live exact fusable cands ne tbl)

checkTailLookup : (tbl : SumTree TailCallEdit) -> (k : Nat) -> (e : TailCallEdit) ->
                  Maybe (Subset () (\_ => stLookup k tbl = Just e))
checkTailLookup tbl k (MkTailCallEdit r t c u xs) with (stLookup k tbl)
  _ | Nothing = Nothing
  _ | Just (MkTailCallEdit r' t' c' u' ys) = do
    Yes Refl <- pure (decEq r r') | No _ => Nothing
    Yes Refl <- pure (decEq t t') | No _ => Nothing
    Yes Refl <- pure (decEq c c') | No _ => Nothing
    Yes Refl <- pure (decEq u u') | No _ => Nothing
    Yes Refl <- pure (decEq xs ys) | No _ => Nothing
    pure (Element () Refl)

-- The original node is already in hand when a tail is selected. Carry its
-- exact occurrence through the edit instead of searching the body again.
selectTail : {0 fg : FnGraph} -> STRef s (Bound Definitions) ->
             STVec s (Subset TailCallEdit (TailOrigin fg)) -> RegionId ->
             Subset UOpNode (\nd => Elem nd fg.nodes) -> ST s Bool
selectTail supply edits r (Element tn el) with (tn.instr) proof tailEq
  _ | InstTailCall fn = case decEq tn.home r of
    No _ => pure False
    Yes home => do
      cid <- allotST supply
      ignore (pushSTVec edits (Element (MkTailCallEdit r tn.nodeId fn cid tn.src)
                                      (Evidence tn (el, Refl, home, tailEq, Refl))))
      pure True
  _ | _ = pure True

checkValidTailEdits : (byTerm, byRgn : SumTree TailCallEdit) -> (edits : List TailCallEdit) ->
                      (0 before : FnGraph) -> (0 sources : All (TailOrigin before) edits) ->
                      Maybe (Subset () (\_ => ValidTailCallEdits byTerm byRgn edits before))
checkValidTailEdits _ _ [] _ [] = Just (Element () [])
checkValidTailEdits byTerm byRgn (e :: es) before (source :: rest) = do
  Element () hT <- checkTailLookup byTerm e.termId.ordinal e
  Element () hR <- checkTailLookup byRgn e.rgnId.ordinal e
  Element () valid <- checkValidTailEdits byTerm byRgn es before rest
  pure (Element () ((hT, hR, source) :: valid))

-- Inspect one materialized graph and pass its exact identity to the rule.
admitCaf : (fg, result : FnGraph) ->
           ((out : FnGraph) -> (0 same : out = result) ->
            (0 sig : graphSignature result = graphSignature fg) -> Edit Nothing PhPostArrays plain fg) ->
           Edit Nothing PhPostArrays plain fg
admitCaf fg result issue = case sameSignatureDec result fg of
  No _ => keep
  Yes sig => issue result Refl sig

wrapNoTails : {0 plain : List Nat} -> {0 mod : UIRModule} -> (fg : FnGraph) ->
              (0 wit : CafAdmissible mod fg) ->
              (0 noTails : anyList ((== OpTailCall) . (.op)) fg.nodes = False) ->
              Edit Nothing PhPostArrays plain fg
wrapNoTails fg wit noTails = admitCaf fg (cafWrapGraph fg) $ \wrapped, same, sig =>
  let 0 law = cafWrapSteps fg.retTy fg.root (cafWrapNewRoot fg)
                (fst (cafIds fg)) (fst (snd (cafIds fg))) (snd (snd (cafIds fg)))
  in chainEdit wrapped {eqG = same} (CafWrapStep {mod} {before = fg} sig noTails wit law) keep

wrapTailResult : {0 plain : List Nat} -> {0 mod : UIRModule} -> (fg : FnGraph) ->
                 (wit : CafAdmissible mod fg) ->
                 (byTerm, byRgn : SumTree TailCallEdit) -> (edits : List TailCallEdit) ->
                 (0 ne : NonEmpty edits) -> (0 sources : All (TailOrigin fg) edits) ->
                 Edit Nothing PhPostArrays plain fg
wrapTailResult fg wit byTerm byRgn edits ne sources =
  case checkValidTailEdits byTerm byRgn edits fg sources of
    Nothing => keep
    Just (Element () valid) => admitCaf fg (tailToCallGraph byTerm byRgn edits fg) $ \out, same, sig =>
      case decideBool (anyList ((== OpTailCall) . (.op)) out.nodes) of
        IsTrue _ => keep
        IsFalse noTails1 => case checkCafAdmissible mod wit.pureFns wit.envClosed out of
          Nothing => keep
          Just outWit =>
            let 0 r1 = TailToCallStep {plain} {before = fg} {byTerm} {byRgn} {edits}
                         sig ne valid (allTailLaws fg.retTy edits)
            in chainEdit out {eqG = same} r1
                 (replace {p = \g => Edit Nothing PhPostArrays plain g} same (wrapNoTails out outWit noTails1))

export
wrapPureCaf : {0 plain : List Nat} -> {0 mod : UIRModule} -> (fg : FnGraph) ->
              (wit : CafAdmissible mod fg) -> Edit Nothing PhPostArrays plain fg
wrapPureCaf {plain} fg wit = case decideBool (anyList ((== OpTailCall) . (.op)) fg.nodes) of
  IsFalse noTails => wrapNoTails fg wit noTails
  IsTrue _ =>
    let edits : Subset (List TailCallEdit) (All (TailOrigin fg))
        edits = runST (\s => do
          nm <- STTables.newSTTable {s} (spanning (.nodeId) emptyBound fg.nodes)
          forEachST (All.pushIn fg.nodes (allElemSelf fg.nodes)) (\row@(Element nd _) => insertST nm nd.nodeId row)
          rm <- loadRgnTblST fg.regions
          kids <- buildChildRgnTblST True fg.regions
          sub <- collectSubtreeRegionsST (regionCapacity fg) kids fg.root
          nextN <- newSTRef (definitionCapacity fg)
          acc <- newSTVec 8
          ok <- allListST (\r => do
            Just rn <- lookupST rm r | Nothing => pure True
            Just tn <- lookupST nm rn.term | Nothing => pure True
            selectTail {fg} nextN acc r tn) sub
          if ok then map All.pullOut (toListSTVec acc) else pure (Element [] []))
    in case edits of
      Element [] _ => keep
      Element (e :: es) sources =>
        let byTerm = foldl (\m, ed => stInsert ed.termId.ordinal ed m) STLeaf (e :: es)
            byRgn = foldl (\m, ed => stInsert ed.rgnId.ordinal ed m) STLeaf (e :: es)
        in wrapTailResult fg wit byTerm byRgn (e :: es) IsNonEmpty sources

export
useEdit : Edit place p plain f -> Lazy r ->
          ((g : FnGraph) -> {0 grp : Group f g} -> (0 rule : Rule place p plain f g grp) -> r) -> r
useEdit Same keep changed = keep
useEdit (Used g rule) _ changed = changed g rule
