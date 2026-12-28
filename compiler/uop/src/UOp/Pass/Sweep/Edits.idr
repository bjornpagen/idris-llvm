-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep.Edits

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality
import UOp.Arena
import UOp.Op
import UOp.Typed
import UOp.Types
import Concurrent.Parallel
import Control.WellFounded
import Data.Vect
import Linear.ST
import UOp.Bits
import UOp.ExtSym
import UOp.Eval
import UOp.Proofs.Eval
import UOp.Proofs.Pass.Sweep
import public UOp.Pass.Sweep.Pull
import public UOp.Pass.Sweep.Definitions
import UOp.Pass.Body
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite
import UOp.Pass.Transition
import UOp.TargetProofs
import UOp.Pass.Inline.Graph
import UOp.Pass.Inline.Util

%hide Prelude.(>>)
%hide UOp.Arena.before
%hide UOp.Eval.place
%hide UOp.Eval.plain
%hide Data.Vect.length
%default total

-- Compact typed occurrence chain with private constructors: no raw list forgery,
-- no dangling intermediates, both old (formals + nodes) and introduced sites
-- tracked non-lossily to endpoints.
export
data Group : (0 before, after : FnGraph) -> Type where
  GId    : (0 same : before = after) -> Group before after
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
  resolveFate (GId Refl) u el = singleton (Survives (MkDefSite u el))
  resolveFate (GStep _ _ fate _) u el = fate u el
  resolveFate (GChain g1 g2) u el = stepFate g2 (resolveFate g1 u el)

  public export
  0 stepOneFate : Group mid after -> SiteOutcome mid -> FateOut after
  stepOneFate _ (Erased r) = singleton (Erased r)
  stepOneFate g2 (Survives (MkDefSite w el)) = resolveFate g2 w el

  public export
  0 stepFate : Group mid after -> FateOut mid -> FateOut after
  stepFate g2 outs = concatMapL1 (stepOneFate g2) outs

public export
0 resolveIntros : Group before after -> List (FateOut after, IntroReason)
resolveIntros (GId _) = []
resolveIntros (GStep _ _ _ is) = map (\(s, why) => (singleton (Survives s), why)) is
resolveIntros (GChain g1 g2) = map (mapFst (stepFate g2)) (resolveIntros g1) ++ resolveIntros g2

public export
0 resolveEndpoints : Group before after -> (u : UOpId) -> DefIn before u -> List1 Endpoint
resolveEndpoints g u el = map siteEndpoint (resolveFate g u el)

public export
0 resolveIntroEndpoints : Group before after -> List (List1 Endpoint, IntroReason)
resolveIntroEndpoints g = map (mapFst (map siteEndpoint)) (resolveIntros g)

-- Erased sanity theorem: a 2-step chain 7 -> 9 -> 11 resolves directly to 11 with no dangling 9.
0 chainNoDangling : {0 f1, f2, f3 : FnGraph} -> {0 u7, u9, u11 : UOpId} ->
  (0 i12 : f2.fnId = f1.fnId) -> (0 n12 : f2.fnName = f1.fnName) ->
  (0 i23 : f3.fnId = f2.fnId) -> (0 n23 : f3.fnName = f2.fnName) ->
  (0 e7 : DefIn f1 u7) -> (0 e9 : DefIn f2 u9) -> (0 e11 : DefIn f3 u11) ->
  resolveEndpoints
    (GChain (GStep i12 n12 (\_, _ => singleton (Survives (MkDefSite u9 e9))) [])
            (GStep i23 n23 (\_, _ => singleton (Survives (MkDefSite u11 e11))) []))
    u7 e7 =
    singleton (siteEndpoint (Survives (MkDefSite u11 e11)))
chainNoDangling _ _ _ _ _ _ _ = Refl

remapSrcPure : PullEditTable -> (xs : List UOpId) -> Remap xs
remapSrcPure _   []        = sameSrc []
remapSrcPure tbl (x :: xs) =
  let Remapped rxs same = remapSrcPure tbl xs
  in Remapped (pullResolve tbl x :: rxs) (cong S same)

pullRemapNode : PullEditTable -> UOpNode -> UOpNode
pullRemapNode tbl nd = relabelNode nd.nodeId (pullMove tbl nd.home) nd (remapSrcPure tbl nd.src)

pullRemapRegion : PullEditTable -> RegionNode -> RegionNode
pullRemapRegion tbl rn =
  let stmts' = filter (\u => not (isRemNode tbl u)) rn.stmts
  in MkRegionNode rn.rgnId rn.parent rn.kind rn.args (retainBindings rn stmts').decls stmts' rn.term

pullFilterMapNodes : PullEditTable -> List UOpNode -> List UOpNode
pullFilterMapNodes _   []          = []
pullFilterMapNodes tbl (nd :: rest) =
  if isRemNode tbl nd.nodeId
    then pullFilterMapNodes tbl rest
    else pullRemapNode tbl nd :: pullFilterMapNodes tbl rest

pullFilterMapRgns : PullEditTable -> List RegionNode -> List RegionNode
pullFilterMapRgns _   []          = []
pullFilterMapRgns tbl (rn :: rest) =
  if isRemRgn tbl rn.rgnId
    then pullFilterMapRgns tbl rest
    else pullRemapRegion tbl rn :: pullFilterMapRgns tbl rest

pullApplyGraph : PullEditTable -> FnGraph -> FnGraph
pullApplyGraph tbl (MkFnGraph fid fnm frt froot ns rs) =
  MkFnGraph fid fnm frt froot (pullFilterMapNodes tbl ns) (pullFilterMapRgns tbl rs)

0 pullApplySameName : (tbl : PullEditTable) -> (fg : FnGraph) ->
                      (pullApplyGraph tbl fg).fnName = fg.fnName
pullApplySameName _ (MkFnGraph _ _ _ _ _ _) = Refl

0 elemFilterMapNode : (tbl : PullEditTable) -> (nd : UOpNode) -> (ns : List UOpNode) ->
                      Elem nd ns -> isRemNode tbl nd.nodeId = False ->
                      Elem (pullRemapNode tbl nd) (pullFilterMapNodes tbl ns)
elemFilterMapNode tbl nd (nd :: ns) Here keep with (isRemNode tbl nd.nodeId)
  _ | False = Here
  _ | True  = absurd keep
elemFilterMapNode tbl nd (n :: ns) (There el) keep with (isRemNode tbl n.nodeId)
  _ | False = There (elemFilterMapNode tbl nd ns el keep)
  _ | True  = elemFilterMapNode tbl nd ns el keep

0 elemFilterMapRgn : (tbl : PullEditTable) -> (rn : RegionNode) -> (rs : List RegionNode) ->
                     Elem rn rs -> isRemRgn tbl rn.rgnId = False ->
                     Elem (pullRemapRegion tbl rn) (pullFilterMapRgns tbl rs)
elemFilterMapRgn tbl rn (rn :: rs) Here keep with (isRemRgn tbl rn.rgnId)
  _ | False = Here
  _ | True  = absurd keep
elemFilterMapRgn tbl rn (r :: rs) (There el) keep with (isRemRgn tbl r.rgnId)
  _ | False = There (elemFilterMapRgn tbl rn rs el keep)
  _ | True  = elemFilterMapRgn tbl rn rs el keep

0 remapNodeKeepsId : (tbl : PullEditTable) -> (nd : UOpNode) -> (pullRemapNode tbl nd).nodeId = nd.nodeId
remapNodeKeepsId tbl nd with (remapSrcPure tbl nd.src)
  _ | Remapped _ _ = Refl

0 substTargetDef : {0 before : FnGraph} -> (0 tbl : PullEditTable) ->
                   (0 substOk : All (\kv => DefIn (pullApplyGraph tbl before) (Builtin.snd kv)) (nmToList tbl.substMap)) ->
                   (0 u, target : UOpId) -> (0 eq : nmLookup u.ordinal tbl.substMap = Just target) ->
                   DefIn (pullApplyGraph tbl before) target
substTargetDef tbl substOk u target eq = indexAll (nmLookupInToList u.ordinal target tbl.substMap eq) substOk
0 resolvedTargetFate : {0 before : FnGraph} -> (0 tbl : PullEditTable) ->
                      (0 substOk : All (\kv => DefIn (pullApplyGraph tbl before) (Builtin.snd kv)) (nmToList tbl.substMap)) ->
                      (0 u, target : UOpId) -> (0 eq : nmLookup u.ordinal tbl.substMap = Just target) ->
                      FateOut (pullApplyGraph tbl before)
resolvedTargetFate {before} tbl substOk u target eq =
  case findDefIn (pullApplyGraph tbl before) target of
    Just d  => singleton (Survives (MkDefSite target d))
    Nothing => singleton (Survives (MkDefSite target (substTargetDef tbl substOk u target eq)))

export
0 pullExactFate : (0 before : FnGraph) -> {0 cands : List PullCandidate} -> (0 tbl : PullEditTable) ->
                  (0 valid : ValidPullTable before (pullApplyGraph tbl before) cands tbl) ->
                  (u : UOpId) -> DefIn before u -> FateOut (pullApplyGraph tbl before)
pullExactFate (MkFnGraph fid fnm frt froot ns rs) tbl valid u (InNode nd nIn eq) with (isRemNode tbl nd.nodeId) proof rem
  _ | False =
        let 0 el' = elemFilterMapNode tbl nd ns nIn rem
            0 idEq = trans (remapNodeKeepsId tbl nd) eq
        in singleton (Survives (MkDefSite u (InNode (pullRemapNode tbl nd) el' idEq)))
  _ | True with (nmLookup u.ordinal tbl.substMap) proof sEq
    _ | Nothing = singleton (Erased EraseLoweredOp)
    _ | Just target = resolvedTargetFate {before = MkFnGraph fid fnm frt froot ns rs} tbl valid.substTargetsDef u target sEq
pullExactFate (MkFnGraph fid fnm frt froot ns rs) tbl valid u (InFormal r rIn a aIn eq) with (isRemRgn tbl r.rgnId) proof rem
  _ | False =
        let 0 rEl' = elemFilterMapRgn tbl r rs rIn rem
        in singleton (Survives (MkDefSite u (InFormal (pullRemapRegion tbl r) rEl' a aIn eq)))
  _ | True with (nmLookup u.ordinal tbl.substMap) proof sEq
    _ | Nothing = singleton (Erased EraseDroppedFormal)
    _ | Just target = resolvedTargetFate {before = MkFnGraph fid fnm frt froot ns rs} tbl valid.substTargetsDef u target sEq

public export
cafWrapNewRoot : FnGraph -> RegionId
cafWrapNewRoot fg = fst (allot (regionCapacity fg))

public export
cafWrapMId : FnGraph -> UOpId
cafWrapMId fg = fst (allot (definitionCapacity fg))

public export
cafWrapFId : FnGraph -> UOpId
cafWrapFId fg = fst (allot (snd (allot (definitionCapacity fg))))

public export
cafWrapRId : FnGraph -> UOpId
cafWrapRId fg = fst (allot (snd (allot (snd (allot (definitionCapacity fg))))))

public export
cafWrapMNd : FnGraph -> UOpNode
cafWrapMNd fg = (mkStmtNode (cafWrapMId fg) (TMemo fg.retTy) (cafWrapNewRoot fg) [] (InstMemoDelay True fg.root)).node

public export
cafWrapFNd : FnGraph -> UOpNode
cafWrapFNd fg = (mkStmtNode (cafWrapFId fg) fg.retTy (cafWrapNewRoot fg) [cafWrapMId fg] (InstMemoForce (MkLoc "" 0 0)) {result = Refl}).node

public export
cafWrapRNd : FnGraph -> UOpNode
cafWrapRNd fg = (mkTermNode (cafWrapRId fg) (cafWrapNewRoot fg) [cafWrapFId fg] InstReturn).node

public export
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
      mId = cafWrapMId fg
      fId = cafWrapFId fg
      rId = cafWrapRId fg
      rootRgn = MkRegionNode newRoot Nothing RgnFnBody [] [] [mId, fId] rId
      rgs' = map (cafWrapRgn fg.root newRoot) fg.regions ++ [rootRgn]
  in MkFnGraph fg.fnId fg.fnName fg.retTy newRoot (fg.nodes ++ [cafWrapMNd fg, cafWrapFNd fg, cafWrapRNd fg]) rgs'

0 cafWrapSameName : (fg : FnGraph) -> (cafWrapGraph fg).fnName = fg.fnName
cafWrapSameName _ = Refl

0 cafWrapFate : (0 fg : FnGraph) -> (u : UOpId) -> DefIn fg u -> FateOut (cafWrapGraph fg)
cafWrapFate fg u (InNode nd nIn eq) =
  singleton (Survives (MkDefSite u (InNode nd (elemAppendLeft nIn) eq)))
cafWrapFate fg u (InFormal r rIn a aIn eq) =
  let 0 rIn' = elemAppendLeft (elemMap (cafWrapRgn fg.root (cafWrapNewRoot fg)) rIn)
      0 aIn' = replace {p = Elem a} (sym (cafWrapRgnArgs fg.root (cafWrapNewRoot fg) r)) aIn
  in singleton (Survives (MkDefSite u (InFormal (cafWrapRgn fg.root (cafWrapNewRoot fg) r) rIn' a aIn' eq)))

0 cafWrapIntros : (0 fg : FnGraph) -> List (DefSite (cafWrapGraph fg), IntroReason)
cafWrapIntros fg =
  [ (MkDefSite (cafWrapMId fg) (InNode (cafWrapMNd fg) (elemAppendRight fg.nodes Here) Refl), IntroRewrite)
  , (MkDefSite (cafWrapFId fg) (InNode (cafWrapFNd fg) (elemAppendRight fg.nodes (There Here)) Refl), IntroRewrite)
  , (MkDefSite (cafWrapRId fg) (InNode (cafWrapRNd fg) (elemAppendRight fg.nodes (There (There Here))) Refl), IntroRewrite) ]

public export
record TailCallEdit where
  constructor MkTailCallEdit
  rgnId  : RegionId
  termId : UOpId
  callee : FnId
  callId : UOpId
  args   : List UOpId

public export
tailToCallNode : Ty -> NatMap TailCallEdit -> UOpNode -> UOpNode
tailToCallNode retTy byTerm nd = case nmLookup nd.nodeId.ordinal byTerm of
  Just e  => (mkTermNode nd.nodeId e.rgnId [e.callId] InstReturn).node
  Nothing => nd

0 tailToCallNodeId : (retTy : Ty) -> (byTerm : NatMap TailCallEdit) -> (nd : UOpNode) ->
                     (tailToCallNode retTy byTerm nd).nodeId = nd.nodeId
tailToCallNodeId _ byTerm nd with (nmLookup nd.nodeId.ordinal byTerm)
  _ | Just _  = Refl
  _ | Nothing = Refl

public export
tailToCallRgn : NatMap TailCallEdit -> RegionNode -> RegionNode
tailToCallRgn byRgn rn = case nmLookup rn.rgnId.ordinal byRgn of
  Just e  => { stmts := rn.stmts ++ [e.callId] } rn
  Nothing => rn

0 tailToCallRgnArgs : (byRgn : NatMap TailCallEdit) -> (rn : RegionNode) ->
                      (tailToCallRgn byRgn rn).args = rn.args
tailToCallRgnArgs byRgn (MkRegionNode rid par knd args ds ss trm) with (nmLookup rid.ordinal byRgn)
  _ | Just _  = Refl
  _ | Nothing = Refl

public export
tailToCallAddedNode : Ty -> TailCallEdit -> UOpNode
tailToCallAddedNode retTy e = (mkStmtNode e.callId retTy e.rgnId e.args (InstCall e.callee) {result = Refl}).node

public export
tailToCallAdded : Ty -> List TailCallEdit -> List UOpNode
tailToCallAdded retTy = map (tailToCallAddedNode retTy)

tailToCallGraph : NatMap TailCallEdit -> NatMap TailCallEdit -> List TailCallEdit -> FnGraph -> FnGraph
tailToCallGraph byTerm byRgn edits fg =
  MkFnGraph fg.fnId fg.fnName fg.retTy fg.root
    (map (tailToCallNode fg.retTy byTerm) fg.nodes ++ tailToCallAdded fg.retTy edits)
    (map (tailToCallRgn byRgn) fg.regions)

0 tailToCallSameName : (byTerm, byRgn : NatMap TailCallEdit) -> (edits : List TailCallEdit) -> (fg : FnGraph) ->
                       (tailToCallGraph byTerm byRgn edits fg).fnName = fg.fnName
tailToCallSameName _ _ _ _ = Refl

0 tailToCallFate : (0 byTerm, byRgn : NatMap TailCallEdit) -> (0 edits : List TailCallEdit) -> (0 fg : FnGraph) ->
                   (u : UOpId) -> DefIn fg u -> FateOut (tailToCallGraph byTerm byRgn edits fg)
tailToCallFate byTerm byRgn edits fg u (InNode nd nIn eq) =
  let 0 el' = elemAppendLeft (elemMap (tailToCallNode fg.retTy byTerm) nIn)
      0 idEq = trans (tailToCallNodeId fg.retTy byTerm nd) eq
  in singleton (Survives (MkDefSite u (InNode (tailToCallNode fg.retTy byTerm nd) el' idEq)))
tailToCallFate byTerm byRgn edits fg u (InFormal r rIn a aIn eq) =
  let 0 rIn' = elemMap (tailToCallRgn byRgn) rIn
      0 aIn' = replace {p = Elem a} (sym (tailToCallRgnArgs byRgn r)) aIn
  in singleton (Survives (MkDefSite u (InFormal (tailToCallRgn byRgn r) rIn' a aIn' eq)))

0 tailToCallIntrosGo : (0 retTy : Ty) -> (0 base : List UOpNode) -> (0 es : List TailCallEdit) ->
                       (0 full : List UOpNode) ->
                       (0 sub : (nd : UOpNode) -> Elem nd (map (tailToCallAddedNode retTy) es) -> Elem nd full) ->
                       (0 fg : FnGraph) -> (0 eqN : fg.nodes = base ++ full) ->
                       List (DefSite fg, IntroReason)
tailToCallIntrosGo _ _ [] _ _ _ _ = []
tailToCallIntrosGo retTy base (e :: es) full sub fg eqN =
  let 0 el = replace {p = Elem (tailToCallAddedNode retTy e)} (sym eqN) (elemAppendRight base (sub (tailToCallAddedNode retTy e) Here))
  in (MkDefSite e.callId (InNode (tailToCallAddedNode retTy e) el Refl), IntroRewrite)
     :: tailToCallIntrosGo retTy base es full (\m, p => sub m (There p)) fg eqN

0 tailToCallIntros : (0 byTerm, byRgn : NatMap TailCallEdit) -> (0 edits : List TailCallEdit) -> (0 fg : FnGraph) ->
                     List (DefSite (tailToCallGraph byTerm byRgn edits fg), IntroReason)
tailToCallIntros byTerm byRgn edits fg =
  tailToCallIntrosGo fg.retTy (map (tailToCallNode fg.retTy byTerm) fg.nodes) edits
    (tailToCallAdded fg.retTy edits) (\_, p => p) (tailToCallGraph byTerm byRgn edits fg) Refl

public export
0 TailOrigin : FnGraph -> TailCallEdit -> Type
TailOrigin before e = Exists (\tn => (Elem tn before.nodes, tn.nodeId = e.termId, tn.home = e.rgnId,
                                      tn.instr = InstTailCall e.callee, tn.src = e.args))

public export
0 TailEditValid : NatMap TailCallEdit -> NatMap TailCallEdit -> FnGraph -> TailCallEdit -> Type
TailEditValid byTerm byRgn before e =
  ( nmLookup e.termId.ordinal byTerm = Just e
  , nmLookup e.rgnId.ordinal byRgn = Just e
  , TailOrigin before e )

public export
0 ValidTailCallEdits : NatMap TailCallEdit -> NatMap TailCallEdit -> List TailCallEdit -> FnGraph -> Type
ValidTailCallEdits byTerm byRgn edits before = All (TailEditValid byTerm byRgn before) edits

0 allTailLaws : (retTy : Ty) -> (edits : List TailCallEdit) ->
                All (\e => TailToCallSteps retTy e.rgnId e.termId e.callId e.callee e.args) edits
allTailLaws _ [] = []
allTailLaws retTy (e :: es) = tailToCallSteps retTy e.rgnId e.termId e.callId e.callee e.args :: allTailLaws retTy es

public export
plainAt : Maybe LayoutTable -> HwTarget -> UIRModule -> List Nat
plainAt place hw m = mapMaybe (\s => if s.needsRC then Nothing else Just s.sumId) (fromMaybe (computeLayouts m hw) place).sums

public export
copied : HwTarget -> UIRModule -> List Nat
copied = plainAt Nothing

||| Single sealed precondition separating logical (`Nothing`) from physical (`Just lay`)
||| edits so a physical rewrite can never pretend to be a pure logical step.
public export
data LocalPre : (0 place : Maybe LayoutTable) -> Type where
  PreLogical  : LocalPre Nothing
  PrePhysical : (plan : LayoutPlan lay) -> (0 exact : buildLayoutPlan lay = Right plan) ->
                LocalPre (Just lay)

public export
0 ReplacementLaw : Phase -> List Nat -> FnGraph -> FnGraph -> Type
ReplacementLaw p plain before after =
  {0 imports : RustRegistry} -> (0 m : LinkedMod p imports plain) ->
  (0 linked : LinkedProof p imports (replaceInMod after m.mod)) ->
  FnModLaw m (MkLinkedMod {plain} (replaceInMod after m.mod) linked) before after

-- Closed semantic rule algebra tied to fixed operational bisimulation (`FnModLaw`)
-- or proved-once `PullDenseLaw`.
export
data Rule : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) ->
            (0 before, after : FnGraph) -> (0 sites : Group before after) -> Type where
  RSeq : (0 first : Rule place p plain f mid g1) ->
         (0 second : Rule place p plain mid h g2) ->
         Rule place p plain f h (GChain g1 g2)
  Head : {0 a, b : OwnershipMode} -> {0 args : List BlockArg} -> (0 params : args = [MkBlockArg x TBool a, MkBlockArg y TBool b]) ->
         (0 apart : Data.List.nub [x,y,u,v,t] = [x,y,u,v,t]) -> (0 storage : elem sid plain = True) ->
         (0 box : readNode u (TSum sid) r [x,y] (InstCon sid cid FreshCell) = Right con) ->
         (0 read : readNode v TBool r [u] (InstField sid cid 0) = Right field) ->
         (0 give : readNode t TUnit r [v] InstReturn = Right ret) ->
         (0 boxId : con.nodeId = u) -> (0 readId : field.nodeId = v) -> (0 giveId : ret.nodeId = t) ->
         (0 law : HeadSteps sid cid con field ret (mkTermNode t r [x] InstReturn).node) ->
         Rule Nothing PhPostArrays plain
              (MkFnGraph fn name TBool r [con,field,ret] [MkRegionNode r Nothing RgnFnBody args [] [u,v] t])
              (MkFnGraph fn name TBool r [(mkTermNode t r [x] InstReturn).node] [MkRegionNode r Nothing RgnFnBody args [] [] t])
              (GStep Refl Refl Definitions.headFate [])
  PullStep : {0 ps : List PullCandidate} -> {0 tbl : PullEditTable} ->
             (0 sig : graphSignature (pullApplyGraph tbl before) = graphSignature before) ->
             (0 cands : All (\c => (Elem c.producer before.nodes, classifyPull before c.producer = CanFusePull c Refl)) ps) ->
             (0 nonEmpty : NonEmpty ps) ->
             (0 valid : ValidPullTable before (pullApplyGraph tbl before) ps tbl) ->
             (0 laws : All PullCandidateLaw ps) ->
             (0 shrinks : LT (countBuilds (pullApplyGraph tbl before)) (countBuilds before)) ->
             Rule Nothing PhPostDefunc plain before (pullApplyGraph tbl before)
               (GStep (cong (.fnId) sig) (pullApplySameName tbl before) (pullExactFate before tbl valid) [])
  CafWrapStep : {0 before : FnGraph} ->
                (0 sig : graphSignature (cafWrapGraph before) = graphSignature before) ->
                (0 nullary : before.rootArgs = Just []) ->
                (0 noTails : anyList ((== OpTailCall) . (.op)) before.nodes = False) ->
                (0 law : CafWrapSteps before.retTy before.root (cafWrapNewRoot before)
                                      (cafWrapMId before) (cafWrapFId before) (cafWrapRId before)) ->
                Rule Nothing PhPostArrays plain before (cafWrapGraph before)
                  (GStep (cong (.fnId) sig) (cafWrapSameName before) (cafWrapFate before) (cafWrapIntros before))
  TailToCallStep : {0 before : FnGraph} -> {0 byTerm, byRgn : NatMap TailCallEdit} ->
                   {0 edits : List TailCallEdit} ->
                   (0 sig : graphSignature (tailToCallGraph byTerm byRgn edits before) = graphSignature before) ->
                   (0 nonEmpty : NonEmpty edits) ->
                   (0 valid : ValidTailCallEdits byTerm byRgn edits before) ->
                   (0 laws : All (\e => TailToCallSteps before.retTy e.rgnId e.termId e.callId e.callee e.args) edits) ->
                   Rule Nothing PhPostArrays plain before (tailToCallGraph byTerm byRgn edits before)
                     (GStep (cong (.fnId) sig) (tailToCallSameName byTerm byRgn edits before)
                            (tailToCallFate byTerm byRgn edits before) (tailToCallIntros byTerm byRgn edits before))
  RSemStep : (0 pre : LocalPre place) ->
             (0 sig : graphSignature after = graphSignature before) ->
             (0 sites : Group before after) ->
             (0 law : ReplacementLaw p plain before after) ->
             Rule place p plain before after sites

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
0 localRule : (0 pre : LocalPre place) ->
              (0 sig : graphSignature after = graphSignature before) ->
              (0 sameName : after.fnName = before.fnName) ->
              (0 fate : (u : UOpId) -> DefIn before u -> FateOut after) ->
              (0 intros : List (DefSite after, IntroReason)) ->
              (0 law : ReplacementLaw p plain before after) ->
              Rule place p plain before after (GStep (cong (.fnId) sig) sameName fate intros)
localRule pre sig sameName fate intros law =
  RSemStep pre sig (GStep (cong (.fnId) sig) sameName fate intros) law

export
applyLocal : {0 before : FnGraph} -> (after : FnGraph) ->
             (0 pre : LocalPre place) ->
             (0 sig : graphSignature after = graphSignature before) ->
             (0 sameName : after.fnName = before.fnName) ->
             (0 fate : (u : UOpId) -> DefIn before u -> FateOut after) ->
             (0 intros : List (DefSite after, IntroReason)) ->
             (0 law : ReplacementLaw p plain before after) ->
             Edit place p plain before
applyLocal after pre sig sameName fate intros law =
  Used after (localRule pre sig sameName fate intros law)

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

data Examined : (0 n : UOpNode) -> Type where
  Fields : (u : UOpId) -> (ty : Ty) -> (r : RegionId) -> (xs : List UOpId) -> (i : Instruction) ->
           (0 eq : readNode u ty r xs i = Right n) -> Examined n

examine : (n : UOpNode) -> Examined n
examine n = Fields n.nodeId n.ty n.home n.src n.instr (allocatedReadback n)

0 exact : (n : UOpNode) -> readNode n.nodeId n.ty n.home n.src n.instr = Right m -> m = n
exact n read = case trans (sym read) (allocatedReadback n) of Refl => Refl

-- Transport the three wires together. Synthesising a rewrite motive at
-- each wire unfolds the evaluator inside the law three times.
0 atWires : {0 sid, cid : Nat} -> {0 con, con', field, field', ret, ret', direct : UOpNode} ->
            (0 box : con = con') -> (0 read : field = field') -> (0 give : ret = ret') ->
            HeadSteps sid cid con' field' ret' direct -> HeadSteps sid cid con field ret direct
atWires Refl Refl Refl steps = steps

export
project : (plain : List Nat) -> (f : FnGraph) -> Maybe (Edit Nothing PhPostArrays plain f)
project plain (MkFnGraph fn name TBool r [con,field,ret]
  [MkRegionNode region Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [u,v] t]) = do
  let Fields i (TSum sid) h [first,second] (InstCon s cid FreshCell) box = examine con | _ => Nothing
  let Fields j TBool k [p] (InstField s' c 0) read = examine field | _ => Nothing
  let Fields z TUnit l [q] InstReturn give = examine ret | _ => Nothing
  let Yes ids = decEq (the (List UOpId) [i,j,z,first,second,p,q]) (the (List UOpId) [u,v,t,x,y,u,v]) | No _ => Nothing
  let Yes homes = decEq (the (List RegionId) [region,h,k,l]) (the (List RegionId) [r,r,r,r]) | No _ => Nothing
  let Yes tags = decEq (the (List Nat) [s,s',c]) (the (List Nat) [sid,sid,cid]) | No _ => Nothing
  let Yes apart = decEq (Data.List.nub [x,y,u,v,t]) (the (List UOpId) [x,y,u,v,t]) | No _ => Nothing
  let IsTrue ok = decideBool (elem sid plain) | IsFalse _ => Nothing
  Just (issue sid cid ids homes tags apart ok box read give)
  where
    issue : {0 home : RegionId} -> (sid, cid : Nat) ->
            (0 ids : the (List UOpId) [i,j,z,first,second,p,q] = [u,v,t,x,y,u,v]) ->
            (0 homes : the (List RegionId) [home,h,k,l] = [r,r,r,r]) ->
            (0 tags : the (List Nat) [s,s',c] = [sid,sid,cid]) ->
            (0 apart : Data.List.nub [x,y,u,v,t] = [x,y,u,v,t]) ->
            (0 ok : elem sid plain = True) ->
            (0 box : readNode i (TSum sid) h [first,second] (InstCon s cid FreshCell) = Right con) ->
            (0 read : readNode j TBool k [p] (InstField s' c 0) = Right field) ->
            (0 give : readNode z TUnit l [q] InstReturn = Right ret) ->
            Edit Nothing PhPostArrays plain (MkFnGraph fn name TBool r [con,field,ret]
              [MkRegionNode home Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [u,v] t])
    issue sid cid Refl Refl Refl apart ok box read give =
      let 0 bEq = Edits.exact (allocatedNode u (TSum sid) r [x,y] (InstCon sid cid FreshCell)) box
          0 rEq = Edits.exact (allocatedNode v TBool r [u] (InstField sid cid 0)) read
          0 gEq = Edits.exact (mkTermNode t r [v] InstReturn).node give
          0 steps = atWires {sid} {cid} {direct = (mkTermNode t r [x] InstReturn).node}
                            bEq rEq gEq (headSteps sid cid r x y u v t)
      in Used (MkFnGraph fn name TBool r [(mkTermNode t r [x] InstReturn).node]
                [MkRegionNode r Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [] t])
              (Head {fn} {name} {a} {b} Refl apart ok box read give
                    (cong (.nodeId) bEq) (cong (.nodeId) rEq) (cong (.nodeId) gEq) steps)
project _ _ = Nothing

public export
data PullRoundResult : (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  NoPullCandidates : (muts : List UOpId) -> (0 complete : FnArrayComplete f muts) ->
                     PullRoundResult plain f
  FusedPullStep    : (after : FnGraph) -> {0 grp : Group f after} ->
                     (0 rule : Rule Nothing PhPostDefunc plain f after grp) ->
                     (fusedCount : Nat) ->
                     (0 shrinks : LT (countBuilds after) (countBuilds f)) ->
                     PullRoundResult plain f
  FuseStepFailed   : (err : PullLookupError) -> PullRoundResult plain f

finishPullRound : {0 plain : List Nat} -> (fg0 : FnGraph) ->
                  (fusable : List (VerifiedPull fg0 (buildPullIndex fg0))) ->
                  (0 ne : NonEmpty fusable) ->
                  (tbl : PullEditTable) ->
                  PullRoundResult plain fg0
finishPullRound {plain} fg0 fusable ne tbl =
  go (pullApplyGraph tbl fg0) Refl
  where
    mkRes : (after : FnGraph) -> {0 g : FnGraph} -> (0 eq : after = g) ->
            {0 grp : Group fg0 g} ->
            (0 rule : Rule Nothing PhPostDefunc plain fg0 g grp) ->
            (fusedCnt : Nat) ->
            (0 lt : LT (countBuilds g) (countBuilds fg0)) ->
            PullRoundResult plain fg0
    mkRes after Refl rule fc lt = FusedPullStep after rule fc lt

    go : (after : FnGraph) -> (0 eqAfter : after = pullApplyGraph tbl fg0) -> PullRoundResult plain fg0
    go after eqAfter =
      case checkValidPullTableAt fg0 (map (.cand) fusable) tbl after of
           Left err => FuseStepFailed err
           Right (Element () checked) => case sameSignatureDec after fg0 of
             No _ => FuseStepFailed (ErrPullSignatureChanged fg0.fnId)
             Yes sigEq => case isLTE (S (countBuilds after)) (countBuilds fg0) of
               No _ => FuseStepFailed (ErrPullNoDecrease (countBuilds after) (countBuilds fg0))
               Yes ltProof =>
                 let fusedCnt = length fusable
                     0 valid = replace {p = \g => ValidPullTable fg0 g (map (.cand) fusable) tbl} eqAfter checked
                     0 cands = toCandAll {fg0} fusable
                     0 sigP = replace {p = \g => graphSignature g = graphSignature fg0} eqAfter sigEq
                     0 ltP = replace {p = \g => LT (countBuilds g) (countBuilds fg0)} eqAfter ltProof
                     0 rule = PullStep {plain} {before = fg0} {tbl} sigP cands (nonEmptyMap ne) valid (allPullLaws (map (.cand) fusable)) ltP
                 in mkRes after eqAfter rule fusedCnt ltP

export
fusePullRoundST : {0 plain : List Nat} -> (fg0 : FnGraph) -> ST s (PullRoundResult plain fg0)
fusePullRoundST fg0 = do
  case scanNodes fg0 (buildPullIndex fg0) fg0.nodes (allElemSelf fg0.nodes) of
    ScanErr err => pure (FuseStepFailed err)
    ScanKeep muts kept mutOk => pure (NoPullCandidates muts (kept, mutOk))
    ScanFuse fusable ne => do
      Right tbl <- buildPullTable fg0 (map (.cand) fusable) | Left err => pure (FuseStepFailed err)
      pure (finishPullRound fg0 fusable ne tbl)

-- Keep these counterexamples inside the constructor boundary so the failure
-- is an invalid use of a rule, not a missing constructor.
ids2x2 : (Vect 16 UOpId, Vect 4 RegionId, FnId)
ids2x2 =
  let (us, _) = allotAll 16 emptyBound
      (rs, _) = allotAll 4 emptyBound
      (fn, _) = allot emptyBound
  in (us, rs, fn)

i64Ty2x2 : Ty
i64Ty2x2 = TInt W64 Signed

mkConst2x2 : UOpId -> RegionId -> Integer -> UOpNode
mkConst2x2 u r v = allocatedNode u i64Ty2x2 r [] (InstConst (CBits W64 Signed v))

uX2, uE02, uE12, uC02, uC12, uPI2, uPJ2, uB2, uBT2, uA2, uS2, uRes2, uRet2 : UOpId
uX2   = index 0  (Builtin.fst ids2x2)
uE02  = index 1  (Builtin.fst ids2x2)
uE12  = index 2  (Builtin.fst ids2x2)
uC02  = index 3  (Builtin.fst ids2x2)
uC12  = index 4  (Builtin.fst ids2x2)
uPI2  = index 5  (Builtin.fst ids2x2)
uPJ2  = index 6  (Builtin.fst ids2x2)
uB2   = index 7  (Builtin.fst ids2x2)
uBT2  = index 8  (Builtin.fst ids2x2)
uA2   = index 9  (Builtin.fst ids2x2)
uS2   = index 10 (Builtin.fst ids2x2)
uRes2 = index 11 (Builtin.fst ids2x2)
uRet2 = index 12 (Builtin.fst ids2x2)

rRoot2, rBody2 : RegionId
rRoot2 = index 0 (Builtin.fst (Builtin.snd ids2x2))
rBody2 = index 1 (Builtin.fst (Builtin.snd ids2x2))

fn2Id : FnId
fn2Id = Builtin.snd (Builtin.snd ids2x2)

bNd2, btNd2, aNd2, sNd2, rNd2, tNd2 : UOpNode
bNd2  = allocatedNode uB2 (TArray 2 i64Ty2x2) rRoot2 [uE02, uE12] (InstArrayBuild 2 rBody2)
btNd2 = allocatedNode uBT2 i64Ty2x2 rBody2 [uPJ2] InstReturn
aNd2  = allocatedNode uA2 i64Ty2x2 rRoot2 [uB2, uC02, uC12] InstArrayIndex
sNd2  = allocatedNode uS2 i64Ty2x2 rRoot2 [uX2, uC02] (InstAlu AluAdd)
rNd2  = allocatedNode uRes2 (TSum 0) rRoot2 [uX2, uA2, uS2] (InstCon 0 0 FreshCell)
tNd2  = allocatedNode uRet2 (TSum 0) rRoot2 [uRes2] InstReturn

rootR2, bodyR2 : RegionNode
rootR2 = MkRegionNode rRoot2 Nothing RgnFnBody [MkBlockArg uX2 i64Ty2x2 Borrow] [] [uE02, uE12, uC02, uC12, uB2, uA2, uS2, uRes2] uRet2
bodyR2 = MkRegionNode rBody2 (Just rRoot2) RgnArrayBody [MkBlockArg uPI2 i64Ty2x2 Borrow, MkBlockArg uPJ2 i64Ty2x2 Borrow] [] [] uBT2

pull2x2Before : FnGraph
pull2x2Before =
  MkFnGraph fn2Id "pull2x2" (TSum 0) rRoot2
    [mkConst2x2 uE02 rRoot2 2, mkConst2x2 uE12 rRoot2 2, mkConst2x2 uC02 rRoot2 0, mkConst2x2 uC12 rRoot2 1, bNd2, btNd2, aNd2, sNd2, rNd2, tNd2]
    [rootR2, bodyR2]

pull2x2Tbl : PullEditTable
pull2x2Tbl = MkPullEditTable
  (nmInsert uA2.ordinal uC12 (nmInsert uPJ2.ordinal uC12 (nmInsert uPI2.ordinal uC02 NLeaf)))
  (nmInsert rBody2.ordinal rRoot2 NLeaf)
  (nmInsert uBT2.ordinal () (nmInsert uB2.ordinal () (nmInsert uA2.ordinal () (nmInsert uPJ2.ordinal () (nmInsert uPI2.ordinal () NLeaf)))))

pull2x2Cand : PullCandidate
pull2x2Cand = MkPullCandidate aNd2 bNd2 bodyR2 btNd2 uPJ2 [(uPI2, uC02), (uPJ2, uC12)]

0 pull2x2DenseDistinguishes :
  ( listGetAt (flatOffset [2, 2] [0, 1]) (buildRowMajor [2, 2] (\cs => the (Value (TSum 0)) (VPlain 0 (index 1 cs) []))) = Just (VPlain 0 1 [])
  , listGetAt (flatOffset [2, 2] [1, 0]) (buildRowMajor [2, 2] (\cs => the (Value (TSum 0)) (VPlain 0 (index 1 cs) []))) = Just (VPlain 0 0 []) )
pull2x2DenseDistinguishes = (Refl, Refl)

0 transpose2x2Rejected :
  listGetAt (flatOffset [2, 2] [0, 1]) (buildRowMajor [2, 2] (\cs => the (Value (TSum 0)) (VPlain 0 (index 1 cs) []))) = Just (VPlain 0 0 []) -> Void
transpose2x2Rejected eq = case eq of {}

0 droppedStrictUseRejected :
  {0 after : FnGraph} -> ValidPullTable Edits.pull2x2Before after [Edits.pull2x2Cand]
    (MkPullEditTable
      Edits.pull2x2Tbl.substMap
      Edits.pull2x2Tbl.moveMap
      (nmInsert Edits.uS2.ordinal () Edits.pull2x2Tbl.remNodes)) -> Void
droppedStrictUseRejected v =
  let bad = v.noExtraNodeRem
      elS = indexAll (There (There (There (There (There (There (There Here))))))) bad
  in case elS Refl of
       There (There (There p)) => case p of {}

0 survivingFormalRetargetRejected :
  {0 after : FnGraph} -> ValidPullTable Edits.pull2x2Before after [Edits.pull2x2Cand]
    (MkPullEditTable
      (nmInsert Edits.uX2.ordinal Edits.uC12 Edits.pull2x2Tbl.substMap)
      Edits.pull2x2Tbl.moveMap
      Edits.pull2x2Tbl.remNodes) -> Void
survivingFormalRetargetRejected v =
  let fAll = indexAll Here v.keepSurvFormalId Refl
      (_, substEq) = indexAll Here fAll
  in absurd substEq

0 unrelatedRgnMoveRejected :
  {0 after : FnGraph} -> ValidPullTable Edits.pull2x2Before after [Edits.pull2x2Cand]
    (MkPullEditTable
      Edits.pull2x2Tbl.substMap
      (nmInsert Edits.rRoot2.ordinal Edits.rBody2 Edits.pull2x2Tbl.moveMap)
      Edits.pull2x2Tbl.remNodes) -> Void
unrelatedRgnMoveRejected v = case indexAll Here v.noExtraRgnRem Refl of
  There el => case el of {}

0 pull2x2Endpoints :
  (0 v : ValidPullTable Edits.pull2x2Before (pullApplyGraph Edits.pull2x2Tbl Edits.pull2x2Before) [Edits.pull2x2Cand] Edits.pull2x2Tbl) ->
  ( map Definitions.siteEndpoint (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl v Edits.uX2 (InFormal Edits.rootR2 Here (MkBlockArg Edits.uX2 Edits.i64Ty2x2 Borrow) Here Refl)) = singleton (KeptFormal Edits.rRoot2 Edits.uX2)
  , map Definitions.siteEndpoint (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl v Edits.uS2 (InNode Edits.sNd2 (There (There (There (There (There (There (There Here))))))) Refl)) = singleton (KeptNode Edits.uS2)
  , map Definitions.siteEndpoint (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl v Edits.uRet2 (InNode Edits.tNd2 (There (There (There (There (There (There (There (There (There Here))))))))) Refl)) = singleton (KeptNode Edits.uRet2)
  , map Definitions.siteEndpoint (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl v Edits.uA2 (InNode Edits.aNd2 (There (There (There (There (There (There Here)))))) Refl)) = singleton (KeptNode Edits.uC12)
  , map Definitions.siteEndpoint (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl v Edits.uPI2 (InFormal Edits.bodyR2 (There Here) (MkBlockArg Edits.uPI2 Edits.i64Ty2x2 Borrow) Here Refl)) = singleton (KeptNode Edits.uC02)
  , map Definitions.siteEndpoint (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl v Edits.uPJ2 (InFormal Edits.bodyR2 (There Here) (MkBlockArg Edits.uPJ2 Edits.i64Ty2x2 Borrow) (There Here) Refl)) = singleton (KeptNode Edits.uC12)
  , map Definitions.siteEndpoint (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl v Edits.uB2 (InNode Edits.bNd2 (There (There (There (There Here)))) Refl)) = singleton (Lost EraseLoweredOp)
  , map Definitions.siteEndpoint (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl v Edits.uBT2 (InNode Edits.btNd2 (There (There (There (There (There Here))))) Refl)) = singleton (Lost EraseLoweredOp) )
pull2x2Endpoints _ = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

0 lyingFormalErasedRejected :
  (0 v : ValidPullTable Edits.pull2x2Before (pullApplyGraph Edits.pull2x2Tbl Edits.pull2x2Before) [Edits.pull2x2Cand] Edits.pull2x2Tbl) ->
  map Definitions.siteEndpoint (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl v Edits.uX2 (InFormal Edits.rootR2 Here (MkBlockArg Edits.uX2 Edits.i64Ty2x2 Borrow) Here Refl)) =
    singleton (Lost EraseLoweredOp) -> Void
lyingFormalErasedRejected _ eq = case eq of {}

failing "Mismatch between"
  swappedSameTypeResultRejected :
    {0 plain : List Nat} ->
    {0 cands : All (\c => (Elem c.producer Edits.pull2x2Before.nodes, classifyPull Edits.pull2x2Before c.producer = CanFusePull c Refl)) [Edits.pull2x2Cand]} ->
    {0 valid : ValidPullTable Edits.pull2x2Before (pullApplyGraph Edits.pull2x2Tbl Edits.pull2x2Before) [Edits.pull2x2Cand] Edits.pull2x2Tbl} ->
    let swapped = MkFnGraph Edits.fn2Id "pull2x2" (TSum 0) Edits.rRoot2
                    [ Edits.mkConst2x2 Edits.uE02 Edits.rRoot2 2, Edits.mkConst2x2 Edits.uE12 Edits.rRoot2 2, Edits.mkConst2x2 Edits.uC02 Edits.rRoot2 0, Edits.mkConst2x2 Edits.uC12 Edits.rRoot2 1
                    , allocatedNode Edits.uS2 Edits.i64Ty2x2 Edits.rRoot2 [Edits.uX2, Edits.uC02] (InstAlu AluAdd)
                    , allocatedNode Edits.uRes2 (TSum 0) Edits.rRoot2 [Edits.uC12, Edits.uX2, Edits.uS2] (InstCon 0 0 FreshCell)
                    , allocatedNode Edits.uRet2 (TSum 0) Edits.rRoot2 [Edits.uRes2] InstReturn ]
                    [ MkRegionNode Edits.rRoot2 Nothing RgnFnBody [MkBlockArg Edits.uX2 Edits.i64Ty2x2 Borrow] [] [Edits.uE02, Edits.uE12, Edits.uC02, Edits.uC12, Edits.uS2, Edits.uRes2] Edits.uRet2 ]
    in Rule Nothing PhPostDefunc plain Edits.pull2x2Before swapped
         (GStep Refl Refl (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl valid) [])
  swappedSameTypeResultRejected =
    PullStep Refl cands IsNonEmpty valid (allPullLaws [Edits.pull2x2Cand]) (LTESucc LTEZero)

failing "Mismatch between"
  omittedStrictUseAfterRejected :
    {0 plain : List Nat} ->
    {0 cands : All (\c => (Elem c.producer Edits.pull2x2Before.nodes, classifyPull Edits.pull2x2Before c.producer = CanFusePull c Refl)) [Edits.pull2x2Cand]} ->
    {0 valid : ValidPullTable Edits.pull2x2Before (pullApplyGraph Edits.pull2x2Tbl Edits.pull2x2Before) [Edits.pull2x2Cand] Edits.pull2x2Tbl} ->
    let dropped = MkFnGraph Edits.fn2Id "pull2x2" (TSum 0) Edits.rRoot2
                    [ Edits.mkConst2x2 Edits.uE02 Edits.rRoot2 2, Edits.mkConst2x2 Edits.uE12 Edits.rRoot2 2, Edits.mkConst2x2 Edits.uC02 Edits.rRoot2 0, Edits.mkConst2x2 Edits.uC12 Edits.rRoot2 1
                    , allocatedNode Edits.uRes2 (TSum 0) Edits.rRoot2 [Edits.uX2, Edits.uC12] (InstCon 0 0 FreshCell)
                    , allocatedNode Edits.uRet2 (TSum 0) Edits.rRoot2 [Edits.uRes2] InstReturn ]
                    [ MkRegionNode Edits.rRoot2 Nothing RgnFnBody [MkBlockArg Edits.uX2 Edits.i64Ty2x2 Borrow] [] [Edits.uE02, Edits.uE12, Edits.uC02, Edits.uC12, Edits.uRes2] Edits.uRet2 ]
    in Rule Nothing PhPostDefunc plain Edits.pull2x2Before dropped
         (GStep Refl Refl (pullExactFate Edits.pull2x2Before Edits.pull2x2Tbl valid) [])
  omittedStrictUseAfterRejected =
    PullStep Refl cands IsNonEmpty valid (allPullLaws [Edits.pull2x2Cand]) (LTESucc LTEZero)

eqTailCallEdit : (a, b : TailCallEdit) -> Dec (a = b)
eqTailCallEdit (MkTailCallEdit r1 t1 c1 k1 a1) (MkTailCallEdit r2 t2 c2 k2 a2) =
  case decEq r1 r2 of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEq t1 t2 of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => case decEq c1 c2 of
        No bad => No (\case Refl => bad Refl)
        Yes Refl => case decEq k1 k2 of
          No bad => No (\case Refl => bad Refl)
          Yes Refl => case decEq a1 a2 of
            No bad => No (\case Refl => bad Refl)
            Yes Refl => Yes Refl

checkTailLookup : (tbl : NatMap TailCallEdit) -> (k : Nat) -> (e : TailCallEdit) ->
                  Maybe (Subset () (\_ => nmLookup k tbl = Just e))
checkTailLookup tbl k e with (nmLookup k tbl)
  _ | Nothing = Nothing
  _ | Just got = case eqTailCallEdit got e of
    Yes Refl => Just (Element () Refl)
    No _ => Nothing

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

checkValidTailEdits : (byTerm, byRgn : NatMap TailCallEdit) -> (edits : List TailCallEdit) ->
                      (0 before : FnGraph) -> (0 sources : All (TailOrigin before) edits) ->
                      Maybe (Subset () (\_ => ValidTailCallEdits byTerm byRgn edits before))
checkValidTailEdits _ _ [] _ [] = Just (Element () [])
checkValidTailEdits byTerm byRgn (e :: es) before (source :: rest) = do
  Element () hT <- checkTailLookup byTerm e.termId.ordinal e
  Element () hR <- checkTailLookup byRgn e.rgnId.ordinal e
  Element () valid <- checkValidTailEdits byTerm byRgn es before rest
  pure (Element () ((hT, hR, source) :: valid))

wrapNoTails : {0 plain : List Nat} -> (fg : FnGraph) ->
              (0 noTails : anyList ((== OpTailCall) . (.op)) fg.nodes = False) ->
              Edit Nothing PhPostArrays plain fg
wrapNoTails fg noTails with (fg.rootArgs) proof rEq
  _ | Just [] = case sameSignatureDec (cafWrapGraph fg) fg of
    No _      => keep
    Yes sigEq => Used (cafWrapGraph fg)
                      (CafWrapStep sigEq rEq noTails
                        (cafWrapSteps fg.retTy fg.root (cafWrapNewRoot fg) (cafWrapMId fg) (cafWrapFId fg) (cafWrapRId fg)))
  _ | _ = keep

wrapTailResult : {0 plain : List Nat} -> (fg : FnGraph) ->
                 (byTerm, byRgn : NatMap TailCallEdit) -> (edits : List TailCallEdit) ->
                 (0 ne : NonEmpty edits) -> (0 sources : All (TailOrigin fg) edits) ->
                 Edit Nothing PhPostArrays plain fg
wrapTailResult fg byTerm byRgn edits ne sources =
  case checkValidTailEdits byTerm byRgn edits fg sources of
    Nothing => keep
    Just (Element () valid) => case sameSignatureDec (tailToCallGraph byTerm byRgn edits fg) fg of
      No _ => keep
      Yes sig1 => case decideBool (anyList ((== OpTailCall) . (.op)) (tailToCallGraph byTerm byRgn edits fg).nodes) of
        IsTrue _ => keep
        IsFalse noTails1 =>
          let 0 r1 = TailToCallStep {plain} {before = fg} {byTerm} {byRgn} {edits}
                       sig1 ne valid (allTailLaws fg.retTy edits)
          in chainEdit (tailToCallGraph byTerm byRgn edits fg) {eqG = Refl} r1 (wrapNoTails (tailToCallGraph byTerm byRgn edits fg) noTails1)

export
wrapPureCaf : {0 plain : List Nat} -> (fg : FnGraph) -> Edit Nothing PhPostArrays plain fg
wrapPureCaf {plain} fg = case decideBool (anyList ((== OpTailCall) . (.op)) fg.nodes) of
  IsFalse noTails => wrapNoTails fg noTails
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
        let byTerm = foldl (\m, ed => nmInsert ed.termId.ordinal ed m) NLeaf (e :: es)
            byRgn = foldl (\m, ed => nmInsert ed.rgnId.ordinal ed m) NLeaf (e :: es)
        in wrapTailResult fg byTerm byRgn (e :: es) IsNonEmpty sources

-- Concrete positive & negative CAF-wrap controls
cafDemoIds : (FnId, RegionId, UOpId)
cafDemoIds = (fst (allot emptyBound), fst (allot emptyBound), fst (allot emptyBound))

cafDemoNd : UOpNode
cafDemoNd = (mkTermNode (Builtin.snd (Builtin.snd cafDemoIds)) (Builtin.fst (Builtin.snd cafDemoIds)) [] InstReturn).node

cafDemoBefore : FnGraph
cafDemoBefore =
  MkFnGraph (Builtin.fst cafDemoIds) "caf_demo" TBool (Builtin.fst (Builtin.snd cafDemoIds))
    [cafDemoNd]
    [MkRegionNode (Builtin.fst (Builtin.snd cafDemoIds)) Nothing RgnFnBody [] [] [] (Builtin.snd (Builtin.snd cafDemoIds))]

0 cafDemoEndpoints :
  ( map Definitions.siteEndpoint (cafWrapFate Edits.cafDemoBefore (Builtin.snd (Builtin.snd Edits.cafDemoIds)) (InNode Edits.cafDemoNd Here Refl)) =
      Data.List1.singleton (KeptNode (Builtin.snd (Builtin.snd Edits.cafDemoIds)))
  , map (mapFst (map Definitions.siteEndpoint . Data.List1.singleton . Survives)) (cafWrapIntros Edits.cafDemoBefore) =
      [ (Data.List1.singleton (KeptNode (cafWrapMId Edits.cafDemoBefore)), IntroRewrite)
      , (Data.List1.singleton (KeptNode (cafWrapFId Edits.cafDemoBefore)), IntroRewrite)
      , (Data.List1.singleton (KeptNode (cafWrapRId Edits.cafDemoBefore)), IntroRewrite) ] )
cafDemoEndpoints = (Refl, Refl)

failing "Mismatch between"
  forgedCafWrongGraphRejected :
    {0 plain : List Nat} ->
    (0 sig : graphSignature Edits.cafDemoBefore = graphSignature Edits.cafDemoBefore) ->
    Rule Nothing PhPostArrays plain Edits.cafDemoBefore Edits.cafDemoBefore
      (GStep (cong (.fnId) sig) (cafWrapSameName Edits.cafDemoBefore) (cafWrapFate Edits.cafDemoBefore) (cafWrapIntros Edits.cafDemoBefore))
  forgedCafWrongGraphRejected sig =
    CafWrapStep sig Refl Refl
      (cafWrapSteps Edits.cafDemoBefore.retTy Edits.cafDemoBefore.root (cafWrapNewRoot Edits.cafDemoBefore)
                    (cafWrapMId Edits.cafDemoBefore) (cafWrapFId Edits.cafDemoBefore) (cafWrapRId Edits.cafDemoBefore))

failing "Mismatch between"
  forgedCafNonNullaryRejected :
    {0 plain : List Nat} ->
    let argId = fst (allot emptyBound)
        nonNullary = MkFnGraph (Builtin.fst Edits.cafDemoIds) "caf_non_nullary" TBool (Builtin.fst (Builtin.snd Edits.cafDemoIds))
                       [Edits.cafDemoNd]
                       [MkRegionNode (Builtin.fst (Builtin.snd Edits.cafDemoIds)) Nothing RgnFnBody [MkBlockArg argId TBool Borrow] [] [] (Builtin.snd (Builtin.snd Edits.cafDemoIds))]
    in (0 sig : graphSignature (cafWrapGraph nonNullary) = graphSignature nonNullary) ->
       Rule Nothing PhPostArrays plain nonNullary (cafWrapGraph nonNullary)
         (GStep (cong (.fnId) sig) (cafWrapSameName nonNullary) (cafWrapFate nonNullary) (cafWrapIntros nonNullary))
  forgedCafNonNullaryRejected sig =
    CafWrapStep sig Refl Refl
      (cafWrapSteps _ _ _ _ _ _)

failing "Mismatch between"
  forgedCafWithTailCallRejected :
    {0 plain : List Nat} ->
    let tailNd = (mkTermNode (Builtin.snd (Builtin.snd Edits.cafDemoIds)) (Builtin.fst (Builtin.snd Edits.cafDemoIds)) [] (InstTailCall (Builtin.fst Edits.cafDemoIds))).node
        withTail = MkFnGraph (Builtin.fst Edits.cafDemoIds) "caf_tail" TBool (Builtin.fst (Builtin.snd Edits.cafDemoIds))
                     [tailNd]
                     [MkRegionNode (Builtin.fst (Builtin.snd Edits.cafDemoIds)) Nothing RgnFnBody [] [] [] (Builtin.snd (Builtin.snd Edits.cafDemoIds))]
    in (0 sig : graphSignature (cafWrapGraph withTail) = graphSignature withTail) ->
       Rule Nothing PhPostArrays plain withTail (cafWrapGraph withTail)
         (GStep (cong (.fnId) sig) (cafWrapSameName withTail) (cafWrapFate withTail) (cafWrapIntros withTail))
  forgedCafWithTailCallRejected sig =
    CafWrapStep sig Refl Refl
      (cafWrapSteps _ _ _ _ _ _)

-- Each removed constructor forwards its single operand. Every other definition
-- keeps its identity, and the reverse inclusion rules out invented sites.
public export
0 ForwardsField : Nat -> FnGraph -> FnGraph -> UOpId -> Type
ForwardsField sid f g u =
  (n : UOpNode ** v : UOpId ** (Elem n f.nodes, n.nodeId = u, n.instr = InstCon sid 0 FreshCell,
                                 n.src = [v], DefIn g v))

export
0 unboxGroup : {0 f, g : FnGraph} -> (0 sid : Nat) ->
               (0 worker : f.retTy = TSum sid) ->
               (0 sameId : g.fnId = f.fnId) -> (0 sameName : g.fnName = f.fnName) ->
               (0 forward : (u : UOpId) -> DefIn f u -> Either (DefIn g u) (ForwardsField sid f g u)) ->
               (0 origin : (v : UOpId) -> DefIn g v -> DefIn f v) -> Group f g
unboxGroup sid worker sameId sameName forward origin = GStep sameId sameName fate []
  where
    0 fate : (u : UOpId) -> DefIn f u -> FateOut g
    fate u atSite = case forward u atSite of
      Left kept => singleton (Survives (MkDefSite u kept))
      Right (_ ** v ** (_, _, _, _, payload)) => singleton (Survives (MkDefSite v payload))

-- The only projection available to this stage is the one carrying
-- the field read, materialization and return simulation above.
export
simplifyAfterArrays : (hw : HwTarget) -> (cfg : OptNotesConfig) -> (m : UIRModule) ->
                      Either RewriteError (Simplified hw cfg m)
simplifyAfterArrays hw cfg m =
  let plain = copied hw m
      head : FnGraph -> Maybe FnGraph
      head f = case project plain f of
        Just (Used g _) => Just g
        _ => Nothing
  in rewriteRows hw cfg m plain head

export
useEdit : Edit place p plain f -> Lazy r ->
          ((g : FnGraph) -> {0 grp : Group f g} -> (0 rule : Rule place p plain f g grp) -> r) -> r
useEdit Same keep changed = keep
useEdit (Used g rule) _ changed = changed g rule
