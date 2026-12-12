-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Universal machine-checked soundness proofs for `lowerToArena` (phase
||| discipline, trusted-unreachable preservation, unique node and region IDs,
||| well-formed root region) and `UOp.Rewrite` (constant folding and
||| strengthening semantic preservation over all `PureExpr`s).
module UOp.LowerProofs

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Data.Vect
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Rewrite
import UOp.Typed
import UOp.Types

%default total

-- Generic list predicates and uniqueness witnesses

public export
allAppend : All p xs -> All p ys -> All p (xs ++ ys)
allAppend [] ys = ys
allAppend (px :: pxs) ys = px :: allAppend pxs ys

public export
allWeaken : {xs : List a} -> ((x : a) -> p x -> q x) -> All p xs -> All q xs
allWeaken {xs = []} _ [] = []
allWeaken {xs = x :: _} f (px :: pxs) = f x px :: allWeaken f pxs

allRevOnto : All p xs -> All p acc -> All p (reverseOnto acc xs)
allRevOnto [] acc = acc
allRevOnto (px :: pxs) acc = allRevOnto pxs (px :: acc)

public export
allReverse : All p xs -> All p (reverse xs)
allReverse pxs = allRevOnto pxs []

public export
data NotInNat : Nat -> List Nat -> Type where
  NINil  : NotInNat x []
  NICons : (x = y -> Void) -> NotInNat x ys -> NotInNat x (y :: ys)

public export
data NoDupNat : List Nat -> Type where
  NDNil  : NoDupNat []
  NDCons : NotInNat x xs -> NoDupNat xs -> NoDupNat (x :: xs)

public export
data InNat : Nat -> List Nat -> Type where
  InHere  : InNat x (x :: xs)
  InThere : InNat x xs -> InNat x (y :: xs)

ltNotEq : LTE (S a) b -> a = b -> Void
ltNotEq (LTESucc prf) Refl = succNotLTEpred prf

gtNotEq : LTE (S b) a -> a = b -> Void
gtNotEq prf eq = ltNotEq prf (sym eq)

notInAppend : NotInNat x xs -> NotInNat x ys -> NotInNat x (xs ++ ys)
notInAppend NINil ys = ys
notInAppend (NICons neq rest) ys = NICons neq (notInAppend rest ys)

notInFromLtMap : {f : a -> Nat} -> (x : Nat) -> All (\el => LTE (S (f el)) x) xs ->
                 NotInNat x (map f xs)
notInFromLtMap _ [] = NINil
notInFromLtMap x (lt :: rest) = NICons (gtNotEq lt) (notInFromLtMap x rest)

notInFromGtMap : {f : a -> Nat} -> (x : Nat) -> All (\el => LTE (S x) (f el)) xs ->
                 NotInNat x (map f xs)
notInFromGtMap _ [] = NINil
notInFromGtMap x (gt :: rest) = NICons (ltNotEq gt) (notInFromGtMap x rest)

notInFromCut : (cut : Nat) -> (x : Nat) -> LTE cut x ->
               {f : a -> Nat} -> {ys : List a} -> All (\el => LTE (S (f el)) cut) ys ->
               NotInNat x (map f ys)
notInFromCut _ _ _ {ys = []} [] = NINil
notInFromCut cut x ge {ys = _ :: _} (lt :: rest) =
  NICons (gtNotEq (transitive lt ge)) (notInFromCut cut x ge rest)

noDupBoundAppend : {f : a -> Nat} -> (cut : Nat) ->
                   {xs, ys : List a} ->
                   NoDupNat (map f xs) -> All (\el => LTE cut (f el)) xs ->
                   NoDupNat (map f ys) -> All (\el => LTE (S (f el)) cut) ys ->
                   NoDupNat (map f (xs ++ ys))
noDupBoundAppend _ {xs = []} NDNil [] ndYs _ = ndYs
noDupBoundAppend cut {xs = x :: xs'} {ys} (NDCons ni ndXs) (ge :: ges) ndYs lts =
  NDCons (rewrite Data.List.mapAppend f xs' ys in notInAppend ni (notInFromCut cut (f x) ge lts))
         (noDupBoundAppend cut ndXs ges ndYs lts)

notInContradictsIn : NotInNat x xs -> InNat x xs -> Void
notInContradictsIn (NICons neq _) InHere = neq Refl
notInContradictsIn (NICons _ rest) (InThere ins) = notInContradictsIn rest ins

notInToDisjoint : NotInNat x xs -> (k : Nat) -> InNat k xs -> (k = x -> Void)
notInToDisjoint ni k ins Refl = notInContradictsIn ni ins

noDupRevOnto : {xs : List Nat} -> NoDupNat xs -> NoDupNat acc ->
               ((k : Nat) -> InNat k xs -> NotInNat k acc) ->
               NoDupNat (reverseOnto acc xs)
noDupRevOnto {xs = []} NDNil ndAcc _ = ndAcc
noDupRevOnto {xs = x :: xs'} (NDCons niX ndXs) ndAcc disj =
  noDupRevOnto ndXs (NDCons (disj x InHere) ndAcc)
    (\k, ins => NICons (notInToDisjoint niX k ins) (disj k (InThere ins)))

public export
noDupReverse : {xs : List Nat} -> NoDupNat xs -> NoDupNat (reverse xs)
noDupReverse nd = noDupRevOnto nd NDNil (\_, _ => NINil)

mapRevOnto : (f : a -> b) -> (acc : List a) -> (xs : List a) ->
             map f (reverseOnto acc xs) = reverseOnto (map f acc) (map f xs)
mapRevOnto _ _ [] = Refl
mapRevOnto f acc (x :: xs) = mapRevOnto f (x :: acc) xs

mapReverse : (f : a -> b) -> (xs : List a) -> map f (reverse xs) = reverse (map f xs)
mapReverse f xs = mapRevOnto f [] xs

pairSnd : {0 x, y : (a, b)} -> x = y -> Builtin.snd x = Builtin.snd y
pairSnd Refl = Refl

tripleTrd : {0 x, y : (a, b, c)} -> x = y -> Builtin.snd (Builtin.snd x) = Builtin.snd (Builtin.snd y)
tripleTrd Refl = Refl

-- Phase legality helpers for universal (non-phase-gated) ops

allPhasesAllowed : (ph : Phase) -> (o : Op) ->
                   opMinPhase o = PhPreDefunc -> opMaxPhase o = PhPostFrames ->
                   allowedInPhase ph o = True
allPhasesAllowed PhPreDefunc  o mMin mMax = rewrite mMin in rewrite mMax in Refl
allPhasesAllowed PhPostDefunc o mMin mMax = rewrite mMin in rewrite mMax in Refl
allPhasesAllowed PhPostArrays o mMin mMax = rewrite mMin in rewrite mMax in Refl
allPhasesAllowed PhPostTRMC   o mMin mMax = rewrite mMin in rewrite mMax in Refl
allPhasesAllowed PhPostMemory o mMin mMax = rewrite mMin in rewrite mMax in Refl
allPhasesAllowed PhPostFrames o mMin mMax = rewrite mMin in rewrite mMax in Refl

boolEqRestore : (b : Bool) -> (0 _ : b = True) -> b = True
boolEqRestore True  _    = Refl
boolEqRestore False Refl impossible

-- Node invariants and strictly descending node IDs

public export
NodeTrustedUnreachable : UOpNode -> Type
NodeTrustedUnreachable nd =
  case nd.arg of
    ArgUnreachable False => Void
    _                    => ()

public export
record NodeOk (ph : Phase) (nd : UOpNode) where
  constructor MkNodeOk
  phaseOk : allowedInPhase ph nd.op = True
  unrOk   : NodeTrustedUnreachable nd

public export
data NodeIdsBelow : Nat -> List UOpNode -> Type where
  NIBNil  : NodeIdsBelow hi []
  NIBCons : LTE (S nd.nodeId) hi -> NodeIdsBelow nd.nodeId nds -> NodeIdsBelow hi (nd :: nds)

nibToAllLt : {hi : Nat} -> {nds : List UOpNode} -> NodeIdsBelow hi nds -> All (\nd => LTE (S nd.nodeId) hi) nds
nibToAllLt {nds = []} NIBNil = []
nibToAllLt {nds = _ :: _} (NIBCons lt rest) =
  lt :: allWeaken (\_, p => transitive p (lteSuccLeft lt)) (nibToAllLt rest)

public export
nibImpliesNoDup : {nds : List UOpNode} -> NodeIdsBelow hi nds -> NoDupNat (map (.nodeId) nds)
nibImpliesNoDup {nds = []} NIBNil = NDNil
nibImpliesNoDup {nds = nd :: restNds} (NIBCons _ rest) =
  NDCons (notInFromLtMap nd.nodeId (nibToAllLt rest)) (nibImpliesNoDup rest)

-- Builder state invariant and composable step delta

public export
record BuildInv (ph : Phase) (st : BuildState) where
  constructor MkBuildInv
  nodesOk  : All (NodeOk ph) st.nodesRev
  nodeIds  : NodeIdsBelow st.nextNode st.nodesRev
  rgnNoDup : NoDupNat (map (.rgnId) st.rgnsRev)
  rgnLt    : All (\rn => LTE (S rn.rgnId) st.nextRgn) st.rgnsRev

public export
initBuildInv : (ph : Phase) -> BuildInv ph UOp.Arena.initBuild
initBuildInv _ = MkBuildInv [] NIBNil NDNil []

public export
record StepPost (ph : Phase) (st0 : BuildState) (st1 : BuildState) where
  constructor MkStepPost
  inv1       : BuildInv ph st1
  rgnMono    : LTE st0.nextRgn st1.nextRgn
  addedRgns  : List RegionNode
  rgnsSplit  : st1.rgnsRev = addedRgns ++ st0.rgnsRev
  addedGe    : All (\rn => LTE st0.nextRgn rn.rgnId) addedRgns
  addedLt    : All (\rn => LTE (S rn.rgnId) st1.nextRgn) addedRgns
  addedNoDup : NoDupNat (map (.rgnId) addedRgns)

stepRefl : (st : BuildState) -> BuildInv ph st -> StepPost ph st st
stepRefl st inv = MkStepPost inv (reflexive {x = st.nextRgn}) [] Refl [] [] NDNil

stepSetScopes : (sc' : ScopedTable) -> (st : BuildState) -> BuildInv ph st ->
                StepPost ph st (setScopes sc' st)
stepSetScopes _ (MkBuildState nn nr ns rs sc) (MkBuildInv nOk nIds rND rLt) =
  MkStepPost (MkBuildInv nOk nIds rND rLt) (reflexive {x = nr}) [] Refl [] [] NDNil

stepBarrier : (st : BuildState) -> BuildInv ph st -> StepPost ph st (barrierScopes st)
stepBarrier st inv = stepSetScopes (evictHeapReads st.scopes) st inv

stepBarrierIf : (cond : Bool) -> (st : BuildState) -> BuildInv ph st ->
                StepPost ph st (if cond then barrierScopes st else st)
stepBarrierIf True  st inv = stepBarrier st inv
stepBarrierIf False st inv = stepRefl st inv

stepComp : {st0, st1, st2 : BuildState} ->
           StepPost ph st0 st1 -> StepPost ph st1 st2 -> StepPost ph st0 st2
stepComp s1 s2 =
  MkStepPost
    s2.inv1
    (transitive s1.rgnMono s2.rgnMono)
    (s2.addedRgns ++ s1.addedRgns)
    (rewrite s2.rgnsSplit in rewrite s1.rgnsSplit in appendAssociative s2.addedRgns s1.addedRgns st0.rgnsRev)
    (allAppend (allWeaken (\_, p => transitive s1.rgnMono p) s2.addedGe) s1.addedGe)
    (allAppend s2.addedLt (allWeaken (\_, p => transitive p s2.rgnMono) s1.addedLt))
    (noDupBoundAppend st1.nextRgn s2.addedNoDup s2.addedGe s1.addedNoDup s1.addedLt)

stepAllocNode : (o : Op) -> (fl : Bits16) -> (t : Ty) -> (r : RegionId) ->
                (ss : List UOpId) -> (a : ArgPayload) ->
                (st : BuildState) ->
                allowedInPhase ph o = True ->
                NodeTrustedUnreachable (MkUOpNode st.nextNode o fl t r ss a) ->
                BuildInv ph st ->
                StepPost ph st (Builtin.snd (allocNode o fl t r ss a st))
stepAllocNode o fl t r ss a (MkBuildState nn nr ns rs sc) pOk uOk (MkBuildInv nOk nIds rND rLt) =
  MkStepPost
    (MkBuildInv
      (MkNodeOk pOk uOk :: nOk)
      (NIBCons (reflexive {x = S nn}) nIds)
      rND
      rLt)
    (reflexive {x = nr})
    []
    Refl
    []
    []
    NDNil

stepEmitConsed : (key : PureKey) -> (o : Op) -> (t : Ty) -> (r : RegionId) ->
                 (ss : List UOpId) -> (a : ArgPayload) ->
                 (st : BuildState) ->
                 allowedInPhase ph o = True ->
                 NodeTrustedUnreachable (MkUOpNode st.nextNode o 0 t r ss a) ->
                 BuildInv ph st ->
                 StepPost ph st (Builtin.snd (Builtin.snd (emitConsed key o t r ss a st)))
stepEmitConsed key o t r ss a st pOk uOk inv with (lookupScope key st.scopes)
  _ | Just _  = stepRefl st inv
  _ | Nothing with (allocNode o 0 t r ss a st) proof eqA
    _ | (uid, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in stepAllocNode o 0 t r ss a st pOk uOk inv
          s2 = stepSetScopes (insertScope key uid st1.scopes) st1 s1.inv1
      in stepComp s1 s2

stepLowerPure : {ph : Phase} -> (r : RegionId) -> (env : Env ctx UOpId) ->
                (e : PureExpr tenv ctx t) -> (st : BuildState) -> BuildInv ph st ->
                StepPost ph st (Builtin.snd (Builtin.snd (lowerPure r env e st)))
stepLowerPure r _ (EConst c) st inv =
  stepEmitConsed (PKConst c) OpConst (constTy c) r [] (ArgConst c) st
    (allPhasesAllowed ph OpConst Refl Refl) () inv
stepLowerPure r env (EAluUnary op v resTy) st inv =
  stepEmitConsed (PKAlu op resTy [lookupVar env v]) OpAlu resTy r [lookupVar env v] (ArgAlu op) st
    (allPhasesAllowed ph OpAlu Refl Refl) () inv
stepLowerPure r env (EAluBin op v1 v2 resTy) st inv =
  stepEmitConsed (PKAlu op resTy [lookupVar env v1, lookupVar env v2]) OpAlu resTy r
    [lookupVar env v1, lookupVar env v2] (ArgAlu op) st
    (allPhasesAllowed ph OpAlu Refl Refl) () inv
stepLowerPure r env (EAluDiv op a v1 (MkWitness v2)) st inv =
  stepEmitConsed (PKAlu op a [lookupVar env v1, lookupVar env v2]) OpAlu a r
    [lookupVar env v1, lookupVar env v2] (ArgAlu op) st
    (allPhasesAllowed ph OpAlu Refl Refl) () inv
stepLowerPure r env (ECast cop v resTy) st inv =
  stepEmitConsed (PKCast cop resTy (lookupVar env v)) OpCast resTy r [lookupVar env v] (ArgCast cop) st
    (allPhasesAllowed ph OpCast Refl Refl) () inv
stepLowerPure r env (EWhere a vc vt vf) st inv =
  stepEmitConsed (PKWhere a (lookupVar env vc) (lookupVar env vt) (lookupVar env vf)) OpWhere a r
    [lookupVar env vc, lookupVar env vt, lookupVar env vf] ArgNone st
    (allPhasesAllowed ph OpWhere Refl Refl) () inv
stepLowerPure r env (EFieldVal sid cid fidx fty v) st inv =
  stepEmitConsed (PKField sid cid fidx fty (lookupVar env v)) OpField fty r [lookupVar env v]
    (ArgField sid cid fidx) st (allPhasesAllowed ph OpField Refl Refl) () inv
stepLowerPure r env (ETag v) st inv =
  stepEmitConsed (PKTag (lookupVar env v)) OpTag (TInt W32 Unsigned) r [lookupVar env v] ArgNone st
    (allPhasesAllowed ph OpTag Refl Refl) () inv
stepLowerPure r env (EArrayIndex a arr idxs) st inv =
  stepEmitConsed (PKArrayIndex a (lookupVar env arr) (lookupVectVars env idxs)) OpArrayIndex a r
    (lookupVar env arr :: lookupVectVars env idxs) ArgNone st
    (allPhasesAllowed ph OpArrayIndex Refl Refl) () inv
stepLowerPure r env (EArrayView a arr outRank off exts strs) st inv =
  stepEmitConsed
    (PKArrayView outRank (TArray outRank a) (lookupVar env arr :: lookupVar env off :: (lookupVectVars env exts ++ lookupVectVars env strs)))
    OpArrayView (TArray outRank a) r
    (lookupVar env arr :: lookupVar env off :: (lookupVectVars env exts ++ lookupVectVars env strs))
    (ArgArrayView outRank) st (allPhasesAllowed ph OpArrayView Refl Refl) () inv
stepLowerPure r env (EExtPure sym args) st inv =
  stepEmitConsed (PKExtPure sym.symId sym.ret (lookupAllVars env args)) OpExtCall sym.ret r
    (lookupAllVars env args) (ArgExtSym sym.symId sym.name) st (allPhasesAllowed ph OpExtCall Refl Refl) () inv

stepAllocParamsEnv : {ph : Phase} -> (r : RegionId) -> (idx : Nat) ->
                     (ps : List (Ty, OwnershipMode)) ->
                     (st : BuildState) -> BuildInv ph st ->
                     StepPost ph st (Builtin.snd (Builtin.snd (allocParamsEnv r idx ps st)))
stepAllocParamsEnv _ _ [] st inv = stepRefl st inv
stepAllocParamsEnv r idx ((t, m) :: rest) st inv
    with (allocNode OpParam 0 t r [] (ArgParamSlot idx m) st) proof eqA
  _ | (_, st1)
      with (allocParamsEnv r (S idx) rest st1) proof eqR
    _ | (_, _, st2) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpParam 0 t r [] (ArgParamSlot idx m) st (allPhasesAllowed ph OpParam Refl Refl) () inv
          s2 : StepPost ph st1 st2
          s2 = rewrite sym (tripleTrd eqR) in stepAllocParamsEnv r (S idx) rest st1 s1.inv1
      in stepComp s1 s2

stepAllocOwnedParamsEnv : {ph : Phase} -> (r : RegionId) -> (idx : Nat) -> (ts : List Ty) ->
                          (st : BuildState) -> BuildInv ph st ->
                          StepPost ph st (Builtin.snd (Builtin.snd (allocOwnedParamsEnv r idx ts st)))
stepAllocOwnedParamsEnv _ _ [] st inv = stepRefl st inv
stepAllocOwnedParamsEnv r idx (t :: ts) st inv
    with (allocNode OpParam 0 t r [] (ArgParamSlot idx Owned) st) proof eqA
  _ | (_, st1)
      with (allocOwnedParamsEnv r (S idx) ts st1) proof eqR
    _ | (_, _, st2) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpParam 0 t r [] (ArgParamSlot idx Owned) st (allPhasesAllowed ph OpParam Refl Refl) () inv
          s2 : StepPost ph st1 st2
          s2 = rewrite sym (tripleTrd eqR) in stepAllocOwnedParamsEnv r (S idx) ts st1 s1.inv1
      in stepComp s1 s2

stepAllocRankIdxParams : {ph : Phase} -> (r : RegionId) -> (idx : Nat) -> (k : Nat) ->
                         (st : BuildState) -> BuildInv ph st ->
                         StepPost ph st (Builtin.snd (Builtin.snd (allocRankIdxParams r idx k st)))
stepAllocRankIdxParams _ _ Z st inv = stepRefl st inv
stepAllocRankIdxParams r idx (S k) st inv
    with (allocNode OpParam 0 (TInt W64 Signed) r [] (ArgParamSlot idx Borrow) st) proof eqA
  _ | (_, st1)
      with (allocRankIdxParams r (S idx) k st1) proof eqR
    _ | (_, _, st2) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpParam 0 (TInt W64 Signed) r [] (ArgParamSlot idx Borrow) st (allPhasesAllowed ph OpParam Refl Refl) () inv
          s2 : StepPost ph st1 st2
          s2 = rewrite sym (tripleTrd eqR) in stepAllocRankIdxParams r (S idx) k st1 s1.inv1
      in stepComp s1 s2

stepEnterRgn : (st : BuildState) -> BuildInv ph st -> BuildInv ph (enterRegionState st)
stepEnterRgn (MkBuildState nn nr ns rs sc) (MkBuildInv nOk nIds rND rLt) =
  MkBuildInv nOk nIds rND (allWeaken (\_, p => lteSuccRight p) rLt)

||| Single reusable region-wrapping step lemma covering `SLoop`, `SLambda`,
||| `SMemoDelay`, `SArrayBuild`, `SArrayUpdate`, `buildSubRegionSpecs`, and
||| `lowerToArena`'s root region.
stepWrapRegion : (st : BuildState) -> (inv : BuildInv ph st) ->
                 (st2 : BuildState) ->
                 StepPost ph (enterRegionState st) st2 ->
                 (par : Maybe RegionId) -> (knd : RegionKind) ->
                 (pIds : List UOpId) -> (bStmts : List UOpId) -> (bTerm : UOpId) ->
                 StepPost ph st (finishRegionState (MkRegionNode st.nextRgn par knd pIds bStmts bTerm) st2)
stepWrapRegion (MkBuildState nn rid ns rs sc) inv (MkBuildState nn2 nr2 ns2 rs2 sc2) bodyStep par knd pIds bStmts bTerm =
  let niAdded : NotInNat rid (map (.rgnId) bodyStep.addedRgns)
      niAdded = notInFromGtMap rid bodyStep.addedGe
      niOld : NotInNat rid (map (.rgnId) rs)
      niOld = notInFromLtMap rid inv.rgnLt
      niAll : NotInNat rid (map (.rgnId) rs2)
      niAll = rewrite bodyStep.rgnsSplit in
              rewrite Data.List.mapAppend (.rgnId) bodyStep.addedRgns rs in
              notInAppend niAdded niOld
      rNodeLt : LTE (S rid) nr2
      rNodeLt = bodyStep.rgnMono
      newInv : BuildInv ph (MkBuildState nn2 nr2 ns2 (MkRegionNode rid par knd pIds bStmts bTerm :: rs2) (popScope sc2))
      newInv = MkBuildInv
                 bodyStep.inv1.nodesOk
                 bodyStep.inv1.nodeIds
                 (NDCons niAll bodyStep.inv1.rgnNoDup)
                 (rNodeLt :: bodyStep.inv1.rgnLt)
      newAddedGe : All (\rn => LTE rid rn.rgnId) (MkRegionNode rid par knd pIds bStmts bTerm :: bodyStep.addedRgns)
      newAddedGe = reflexive {x = rid} :: allWeaken (\_, p => lteSuccLeft p) bodyStep.addedGe
      newAddedLt : All (\rn => LTE (S rn.rgnId) nr2) (MkRegionNode rid par knd pIds bStmts bTerm :: bodyStep.addedRgns)
      newAddedLt = rNodeLt :: bodyStep.addedLt
      newAddedND : NoDupNat (map (.rgnId) (MkRegionNode rid par knd pIds bStmts bTerm :: bodyStep.addedRgns))
      newAddedND = NDCons niAdded bodyStep.addedNoDup
  in MkStepPost
       newInv
       (lteSuccLeft bodyStep.rgnMono)
       (MkRegionNode rid par knd pIds bStmts bTerm :: bodyStep.addedRgns)
       (cong (MkRegionNode rid par knd pIds bStmts bTerm ::) bodyStep.rgnsSplit)
       newAddedGe
       newAddedLt
       newAddedND

mutual
  stepLowerRegion : {ph : Phase} ->
                    (r : RegionId) -> (jEnv : Env joins RegionId) -> (lEnv : Env loops RegionId) ->
                    (vEnv : Env ctx UOpId) -> (stmtsRev : List UOpId) ->
                    (body : Region tenv sigs ph joins loops ctx retT) ->
                    (st : BuildState) -> BuildInv ph st ->
                    StepPost ph st (Builtin.snd (Builtin.snd (lowerRegionBody r jEnv lEnv vEnv stmtsRev body st)))

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SPure e k) st inv
      with (lowerPure r vEnv e st) proof eq1
    _ | (u, fresh, st1) with (fresh && pureReadsHeap e)
      _ | True =
        let s1 : StepPost ph st st1
            s1 = rewrite sym (tripleTrd eq1) in stepLowerPure r vEnv e st inv
        in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)
      _ | False =
        let s1 : StepPost ph st st1
            s1 = rewrite sym (tripleTrd eq1) in stepLowerPure r vEnv e st inv
        in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) stmtsRev k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SGuard g cause loc t _ v extras k) st inv
      with (allocNode OpGuard 0 t r (lookupVar vEnv v :: lookupAllVars vEnv extras) (ArgGuard g cause loc) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpGuard 0 t r (lookupVar vEnv v :: lookupAllVars vEnv extras)
                 (ArgGuard g cause loc) st (allPhasesAllowed ph OpGuard Refl Refl) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) (k (MkWitness Here)) st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SJoin jParams jBody cont) st inv
      with (buildSubRegionSpecs (Just r) RgnJoin jEnv lEnv vEnv jParams jBody st) proof eq1
    _ | (jr, st1)
        with (allocNode OpJoin 0 TUnit r [] (ArgRegion jr) st1) proof eq2
      _ | (u, st2) =
        let s1 : StepPost ph st st1
            s1 = rewrite sym (pairSnd eq1) in
                 stepBuildSubRegionSpecs (Just r) RgnJoin jEnv lEnv vEnv jParams jBody st inv
            s2 : StepPost ph st1 st2
            s2 = rewrite sym (pairSnd eq2) in
                 stepAllocNode OpJoin 0 TUnit r [] (ArgRegion jr) st1
                   (allPhasesAllowed ph OpJoin Refl Refl) () s1.inv1
            s3 = stepLowerRegion r (ECons jr jEnv) lEnv vEnv (u :: stmtsRev) cont st2 s2.inv1
        in stepComp (stepComp s1 s2) s3

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SLoop lParams inits body) st inv
      with (allocParamsEnv st.nextRgn 0 lParams (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn jEnv (ECons st.nextRgn lEnv) (appendEnv pEnv vEnv) [] body st1) proof eq2
      _ | (bStmts, bTerm, st2)
          with (allocNode OpLoop 0 TUnit r (lookupAllVars vEnv inits) (ArgRegion st.nextRgn)
                  (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnLoop pIds bStmts bTerm) st2)) proof eq4
        _ | (_, st4)
            with (allocNode OpJump 0 TUnit r (lookupAllVars vEnv inits) (ArgJump st.nextRgn) st4) proof eq5
          _ | (_, st5) =
            let s1 : StepPost ph (enterRegionState st) st1
                s1 = rewrite sym (tripleTrd eq1) in
                     stepAllocParamsEnv st.nextRgn 0 lParams (enterRegionState st) (stepEnterRgn st inv)
                s2 : StepPost ph st1 st2
                s2 = rewrite sym (tripleTrd eq2) in
                     stepLowerRegion st.nextRgn jEnv (ECons st.nextRgn lEnv) (appendEnv pEnv vEnv) [] body st1 s1.inv1
                sWrap = stepWrapRegion st inv st2 (stepComp s1 s2) (Just r) RgnLoop pIds bStmts bTerm
                s4 : StepPost ph (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnLoop pIds bStmts bTerm) st2) st4
                s4 = rewrite sym (pairSnd eq4) in
                     stepAllocNode OpLoop 0 TUnit r (lookupAllVars vEnv inits) (ArgRegion st.nextRgn)
                       (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnLoop pIds bStmts bTerm) st2)
                       (allPhasesAllowed ph OpLoop Refl Refl) () sWrap.inv1
                s5 : StepPost ph st4 st5
                s5 = rewrite sym (pairSnd eq5) in
                     stepAllocNode OpJump 0 TUnit r (lookupAllVars vEnv inits) (ArgJump st.nextRgn) st4
                       (allPhasesAllowed ph OpJump Refl Refl) () s4.inv1
            in stepComp (stepComp sWrap s4) s5

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SCall fv fnName resTy args k) st inv
      with (allocNode OpCall 0 resTy r (lookupAllVars vEnv args) (ArgCall (fnVarIdx fv) fnName) (barrierScopes st)) proof eqA
    _ | (u, st1) =
      let sb = stepBarrier st inv
          s1 : StepPost ph (barrierScopes st) st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpCall 0 resTy r (lookupAllVars vEnv args)
                 (ArgCall (fnVarIdx fv) fnName) (barrierScopes st)
                 (allPhasesAllowed ph OpCall Refl Refl) () sb.inv1
          s2 = stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1
      in stepComp (stepComp sb s1) s2

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SExtCall esym args k) st inv
      with (esym.mem == MemWrite || esym.flags.writesRc)
    _ | True with (allocNode OpExtCall 0 esym.ret r (lookupAllVars vEnv args) (ArgExtSym esym.symId esym.name) (barrierScopes st)) proof eqA
      _ | (u, st1) =
        let sb = stepBarrier st inv
            s1 : StepPost ph (barrierScopes st) st1
            s1 = rewrite sym (pairSnd eqA) in
                 stepAllocNode OpExtCall 0 esym.ret r (lookupAllVars vEnv args)
                   (ArgExtSym esym.symId esym.name) (barrierScopes st)
                   (allPhasesAllowed ph OpExtCall Refl Refl) () sb.inv1
            s2 = stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1
        in stepComp (stepComp sb s1) s2
    _ | False with (allocNode OpExtCall 0 esym.ret r (lookupAllVars vEnv args) (ArgExtSym esym.symId esym.name) st) proof eqA
      _ | (u, st1) =
        let s1 : StepPost ph st st1
            s1 = rewrite sym (pairSnd eqA) in
                 stepAllocNode OpExtCall 0 esym.ret r (lookupAllVars vEnv args)
                   (ArgExtSym esym.symId esym.name) st
                   (allPhasesAllowed ph OpExtCall Refl Refl) () inv
            s2 = stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1
        in stepComp s1 s2

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SCon sid cid _ finits k) st inv
      with (allocNode OpCon 0 (TSum sid) r (lookupFieldInits vEnv finits) (ArgCon sid cid (holeMaskOf 0 finits)) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpCon 0 (TSum sid) r (lookupFieldInits vEnv finits) (ArgCon sid cid (holeMaskOf 0 finits)) st
                 (allPhasesAllowed ph OpCon Refl Refl) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleRoot hty k) st inv
      with (allocNode OpHole 0 (THolePtr hty) r [] (ArgHole HoleRoot) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpHole 0 (THolePtr hty) r [] (ArgHole HoleRoot) st
                 (allPhasesAllowed ph OpHole Refl Refl) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleField _ _ fidx hty cell k) st inv
      with (allocNode OpHole 0 (THolePtr hty) r [lookupVar vEnv cell] (ArgHole (HoleField fidx)) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpHole 0 (THolePtr hty) r [lookupVar vEnv cell] (ArgHole (HoleField fidx)) st
                 (allPhasesAllowed ph OpHole Refl Refl) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleFill hp val k) st inv
      with (allocNode OpHole 0 TUnit r [lookupVar vEnv hp, lookupVar vEnv val] (ArgHole HoleFill) (barrierScopes st)) proof eqA
    _ | (u, st1) =
      let sb = stepBarrier st inv
          s1 : StepPost ph (barrierScopes st) st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpHole 0 TUnit r [lookupVar vEnv hp, lookupVar vEnv val]
                 (ArgHole HoleFill) (barrierScopes st) (allPhasesAllowed ph OpHole Refl Refl) () sb.inv1
      in stepComp (stepComp sb s1) (stepLowerRegion r jEnv lEnv vEnv (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleTake a hp k) st inv
      with (allocNode OpHole 0 a r [lookupVar vEnv hp] (ArgHole HoleTake) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpHole 0 a r [lookupVar vEnv hp] (ArgHole HoleTake) st
                 (allPhasesAllowed ph OpHole Refl Refl) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SLambda {ok} cid capTys argTys _ caps body k) st inv
      with (allocOwnedParamsEnv st.nextRgn 0 (argTys ++ capTys) (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn ENil ENil pEnv [] body st1) proof eq2
      _ | (bStmts, bTerm, st2)
          with (allocNode OpLambda 0 (TClosure cid) r (lookupAllVars vEnv caps) (ArgLambda cid st.nextRgn)
                  (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnLambda pIds bStmts bTerm) st2)) proof eq4
        _ | (u, st4) =
          let s1 : StepPost ph (enterRegionState st) st1
              s1 = rewrite sym (tripleTrd eq1) in
                   stepAllocOwnedParamsEnv st.nextRgn 0 (argTys ++ capTys) (enterRegionState st) (stepEnterRgn st inv)
              s2 : StepPost ph st1 st2
              s2 = rewrite sym (tripleTrd eq2) in
                   stepLowerRegion st.nextRgn ENil ENil pEnv [] body st1 s1.inv1
              sWrap = stepWrapRegion st inv st2 (stepComp s1 s2) (Just r) RgnLambda pIds bStmts bTerm
              s4 : StepPost ph (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnLambda pIds bStmts bTerm) st2) st4
              s4 = rewrite sym (pairSnd eq4) in
                   stepAllocNode OpLambda 0 (TClosure cid) r (lookupAllVars vEnv caps) (ArgLambda cid st.nextRgn)
                     (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnLambda pIds bStmts bTerm) st2)
                     (boolEqRestore (allowedInPhase ph OpLambda) ok) () sWrap.inv1
              s5 = stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st4 s4.inv1
          in stepComp (stepComp sWrap s4) s5

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SApply {ok} clos _ resTy args k) st inv
      with (allocNode OpApply 0 resTy r (lookupVar vEnv clos :: lookupAllVars vEnv args) ArgNone (barrierScopes st)) proof eqA
    _ | (u, st1) =
      let sb = stepBarrier st inv
          s1 : StepPost ph (barrierScopes st) st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpApply 0 resTy r (lookupVar vEnv clos :: lookupAllVars vEnv args)
                 ArgNone (barrierScopes st) (boolEqRestore (allowedInPhase ph OpApply) ok) () sb.inv1
      in stepComp (stepComp sb s1) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SMemoDelay resTy isCaf capTys caps body k) st inv
      with (allocOwnedParamsEnv st.nextRgn 0 capTys (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn ENil ENil pEnv [] body st1) proof eq2
      _ | (bStmts, bTerm, st2)
          with (allocNode OpMemoDelay 0 (TMemo resTy) r (lookupAllVars vEnv caps) (ArgMemoDelay isCaf st.nextRgn)
                  (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnMemo pIds bStmts bTerm) st2)) proof eq4
        _ | (u, st4) =
          let s1 : StepPost ph (enterRegionState st) st1
              s1 = rewrite sym (tripleTrd eq1) in
                   stepAllocOwnedParamsEnv st.nextRgn 0 capTys (enterRegionState st) (stepEnterRgn st inv)
              s2 : StepPost ph st1 st2
              s2 = rewrite sym (tripleTrd eq2) in
                   stepLowerRegion st.nextRgn ENil ENil pEnv [] body st1 s1.inv1
              sWrap = stepWrapRegion st inv st2 (stepComp s1 s2) (Just r) RgnMemo pIds bStmts bTerm
              s4 : StepPost ph (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnMemo pIds bStmts bTerm) st2) st4
              s4 = rewrite sym (pairSnd eq4) in
                   stepAllocNode OpMemoDelay 0 (TMemo resTy) r (lookupAllVars vEnv caps) (ArgMemoDelay isCaf st.nextRgn)
                     (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnMemo pIds bStmts bTerm) st2)
                     (allPhasesAllowed ph OpMemoDelay Refl Refl) () sWrap.inv1
              s5 = stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st4 s4.inv1
          in stepComp (stepComp sWrap s4) s5

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SMemoForce mode a thunk k) st inv
      with (allocNode OpMemoForce 0 a r [lookupVar vEnv thunk] (ArgMemoForce mode (MkLoc "" 0 0)) (barrierScopes st)) proof eqA
    _ | (u, st1) =
      let sb = stepBarrier st inv
          s1 : StepPost ph (barrierScopes st) st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpMemoForce 0 a r [lookupVar vEnv thunk] (ArgMemoForce mode (MkLoc "" 0 0)) (barrierScopes st)
                 (allPhasesAllowed ph OpMemoForce Refl Refl) () sb.inv1
      in stepComp (stepComp sb s1) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SArrayBuild {ok} rank elemTy exts body k) st inv
      with (allocRankIdxParams st.nextRgn 0 rank (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn ENil ENil (appendEnv pEnv vEnv) [] body st1) proof eq2
      _ | (bStmts, bTerm, st2)
          with (allocNode OpArrayBuild 0 (TArray rank elemTy) r (lookupVectVars vEnv exts) (ArgArrayBuild rank st.nextRgn)
                  (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnArrayBody pIds bStmts bTerm) st2)) proof eq4
        _ | (u, st4) =
          let s1 : StepPost ph (enterRegionState st) st1
              s1 = rewrite sym (tripleTrd eq1) in
                   stepAllocRankIdxParams st.nextRgn 0 rank (enterRegionState st) (stepEnterRgn st inv)
              s2 : StepPost ph st1 st2
              s2 = rewrite sym (tripleTrd eq2) in
                   stepLowerRegion st.nextRgn ENil ENil (appendEnv pEnv vEnv) [] body st1 s1.inv1
              sWrap = stepWrapRegion st inv st2 (stepComp s1 s2) (Just r) RgnArrayBody pIds bStmts bTerm
              s4 : StepPost ph (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnArrayBody pIds bStmts bTerm) st2) st4
              s4 = rewrite sym (pairSnd eq4) in
                   stepAllocNode OpArrayBuild 0 (TArray rank elemTy) r (lookupVectVars vEnv exts) (ArgArrayBuild rank st.nextRgn)
                     (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnArrayBody pIds bStmts bTerm) st2)
                     (boolEqRestore (allowedInPhase ph OpArrayBuild) ok) () sWrap.inv1
              s5 = stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st4 s4.inv1
          in stepComp (stepComp sWrap s4) s5

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SRange axis ext body k) st inv
      with (buildSubRegionSpecs (Just r) RgnRangeBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st) proof eq1
    _ | (bR, st1)
        with (allocNode OpRange 0 TUnit r [lookupVar vEnv ext] (ArgRange axis bR) st1) proof eq2
      _ | (u, st2) =
        let s1 : StepPost ph st st1
            s1 = rewrite sym (pairSnd eq1) in
                 stepBuildSubRegionSpecs (Just r) RgnRangeBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st inv
            s2 : StepPost ph st1 st2
            s2 = rewrite sym (pairSnd eq2) in
                 stepAllocNode OpRange 0 TUnit r [lookupVar vEnv ext] (ArgRange axis bR) st1
                   (allPhasesAllowed ph OpRange Refl Refl) () s1.inv1
            s3 = stepLowerRegion r jEnv lEnv vEnv (u :: stmtsRev) k st2 s2.inv1
        in stepComp (stepComp s1 s2) s3

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SReduce acOp a ext initV body k) st inv
      with (buildSubRegionSpecs (Just r) RgnReduceBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st) proof eq1
    _ | (bR, st1)
        with (allocNode OpReduce 0 a r [lookupVar vEnv ext, lookupVar vEnv initV] (ArgReduce acOp bR) st1) proof eq2
      _ | (u, st2) =
        let s1 : StepPost ph st st1
            s1 = rewrite sym (pairSnd eq1) in
                 stepBuildSubRegionSpecs (Just r) RgnReduceBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st inv
            s2 : StepPost ph st1 st2
            s2 = rewrite sym (pairSnd eq2) in
                 stepAllocNode OpReduce 0 a r [lookupVar vEnv ext, lookupVar vEnv initV] (ArgReduce acOp bR) st1
                   (allPhasesAllowed ph OpReduce Refl Refl) () s1.inv1
            s3 = stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st2 s2.inv1
        in stepComp (stepComp s1 s2) s3

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SBarrier sc k) st inv
      with (allocNode OpBarrier 0 TUnit r [] (ArgBarrier sc) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpBarrier 0 TUnit r [] (ArgBarrier sc) st (allPhasesAllowed ph OpBarrier Refl Refl) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv vEnv (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SAlloc kind cnt resTy k) st inv
      with (allocNode OpAlloc 0 resTy r [lookupVar vEnv cnt] (ArgAlloc kind) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpAlloc 0 resTy r [lookupVar vEnv cnt] (ArgAlloc kind) st
                 (allPhasesAllowed ph OpAlloc Refl Refl) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SLoad mode elemTy target k) st inv
      with (allocNode OpLoad 0 elemTy r (bufTargetSrcs vEnv target) (ArgLoad mode) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpLoad 0 elemTy r (bufTargetSrcs vEnv target) (ArgLoad mode) st
                 (allPhasesAllowed ph OpLoad Refl Refl) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SStore mode target val k) st inv
      with (allocNode OpStore 0 TUnit r (bufTargetSrcs vEnv target ++ [lookupVar vEnv val]) (ArgStore mode) (barrierScopes st)) proof eqA
    _ | (u, st1) =
      let sb = stepBarrier st inv
          s1 : StepPost ph (barrierScopes st) st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpStore 0 TUnit r (bufTargetSrcs vEnv target ++ [lookupVar vEnv val])
                 (ArgStore mode) (barrierScopes st) (allPhasesAllowed ph OpStore Refl Refl) () sb.inv1
      in stepComp (stepComp sb s1) (stepLowerRegion r jEnv lEnv vEnv (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SExchange sc ch a buf idx val k) st inv
      with (allocNode OpExchange 0 a r [lookupVar vEnv buf, lookupVar vEnv idx, lookupVar vEnv val] (ArgAtomic sc ch) (barrierScopes st)) proof eqA
    _ | (u, st1) =
      let sb = stepBarrier st inv
          s1 : StepPost ph (barrierScopes st) st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpExchange 0 a r [lookupVar vEnv buf, lookupVar vEnv idx, lookupVar vEnv val]
                 (ArgAtomic sc ch) (barrierScopes st) (allPhasesAllowed ph OpExchange Refl Refl) () sb.inv1
      in stepComp (stepComp sb s1) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SArrayUpdate a buf idx upd k) st inv
      with (allocOwnedParamsEnv st.nextRgn 0 [a] (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn ENil ENil pEnv [] upd st1) proof eq2
      _ | (bStmts, bTerm, st2)
          with (allocNode OpArrayUpdate 0 TUnit r [lookupVar vEnv buf, lookupVar vEnv idx] (ArgArrayUpdate st.nextRgn)
                  (barrierScopes (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnUpdateBody pIds bStmts bTerm) st2))) proof eq4
        _ | (u, st4) =
          let s1 : StepPost ph (enterRegionState st) st1
              s1 = rewrite sym (tripleTrd eq1) in
                   stepAllocOwnedParamsEnv st.nextRgn 0 [a] (enterRegionState st) (stepEnterRgn st inv)
              s2 : StepPost ph st1 st2
              s2 = rewrite sym (tripleTrd eq2) in
                   stepLowerRegion st.nextRgn ENil ENil pEnv [] upd st1 s1.inv1
              sWrap = stepWrapRegion st inv st2 (stepComp s1 s2) (Just r) RgnUpdateBody pIds bStmts bTerm
              sb = stepBarrier (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnUpdateBody pIds bStmts bTerm) st2) sWrap.inv1
              s4 : StepPost ph (barrierScopes (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnUpdateBody pIds bStmts bTerm) st2)) st4
              s4 = rewrite sym (pairSnd eq4) in
                   stepAllocNode OpArrayUpdate 0 TUnit r [lookupVar vEnv buf, lookupVar vEnv idx] (ArgArrayUpdate st.nextRgn)
                     (barrierScopes (finishRegionState (MkRegionNode st.nextRgn (Just r) RgnUpdateBody pIds bStmts bTerm) st2))
                     (allPhasesAllowed ph OpArrayUpdate Refl Refl) () sb.inv1
              s5 = stepLowerRegion r jEnv lEnv vEnv (u :: stmtsRev) k st4 s4.inv1
          in stepComp (stepComp (stepComp sWrap sb) s4) s5

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SMma sh dt accTy va vb vacc k) st inv
      with (allocNode OpMma 0 accTy r [lookupVar vEnv va, lookupVar vEnv vb, lookupVar vEnv vacc] (ArgMma sh dt) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpMma 0 accTy r [lookupVar vEnv va, lookupVar vEnv vb, lookupVar vEnv vacc] (ArgMma sh dt) st
                 (allPhasesAllowed ph OpMma Refl Refl) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SShuffle mode valTy vv vl k) st inv
      with (allocNode OpShuffle 0 valTy r [lookupVar vEnv vv, lookupVar vEnv vl] (ArgShuffle mode) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpShuffle 0 valTy r [lookupVar vEnv vv, lookupVar vEnv vl] (ArgShuffle mode) st
                 (allPhasesAllowed ph OpShuffle Refl Refl) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SAsyncCopy kind vdst vsrc vlen k) st inv
      with (allocNode OpAsyncCopy 0 THandle r [lookupVar vEnv vdst, lookupVar vEnv vsrc, lookupVar vEnv vlen] (ArgAsyncCopy kind) (barrierScopes st)) proof eqA
    _ | (u, st1) =
      let sb = stepBarrier st inv
          s1 : StepPost ph (barrierScopes st) st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpAsyncCopy 0 THandle r [lookupVar vEnv vdst, lookupVar vEnv vsrc, lookupVar vEnv vlen]
                 (ArgAsyncCopy kind) (barrierScopes st) (allPhasesAllowed ph OpAsyncCopy Refl Refl) () sb.inv1
      in stepComp (stepComp sb s1) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SDup {ok} v k) st inv
      with (allocNode OpDup 0 TUnit r [lookupVar vEnv v] ArgNone st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpDup 0 TUnit r [lookupVar vEnv v] ArgNone st
                 (boolEqRestore (allowedInPhase ph OpDup) ok) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv vEnv (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SDrop {ok} dk v k) st inv
      with (allocNode OpDrop 0 TUnit r [lookupVar vEnv v] (ArgDrop dk) (barrierScopes st)) proof eqA
    _ | (u, st1) =
      let sb = stepBarrier st inv
          s1 : StepPost ph (barrierScopes st) st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpDrop 0 TUnit r [lookupVar vEnv v] (ArgDrop dk) (barrierScopes st)
                 (boolEqRestore (allowedInPhase ph OpDrop) ok) () sb.inv1
      in stepComp (stepComp sb s1) (stepLowerRegion r jEnv lEnv vEnv (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SIsUnique {ok} v k) st inv
      with (allocNode OpIsUnique 0 TBool r [lookupVar vEnv v] ArgNone st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpIsUnique 0 TBool r [lookupVar vEnv v] ArgNone st
                 (boolEqRestore (allowedInPhase ph OpIsUnique) ok) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SReset {ok} cell k) st inv
      with (allocNode OpReset 0 TReuseTok r [lookupVar vEnv cell] ArgNone (barrierScopes st)) proof eqA
    _ | (u, st1) =
      let sb = stepBarrier st inv
          s1 : StepPost ph (barrierScopes st) st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpReset 0 TReuseTok r [lookupVar vEnv cell] ArgNone (barrierScopes st)
                 (boolEqRestore (allowedInPhase ph OpReset) ok) () sb.inv1
      in stepComp (stepComp sb s1) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SReuse {ok} tok sid cid mask _ fields k) st inv
      with (allocNode OpReuse 0 (TSum sid) r (lookupVar vEnv tok :: lookupAllVars vEnv fields) (ArgReuse sid cid mask) (barrierScopes st)) proof eqA
    _ | (u, st1) =
      let sb = stepBarrier st inv
          s1 : StepPost ph (barrierScopes st) st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpReuse 0 (TSum sid) r (lookupVar vEnv tok :: lookupAllVars vEnv fields)
                 (ArgReuse sid cid mask) (barrierScopes st)
                 (boolEqRestore (allowedInPhase ph OpReuse) ok) () sb.inv1
      in stepComp (stepComp sb s1) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SFrameOp {ok} fk bytesOrOff _ resTy args k) st inv
      with (allocNode OpFrameOp 0 resTy r (lookupAllVars vEnv args) (ArgFrame fk bytesOrOff) st) proof eqA
    _ | (u, st1) =
      let s1 : StepPost ph st st1
          s1 = rewrite sym (pairSnd eqA) in
               stepAllocNode OpFrameOp 0 resTy r (lookupAllVars vEnv args) (ArgFrame fk bytesOrOff) st
                 (boolEqRestore (allowedInPhase ph OpFrameOp) ok) () inv
      in stepComp s1 (stepLowerRegion r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1 s1.inv1)

  -- Terminators
  stepLowerRegion r _ _ vEnv _ (TReturn v) st inv
      with (allocNode OpReturn 0 TUnit r [lookupVar vEnv v] ArgNone st) proof eqA
    _ | (_, st1) =
      rewrite sym (pairSnd eqA) in
      stepAllocNode OpReturn 0 TUnit r [lookupVar vEnv v] ArgNone st
        (allPhasesAllowed ph OpReturn Refl Refl) () inv

  stepLowerRegion r jEnv _ vEnv _ (TJumpJoin jv args) st inv
      with (allocNode OpJump 0 TUnit r (lookupAllVars vEnv args) (ArgJump (lookupJoin jEnv jv)) st) proof eqA
    _ | (_, st1) =
      rewrite sym (pairSnd eqA) in
      stepAllocNode OpJump 0 TUnit r (lookupAllVars vEnv args) (ArgJump (lookupJoin jEnv jv)) st
        (allPhasesAllowed ph OpJump Refl Refl) () inv

  stepLowerRegion r _ lEnv vEnv _ (TJumpLoop lv args) st inv
      with (allocNode OpJump 0 TUnit r (lookupAllVars vEnv args) (ArgJump (lookupLoop lEnv lv)) st) proof eqA
    _ | (_, st1) =
      rewrite sym (pairSnd eqA) in
      stepAllocNode OpJump 0 TUnit r (lookupAllVars vEnv args) (ArgJump (lookupLoop lEnv lv)) st
        (allPhasesAllowed ph OpJump Refl Refl) () inv

  stepLowerRegion r jEnv lEnv vEnv _ (TSwitch scrut arms defArm) st inv
      with (lowerArms r jEnv lEnv vEnv arms st) proof eq1
    _ | (armPairs, st1)
        with (buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] defArm st1) proof eq2
      _ | (defRgn, st2)
          with (allocNode OpSwitch 0 TUnit r [lookupVar vEnv scrut] (ArgSwitch armPairs defRgn) st2) proof eq3
        _ | (_, st3) =
          let s1 : StepPost ph st st1
              s1 = rewrite sym (pairSnd eq1) in stepLowerArms r jEnv lEnv vEnv arms st inv
              s2 : StepPost ph st1 st2
              s2 = rewrite sym (pairSnd eq2) in
                   stepBuildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] defArm st1 s1.inv1
              s3 : StepPost ph st2 st3
              s3 = rewrite sym (pairSnd eq3) in
                   stepAllocNode OpSwitch 0 TUnit r [lookupVar vEnv scrut] (ArgSwitch armPairs defRgn) st2
                     (allPhasesAllowed ph OpSwitch Refl Refl) () s2.inv1
          in stepComp (stepComp s1 s2) s3

  stepLowerRegion r _ _ vEnv _ (TTailCall fv fnName args) st inv
      with (allocNode OpTailCall 0 TUnit r (lookupAllVars vEnv args) (ArgCall (fnVarIdx fv) fnName) st) proof eqA
    _ | (_, st1) =
      rewrite sym (pairSnd eqA) in
      stepAllocNode OpTailCall 0 TUnit r (lookupAllVars vEnv args) (ArgCall (fnVarIdx fv) fnName) st
        (allPhasesAllowed ph OpTailCall Refl Refl) () inv

  stepLowerRegion r _ _ vEnv _ (TCrash cause loc mOp) st inv with (mOp)
    _ | Nothing with (allocNode OpCrash 0 TUnit r [] (ArgCrash cause loc) st) proof eqA
      _ | (_, st1) =
        rewrite sym (pairSnd eqA) in
        stepAllocNode OpCrash 0 TUnit r [] (ArgCrash cause loc) st
          (allPhasesAllowed ph OpCrash Refl Refl) () inv
    _ | Just v with (allocNode OpCrash 0 TUnit r [lookupVar vEnv v] (ArgCrash cause loc) st) proof eqA
      _ | (_, st1) =
        rewrite sym (pairSnd eqA) in
        stepAllocNode OpCrash 0 TUnit r [lookupVar vEnv v] (ArgCrash cause loc) st
          (allPhasesAllowed ph OpCrash Refl Refl) () inv

  stepLowerRegion r _ _ _ _ (TUnreachable _) st inv
      with (allocNode OpUnreachable 0 TUnit r [] (ArgUnreachable True) st) proof eqA
    _ | (_, st1) =
      rewrite sym (pairSnd eqA) in
      stepAllocNode OpUnreachable 0 TUnit r [] (ArgUnreachable True) st
        (allPhasesAllowed ph OpUnreachable Refl Refl) () inv

  stepLowerRegion r jEnv lEnv vEnv _ (TWait valTy fut resumeRgn cancelRgn) st inv
      with (buildSubRegionSpecs (Just r) RgnWaitResume jEnv lEnv vEnv [(valTy, Owned)] resumeRgn st) proof eq1
    _ | (resR, st1)
        with (buildSubRegionSpecs (Just r) RgnWaitCancel jEnv lEnv vEnv [] cancelRgn st1) proof eq2
      _ | (canR, st2)
          with (allocNode OpWait 0 TUnit r [lookupVar vEnv fut] (ArgWait resR canR) st2) proof eq3
        _ | (_, st3) =
          let s1 : StepPost ph st st1
              s1 = rewrite sym (pairSnd eq1) in
                   stepBuildSubRegionSpecs (Just r) RgnWaitResume jEnv lEnv vEnv [(valTy, Owned)] resumeRgn st inv
              s2 : StepPost ph st1 st2
              s2 = rewrite sym (pairSnd eq2) in
                   stepBuildSubRegionSpecs (Just r) RgnWaitCancel jEnv lEnv vEnv [] cancelRgn st1 s1.inv1
              s3 : StepPost ph st2 st3
              s3 = rewrite sym (pairSnd eq3) in
                   stepAllocNode OpWait 0 TUnit r [lookupVar vEnv fut] (ArgWait resR canR) st2
                     (allPhasesAllowed ph OpWait Refl Refl) () s2.inv1
          in stepComp (stepComp s1 s2) s3

  stepLowerArms : {ph : Phase} ->
                  (r : RegionId) -> (jEnv : Env joins RegionId) -> (lEnv : Env loops RegionId) ->
                  (vEnv : Env ctx UOpId) ->
                  (arms : List (Integer, Region tenv sigs ph joins loops ctx retT)) ->
                  (st : BuildState) -> BuildInv ph st ->
                  StepPost ph st (Builtin.snd (lowerArms r jEnv lEnv vEnv arms st))
  stepLowerArms _ _ _ _ [] st inv = stepRefl st inv
  stepLowerArms r jEnv lEnv vEnv ((_, arm) :: rest) st inv
      with (buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] arm st) proof eq1
    _ | (_, st1)
        with (lowerArms r jEnv lEnv vEnv rest st1) proof eq2
      _ | (_, st2) =
        let s1 : StepPost ph st st1
            s1 = rewrite sym (pairSnd eq1) in
                 stepBuildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] arm st inv
            s2 : StepPost ph st1 st2
            s2 = rewrite sym (pairSnd eq2) in
                 stepLowerArms r jEnv lEnv vEnv rest st1 s1.inv1
        in stepComp s1 s2

  stepBuildSubRegionSpecs : {ph : Phase} ->
                            (parentRgn : Maybe RegionId) -> (kind : RegionKind) ->
                            (jEnv : Env joins RegionId) -> (lEnv : Env loops RegionId) ->
                            (outerEnv : Env ctx UOpId) ->
                            (pSpecs : List (Ty, OwnershipMode)) ->
                            (body : Region tenv sigs ph joins loops (map Builtin.fst pSpecs ++ ctx) retT) ->
                            (st : BuildState) -> BuildInv ph st ->
                            StepPost ph st (Builtin.snd (buildSubRegionSpecs parentRgn kind jEnv lEnv outerEnv pSpecs body st))
  stepBuildSubRegionSpecs parentRgn kind jEnv lEnv outerEnv pSpecs body st inv
      with (allocParamsEnv st.nextRgn 0 pSpecs (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn jEnv lEnv (appendEnv pEnv outerEnv) [] body st1) proof eq2
      _ | (bStmts, bTerm, st2) =
        let s1 : StepPost ph (enterRegionState st) st1
            s1 = rewrite sym (tripleTrd eq1) in
                 stepAllocParamsEnv st.nextRgn 0 pSpecs (enterRegionState st) (stepEnterRgn st inv)
            s2 : StepPost ph st1 st2
            s2 = rewrite sym (tripleTrd eq2) in
                 stepLowerRegion st.nextRgn jEnv lEnv (appendEnv pEnv outerEnv) [] body st1 s1.inv1
        in stepWrapRegion st inv st2 (stepComp s1 s2) parentRgn kind pIds bStmts bTerm

-- Top-level universal lowering theorems

skipPos : (y : RegionNode) -> LTE 1 y.rgnId -> (acc : List RegionNode) ->
          lookupRegion 0 acc = Just rNode ->
          lookupRegion 0 (y :: acc) = Just rNode
skipPos (MkRegionNode Z _ _ _ _ _) yGe _ _ = absurd yGe
skipPos (MkRegionNode (S _) _ _ _ _ _) _ _ prf = prf

lookupRegionZeroSkipsPos : (rNode : RegionNode) -> rNode.rgnId = 0 ->
                           (xs : List RegionNode) -> All (\rn => LTE 1 rn.rgnId) xs ->
                           lookupRegion 0 (reverseOnto [rNode] xs) = Just rNode
lookupRegionZeroSkipsPos rNode eq0 xs ge =
  go xs ge [rNode] (rewrite eq0 in Refl)
  where
    go : (ys : List RegionNode) -> All (\rn => LTE 1 rn.rgnId) ys ->
         (acc : List RegionNode) -> lookupRegion 0 acc = Just rNode ->
         lookupRegion 0 (reverseOnto acc ys) = Just rNode
    go [] [] _ prf = prf
    go (y :: ys) (yGe :: yRest) acc prf =
      go ys yRest (y :: acc) (skipPos y yGe acc prf)

||| Complete bundle of universal lowering invariants proved in a single pass
||| over any `TypedFn tenv sigs ph`.
public export
record LoweredProps (ph : Phase) (fg : FnGraph) where
  constructor MkLoweredProps
  allPhaseLegal  : All (\nd => allowedInPhase ph nd.op = True) fg.nodes
  allTrustedUnr  : All NodeTrustedUnreachable fg.nodes
  uniqueNodeIds  : NoDupNat (map (.nodeId) fg.nodes)
  uniqueRgnIds   : NoDupNat (map (.rgnId) fg.regions)
  rootIsZero     : fg.root = 0
  rootWellFormed : (rn : RegionNode **
                     (lookupRegion fg.root fg.regions = Just rn,
                      rn.parent = Nothing,
                      rn.kind = RgnFnBody))

public export
lowerToArenaSound : {ph : Phase} -> (fn : TypedFn tenv sigs ph) -> LoweredProps ph (lowerToArena fn)
lowerToArenaSound (MkTypedFn fnName params retTy body)
    with (allocParamsEnv 0 0 params (enterRegionState UOp.Arena.initBuild)) proof eq1
  _ | (pIds, pEnv, st1)
      with (lowerRegionBody 0 ENil ENil pEnv [] body st1) proof eq2
    _ | (bStmts, bTerm, MkBuildState nn2 nr2 ns2 rs2 sc2) =
      let s1 : StepPost ph (enterRegionState UOp.Arena.initBuild) st1
          s1 = rewrite sym (tripleTrd eq1) in
               stepAllocParamsEnv 0 0 params (enterRegionState UOp.Arena.initBuild)
                 (stepEnterRgn UOp.Arena.initBuild (initBuildInv ph))
          s2 : StepPost ph st1 (MkBuildState nn2 nr2 ns2 rs2 sc2)
          s2 = rewrite sym (tripleTrd eq2) in
               stepLowerRegion 0 ENil ENil pEnv [] body st1 s1.inv1
          bodyStep = stepComp s1 s2
          sWrap = stepWrapRegion UOp.Arena.initBuild (initBuildInv ph) (MkBuildState nn2 nr2 ns2 rs2 sc2) bodyStep Nothing RgnFnBody pIds bStmts bTerm
          ge1 : All (\rn => LTE 1 rn.rgnId) rs2
          ge1 = rewrite bodyStep.rgnsSplit in rewrite appendNilRightNeutral bodyStep.addedRgns in bodyStep.addedGe
      in MkLoweredProps
           (allReverse (allWeaken (\_, ok => ok.phaseOk) sWrap.inv1.nodesOk))
           (allReverse (allWeaken (\_, ok => ok.unrOk) sWrap.inv1.nodesOk))
           (rewrite mapReverse (.nodeId) ns2 in noDupReverse (nibImpliesNoDup sWrap.inv1.nodeIds))
           (rewrite mapReverse (.rgnId) (MkRegionNode 0 Nothing RgnFnBody pIds bStmts bTerm :: rs2) in noDupReverse sWrap.inv1.rgnNoDup)
           Refl
           (MkRegionNode 0 Nothing RgnFnBody pIds bStmts bTerm **
             (lookupRegionZeroSkipsPos (MkRegionNode 0 Nothing RgnFnBody pIds bStmts bTerm) Refl rs2 ge1, Refl, Refl))

||| Universal theorem: every node emitted by `lowerToArena` obeys phase discipline.
public export
lowerPreservesPhase : {ph : Phase} -> (fn : TypedFn tenv sigs ph) ->
                      All (\nd => allowedInPhase ph nd.op = True) (lowerToArena fn).nodes
lowerPreservesPhase fn = (lowerToArenaSound fn).allPhaseLegal

||| Universal theorem: `lowerToArena` NEVER emits an untrusted `OpUnreachable`.
public export
lowerNeverEmitsUntrustedUnreachable : {ph : Phase} -> (fn : TypedFn tenv sigs ph) ->
                                      All NodeTrustedUnreachable (lowerToArena fn).nodes
lowerNeverEmitsUntrustedUnreachable fn = (lowerToArenaSound fn).allTrustedUnr

||| Universal theorem: every node in `(lowerToArena fn).nodes` has a distinct `UOpId`.
public export
lowerUniqueNodeIds : {ph : Phase} -> (fn : TypedFn tenv sigs ph) ->
                     NoDupNat (map (.nodeId) (lowerToArena fn).nodes)
lowerUniqueNodeIds fn = (lowerToArenaSound fn).uniqueNodeIds

||| Universal theorem: every region in `(lowerToArena fn).regions` has a distinct `RegionId`.
public export
lowerUniqueRegionIds : {ph : Phase} -> (fn : TypedFn tenv sigs ph) ->
                       NoDupNat (map (.rgnId) (lowerToArena fn).regions)
lowerUniqueRegionIds fn = (lowerToArenaSound fn).uniqueRgnIds

||| Universal theorem: `lowerToArena`'s root region exists in `.regions` with
||| `parent = Nothing` and `kind = RgnFnBody`.
public export
lowerRootWellFormed : {ph : Phase} -> (fn : TypedFn tenv sigs ph) ->
                      (rn : RegionNode **
                        (lookupRegion (lowerToArena fn).root (lowerToArena fn).regions = Just rn,
                         rn.parent = Nothing,
                         rn.kind = RgnFnBody))
lowerRootWellFormed fn = (lowerToArenaSound fn).rootWellFormed

-- Universal UOp.Rewrite Semantic Soundness Proofs

||| Witness that every `Just c` in `KnownConst ctx` matches the runtime `Env ctx Val`.
public export
data KnownMatches : KnownConst ctx -> Env ctx Val -> Type where
  KMNil      : KnownMatches KCNil ENil
  KMUnknown  : KnownMatches kc env -> KnownMatches (KCCons Nothing kc) (ECons v env)
  KMKnown    : v = constToVal c -> KnownMatches kc env ->
               KnownMatches (KCCons (Just c) kc) (ECons v env)

public export
lookupKnownSound : KnownMatches kc env -> (v : Var ctx t) ->
                   lookupKnown kc v = Just c ->
                   lookupVar env v = constToVal c
lookupKnownSound (KMUnknown _) Here prf = absurd prf
lookupKnownSound (KMKnown eq _) Here Refl = eq
lookupKnownSound (KMUnknown rest) (There v) prf = lookupKnownSound rest v prf
lookupKnownSound (KMKnown _ rest) (There v) prf = lookupKnownSound rest v prf

public export
valToConstSound : (v : Val) -> (c : ConstVal) -> valToConst v = Just c -> constToVal c = v
valToConstSound (VBits w s n) c prf with (decEq (maskBits w n) n)
  valToConstSound (VBits w s n) (CBits w s n) Refl | Yes eq = rewrite eq in Refl
  valToConstSound (VBits w s n) _ prf              | No  _  = absurd prf
valToConstSound (VBool b) (CBool b) Refl = Refl
valToConstSound (VChar ch) (CChar ch) Refl = Refl
valToConstSound (VBig n) (CBig n) Refl = Refl
valToConstSound (VF64 bits) (CF64 bits) Refl = Refl
valToConstSound VUnit _ prf = absurd prf
valToConstSound (VStr _) _ prf = absurd prf
valToConstSound (VBuilder _) _ prf = absurd prf
valToConstSound (VAtom _ _) _ prf = absurd prf
valToConstSound (VCell _) _ prf = absurd prf
valToConstSound (VToken _) _ prf = absurd prf
valToConstSound (VHole _) _ prf = absurd prf
valToConstSound (VArray _) _ prf = absurd prf
valToConstSound (VView _ _ _ _) _ prf = absurd prf
valToConstSound (VClosure _ _) _ prf = absurd prf
valToConstSound (VMemo _) _ prf = absurd prf
valToConstSound (VFuture _) _ prf = absurd prf

public export
bindMJust : (mx : Maybe a) -> (f : a -> Maybe b) -> bindM mx f = Just y ->
            (x : a ** (mx = Just x, f x = Just y))
bindMJust Nothing  _ prf = absurd prf
bindMJust (Just x) _ prf = (x ** (Refl, prf))

public export
justInj : Just x = Just y -> x = y
justInj Refl = Refl

public export
evalResValToConst : (res : Either MachineFault Val) -> (c : ConstVal) ->
                    rightValToConst res = Just c ->
                    res = Right (constToVal c)
evalResValToConst (Left _)   _ p = absurd p
evalResValToConst (Right v') c p = cong Right (sym (valToConstSound v' c p))

||| Universal constant-folding semantic soundness theorem over all `PureExpr`s.
public export
constFoldExprSound : {kc : KnownConst ctx} -> {c : ConstVal} ->
                     KnownMatches kc env ->
                     (e : PureExpr tenv ctx t) -> (h : Heap) ->
                     constFoldExpr kc e = Just c ->
                     evalPureTyped e env h = Right (constToVal c)
constFoldExprSound _ (EConst c) _ Refl = Refl
constFoldExprSound {kc} {c} km (EAluUnary op v _) _ prf =
  let (cv ** (lkEq, step1)) = bindMJust (lookupKnown kc v) _ prf
      vEq = lookupKnownSound km v lkEq
  in rewrite vEq in evalResValToConst (evalAlu op [constToVal cv]) c step1
constFoldExprSound {kc} {c} km (EAluBin op v1 v2 _) _ prf =
  let (c1 ** (lk1, step1)) = bindMJust (lookupKnown kc v1) _ prf
      (c2 ** (lk2, step2)) = bindMJust (lookupKnown kc v2) _ step1
      v1Eq = lookupKnownSound km v1 lk1
      v2Eq = lookupKnownSound km v2 lk2
  in rewrite v1Eq in rewrite v2Eq in
     evalResValToConst (evalAlu op [constToVal c1, constToVal c2]) c step2
constFoldExprSound {kc} {c} km (EAluDiv op _ v1 (MkWitness v2)) _ prf =
  let (c1 ** (lk1, step1)) = bindMJust (lookupKnown kc v1) _ prf
      (c2 ** (lk2, step2)) = bindMJust (lookupKnown kc v2) _ step1
      v1Eq = lookupKnownSound km v1 lk1
      v2Eq = lookupKnownSound km v2 lk2
  in rewrite v1Eq in rewrite v2Eq in
     evalResValToConst (evalAlu op [constToVal c1, constToVal c2]) c step2
constFoldExprSound {kc} {c} km (ECast cop v resTy) _ prf =
  let (cv ** (lkEq, step1)) = bindMJust (lookupKnown kc v) _ prf
      vEq = lookupKnownSound km v lkEq
  in rewrite vEq in evalResValToConst (evalCast cop resTy (constToVal cv)) c step1
constFoldExprSound {kc} km (EWhere _ vc vt vf) _ prf =
  let (cc ** (lkC, step1)) = bindMJust (lookupKnown kc vc) _ prf
      vcEq = lookupKnownSound km vc lkC
  in case cc of
       CBool True =>
         let vtEq = lookupKnownSound km vt step1
         in rewrite vcEq in rewrite vtEq in Refl
       CBool False =>
         let vfEq = lookupKnownSound km vf step1
         in rewrite vcEq in rewrite vfEq in Refl
       CUnit          => absurd step1
       CBits _ _ _    => absurd step1
       CF64 _         => absurd step1
       CChar _        => absurd step1
       CBig _         => absurd step1
       CStr _         => absurd step1
       CAtom _ _      => absurd step1
       CEmptyBuilder  => absurd step1
       CNullToken     => absurd step1
constFoldExprSound _ (EFieldVal _ _ _ _ _) _ prf = absurd prf
constFoldExprSound _ (ETag _) _ prf = absurd prf
constFoldExprSound _ (EArrayIndex _ _ _) _ prf = absurd prf
constFoldExprSound _ (EArrayView _ _ _ _ _ _) _ prf = absurd prf
constFoldExprSound _ (EExtPure _ _) _ prf = absurd prf

public export
evalTransportConst : {0 tenv : TypeEnv} -> {0 ctx : List Ty} -> {u, t : Ty} ->
                     (c : ConstVal) -> (eq1 : constTy c = u) -> (eq2 : u = t) ->
                     (env : Env ctx Val) -> (h : Heap) ->
                     evalPureTyped (the (PureExpr tenv ctx t) (rewrite sym eq2 in rewrite sym eq1 in EConst c)) env h
                       = Right (constToVal c)
evalTransportConst _ Refl Refl _ _ = Refl

||| Universal semantic preservation theorem for `rewritePureExpr`.
public export
rewritePureExprSound : {kc : KnownConst ctx} -> KnownMatches kc env ->
                       (e : PureExpr tenv ctx t) -> (h : Heap) ->
                       evalPureTyped (rewritePureExpr kc e) env h = evalPureTyped e env h
rewritePureExprSound {kc} km e h with (constFoldExpr kc e) proof foldPrf
  _ | Nothing = Refl
  _ | Just c with (decEqTy (constTy c) (pureExprTy e))
    _ | No  _  = Refl
    _ | Yes eq =
      rewrite evalTransportConst {tenv} {ctx} c eq (pureExprTyExact e) env h in
      sym (constFoldExprSound km e h foldPrf)

-- Universal strengthening semantic soundness (dead pure binding elimination)

public export
strengthenVarSound : (v : Var (u :: ctx) t) -> (v' : Var ctx t) ->
                     strengthenVar v = Just v' ->
                     lookupVar (ECons x env) v = lookupVar env v'
strengthenVarSound Here _ prf = absurd prf
strengthenVarSound (There v) v Refl = Refl

public export
strengthenAllVarsSound : (vs : AllVars (u :: ctx) ts) -> (vs' : AllVars ctx ts) ->
                         strengthenAllVars vs = Just vs' ->
                         lookupAllVars (ECons x env) vs = lookupAllVars env vs'
strengthenAllVarsSound NilV NilV Refl = Refl
strengthenAllVarsSound (ConsV v vs) vs' prf =
  let (v1 ** (p1, s1)) = bindMJust (strengthenVar v) _ prf
      (vs1 ** (p2, s2)) = bindMJust (strengthenAllVars vs) _ s1
  in rewrite sym (justInj s2) in
     rewrite strengthenVarSound {x} {env} v v1 p1 in
     rewrite strengthenAllVarsSound {x} {env} vs vs1 p2 in Refl

public export
strengthenVectVarsSound : (vs : Vect n (Var (u :: ctx) t)) -> (vs' : Vect n (Var ctx t)) ->
                          strengthenVectVars vs = Just vs' ->
                          lookupVectVars (ECons x env) vs = lookupVectVars env vs'
strengthenVectVarsSound [] [] Refl = Refl
strengthenVectVarsSound (v :: vs) vs' prf =
  let (v1 ** (p1, s1)) = bindMJust (strengthenVar v) _ prf
      (vs1 ** (p2, s2)) = bindMJust (strengthenVectVars vs) _ s1
  in rewrite sym (justInj s2) in
     rewrite strengthenVarSound {x} {env} v v1 p1 in
     rewrite strengthenVectVarsSound {x} {env} vs vs1 p2 in Refl

||| Universal theorem: strengthening a pure expression that does not mention
||| the head variable preserves evaluation identically across all `Heap`s.
public export
strengthenPureSound : (e : PureExpr tenv (u :: ctx) t) -> (e' : PureExpr tenv ctx t) ->
                      strengthenPure e = Just e' ->
                      evalPureTyped e (ECons x env) h = evalPureTyped e' env h
strengthenPureSound (EConst c) e' prf = rewrite sym (justInj prf) in Refl
strengthenPureSound (EAluUnary op v r) e' prf =
  let (v1 ** (p1, s1)) = bindMJust (strengthenVar v) _ prf
  in rewrite sym (justInj s1) in rewrite strengthenVarSound {x} {env} v v1 p1 in Refl
strengthenPureSound (EAluBin op v1 v2 r) e' prf =
  let (a1 ** (p1, s1)) = bindMJust (strengthenVar v1) _ prf
      (a2 ** (p2, s2)) = bindMJust (strengthenVar v2) _ s1
  in rewrite sym (justInj s2) in
     rewrite strengthenVarSound {x} {env} v1 a1 p1 in
     rewrite strengthenVarSound {x} {env} v2 a2 p2 in Refl
strengthenPureSound (EAluDiv op a v1 (MkWitness v2)) e' prf =
  let (a1 ** (p1, s1)) = bindMJust (strengthenVar v1) _ prf
      (a2 ** (p2, s2)) = bindMJust (strengthenVar v2) _ s1
  in rewrite sym (justInj s2) in
     rewrite strengthenVarSound {x} {env} v1 a1 p1 in
     rewrite strengthenVarSound {x} {env} v2 a2 p2 in Refl
strengthenPureSound (ECast cop v r) e' prf =
  let (v1 ** (p1, s1)) = bindMJust (strengthenVar v) _ prf
  in rewrite sym (justInj s1) in rewrite strengthenVarSound {x} {env} v v1 p1 in Refl
strengthenPureSound (EWhere a vc vt vf) e' prf =
  let (ac ** (p1, s1)) = bindMJust (strengthenVar vc) _ prf
      (at ** (p2, s2)) = bindMJust (strengthenVar vt) _ s1
      (af ** (p3, s3)) = bindMJust (strengthenVar vf) _ s2
  in rewrite sym (justInj s3) in
     rewrite strengthenVarSound {x} {env} vc ac p1 in
     rewrite strengthenVarSound {x} {env} vt at p2 in
     rewrite strengthenVarSound {x} {env} vf af p3 in Refl
strengthenPureSound (EFieldVal sid cid fidx fty v) e' prf =
  let (v1 ** (p1, s1)) = bindMJust (strengthenVar v) _ prf
  in rewrite sym (justInj s1) in rewrite strengthenVarSound {x} {env} v v1 p1 in Refl
strengthenPureSound (ETag v) e' prf =
  let (v1 ** (p1, s1)) = bindMJust (strengthenVar v) _ prf
  in rewrite sym (justInj s1) in rewrite strengthenVarSound {x} {env} v v1 p1 in Refl
strengthenPureSound (EArrayIndex a arr idxs) e' prf =
  let (a1 ** (p1, s1)) = bindMJust (strengthenVar arr) _ prf
      (i1 ** (p2, s2)) = bindMJust (strengthenVectVars idxs) _ s1
  in rewrite sym (justInj s2) in
     rewrite strengthenVarSound {x} {env} arr a1 p1 in
     rewrite strengthenVectVarsSound {x} {env} idxs i1 p2 in Refl
strengthenPureSound (EArrayView a arr rk off exts strs) e' prf =
  let (a1 ** (p1, s1)) = bindMJust (strengthenVar arr) _ prf
      (o1 ** (p2, s2)) = bindMJust (strengthenVar off) _ s1
      (e1 ** (p3, s3)) = bindMJust (strengthenVectVars exts) _ s2
      (t1 ** (p4, s4)) = bindMJust (strengthenVectVars strs) _ s3
  in rewrite sym (justInj s4) in
     rewrite strengthenVarSound {x} {env} arr a1 p1 in
     rewrite strengthenVarSound {x} {env} off o1 p2 in
     rewrite strengthenVectVarsSound {x} {env} exts e1 p3 in
     rewrite strengthenVectVarsSound {x} {env} strs t1 p4 in Refl
strengthenPureSound (EExtPure esym args) e' prf =
  let (a1 ** (p1, s1)) = bindMJust (strengthenAllVars args) _ prf
  in rewrite sym (justInj s1) in rewrite strengthenAllVarsSound {x} {env} args a1 p1 in Refl
