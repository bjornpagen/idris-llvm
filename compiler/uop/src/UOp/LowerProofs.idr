-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scope and phase invariants of the arena builder. Binding proofs hold
||| at a fixed heap and make no claim about deleting a computation.
module UOp.LowerProofs

import Data.Bits
import Data.List
import Data.List.Quantifiers
import Data.Nat
import Data.SortedMap
import Data.Vect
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

-- Generic list predicates and uniqueness witnesses (erased at quantity 0)

public export
0 allAppend : All p xs -> All p ys -> All p (xs ++ ys)
allAppend [] ys = ys
allAppend (px :: pxs) ys = px :: allAppend pxs ys

public export
0 allWeaken : {xs : List a} -> ((x : a) -> p x -> q x) -> All p xs -> All q xs
allWeaken {xs = []} _ [] = []
allWeaken {xs = x :: _} f (px :: pxs) = f x px :: allWeaken f pxs

0 allRevOnto : All p xs -> All p acc -> All p (reverseOnto acc xs)
allRevOnto [] acc = acc
allRevOnto (px :: pxs) acc = allRevOnto pxs (px :: acc)

public export
0 allReverse : All p xs -> All p (reverse xs)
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

0 ltNotEq : LTE (S a) b -> a = b -> Void
ltNotEq (LTESucc prf) Refl = succNotLTEpred prf

0 gtNotEq : LTE (S b) a -> a = b -> Void
gtNotEq prf eq = ltNotEq prf (sym eq)

0 notInAppend : NotInNat x xs -> NotInNat x ys -> NotInNat x (xs ++ ys)
notInAppend NINil ys = ys
notInAppend (NICons neq rest) ys = NICons neq (notInAppend rest ys)

0 notInFromLtMap : {f : a -> Nat} -> (x : Nat) -> All (\el => LTE (S (f el)) x) xs ->
                   NotInNat x (map f xs)
notInFromLtMap _ [] = NINil
notInFromLtMap x (lt :: rest) = NICons (gtNotEq lt) (notInFromLtMap x rest)

0 notInFromGtMap : {f : a -> Nat} -> (x : Nat) -> All (\el => LTE (S x) (f el)) xs ->
                   NotInNat x (map f xs)
notInFromGtMap _ [] = NINil
notInFromGtMap x (gt :: rest) = NICons (ltNotEq gt) (notInFromGtMap x rest)

0 notInFromCut : (cut : Nat) -> (x : Nat) -> LTE cut x ->
                 {f : a -> Nat} -> {ys : List a} -> All (\el => LTE (S (f el)) cut) ys ->
                 NotInNat x (map f ys)
notInFromCut _ _ _ {ys = []} [] = NINil
notInFromCut cut x ge {ys = _ :: _} (lt :: rest) =
  NICons (gtNotEq (transitive lt ge)) (notInFromCut cut x ge rest)

0 noDupBoundAppend : {f : a -> Nat} -> (cut : Nat) ->
                     {xs, ys : List a} ->
                     NoDupNat (map f xs) -> All (\el => LTE cut (f el)) xs ->
                     NoDupNat (map f ys) -> All (\el => LTE (S (f el)) cut) ys ->
                     NoDupNat (map f (xs ++ ys))
noDupBoundAppend _ {xs = []} NDNil [] ndYs _ = ndYs
noDupBoundAppend cut {xs = x :: xs'} {ys} (NDCons ni ndXs) (ge :: ges) ndYs lts =
  NDCons (rewrite Data.List.mapAppend f xs' ys in notInAppend ni (notInFromCut cut (f x) ge lts))
         (noDupBoundAppend cut ndXs ges ndYs lts)

0 notInContradictsIn : NotInNat x xs -> InNat x xs -> Void
notInContradictsIn (NICons neq _) InHere = neq Refl
notInContradictsIn (NICons _ rest) (InThere ins) = notInContradictsIn rest ins

0 notInToDisjoint : NotInNat x xs -> (k : Nat) -> InNat k xs -> (k = x -> Void)
notInToDisjoint ni k ins Refl = notInContradictsIn ni ins

0 noDupRevOnto : {xs : List Nat} -> NoDupNat xs -> NoDupNat acc ->
                 ((k : Nat) -> InNat k xs -> NotInNat k acc) ->
                 NoDupNat (reverseOnto acc xs)
noDupRevOnto {xs = []} NDNil ndAcc _ = ndAcc
noDupRevOnto {xs = x :: xs'} (NDCons niX ndXs) ndAcc disj =
  noDupRevOnto ndXs (NDCons (disj x InHere) ndAcc)
    (\k, ins => NICons (notInToDisjoint niX k ins) (disj k (InThere ins)))

public export
0 noDupReverse : {xs : List Nat} -> NoDupNat xs -> NoDupNat (reverse xs)
noDupReverse nd = noDupRevOnto nd NDNil (\_, _ => NINil)

0 mapRevOnto : (f : a -> b) -> (acc : List a) -> (xs : List a) ->
               map f (reverseOnto acc xs) = reverseOnto (map f acc) (map f xs)
mapRevOnto _ _ [] = Refl
mapRevOnto f acc (x :: xs) = mapRevOnto f (x :: acc) xs

0 mapReverse : (f : a -> b) -> (xs : List a) -> map f (reverse xs) = reverse (map f xs)
mapReverse f xs = mapRevOnto f [] xs

0 pairSnd : {0 x, y : (a, b)} -> x = y -> Builtin.snd x = Builtin.snd y
pairSnd Refl = Refl

0 tripleTrd : {0 x, y : (a, b, c)} -> x = y -> Builtin.snd (Builtin.snd x) = Builtin.snd (Builtin.snd y)
tripleTrd Refl = Refl

-- Phase legality helpers for universal (non-phase-gated) ops

0 allPhasesAllowed : (ph : Phase) -> (o : Op) ->
                     opMinPhase o = PhPreDefunc -> opMaxPhase o = PhPostFrames ->
                     allowedInPhase ph o = True
allPhasesAllowed PhPreDefunc  o mMin mMax = rewrite mMin in rewrite mMax in Refl
allPhasesAllowed PhPostDefunc o mMin mMax = rewrite mMin in rewrite mMax in Refl
allPhasesAllowed PhPostArrays o mMin mMax = rewrite mMin in rewrite mMax in Refl
allPhasesAllowed PhPostTRMC   o mMin mMax = rewrite mMin in rewrite mMax in Refl
allPhasesAllowed PhPostMemory o mMin mMax = rewrite mMin in rewrite mMax in Refl
allPhasesAllowed PhPostFrames o mMin mMax = rewrite mMin in rewrite mMax in Refl

0 boolEqRestore : (b : Bool) -> (0 _ : b = True) -> b = True
boolEqRestore True  _    = Refl
boolEqRestore False Refl impossible

-- OpCon is legal in every phase. Its field mask cannot introduce a
-- destination before the phase that admits explicit hole operations.
0 noDestinationMaskFrom : (ph : Phase) -> allowedInPhase ph OpHole = False ->
                          (fields : FieldInits ph i ctx tys) -> holeMaskFrom fields = 0
noDestinationMaskFrom ph absent FINil = Refl
noDestinationMaskFrom ph absent (FIVal _ rest) = rewrite noDestinationMaskFrom ph absent rest in Refl
noDestinationMaskFrom ph absent (FIHole {ok} _ _) = absurd (trans (sym absent) ok)

public export
0 noDestinationMask : (ph : Phase) -> allowedInPhase ph OpHole = False ->
                      (fields : FieldInits ph 0 ctx tys) -> holeMaskOf fields = 0
noDestinationMask = noDestinationMaskFrom

-- Record arguments in stack order within a block. Nested bodies can
-- allocate more IDs while their owning region is still being built.
public export
argumentIds : List RegionNode -> List UOpId
argumentIds [] = []
argumentIds (r :: rs) = reverse (map (.argId) r.args) ++ argumentIds rs

public export
definitionIds : FnGraph -> List UOpId
definitionIds fg = map (.nodeId) fg.nodes ++ argumentIds fg.regions

record Fresh (n : Nat) (xs : List Nat) where
  constructor Supply
  0 below : All (\x => LT x n) xs
  0 distinct : NoDupNat xs

-- The same operation reserves an instruction and a block argument.
-- The partition is arbitrary, so later spine order is immaterial.
0 insertFresh : {n : Nat} -> {ys : List Nat} -> (xs : List Nat) ->
                Fresh n (xs ++ ys) -> Fresh (S n) (xs ++ (n :: ys))
insertFresh [] (Supply bound unique) =
  Supply (reflexive :: allWeaken (\_, p => lteSuccRight p) bound)
         (NDCons (absent bound) unique)
  where
    absent : All (\i => LT i n) zs -> NotInNat n zs
    absent [] = NINil
    absent (p :: ps) = NICons (gtNotEq p) (absent ps)
insertFresh (x :: xs) (Supply (p :: ps) (NDCons q qs)) =
  let s = insertFresh {ys} xs (Supply ps qs)
  in Supply (lteSuccRight p :: s.below) (NDCons (keep xs q) s.distinct)
  where
    keep : (front : List Nat) -> NotInNat x (front ++ ys) -> NotInNat x (front ++ (n :: ys))
    keep [] rest = NICons (ltNotEq p) rest
    keep (_ :: rest) (NICons neq others) = NICons neq (keep rest others)

pending : List BlockArg -> List UOpId -> List UOpId
pending ps stack = reverseOnto stack (map (.argId) ps)

allocated : BuildState -> List UOpId -> List UOpId
allocated st = ((map (.nodeId) (reverse st.nodesRev) ++ argumentIds (reverse st.rgnsRev)) ++)

0 onto : (xs, ys : List a) -> reverseOnto ys xs = reverse xs ++ ys
onto [] ys = Refl
onto (x :: xs) ys =
  trans (onto xs (x :: ys)) (rewrite onto xs [x] in appendAssociative (reverse xs) [x] ys)

0 argumentSnoc : (rs : List RegionNode) -> (r : RegionNode) ->
                 argumentIds (rs ++ [r]) = argumentIds rs ++ reverse (map (.argId) r.args)
argumentSnoc [] r = appendNilRightNeutral (reverse (map (.argId) r.args))
argumentSnoc (x :: xs) r =
  rewrite argumentSnoc xs r in
  appendAssociative (reverse (map (.argId) x.args)) (argumentIds xs) (reverse (map (.argId) r.args))

0 supplyNode : (n : UOpId) -> (ns : List UOpNode) -> (rs : List RegionNode) ->
               (nd : UOpNode) -> nd.nodeId = n -> (stack : List UOpId) ->
               Fresh n ((map (.nodeId) (reverse ns) ++ argumentIds (reverse rs)) ++ stack) ->
               Fresh (S n) ((map (.nodeId) (reverse (nd :: ns)) ++ argumentIds (reverse rs)) ++ stack)
supplyNode n ns rs nd fresh stack before =
  rewrite onto ns [nd] in
  rewrite Data.List.mapAppend (.nodeId) (reverse ns) [nd] in
  rewrite fresh in put (map (.nodeId) (reverse ns)) (argumentIds (reverse rs)) before
  where
    put : (xs, ys : List UOpId) -> Fresh n ((xs ++ ys) ++ stack) ->
          Fresh (S n) (((xs ++ [n]) ++ ys) ++ stack)
    put xs ys bound =
      rewrite sym (appendAssociative xs [n] ys) in
      rewrite sym (appendAssociative xs (n :: ys) stack) in
      insertFresh {ys = ys ++ stack} xs (rewrite appendAssociative xs ys stack in bound)

0 closeArgs : (ns : List UOpNode) -> (rs : List RegionNode) -> (r : RegionNode) -> (stack : List UOpId) ->
              (map (.nodeId) (reverse ns) ++ argumentIds (reverse (r :: rs))) ++ stack =
              (map (.nodeId) (reverse ns) ++ argumentIds (reverse rs)) ++ pending r.args stack
closeArgs ns rs r stack =
  rewrite onto rs [r] in rewrite argumentSnoc (reverse rs) r in
  rewrite onto (map (.argId) r.args) stack in
  regroup (map (.nodeId) (reverse ns)) (argumentIds (reverse rs)) (reverse (map (.argId) r.args))
  where
    regroup : (xs, ys, zs : List UOpId) -> (xs ++ (ys ++ zs)) ++ stack = (xs ++ ys) ++ (zs ++ stack)
    regroup xs ys zs =
      rewrite appendAssociative xs ys zs in sym (appendAssociative (xs ++ ys) zs stack)

0 justNodes : (xs : List UOpId) -> NoDupNat (xs ++ ys) -> NoDupNat xs
justNodes [] _ = NDNil
justNodes (x :: xs) (NDCons p ps) = NDCons (keep xs p) (justNodes xs ps)
  where
    keep : (zs : List UOpId) -> NotInNat x (zs ++ ys) -> NotInNat x zs
    keep [] _ = NINil
    keep (_ :: zs) (NICons q rest) = NICons q (keep zs rest)

-- Builder state invariant and composable step delta (all fields erased at quantity 0)

public export
record BuildInv (ph : Phase) (st : BuildState) where
  constructor MkBuildInv
  0 nodesOk  : All (\nd => allowedInPhase ph nd.op = True) st.nodesRev
  0 rgnNoDup : NoDupNat (map (.rgnId) st.rgnsRev)
  0 rgnLt    : All (\rn => LTE (S rn.rgnId) st.nextRgn) st.rgnsRev

public export
0 initBuildInv : (ph : Phase) -> BuildInv ph UOp.Arena.initBuild
initBuildInv _ = MkBuildInv [] NDNil []

-- Each step acts on the owner's pending stack. The only non-identity
-- action reserves arguments. Closing a region installs exactly that list.
record Progress (ph : Phase) (st0 : BuildState) (st1 : BuildState)
                (push : List UOpId -> List UOpId) where
  constructor MkStepPost
  0 inv1       : BuildInv ph st1
  0 rgnMono    : LTE st0.nextRgn st1.nextRgn
  0 addedRgns  : List RegionNode
  0 rgnsSplit  : st1.rgnsRev = addedRgns ++ st0.rgnsRev
  0 addedGe    : All (\rn => LTE st0.nextRgn rn.rgnId) addedRgns
  0 addedLt    : All (\rn => LTE (S rn.rgnId) st1.nextRgn) addedRgns
  0 addedNoDup : NoDupNat (map (.rgnId) addedRgns)
  0 supply     : (stack : List UOpId) -> Fresh st0.nextNode (allocated st0 stack) ->
                 Fresh st1.nextNode (allocated st1 (push stack))

StepPost : Phase -> BuildState -> BuildState -> Type
StepPost ph from to = Progress ph from to (\xs => xs)

Reserved : Phase -> BuildState -> (List BlockArg, a, BuildState) -> Type
Reserved ph from (ps, _, to) = Progress ph from to (\stack => pending ps stack)

0 givenArgs : {0 env : a} -> {0 v : (List BlockArg, a, BuildState)} ->
              v = (ps, env, to) -> Reserved ph from v -> Progress ph from to (\stack => pending ps stack)
givenArgs Refl got = got

0 stepRefl : (st : BuildState) -> BuildInv ph st -> StepPost ph st st
stepRefl st inv = MkStepPost inv (reflexive {x = st.nextRgn}) [] Refl [] [] NDNil (\_ => id)

0 stepComp : {0 f, g : List UOpId -> List UOpId} -> {st0, st1, st2 : BuildState} ->
             Progress ph st0 st1 f -> Progress ph st1 st2 g -> Progress ph st0 st2 (\xs => g (f xs))
stepComp s1 s2 =
  MkStepPost
    s2.inv1
    (transitive s1.rgnMono s2.rgnMono)
    (s2.addedRgns ++ s1.addedRgns)
    (rewrite s2.rgnsSplit in rewrite s1.rgnsSplit in appendAssociative s2.addedRgns s1.addedRgns st0.rgnsRev)
    (allAppend (allWeaken (\_, p => transitive s1.rgnMono p) s2.addedGe) s1.addedGe)
    (allAppend s2.addedLt (allWeaken (\_, p => transitive p s2.rgnMono) s1.addedLt))
    (noDupBoundAppend st1.nextRgn s2.addedNoDup s2.addedGe s1.addedNoDup s1.addedLt)
    (\stack, old => s2.supply (f stack) (s1.supply stack old))

0 stepAllocNode : (t : Ty) -> (r : RegionId) ->
                  (ss : List UOpId) -> (ins : Instruction) ->
                  {auto 0 arity : Fits ins ss} -> (st : BuildState) ->
                  allowedInPhase ph (instructionOp ins) = True ->
                  BuildInv ph st ->
                  StepPost ph st (Builtin.snd (allocNode t r ss ins {arity} st))
stepAllocNode t r ss ins {arity} st pOk inv =
  let (_, eqNN, eqNR, eqNS, eqRS, _) = allocNodeEq t r ss ins {arity} st
  in MkStepPost
       (MkBuildInv (rewrite eqNS in pOk :: inv.nodesOk)
                   (rewrite eqRS in inv.rgnNoDup)
                   (rewrite eqRS in rewrite eqNR in inv.rgnLt))
       (rewrite eqNR in reflexive)
       []
       (rewrite eqRS in Refl)
       [] [] NDNil
       (\stack => rewrite eqNN in rewrite eqNS in rewrite eqRS in
                  supplyNode st.nextNode st.nodesRev st.rgnsRev (allocatedNode st.nextNode t r ss ins {arity}) Refl stack)

0 stepAllocWith : {ph : Phase} -> (t : Ty) -> (r : RegionId) -> (ss : List UOpId) ->
                  (ins : Instruction) -> {auto 0 arity : Fits ins ss} ->
                  (st : BuildState) -> (u : UOpId) -> (st1 : BuildState) ->
                  (0 eq : allocNode t r ss ins {arity} st = (u, st1)) ->
                  allowedInPhase ph (instructionOp ins) = True ->
                  BuildInv ph st -> StepPost ph st st1
stepAllocWith t r ss ins {arity} st _ _ eq legal inv =
  rewrite sym (pairSnd eq) in stepAllocNode t r ss ins {arity} st legal inv

0 stepScheduled : {ph : Phase} -> {st : BuildState} ->
                  (p : (UOpId, BuildState)) -> StepPost ph st (Builtin.snd p) ->
                  StepPost ph st (Builtin.snd (Builtin.snd (scheduledResult p)))
stepScheduled (_, _) s = s

-- Hash-consing either finds an existing ID or emits a fresh recipe.
0 recipeInfo : (ph : Phase) -> (u : UOpId) -> (r : RegionId) -> (k : PureKey) ->
               ((recipeNode u r k).nodeId = u, allowedInPhase ph (recipeNode u r k).op = True)
recipeInfo ph _ _ (PKConst _) = (Refl, allPhasesAllowed ph OpConst Refl Refl)
recipeInfo ph _ _ (PKAlu _ _ _) = (Refl, allPhasesAllowed ph OpAlu Refl Refl)
recipeInfo ph _ _ (PKCast _ _ _) = (Refl, allPhasesAllowed ph OpCast Refl Refl)
recipeInfo ph _ _ (PKWhere _ _ _ _) = (Refl, allPhasesAllowed ph OpWhere Refl Refl)

0 stepEmitConsed : {ph : Phase} -> (r : RegionId) -> (k : PureKey) ->
                   (st : BuildState) -> BuildInv ph st -> StepPost ph st (recipeState r k st)
stepEmitConsed r k st inv =
  let (fresh, legal) = recipeInfo ph st.nextNode r k
  in onRecipeState r k st (StepPost ph st)
       (stepRefl st inv)
       (\st1, eqNN, eqNR, eqNS, eqRS, _ =>
         MkStepPost
           (MkBuildInv (rewrite eqNS in legal :: inv.nodesOk)
                       (rewrite eqRS in inv.rgnNoDup)
                       (rewrite eqRS in rewrite eqNR in inv.rgnLt))
           (rewrite eqNR in reflexive)
           []
           (rewrite eqRS in Refl)
           [] [] NDNil
           (\stack => rewrite eqNN in rewrite eqNS in rewrite eqRS in
                      supplyNode st.nextNode st.nodesRev st.rgnsRev (recipeNode st.nextNode r k) fresh stack))

0 stepLowerBinding : {ph : Phase} -> (r : RegionId) -> (env : Env ctx UOpId) ->
                     (e : Binding tenv ctx gctx t) -> (st : BuildState) -> BuildInv ph st ->
                     StepPost ph st (snd (snd (lowerBinding r env e st)))
stepLowerBinding r _ (EConst c) st inv = stepEmitConsed r (PKConst c) st inv
stepLowerBinding r env (EAluUnary op v res {tyOk}) st inv =
  stepEmitConsed r (PKAlu op res [lookupVar env v] {size = typedArity (ATUnary tyOk)}) st inv
stepLowerBinding r env (EAluBin op a b res {tyOk}) st inv =
  stepEmitConsed r (PKAlu op res [lookupVar env a, lookupVar env b] {size = typedArity (ATBin tyOk)}) st inv
stepLowerBinding r env (EAluDiv op res a b {tyOk}) st inv =
  stepEmitConsed r (PKAlu op res [lookupVar env a, lookupVar env b] {size = typedArity (ATDiv tyOk)}) st inv
stepLowerBinding r env (EAluTernary op a b c res {tyOk}) st inv =
  stepEmitConsed r (PKAlu op res [lookupVar env a, lookupVar env b, lookupVar env c] {size = typedArity (ATTernary tyOk)}) st inv
stepLowerBinding r env (ECast {a} op v res) st inv with (decideBool (scalarCast op res))
  _ | IsTrue scalar = stepEmitConsed r (PKCast op res (lookupVar env v) {scalar}) st inv
  _ | IsFalse _ = stepScheduled (allocNode res r [lookupVar env v] (InstCast op) st)
                    (stepAllocNode res r [lookupVar env v] (InstCast op) st (allPhasesAllowed ph OpCast Refl Refl) inv)
stepLowerBinding r env (EWhere a c x y) st inv with (decideBool (isManagedTy a))
  _ | IsTrue _ = stepScheduled (allocNode a r [lookupVar env c, lookupVar env x, lookupVar env y] InstWhere st)
                   (stepAllocNode a r [lookupVar env c, lookupVar env x, lookupVar env y] InstWhere st (allPhasesAllowed ph OpWhere Refl Refl) inv)
  _ | IsFalse managed = stepEmitConsed r (PKWhere a (lookupVar env c) (lookupVar env x) (lookupVar env y) {scalar = managed}) st inv
stepLowerBinding r env (EFieldVal sid cid i t v) st inv =
  stepScheduled (allocNode t r [lookupVar env v] (InstField sid cid i) st)
    (stepAllocNode t r [lookupVar env v] (InstField sid cid i) st (allPhasesAllowed ph OpField Refl Refl) inv)
stepLowerBinding r env (ETag v) st inv =
  stepScheduled (allocNode (TInt W32 Unsigned) r [lookupVar env v] InstTag st)
    (stepAllocNode (TInt W32 Unsigned) r [lookupVar env v] InstTag st (allPhasesAllowed ph OpTag Refl Refl) inv)
stepLowerBinding r env (EArrayIndex a arr ix) st inv =
  stepScheduled (allocNode a r (lookupVar env arr :: lookupVectVars env ix) InstArrayIndex st)
    (stepAllocNode a r (lookupVar env arr :: lookupVectVars env ix) InstArrayIndex st (allPhasesAllowed ph OpArrayIndex Refl Refl) inv)
stepLowerBinding r env (EArrayView a arr k off sizes strides) st inv =
  stepScheduled (allocNode (TArray k a) r (lookupVar env arr :: lookupVar env off ::
    (lookupVectVars env sizes ++ lookupVectVars env strides)) (InstArrayView k)
    {arity = cong S (cong S (viewCount env sizes strides))} st)
    (stepAllocNode (TArray k a) r (lookupVar env arr :: lookupVar env off ::
      (lookupVectVars env sizes ++ lookupVectVars env strides)) (InstArrayView k)
      {arity = cong S (cong S (viewCount env sizes strides))} st
      (allPhasesAllowed ph OpArrayView Refl Refl) inv)

-- A block argument consumes a fresh value ID without emitting an instruction.
0 stepArg : (st : BuildState) -> BuildInv ph st ->
            Progress ph st (bumpNextNode st) (st.nextNode ::)
stepArg st inv =
  let (eqNN, eqNR, eqNS, eqRS, _) = bumpNextNodeEq st
  in MkStepPost
       (MkBuildInv (rewrite eqNS in inv.nodesOk)
                   (rewrite eqRS in inv.rgnNoDup)
                   (rewrite eqRS in rewrite eqNR in inv.rgnLt))
       (rewrite eqNR in reflexive)
       []
       (rewrite eqRS in Refl)
       [] [] NDNil
       (\stack => rewrite eqNN in rewrite eqNS in rewrite eqRS in
                  insertFresh {ys = stack} (map (.nodeId) (reverse st.nodesRev) ++ argumentIds (reverse st.rgnsRev)))

0 stepAllocParamsEnv : (ps : List (Ty, OwnershipMode)) -> (st : BuildState) ->
                       BuildInv ph st -> Reserved ph st (allocParamsEnv ps st)
stepAllocParamsEnv [] st inv = stepRefl st inv
stepAllocParamsEnv ((t, m) :: ps) st inv with (allocParamsEnv ps (bumpNextNode st)) proof eq
  _ | (args, env, done) =
    let slot = stepArg st inv
        rest : Progress ph (bumpNextNode st) done (\stack => pending args stack)
        rest = givenArgs {env} eq (stepAllocParamsEnv ps (bumpNextNode st) slot.inv1)
    in stepComp slot rest

0 stepAllocUniform : (m : OwnershipMode) -> (ts : List Ty) -> (st : BuildState) ->
                     BuildInv ph st -> Reserved ph st (allocUniform m ts st)
stepAllocUniform _ [] st inv = stepRefl st inv
stepAllocUniform m (_ :: ts) st inv with (allocUniform m ts (bumpNextNode st)) proof eq
  _ | (args, env, done) =
    let slot = stepArg st inv
        rest : Progress ph (bumpNextNode st) done (\stack => pending args stack)
        rest = givenArgs {env} eq (stepAllocUniform m ts (bumpNextNode st) slot.inv1)
    in stepComp slot rest

0 stepEnterRgnWith : (sc' : ScopedTable) -> (st : BuildState) -> BuildInv ph st ->
                     BuildInv ph (enterRegionWithScopes sc' st)
stepEnterRgnWith sc' st inv =
  let (_, eqNR, eqNS, eqRS, _) = enterRegionWithEq sc' st
  in MkBuildInv
       (rewrite eqNS in inv.nodesOk)
       (rewrite eqRS in inv.rgnNoDup)
       (rewrite eqRS in rewrite eqNR in allWeaken (\_, p => lteSuccRight p) inv.rgnLt)

0 stepEnterRgn : (st : BuildState) -> BuildInv ph st -> BuildInv ph (enterRegionState st)
stepEnterRgn st inv = stepEnterRgnWith (pushScope st.scopes) st inv

0 stepEnterIsolatedRgn : (st : BuildState) -> BuildInv ph st -> BuildInv ph (enterIsolatedRegionState st)
stepEnterIsolatedRgn st inv = stepEnterRgnWith emptyScopes st inv

||| Single reusable region-wrapping step lemma covering `SLoop`, `SLambda`,
||| `SMemoDelay`, `SArrayBuild`, `SArrayUpdate`, `buildSubRegionSpecs`, and
||| `lowerToArena`'s root region with arbitrary entry/exit `ScopedTable`s.
0 stepWrapRegionWith : (scIn, scOut : ScopedTable) ->
                       (st : BuildState) -> (inv : BuildInv ph st) ->
                       (st2 : BuildState) ->
                       (pIds : List BlockArg) -> Progress ph (enterRegionWithScopes scIn st) st2 (\stack => pending pIds stack) ->
                       (par : Maybe RegionId) -> (knd : RegionKind) ->
                       (bStmts : List SpineItem) -> (bTerm : UOpId) ->
                       StepPost ph st (finishRegionWithScopes scOut (regionFromSpine st.nextRgn par knd pIds bStmts bTerm) st2)
stepWrapRegionWith scIn scOut st inv st2 pIds bodyStep par knd bStmts bTerm with (splitSpine bStmts)
  _ | (ds, stmts) =
    let (inNN, inNR, inNS, inRS, _) = enterRegionWithEq scIn st
        (outNN, outNR, outNS, outRS, _) = finishRegionWithEq scOut (MkRegionNode st.nextRgn par knd pIds ds stmts bTerm) st2
        addedGe' : All (\rn => LTE (S st.nextRgn) rn.rgnId) bodyStep.addedRgns
        addedGe' = rewrite sym inNR in bodyStep.addedGe
        rgnMono' : LTE (S st.nextRgn) st2.nextRgn
        rgnMono' = rewrite sym inNR in bodyStep.rgnMono
        rgnsSplit' : st2.rgnsRev = bodyStep.addedRgns ++ st.rgnsRev
        rgnsSplit' = rewrite sym inRS in bodyStep.rgnsSplit
        niAdded : NotInNat st.nextRgn (map (.rgnId) bodyStep.addedRgns)
        niAdded = notInFromGtMap st.nextRgn addedGe'
        niOld : NotInNat st.nextRgn (map (.rgnId) st.rgnsRev)
        niOld = notInFromLtMap st.nextRgn inv.rgnLt
        niAll : NotInNat st.nextRgn (map (.rgnId) st2.rgnsRev)
        niAll = rewrite rgnsSplit' in
                rewrite Data.List.mapAppend (.rgnId) bodyStep.addedRgns st.rgnsRev in
                notInAppend niAdded niOld
        newInv : BuildInv ph (finishRegionWithScopes scOut (MkRegionNode st.nextRgn par knd pIds ds stmts bTerm) st2)
        newInv = MkBuildInv
                   (rewrite outNS in bodyStep.inv1.nodesOk)
                   (rewrite outRS in NDCons niAll bodyStep.inv1.rgnNoDup)
                   (rewrite outRS in rewrite outNR in rgnMono' :: bodyStep.inv1.rgnLt)
        newAddedGe : All (\rn => LTE st.nextRgn rn.rgnId) (MkRegionNode st.nextRgn par knd pIds ds stmts bTerm :: bodyStep.addedRgns)
        newAddedGe = reflexive {x = st.nextRgn} :: allWeaken (\_, p => lteSuccLeft p) addedGe'
        newAddedLt : All (\rn => LTE (S rn.rgnId) (finishRegionWithScopes scOut (MkRegionNode st.nextRgn par knd pIds ds stmts bTerm) st2).nextRgn) (MkRegionNode st.nextRgn par knd pIds ds stmts bTerm :: bodyStep.addedRgns)
        newAddedLt = rewrite outNR in rgnMono' :: bodyStep.addedLt
        newAddedND : NoDupNat (map (.rgnId) (MkRegionNode st.nextRgn par knd pIds ds stmts bTerm :: bodyStep.addedRgns))
        newAddedND = NDCons niAdded bodyStep.addedNoDup
    in MkStepPost
         newInv
         (rewrite outNR in lteSuccLeft rgnMono')
         (MkRegionNode st.nextRgn par knd pIds ds stmts bTerm :: bodyStep.addedRgns)
         (rewrite outRS in cong (MkRegionNode st.nextRgn par knd pIds ds stmts bTerm ::) rgnsSplit')
         newAddedGe
         newAddedLt
         newAddedND
         (\stack, fresh0 =>
           rewrite outNN in rewrite outNS in rewrite outRS in
           rewrite closeArgs st2.nodesRev st2.rgnsRev (MkRegionNode st.nextRgn par knd pIds ds stmts bTerm) stack in
           bodyStep.supply stack (rewrite inNN in rewrite inNS in rewrite inRS in fresh0))

0 stepWrapRegion : (st : BuildState) -> (inv : BuildInv ph st) ->
                   (st2 : BuildState) ->
                   (pIds : List BlockArg) -> Progress ph (enterRegionState st) st2 (\stack => pending pIds stack) ->
                   (par : Maybe RegionId) -> (knd : RegionKind) ->
                   (bStmts : List SpineItem) -> (bTerm : UOpId) ->
                   StepPost ph st (finishRegionState (regionFromSpine st.nextRgn par knd pIds bStmts bTerm) st2)
stepWrapRegion st inv st2 pIds bodyStep =
  stepWrapRegionWith (pushScope st.scopes) (popScope st2.scopes) st inv st2 pIds bodyStep

mutual
  0 stepLowerRegion : {ph : Phase} ->
                      (r : RegionId) -> (jEnv : Env joins RegionId) -> (lEnv : Env loops RegionId) ->
                      (vEnv : Env ctx UOpId) -> (stmtsRev : List SpineItem) ->
                      (body : Region tenv sigs cenv ph joins loops ctx gctx retT) ->
                      (st : BuildState) -> BuildInv ph st ->
                      StepPost ph st (Builtin.snd (Builtin.snd (lowerRegionBody r jEnv lEnv vEnv stmtsRev body st)))

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SLet e k) st inv with (lowerBinding r vEnv e st) proof eq
    _ | (u, True, st1) =
      let 0 s : StepPost ph st st1 = rewrite sym (tripleTrd eq) in stepLowerBinding r vEnv e st inv
      in stepComp s (stepLowerRegion r jEnv lEnv (ECons u vEnv)
                       (Execute u :: stmtsRev) k st1 s.inv1)
    _ | (u, False, st1) =
      let 0 s : StepPost ph st st1 = rewrite sym (tripleTrd eq) in stepLowerBinding r vEnv e st inv
      in stepComp s (stepLowerRegion r jEnv lEnv (ECons u vEnv)
                       stmtsRev k st1 s.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SGuard g cause loc t ts v extras body {ok}) st inv
      with (allocNode t r (lookupVar vEnv v :: lookupAllVars vEnv extras) (InstGuard g cause loc) {arity = guardOperands vEnv extras ok} st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith t r (lookupVar vEnv v :: lookupAllVars vEnv extras) (InstGuard g cause loc)
                  {arity = guardOperands vEnv extras ok} st u st1 eq (allPhasesAllowed ph OpGuard Refl Refl) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) body st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SJoin ps jBody cont) st inv
      with (buildSubRegionSpecs (Just r) RgnJoin jEnv lEnv vEnv ps jBody st) proof eq
    _ | (jr, st1) =
      let 0 s : StepPost ph st st1 = rewrite sym (pairSnd eq) in stepBuildSubRegionSpecs (Just r) RgnJoin jEnv lEnv vEnv ps jBody st inv
      in stepComp s (stepLowerRegion r (ECons jr jEnv) lEnv vEnv (Declare jr :: stmtsRev) cont st1 s.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SLoop lParams inits body) st inv
      with (allocParamsEnv lParams (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn jEnv (ECons st.nextRgn lEnv) (appendEnv pEnv vEnv) [] body st1) proof eq2
      _ | (stmts, term, st2)
          with (allocNode TUnit r (lookupAllVars vEnv inits) (InstJump st.nextRgn)
                  (finishRegionRestoreScopes st.scopes (regionFromSpine st.nextRgn (Just r) RgnLoop pIds stmts term) st2)) proof eq3
        _ | (termId, st5) =
          let 0 a : Progress ph (enterRegionState st) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                  stepAllocParamsEnv lParams (enterRegionState st) (stepEnterRgn st inv)
              0 b : StepPost ph st1 st2 = rewrite sym (tripleTrd eq2) in
                  stepLowerRegion st.nextRgn jEnv (ECons st.nextRgn lEnv) (appendEnv pEnv vEnv) [] body st1 a.inv1
              0 w = stepWrapRegionWith (pushScope st.scopes) st.scopes st inv st2 pIds (stepComp a b)
                    (Just r) RgnLoop stmts term
              0 p = stepAllocWith TUnit r (lookupAllVars vEnv inits) (InstJump st.nextRgn) _ termId st5 eq3
                    (allPhasesAllowed ph OpJump Refl Refl) w.inv1
          in stepComp w p

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SCall {sig} _ args k) st inv
      with (allocNode sig.retTy r (lookupAllVars vEnv args) (InstCall sig.fnName) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith sig.retTy r (lookupAllVars vEnv args) (InstCall sig.fnName) st u st1 eq
                  (allPhasesAllowed ph OpCall Refl Refl) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SExtCall sym args k) st inv
      with (allocNode (builtinExtSym sym).ret r (lookupAllVars vEnv args) (InstExtCall (BuiltinCall sym)) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith (builtinExtSym sym).ret r (lookupAllVars vEnv args) (InstExtCall (BuiltinCall sym)) st u st1 eq
                  (allPhasesAllowed ph OpExtCall Refl Refl) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SCon sid cid _ finits k) st inv
      with (allocNode (TSum sid) r (lookupFieldInits vEnv finits) (InstCon sid cid (formation (holeMaskOf finits))) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith (TSum sid) r (lookupFieldInits vEnv finits) (InstCon sid cid (formation (holeMaskOf finits))) st u st1 eq
                  (allPhasesAllowed ph OpCon Refl Refl) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleRoot hty k {ok}) st inv
      with (allocNode (THolePtr hty) r [] (InstHole HoleRoot) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith (THolePtr hty) r [] (InstHole HoleRoot) st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpHole) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleField _ _ fidx hty cell k {phaseOK}) st inv
      with (allocNode (THolePtr hty) r [lookupVar vEnv cell] (InstHole (HoleField fidx)) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith (THolePtr hty) r [lookupVar vEnv cell] (InstHole (HoleField fidx)) st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpHole) phaseOK) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleFill hp val k {ok}) st inv
      with (allocNode TUnit r [lookupVar vEnv hp, lookupVar vEnv val] (InstHole HoleFill) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith TUnit r [lookupVar vEnv hp, lookupVar vEnv val] (InstHole HoleFill) st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpHole) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleTake a hp k {ok}) st inv
      with (allocNode a r [lookupVar vEnv hp] (InstHole HoleTake) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith a r [lookupVar vEnv hp] (InstHole HoleTake) st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpHole) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SLambda cid capTys argPs _ caps body k {ok}) st inv
      with (allocParamsEnv (argPs ++ map (\t => (t, Owned)) capTys) (enterIsolatedRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn ENil ENil pEnv [] body st1) proof eq2
      _ | (stmts, term, st2)
          with (allocNode (TClosure cid) r (lookupAllVars vEnv caps) (InstLambda cid st.nextRgn)
                  (finishRegionRestoreScopes st.scopes (regionFromSpine st.nextRgn (Just r) RgnLambda pIds stmts term) st2)) proof eq3
        _ | (u, st4) =
          let 0 a : Progress ph (enterIsolatedRegionState st) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                  stepAllocParamsEnv (argPs ++ map (\t => (t, Owned)) capTys) (enterIsolatedRegionState st) (stepEnterIsolatedRgn st inv)
              0 b : StepPost ph st1 st2 = rewrite sym (tripleTrd eq2) in
                  stepLowerRegion st.nextRgn ENil ENil pEnv [] body st1 a.inv1
              0 w = stepWrapRegionWith emptyScopes st.scopes st inv st2 pIds (stepComp a b)
                    (Just r) RgnLambda stmts term
              0 p = stepAllocWith (TClosure cid) r (lookupAllVars vEnv caps) (InstLambda cid st.nextRgn) _ u st4 eq3
                    (boolEqRestore (allowedInPhase ph OpLambda) ok) w.inv1
          in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st4 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SApply clos _ resTy args k {ok}) st inv
      with (allocNode resTy r (lookupVar vEnv clos :: lookupAllVars vEnv args) InstApply st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith resTy r (lookupVar vEnv clos :: lookupAllVars vEnv args) InstApply st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpApply) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SMemoDelay resTy isCaf capTys caps body k {ok}) st inv
      with (allocUniform Owned capTys (enterIsolatedRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn ENil ENil pEnv [] body st1) proof eq2
      _ | (stmts, term, st2)
          with (allocNode (TMemo resTy) r (lookupAllVars vEnv caps) (InstMemoDelay isCaf st.nextRgn)
                  (finishRegionRestoreScopes st.scopes (regionFromSpine st.nextRgn (Just r) RgnMemo pIds stmts term) st2)) proof eq3
        _ | (u, st4) =
          let 0 a : Progress ph (enterIsolatedRegionState st) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                  stepAllocUniform Owned capTys (enterIsolatedRegionState st) (stepEnterIsolatedRgn st inv)
              0 b : StepPost ph st1 st2 = rewrite sym (tripleTrd eq2) in
                  stepLowerRegion st.nextRgn ENil ENil pEnv [] body st1 a.inv1
              0 w = stepWrapRegionWith emptyScopes st.scopes st inv st2 pIds (stepComp a b)
                    (Just r) RgnMemo stmts term
              0 p = stepAllocWith (TMemo resTy) r (lookupAllVars vEnv caps) (InstMemoDelay isCaf st.nextRgn) _ u st4 eq3
                    (boolEqRestore (allowedInPhase ph OpMemoDelay) ok) w.inv1
          in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st4 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SMemoForce loc a thunk k {ok}) st inv
      with (allocNode a r [lookupVar vEnv thunk] (InstMemoForce loc) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith a r [lookupVar vEnv thunk] (InstMemoForce loc) st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpMemoForce) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SArrayBuild {rank} result exts body k) st inv
      with (allocUniform Borrow (repeatTy rank (TInt W64 Signed)) (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn ENil ENil (appendEnv pEnv vEnv) [] body st1) proof eq2
      _ | (stmts, term, st2)
          with (allocNode result r (lookupVectVars vEnv exts) (InstArrayBuild rank st.nextRgn) {arity = extentCount vEnv exts}
                  (finishRegionRestoreScopes st.scopes (regionFromSpine st.nextRgn (Just r) RgnArrayBody pIds stmts term) st2)) proof eq3
        _ | (u, st4) =
          let 0 a : Progress ph (enterRegionState st) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                  stepAllocUniform Borrow (repeatTy rank (TInt W64 Signed)) (enterRegionState st) (stepEnterRgn st inv)
              0 b : StepPost ph st1 st2 = rewrite sym (tripleTrd eq2) in
                  stepLowerRegion st.nextRgn ENil ENil (appendEnv pEnv vEnv) [] body st1 a.inv1
              0 w = stepWrapRegionWith (pushScope st.scopes) st.scopes st inv st2 pIds (stepComp a b)
                    (Just r) RgnArrayBody stmts term
              0 p = stepAllocWith result r (lookupVectVars vEnv exts) (InstArrayBuild rank st.nextRgn)
                    {arity = extentCount vEnv exts} _ u st4 eq3 (allPhasesAllowed ph OpArrayBuild Refl Refl) w.inv1
          in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st4 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SRange axis ext body k) st inv
      with (buildSubRegionSpecs (Just r) RgnRangeBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st) proof eq
    _ | (bR, st1)
        with (allocNode TUnit r [lookupVar vEnv ext] (InstRange axis bR) st1) proof eq2
      _ | (u, st2) =
        let 0 w : StepPost ph st st1 = rewrite sym (pairSnd eq) in
                stepBuildSubRegionSpecs (Just r) RgnRangeBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st inv
            0 p = stepAllocWith TUnit r [lookupVar vEnv ext] (InstRange axis bR) st1 u st2 eq2
                  (allPhasesAllowed ph OpRange Refl Refl) w.inv1
        in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k st2 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SReduce step arithmetic ext initV body k) st inv
      with (buildSubRegionSpecs (Just r) RgnReduceBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st) proof eq
    _ | (bR, st1)
        with (allocNode step.stateTy r [lookupVar vEnv ext, lookupVar vEnv initV] (InstReduce step arithmetic bR) st1) proof eq2
      _ | (u, st2) =
        let 0 w : StepPost ph st st1 = rewrite sym (pairSnd eq) in
                stepBuildSubRegionSpecs (Just r) RgnReduceBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st inv
            0 p = stepAllocWith step.stateTy r [lookupVar vEnv ext, lookupVar vEnv initV] (InstReduce step arithmetic bR) st1 u st2 eq2
                  (allPhasesAllowed ph OpReduce Refl Refl) w.inv1
        in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st2 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SBarrier sc k) st inv
      with (allocNode TUnit r [] (InstBarrier sc) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith TUnit r [] (InstBarrier sc) st u st1 eq
                  (allPhasesAllowed ph OpBarrier Refl Refl) inv
      in stepComp p (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SAlloc kind cnt resTy k {valid}) st inv
      with (allocNode resTy r (lookupAllVars vEnv cnt) (InstAlloc kind) {arity = allocOperands vEnv cnt valid} st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith resTy r (lookupAllVars vEnv cnt) (InstAlloc kind) {arity = allocOperands vEnv cnt valid} st u st1 eq
                  (allPhasesAllowed ph OpAlloc Refl Refl) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SLoad elemTy args k) st inv
      with (allocNode elemTy r (lookupAllVars vEnv args) InstLoad st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith elemTy r (lookupAllVars vEnv args) InstLoad st u st1 eq
                  (allPhasesAllowed ph OpLoad Refl Refl) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SStore args k) st inv
      with (allocNode TUnit r (lookupAllVars vEnv args) InstStore st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith TUnit r (lookupAllVars vEnv args) InstStore st u st1 eq
                  (allPhasesAllowed ph OpStore Refl Refl) inv
      in stepComp p (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SExchange sc ch a args k) st inv
      with (allocNode a r (lookupAllVars vEnv args) (InstExchange sc ch) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith a r (lookupAllVars vEnv args) (InstExchange sc ch) st u st1 eq
                  (allPhasesAllowed ph OpExchange Refl Refl) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SArrayUpdate elemTy buf idx upd k) st inv
      with (lowerRegionBody st.nextRgn ENil ENil (ECons (enterIsolatedRegionState st).nextNode ENil) [] upd (bumpNextNode (enterIsolatedRegionState st))) proof eq2
    _ | (stmts, term, st2)
        with (allocNode TUnit r [lookupVar vEnv buf, lookupVar vEnv idx] (InstArrayUpdate st.nextRgn)
                (finishRegionRestoreScopes st.scopes (regionFromSpine st.nextRgn (Just r) RgnUpdateBody [MkBlockArg (enterIsolatedRegionState st).nextNode elemTy Owned] stmts term) st2)) proof eq3
      _ | (u, st4) =
        let 0 a = stepAllocUniform Owned [elemTy] (enterIsolatedRegionState st) (stepEnterIsolatedRgn st inv)
            0 b : StepPost ph (bumpNextNode (enterIsolatedRegionState st)) st2 = rewrite sym (tripleTrd eq2) in
                stepLowerRegion st.nextRgn ENil ENil (ECons (enterIsolatedRegionState st).nextNode ENil) [] upd (bumpNextNode (enterIsolatedRegionState st)) a.inv1
            0 w = stepWrapRegionWith emptyScopes st.scopes st inv st2 [MkBlockArg (enterIsolatedRegionState st).nextNode elemTy Owned] (stepComp a b)
                  (Just r) RgnUpdateBody stmts term
            0 p = stepAllocWith TUnit r [lookupVar vEnv buf, lookupVar vEnv idx] (InstArrayUpdate st.nextRgn) _ u st4 eq3
                  (allPhasesAllowed ph OpArrayUpdate Refl Refl) w.inv1
        in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k st4 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SShuffle mode valTy vv vl k) st inv
      with (allocNode valTy r [lookupVar vEnv vv, lookupVar vEnv vl] (InstShuffle mode) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith valTy r [lookupVar vEnv vv, lookupVar vEnv vl] (InstShuffle mode) st u st1 eq
                  (allPhasesAllowed ph OpShuffle Refl Refl) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SDup v k {ok}) st inv
      with (allocNode TUnit r [lookupVar vEnv v] InstDup st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith TUnit r [lookupVar vEnv v] InstDup st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpDup) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SDrop dk v k {ok}) st inv
      with (allocNode TUnit r [lookupVar vEnv v] (InstDrop dk) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith TUnit r [lookupVar vEnv v] (InstDrop dk) st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpDrop) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SIsUnique v k {ok}) st inv
      with (allocNode TBool r [lookupVar vEnv v] InstIsUnique st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith TBool r [lookupVar vEnv v] InstIsUnique st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpIsUnique) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SReset cell k {ok}) st inv
      with (allocNode TReuseTok r [lookupVar vEnv cell] (InstReset ReleaseFields) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith TReuseTok r [lookupVar vEnv cell] (InstReset ReleaseFields) st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpReset) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SReuse tok sid cid _ fields k {ok}) st inv
      with (allocNode (TSum sid) r (lookupVar vEnv tok :: lookupReuseInits vEnv fields)
              (InstReuse sid cid (TryReuse (reuseMaskOf fields))) st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith (TSum sid) r (lookupVar vEnv tok :: lookupReuseInits vEnv fields)
                  (InstReuse sid cid (TryReuse (reuseMaskOf fields))) st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpReuse) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SFrameOp fk bytesOrOff resTy args k {ok} {valid}) st inv
      with (allocNode resTy r (lookupAllVars vEnv args) (InstFrameOp fk bytesOrOff) {arity = frameOperands vEnv args valid} st) proof eq
    _ | (u, st1) =
      let 0 p = stepAllocWith resTy r (lookupAllVars vEnv args) (InstFrameOp fk bytesOrOff) {arity = frameOperands vEnv args valid} st u st1 eq
                  (boolEqRestore (allowedInPhase ph OpFrameOp) ok) inv
      in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1 p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TReturn v) st inv
      with (allocNode TUnit r [lookupVar vEnv v] InstReturn st) proof eq
    _ | (u, st1) = stepAllocWith TUnit r [lookupVar vEnv v] InstReturn st u st1 eq (allPhasesAllowed ph OpReturn Refl Refl) inv

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TJumpJoin jv args) st inv
      with (allocNode TUnit r (lookupAllVars vEnv args) (InstJump (lookupJoin jEnv jv)) st) proof eq
    _ | (u, st1) = stepAllocWith TUnit r (lookupAllVars vEnv args) (InstJump (lookupJoin jEnv jv)) st u st1 eq (allPhasesAllowed ph OpJump Refl Refl) inv

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TJumpLoop lv args) st inv
      with (allocNode TUnit r (lookupAllVars vEnv args) (InstJump (lookupLoop lEnv lv)) st) proof eq
    _ | (u, st1) = stepAllocWith TUnit r (lookupAllVars vEnv args) (InstJump (lookupLoop lEnv lv)) st u st1 eq (allPhasesAllowed ph OpJump Refl Refl) inv

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TSwitch scrut arms defArm) st inv
      with (lowerArms r jEnv lEnv vEnv arms st) proof eq1
    _ | (armPairs, st1)
        with (buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] defArm st1) proof eq2
      _ | (defRgn, st2)
          with (allocNode TUnit r [lookupVar vEnv scrut] (InstSwitch armPairs defRgn) st2) proof eq3
        _ | (u, st3) =
          let 0 a : StepPost ph st st1 = rewrite sym (pairSnd eq1) in stepLowerArms r jEnv lEnv vEnv arms st inv
              0 b : StepPost ph st1 st2 = rewrite sym (pairSnd eq2) in
                  stepBuildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] defArm st1 a.inv1
              0 w = stepComp a b
              0 p = stepAllocWith TUnit r [lookupVar vEnv scrut] (InstSwitch armPairs defRgn) st2 u st3 eq3
                    (allPhasesAllowed ph OpSwitch Refl Refl) w.inv1
          in stepComp w p

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TTailCall {sig} _ args) st inv
      with (allocNode TUnit r (lookupAllVars vEnv args) (InstTailCall sig.fnName) st) proof eq
    _ | (u, st1) = stepAllocWith TUnit r (lookupAllVars vEnv args) (InstTailCall sig.fnName) st u st1 eq (allPhasesAllowed ph OpTailCall Refl Refl) inv

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TCrash cause loc args) st inv
      with (allocNode TUnit r (lookupAllVars vEnv args) (InstCrash cause loc) st) proof eq
    _ | (u, st1) = stepAllocWith TUnit r (lookupAllVars vEnv args) (InstCrash cause loc) st u st1 eq (allPhasesAllowed ph OpCrash Refl Refl) inv

  0 stepLowerArms : {ph : Phase} ->
                    (r : RegionId) -> (jEnv : Env joins RegionId) -> (lEnv : Env loops RegionId) ->
                    (vEnv : Env ctx UOpId) ->
                    (arms : List (Integer, Region tenv sigs cenv ph joins loops ctx gctx retT)) ->
                    (st : BuildState) -> BuildInv ph st ->
                    StepPost ph st (Builtin.snd (lowerArms r jEnv lEnv vEnv arms st))
  stepLowerArms _ _ _ _ [] st inv = stepRefl st inv
  stepLowerArms r jEnv lEnv vEnv ((_, arm) :: rest) st inv
      with (buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] arm st) proof eq1
    _ | (_, st1)
        with (lowerArms r jEnv lEnv vEnv rest st1) proof eq2
      _ | (_, st2) =
        let 0 s1 : StepPost ph st st1 = rewrite sym (pairSnd eq1) in
                 stepBuildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] arm st inv
            0 s2 : StepPost ph st1 st2 = rewrite sym (pairSnd eq2) in
                 stepLowerArms r jEnv lEnv vEnv rest st1 s1.inv1
        in stepComp s1 s2

  0 stepBuildSubRegionSpecs : {ph : Phase} ->
                              (parentRgn : Maybe RegionId) -> (kind : RegionKind) ->
                              (jEnv : Env joins RegionId) -> (lEnv : Env loops RegionId) ->
                              (outerEnv : Env ctx UOpId) ->
                              (pSpecs : List (Ty, OwnershipMode)) ->
                              {0 bodyGctx : FactCtx (map Builtin.fst pSpecs ++ ctx)} ->
                              (body : Region tenv sigs cenv ph joins loops (map Builtin.fst pSpecs ++ ctx) bodyGctx retT) ->
                              (st : BuildState) -> BuildInv ph st ->
                              StepPost ph st (Builtin.snd (buildSubRegionSpecs parentRgn kind jEnv lEnv outerEnv pSpecs body st))
  stepBuildSubRegionSpecs parentRgn kind jEnv lEnv outerEnv pSpecs body st inv
      with (allocParamsEnv pSpecs (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn jEnv lEnv (appendEnv pEnv outerEnv) [] body st1) proof eq2
      _ | (bStmts, bTerm, st2) =
        let 0 s1 : Progress ph (enterRegionState st) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                 stepAllocParamsEnv pSpecs (enterRegionState st) (stepEnterRgn st inv)
            0 s2 : StepPost ph st1 st2 = rewrite sym (tripleTrd eq2) in
                 stepLowerRegion st.nextRgn jEnv lEnv (appendEnv pEnv outerEnv) [] body st1 s1.inv1
        in stepWrapRegionWith (pushScope st.scopes) st.scopes st inv st2 pIds (stepComp s1 s2) parentRgn kind bStmts bTerm

-- Top-level universal lowering theorems

0 skipPos : (y : RegionNode) -> LTE 1 y.rgnId -> (acc : List RegionNode) ->
            lookupRegion 0 acc = Just rNode ->
            lookupRegion 0 (y :: acc) = Just rNode
skipPos (MkRegionNode Z _ _ _ _ _ _) yGe _ _ = absurd yGe
skipPos (MkRegionNode (S _) _ _ _ _ _ _) _ _ prf = prf

0 lookupRegionZeroSkipsPos : (rNode : RegionNode) -> rNode.rgnId = 0 ->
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
||| over any `TypedFn tenv sigs cenv ph` (all proof fields erased at quantity 0).
public export
record LoweredProps (ph : Phase) (fg : FnGraph) where
  constructor MkLoweredProps
  0 allPhaseLegal  : All (\nd => allowedInPhase ph nd.op = True) fg.nodes
  0 uniqueValues   : NoDupNat (definitionIds fg)
  0 uniqueRgnIds   : NoDupNat (map (.rgnId) fg.regions)
  0 rootIsZero     : fg.root = 0
  0 rootWellFormed : (rn : RegionNode **
                       (lookupRegion fg.root fg.regions = Just rn,
                        rn.parent = Nothing,
                        rn.kind = RgnFnBody))

record RootShape (r : RegionNode) where
  constructor MkRootShape
  0 idZero   : r.rgnId = 0
  0 noParent : r.parent = Nothing
  0 isFnBody : r.kind = RgnFnBody

0 rootShape : (ps : List BlockArg) -> (xs : List SpineItem) -> (tm : UOpId) ->
              RootShape (regionFromSpine 0 Nothing RgnFnBody ps xs tm)
rootShape ps xs tm with (splitSpine xs)
  _ | (_, _) = MkRootShape Refl Refl Refl

0 complete : {st : BuildState} -> StepPost ph UOp.Arena.initBuild st ->
             NoDupNat (map (.nodeId) (reverse st.nodesRev) ++ argumentIds (reverse st.rgnsRev))
complete p =
  let result = p.supply [] (Supply [] NDNil)
  in rewrite sym (appendNilRightNeutral (map (.nodeId) (reverse st.nodesRev) ++ argumentIds (reverse st.rgnsRev))) in
     result.distinct

0 noDupMapRev : (rs : List RegionNode) -> NoDupNat (map (.rgnId) rs) ->
                NoDupNat (map (.rgnId) (reverse rs))
noDupMapRev rs nd = rewrite mapReverse (.rgnId) rs in noDupReverse nd

0 rootLookupFinish : (rNode : RegionNode) -> rNode.rgnId = 0 -> (st2 : BuildState) ->
                     All (\rn => LTE 1 rn.rgnId) st2.rgnsRev ->
                     lookupRegion 0 (reverse (finishRegionState rNode st2).rgnsRev) = Just rNode
rootLookupFinish rNode id0 st2 ge1 =
  rewrite finishRegionRgns (popScope st2.scopes) rNode st2 in
  lookupRegionZeroSkipsPos rNode id0 st2.rgnsRev ge1

0 finishLowerSound : {ph : Phase} -> {0 fnName : _} -> {0 retTy : Ty} ->
                     (pIds : List BlockArg) -> (bStmts : List SpineItem) -> (bTerm : UOpId) ->
                     (st2 : BuildState) ->
                     Progress ph (enterRegionState UOp.Arena.initBuild) st2 (\stack => pending pIds stack) ->
                     LoweredProps ph
                       (MkFnGraph fnName retTy 0
                         (reverse (finishRegionState (regionFromSpine 0 Nothing RgnFnBody pIds bStmts bTerm) st2).nodesRev)
                         (reverse (finishRegionState (regionFromSpine 0 Nothing RgnFnBody pIds bStmts bTerm) st2).rgnsRev))
finishLowerSound {ph} {fnName} {retTy} pIds bStmts bTerm st2 bodyStep =
  let 0 sWrap : StepPost ph UOp.Arena.initBuild (finishRegionState (regionFromSpine 0 Nothing RgnFnBody pIds bStmts bTerm) st2) =
        replace {p = \rid => StepPost ph UOp.Arena.initBuild (finishRegionState (regionFromSpine rid Nothing RgnFnBody pIds bStmts bTerm) st2)}
                UOp.Arena.initBuildNextRgn
                (stepWrapRegion UOp.Arena.initBuild (initBuildInv ph) st2 pIds bodyStep Nothing RgnFnBody bStmts bTerm)
      0 inNR  = enterRegionNextRgn (pushScope UOp.Arena.initBuild.scopes) UOp.Arena.initBuild
      0 inRS  = enterRegionRgns (pushScope UOp.Arena.initBuild.scopes) UOp.Arena.initBuild
      0 eq1 : ((enterRegionState UOp.Arena.initBuild).nextRgn = 1) =
        trans inNR (cong S UOp.Arena.initBuildNextRgn)
      0 eqRgns : (st2.rgnsRev = bodyStep.addedRgns) =
        trans bodyStep.rgnsSplit (trans (cong (bodyStep.addedRgns ++) (trans inRS UOp.Arena.initBuildRgns)) (appendNilRightNeutral bodyStep.addedRgns))
      0 geAdded : All (\rn => LTE 1 rn.rgnId) bodyStep.addedRgns =
        replace {p = \n => All (\rn => LTE n rn.rgnId) bodyStep.addedRgns} eq1 bodyStep.addedGe
      0 ge1 : All (\rn => LTE 1 rn.rgnId) st2.rgnsRev =
        replace {p = \rs => All (\rn => LTE 1 rn.rgnId) rs} (sym eqRgns) geAdded
      0 origin = rootShape pIds bStmts bTerm
  in MkLoweredProps
       (allReverse sWrap.inv1.nodesOk)
       (complete sWrap)
       (noDupMapRev (finishRegionState (regionFromSpine 0 Nothing RgnFnBody pIds bStmts bTerm) st2).rgnsRev sWrap.inv1.rgnNoDup)
       Refl
       (regionFromSpine 0 Nothing RgnFnBody pIds bStmts bTerm **
         (rootLookupFinish (regionFromSpine 0 Nothing RgnFnBody pIds bStmts bTerm) origin.idZero st2 ge1, origin.noParent, origin.isFnBody))

public export
0 lowerToArenaSound : {ph : Phase} -> (fn : TypedFn tenv sigs cenv ph) -> LoweredProps ph (lowerToArena fn)
lowerToArenaSound (MkTypedFn fnName params retTy body)
    with (allocParamsEnv params (enterRegionState UOp.Arena.initBuild)) proof eq1
  _ | (pIds, pEnv, st1)
      with (lowerRegionBody 0 ENil ENil pEnv [] body st1) proof eq2
    _ | (bStmts, bTerm, st2) =
        let 0 s1 : Progress ph (enterRegionState UOp.Arena.initBuild) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                 stepAllocParamsEnv params (enterRegionState UOp.Arena.initBuild)
                   (stepEnterRgn UOp.Arena.initBuild (initBuildInv ph))
            0 s2 : StepPost ph st1 st2 = rewrite sym (tripleTrd eq2) in
                 stepLowerRegion 0 ENil ENil pEnv [] body st1 s1.inv1
        in finishLowerSound {fnName} {retTy} pIds bStmts bTerm st2 (stepComp s1 s2)

||| Universal theorem: every node emitted by `lowerToArena` obeys phase discipline.
public export
0 lowerPreservesPhase : {ph : Phase} -> (fn : TypedFn tenv sigs cenv ph) ->
                        All (\nd => allowedInPhase ph nd.op = True) (lowerToArena fn).nodes
lowerPreservesPhase fn = (lowerToArenaSound fn).allPhaseLegal

||| Every node and block argument, across all regions, uses a distinct ID.
public export
0 lowerUniqueValues : {ph : Phase} -> (fn : TypedFn tenv sigs cenv ph) ->
                      NoDupNat (definitionIds (lowerToArena fn))
lowerUniqueValues fn = (lowerToArenaSound fn).uniqueValues

||| Universal theorem: every node in `(lowerToArena fn).nodes` has a distinct `UOpId`.
public export
0 lowerUniqueNodeIds : {ph : Phase} -> (fn : TypedFn tenv sigs cenv ph) ->
                       NoDupNat (map (.nodeId) (lowerToArena fn).nodes)
lowerUniqueNodeIds fn = justNodes (map (.nodeId) (lowerToArena fn).nodes) (lowerToArenaSound fn).uniqueValues

||| Universal theorem: every region in `(lowerToArena fn).regions` has a distinct `RegionId`.
public export
0 lowerUniqueRegionIds : {ph : Phase} -> (fn : TypedFn tenv sigs cenv ph) ->
                         NoDupNat (map (.rgnId) (lowerToArena fn).regions)
lowerUniqueRegionIds fn = (lowerToArenaSound fn).uniqueRgnIds

||| Universal theorem: `lowerToArena`'s root region exists in `.regions` with
||| `parent = Nothing` and `kind = RgnFnBody`.
public export
0 lowerRootWellFormed : {ph : Phase} -> (fn : TypedFn tenv sigs cenv ph) ->
                        (rn : RegionNode **
                          (lookupRegion (lowerToArena fn).root (lowerToArena fn).regions = Just rn,
                           rn.parent = Nothing,
                           rn.kind = RgnFnBody))
lowerRootWellFormed fn = (lowerToArenaSound fn).rootWellFormed

-- Universal UOp.Rewrite Semantic Soundness Proofs

||| Witness that every `Just entry` in `KnownConst tenv ctx` matches the runtime `Env ctx Val`.
public export
data KnownMatches : KnownConst tenv ctx -> Env ctx Val -> Type where
  KMNil      : KnownMatches KCNil ENil
  KMUnknown  : KnownMatches kc env -> KnownMatches (KCCons Nothing kc) (ECons v env)
  KMKnown    : v = constToVal entry.val -> KnownMatches kc env ->
               KnownMatches (KCCons (Just entry) kc) (ECons v env)

public export
0 lookupKnownSound : KnownMatches kc env -> (v : Var ctx t) ->
                     lookupKnown kc v = Just entry ->
                     lookupVar env v = constToVal entry.val
lookupKnownSound (KMUnknown _) Here prf = absurd prf
lookupKnownSound (KMKnown eq _) Here Refl = eq
lookupKnownSound (KMUnknown rest) (There v) prf = lookupKnownSound rest v prf
lookupKnownSound (KMKnown _ rest) (There v) prf = lookupKnownSound rest v prf

public export
0 bindMJust : (mx : Maybe a) -> (f : a -> Maybe b) -> bindM mx f = Just y ->
              (x : a ** (mx = Just x, f x = Just y))
bindMJust Nothing  _ prf = absurd prf
bindMJust (Just x) _ prf = (x ** (Refl, prf))

public export
0 justInj : Just x = Just y -> x = y
justInj Refl = Refl

0 literalMatchesScalar : (c : ConstVal) -> literal (constToVal c) = scalarConst c
literalMatchesScalar (CBits w s n) = literalOfConst (CBits w s n)
literalMatchesScalar (CBool _)     = Refl
literalMatchesScalar (CChar _)     = Refl
literalMatchesScalar (CFin _ _)    = Refl
literalMatchesScalar (CBig _)      = Refl
literalMatchesScalar (CF64 _)      = Refl
literalMatchesScalar CUnit         = Refl
literalMatchesScalar (CStr _)      = Refl
literalMatchesScalar (CAtom _ _)   = Refl

public export
0 literalAluSound : (op : AluOp) -> (vs : List Val) ->
                    literalAlu op vs = Just c -> evalAlu op vs = Right (constToVal c)
literalAluSound op vs ok = rewrite ok in Refl

public export
0 literalCastSound : (op : CastOp) -> (dst : Ty) -> (v : Val) ->
                     literalCast op dst v = Just c -> evalCast op dst v = Right (constToVal c)
literalCastSound op dst v ok = rewrite ok in Refl

0 evalAlu1Lit : (op : AluOp) -> (c1, s1, res : ConstVal) ->
                scalarConst c1 = Just s1 -> evalAluConst op [s1] = Just res ->
                evalAlu op [constToVal c1] = Right (constToVal res)
evalAlu1Lit op c1 s1 res eq1 evEq =
  literalAluSound op [constToVal c1]
    (rewrite literalMatchesScalar c1 in rewrite eq1 in evEq)

0 evalAlu2Lit : (op : AluOp) -> (c1, c2, s1, s2, res : ConstVal) ->
                scalarConst c1 = Just s1 -> scalarConst c2 = Just s2 ->
                evalAluConst op [s1, s2] = Just res ->
                evalAlu op [constToVal c1, constToVal c2] = Right (constToVal res)
evalAlu2Lit op c1 c2 s1 s2 res eq1 eq2 evEq =
  literalAluSound op [constToVal c1, constToVal c2]
    (rewrite literalMatchesScalar c1 in rewrite eq1 in
     rewrite literalMatchesScalar c2 in rewrite eq2 in evEq)

0 evalAlu3Lit : (op : AluOp) -> (c1, c2, c3, s1, s2, s3, res : ConstVal) ->
                scalarConst c1 = Just s1 -> scalarConst c2 = Just s2 -> scalarConst c3 = Just s3 ->
                evalAluConst op [s1, s2, s3] = Just res ->
                evalAlu op [constToVal c1, constToVal c2, constToVal c3] = Right (constToVal res)
evalAlu3Lit op c1 c2 c3 s1 s2 s3 res eq1 eq2 eq3 evEq =
  literalAluSound op [constToVal c1, constToVal c2, constToVal c3]
    (rewrite literalMatchesScalar c1 in rewrite eq1 in
     rewrite literalMatchesScalar c2 in rewrite eq2 in
     rewrite literalMatchesScalar c3 in rewrite eq3 in evEq)

0 constFoldValSound : {kc : KnownConst tenv ctx} -> {res : ConstVal} ->
                      KnownMatches kc env ->
                      (e : Binding tenv ctx fctx t) -> (h : Heap) ->
                      constFoldVal kc e = Just res ->
                      observeBinding e env h = Right (constToVal res)
constFoldValSound _ (EConst c) _ Refl = Refl
constFoldValSound {kc} km (EAluUnary op v _) _ prf with (lookupKnown kc v) proof lk1
  _ | Nothing = absurd prf
  _ | Just e1 with (scalarConst e1.val) proof sc1
    _ | Nothing = absurd prf
    _ | Just s1 =
      rewrite lookupKnownSound km v lk1 in
      evalAlu1Lit op e1.val s1 res sc1 prf
constFoldValSound {kc} km (EAluBin op v1 v2 _) _ prf with (lookupKnown kc v1) proof lk1
  _ | Nothing = absurd prf
  _ | Just e1 with (lookupKnown kc v2) proof lk2
    _ | Nothing = absurd prf
    _ | Just e2 with (scalarConst e1.val) proof sc1
      _ | Nothing = absurd prf
      _ | Just s1 with (scalarConst e2.val) proof sc2
        _ | Nothing = absurd prf
        _ | Just s2 =
          rewrite lookupKnownSound km v1 lk1 in
          rewrite lookupKnownSound km v2 lk2 in
          evalAlu2Lit op e1.val e2.val s1 s2 res sc1 sc2 prf
constFoldValSound {kc} km (EAluDiv op _ v1 v2) _ prf with (lookupKnown kc v1) proof lk1
  _ | Nothing = absurd prf
  _ | Just e1 with (lookupKnown kc v2) proof lk2
    _ | Nothing = absurd prf
    _ | Just e2 with (scalarConst e1.val) proof sc1
      _ | Nothing = absurd prf
      _ | Just s1 with (scalarConst e2.val) proof sc2
        _ | Nothing = absurd prf
        _ | Just s2 =
          rewrite lookupKnownSound km v1 lk1 in
          rewrite lookupKnownSound km v2 lk2 in
          evalAlu2Lit op e1.val e2.val s1 s2 res sc1 sc2 prf
constFoldValSound {kc} km (EAluTernary op v1 v2 v3 _) _ prf with (lookupKnown kc v1) proof lk1
  _ | Nothing = absurd prf
  _ | Just e1 with (lookupKnown kc v2) proof lk2
    _ | Nothing = absurd prf
    _ | Just e2 with (lookupKnown kc v3) proof lk3
      _ | Nothing = absurd prf
      _ | Just e3 with (scalarConst e1.val) proof sc1
        _ | Nothing = absurd prf
        _ | Just s1 with (scalarConst e2.val) proof sc2
          _ | Nothing = absurd prf
          _ | Just s2 with (scalarConst e3.val) proof sc3
            _ | Nothing = absurd prf
            _ | Just s3 =
              rewrite lookupKnownSound km v1 lk1 in
              rewrite lookupKnownSound km v2 lk2 in
              rewrite lookupKnownSound km v3 lk3 in
              evalAlu3Lit op e1.val e2.val e3.val s1 s2 s3 res sc1 sc2 sc3 prf
constFoldValSound {kc} km (ECast cop v resTy) _ prf with (lookupKnown kc v) proof lk1
  _ | Nothing = absurd prf
  _ | Just e1 with (scalarConst e1.val) proof sc1
    _ | Nothing = absurd prf
    _ | Just s1 with (castTypesOk cop (constTy s1) resTy) proof okTy
      _ | False = absurd prf
      _ | True  =
        rewrite lookupKnownSound km v lk1 in
        literalCastSound cop resTy (constToVal e1.val)
          (rewrite literalMatchesScalar e1.val in rewrite sc1 in rewrite okTy in prf)
constFoldValSound {kc} km (EWhere _ vc vt vf) _ prf with (lookupKnown kc vc) proof lkC
  _ | Nothing = absurd prf
  _ | Just (MkKnownEntry cc cTy _) =
    let (b ** bEq) = boolConstShape cc cTy
        vcEq = lookupKnownSound km vc lkC
    in whereSound b cc bEq vcEq prf
    where
      0 whereSound : (b : Bool) -> (cc : ConstVal) -> cc = CBool b ->
                     lookupVar env vc = constToVal cc ->
                     whereConstVal cc (lookupKnown kc vt) (lookupKnown kc vf) = Just res ->
                     observeChoice (lookupVar env vc) (lookupVar env vt) (lookupVar env vf) = Right (constToVal res)
      whereSound True  _ Refl vcEq p with (lookupKnown kc vt) proof lkT
        _ | Nothing = absurd p
        _ | Just et = rewrite vcEq in rewrite lookupKnownSound km vt lkT in cong (Right . constToVal) (justInj p)
      whereSound False _ Refl vcEq p with (lookupKnown kc vf) proof lkF
        _ | Nothing = absurd p
        _ | Just ef = rewrite vcEq in rewrite lookupKnownSound km vf lkF in cong (Right . constToVal) (justInj p)
constFoldValSound _ (EFieldVal _ _ _ _ _) _ prf = absurd prf
constFoldValSound _ (ETag _) _ prf = absurd prf
constFoldValSound _ (EArrayIndex _ _ _) _ prf = absurd prf
constFoldValSound _ (EArrayView _ _ _ _ _ _) _ prf = absurd prf

||| Universal constant-folding semantic soundness theorem over all `Binding`s.
public export
0 constFoldExprSound : {kc : KnownConst tenv ctx} -> {entry : KnownEntry tenv t} ->
                       KnownMatches kc env ->
                       (e : Binding tenv ctx fctx t) -> (h : Heap) ->
                       constFoldExpr kc e = Just entry ->
                       observeBinding e env h = Right (constToVal entry.val)
constFoldExprSound {kc} km e h prf with (constFoldVal kc e) proof fv
  _ | Nothing  = absurd prf
  _ | Just res =
    rewrite sym (cong (.val) (justInj prf)) in
    constFoldValSound km e h fv

public export
0 observeFolded : {0 tenv : TypeEnv} -> {0 ctx : List Ty} -> {0 fctx : FactCtx ctx} ->
                  (c : ConstVal) -> (eq : constTy c = t) -> (0 ok : constValid tenv c = True) ->
                  (env : Env ctx Val) -> (h : Heap) ->
                  observeBinding (the (Binding tenv ctx fctx t) (rewrite sym eq in EConst c {constOk = ok})) env h
                    = Right (constToVal c)
observeFolded _ Refl _ _ _ = Refl

public export
0 foldBindingSound : {kc : KnownConst tenv ctx} -> {t : Ty} -> KnownMatches kc env ->
                     (e : Binding tenv ctx fctx t) -> (h : Heap) ->
                     observeBinding (foldBinding kc e) env h = observeBinding e env h
foldBindingSound {kc} {t} km e h with (constFoldExpr kc e) proof eq
  _ | Nothing = Refl
  _ | Just (MkKnownEntry c cEq ok) =
    trans (observeFolded {tenv} {fctx} c cEq ok env h) (sym (constFoldExprSound km e h eq))

public export
0 strengthenVarSound : (v : Var (u :: ctx) t) -> (v' : Var ctx t) ->
                       strengthenVar v = Just v' ->
                       lookupVar (ECons x env) v = lookupVar env v'
strengthenVarSound Here _ prf = absurd prf
strengthenVarSound (There v) v Refl = Refl

public export
0 strengthenAllVarsSound : (vs : AllVars (u :: ctx) ts) -> (vs' : AllVars ctx ts) ->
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
0 strengthenVectVarsSound : (vs : Vect n (Var (u :: ctx) t)) -> (vs' : Vect n (Var ctx t)) ->
                            strengthenVectVars vs = Just vs' ->
                            lookupVectVars (ECons x env) vs = lookupVectVars env vs'
strengthenVectVarsSound [] [] Refl = Refl
strengthenVectVarsSound (v :: vs) vs' prf =
  let (v1 ** (p1, s1)) = bindMJust (strengthenVar v) _ prf
      (vs1 ** (p2, s2)) = bindMJust (strengthenVectVars vs) _ s1
  in rewrite sym (justInj s2) in
     rewrite strengthenVarSound {x} {env} v v1 p1 in
     rewrite strengthenVectVarsSound {x} {env} vs vs1 p2 in Refl

||| Universal theorem: strengthening a binding that does not mention
||| the head variable preserves evaluation identically across all `Heap`s.
public export
0 strengthenBindingSound : (e : Binding tenv (u :: ctx) (shiftFacts {u} fctx) t) -> (e' : Binding tenv ctx fctx t) ->
                           strengthenBinding e = Just e' ->
                           observeBinding e (ECons x env) h = observeBinding e' env h
strengthenBindingSound (EConst c) e' prf = rewrite sym (justInj prf) in Refl
strengthenBindingSound (EAluUnary op v r) e' prf =
  let (v1 ** (p1, s1)) = bindMJust (strengthenVar v) _ prf
  in rewrite sym (justInj s1) in rewrite strengthenVarSound {x} {env} v v1 p1 in Refl
strengthenBindingSound (EAluBin op v1 v2 r) e' prf =
  let (a1 ** (p1, s1)) = bindMJust (strengthenVar v1) _ prf
      (a2 ** (p2, s2)) = bindMJust (strengthenVar v2) _ s1
  in rewrite sym (justInj s2) in
     rewrite strengthenVarSound {x} {env} v1 a1 p1 in
     rewrite strengthenVarSound {x} {env} v2 a2 p2 in Refl
strengthenBindingSound (EAluDiv op a v1 Here) e' prf = absurd prf
strengthenBindingSound (EAluDiv op a v1 (There v2)) e' prf =
  let (a1 ** (p1, s1)) = bindMJust (strengthenVar v1) _ prf
  in rewrite sym (justInj s1) in
     rewrite strengthenVarSound {x} {env} v1 a1 p1 in Refl
strengthenBindingSound (EAluTernary op v1 v2 v3 r) e' prf =
  let (a1 ** (p1, s1)) = bindMJust (strengthenVar v1) _ prf
      (a2 ** (p2, s2)) = bindMJust (strengthenVar v2) _ s1
      (a3 ** (p3, s3)) = bindMJust (strengthenVar v3) _ s2
  in rewrite sym (justInj s3) in
     rewrite strengthenVarSound {x} {env} v1 a1 p1 in
     rewrite strengthenVarSound {x} {env} v2 a2 p2 in
     rewrite strengthenVarSound {x} {env} v3 a3 p3 in Refl
strengthenBindingSound (ECast cop Here r) _ prf = absurd prf
strengthenBindingSound (ECast cop (There v) r) _ Refl = Refl
strengthenBindingSound (EWhere a vc vt vf) e' prf =
  let (ac ** (p1, s1)) = bindMJust (strengthenVar vc) _ prf
      (at ** (p2, s2)) = bindMJust (strengthenVar vt) _ s1
      (af ** (p3, s3)) = bindMJust (strengthenVar vf) _ s2
  in rewrite sym (justInj s3) in
     rewrite strengthenVarSound {x} {env} vc ac p1 in
     rewrite strengthenVarSound {x} {env} vt at p2 in
     rewrite strengthenVarSound {x} {env} vf af p3 in Refl
strengthenBindingSound (EFieldVal sid cid fidx fty v) e' prf =
  let (v1 ** (p1, s1)) = bindMJust (strengthenVar v) _ prf
  in rewrite sym (justInj s1) in rewrite strengthenVarSound {x} {env} v v1 p1 in Refl
strengthenBindingSound (ETag v) e' prf =
  let (v1 ** (p1, s1)) = bindMJust (strengthenVar v) _ prf
  in rewrite sym (justInj s1) in rewrite strengthenVarSound {x} {env} v v1 p1 in Refl
strengthenBindingSound (EArrayIndex a arr idxs) e' prf =
  let (a1 ** (p1, s1)) = bindMJust (strengthenVar arr) _ prf
      (i1 ** (p2, s2)) = bindMJust (strengthenVectVars idxs) _ s1
  in rewrite sym (justInj s2) in
     rewrite strengthenVarSound {x} {env} arr a1 p1 in
     rewrite strengthenVectVarsSound {x} {env} idxs i1 p2 in Refl
strengthenBindingSound (EArrayView a arr rk off exts strs) e' prf =
  let (a1 ** (p1, s1)) = bindMJust (strengthenVar arr) _ prf
      (o1 ** (p2, s2)) = bindMJust (strengthenVar off) _ s1
      (e1 ** (p3, s3)) = bindMJust (strengthenVectVars exts) _ s2
      (t1 ** (p4, s4)) = bindMJust (strengthenVectVars strs) _ s3
  in rewrite sym (justInj s4) in
     rewrite strengthenVarSound {x} {env} arr a1 p1 in
     rewrite strengthenVarSound {x} {env} off o1 p2 in
     rewrite strengthenVectVarsSound {x} {env} exts e1 p3 in
     rewrite strengthenVectVarsSound {x} {env} strs t1 p4 in Refl
