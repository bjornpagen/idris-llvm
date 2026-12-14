-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scope and phase invariants of the arena builder. Binding proofs hold
||| at a fixed heap and make no claim about deleting a computation.
module UOp.LowerProofs

import Data.Bits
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

-- OpCon is legal in every phase. Its field mask cannot introduce a
-- destination before the phase that admits explicit hole operations.
public export
noDestinationMask : (ph : Phase) -> allowedInPhase ph OpHole = False ->
                    (fields : FieldInits ph i ctx tys) -> holeMaskOf fields = 0
noDestinationMask ph absent FINil = Refl
noDestinationMask ph absent (FIVal _ rest) = rewrite noDestinationMask ph absent rest in Refl
noDestinationMask ph absent (FIHole {ok} _ _) = absurd (trans (sym absent) ok)

-- Record arguments in stack order within a block. Nested bodies can
-- allocate more IDs while their owning region is still being built.
public export
argumentIds : List RegionNode -> List Nat
argumentIds [] = []
argumentIds (r :: rs) = reverse (map (.argId) r.args) ++ argumentIds rs

public export
definitionIds : FnGraph -> List Nat
definitionIds fg = map (.nodeId) fg.nodes ++ argumentIds fg.regions

record Fresh (n : Nat) (xs : List Nat) where
  constructor Supply
  below : All (\x => LT x n) xs
  distinct : NoDupNat xs

-- The same operation reserves an instruction and a block argument.
-- The partition is arbitrary, so later spine order is immaterial.
insertFresh : {n : Nat} -> {ys : List Nat} -> (xs : List Nat) ->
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

pending : List BlockArg -> List Nat -> List Nat
pending ps stack = reverseOnto stack (map (.argId) ps)

allocated : BuildState -> List Nat -> List Nat
allocated st = ((map (.nodeId) (reverse st.nodesRev) ++ argumentIds (reverse st.rgnsRev)) ++)

onto : (xs, ys : List a) -> reverseOnto ys xs = reverse xs ++ ys
onto [] ys = Refl
onto (x :: xs) ys =
  trans (onto xs (x :: ys)) (rewrite onto xs [x] in appendAssociative (reverse xs) [x] ys)

argumentSnoc : (rs : List RegionNode) -> (r : RegionNode) ->
               argumentIds (rs ++ [r]) = argumentIds rs ++ reverse (map (.argId) r.args)
argumentSnoc [] r = appendNilRightNeutral (reverse (map (.argId) r.args))
argumentSnoc (x :: xs) r =
  rewrite argumentSnoc xs r in
  appendAssociative (reverse (map (.argId) x.args)) (argumentIds xs) (reverse (map (.argId) r.args))

supplyNode : (n : Nat) -> (ns : List UOpNode) -> (rs : List RegionNode) ->
             (nd : UOpNode) -> nd.nodeId = n -> (stack : List Nat) ->
             Fresh n ((map (.nodeId) (reverse ns) ++ argumentIds (reverse rs)) ++ stack) ->
             Fresh (S n) ((map (.nodeId) (reverse (nd :: ns)) ++ argumentIds (reverse rs)) ++ stack)
supplyNode n ns rs nd fresh stack before =
  rewrite onto ns [nd] in
  rewrite Data.List.mapAppend (.nodeId) (reverse ns) [nd] in
  rewrite fresh in put (map (.nodeId) (reverse ns)) (argumentIds (reverse rs)) before
  where
    put : (xs, ys : List Nat) -> Fresh n ((xs ++ ys) ++ stack) ->
          Fresh (S n) (((xs ++ [n]) ++ ys) ++ stack)
    put xs ys bound =
      rewrite sym (appendAssociative xs [n] ys) in
      rewrite sym (appendAssociative xs (n :: ys) stack) in
      insertFresh {ys = ys ++ stack} xs (rewrite appendAssociative xs ys stack in bound)

closeArgs : (ns : List UOpNode) -> (rs : List RegionNode) -> (r : RegionNode) -> (stack : List Nat) ->
            (map (.nodeId) (reverse ns) ++ argumentIds (reverse (r :: rs))) ++ stack =
            (map (.nodeId) (reverse ns) ++ argumentIds (reverse rs)) ++ pending r.args stack
closeArgs ns rs r stack =
  rewrite onto rs [r] in rewrite argumentSnoc (reverse rs) r in
  rewrite onto (map (.argId) r.args) stack in
  regroup (map (.nodeId) (reverse ns)) (argumentIds (reverse rs)) (reverse (map (.argId) r.args))
  where
    regroup : (xs, ys, zs : List Nat) -> (xs ++ (ys ++ zs)) ++ stack = (xs ++ ys) ++ (zs ++ stack)
    regroup xs ys zs =
      rewrite appendAssociative xs ys zs in sym (appendAssociative (xs ++ ys) zs stack)

justNodes : (xs : List Nat) -> NoDupNat (xs ++ ys) -> NoDupNat xs
justNodes [] _ = NDNil
justNodes (x :: xs) (NDCons p ps) = NDCons (keep xs p) (justNodes xs ps)
  where
    keep : (zs : List Nat) -> NotInNat x (zs ++ ys) -> NotInNat x zs
    keep [] _ = NINil
    keep (_ :: zs) (NICons q rest) = NICons q (keep zs rest)

-- Builder state invariant and composable step delta

public export
record BuildInv (ph : Phase) (st : BuildState) where
  constructor MkBuildInv
  nodesOk  : All (\nd => allowedInPhase ph nd.op = True) st.nodesRev
  rgnNoDup : NoDupNat (map (.rgnId) st.rgnsRev)
  rgnLt    : All (\rn => LTE (S rn.rgnId) st.nextRgn) st.rgnsRev

public export
initBuildInv : (ph : Phase) -> BuildInv ph UOp.Arena.initBuild
initBuildInv _ = MkBuildInv [] NDNil []

-- Each step acts on the owner's pending stack. The only non-identity
-- action reserves arguments. Closing a region installs exactly that list.
record Progress (ph : Phase) (st0 : BuildState) (st1 : BuildState)
                (push : List Nat -> List Nat) where
  constructor MkStepPost
  inv1       : BuildInv ph st1
  rgnMono    : LTE st0.nextRgn st1.nextRgn
  addedRgns  : List RegionNode
  rgnsSplit  : st1.rgnsRev = addedRgns ++ st0.rgnsRev
  addedGe    : All (\rn => LTE st0.nextRgn rn.rgnId) addedRgns
  addedLt    : All (\rn => LTE (S rn.rgnId) st1.nextRgn) addedRgns
  addedNoDup : NoDupNat (map (.rgnId) addedRgns)

  0 supply : (stack : List Nat) -> Fresh st0.nextNode (allocated st0 stack) ->
           Fresh st1.nextNode (allocated st1 (push stack))

StepPost : Phase -> BuildState -> BuildState -> Type
StepPost ph from to = Progress ph from to (\xs => xs)

Reserved : Phase -> BuildState -> (List BlockArg, a, BuildState) -> Type
Reserved ph from (ps, _, to) = Progress ph from to (\stack => pending ps stack)

givenArgs : {0 env : a} -> {0 v : (List BlockArg, a, BuildState)} ->
            v = (ps, env, to) -> Reserved ph from v -> Progress ph from to (\stack => pending ps stack)
givenArgs Refl got = got

stepRefl : (st : BuildState) -> BuildInv ph st -> StepPost ph st st
stepRefl st inv = MkStepPost inv (reflexive {x = st.nextRgn}) [] Refl [] [] NDNil (\_ => id)

stepComp : {0 f, g : List Nat -> List Nat} -> {st0, st1, st2 : BuildState} ->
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

stepAllocNode : (fl : Bits16) -> (t : Ty) -> (r : RegionId) ->
                (ss : List UOpId) -> (ins : Instruction) ->
                (st : BuildState) ->
                allowedInPhase ph (instructionOp ins) = True ->
                BuildInv ph st ->
                StepPost ph st (Builtin.snd (allocNode fl t r ss ins st))
stepAllocNode fl t r ss ins (MkBuildState nn nr ns rs sc) pOk (MkBuildInv nOk rND rLt) =
  MkStepPost (MkBuildInv (pOk :: nOk) rND rLt) reflexive [] Refl [] [] NDNil
             (supplyNode nn ns rs (MkUOpNode nn fl t r ss ins) Refl)

-- Hash-consing either finds an existing ID or emits a fresh recipe.
recipeInfo : (ph : Phase) -> (u, r : Nat) -> (k : PureKey) ->
             ((recipeNode u r k).nodeId = u, allowedInPhase ph (recipeNode u r k).op = True)
recipeInfo ph _ _ (PKConst _) = (Refl, allPhasesAllowed ph OpConst Refl Refl)
recipeInfo ph _ _ (PKAlu _ _ _) = (Refl, allPhasesAllowed ph OpAlu Refl Refl)
recipeInfo ph _ _ (PKCast _ _ _) = (Refl, allPhasesAllowed ph OpCast Refl Refl)
recipeInfo ph _ _ (PKWhere _ _ _ _) = (Refl, allPhasesAllowed ph OpWhere Refl Refl)

0 stepEmitConsed : {ph : Phase} -> (r : RegionId) -> (k : PureKey) ->
                   (st : BuildState) -> BuildInv ph st -> StepPost ph st (recipeState r k st)
stepEmitConsed r k (MkBuildState nn nr ns rs sc) inv =
  let (fresh, legal) = recipeInfo ph nn r k
  in onRecipeState r k (MkBuildState nn nr ns rs sc) (StepPost ph _)
       (stepRefl _ inv)
       (MkStepPost (MkBuildInv (legal :: inv.nodesOk) inv.rgnNoDup inv.rgnLt)
                   reflexive [] Refl [] [] NDNil (supplyNode nn ns rs (recipeNode nn r k) fresh))

0 stepLowerBinding : {ph : Phase} -> (r : RegionId) -> (env : Env ctx UOpId) ->
                   (e : Binding tenv ctx gctx t) -> (st : BuildState) -> BuildInv ph st ->
                   StepPost ph st (snd (snd (lowerBinding r env e st)))
stepLowerBinding r _ (EConst c) st inv = stepEmitConsed r (PKConst c) st inv
stepLowerBinding r env (EAluUnary op v res) st inv =
  stepEmitConsed r (PKAlu op res [lookupVar env v]) st inv
stepLowerBinding r env (EAluBin op a b res) st inv =
  stepEmitConsed r (PKAlu op res [lookupVar env a, lookupVar env b]) st inv
stepLowerBinding r env (EAluDiv op res a b) st inv =
  stepEmitConsed r (PKAlu op res [lookupVar env a, lookupVar env b]) st inv
stepLowerBinding r env (ECast {a} op v res) (MkBuildState nn nr ns rs sc) inv with (scalarCast a res)
  _ | True = stepEmitConsed r (PKCast op res (lookupVar env v)) (MkBuildState nn nr ns rs sc) inv
  _ | False = stepAllocNode 0 res r [lookupVar env v] (InstCast op) (MkBuildState nn nr ns rs sc)
                (allPhasesAllowed ph OpCast Refl Refl) inv
stepLowerBinding r env (EWhere a c x y) (MkBuildState nn nr ns rs sc) inv with (isManagedTy a)
  _ | True = stepAllocNode 0 a r [lookupVar env c, lookupVar env x, lookupVar env y] InstWhere (MkBuildState nn nr ns rs sc)
               (allPhasesAllowed ph OpWhere Refl Refl) inv
  _ | False = stepEmitConsed r (PKWhere a (lookupVar env c) (lookupVar env x) (lookupVar env y)) (MkBuildState nn nr ns rs sc) inv
stepLowerBinding r env (EFieldVal sid cid i t v) (MkBuildState nn nr ns rs sc) inv =
  stepAllocNode 0 t r [lookupVar env v] (InstField sid cid i) (MkBuildState nn nr ns rs sc) (allPhasesAllowed ph OpField Refl Refl) inv
stepLowerBinding r env (ETag v) (MkBuildState nn nr ns rs sc) inv =
  stepAllocNode 0 (TInt W32 Unsigned) r [lookupVar env v] InstTag (MkBuildState nn nr ns rs sc) (allPhasesAllowed ph OpTag Refl Refl) inv
stepLowerBinding r env (EArrayIndex a arr ix) (MkBuildState nn nr ns rs sc) inv =
  stepAllocNode 0 a r (lookupVar env arr :: lookupVectVars env ix) InstArrayIndex (MkBuildState nn nr ns rs sc)
    (allPhasesAllowed ph OpArrayIndex Refl Refl) inv
stepLowerBinding r env (EArrayView a arr k off sizes strides) (MkBuildState nn nr ns rs sc) inv =
  stepAllocNode 0 (TArray k a) r (lookupVar env arr :: lookupVar env off ::
    (lookupVectVars env sizes ++ lookupVectVars env strides)) (InstArrayView k) (MkBuildState nn nr ns rs sc)
    (allPhasesAllowed ph OpArrayView Refl Refl) inv

-- A block argument consumes a fresh value ID without emitting an instruction.
stepArg : (st : BuildState) -> BuildInv ph st ->
          Progress ph st (MkBuildState (S st.nextNode) st.nextRgn st.nodesRev st.rgnsRev st.scopes)
                   (st.nextNode ::)
stepArg (MkBuildState nn nr ns rs sc) (MkBuildInv legal uniq lt) =
  MkStepPost (MkBuildInv legal uniq lt) reflexive [] Refl [] [] NDNil
             (\stack => insertFresh {ys = stack} (map (.nodeId) (reverse ns) ++ argumentIds (reverse rs)))

stepAllocParamsEnv : (ps : List (Ty, OwnershipMode)) -> (st : BuildState) ->
                     BuildInv ph st -> Reserved ph st (allocParamsEnv ps st)
stepAllocParamsEnv [] st inv = stepRefl st inv
stepAllocParamsEnv ((t, m) :: ps) (MkBuildState nn nr ns rs sc) inv with (allocParamsEnv ps (MkBuildState (S nn) nr ns rs sc)) proof eq
  _ | (args, env, done) =
    let slot = stepArg (MkBuildState nn nr ns rs sc) inv
        rest : Progress ph (MkBuildState (S nn) nr ns rs sc) done (\stack => pending args stack)
        rest = givenArgs {env} eq (stepAllocParamsEnv ps _ slot.inv1)
    in stepComp slot rest

stepAllocUniform : (m : OwnershipMode) -> (ts : List Ty) -> (st : BuildState) ->
                   BuildInv ph st -> Reserved ph st (allocUniform m ts st)
stepAllocUniform _ [] st inv = stepRefl st inv
stepAllocUniform m (_ :: ts) (MkBuildState nn nr ns rs sc) inv with (allocUniform m ts (MkBuildState (S nn) nr ns rs sc)) proof eq
  _ | (args, env, done) =
    let slot = stepArg (MkBuildState nn nr ns rs sc) inv
        rest : Progress ph (MkBuildState (S nn) nr ns rs sc) done (\stack => pending args stack)
        rest = givenArgs {env} eq (stepAllocUniform m ts _ slot.inv1)
    in stepComp slot rest

stepEnterRgnWith : (sc' : ScopedTable) -> (st : BuildState) -> BuildInv ph st ->
                   BuildInv ph (enterRegionWithScopes sc' st)
stepEnterRgnWith _ (MkBuildState nn nr ns rs _) (MkBuildInv nOk rND rLt) =
  MkBuildInv nOk rND (allWeaken (\_, p => lteSuccRight p) rLt)

stepEnterRgn : (st : BuildState) -> BuildInv ph st -> BuildInv ph (enterRegionState st)
stepEnterRgn st inv = stepEnterRgnWith (pushScope st.scopes) st inv

stepEnterIsolatedRgn : (st : BuildState) -> BuildInv ph st -> BuildInv ph (enterIsolatedRegionState st)
stepEnterIsolatedRgn st inv = stepEnterRgnWith [[]] st inv

||| Single reusable region-wrapping step lemma covering `SLoop`, `SLambda`,
||| `SMemoDelay`, `SArrayBuild`, `SArrayUpdate`, `buildSubRegionSpecs`, and
||| `lowerToArena`'s root region with arbitrary entry/exit `ScopedTable`s.
stepWrapRegionWith : (scIn, scOut : ScopedTable) ->
                     (st : BuildState) -> (inv : BuildInv ph st) ->
                     (st2 : BuildState) ->
                     (pIds : List BlockArg) -> Progress ph (enterRegionWithScopes scIn st) st2 (\stack => pending pIds stack) ->
                     (par : Maybe RegionId) -> (knd : RegionKind) ->
                     (bStmts : List SpineItem) -> (bTerm : UOpId) ->
                     StepPost ph st (finishRegionWithScopes scOut (regionFromSpine st.nextRgn par knd pIds bStmts bTerm) st2)
stepWrapRegionWith _ scOut (MkBuildState nn rid ns rs sc) inv (MkBuildState nn2 nr2 ns2 rs2 sc2) pIds bodyStep par knd bStmts bTerm with (splitSpine bStmts)
  _ | (ds, stmts) =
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
        newInv : BuildInv ph (MkBuildState nn2 nr2 ns2 (MkRegionNode rid par knd pIds ds stmts bTerm :: rs2) scOut)
        newInv = MkBuildInv
                   bodyStep.inv1.nodesOk
                   (NDCons niAll bodyStep.inv1.rgnNoDup)
                   (rNodeLt :: bodyStep.inv1.rgnLt)
        newAddedGe : All (\rn => LTE rid rn.rgnId) (MkRegionNode rid par knd pIds ds stmts bTerm :: bodyStep.addedRgns)
        newAddedGe = reflexive {x = rid} :: allWeaken (\_, p => lteSuccLeft p) bodyStep.addedGe
        newAddedLt : All (\rn => LTE (S rn.rgnId) nr2) (MkRegionNode rid par knd pIds ds stmts bTerm :: bodyStep.addedRgns)
        newAddedLt = rNodeLt :: bodyStep.addedLt
        newAddedND : NoDupNat (map (.rgnId) (MkRegionNode rid par knd pIds ds stmts bTerm :: bodyStep.addedRgns))
        newAddedND = NDCons niAdded bodyStep.addedNoDup
    in MkStepPost
         newInv
         (lteSuccLeft bodyStep.rgnMono)
         (MkRegionNode rid par knd pIds ds stmts bTerm :: bodyStep.addedRgns)
         (cong (MkRegionNode rid par knd pIds ds stmts bTerm ::) bodyStep.rgnsSplit)
         newAddedGe
         newAddedLt
         newAddedND
         (\stack => rewrite closeArgs ns2 rs2 (MkRegionNode rid par knd pIds ds stmts bTerm) stack in
                    bodyStep.supply stack)

stepWrapRegion : (st : BuildState) -> (inv : BuildInv ph st) ->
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

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SGuard g cause loc t _ v extras body) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 t r ((lookupVar vEnv v) :: (lookupAllVars vEnv extras)) (InstGuard g cause loc) _
              (allPhasesAllowed ph OpGuard Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) body _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SJoin ps jBody cont) st inv
      with (buildSubRegionSpecs (Just r) RgnJoin jEnv lEnv vEnv ps jBody st) proof eq
    _ | (jr, st1) =
      let 0 s : StepPost ph st st1 = rewrite sym (pairSnd eq) in stepBuildSubRegionSpecs (Just r) RgnJoin jEnv lEnv vEnv ps jBody st inv
      in stepComp s (stepLowerRegion r (ECons jr jEnv) lEnv vEnv (Declare jr :: stmtsRev) cont st1 s.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SLoop lParams inits body) st inv
      with (allocParamsEnv lParams (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn jEnv (ECons st.nextRgn lEnv) (appendEnv pEnv vEnv) [] body st1) proof eq2
      _ | (stmts, term, MkBuildState u nr ns rs sc0) =
        let 0 a : Progress ph (enterRegionState st) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                stepAllocParamsEnv lParams (enterRegionState st) (stepEnterRgn st inv)
            0 b : StepPost ph st1 (MkBuildState u nr ns rs sc0) = rewrite sym (tripleTrd eq2) in
                stepLowerRegion st.nextRgn jEnv (ECons st.nextRgn lEnv) (appendEnv pEnv vEnv) [] body st1 a.inv1
            0 w = stepWrapRegionWith (pushScope st.scopes) st.scopes st inv _ pIds (stepComp a b)
                  (Just r) RgnLoop stmts term
            0 p = stepAllocNode 0 TUnit r (lookupAllVars vEnv inits) (InstJump st.nextRgn) _
                  (allPhasesAllowed ph OpJump Refl Refl) w.inv1
        in stepComp w p

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SCall fv fnName resTy args k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 resTy r (lookupAllVars vEnv args) (InstCall (fnVarIdx fv) fnName) _
              (allPhasesAllowed ph OpCall Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SExtCall sym args k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 sym.ret r (lookupAllVars vEnv args) (InstExtCall sym.symId sym.name) _
              (allPhasesAllowed ph OpExtCall Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SCon sid cid _ finits k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 (TSum sid) r (lookupFieldInits vEnv finits) (InstCon sid cid (holeMaskOf finits)) _
              (allPhasesAllowed ph OpCon Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleRoot hty k {ok}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 (THolePtr hty) r [] (InstHole HoleRoot) _
              (boolEqRestore (allowedInPhase ph OpHole) ok) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleField _ _ fidx hty cell k {phaseOK}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 (THolePtr hty) r [(lookupVar vEnv cell)] (InstHole (HoleField fidx)) _
              (boolEqRestore (allowedInPhase ph OpHole) phaseOK) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleFill hp val k {ok}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 TUnit r [(lookupVar vEnv hp), (lookupVar vEnv val)] (InstHole HoleFill) _
              (boolEqRestore (allowedInPhase ph OpHole) ok) inv
    in stepComp p (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SHoleTake a hp k {ok}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 a r [(lookupVar vEnv hp)] (InstHole HoleTake) _
              (boolEqRestore (allowedInPhase ph OpHole) ok) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SLambda cid capTys argTys _ caps body k {ok}) st inv
      with (allocUniform Owned (argTys ++ capTys) (enterIsolatedRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn ENil ENil pEnv [] body st1) proof eq2
      _ | (stmts, term, MkBuildState u nr ns rs sc0) =
        let 0 a : Progress ph (enterIsolatedRegionState st) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                stepAllocUniform Owned (argTys ++ capTys) (enterIsolatedRegionState st) (stepEnterIsolatedRgn st inv)
            0 b : StepPost ph st1 (MkBuildState u nr ns rs sc0) = rewrite sym (tripleTrd eq2) in
                stepLowerRegion st.nextRgn ENil ENil pEnv [] body st1 a.inv1
            0 w = stepWrapRegionWith [[]] st.scopes st inv _ pIds (stepComp a b)
                  (Just r) RgnLambda stmts term
            0 p = stepAllocNode 0 (TClosure cid) r (lookupAllVars vEnv caps) (InstLambda cid st.nextRgn) _
                  (boolEqRestore (allowedInPhase ph OpLambda) ok) w.inv1
        in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SApply clos _ resTy args k {ok}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 resTy r ((lookupVar vEnv clos) :: (lookupAllVars vEnv args)) InstApply _
              (boolEqRestore (allowedInPhase ph OpApply) ok) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SMemoDelay resTy isCaf capTys caps body k) st inv
      with (allocUniform Owned capTys (enterIsolatedRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn ENil ENil pEnv [] body st1) proof eq2
      _ | (stmts, term, MkBuildState u nr ns rs sc0) =
        let 0 a : Progress ph (enterIsolatedRegionState st) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                stepAllocUniform Owned capTys (enterIsolatedRegionState st) (stepEnterIsolatedRgn st inv)
            0 b : StepPost ph st1 (MkBuildState u nr ns rs sc0) = rewrite sym (tripleTrd eq2) in
                stepLowerRegion st.nextRgn ENil ENil pEnv [] body st1 a.inv1
            0 w = stepWrapRegionWith [[]] st.scopes st inv _ pIds (stepComp a b)
                  (Just r) RgnMemo stmts term
            0 p = stepAllocNode 0 (TMemo resTy) r (lookupAllVars vEnv caps) (InstMemoDelay isCaf st.nextRgn) _
                  (allPhasesAllowed ph OpMemoDelay Refl Refl) w.inv1
        in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SMemoForce a thunk k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 a r [(lookupVar vEnv thunk)] (InstMemoForce (MkLoc "" 0 0)) _
              (allPhasesAllowed ph OpMemoForce Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SArrayBuild {rank} result exts body k) st inv
      with (allocUniform Borrow (repeatTy rank (TInt W64 Signed)) (enterRegionState st)) proof eq1
    _ | (pIds, pEnv, st1)
        with (lowerRegionBody st.nextRgn ENil ENil (appendEnv pEnv vEnv) [] body st1) proof eq2
      _ | (stmts, term, MkBuildState u nr ns rs sc0) =
        let 0 a : Progress ph (enterRegionState st) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                stepAllocUniform Borrow (repeatTy rank (TInt W64 Signed)) (enterRegionState st) (stepEnterRgn st inv)
            0 b : StepPost ph st1 (MkBuildState u nr ns rs sc0) = rewrite sym (tripleTrd eq2) in
                stepLowerRegion st.nextRgn ENil ENil (appendEnv pEnv vEnv) [] body st1 a.inv1
            0 w = stepWrapRegionWith (pushScope st.scopes) st.scopes st inv _ pIds (stepComp a b)
                  (Just r) RgnArrayBody stmts term
            0 p = stepAllocNode 0 result r (lookupVectVars vEnv exts) (InstArrayBuild rank st.nextRgn) _
                  (allPhasesAllowed ph OpArrayBuild Refl Refl) w.inv1
        in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SRange axis ext body k) st inv
      with (buildSubRegionSpecs (Just r) RgnRangeBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st) proof eq
    _ | (bR, MkBuildState u nr ns rs sc0) =
      let 0 w : StepPost ph st (MkBuildState u nr ns rs sc0) = rewrite sym (pairSnd eq) in
              stepBuildSubRegionSpecs (Just r) RgnRangeBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st inv
          0 p = stepAllocNode 0 TUnit r [(lookupVar vEnv ext)] (InstRange axis bR) _
                (allPhasesAllowed ph OpRange Refl Refl) w.inv1
      in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SReduce step arithmetic ext initV body k) st inv
      with (buildSubRegionSpecs (Just r) RgnReduceBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st) proof eq
    _ | (bR, MkBuildState u nr ns rs sc0) =
      let 0 w : StepPost ph st (MkBuildState u nr ns rs sc0) = rewrite sym (pairSnd eq) in
              stepBuildSubRegionSpecs (Just r) RgnReduceBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st inv
          0 p = stepAllocNode (encodeFpContract arithmetic) step.stateTy r [(lookupVar vEnv ext), (lookupVar vEnv initV)] (InstReduce step bR) _
                (allPhasesAllowed ph OpReduce Refl Refl) w.inv1
      in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SBarrier sc k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 TUnit r [] (InstBarrier sc) _
              (allPhasesAllowed ph OpBarrier Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SAlloc kind cnt resTy k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 resTy r (lookupAllVars vEnv cnt) (InstAlloc kind) _
              (allPhasesAllowed ph OpAlloc Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SExtent obj k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 (TInt W64 Signed) r [lookupVar vEnv obj] InstLoad _
              (allPhasesAllowed ph OpLoad Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SLoad elemTy target k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 elemTy r (bufTargetSrcs vEnv target) InstLoad _
              (allPhasesAllowed ph OpLoad Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SStore target val k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 TUnit r (bufTargetSrcs vEnv target ++ [lookupVar vEnv val]) InstStore _
              (allPhasesAllowed ph OpStore Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SExchange sc ch a buf idx val k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 a r [(lookupVar vEnv buf), (lookupVar vEnv idx), (lookupVar vEnv val)] (InstExchange sc ch) _
              (allPhasesAllowed ph OpExchange Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SArrayUpdate elemTy buf idx upd k)
      (MkBuildState n rid xs ys scopes) inv
      with (lowerRegionBody rid ENil ENil (ECons n ENil) [] upd
              (MkBuildState (S n) (S rid) xs ys [[]])) proof eq
    _ | (stmts, term, MkBuildState u nr ns rs sc0) =
      let 0 a = stepAllocUniform Owned [elemTy]
                (enterIsolatedRegionState (MkBuildState n rid xs ys scopes)) (stepEnterIsolatedRgn _ inv)
          0 b : StepPost ph (MkBuildState (S n) (S rid) xs ys [[]]) (MkBuildState u nr ns rs sc0) = rewrite sym (tripleTrd eq) in stepLowerRegion rid ENil ENil (ECons n ENil) [] upd _ a.inv1
          0 w = stepWrapRegionWith [[]] scopes _ inv _ [MkBlockArg n elemTy Owned] (stepComp a b)
                (Just r) RgnUpdateBody stmts term
          0 p = stepAllocNode 0 TUnit r [lookupVar vEnv buf, lookupVar vEnv idx] (InstArrayUpdate rid) _
                (allPhasesAllowed ph OpArrayUpdate Refl Refl) w.inv1
      in stepComp (stepComp w p) (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SShuffle mode valTy vv vl k) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 valTy r [(lookupVar vEnv vv), (lookupVar vEnv vl)] (InstShuffle mode) _
              (allPhasesAllowed ph OpShuffle Refl Refl) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SDup v k {ok}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 TUnit r [(lookupVar vEnv v)] InstDup _
              (boolEqRestore (allowedInPhase ph OpDup) ok) inv
    in stepComp p (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SDrop dk v k {ok}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 TUnit r [(lookupVar vEnv v)] (InstDrop dk) _
              (boolEqRestore (allowedInPhase ph OpDrop) ok) inv
    in stepComp p (stepLowerRegion r jEnv lEnv vEnv (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SIsUnique v k {ok}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 TBool r [(lookupVar vEnv v)] InstIsUnique _
              (boolEqRestore (allowedInPhase ph OpIsUnique) ok) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SReset cell k {ok}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 TReuseTok r [(lookupVar vEnv cell)] (InstReset ReleaseFields) _
              (boolEqRestore (allowedInPhase ph OpReset) ok) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SReuse tok sid cid mask _ fields k {ok}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 (TSum sid) r ((lookupVar vEnv tok) :: (lookupAllVars vEnv fields)) (InstReuse sid cid mask) _
              (boolEqRestore (allowedInPhase ph OpReuse) ok) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (SFrameOp fk bytesOrOff _ resTy args k {ok}) (MkBuildState u nr ns rs sc0) inv =
    let 0 p = stepAllocNode 0 resTy r (lookupAllVars vEnv args) (InstFrameOp fk bytesOrOff) _
              (boolEqRestore (allowedInPhase ph OpFrameOp) ok) inv
    in stepComp p (stepLowerRegion r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k _ p.inv1)

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TReturn v) (MkBuildState _ _ _ _ _) inv =
    stepAllocNode 0 TUnit r [(lookupVar vEnv v)] InstReturn _ (allPhasesAllowed ph OpReturn Refl Refl) inv

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TJumpJoin jv args) (MkBuildState _ _ _ _ _) inv =
    stepAllocNode 0 TUnit r (lookupAllVars vEnv args) (InstJump (lookupJoin jEnv jv)) _ (allPhasesAllowed ph OpJump Refl Refl) inv

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TJumpLoop lv args) (MkBuildState _ _ _ _ _) inv =
    stepAllocNode 0 TUnit r (lookupAllVars vEnv args) (InstJump (lookupLoop lEnv lv)) _ (allPhasesAllowed ph OpJump Refl Refl) inv

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TSwitch scrut arms defArm) st inv
      with (lowerArms r jEnv lEnv vEnv arms st) proof eq1
    _ | (armPairs, st1)
        with (buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] defArm st1) proof eq2
      _ | (defRgn, MkBuildState u nr ns rs sc0) =
        let 0 a : StepPost ph st st1 = rewrite sym (pairSnd eq1) in stepLowerArms r jEnv lEnv vEnv arms st inv
            0 b : StepPost ph st1 (MkBuildState u nr ns rs sc0) = rewrite sym (pairSnd eq2) in
                stepBuildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] defArm st1 a.inv1
            0 w = stepComp a b
            0 p = stepAllocNode 0 TUnit r [(lookupVar vEnv scrut)] (InstSwitch armPairs defRgn) _
                  (allPhasesAllowed ph OpSwitch Refl Refl) w.inv1
        in stepComp w p

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TTailCall fv fnName args) (MkBuildState _ _ _ _ _) inv =
    stepAllocNode 0 TUnit r (lookupAllVars vEnv args) (InstTailCall (fnVarIdx fv) fnName) _ (allPhasesAllowed ph OpTailCall Refl Refl) inv

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TCrash cause loc Nothing) (MkBuildState _ _ _ _ _) inv =
    stepAllocNode 0 TUnit r [] (InstCrash cause loc) _ (allPhasesAllowed ph OpCrash Refl Refl) inv

  stepLowerRegion r jEnv lEnv vEnv stmtsRev (TCrash cause loc (Just v)) (MkBuildState _ _ _ _ _) inv =
    stepAllocNode 0 TUnit r [lookupVar vEnv v] (InstCrash cause loc) _ (allPhasesAllowed ph OpCrash Refl Refl) inv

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

skipPos : (y : RegionNode) -> LTE 1 y.rgnId -> (acc : List RegionNode) ->
          lookupRegion 0 acc = Just rNode ->
          lookupRegion 0 (y :: acc) = Just rNode
skipPos (MkRegionNode Z _ _ _ _ _ _) yGe _ _ = absurd yGe
skipPos (MkRegionNode (S _) _ _ _ _ _ _) _ _ prf = prf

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
||| over any `TypedFn tenv sigs cenv ph`.
public export
record LoweredProps (ph : Phase) (fg : FnGraph) where
  constructor MkLoweredProps
  allPhaseLegal  : All (\nd => allowedInPhase ph nd.op = True) fg.nodes
  uniqueValues   : NoDupNat (definitionIds fg)
  uniqueRgnIds   : NoDupNat (map (.rgnId) fg.regions)
  rootIsZero     : fg.root = 0
  rootWellFormed : (rn : RegionNode **
                     (lookupRegion fg.root fg.regions = Just rn,
                      rn.parent = Nothing,
                      rn.kind = RgnFnBody))

rootShape : (ps : List BlockArg) -> (xs : List SpineItem) -> (tm : UOpId) ->
            let root = regionFromSpine 0 Nothing RgnFnBody ps xs tm
            in (root.rgnId = 0, root.parent = Nothing, root.kind = RgnFnBody)
rootShape ps xs tm with (splitSpine xs)
  _ | (_, _) = (Refl, Refl, Refl)

0 complete : {st : BuildState} -> StepPost ph UOp.Arena.initBuild st ->
           NoDupNat (map (.nodeId) (reverse st.nodesRev) ++ argumentIds (reverse st.rgnsRev))
complete p =
  let result = p.supply [] (Supply [] NDNil)
  in rewrite sym (appendNilRightNeutral (map (.nodeId) (reverse st.nodesRev) ++ argumentIds (reverse st.rgnsRev))) in
     result.distinct

public export
0 lowerToArenaSound : {ph : Phase} -> (fn : TypedFn tenv sigs cenv ph) -> LoweredProps ph (lowerToArena fn)
lowerToArenaSound (MkTypedFn fnName params retTy body)
    with (allocParamsEnv params (enterRegionState UOp.Arena.initBuild)) proof eq1
  _ | (pIds, pEnv, st1)
      with (lowerRegionBody 0 ENil ENil pEnv [] body st1) proof eq2
    _ | (bStmts, bTerm, MkBuildState nn2 nr2 ns2 rs2 sc2) =
        let 0 s1 : Progress ph (enterRegionState UOp.Arena.initBuild) st1 (\stack => pending pIds stack) = givenArgs {env = pEnv} eq1 $
                 stepAllocParamsEnv params (enterRegionState UOp.Arena.initBuild)
                   (stepEnterRgn UOp.Arena.initBuild (initBuildInv ph))
            0 s2 : StepPost ph st1 (MkBuildState nn2 nr2 ns2 rs2 sc2) = rewrite sym (tripleTrd eq2) in
                 stepLowerRegion 0 ENil ENil pEnv [] body st1 s1.inv1
            0 bodyStep = stepComp s1 s2
            0 sWrap = stepWrapRegion UOp.Arena.initBuild (initBuildInv ph) (MkBuildState nn2 nr2 ns2 rs2 sc2) pIds bodyStep Nothing RgnFnBody bStmts bTerm
            0 ge1 : All (\rn => LTE 1 rn.rgnId) rs2 = rewrite bodyStep.rgnsSplit in rewrite appendNilRightNeutral bodyStep.addedRgns in bodyStep.addedGe
            0 origin = rootShape pIds bStmts bTerm
        in MkLoweredProps
             (allReverse sWrap.inv1.nodesOk)
             (complete sWrap)
             (rewrite mapReverse (.rgnId) (regionFromSpine 0 Nothing RgnFnBody pIds bStmts bTerm :: rs2) in noDupReverse sWrap.inv1.rgnNoDup)
             Refl
             (regionFromSpine 0 Nothing RgnFnBody pIds bStmts bTerm **
               (lookupRegionZeroSkipsPos (regionFromSpine 0 Nothing RgnFnBody pIds bStmts bTerm) (fst origin) rs2 ge1, fst (snd origin), snd (snd origin)))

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
valToConstSound (VArray _ _) _ prf = absurd prf
valToConstSound (VF32 _) _ prf = absurd prf
valToConstSound (VF16 _) _ prf = absurd prf
valToConstSound (VBF16 _) _ prf = absurd prf
valToConstSound (VClosure _ _) _ prf = absurd prf
valToConstSound (VMemo _) _ prf = absurd prf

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

||| Universal constant-folding semantic soundness theorem over all `Binding`s.
public export
0 constFoldExprSound : {kc : KnownConst ctx} -> {c : ConstVal} ->
                     KnownMatches kc env ->
                     (e : Binding tenv ctx gctx t) -> (h : Heap) ->
                     constFoldExpr kc e = Just c ->
                     observeBinding e env h = Right (constToVal c)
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
constFoldExprSound {kc} {c} km (EAluDiv op _ v1 v2) _ prf =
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
constFoldExprSound _ (EFieldVal _ _ _ _ _) _ prf = absurd prf
constFoldExprSound _ (ETag _) _ prf = absurd prf
constFoldExprSound _ (EArrayIndex _ _ _) _ prf = absurd prf
constFoldExprSound _ (EArrayView _ _ _ _ _ _) _ prf = absurd prf

public export
0 observeFolded : {0 tenv : TypeEnv} -> {0 ctx : List Ty} -> {0 gctx : GuardCtx} ->
                  (c : ConstVal) -> (eq : constTy c = t) ->
                  (env : Env ctx Val) -> (h : Heap) ->
                  observeBinding (the (Binding tenv ctx gctx t) (rewrite sym eq in EConst c)) env h
                    = Right (constToVal c)
observeFolded _ Refl _ _ = Refl

public export
0 foldBindingSound : {kc : KnownConst ctx} -> {t : Ty} -> KnownMatches kc env ->
                     (e : Binding tenv ctx gctx t) -> (h : Heap) ->
                     observeBinding (foldBinding kc e) env h = observeBinding e env h
foldBindingSound {kc} {t} km e h with (constFoldExpr kc e) proof eq
  _ | Nothing = Refl
  _ | Just c with (decEqTy (constTy c) t)
    _ | No _ = Refl
    _ | Yes same = trans (observeFolded {tenv} {gctx} c same env h) (sym (constFoldExprSound km e h eq))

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

||| Universal theorem: strengthening a binding that does not mention
||| the head variable preserves evaluation identically across all `Heap`s.
public export
0 strengthenBindingSound : (e : Binding tenv (u :: ctx) (shiftGuards gctx) t) -> (e' : Binding tenv ctx gctx t) ->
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
