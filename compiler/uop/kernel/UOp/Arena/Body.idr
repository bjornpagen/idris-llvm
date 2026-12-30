-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked functions, call linking and proof-preserving reuse of unchanged bodies.
module UOp.Arena.Body

import Concurrent.Parallel
import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import UOp.Arena.Declare
import UOp.Arena.Error
import UOp.Arena.Graph
import UOp.Arena.Index
import UOp.Arena.Phase
import UOp.Arena.Scope
import UOp.Arena.Typing
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types

%default total

||| Sealed dense immutable checked body produced exclusively by `checkBody`.
||| Each body retains the schedule of its own graph and its verified calls.

export
data CheckedBody : (0 ph : Phase) -> (0 ds : Declarations) -> Type where
  MkCheckedBody :
    (graph       : FnGraph) ->
    (placement   : Schedule graph) ->
    (subtrees    : ById RegionId SubtreeSpan) ->
    (calls       : List CallDemand) ->
    (argOrdinals : ById UOpId Nat) ->
    CheckedBody ph ds

export
checkedGraph : CheckedBody ph ds -> FnGraph
checkedGraph (MkCheckedBody g _ _ _ _) = g

export
checkedCalls : CheckedBody ph ds -> List CallDemand
checkedCalls (MkCheckedBody _ _ _ cs _) = cs

export
bodyDef : CheckedBody ph ds -> UOpId -> Maybe Definition
bodyDef (MkCheckedBody _ placement _ _ _) = scheduleDef placement

export
bodyNode : CheckedBody ph ds -> UOpId -> Maybe UOpNode
bodyNode (MkCheckedBody _ placement _ _ _) = scheduleNode placement

export
bodyRegion : CheckedBody ph ds -> RegionId -> Maybe RegionNode
bodyRegion (MkCheckedBody _ placement _ _ _) = scheduleRegion placement

export
bodyNodeCount, bodyRegionCount : CheckedBody ph ds -> Nat
bodyNodeCount cb = length (checkedGraph cb).nodes
bodyRegionCount cb = length (checkedGraph cb).regions

export
bodyNodes : CheckedBody ph ds -> List UOpNode
bodyNodes cb = (checkedGraph cb).nodes

export
bodyIsSubtree : CheckedBody ph ds -> (anc, child : RegionId) -> Bool
bodyIsSubtree (MkCheckedBody _ _ subs _ _) anc child = case (atId anc subs, atId child subs) of
  (Just a, Just c) => isSubtreeOf a c
  _                => False

export
bodyScopeVisible : CheckedBody ph ds -> (siteR, ownerR : RegionId) -> Maybe Point
bodyScopeVisible (MkCheckedBody _ placement _ _ _) = scheduleVisible placement

export
bodyHasPosition : CheckedBody ph ds -> UOpId -> Bool
bodyHasPosition (MkCheckedBody _ placement _ _ _) = schedulePosition placement

export
bodyArgOrdinal : CheckedBody ph ds -> UOpId -> Maybe Nat
bodyArgOrdinal (MkCheckedBody _ _ _ _ ords) u = atId u ords

rephaseBody : CheckedBody ph0 ds -> CheckedBody ph1 ds
rephaseBody (MkCheckedBody g placement sub cd ao) =
  MkCheckedBody g placement sub cd ao

0 rephaseGraph : (cb : CheckedBody ph0 ds) -> checkedGraph (rephaseBody {ph1} cb) = checkedGraph cb
rephaseGraph (MkCheckedBody _ _ _ _ _) = Refl

0 rephaseSubset : {0 ph0, ph1 : Phase} -> {0 ix : Declarations} -> {0 fg : FnGraph} ->
                  Subset (CheckedBody ph0 ix) (\cb => checkedGraph cb = fg) ->
                  Subset (CheckedBody ph1 ix) (\cb => checkedGraph cb = fg)
rephaseSubset (Element cb eq) = Element (rephaseBody cb) (trans (rephaseGraph {ph1} cb) eq)

checkNodeAt : {0 g : FnGraph} -> Phase -> Declarations -> Schedule g -> UOpNode -> Either VerifyError (Maybe CallDemand)
checkNodeAt ph ix placement nd =
  case checkNodeHeader ix placement nd of
    Left err => Left err
    Right (rets, tys) => case checkNodePhase ph nd of
      Left err => Left err
      Right () => nodeDemand ix placement rets nd tys

thenEither : {0 e, a, b : Type} -> Either e a -> (a -> Either e b) -> Either e b
thenEither (Left err) _ = Left err
thenEither (Right x)  k = k x

checkBodyNodes : {0 g : FnGraph} -> Phase -> Declarations -> Schedule g -> List CallDemand -> List UOpNode ->
                 Either VerifyError (List CallDemand)
checkBodyNodes _ _ _ acc [] = Right acc
checkBodyNodes ph ix placement acc (n :: ns) =
  thenEither (checkNodeAt ph ix placement n)
             (\mcd => checkBodyNodes ph ix placement (maybe acc (:: acc) mcd) ns)

finishBody : (ph : Phase) -> Bool -> (ix : Declarations) -> (fg : FnGraph) -> Schedule fg ->
             Bodies -> List CallDemand ->
             Either VerifyError (Subset (CheckedBody ph ix) (\cb => checkedGraph cb = fg))
finishBody ph isPre ix fg placement yields calls =
  case checkRegionTree isPre ix fg placement yields of
    Left err => Left err
    Right spans =>
      Right (Element (MkCheckedBody fg placement (byIdFromPairs spans)
                                    (reverse calls) (argumentOrdinals fg)) Refl)

||| Complete independent structural + type verifier for flat arena graphs.
||| Produces the sealed dense immutable `CheckedBody` paired with the erased
||| witness that its stored graph is the input `fg`.
checkBody : (ph : Phase) -> (ix : Declarations) -> (fg : FnGraph) ->
            Either VerifyError (Subset (CheckedBody ph ix) (\cb => checkedGraph cb = fg))
checkBody ph ix fg =
  case declaredTy ix fg.retTy of
    Left err => Left err
    Right () => case indexSchedule (closureTable ix) fg of
      Left err => Left err
      Right (placement, yields) =>
        case checkRecipeGraph placement fg.nodes of
          Left err => Left err
          Right () =>
            thenEither (checkBodyNodes ph ix placement [] fg.nodes)
                       (finishBody ph (ph == PhPreDefunc) ix fg placement yields)

0 finishBodyUpgradePre : {0 ph0, ph1 : Phase} -> (isPre : Bool) ->
                         (ix : Declarations) -> (fg : FnGraph) ->
                         (placement : Schedule fg) -> (ys : Bodies) -> (calls : List CallDemand) ->
                         {0 sub : Subset (CheckedBody ph0 ix) (\cb => checkedGraph cb = fg)} ->
                         finishBody ph0 isPre ix fg placement ys calls = Right sub ->
                         finishBody ph1 isPre ix fg placement ys calls = Right (rephaseSubset {ph1} sub)
finishBodyUpgradePre isPre ix fg placement ys calls eq with (checkRegionTree isPre ix fg placement ys)
  _ | Left _ = case eq of {}
  _ | Right spans = cong (map (rephaseSubset {ph1})) eq

0 rephaseCalls : (cb : CheckedBody ph0 ds) -> checkedCalls (rephaseBody {ph1} cb) = checkedCalls cb
rephaseCalls (MkCheckedBody _ _ _ _ _) = Refl

export
0 checkBodyOk : (ph : Phase) -> (ds : Declarations) -> CheckedBody ph ds -> Type
checkBodyOk ph ds cb = checkBody ph ds (checkedGraph cb) = Right (Element cb Refl)

carry : PhaseUpgrade ph0 ph1 -> CheckedBody ph0 ds -> CheckedBody ph1 ds
carry (UpgradeRefl _) cb = cb
carry UpgradeArrays cb = rephaseBody cb
carry UpgradeTRMC cb = rephaseBody cb
carry UpgradeFrames cb = rephaseBody cb

0 carryEq : (up : PhaseUpgrade ph0 ph1) -> (cb : CheckedBody ph0 ds) -> carry up cb = rephaseBody {ph1} cb
carryEq (UpgradeRefl _) (MkCheckedBody _ _ _ _ _) = Refl
carryEq UpgradeArrays cb = Refl
carryEq UpgradeTRMC cb = Refl
carryEq UpgradeFrames cb = Refl

0 carriedGraph : (up : PhaseUpgrade ph0 ph1) -> (cb : CheckedBody ph0 ds) -> checkedGraph (carry up cb) = checkedGraph cb
carriedGraph up cb = trans (cong checkedGraph (carryEq up cb)) (rephaseGraph {ph1} cb)

dropVal : Either e a -> Either e ()
dropVal (Left err) = Left err
dropVal (Right _)  = Right ()

-- Only here does a body meet the functions the module has now.
linkCalls : Callees -> (fg : FnGraph) ->
            Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = fg)) ->
            Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = fg))
linkCalls _ fg (Left err) = Left (ErrInFunction fg.fnName err)
linkCalls callees fg (Right (Element cb eq)) =
  case traverse_ (checkCall callees) (checkedCalls cb) of
    Left err => Left (ErrInFunction fg.fnName err)
    Right () => Right (Element cb eq)

checkChecked : (ph : Phase) -> (ds : Declarations) -> Callees -> (fg : FnGraph) ->
               Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = fg))
checkChecked ph ds callees fg = linkCalls callees fg (checkBody ph ds fg)

export
checkDefinition : Phase -> Declarations -> Callees -> FnGraph -> Either VerifyError ()
checkDefinition ph ds callees fg = dropVal (checkChecked ph ds callees fg)

||| A graph with the answer of its own check, worked out at most once. A
||| pass hands back the same function or makes one from a new graph, and a
||| new graph has no answer yet.
export
record Function (0 ph : Phase) (0 ds : Declarations) where
  constructor Holding
  body : FnGraph
  checked : Lazy (Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = body)))
  0 own : Force checked = checkBody ph ds body

export
(.graph) : Function ph ds -> FnGraph
(.graph) f = f.body

export
fresh : {ph : Phase} -> {ds : Declarations} -> FnGraph -> Function ph ds
fresh fg = Holding fg (delay (checkBody ph ds fg)) Refl

export
0 graphsOf : (ph : Phase) -> (ds : Declarations) -> (fs : List FnGraph) -> map (.graph) (map (fresh {ph} {ds}) fs) = fs
graphsOf _ _ [] = Refl
graphsOf ph ds (fg :: rest) = cong (fg ::) (graphsOf ph ds rest)

0 sameResults : {f : a -> Either e ()} -> {g : b -> Either e ()} -> (h : a -> b) ->
                ((x : a) -> f x = g (h x)) -> (xs : List a) -> firstResult f xs = firstResult g (map h xs)
sameResults h same [] = Refl
sameResults {f} h same (x :: xs) with (f x) proof fx
  _ | Left _ = rewrite sym (same x) in rewrite fx in Refl
  _ | Right () = rewrite sym (same x) in rewrite fx in sameResults h same xs

0 checkCheckedBodyOk : {0 ph : Phase} -> {0 ds : Declarations} -> {0 callees : Callees} ->
                       {0 fg : FnGraph} -> {0 sub : Subset (CheckedBody ph ds) (\cb => checkedGraph cb = fg)} ->
                       checkChecked ph ds callees fg = Right sub ->
                       checkBodyOk ph ds sub.fst
checkCheckedBodyOk {sub = Element cb Refl} eq with (checkBody ph ds (checkedGraph cb))
  _ | Left _ = case eq of {}
  _ | Right (Element cb' eq') with (traverse_ (checkCall callees) (checkedCalls cb'))
    _ | Left _ = case eq of {}
    _ | Right () = eq

0 linkCallsBodyOk : {0 ph : Phase} -> {0 ds : Declarations} -> {0 callees : Callees} ->
                    (f : Function ph ds) ->
                    {0 sub : Subset (CheckedBody ph ds) (\cb => checkedGraph cb = f.body)} ->
                    linkCalls callees f.body f.checked = Right sub ->
                    checkBodyOk ph ds sub.fst
linkCallsBodyOk (Holding fg chk own) eq =
  checkCheckedBodyOk (replace {p = \r => linkCalls callees fg r = Right sub} own eq)

0 checkCallOnlyOk : {0 ph : Phase} -> {0 ds : Declarations} -> {0 callees : Callees} ->
                    (cb : CheckedBody ph ds) ->
                    checkBodyOk ph ds cb ->
                    traverse_ (checkCall callees) (checkedCalls cb) = Right () ->
                    checkDefinition ph ds callees (checkedGraph cb) = Right ()
checkCallOnlyOk cb bodyOk callsOk =
  rewrite bodyOk in rewrite callsOk in Refl

0 consHead : {0 u, v : FnGraph} -> {0 us, vs : List FnGraph} -> (u :: us) = (v :: vs) -> u = v
consHead Refl = Refl

0 consTail : {0 u, v : FnGraph} -> {0 us, vs : List FnGraph} -> (u :: us) = (v :: vs) -> us = vs
consTail Refl = Refl

0 firstResultCons : {0 pred : a -> Either e ()} -> {0 x : a} -> {0 xs : List a} ->
                    pred x = Right () -> firstResult pred xs = Right () ->
                    firstResult pred (x :: xs) = Right ()
firstResultCons hx hxs = rewrite hx in hxs

0 CheckedRows : {0 a : Type} -> {0 ph : Phase} -> {0 ds : Declarations} ->
                (proj : a -> FnGraph) ->
                ((x : a) -> Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = proj x))) ->
                List a -> List (CheckedBody ph ds) -> Type
CheckedRows proj f xs ys =
  (map checkedGraph ys = map proj xs, All (checkBodyOk ph ds) ys,
   firstResult (\x => dropVal (f x)) xs = Right ())

-- Check in source order and stop at the first error. Only the reversed
-- bodies accumulate at runtime. The erased proof extends any checked suffix.
collectChecked : {0 a : Type} -> {0 ph : Phase} -> {0 ds : Declarations} -> {0 proj : a -> FnGraph} ->
                 (f : (x : a) -> Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = proj x))) ->
                 (0 elemOk : (x : a) -> {0 sub : Subset (CheckedBody ph ds) (\cb => checkedGraph cb = proj x)} ->
                             f x = Right sub -> checkBodyOk ph ds sub.fst) ->
                 (xs : List a) -> Either VerifyError (Subset (List (CheckedBody ph ds)) (CheckedRows proj f xs))
collectChecked f elemOk xs = go xs [] (\_, suffix => suffix)
  where
    go : (rest : List a) -> (rev : List (CheckedBody ph ds)) ->
         (0 finish : (zs : List (CheckedBody ph ds)) ->
                     CheckedRows proj f rest zs -> CheckedRows proj f xs (reverseOnto zs rev)) ->
         Either VerifyError (Subset (List (CheckedBody ph ds)) (CheckedRows proj f xs))
    go [] rev finish = Right (Element (reverseOnto [] rev) (finish [] (Refl, [], Refl)))
    go (x :: rest) rev finish with (f x) proof hx
      _ | Left err = Left err
      _ | Right (Element y eq) =
        go rest (y :: rev) (\zs, ok => finish (y :: zs)
          (cong2 (::) eq (fst ok), elemOk x hx :: fst (snd ok),
           snd (snd ok)))

0 noHead : {0 x : FnGraph} -> {0 xs : List FnGraph} -> [] = (x :: xs) -> Void
noHead Refl impossible

0 mapId : (zs : List FnGraph) -> map (\x => x) zs = zs
mapId [] = Refl
mapId (z :: zs) = cong (z ::) (mapId zs)

||| Linkage-only row alignment (kept, replaced, dropped, or appended functions).
||| Cannot by itself construct a `Revision` or `BodyLaw`.
public export
data DeltaRow : (0 before, after : List FnGraph) -> Type where
  DeltaNil     : DeltaRow [] []
  DeltaKeep    : {0 f : FnGraph} -> DeltaRow xs ys -> DeltaRow (f :: xs) (f :: ys)
  DeltaReplace : {0 f, g : FnGraph} -> DeltaRow xs ys -> DeltaRow (f :: xs) (g :: ys)
  DeltaDrop    : {0 f : FnGraph} -> DeltaRow xs ys -> DeltaRow (f :: xs) ys
  DeltaAdd     : {0 added : List FnGraph} -> DeltaRow [] added

export
identityDelta : (fs : List FnGraph) -> DeltaRow fs fs
identityDelta [] = DeltaNil
identityDelta (_ :: fs) = DeltaKeep (identityDelta fs)

export
appendDelta : DeltaRow xs ys -> DeltaRow xs (ys ++ extra)
appendDelta DeltaNil = DeltaAdd
appendDelta (DeltaKeep rest) = DeltaKeep (appendDelta rest)
appendDelta (DeltaReplace rest) = DeltaReplace (appendDelta rest)
appendDelta (DeltaDrop rest) = DeltaDrop (appendDelta rest)
appendDelta DeltaAdd = DeltaAdd

export
composeDelta : DeltaRow xs ys -> DeltaRow ys zs -> DeltaRow xs zs
composeDelta DeltaNil DeltaNil = DeltaNil
composeDelta DeltaNil DeltaAdd = DeltaAdd
composeDelta (DeltaDrop a) b = DeltaDrop (composeDelta a b)
composeDelta (DeltaKeep a) (DeltaKeep b) = DeltaKeep (composeDelta a b)
composeDelta (DeltaKeep a) (DeltaReplace b) = DeltaReplace (composeDelta a b)
composeDelta (DeltaKeep a) (DeltaDrop b) = DeltaDrop (composeDelta a b)
composeDelta (DeltaReplace a) (DeltaKeep b) = DeltaReplace (composeDelta a b)
composeDelta (DeltaReplace a) (DeltaReplace b) = DeltaReplace (composeDelta a b)
composeDelta (DeltaReplace a) (DeltaDrop b) = DeltaDrop (composeDelta a b)
composeDelta DeltaAdd _ = DeltaAdd

0 firstResultHead : {0 pred : a -> Either e ()} -> {0 x : a} -> {0 xs : List a} ->
                    firstResult pred (x :: xs) = Right () -> pred x = Right ()
firstResultHead {pred} {x} eq with (pred x)
  _ | Left _ = case eq of {}
  _ | Right () = Refl

0 firstResultTail : {0 pred : a -> Either e ()} -> {0 x : a} -> {0 xs : List a} ->
                    firstResult pred (x :: xs) = Right () -> firstResult pred xs = Right ()
firstResultTail {pred} {x} eq with (pred x)
  _ | Left _ = case eq of {}
  _ | Right () = eq

0 checkNodeAtMono : {0 g : FnGraph} -> {0 ph0, ph1 : Phase} -> {0 okNode : UOpNode -> Bool} ->
                    (0 phaseMono : (nd : UOpNode) -> okNode nd = True ->
                                   checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()) ->
                    (ix : Declarations) -> (placement : Schedule g) -> (nd : UOpNode) ->
                    {0 mcd : Maybe CallDemand} ->
                    okNode nd = True ->
                    checkNodeAt ph0 ix placement nd = Right mcd ->
                    checkNodeAt ph1 ix placement nd = Right mcd
checkNodeAtMono phaseMono ix placement nd ok eq with (checkNodeHeader ix placement nd)
  _ | Left _ = case eq of {}
  _ | Right (rets, tys) with (checkNodePhase ph0 nd) proof p0
    _ | Left _ = case eq of {}
    _ | Right () = rewrite phaseMono nd ok p0 in eq

0 thenEitherRight : {0 e, a, b : Type} -> {0 x : a} -> {0 y : b} ->
                    (r : Either e a) -> (0 _ : r = Right x) ->
                    (k : a -> Either e b) -> (0 _ : k x = Right y) ->
                    thenEither r k = Right y
thenEitherRight _ Refl _ hk = hk

0 checkBodyNodesMono : {0 g : FnGraph} -> {0 ph0, ph1 : Phase} -> {0 okNode : UOpNode -> Bool} ->
                       (0 phaseMono : (nd : UOpNode) -> okNode nd = True ->
                                      checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()) ->
                       (ix : Declarations) -> (placement : Schedule g) -> (acc : List CallDemand) -> (ns : List UOpNode) ->
                       {0 cs : List CallDemand} ->
                       allNodesOk okNode ns = True ->
                       checkBodyNodes ph0 ix placement acc ns = Right cs ->
                       checkBodyNodes ph1 ix placement acc ns = Right cs
checkBodyNodesMono _ _ _ _ [] _ eq = eq
checkBodyNodesMono {ph0} {ph1} {okNode} phaseMono ix placement acc (n :: ns) ok eq
  with (okNode n) proof hn
  _ | False = case ok of {}
  _ | True  with (checkNodeAt ph0 ix placement n) proof h0
    _ | Left _ = case eq of {}
    _ | Right mcd =
      thenEitherRight {e = VerifyError} {a = Maybe CallDemand} {b = List CallDemand}
        (checkNodeAt ph1 ix placement n)
        (checkNodeAtMono {ph0} {ph1} {okNode} {mcd} phaseMono ix placement n hn h0)
        (\m => checkBodyNodes ph1 ix placement (maybe acc (:: acc) m) ns)
        (checkBodyNodesMono {ph0} {ph1} {okNode} phaseMono ix placement (maybe acc (:: acc) mcd) ns ok eq)

0 checkBodyMono : {0 ph0, ph1 : Phase} -> {0 okNode : UOpNode -> Bool} ->
                  (0 phaseMono : (nd : UOpNode) -> okNode nd = True ->
                                 checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()) ->
                  (0 preEq : (ph0 == PhPreDefunc) = (ph1 == PhPreDefunc)) ->
                  (ix : Declarations) -> (fg : FnGraph) ->
                  {0 sub : Subset (CheckedBody ph0 ix) (\cb => checkedGraph cb = fg)} ->
                  allNodesOk okNode fg.nodes = True ->
                  checkBody ph0 ix fg = Right sub ->
                  checkBody ph1 ix fg = Right (rephaseSubset {ph1} sub)
checkBodyMono {ph0} {ph1} {okNode} phaseMono preEq ix fg {sub} ok eq with (declaredTy ix fg.retTy)
  _ | Left _ = case eq of {}
  _ | Right () with (indexSchedule (closureTable ix) fg)
    _ | Left _ = case eq of {}
    _ | Right (placement, yields) with (checkRecipeGraph placement fg.nodes)
      _ | Left _ = case eq of {}
      _ | Right () with (checkBodyNodes ph0 ix placement [] fg.nodes) proof hNodes
        _ | Left _ = case eq of {}
        _ | Right calls =
          thenEitherRight {e = VerifyError} {a = List CallDemand} {b = Subset (CheckedBody ph1 ix) (\cb => checkedGraph cb = fg)}
            (checkBodyNodes ph1 ix placement [] fg.nodes)
            (checkBodyNodesMono {ph0} {ph1} {okNode} {cs = calls} phaseMono ix placement [] fg.nodes ok hNodes)
            (\cs => finishBody ph1 (ph1 == PhPreDefunc) ix fg placement yields cs)
            (replace {p = \isP => finishBody ph1 isP ix fg placement yields calls = Right (rephaseSubset {ph1} sub)}
               preEq (finishBodyUpgradePre {ph0} {ph1} (ph0 == PhPreDefunc) ix fg placement yields calls {sub} eq))

0 checkBodyMonoOk : {0 ph0, ph1 : Phase} -> {0 okNode : UOpNode -> Bool} ->
                    (0 phaseMono : (nd : UOpNode) -> okNode nd = True ->
                                   checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()) ->
                    (0 preEq : (ph0 == PhPreDefunc) = (ph1 == PhPreDefunc)) ->
                    {0 ds : Declarations} -> (cb : CheckedBody ph0 ds) ->
                    allNodesOk okNode (checkedGraph cb).nodes = True ->
                    checkBodyOk ph0 ds cb ->
                    checkBodyOk ph1 ds (rephaseBody {ph1} cb)
checkBodyMonoOk {ph0} {ph1} {okNode} phaseMono preEq cb@(MkCheckedBody _ _ _ _ _) ok hOk =
  checkBodyMono {ph0} {ph1} {okNode} phaseMono preEq ds (checkedGraph cb) ok hOk

0 checkDefinitionMono : {0 ph0, ph1 : Phase} -> {0 okNode : UOpNode -> Bool} ->
                        (0 phaseMono : (nd : UOpNode) -> okNode nd = True ->
                                       checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()) ->
                        (0 preEq : (ph0 == PhPreDefunc) = (ph1 == PhPreDefunc)) ->
                        {0 ds : Declarations} -> {0 callees : Callees} ->
                        (fg : FnGraph) ->
                        allNodesOk okNode fg.nodes = True ->
                        checkDefinition ph0 ds callees fg = Right () ->
                        checkDefinition ph1 ds callees fg = Right ()
checkDefinitionMono {ph0} {ph1} {okNode} phaseMono preEq {ds} {callees} fg ok eq with (checkBody ph0 ds fg) proof b0
  _ | Left _ = case eq of {}
  _ | Right (Element cb eqG) with (traverse_ (checkCall callees) (checkedCalls cb)) proof c0
    _ | Left _ = case eq of {}
    _ | Right () =
      step (checkBody ph1 ds fg)
           (checkBodyMono {ph0} {ph1} {okNode} {sub = Element cb eqG} phaseMono preEq ds fg ok b0)
      where
        0 step : (b1 : Either VerifyError (Subset (CheckedBody ph1 ds) (\cb' => checkedGraph cb' = fg))) ->
                 b1 = Right (rephaseSubset {ph1} (Element cb eqG)) ->
                 dropVal (linkCalls callees fg b1) = Right ()
        step _ Refl =
          rewrite rephaseCalls {ph1} cb in
          rewrite c0 in Refl

export
record DeltaTransition (0 ph0, ph1 : Phase) where
  constructor MkDeltaTransition
  0 declareMono : {0 imports : RustRegistry} -> {0 sums : SumRows} -> {0 closures : ClosEnv} -> {0 ds : Declarations} ->
                  declare ph0 imports sums closures = Right ds ->
                  declare ph1 imports sums closures = Right ds
  canCarry      : {0 ds : Declarations} -> CheckedBody ph0 ds -> Bool
  carryBody     : {0 ds : Declarations} -> CheckedBody ph0 ds -> CheckedBody ph1 ds
  0 carryGraph  : {0 ds : Declarations} -> (cb : CheckedBody ph0 ds) -> checkedGraph (carryBody cb) = checkedGraph cb
  0 carryCalls  : {0 ds : Declarations} -> (cb : CheckedBody ph0 ds) -> checkedCalls (carryBody cb) = checkedCalls cb
  0 carryBodyOk : {0 ds : Declarations} -> (cb : CheckedBody ph0 ds) ->
                  canCarry cb = True -> checkBodyOk ph0 ds cb -> checkBodyOk ph1 ds (carryBody cb)
  0 carryDefOk  : {0 ds : Declarations} -> {0 callees : Callees} -> (cb : CheckedBody ph0 ds) ->
                  canCarry cb = True ->
                  checkDefinition ph0 ds callees (checkedGraph cb) = Right () ->
                  checkDefinition ph1 ds callees (checkedGraph cb) = Right ()

export
upgradeTransition : {0 ph0, ph1 : Phase} -> PhaseUpgrade ph0 ph1 -> DeltaTransition ph0 ph1
upgradeTransition {ph0} {ph1} up = MkDeltaTransition
  (declareUpgrade up)
  (const True)
  (carry up)
  (carriedGraph up)
  (\cb => trans (cong checkedCalls (carryEq up cb)) (rephaseCalls {ph1} cb))
  (\cb, _, ok => rewrite carryEq up cb in
                 checkBodyMonoOk {ph0} {ph1} {okNode = const True} (\nd, _ => checkNodePhaseUpgrade up nd) (isPreUpgrade up) cb
                   (allTrueNodes (checkedGraph cb).nodes) ok)
  (\cb, _, ok => checkDefinitionMono {ph0} {ph1} {okNode = const True} (\nd, _ => checkNodePhaseUpgrade up nd) (isPreUpgrade up)
                   (checkedGraph cb) (allTrueNodes (checkedGraph cb).nodes) ok)

export
memoryTransition : DeltaTransition PhPostArrays PhPostMemory
memoryTransition = MkDeltaTransition
  declareMemoryMono
  (\cb => allMemoFreeNodes (checkedGraph cb).nodes)
  (rephaseBody {ph1 = PhPostMemory})
  (rephaseGraph {ph1 = PhPostMemory})
  (rephaseCalls {ph1 = PhPostMemory})
  (checkBodyMonoOk {okNode = isMemoFreeOp . (.op)} checkNodePhaseMemoryMono Refl)
  (\cb, mf, ok => checkDefinitionMono {okNode = isMemoFreeOp . (.op)} checkNodePhaseMemoryMono Refl
                    (checkedGraph cb) mf ok)

export
0 transitionDeclares : {0 imports : RustRegistry} -> {0 sums : SumRows} -> {0 closures : ClosEnv} ->
                       {0 ds : Declarations} -> DeltaTransition ph0 ph1 ->
                       declare ph0 imports sums closures = Right ds ->
                       declare ph1 imports sums closures = Right ds
transitionDeclares tr = tr.declareMono

||| Reusing a body's calls requires the exact same callee table.
public export
data CallCheck : (0 old, new : Callees) -> Type where
  RecheckCalls : CallCheck old new
  KeepCalls : (0 same : new = old) -> CallCheck old new

recheckOne : {ph1 : Phase} -> (ds : Declarations) -> (newCallees : Callees) ->
             (g : FnGraph) -> {0 ys : List FnGraph} ->
             (verifyTail : Lazy (Either VerifyError (Subset (List (CheckedBody ph1 ds))
               (\out => (map UOp.Arena.Body.checkedGraph out = ys,
                         All (checkBodyOk ph1 ds) out,
                         firstResult (checkDefinition ph1 ds newCallees) ys = Right ()))))) ->
             Either VerifyError (Subset (List (CheckedBody ph1 ds))
               (\out => (map UOp.Arena.Body.checkedGraph out = g :: ys,
                         All (checkBodyOk ph1 ds) out,
                         firstResult (checkDefinition ph1 ds newCallees) (g :: ys) = Right ())))
recheckOne ds newCallees g verifyTail with (checkChecked ph1 ds newCallees g) proof hChk
  _ | Left err = Left err
  _ | Right (Element cb gEq) =
        case verifyTail of
          Left err => Left err
          Right (Element out outPrf) =>
            let 0 headOk : checkBodyOk ph1 ds cb
                headOk = checkCheckedBodyOk hChk
            in Right (Element (cb :: out) (cong2 (::) gEq (fst outPrf), headOk :: fst (snd outPrf), snd (snd outPrf)))

export
verifyDeltaWith : {0 ph0 : Phase} -> {ph1 : Phase} -> (tr : DeltaTransition ph0 ph1) ->
                  (ds : Declarations) -> (0 oldCallees : Callees) -> (newCallees : Callees) ->
                  (sameCallees : CallCheck oldCallees newCallees) ->
                  {0 xs : List FnGraph} -> (ys : List FnGraph) ->
                  DeltaRow xs ys ->
                  (old : List (CheckedBody ph0 ds)) ->
                  (0 oldEq : map UOp.Arena.Body.checkedGraph old = xs) ->
                  (0 oldOk : All (checkBodyOk ph0 ds) old) ->
                  (0 oldChecks : firstResult (checkDefinition ph0 ds oldCallees) xs = Right ()) ->
                  Either VerifyError (Subset (List (CheckedBody ph1 ds))
                    (\out => (map UOp.Arena.Body.checkedGraph out = ys,
                              All (checkBodyOk ph1 ds) out,
                              firstResult (checkDefinition ph1 ds newCallees) ys = Right ())))
verifyDeltaWith _ _ _ _ _ [] DeltaNil _ _ _ _ = Right (Element [] (Refl, [], Refl))
verifyDeltaWith tr ds oldCallees newCallees sameC ys (DeltaDrop rest) (_ :: old) oldEq (_ :: oldOk) oldChecks =
  verifyDeltaWith tr ds oldCallees newCallees sameC ys rest old (consTail oldEq) oldOk (firstResultTail oldChecks)
verifyDeltaWith tr ds oldCallees newCallees sameC (f :: ys) (DeltaKeep rest) (cb :: old) oldEq (ok :: oldOk) oldChecks
  with (tr.canCarry cb) proof carryOk
  _ | False = recheckOne ds newCallees f (verifyDeltaWith tr ds oldCallees newCallees sameC ys rest old (consTail oldEq) oldOk (firstResultTail oldChecks))
  _ | True  = keepCarried sameC
  where
    finishKept :
      (0 headDef : checkDefinition ph1 ds newCallees f = Right ()) ->
      Either VerifyError (Subset (List (CheckedBody ph1 ds))
        (\out => (map UOp.Arena.Body.checkedGraph out = f :: ys,
                  All (checkBodyOk ph1 ds) out,
                  firstResult (checkDefinition ph1 ds newCallees) (f :: ys) = Right ())))
    finishKept headDef =
      let 0 cb'Ok : checkBodyOk ph1 ds (tr.carryBody cb)
          cb'Ok = tr.carryBodyOk cb carryOk ok
      in case verifyDeltaWith tr ds oldCallees newCallees sameC ys rest old (consTail oldEq) oldOk (firstResultTail oldChecks) of
           Left err => Left err
           Right (Element out outPrf) =>
             let 0 headEq : (checkedGraph (tr.carryBody cb) = f)
                 headEq = trans (tr.carryGraph cb) (consHead oldEq)
             in Right (Element (tr.carryBody cb :: out)
                  (cong2 (::) headEq (fst outPrf),
                   cb'Ok :: fst (snd outPrf),
                   firstResultCons {pred = checkDefinition ph1 ds newCallees} {xs = ys} headDef (snd (snd outPrf))))

    keepCheckCalls :
      Either VerifyError (Subset (List (CheckedBody ph1 ds))
        (\out => (map UOp.Arena.Body.checkedGraph out = f :: ys,
                  All (checkBodyOk ph1 ds) out,
                  firstResult (checkDefinition ph1 ds newCallees) (f :: ys) = Right ())))
    keepCheckCalls with (traverse_ (checkCall newCallees) (checkedCalls cb)) proof callsOk
      _ | Left err = Left (ErrInFunction (checkedGraph cb).fnName err)
      _ | Right () =
            let 0 cb'Ok : checkBodyOk ph1 ds (tr.carryBody cb)
                cb'Ok = tr.carryBodyOk cb carryOk ok
                0 headEq : (checkedGraph (tr.carryBody cb) = f)
                headEq = trans (tr.carryGraph cb) (consHead oldEq)
                0 headDef : (checkDefinition ph1 ds newCallees f = Right ())
                headDef = replace {p = \g => checkDefinition ph1 ds newCallees g = Right ()} headEq
                            (checkCallOnlyOk (tr.carryBody cb) cb'Ok (rewrite tr.carryCalls cb in callsOk))
            in finishKept headDef

    keepCarried :
      CallCheck oldCallees newCallees ->
      Either VerifyError (Subset (List (CheckedBody ph1 ds))
        (\out => (map UOp.Arena.Body.checkedGraph out = f :: ys,
                  All (checkBodyOk ph1 ds) out,
                  firstResult (checkDefinition ph1 ds newCallees) (f :: ys) = Right ())))
    keepCarried (KeepCalls cEq) =
      let 0 headOld : (checkDefinition ph0 ds oldCallees (checkedGraph cb) = Right ())
          headOld = replace {p = \g => checkDefinition ph0 ds oldCallees g = Right ()}
                      (sym (consHead oldEq)) (firstResultHead {pred = checkDefinition ph0 ds oldCallees} oldChecks)
          0 headDef : (checkDefinition ph1 ds newCallees f = Right ())
          headDef = rewrite cEq in
                    replace {p = \g => checkDefinition ph1 ds oldCallees g = Right ()}
                      (consHead oldEq) (tr.carryDefOk cb carryOk headOld)
      in finishKept headDef
    keepCarried RecheckCalls = keepCheckCalls
verifyDeltaWith tr ds oldCallees newCallees sameC (g :: ys) (DeltaReplace rest) (_ :: old) oldEq (_ :: oldOk) oldChecks =
  recheckOne ds newCallees g (verifyDeltaWith tr ds oldCallees newCallees sameC ys rest old (consTail oldEq) oldOk (firstResultTail oldChecks))
verifyDeltaWith _ ds _ newCallees _ added DeltaAdd _ _ _ _
  with (collectChecked {proj = \x => x} (checkChecked ph1 ds newCallees) (\_, h => checkCheckedBodyOk h) added)
  _ | Left err = Left err
  _ | Right (Element cbs ok) = Right (Element cbs (trans (fst ok) (mapId added), snd ok))
verifyDeltaWith _ _ _ _ _ _ (DeltaKeep _) [] oldEq _ _ = void (noHead oldEq)
verifyDeltaWith _ _ _ _ _ _ (DeltaReplace _) [] oldEq _ _ = void (noHead oldEq)
verifyDeltaWith _ _ _ _ _ _ (DeltaDrop _) [] oldEq _ _ = void (noHead oldEq)

||| The checked rows have exactly these graphs and all their calls resolve.
public export
0 VerifiedRows : (ph : Phase) -> (ds : Declarations) -> Callees ->
                 List FnGraph -> List (CheckedBody ph ds) -> Type
VerifiedRows ph ds callees fs cbs =
  (map checkedGraph cbs = fs, All (checkBodyOk ph ds) cbs,
   firstResult (checkDefinition ph ds callees) fs = Right ())

export
checkGraphs : (ph : Phase) -> (ds : Declarations) -> (callees : Callees) -> (fs : List FnGraph) ->
              Either VerifyError (Subset (List (CheckedBody ph ds)) (VerifiedRows ph ds callees fs))
checkGraphs ph ds callees fs =
  case collectChecked {proj = \x => x} (checkChecked ph ds callees) (\_, h => checkCheckedBodyOk h) fs of
    Left err => Left err
    Right (Element cbs ok) => Right (Element cbs (trans (fst ok) (mapId fs), snd ok))

export
checkFunctions : (callees : Callees) -> (fs : List (Function ph ds)) ->
                 Either VerifyError (Subset (List (CheckedBody ph ds))
                                            (VerifiedRows ph ds callees (map (.graph) fs)))
checkFunctions callees fs =
  case collectChecked {proj = (.graph)} (\f => linkCalls callees f.body f.checked) linkCallsBodyOk fs of
    Left err => Left err
    Right (Element cbs ok) =>
      Right (Element cbs (fst ok, fst (snd ok),
        trans (sym (sameResults (.graph) (\(Holding fg _ own) => cong (\r => dropVal (linkCalls callees fg r)) own) fs))
          (snd (snd ok))))
