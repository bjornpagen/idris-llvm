-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep.Promotion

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
import Linear.ST
import UOp.Bits
import UOp.ExtSym
import UOp.Proofs.Eval
import UOp.Pass.Sweep.Index
import UOp.Pass.STTables
import UOp.Pass.Layout
import UOp.Pass.Inline.Graph
import UOp.TargetProofs

%hide Prelude.(>>)
%hide UOp.Arena.before
%default total

public export
isAllowedSum : NatMap () -> Nat -> Bool
isAllowedSum tbl sid = isJust (nmLookup sid tbl)

public export
0 SumEntryPromoClosed : (0 allowed : NatMap ()) -> (0 mod : UIRModule) -> (0 sid : Nat) -> Type
SumEntryPromoClosed allowed mod sid =
  (ctors : List (List Ty) ** deps : List Nat **
    ( Elem (sid, ctors) mod.sums
    , promotionDependencies (MkSumMeta sid ctors False) = Just deps
    , All (\dep => isAllowedSum allowed dep = True) deps ))

public export
0 NoUniqueArg : (0 allowed : NatMap ()) -> FnGraph -> Type
NoUniqueArg allowed fg =
  isUniqueIdentityFn fg = False ->
  All (\r => All (\a => a.argMode = Unique -> (sid : Nat) -> a.argTy = TSum sid -> isAllowedSum allowed sid = False) r.args) fg.regions

public export
record ClosedPromoSums (0 mod : UIRModule) (0 allowed : NatMap ()) where
  constructor MkClosedPromoSums
  0 sumsClosed : MapAll (\sid, _ => SumEntryPromoClosed allowed mod sid) allowed
  0 noUnique   : All (NoUniqueArg allowed) mod.fns

export
0 lookupClosedPromoSum : {0 mod : UIRModule} -> {0 allowed : NatMap ()} ->
                         ClosedPromoSums mod allowed -> (sid : Nat) ->
                         isAllowedSum allowed sid = True -> SumEntryPromoClosed allowed mod sid
lookupClosedPromoSum closed sid ok with (nmLookup sid allowed) proof lk
  _ | Nothing = absurd ok
  _ | Just () = nmAt sid () allowed closed.sumsClosed lk

-- Retain the entry's exact place in the producer's schedule. The same index
-- selects rewrites and decides which operands are already available.
public export
record PromoSlot (0 order : List UOpId) where
  constructor ScheduledAt
  item : UOpId
  position : Nat
  0 rest : List UOpId
  0 here : SuffixAt order position (item :: rest)

public export
promotedMapOf : (order : List UOpId) -> NatMap (PromoSlot order)
promotedMapOf order = number 0 order Start
  where
    number : (n : Nat) -> (us : List UOpId) -> (0 at : SuffixAt order n us) -> NatMap (PromoSlot order)
    number _ [] _ = NLeaf
    number n (u :: us) at = nmInsert u.ordinal (ScheduledAt u n us at) (number (S n) us (Next at))

public export
promoItem : NatMap (PromoSlot order) -> UOpId -> Maybe UOpId
promoItem tbl u = map (.item) (nmLookup u.ordinal tbl)

public export
data NodePromoRel : {0 order : List UOpId} -> (0 allowed : NatMap ()) -> (0 promoted : NatMap (PromoSlot order)) ->
                    UOpNode -> UOpNode -> Type where
  PromoUnchanged : (0 notPromoted : promoItem promoted nd.nodeId = Nothing) ->
                   NodePromoRel allowed promoted nd nd
  PromoFreshToStatic : (0 sid, cid : Nat) ->
                       (0 isFresh : nd.instr = InstCon sid cid FreshCell) ->
                       (0 sumOk : isAllowedSum allowed sid = True) ->
                       (0 inPromoted : promoItem promoted nd.nodeId = Just nd.nodeId) ->
                       (0 exactAfter : nd' = (mkStmtNode nd.nodeId (TSum sid) nd.home nd.src (InstCon sid cid StaticCell)).node) ->
                       NodePromoRel allowed promoted nd nd'

-- Replacing a fresh allocation can only change its storage class.
export
0 promoNodeInterface : {0 promoted : NatMap (PromoSlot order)} -> NodePromoRel allowed promoted nd nd' ->
                       (nd'.nodeId, nd'.home, nd'.src, nd'.ty) = (nd.nodeId, nd.home, nd.src, nd.ty)
promoNodeInterface (PromoUnchanged _) = Refl
promoNodeInterface {nd} (PromoFreshToStatic sid cid isFresh _ _ exact) =
  let 0 sameTy : (TSum sid = nd.ty)
        = replace {p = \i => pick nd.ty (intrinsicResult i) = nd.ty} isFresh (fixedTy nd)
  in rewrite exact in cong (\ty => (nd.nodeId, nd.home, nd.src, ty)) sameTy

public export
data PromoDepOk : (0 before : FnGraph) -> (0 earlier : List UOpId) -> UOpId -> Type where
  DepImmortal : (0 nd : UOpNode) -> (0 inB : Elem nd before.nodes) ->
                (0 idEq : nd.nodeId = u) -> (0 imm : isImmortalVal nd = True) ->
                PromoDepOk before earlier u
  DepEarlier  : (0 inEarlier : Elem u earlier) -> PromoDepOk before earlier u

public export
data ClosedPromoOrder : (0 allowed : NatMap ()) -> (0 before : FnGraph) ->
                        (0 earlier : List UOpId) -> (0 order : List UOpId) -> Type where
  PromoOrderNil  : ClosedPromoOrder allowed before earlier []
  PromoOrderCons : {0 u : UOpId} -> {0 rest : List UOpId} ->
                   (0 notSeen : Not (Elem u earlier)) ->
                   (0 nd : UOpNode) -> (0 inB : Elem nd before.nodes) -> (0 idEq : nd.nodeId = u) ->
                   (0 sid, cid : Nat) -> (0 isFresh : nd.instr = InstCon sid cid FreshCell) ->
                   (0 sumOk : isAllowedSum allowed sid = True) ->
                   (0 depsOk : All (PromoDepOk before earlier) nd.src) ->
                   ClosedPromoOrder allowed before (u :: earlier) rest ->
                   ClosedPromoOrder allowed before earlier (u :: rest)

export
record FnPromoProof (0 allowed : NatMap ()) (before, after : FnGraph) where
  constructor MkFnPromoProof
  0 order    : List UOpId
  0 sameId   : after.fnId = before.fnId
  0 sameName : after.fnName = before.fnName
  0 sameRet  : after.retTy = before.retTy
  0 sameRoot : after.root = before.root
  0 sameRgns : after.regions = before.regions
  0 nodesRel : All2 (NodePromoRel allowed (promotedMapOf order)) before.nodes after.nodes
  0 orderOk  : ClosedPromoOrder allowed before [] order

0 allNodesUnchanged : {0 allowed : NatMap ()} -> (ns : List UOpNode) ->
                      All2 (NodePromoRel {order = []} allowed NLeaf) ns ns
allNodesUnchanged [] = Nil2
allNodesUnchanged (nd :: rest) = Cons2 (PromoUnchanged Refl) (allNodesUnchanged rest)

export
0 fnPromoRefl : {0 allowed : NatMap ()} -> (0 fg : FnGraph) -> FnPromoProof allowed fg fg
fnPromoRefl fg =
  MkFnPromoProof [] Refl Refl Refl Refl Refl (allNodesUnchanged fg.nodes) PromoOrderNil

export
0 fnPromoSameSig : {0 allowed : NatMap ()} -> {0 before, after : FnGraph} ->
                   (0 prf : FnPromoProof allowed before after) ->
                   graphSignature after = graphSignature before
fnPromoSameSig {before = MkFnGraph _ _ _ _ _ _} {after = MkFnGraph _ _ _ _ _ _} prf =
  let 0 eqId = prf.sameId
      0 eqRet = prf.sameRet
      0 eqRoot = prf.sameRoot
      0 eqRs = prf.sameRgns
  in rewrite eqId in rewrite eqRet in rewrite eqRoot in rewrite eqRs in Refl

0 sameSuffix : SuffixAt xs n ys -> SuffixAt xs n zs -> ys = zs
sameSuffix Start Start = Refl
sameSuffix (Next p) (Next q) = snd (consInjective (sameSuffix p q))

slotOfId : NatMap (PromoSlot order) -> UOpId -> Maybe Nat
slotOfId slots u = map (.position) (nmLookup u.ordinal slots)

-- The prefix is erased. Crossing its boundary both introduces the new
-- operand and records that its position can never be admitted again.
record PromoCursor (0 order, earlier : List UOpId) where
  constructor AtPromotion
  slots : NatMap (PromoSlot order)
  next : Nat
  0 available : (s : PromoSlot order) -> LT s.position next -> Elem s.item earlier
  0 past : (u : UOpId) -> (j : Nat) -> Elem u earlier -> slotOfId slots u = Just j -> LT j next

advance : (cur : PromoCursor order earlier) ->
          (0 at : SuffixAt order cur.next (u :: us)) ->
          (0 here : slotOfId cur.slots u = Just cur.next) ->
          PromoCursor order (u :: earlier)
advance cur at here = AtPromotion cur.slots (S cur.next) available' past'
  where
    0 available' : (s : PromoSlot order) -> LT s.position (S cur.next) -> Elem s.item (u :: earlier)
    available' s lt = case isLTE (S s.position) cur.next of
      Yes p => There (cur.available s p)
      No no =>
        let 0 eq = antisymmetric (fromLteSucc lt) (notLTImpliesGTE no)
            0 same = sameSuffix (replace {p = \i => SuffixAt order i (s.item :: s.rest)} eq s.here) at
        in replace {p = \v => Elem v (u :: earlier)} (sym (fst (consInjective same))) Here

    0 past' : (v : UOpId) -> (j : Nat) -> Elem v (u :: earlier) ->
              slotOfId cur.slots v = Just j -> LT j (S cur.next)
    past' _ _ Here eq =
      replace {p = \i => LT i (S cur.next)} (injective (trans (sym here) eq)) reflexive
    past' v j (There el) eq = lteSuccRight (cur.past v j el eq)

checkSumDepsGo : (allowed : NatMap ()) -> (sid : Nat) -> (cs : List (List Ty)) ->
                 (res : Maybe (List Nat)) ->
                 (0 pEq : promotionDependencies (MkSumMeta sid cs False) = res) ->
                 Maybe (Subset () (\_ => (deps : List Nat ** (promotionDependencies (MkSumMeta sid cs False) = Just deps, All (\dep => isAllowedSum allowed dep = True) deps))))
checkSumDepsGo _ _ _ Nothing _ = Nothing
checkSumDepsGo allowed sid cs (Just deps) pEq = do
  Element () depsOk <- checkAll0 (\dep => case decideBool (isAllowedSum allowed dep) of
    IsTrue ok => Just (Element () ok)
    IsFalse _ => Nothing) deps
  pure (Element () (deps ** (pEq, depsOk)))

checkSumDeps : (allowed : NatMap ()) -> (sid : Nat) -> (cs : List (List Ty)) ->
               Maybe (Subset () (\_ => (deps : List Nat ** (promotionDependencies (MkSumMeta sid cs False) = Just deps, All (\dep => isAllowedSum allowed dep = True) deps))))
checkSumDeps allowed sid cs = checkSumDepsGo allowed sid cs (promotionDependencies (MkSumMeta sid cs False)) Refl

private
sumIdOf : Ty -> Maybe Nat
sumIdOf (TSum sid) = Just sid
sumIdOf _ = Nothing

0 sumIdOfEq : {0 t : Ty} -> {0 s : Nat} -> t = TSum s -> sumIdOf t = Just s
sumIdOfEq Refl = Refl

checkNoUniqueArgTy : (allowed : NatMap ()) -> (a : BlockArg) -> (res : Maybe Nat) -> (0 eq : sumIdOf a.argTy = res) ->
                     Maybe (Subset () (\_ => a.argMode = Unique -> (s : Nat) -> a.argTy = TSum s -> isAllowedSum allowed s = False))
checkNoUniqueArgTy allowed a (Just sid) eq = case decideBool (isAllowedSum allowed sid) of
  IsFalse dis => Just (Element () (\_, s, tyEq =>
    replace {p = \x => isAllowedSum allowed x = False} (injective (trans (sym eq) (sumIdOfEq tyEq))) dis))
  IsTrue _ => Nothing
checkNoUniqueArgTy _ a Nothing eq = Just (Element () (\_, _, tyEq =>
  case trans (sym eq) (sumIdOfEq tyEq) of {}))

checkNoUniqueArg : (allowed : NatMap ()) -> (fg : FnGraph) ->
                   Maybe (Subset () (\_ => NoUniqueArg allowed fg))
checkNoUniqueArg allowed fg = case decideBool (isUniqueIdentityFn fg) of
  IsTrue isId => Just (Element () (\notId => absurd (trans (sym notId) isId)))
  IsFalse _ => do
    Element () rOk <- checkAll0 (\r => checkAll0 (\a =>
      case decEq a.argMode Unique of
        No notU => Just (Element () (\eq => absurd (notU eq)))
        Yes _ => checkNoUniqueArgTy allowed a (sumIdOf a.argTy) Refl) r.args) fg.regions
    pure (Element () (\_ => rOk))

0 mkSumEntryClosed : {0 allowed : NatMap ()} -> {0 mod : UIRModule} -> {0 sid : Nat} ->
                     (0 cs : List (List Ty)) -> (0 el : Elem (sid, cs) mod.sums) ->
                     (0 prf : (deps : List Nat ** (promotionDependencies (MkSumMeta sid cs False) = Just deps, All (\dep => isAllowedSum allowed dep = True) deps))) ->
                     SumEntryPromoClosed allowed mod sid
mkSumEntryClosed cs el (deps ** (pdEq, dsOk)) = (cs ** deps ** (el, pdEq, dsOk))

export
checkClosedPromoSums : (mod : UIRModule) -> (allowed : NatMap ()) ->
                       Maybe (Subset () (\_ => ClosedPromoSums mod allowed))
checkClosedPromoSums mod allowed = do
  let sumMap = indexElemMap mod.sums Builtin.fst
  Element () sumsOk <- checkMap0 {p = \sid, _ => SumEntryPromoClosed allowed mod sid}
                                 (\sid, () => case nmLookup sid sumMap of
    Nothing => Nothing
    Just (Element (s, cs) el) => case decNat s sid of
      No _ => Nothing
      Yes Refl => do
        Element () prf <- checkSumDeps allowed sid cs
        pure (Element () (mkSumEntryClosed cs el prf))) allowed
  Element () noU <- checkAll0 (checkNoUniqueArg allowed) mod.fns
  pure (Element () (MkClosedPromoSums sumsOk noU))

ImmEntry : FnGraph -> Type
ImmEntry fg = Subset UOpNode (\nd => (Elem nd fg.nodes, isImmortalVal nd = True))

PromoEntry : NatMap () -> FnGraph -> Type
PromoEntry allowed fg =
  Subset UOpNode (\nd => (Elem nd fg.nodes, (sid : Nat ** cid : Nat ** (nd.instr = InstCon sid cid FreshCell, isAllowedSum allowed sid = True))))

public export
data PromotionError = NodeCollision UOpId | IneligibleSum Nat | NotFresh UOpId
                    | ImmortalCollision UOpId | UnavailableOperand UOpId
                    | DuplicatePromotion UOpId | MissingPromotion UOpId | PromotionMismatch UOpId

public export
Show PromotionError where
  show (NodeCollision u) = "promoted node id collision at " ++ show u
  show (IneligibleSum sid) = "promoted sum not eligible: " ++ show sid
  show (NotFresh u) = "promoted node is not FreshCell InstCon: " ++ show u
  show (ImmortalCollision u) = "immortal map collision for " ++ show u
  show (UnavailableOperand u) = "promoted node dependency not immortal or earlier: " ++ show u
  show (DuplicatePromotion u) = "duplicate id in promotion order: " ++ show u
  show (MissingPromotion u) = "promoted id missing from function graph: " ++ show u
  show (PromotionMismatch u) = "promoted map id mismatch at " ++ show u

rewriteOnePromoNode :
  (allowed : NatMap ()) -> (promoted : NatMap (PromoSlot order)) -> (0 fg : FnGraph) ->
  (nd : UOpNode) -> (0 el : Elem nd fg.nodes) ->
  (prMap : NatMap (PromoEntry allowed fg)) ->
  Either PromotionError (nd' : UOpNode ** (NatMap (PromoEntry allowed fg), Subset () (\_ => NodePromoRel allowed promoted nd nd')))
rewriteOnePromoNode allowed promoted fg nd el prMap with (promoItem promoted nd.nodeId) proof lk
  _ | Nothing = Right (nd ** (prMap, Element () (PromoUnchanged lk)))
  _ | Just u' = case decEq u' nd.nodeId of
      No _ => Left (NodeCollision nd.nodeId)
      Yes uEq => checkFresh (replace {p = \x => promoItem promoted nd.nodeId = Just x} uEq lk) nd.instr Refl
  where
    checkFresh : (0 lkSelf : promoItem promoted nd.nodeId = Just nd.nodeId) ->
                 (ins : Instruction) -> (0 insEq : nd.instr = ins) ->
                 Either PromotionError (nd' : UOpNode ** (NatMap (PromoEntry allowed fg), Subset () (\_ => NodePromoRel allowed promoted nd nd')))
    checkFresh lkSelf (InstCon sid cid FreshCell) insEq = case decideBool (isAllowedSum allowed sid) of
      IsFalse _ => Left (IneligibleSum sid)
      IsTrue sumOk =>
        let prMap' = nmInsert nd.nodeId.ordinal (Element nd (el, (sid ** cid ** (insEq, sumOk)))) prMap
        in Right ((mkStmtNode nd.nodeId (TSum sid) nd.home nd.src (InstCon sid cid StaticCell)).node **
                  (prMap', Element () (PromoFreshToStatic sid cid insEq sumOk lkSelf Refl)))
    checkFresh _ _ _ = Left (NotFresh nd.nodeId)

rewriteAndIndexPromo :
  (allowed : NatMap ()) -> (promoted : NatMap (PromoSlot order)) -> (0 fg : FnGraph) ->
  (xs : List UOpNode) -> (0 sub : All (\nd => Elem nd fg.nodes) xs) ->
  NatMap (ImmEntry fg) -> NatMap (PromoEntry allowed fg) ->
  Either PromotionError (ns : List UOpNode ** (NatMap (ImmEntry fg), NatMap (PromoEntry allowed fg), Subset () (\_ => All2 (NodePromoRel allowed promoted) xs ns)))
rewriteAndIndexPromo _ _ _ [] [] immMap prMap = Right ([] ** (immMap, prMap, Element () Nil2))
rewriteAndIndexPromo allowed promoted fg (nd :: rest) (el :: subRest) immMap prMap = do
  let immMap' = case decideBool (isImmortalVal nd) of
                  IsTrue imm => nmInsert nd.nodeId.ordinal (Element nd (el, imm)) immMap
                  IsFalse _  => immMap
  (nd' ** (prMap', Element () relH)) <- rewriteOnePromoNode allowed promoted fg nd el prMap
  (ns ** (iM, pM, Element () relT)) <- rewriteAndIndexPromo allowed promoted fg rest subRest immMap' prMap'
  Right (nd' :: ns ** (iM, pM, Element () (Cons2 relH relT)))

checkPromoDeps : (0 fg : FnGraph) -> (cur : PromoCursor order earlier) ->
                 (immMap : NatMap (ImmEntry fg)) -> (deps : List UOpId) ->
                 Either PromotionError (Subset () (\_ => All (PromoDepOk fg earlier) deps))
checkPromoDeps _ _ _ [] = Right (Element () [])
checkPromoDeps fg cur immMap (d :: ds) = do
  Element () hd <- case nmLookup d.ordinal cur.slots of
    Nothing => immortal
    Just s => case decLTE (S s.position) cur.next of
      ENo _ => immortal
      EYes lt => case decEq s.item d of
        No _ => Left (PromotionMismatch d)
        Yes eq => Right (Element () (DepEarlier (replace {p = \v => Elem v earlier} eq (cur.available s lt))))
  Element () tl <- checkPromoDeps fg cur immMap ds
  Right (Element () (hd :: tl))
  where
    immortal : Either PromotionError (Subset () (\_ => PromoDepOk fg earlier d))
    immortal = case nmLookup d.ordinal immMap of
      Just (Element nd evidence) => case decEq nd.nodeId d of
        Yes eq => Right (Element () (DepImmortal nd (fst evidence) eq (snd evidence)))
        No _ => Left (ImmortalCollision d)
      Nothing => Left (UnavailableOperand d)

0 mkPromoCons : {0 allowed : NatMap ()} -> {0 fg : FnGraph} -> {0 earlier, rest : List UOpId} ->
                {0 u : UOpId} -> (0 notSeen : Not (Elem u earlier)) ->
                (0 nd : UOpNode) ->
                (0 prf : (Elem nd fg.nodes, (sid : Nat ** cid : Nat ** (nd.instr = InstCon sid cid FreshCell, isAllowedSum allowed sid = True)))) ->
                (0 idEq : nd.nodeId = u) ->
                (0 dOk : All (PromoDepOk fg earlier) nd.src) ->
                (0 restOk : ClosedPromoOrder allowed fg (u :: earlier) rest) ->
                ClosedPromoOrder allowed fg earlier (u :: rest)
mkPromoCons notSeen nd (el, (sid ** cid ** (isFresh, sumOk))) idEq dOk restOk =
  PromoOrderCons notSeen nd el idEq sid cid isFresh sumOk dOk restOk

verifyPromoOrder : (allowed : NatMap ()) -> (0 fg : FnGraph) ->
                   (immMap : NatMap (ImmEntry fg)) -> (prMap : NatMap (PromoEntry allowed fg)) ->
                   (cur : PromoCursor order earlier) ->
                   (todo : List UOpId) -> (0 at : SuffixAt order cur.next todo) ->
                   Either PromotionError (Subset () (\_ => ClosedPromoOrder allowed fg earlier todo))
verifyPromoOrder _ _ _ _ _ [] _ = Right (Element () PromoOrderNil)
verifyPromoOrder allowed fg immMap prMap cur (u :: rest) at with (slotOfId cur.slots u) proof lk
  _ | Nothing = Left (MissingPromotion u)
  _ | Just j = do
    Yes eq <- pure (decNat j cur.next) | No _ => Left (DuplicatePromotion u)
    Just (Element nd prf) <- pure (nmLookup u.ordinal prMap) | Nothing => Left (MissingPromotion u)
    Yes idEq <- pure (decEq nd.nodeId u) | No _ => Left (PromotionMismatch u)
    Element () dOk <- checkPromoDeps fg cur immMap nd.src
    let 0 here = trans lk (cong Just eq)
    Element () restOk <- verifyPromoOrder allowed fg immMap prMap (advance cur at here) rest (Next at)
    Right (Element () (mkPromoCons (\el => succNotLTEpred (cur.past u cur.next el here)) nd prf idEq dOk restOk))

public export
record PromotedFunction (0 allowed : NatMap ()) (0 before : FnGraph) (0 order : List UOpId) where
  constructor PromotedFunctionBy
  after : FnGraph
  0 law : FnPromoProof allowed before after
  0 scheduled : law.order = order

export
promoteFnFromOrder : (allowed : NatMap ()) -> (fg : FnGraph) -> (order : List UOpId) ->
                     Either PromotionError (PromotedFunction allowed fg order)
promoteFnFromOrder _ fg [] = Right (PromotedFunctionBy fg (fnPromoRefl fg) Refl)
promoteFnFromOrder allowed fg order with (promotedMapOf order) proof made
  _ | slots = do
    (ns ** (immMap, prMap, Element () rel)) <- rewriteAndIndexPromo allowed slots fg fg.nodes (allElemSelf fg.nodes) NLeaf NLeaf
    Element () orderOk <- verifyPromoOrder {earlier = []} allowed fg immMap prMap
      (AtPromotion slots 0 (\_, lt => absurd lt) (\_, _, el, _ => absurd el)) order Start
    let 0 exact = replace {p = \m => All2 (NodePromoRel {order} allowed m) fg.nodes ns} (sym made) rel
    Right (PromotedFunctionBy (MkFnGraph fg.fnId fg.fnName fg.retTy fg.root ns fg.regions)
                   (MkFnPromoProof order Refl Refl Refl Refl Refl exact orderOk) Refl)

0 revAll2 : {0 r : a -> b -> Type} -> {0 xs, ys : List a} -> {0 zs, ws : List b} ->
            All2 r xs zs -> All2 r ys ws -> All2 r (reverseOnto ys xs) (reverseOnto ws zs)
revAll2 Nil2 acc = acc
revAll2 (Cons2 h t) acc = revAll2 t (Cons2 h acc)

0 revBodyEdits : {0 keep : FnGraph -> Type} ->
                 {0 xs, ys, ps, us, vs, qs : List FnGraph} ->
                 BodyEdits keep xs ys ps -> BodyEdits keep us vs qs ->
                 BodyEdits keep (reverseOnto us xs) (reverseOnto vs ys) (reverseOnto qs ps)
revBodyEdits Unedited acc = acc
revBodyEdits (RetainedBody ok rest) acc = revBodyEdits rest (RetainedBody ok acc)
revBodyEdits (ReplacedBody sig rest) acc = revBodyEdits rest (ReplacedBody sig acc)

public export
record PromotedFunctions (0 allowed : NatMap ()) (0 before : List FnGraph) where
  constructor PromotedInOrder
  revision : BodyRevision (\_ => ()) before
  count    : Nat
  0 laws   : All2 (FnPromoProof allowed) before revision.bodies

export
promoteFnsST : (allowed : NatMap ()) -> (fns : List FnGraph) ->
               (discover : FnGraph -> ST s (Maybe (List UOpId))) ->
               ST s (Either (String, PromotionError) (PromotedFunctions allowed fns))
promoteFnsST allowed fns discover = go fns [] [] [] Nil2 Unedited 0
  where
    go : (rem : List FnGraph) -> (0 accIn : List FnGraph) -> (accOut, accTodo : List FnGraph) ->
         (0 accPrf : All2 (FnPromoProof allowed) accIn accOut) ->
         (0 accEdits : BodyEdits (\_ => ()) accIn accOut accTodo) ->
         (cnt : Nat) ->
         ST s (Either (String, PromotionError) (PromotedFunctions allowed (reverseOnto rem accIn)))
    go [] accIn accOut accTodo accPrf accEdits cnt =
      pure (Right (PromotedInOrder (Revised (reverseOnto [] accOut) (reverseOnto [] accTodo) (revBodyEdits accEdits Unedited))
                                   cnt (revAll2 accPrf Nil2)))
    go (fg :: rest) accIn accOut accTodo accPrf accEdits cnt = do
      mOrd <- discover fg
      case mOrd of
        Nothing => go rest (fg :: accIn) (fg :: accOut) accTodo
                      (Cons2 (fnPromoRefl fg) accPrf) (RetainedBody () accEdits) cnt
        Just ord => case promoteFnFromOrder allowed fg ord of
          Left err => pure (Left (fg.fnName, err))
          Right (PromotedFunctionBy after prf _) =>
            go rest (fg :: accIn) (after :: accOut) (after :: accTodo)
               (Cons2 prf accPrf) (ReplacedBody (fnPromoSameSig prf) accEdits) (cnt + length ord)
