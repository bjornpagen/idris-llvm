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
import Data.Bits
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
  0 sumsClosed : All (\kv => SumEntryPromoClosed allowed mod (Builtin.fst kv)) (nmToList allowed)
  0 noUnique   : All (NoUniqueArg allowed) mod.fns

export
0 lookupClosedPromoSum : {0 mod : UIRModule} -> {0 allowed : NatMap ()} ->
                         ClosedPromoSums mod allowed -> (sid : Nat) ->
                         isAllowedSum allowed sid = True -> SumEntryPromoClosed allowed mod sid
lookupClosedPromoSum closed sid ok with (nmLookup sid allowed) proof lk
  _ | Nothing = absurd ok
  _ | Just () = indexAll (nmLookupInToList sid () allowed lk) closed.sumsClosed

public export
data NodePromoRel : (0 allowed : NatMap ()) -> (0 promoted : NatMap UOpId) ->
                    UOpNode -> UOpNode -> Type where
  PromoUnchanged : (0 notPromoted : nmLookup nd.nodeId.ordinal promoted = Nothing) ->
                   NodePromoRel allowed promoted nd nd
  PromoFreshToStatic : (0 sid, cid : Nat) ->
                       (0 isFresh : nd.instr = InstCon sid cid FreshCell) ->
                       (0 sumOk : isAllowedSum allowed sid = True) ->
                       (0 inPromoted : nmLookup nd.nodeId.ordinal promoted = Just nd.nodeId) ->
                       (0 exactAfter : nd' = (mkStmtNode nd.nodeId (TSum sid) nd.home nd.src (InstCon sid cid StaticCell)).node) ->
                       NodePromoRel allowed promoted nd nd'

-- Replacing a fresh allocation can only change its storage class.
export
0 promoNodeInterface : NodePromoRel allowed promoted nd nd' ->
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

public export
promotedMapOf : List UOpId -> NatMap UOpId
promotedMapOf [] = NLeaf
promotedMapOf (u :: us) = nmInsert u.ordinal u (promotedMapOf us)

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
                      All2 (NodePromoRel allowed NLeaf) ns ns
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

-- Private 12-level radix trie with linear bucket scan on low-12-bit collisions (zero axioms)
private
data IdTrie : (depth : Nat) -> Type where
  ITEmpty : IdTrie d
  ITLeaf  : List UOpId -> IdTrie 0
  ITNode  : IdTrie d -> IdTrie d -> IdTrie (S d)

private
idInList : UOpId -> List UOpId -> Bool
idInList _ [] = False
idInList u (v :: vs) = case decEq u v of
  Yes _ => True
  No _  => idInList u vs

private
0 idInListSelf : (u : UOpId) -> (xs : List UOpId) -> idInList u (u :: xs) = True
idInListSelf u xs with (decEq u u)
  _ | Yes _  = Refl
  _ | No neq = void (neq Refl)

private
0 idInListOther : (j, k : UOpId) -> (xs : List UOpId) -> Not (j = k) ->
                  idInList j (k :: xs) = idInList j xs
idInListOther j k xs neq with (decEq j k)
  _ | Yes eq = void (neq eq)
  _ | No _   = Refl

private
bit0 : Bits32 -> Bool
bit0 b = (b .&. 1) /= 0

private
idGetAt : (d : Nat) -> Bits32 -> UOpId -> IdTrie d -> Bool
idGetAt _ _ _ ITEmpty = False
idGetAt Z _ u (ITLeaf xs) = idInList u xs
idGetAt (S d) b u (ITNode l r) =
  if bit0 b then idGetAt d (shiftR b 1) u r else idGetAt d (shiftR b 1) u l

private
idGet : UOpId -> IdTrie 12 -> Bool
idGet u t = idGetAt 12 (cast u.ordinal) u t

private
idPutAt : (d : Nat) -> Bits32 -> UOpId -> IdTrie d -> IdTrie d
idPutAt Z _ u ITEmpty = ITLeaf [u]
idPutAt (S d) b u ITEmpty =
  if bit0 b
    then ITNode ITEmpty (idPutAt d (shiftR b 1) u ITEmpty)
    else ITNode (idPutAt d (shiftR b 1) u ITEmpty) ITEmpty
idPutAt Z _ u (ITLeaf xs) = ITLeaf (u :: xs)
idPutAt (S d) b u (ITNode l r) =
  if bit0 b
    then ITNode l (idPutAt d (shiftR b 1) u r)
    else ITNode (idPutAt d (shiftR b 1) u l) r

private
idPut : UOpId -> IdTrie 12 -> IdTrie 12
idPut u t = idPutAt 12 (cast u.ordinal) u t

private
0 idGetAtSelf : (d : Nat) -> (b : Bits32) -> (u : UOpId) -> (t : IdTrie d) ->
                idGetAt d b u (idPutAt d b u t) = True
idGetAtSelf Z _ u ITEmpty = idInListSelf u []
idGetAtSelf Z _ u (ITLeaf xs) = idInListSelf u xs
idGetAtSelf (S d) b u ITEmpty with (bit0 b) proof eq
  _ | True  = rewrite eq in idGetAtSelf d (shiftR b 1) u ITEmpty
  _ | False = rewrite eq in idGetAtSelf d (shiftR b 1) u ITEmpty
idGetAtSelf (S d) b u (ITNode l r) with (bit0 b) proof eq
  _ | True  = rewrite eq in idGetAtSelf d (shiftR b 1) u r
  _ | False = rewrite eq in idGetAtSelf d (shiftR b 1) u l

private
0 idGetAtOther : (d : Nat) -> (bj, bk : Bits32) -> (j, k : UOpId) -> (t : IdTrie d) ->
                 Not (j = k) -> idGetAt d bj j (idPutAt d bk k t) = idGetAt d bj j t
idGetAtOther Z _ _ j k ITEmpty neq = idInListOther j k [] neq
idGetAtOther Z _ _ j k (ITLeaf xs) neq = idInListOther j k xs neq
idGetAtOther (S d) bj bk j k ITEmpty neq with (bit0 bk) proof eqk | (bit0 bj) proof eqj
  _ | True  | True  = rewrite eqj in idGetAtOther d (shiftR bj 1) (shiftR bk 1) j k ITEmpty neq
  _ | True  | False = rewrite eqj in Refl
  _ | False | True  = rewrite eqj in Refl
  _ | False | False = rewrite eqj in idGetAtOther d (shiftR bj 1) (shiftR bk 1) j k ITEmpty neq
idGetAtOther (S d) bj bk j k (ITNode l r) neq with (bit0 bk) proof eqk | (bit0 bj) proof eqj
  _ | True  | True  = rewrite eqj in idGetAtOther d (shiftR bj 1) (shiftR bk 1) j k r neq
  _ | True  | False = rewrite eqj in Refl
  _ | False | True  = rewrite eqj in Refl
  _ | False | False = rewrite eqj in idGetAtOther d (shiftR bj 1) (shiftR bk 1) j k l neq

private
record IdKeySet (0 xs : List UOpId) where
  constructor MkIdKeySet
  trie : IdTrie 12
  0 sound    : (u : UOpId) -> idGet u trie = True -> Elem u xs
  0 complete : (u : UOpId) -> Elem u xs -> idGet u trie = True

private
emptyIdKeySet : IdKeySet []
emptyIdKeySet = MkIdKeySet ITEmpty (\_, eq => absurd eq) (\_, el => absurd el)

private
insertIdKeySet : (u : UOpId) -> IdKeySet xs -> IdKeySet (u :: xs)
insertIdKeySet u ks = MkIdKeySet
  (idPut u ks.trie)
  (\j, eq => case decEq j u of
    Yes Refl => Here
    No neq =>
      let 0 oldEq = trans (sym (idGetAtOther 12 (cast j.ordinal) (cast u.ordinal) j u ks.trie neq)) eq
      in There (ks.sound j oldEq))
  (\j, el => case el of
    Here => idGetAtSelf 12 (cast u.ordinal) u ks.trie
    There el' => case decEq j u of
      Yes Refl => idGetAtSelf 12 (cast u.ordinal) u ks.trie
      No neq => trans (idGetAtOther 12 (cast j.ordinal) (cast u.ordinal) j u ks.trie neq) (ks.complete j el'))

private
0 idSetNotElem : (u : UOpId) -> (ks : IdKeySet xs) -> idGet u ks.trie = False -> Not (Elem u xs)
idSetNotElem u ks eq el = absurd (trans (sym eq) (ks.complete u el))

private
0 idSetElem : (u : UOpId) -> (ks : IdKeySet xs) -> idGet u ks.trie = True -> Elem u xs
idSetElem u ks eq = ks.sound u eq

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
  Element () sumsOk <- checkAll0 (\(sid, ()) => case nmLookup sid sumMap of
    Nothing => Nothing
    Just (Element (s, cs) el) => case decNat s sid of
      No _ => Nothing
      Yes Refl => do
        Element () prf <- checkSumDeps allowed sid cs
        pure (Element () (mkSumEntryClosed cs el prf))) (nmToList allowed)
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
  (allowed : NatMap ()) -> (promoted : NatMap UOpId) -> (0 fg : FnGraph) ->
  (nd : UOpNode) -> (0 el : Elem nd fg.nodes) ->
  (prMap : NatMap (PromoEntry allowed fg)) ->
  Either PromotionError (nd' : UOpNode ** (NatMap (PromoEntry allowed fg), Subset () (\_ => NodePromoRel allowed promoted nd nd')))
rewriteOnePromoNode allowed promoted fg nd el prMap with (nmLookup nd.nodeId.ordinal promoted) proof lk
  _ | Nothing = Right (nd ** (prMap, Element () (PromoUnchanged lk)))
  _ | Just u' = case decEq u' nd.nodeId of
      No _ => Left (NodeCollision nd.nodeId)
      Yes uEq => checkFresh (replace {p = \x => nmLookup nd.nodeId.ordinal promoted = Just x} uEq lk) nd.instr Refl
  where
    checkFresh : (0 lkSelf : nmLookup nd.nodeId.ordinal promoted = Just nd.nodeId) ->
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
  (allowed : NatMap ()) -> (promoted : NatMap UOpId) -> (0 fg : FnGraph) ->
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

checkPromoDep : (0 fg : FnGraph) -> (0 earlier : List UOpId) ->
                (earlierSet : IdKeySet earlier) ->
                (immMap : NatMap (ImmEntry fg)) -> (dep : UOpId) ->
                Either PromotionError (Subset () (\_ => PromoDepOk fg earlier dep))
checkPromoDep fg earlier earlierSet immMap dep with (idGet dep earlierSet.trie) proof eEq
  _ | True  = Right (Element () (DepEarlier (idSetElem dep earlierSet eEq)))
  _ | False = case nmLookup dep.ordinal immMap of
      Just (Element dNd dPrf) => case decEq dNd.nodeId dep of
        Yes idEq => Right (Element () (DepImmortal dNd (Builtin.fst dPrf) idEq (Builtin.snd dPrf)))
        No _ => Left (ImmortalCollision dep)
      Nothing => Left (UnavailableOperand dep)

checkPromoDeps : (0 fg : FnGraph) -> (0 earlier : List UOpId) ->
                 (earlierSet : IdKeySet earlier) ->
                 (immMap : NatMap (ImmEntry fg)) -> (deps : List UOpId) ->
                 Either PromotionError (Subset () (\_ => All (PromoDepOk fg earlier) deps))
checkPromoDeps _ _ _ _ [] = Right (Element () [])
checkPromoDeps fg earlier earlierSet immMap (d :: ds) = do
  Element () hd <- checkPromoDep fg earlier earlierSet immMap d
  Element () tl <- checkPromoDeps fg earlier earlierSet immMap ds
  Right (Element () (hd :: tl))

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
                   (0 earlier : List UOpId) -> (earlierSet : IdKeySet earlier) ->
                   (order : List UOpId) ->
                   Either PromotionError (Subset () (\_ => ClosedPromoOrder allowed fg earlier order))
verifyPromoOrder _ _ _ _ _ _ [] = Right (Element () PromoOrderNil)
verifyPromoOrder allowed fg immMap prMap earlier earlierSet (u :: rest) with (idGet u earlierSet.trie) proof seenEq
  _ | True  = Left (DuplicatePromotion u)
  _ | False = case nmLookup u.ordinal prMap of
      Nothing => Left (MissingPromotion u)
      Just (Element nd prf) => case decEq nd.nodeId u of
        No _ => Left (PromotionMismatch u)
        Yes idEq => do
          Element () dOk <- checkPromoDeps fg earlier earlierSet immMap nd.src
          let earlierSet' = insertIdKeySet u earlierSet
          Element () restOk <- verifyPromoOrder allowed fg immMap prMap (u :: earlier) earlierSet' rest
          Right (Element () (mkPromoCons (idSetNotElem u earlierSet seenEq) nd prf idEq dOk restOk))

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
promoteFnFromOrder allowed fg order = do
  (ns ** (immMap, prMap, Element () rel)) <- rewriteAndIndexPromo allowed (promotedMapOf order) fg fg.nodes (allElemSelf fg.nodes) NLeaf NLeaf
  Element () orderOk <- verifyPromoOrder allowed fg immMap prMap [] emptyIdKeySet order
  Right (PromotedFunctionBy (MkFnGraph fg.fnId fg.fnName fg.retTy fg.root ns fg.regions)
                 (MkFnPromoProof order Refl Refl Refl Refl Refl rel orderOk) Refl)

0 revAll2 : {0 r : a -> b -> Type} -> {0 xs, ys : List a} -> {0 zs, ws : List b} ->
            All2 r xs zs -> All2 r ys ws -> All2 r (reverseOnto ys xs) (reverseOnto ws zs)
revAll2 Nil2 acc = acc
revAll2 (Cons2 h t) acc = revAll2 t (Cons2 h acc)

public export
record PromotedFunctions (0 allowed : NatMap ()) (0 before : List FnGraph) where
  constructor PromotedInOrder
  after : List FnGraph
  count : Nat
  0 laws : All2 (FnPromoProof allowed) before after

export
promoteFnsST : (allowed : NatMap ()) -> (fns : List FnGraph) ->
               (discover : FnGraph -> ST s (Maybe (List UOpId))) ->
               ST s (Either (String, PromotionError) (PromotedFunctions allowed fns))
promoteFnsST allowed fns discover = go fns [] [] Nil2 0
  where
    go : (rem : List FnGraph) -> (accIn, accOut : List FnGraph) ->
         (0 accPrf : All2 (FnPromoProof allowed) accIn accOut) -> (cnt : Nat) ->
         ST s (Either (String, PromotionError) (PromotedFunctions allowed (reverseOnto rem accIn)))
    go [] accIn accOut accPrf cnt =
      pure (Right (PromotedInOrder (reverseOnto [] accOut) cnt (revAll2 accPrf Nil2)))
    go (fg :: rest) accIn accOut accPrf cnt = do
      mOrd <- discover fg
      case mOrd of
        Nothing => go rest (fg :: accIn) (fg :: accOut) (Cons2 (fnPromoRefl fg) accPrf) cnt
        Just ord => case promoteFnFromOrder allowed fg ord of
          Left err => pure (Left (fg.fnName, err))
          Right (PromotedFunctionBy after prf _) =>
            go rest (fg :: accIn) (after :: accOut) (Cons2 prf accPrf) (cnt + length ord)
