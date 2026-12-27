-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased upstream multi-rank dense pull-fusion soundness proofs for `UOp.Pass.Sweep` (R6).
module UOp.Proofs.Pass.Sweep

import Control.WellFounded
import Data.List
import Data.Nat
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.Op
import UOp.Typed
import UOp.Types

%hide Data.Vect.length
%hide UOp.Arena.before
%default total

public export
0 prodNat : Vect rank Nat -> Nat
prodNat [] = 1
prodNat (k :: ks) = k * prodNat ks

public export
0 flatOffset : (extents, coords : Vect rank Nat) -> Nat
flatOffset [] [] = 0
flatOffset (_ :: ks) (i :: is) = i * prodNat ks + flatOffset ks is

public export
data AllLT : Vect rank Nat -> Vect rank Nat -> Type where
  AllLTNil  : AllLT [] []
  AllLTCons : {0 i, k : Nat} -> LT i k -> AllLT is ks -> AllLT (i :: is) (k :: ks)

public export
0 buildFrom : (start, cnt : Nat) -> (Nat -> List a) -> List a
buildFrom _ Z _ = []
buildFrom start (S k) f = f start ++ buildFrom (S start) k f

public export
0 buildRowMajor : (extents : Vect rank Nat) -> (body : Vect rank Nat -> Value e) -> List (Value e)
buildRowMajor [] body = [body []]
buildRowMajor (k :: ks) body = buildFrom 0 k (\i => buildRowMajor ks (\is => body (i :: is)))

public export
0 listLen : List a -> Nat
listLen [] = 0
listLen (_ :: xs) = S (listLen xs)

public export
0 listGetAt : Nat -> List a -> Maybe a
listGetAt Z     (x :: _)  = Just x
listGetAt (S k) (_ :: xs) = listGetAt k xs
listGetAt _     []        = Nothing

0 lengthMap : (f : a -> b) -> (xs : List a) -> listLen (map f xs) = listLen xs
lengthMap _ [] = Refl
lengthMap f (_ :: xs) = cong S (lengthMap f xs)

0 lengthAppend : (xs, ys : List a) -> listLen (xs ++ ys) = listLen xs + listLen ys
lengthAppend [] _ = Refl
lengthAppend (_ :: xs) ys = cong S (lengthAppend xs ys)

0 lengthBuildFrom : (start, cnt : Nat) -> (f : Nat -> List a) -> (sz : Nat) ->
                    ((i : Nat) -> listLen (f i) = sz) ->
                    listLen (buildFrom start cnt f) = cnt * sz
lengthBuildFrom _ Z _ _ _ = Refl
lengthBuildFrom start (S k) f sz same =
  rewrite lengthAppend (f start) (buildFrom (S start) k f) in
  rewrite same start in
  rewrite lengthBuildFrom (S start) k f sz same in
  Refl

0 lengthBuildRowMajor : (extents : Vect rank Nat) -> (body : Vect rank Nat -> Value e) ->
                        listLen (buildRowMajor extents body) = prodNat extents
lengthBuildRowMajor [] _ = Refl
lengthBuildRowMajor (k :: ks) body =
  lengthBuildFrom 0 k (\i => buildRowMajor ks (\is => body (i :: is))) (prodNat ks)
    (\i => lengthBuildRowMajor ks (\is => body (i :: is)))

0 getAtAppendRight : (k : Nat) -> (xs, ys : List a) ->
                     listGetAt (listLen xs + k) (xs ++ ys) = listGetAt k ys
getAtAppendRight _ [] _ = Refl
getAtAppendRight k (_ :: xs) ys = getAtAppendRight k xs ys

0 getAtAppendLeft : (k : Nat) -> (xs, ys : List a) -> LT k (listLen xs) ->
                    listGetAt k (xs ++ ys) = listGetAt k xs
getAtAppendLeft _ [] _ lt = absurd lt
getAtAppendLeft Z (_ :: _) _ _ = Refl
getAtAppendLeft (S k) (_ :: xs) ys (LTESucc lt) = getAtAppendLeft k xs ys lt

0 getAtBuildFrom : (start, cnt, i, off, sz : Nat) -> (f : Nat -> List a) ->
                   ((j : Nat) -> listLen (f j) = sz) ->
                   LT i cnt -> LT off sz ->
                   listGetAt (i * sz + off) (buildFrom start cnt f) = listGetAt off (f (start + i))
getAtBuildFrom _ Z _ _ _ _ _ lt _ = absurd lt
getAtBuildFrom start (S k) Z off sz f same _ ltOff =
  let eqLen : Equal (listLen (f start)) sz
      eqLen = same start
      0 ltLen : LT off (listLen (f start))
      ltLen = rewrite eqLen in ltOff
  in rewrite getAtAppendLeft off (f start) (buildFrom (S start) k f) ltLen in
     rewrite plusZeroRightNeutral start in
     Refl
getAtBuildFrom start (S k) (S i) off sz f same (LTESucc ltI) ltOff =
  let eqIdx : Equal (sz + (i * sz + off)) (listLen (f start) + (i * sz + off))
      eqIdx = cong (\x => x + (i * sz + off)) (sym (same start))
      eqAssoc : Equal (S i * sz + off) (sz + (i * sz + off))
      eqAssoc = sym (plusAssociative sz (i * sz) off)
      0 step : Equal (listGetAt (i * sz + off) (buildFrom (S start) k f)) (listGetAt off (f (S start + i)))
      step = getAtBuildFrom (S start) k i off sz f same ltI ltOff
      0 eqStart : Equal (S start + i) (start + S i)
      eqStart = plusSuccRightSucc start i
  in rewrite eqAssoc in
     rewrite eqIdx in
     rewrite getAtAppendRight (i * sz + off) (f start) (buildFrom (S start) k f) in
     rewrite step in
     rewrite eqStart in
     Refl

0 multMonoLeft : (sz : Nat) -> {0 a, b : Nat} -> LTE a b -> LTE (a * sz) (b * sz)
multMonoLeft _ {a = Z} _ = LTEZero
multMonoLeft sz {a = S a} {b = S b} (LTESucc le) =
  plusLteMonotoneLeft sz (a * sz) (b * sz) (multMonoLeft sz le)

0 flatOffsetBound : (extents, coords : Vect rank Nat) -> AllLT coords extents ->
                    LT (flatOffset extents coords) (prodNat extents)
flatOffsetBound [] [] AllLTNil = LTESucc LTEZero
flatOffsetBound (k :: ks) (i :: is) (AllLTCons ltI ltRest) =
  let ih = flatOffsetBound ks is ltRest
      step1 : LTE (S i * prodNat ks) (k * prodNat ks)
      step1 = multMonoLeft (prodNat ks) ltI
      step2 : LT (i * prodNat ks + flatOffset ks is) (S i * prodNat ks)
      step2 = replace {p = \x => LT (i * prodNat ks + flatOffset ks is) x}
                      (plusCommutative (i * prodNat ks) (prodNat ks))
                      (replace {p = \y => LTE y (i * prodNat ks + prodNat ks)}
                               (sym (plusSuccRightSucc (i * prodNat ks) (flatOffset ks is)))
                               (plusLteMonotoneLeft (i * prodNat ks) (S (flatOffset ks is)) (prodNat ks) ih))
  in transitive step2 step1

0 mapBuildFrom : (g : a -> b) -> (start, cnt : Nat) -> (f : Nat -> List a) ->
                 map g (buildFrom start cnt f) = buildFrom start cnt (map g . f)
mapBuildFrom _ _ Z _ = Refl
mapBuildFrom g start (S k) f =
  rewrite mapAppend g (f start) (buildFrom (S start) k f) in
  cong (map g (f start) ++) (mapBuildFrom g (S start) k f)
  where
    0 mapAppend : (h : a -> b) -> (xs, ys : List a) -> map h (xs ++ ys) = map h xs ++ map h ys
    mapAppend _ [] _ = Refl
    mapAppend h (x :: xs) ys = cong (h x ::) (mapAppend h xs ys)

0 getAtRowMajor : (extents, coords : Vect rank Nat) -> AllLT coords extents ->
                  (body : Vect rank Nat -> Value e) ->
                  listGetAt (flatOffset extents coords) (map SlotVal (buildRowMajor extents body)) =
                    Just (SlotVal (body coords))
getAtRowMajor [] [] AllLTNil body = Refl
getAtRowMajor (k :: ks) (i :: is) (AllLTCons ltI ltRest) body =
  let sub : Nat -> List (ArraySlot e)
      sub j = map SlotVal (buildRowMajor ks (\js => body (j :: js)))
      lenOk : (j : Nat) -> listLen (sub j) = prodNat ks
      lenOk j = trans (lengthMap SlotVal _) (lengthBuildRowMajor ks (\js => body (j :: js)))
      0 offLt : LT (flatOffset ks is) (prodNat ks)
      offLt = flatOffsetBound ks is ltRest
      0 mp : Equal (map SlotVal (buildRowMajor (k :: ks) body)) (buildFrom 0 k sub)
      mp = mapBuildFrom SlotVal 0 k (\j => buildRowMajor ks (\js => body (j :: js)))
      0 gt : Equal (listGetAt (i * prodNat ks + flatOffset ks is) (buildFrom 0 k sub)) (listGetAt (flatOffset ks is) (sub i))
      gt = getAtBuildFrom 0 k i (flatOffset ks is) (prodNat ks) sub lenOk ltI offLt
      0 ih : Equal (listGetAt (flatOffset ks is) (sub i)) (Just (SlotVal (body (i :: is))))
      ih = getAtRowMajor ks is ltRest (\js => body (i :: js))
  in rewrite mp in trans gt ih

public export
0 PullDenseLaw : Type
PullDenseLaw =
  {0 rank : Nat} -> {0 e : Ty} ->
  (extents, coords : Vect rank Nat) -> (0 inB : AllLT coords extents) ->
  (body : Vect rank Nat -> Value e) -> (a : Addr (Arrays e)) -> (h1 : Heap) ->
  (0 stored : stateAt a h1 = Right (Live 0 (Slots (map SlotVal (buildRowMajor extents body))))) ->
  (idx : Integer) -> (0 nonNeg : (idx < 0) = False) -> (0 idxMatch : cast idx = flatOffset extents coords) ->
  (0 slotAgree : slotOf idx (map SlotVal (buildRowMajor extents body)) =
                 listGetAt (flatOffset extents coords) (map SlotVal (buildRowMajor extents body))) ->
  map Builtin.fst (heldSlot a idx h1) = Right (body coords)

export
0 pullDenseSound : PullDenseLaw
pullDenseSound extents coords inB body a h1 stored idx _ _ slotAgree =
  let getEq = getAtRowMajor extents coords inB body
      slotsEq : Equal (slotOf idx (map SlotVal (buildRowMajor extents body))) (Just (SlotVal (body coords)))
      slotsEq = trans slotAgree getEq
  in rewrite stored in rewrite slotsEq in Refl

-- The caller has already demanded both arguments. Both deleted steps must
-- finish at the same heap, including its trace and credits. Relating the
-- returns alone would miss a fault in either step.
public export
0 HeadSteps : (sid, cid : Nat) -> (box, field, ret, direct : UOpNode) -> Type
HeadSteps sid cid box field ret direct =
  (prog : List FnGraph) -> (before, after : FnGraph) -> (x, y : Bool) -> (h : Heap) ->
  elem sid h.uncounted = True ->
  let first = the Val (TBool ** VBool x)
      args = [first, the Val (TBool ** VBool y)]
      pair = the Val (TSum sid ** VPlain sid cid args)
      scope = MkScope [] []
      step : UOpNode -> List Val -> Either EvalStop (Val, Heap)
      step n vs = map (\(v, hp, _) => (the Val (n.ty ** v), hp))
                      (followWith noHostOracle 0 (sizeAccessible 0) prog before scope (next prog before n vs h))
      give : FnGraph -> UOpNode -> Either EvalStop (Val, Heap, FuelRem 0)
      give f n = goOnWith noHostOracle 0 (sizeAccessible 0) prog f n.op scope [first] h (next prog f n [first] h)
  in (step box args = Right (pair, h), step field [pair] = Right (first, h),
      give before ret = give after direct, dropVal VDFull pair h = Right h)

export
0 headSteps : (sid, cid : Nat) -> (r : RegionId) -> (x, y, b, f, t : UOpId) ->
  HeadSteps sid cid (allocatedNode b (TSum sid) r [x,y] (InstCon sid cid FreshCell))
                    (allocatedNode f TBool r [b] (InstField sid cid 0))
                    (mkTermNode t r [f] InstReturn).node (mkTermNode t r [x] InstReturn).node
headSteps sid cid r x y b f t prog before after a d h uncounted with (decEqTy (TSum sid) (TSum sid)) proof ok
  _ | No no = void (no Refl)
  _ | Yes Refl = rewrite uncounted in rewrite ok in (Refl, Refl, Refl, Refl)

failing "Mismatch between"
  0 negHeadStepsWrongField : (sid, cid : Nat) -> (r : RegionId) -> (x, y, b, f, t : UOpId) ->
    HeadSteps sid cid (allocatedNode b (TSum sid) r [x,y] (InstCon sid cid FreshCell))
                      (allocatedNode f TBool r [b] (InstField sid cid 0))
                      (mkTermNode t r [f] InstReturn).node (mkTermNode t r [y] InstReturn).node
  negHeadStepsWrongField = headSteps

failing "Mismatch between"
  0 negTranspose2x2 : listGetAt (flatOffset [2, 2] [0, 1]) (buildFrom 0 2 (\r => buildFrom 0 2 (\c => [r * 10 + c]))) = Just 10
  negTranspose2x2 = Refl

-- ---------------------------------------------------------------------------
-- Proved-once operational laws for CAF memoization wrap and tail-to-call
-- ---------------------------------------------------------------------------

0 decEqTyRefl : (t : Ty) -> decEqTy t t = Yes Refl
decEqTyRefl t with (decEqTy t t) proof ok
  _ | No no = void (no Refl)
  _ | Yes Refl = Refl

public export
0 CafForceEq : (retTy : Ty) -> (oldRoot, newRoot : RegionId) -> (mId, fId : UOpId) ->
               (prog : List FnGraph) -> (self : FnGraph) -> (h : Heap) -> Type
CafForceEq retTy oldRoot newRoot mId fId prog self h =
  (cont : Val -> Heap -> Either EvalStop (Value retTy, Heap) **
    ( next prog self (mkStmtNode fId retTy newRoot [mId] (InstMemoForce (MkLoc "" 0 0)) {result = Refl}).node
        [(TMemo retTy ** VMemo (At h.next))] (snd (allocMemo {t = retTy} (Delayed self oldRoot []) h))
        = Apart self oldRoot [] (put {k = Memos retTy} (At h.next) (Live 0 Forcing) (snd (allocMemo {t = retTy} (Delayed self oldRoot []) h))) cont
    , (v : Val) -> (h2 : Heap) ->
        cont v h2 = orFault h2 (do
          x <- found retTy (Leaving oldRoot) v
          (_, cache) <- contents {k = Memos retTy} (At h.next) h2
          map (x,) (dupVal (retTy ** x) (cache (Forced {t = retTy} x)))) ))

public export
0 CafWrapSteps : (retTy : Ty) -> (oldRoot, newRoot : RegionId) -> (mId, fId, rId : UOpId) -> Type
CafWrapSteps retTy oldRoot newRoot mId fId rId =
  (prog : List FnGraph) -> (self : FnGraph) -> (h : Heap) ->
  ( next prog self (mkStmtNode mId (TMemo retTy) newRoot [] (InstMemoDelay True oldRoot)).node [] h
      = Done (Right (VMemo (At h.next), snd (allocMemo {t = retTy} (Delayed self oldRoot []) h)))
  , CafForceEq retTy oldRoot newRoot mId fId prog self h
  , (v : Val) -> next prog self (mkTermNode rId newRoot [fId] InstReturn).node [v] h
      = Leaves (StopFault (FaultMisplaced OpReturn) h) (Give v) )

0 CafContEq : (retTy : Ty) -> (oldRoot : RegionId) -> (nx : Nat) ->
              (obs : Value retTy -> Heap -> Either MachineFault (Value retTy, Heap)) ->
              (v : Val) -> (h2 : Heap) -> Type
CafContEq retTy oldRoot nx obs v h2 =
  orFault h2 (do
    x <- found retTy (Leaving oldRoot) v
    (_, cache) <- contents {k = Memos retTy} (At nx) h2
    obs x (cache (Forced {t = retTy} x)))
  = orFault h2 (do
    x <- found retTy (Leaving oldRoot) v
    (_, cache) <- contents {k = Memos retTy} (At nx) h2
    map (x,) (dupVal (retTy ** x) (cache (Forced {t = retTy} x))))

0 cafContEq : (retTy : Ty) -> (oldRoot : RegionId) -> (nx : Nat) ->
              (obs : Value retTy -> Heap -> Either MachineFault (Value retTy, Heap)) ->
              (0 obsEq : (x : Value retTy) -> (hp : Heap) -> obs x hp = map (x,) (dupVal (retTy ** x) hp)) ->
              (v : Val) -> (h2 : Heap) -> CafContEq retTy oldRoot nx obs v h2
cafContEq retTy oldRoot nx obs obsEq v h2 with (found retTy (Leaving oldRoot) v)
  _ | Left _  = Refl
  _ | Right x with (contents {k = Memos retTy} (At nx) h2)
    _ | Left _           = Refl
    _ | Right (_, cache) = cong (orFault h2) (obsEq x (cache (Forced {t = retTy} x)))

0 cafForceStep : (retTy : Ty) -> (oldRoot, newRoot : RegionId) -> (mId, fId : UOpId) ->
                 (prog : List FnGraph) -> (self : FnGraph) -> (nx : Nat) ->
                 (objs : List (Nat, (j : Kind ** State j))) ->
                 (cafs : List (CtorTag, (e : Ty ** Addr (Arrays e)))) ->
                 (frames : List EvalFrame) -> (traceRev : List Event) ->
                 (allocsMade, rcOpsCount : Nat) -> (uncounted : List Nat) ->
                 (0 ok : decEqTy retTy retTy = Yes Refl) ->
                 (0 eqNx : (nx == nx) = True) ->
                 CafForceEq retTy oldRoot newRoot mId fId prog self (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)
cafForceStep retTy oldRoot _ _ _ _ _ nx _ _ _ _ _ _ _ ok eqNx =
  rewrite ok in rewrite eqNx in rewrite ok in rewrite eqNx in
    (_ ** (Refl, \v, h2 => cafContEq retTy oldRoot nx _ (\_, _ => Refl) v h2))

export
0 cafWrapSteps : (retTy : Ty) -> (oldRoot, newRoot : RegionId) -> (mId, fId, rId : UOpId) ->
                 CafWrapSteps retTy oldRoot newRoot mId fId rId
cafWrapSteps retTy oldRoot newRoot mId fId rId prog self (MkHeap nx objs cs frs tr am rc unc) =
  (Refl, cafForceStep retTy oldRoot newRoot mId fId prog self nx objs cs frs tr am rc unc (decEqTyRefl retTy) (equalNatSelf nx), \_ => Refl)

failing "Mismatch between"
  0 negCafWrapWrongRoot : (retTy : Ty) -> (r1, r2, newRoot : RegionId) -> (mId, fId, rId : UOpId) ->
                          CafWrapSteps retTy r1 newRoot mId fId rId ->
                          CafWrapSteps retTy r2 newRoot mId fId rId
  negCafWrapWrongRoot _ _ _ _ _ _ _ law = law

public export
0 TailToCallSteps : (retTy : Ty) -> (rgnId : RegionId) -> (termId, callId : UOpId) ->
                    (callee : FnId) -> (args : List UOpId) -> Type
TailToCallSteps retTy rgnId termId callId callee args =
  (prog : List FnGraph) -> (self, target : FnGraph) -> (vs : List Val) -> (h : Heap) ->
  find (\f => f.fnId == callee) prog = Just target ->
  ( next prog self (mkTermNode termId rgnId args (InstTailCall callee)).node vs h
      = Leaves (StopFault (FaultMisplaced OpTailCall) h) (Become target)
  , next prog self (mkStmtNode callId retTy rgnId args (InstCall callee) {result = Refl}).node vs h
      = Apart target target.root vs h (\v, h1 => orFault h1 (map (, h1) (found retTy (Leaving target.root) v)))
  , (v : Val) -> next prog self (mkTermNode termId rgnId [callId] InstReturn).node [v] h
      = Leaves (StopFault (FaultMisplaced OpReturn) h) (Give v) )

export
0 tailToCallSteps : (retTy : Ty) -> (rgnId : RegionId) -> (termId, callId : UOpId) ->
                    (callee : FnId) -> (args : List UOpId) ->
                    TailToCallSteps retTy rgnId termId callId callee args
tailToCallSteps _ _ _ _ _ _ _ _ _ _ _ hit = rewrite hit in (Refl, Refl, \_ => Refl)

failing "Mismatch between"
  0 negTailToCallWrongCallee : (retTy : Ty) -> (rgnId : RegionId) -> (termId, callId : UOpId) ->
                               (c1, c2 : FnId) -> (args : List UOpId) ->
                               TailToCallSteps retTy rgnId termId callId c1 args ->
                               TailToCallSteps retTy rgnId termId callId c2 args
  negTailToCallWrongCallee _ _ _ _ _ _ _ law = law

-- ---------------------------------------------------------------------------
-- Proved-once operational law for StaticPromote (`FreshCell -> StaticCell`)
-- ---------------------------------------------------------------------------

0 allWholeList : List Field -> Type
allWholeList [] = ()
allWholeList (Whole _ :: fs) = allWholeList fs
allWholeList (Open _ :: _) = Void

0 mapWholeAll : (vs : List Val) -> allWholeList (map Whole vs)
mapWholeAll [] = ()
mapWholeAll (_ :: vs) = mapWholeAll vs

0 ReadFieldWholeEq : (site : Site) -> (errIdx, idx : Nat) -> (t : Ty) ->
                     (fs : List Field) -> (h1, h2 : Heap) -> Type
ReadFieldWholeEq site errIdx idx t fs h1 h2 =
  ((maybe (Left (FaultFieldOutOfBounds errIdx)) Right (head' (drop idx fs))
      >>= (\case Whole x => Right x; Open hole => peekHole hole h1))
      >>= found t site)
  = ((maybe (Left (FaultFieldOutOfBounds errIdx)) Right (head' (drop idx fs))
      >>= (\case Whole x => Right x; Open hole => peekHole hole h2))
      >>= found t site)

0 readFieldAllWhole : (site : Site) -> (errIdx, idx : Nat) -> (t : Ty) ->
                      (fs : List Field) -> (0 ok : allWholeList fs) ->
                      {0 h1, h2 : Heap} -> ReadFieldWholeEq site errIdx idx t fs h1 h2
readFieldAllWhole _ _ Z     _ []              _  = Refl
readFieldAllWhole _ _ (S _) _ []              _  = Refl
readFieldAllWhole _ _ Z     _ (Whole _ :: _)  _  = Refl
readFieldAllWhole s e (S k) t (Whole _ :: fs) ok = readFieldAllWhole s e k t fs ok
readFieldAllWhole _ _ _     _ (Open _ :: _)   ok = absurd ok

public export
0 StaticPromoteStepLaw : Type
StaticPromoteStepLaw =
  (oracle : HostOracle) -> (prog : List FnGraph) -> (self : FnGraph) ->
  (u : UOpId) -> (r : RegionId) -> (xs : List UOpId) ->
  (sid, cid : Nat) -> (vs : List Val) -> (h : Heap) ->
  ( nextWith oracle prog self (mkStmtNode u (TSum sid) r xs (InstCon sid cid FreshCell)).node vs h
      = Done (Right (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))
  , nextWith oracle prog self (mkStmtNode u (TSum sid) r xs (InstCon sid cid StaticCell)).node vs h
      = Done (Right (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
  , (ps : List Val) -> plain (MkCtorTag sid cid) (map Whole vs) h = Just ps ->
    construct StaticCell (MkCtorTag sid cid) (map Whole vs) h
      = construct FreshCell (MkCtorTag sid cid) (map Whole vs) h
  , plain (MkCtorTag sid cid) (map Whole vs) h = Nothing ->
    ( map Builtin.fst (contents {k = Cells} (At h.next) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h)))
        = Right (Cell (MkCtorTag sid cid) (map Whole vs))
    , map Builtin.fst (contents {k = Cells} (At h.next) (snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h)))
        = Right (Cell (MkCtorTag sid cid) (map Whole vs))
    , (tu, tv : UOpId) -> (tr : RegionId) ->
      ( nextWith oracle prog self (mkStmtNode tu (TInt W32 Unsigned) tr [tv] InstTag).node
          [(TSum sid ** VCell (At h.next))] (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
          = Done (Right (word W32 Unsigned (cast cid), snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h)))
      , nextWith oracle prog self (mkStmtNode tu (TInt W32 Unsigned) tr [tv] InstTag).node
          [(TSum sid ** VCell (At h.next))] (snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))
          = Done (Right (word W32 Unsigned (cast cid), snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))) )
    , (site : Site) -> (idx : Nat) -> (t : Ty) ->
      readField site idx t [(TSum sid ** VCell (At h.next))] (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
        = readField site idx t [(TSum sid ** VCell (At h.next))] (snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))
    , dupVal (TSum sid ** VCell (At h.next)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
        = Right (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
    , dropVal VDFull (TSum sid ** VCell (At h.next)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
        = Right (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
    , dropVal VDUnshare (TSum sid ** VCell (At h.next)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
        = Right (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
    , resetCell (VCell (At h.next)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
        = Right (Nothing, snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
    , isUniqueVal (TSum sid ** VCell (At h.next)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
        = Right False
    , dropVal VDUniqueDeep (TSum sid ** VCell (At h.next)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
        = Left (FaultDropStatic (the (Addr Cells) (At h.next)))
    , (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h)).liveAllocCount = h.liveAllocCount
    , heapTrace (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h)) = heapTrace h
    , heapTrace (snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h)) = heapTrace h
    , (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h)).frames = h.frames
    , (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h)).uncounted = h.uncounted ) )

0 staticCellObs :
  (oracle : HostOracle) -> (prog : List FnGraph) -> (self : FnGraph) ->
  (sid, cid : Nat) -> (vs : List Val) -> (nx : Nat) ->
  (objs : List (Nat, (j : Kind ** State j))) ->
  (cafs : List (CtorTag, (e : Ty ** Addr (Arrays e)))) ->
  (frames : List EvalFrame) -> (traceRev : List Event) ->
  (allocsMade, rcOpsCount : Nat) -> (uncounted : List Nat) ->
  (0 eqNx : (nx == nx) = True) ->
  (0 plEq : plain (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted) = Nothing) ->
  ( map Builtin.fst (contents {k = Cells} (At nx) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted))))
      = Right (Cell (MkCtorTag sid cid) (map Whole vs))
  , map Builtin.fst (contents {k = Cells} (At nx) (snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted))))
      = Right (Cell (MkCtorTag sid cid) (map Whole vs))
  , (tu, tv : UOpId) -> (tr : RegionId) ->
    ( nextWith oracle prog self (mkStmtNode tu (TInt W32 Unsigned) tr [tv] InstTag).node
        [(TSum sid ** VCell (At nx))] (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
        = Done (Right (word W32 Unsigned (cast cid), snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted))))
    , nextWith oracle prog self (mkStmtNode tu (TInt W32 Unsigned) tr [tv] InstTag).node
        [(TSum sid ** VCell (At nx))] (snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
        = Done (Right (word W32 Unsigned (cast cid), snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))) )
  , (site : Site) -> (idx : Nat) -> (t : Ty) ->
    readField site idx t [(TSum sid ** VCell (At nx))] (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
      = readField site idx t [(TSum sid ** VCell (At nx))] (snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
  , dupVal (TSum sid ** VCell (At nx)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
      = Right (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
  , dropVal VDFull (TSum sid ** VCell (At nx)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
      = Right (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
  , dropVal VDUnshare (TSum sid ** VCell (At nx)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
      = Right (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
  , resetCell (VCell (At nx)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
      = Right (Nothing, snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
  , isUniqueVal (TSum sid ** VCell (At nx)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
      = Right False
  , dropVal VDUniqueDeep (TSum sid ** VCell (At nx)) (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
      = Left (FaultDropStatic (the (Addr Cells) (At nx)))
  , (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted))).liveAllocCount
      = (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted).liveAllocCount
  , heapTrace (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
      = heapTrace (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)
  , heapTrace (snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)))
      = heapTrace (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted)
  , (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted))).frames = frames
  , (snd (construct StaticCell (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frames traceRev allocsMade rcOpsCount uncounted))).uncounted = uncounted )
staticCellObs _ _ _ sid cid vs nx objs cafs frames traceRev allocsMade rcOpsCount uncounted eqNx plEq =
  rewrite plEq in rewrite eqNx in
    ( Refl
    , Refl
    , \_, _, _ => (Refl, Refl)
    , \site, idx, t => readFieldAllWhole site idx idx t (map Whole vs) (mapWholeAll vs)
    , Refl
    , Refl
    , Refl
    , Refl
    , Refl
    , Refl
    , Refl
    , Refl
    , Refl
    , Refl
    , Refl )

0 staticConFreshStep : (oracle : HostOracle) -> (prog : List FnGraph) -> (self : FnGraph) ->
                       (u : UOpId) -> (r : RegionId) -> (xs : List UOpId) ->
                       (sid, cid : Nat) -> (vs : List Val) -> (h : Heap) ->
                       (0 ok : decEqTy (TSum sid) (TSum sid) = Yes Refl) ->
                       nextWith oracle prog self (mkStmtNode u (TSum sid) r xs (InstCon sid cid FreshCell)).node vs h
                         = Done (Right (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))
staticConFreshStep _ _ _ _ _ _ sid cid vs h ok with (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h)
  _ | (v, h2) = rewrite ok in Refl

0 staticConStaticStep : (oracle : HostOracle) -> (prog : List FnGraph) -> (self : FnGraph) ->
                        (u : UOpId) -> (r : RegionId) -> (xs : List UOpId) ->
                        (sid, cid : Nat) -> (vs : List Val) -> (h : Heap) ->
                        (0 ok : decEqTy (TSum sid) (TSum sid) = Yes Refl) ->
                        nextWith oracle prog self (mkStmtNode u (TSum sid) r xs (InstCon sid cid StaticCell)).node vs h
                          = Done (Right (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h))
staticConStaticStep _ _ _ _ _ _ sid cid vs h ok with (construct StaticCell (MkCtorTag sid cid) (map Whole vs) h)
  _ | (v, h2) = rewrite ok in Refl

export
0 staticPromoteStepLaw : StaticPromoteStepLaw
staticPromoteStepLaw oracle prog self u r xs sid cid vs (MkHeap nx objs cs frs tr am rc unc)
  with (decEqTy (TSum sid) (TSum sid)) proof ok
  _ | No no = void (no Refl)
  _ | Yes Refl =
    ( staticConFreshStep oracle prog self u r xs sid cid vs (MkHeap nx objs cs frs tr am rc unc) ok
    , staticConStaticStep oracle prog self u r xs sid cid vs (MkHeap nx objs cs frs tr am rc unc) ok
    , \_, plEq => rewrite plEq in Refl
    , \plEq => staticCellObs oracle prog self sid cid vs nx objs cs frs tr am rc unc (equalNatSelf nx) plEq )

-- Concrete nested constant promotion positive observation on `emptyHeap`:
-- inner = Con(0, 0, [10]), outer = Con(0, 1, [20, inner]).
public export
nestedInnerFields : List Field
nestedInnerFields = [Whole (TInt W64 Signed ** word W64 Signed 10)]

public export
nestedOuterFields : Value (TSum 0) -> List Field
nestedOuterFields vIn = [Whole (TInt W64 Signed ** word W64 Signed 20), Whole (TSum 0 ** vIn)]

public export
nestedFreshOuter : (Value (TSum 0), Heap)
nestedFreshOuter =
  let (vIn, h1) = construct FreshCell (MkCtorTag 0 0) nestedInnerFields emptyHeap
  in construct FreshCell (MkCtorTag 0 1) (nestedOuterFields vIn) h1

public export
nestedStaticOuter : (Value (TSum 0), Heap)
nestedStaticOuter =
  let (vIn, h1) = construct StaticCell (MkCtorTag 0 0) nestedInnerFields emptyHeap
  in construct StaticCell (MkCtorTag 0 1) (nestedOuterFields vIn) h1

export
0 nestedConstPromoObs :
  let (vF, hF) = Sweep.nestedFreshOuter
      (vS, hS) = Sweep.nestedStaticOuter
      aOut = the (Addr Cells) (At 2)
      aIn  = the (Addr Cells) (At 1)
  in ( vF = VCell aOut
     , vS = VCell aOut
     , map Builtin.fst (contents aOut hS) = map Builtin.fst (contents aOut hF)
     , map Builtin.fst (contents aIn hS) = map Builtin.fst (contents aIn hF)
     , readField (Node (fst (allot emptyBound))) 0 (TInt W64 Signed) [(TSum 0 ** vS)] hS = Right (word W64 Signed 20)
     , readField (Node (fst (allot emptyBound))) 0 (TInt W64 Signed) [(TSum 0 ** vF)] hF = Right (word W64 Signed 20)
     , readField (Node (fst (allot emptyBound))) 0 (TInt W64 Signed) [(TSum 0 ** VCell aIn)] hS = Right (word W64 Signed 10)
     , dupVal (TSum 0 ** vS) hS = Right hS
     , dropVal VDFull (TSum 0 ** vS) hS = Right hS
     , dropVal VDUnshare (TSum 0 ** vS) hS = Right hS
     , dropVal VDUniqueDeep (TSum 0 ** vS) hS = Left (FaultDropStatic aOut)
     , hS.liveAllocCount = 0 )
nestedConstPromoObs with (decEqTy (TInt W64 Signed) (TInt W64 Signed))
  _ | No no = void (no Refl)
  _ | Yes Refl = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

failing "Can't solve constraint"
  0 negStaticPromoteChangedTag :
    (oracle : HostOracle) -> (prog : List FnGraph) -> (self : FnGraph) ->
    (tu, tv : UOpId) -> (tr : RegionId) ->
    let (_, hS) = Sweep.nestedStaticOuter
    in nextWith oracle prog self (mkStmtNode tu (TInt W32 Unsigned) tr [tv] InstTag).node
         [(TSum 0 ** VCell (At 2))] hS
         = Done (Right (word W32 Unsigned 0, hS))
  negStaticPromoteChangedTag _ _ _ _ _ _ = Refl

failing "Mismatch between"
  0 negStaticDropUniqueOk :
    let (_, hS) = Sweep.nestedStaticOuter
    in dropVal VDUniqueDeep (TSum 0 ** VCell (At 2)) hS = Right hS
  negStaticDropUniqueOk = Refl
