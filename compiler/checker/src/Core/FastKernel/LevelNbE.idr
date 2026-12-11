-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| De Bruijn level Normalization-by-Evaluation (NbE) and memoized conversion
||| checker over `TermArena` in rank-2 `Linear.ST`.
|||
||| Neutral variables carry De Bruijn *levels* (`Level`), eliminating all
||| weakening/shifting under binders. Closures store a 2-word `(offset, len)`
||| `EnvSlice` into an append-only flat value slab (`STVec`). Conversion
||| short-circuits on `TermId`/`ValId` identity, handles lambda and record eta,
||| and memoizes proven-equal `(ValId, ValId)` pairs in an open-addressed set.
module Core.FastKernel.LevelNbE

import Core.FastKernel.TermArena
import Data.Bits
import Data.Maybe
import Linear.ST

%hide Prelude.(>>)
%default total

public export
record Level where
  constructor MkLevel
  raw : Bits32
public export
Eq Level where
  a == b = a.raw == b.raw
public export zeroLevel : Level; zeroLevel = MkLevel 0
public export nextLevel : Level -> Level; nextLevel l = MkLevel (l.raw + 1)

public export
record ValId where
  constructor MkValId
  raw : Bits32
public export
Eq ValId where
  a == b = a.raw == b.raw
public export
Show ValId where
  show v = "v" ++ show v.raw

||| Contiguous half-open slice `[offset, offset + len)` in `NbEState.envSlab`.
public export
record EnvSlice where
  constructor MkEnvSlice
  offset, len : Bits32
public export emptyEnv : EnvSlice; emptyEnv = MkEnvSlice 0 0

public export
data EvalResult a = EvalOk a | EvalExhausted
public export
Eq a => Eq (EvalResult a) where
  EvalOk x == EvalOk y = x == y
  EvalExhausted == EvalExhausted = True
  _ == _ = False

public export
data ConvResult = ConvEq | ConvNeq | ConvExhausted
public export
Eq ConvResult where
  ConvEq == ConvEq = True
  ConvNeq == ConvNeq = True
  ConvExhausted == ConvExhausted = True
  _ == _ = False
public export
Show ConvResult where
  show ConvEq = "ConvEq"
  show ConvNeq = "ConvNeq"
  show ConvExhausted = "ConvExhausted"

public export
data ValNode
  = VType | VLit Bits64 | VVar Level | VRef DefId
  | VApp ValId ValId | VPrimApp PrimOp ValId ValId | VProj Bits32 ValId
  | VIf ValId EnvSlice TermId TermId | VMatch Bits32 ValId EnvSlice TermId TermId
  | VLam EnvSlice TermId | VPi Bits8 ValId EnvSlice TermId | VCon Bits32 Bits32 EnvSlice

-- Open-Addressed Bits64 Pair Set for `(ValId, ValId)` Conversion Memoization
-- Since `v1 == v2` short-circuits first, `lo < hi` => `hi >= 1`, so packed key
-- `(lo << 32) | hi` is strictly non-zero and `0` is an exact empty sentinel.
data PairBuf : (0 s : Type) -> Type where
  MkPairBuf : (cap : Nat) -> (mask : Bits64) -> (slots : STArray s cap Bits64) -> PairBuf s
record PairSet (0 s : Type) where
  constructor MkPairSet
  countRef : STRef s Nat; bufRef : STRef s (PairBuf s)

packPair : Bits32 -> Bits32 -> Bits64
packPair a b = prim__or_Bits64 (prim__shl_Bits64 (cast (if a < b then a else b)) 32) (cast (if a < b then b else a))

hashPair64 : Bits64 -> Bits64
hashPair64 k0 =
  let k1 = prim__xor_Bits64 k0 (prim__shr_Bits64 k0 33) * 0xff51afd7ed558ccd
      k2 = prim__xor_Bits64 k1 (prim__shr_Bits64 k1 33) * 0xc4ceb9fe1a85ec53
  in prim__xor_Bits64 k2 (prim__shr_Bits64 k2 33)

newPairSet : Nat -> ST s (PairSet s)
newPairSet cap = let c = max 64 cap in do
  slts <- newSTArray c (the Bits64 0)
  pure (MkPairSet !(newSTRef (the Nat 0)) !(newSTRef (MkPairBuf c (cast (minus c 1)) slts)))

probePair : PairBuf s -> Bits64 -> Bool -> ST s Bool
probePair (MkPairBuf cap mask slots) key doInsert = do
  let h = hashPair64 key
  stepRef <- newSTRef (the Bits64 0); resRef <- newSTRef False
  whileFuelST cap (do
    step <- readSTRef stepRef
    let idx : Nat = cast (prim__and_Bits64 (h + step) mask)
    v <- map (fromMaybe 0) (readSTArrayNat slots idx)
    ifST (v == 0)
      (do whenST doInsert (do writeSTArrayNat slots idx key; writeSTRef resRef True); pure False)
      (ifST (v == key) (do whenST (not doInsert) (writeSTRef resRef True); pure False)
        (do writeSTRef stepRef (step + 1); pure True)))
  readSTRef resRef

rehashPairSet : PairSet s -> ST s ()
rehashPairSet ps = do
  MkPairBuf oldCap _ oldSlots <- readSTRef ps.bufRef
  let newCap = oldCap * 2
  newSlots <- newSTArray newCap (the Bits64 0)
  let newBuf = MkPairBuf newCap (cast (minus newCap 1)) newSlots
  forRangeST 0 oldCap (\i => do
    v <- map (fromMaybe 0) (readSTArrayNat oldSlots i)
    whenST (v /= 0) (do _ <- probePair newBuf v True; pure ()))
  writeSTRef ps.bufRef newBuf

containsPair : PairSet s -> Bits32 -> Bits32 -> ST s Bool
containsPair ps a b = probePair !(readSTRef ps.bufRef) (packPair a b) False

insertPair : PairSet s -> Bits32 -> Bits32 -> ST s ()
insertPair ps a b = do
  cnt <- readSTRef ps.countRef; MkPairBuf cap _ _ <- readSTRef ps.bufRef
  whenST (cnt * 2 >= cap) (rehashPairSet ps)
  whenST !(probePair !(readSTRef ps.bufRef) (packPair a b) True) (modifySTRef ps.countRef S)

-- NbE State & Append-Only Flat Value Environment Slab

public export
record NbEState (0 s : Type) where
  constructor MkNbEState
  vals : STVec s ValNode; envSlab : STVec s ValId; closedCache : STTable s ValId
  convMemo : PairSet s; memoHitsRef : STRef s Nat; convStepRef : STRef s Nat

export newNbEState : Nat -> ST s (NbEState s)
newNbEState hint = pure (MkNbEState
  !(newSTVec (max 256 hint)) !(newSTVec (max 256 hint)) !(newSTTable (max 64 hint))
  !(newPairSet 256) !(newSTRef (the Nat 0)) !(newSTRef (the Nat 0)))
export pushVal : NbEState s -> ValNode -> ST s ValId; pushVal st nd = map (MkValId . cast) (pushSTVec st.vals nd)
export readVal : NbEState s -> ValId -> ST s ValNode; readVal st vid = map (fromMaybe VType) (readSTVec st.vals (cast vid.raw))
export memoHits : NbEState s -> ST s Nat; memoHits st = readSTRef st.memoHitsRef
export convSteps : NbEState s -> ST s Nat; convSteps st = readSTRef st.convStepRef
export slabLen : NbEState s -> ST s Nat; slabLen st = lenSTVec st.envSlab

||| Append-only persistent env extension: O(1) zero-copy when extending the
||| current slab tip (every linear binder chain), copying only on branch reuse.
export
extendEnv : NbEState s -> EnvSlice -> ValId -> ST s EnvSlice
extendEnv st (MkEnvSlice off len) v = do
  tip <- lenSTVec st.envSlab
  ifST (len == 0)
    (do idx <- pushSTVec st.envSlab v; pure (MkEnvSlice (cast idx) 1))
    (ifST (cast off + cast len == tip)
      (do _ <- pushSTVec st.envSlab v; pure (MkEnvSlice off (len + 1)))
      (do let newOff : Bits32 = cast tip
          forRangeST 0 (cast len) (\i => do
            mv <- readSTVec st.envSlab (cast off + i)
            _ <- pushSTVec st.envSlab (fromMaybe (MkValId 0) mv); pure ())
          _ <- pushSTVec st.envSlab v
          pure (MkEnvSlice newOff (len + 1))))

lookupEnvIx : NbEState s -> EnvSlice -> Bits32 -> ST s ValId
lookupEnvIx st (MkEnvSlice off len) ix =
  ifST (ix < len)
    (do mv <- readSTVec st.envSlab (cast off + cast (len - 1 - ix))
        case mv of Just vid => pure vid; Nothing => pushVal st (VVar (MkLevel ix)))
    (pushVal st (VVar (MkLevel ix)))

envSliceEq : NbEState s -> EnvSlice -> EnvSlice -> ST s Bool
envSliceEq st (MkEnvSlice o1 l1) (MkEnvSlice o2 l2) =
  ifST (l1 /= l2) (pure False)
    (ifST (o1 == o2 || l1 == 0) (pure True)
      (foldRangeST 0 (cast l1) True (\eq, i => ifST (not eq) (pure False)
        (do a <- readSTVec st.envSlab (cast o1 + i); b <- readSTVec st.envSlab (cast o2 + i); pure (a == b)))))

evalBind : EvalResult a -> (a -> ST s (EvalResult b)) -> ST s (EvalResult b)
evalBind EvalExhausted _ = pure EvalExhausted
evalBind (EvalOk x) k = k x

-- Evaluator (`evalTerm`, `appVal`, `projVal`) — Total, Zero Shifting
mutual
  export appVal : TermArena s -> NbEState s -> ValId -> ValId -> Nat -> ST s (EvalResult ValId)
  appVal _ _ _ _ Z = pure EvalExhausted
  appVal arena st fnId argId (S k) = case !(readVal st fnId) of
    VLam env body => do env1 <- extendEnv st env argId; evalTerm arena st env1 body k
    VCon tag ar args =>
      ifST (args.len < ar) (do args1 <- extendEnv st args argId; map EvalOk (pushVal st (VCon tag ar args1)))
        (map EvalOk (pushVal st (VApp fnId argId)))
    _ => map EvalOk (pushVal st (VApp fnId argId))

  export projVal : TermArena s -> NbEState s -> Bits32 -> ValId -> ST s ValId
  projVal _ st idx valId = case !(readVal st valId) of
    VCon _ _ args =>
      ifST (idx < args.len)
        (case !(readSTVec st.envSlab (cast args.offset + cast idx)) of Just fv => pure fv; Nothing => pushVal st (VProj idx valId))
        (pushVal st (VProj idx valId))
    _ => pushVal st (VProj idx valId)

  evalNode : TermArena s -> NbEState s -> EnvSlice -> TermNode -> Nat -> ST s (EvalResult ValId)
  evalNode arena st env nd k = case nd of
    TType         => map EvalOk (pushVal st VType)
    TLit n        => map EvalOk (pushVal st (VLit n))
    TLocal ix     => map EvalOk (lookupEnvIx st env ix)
    TCon tag ar   => map EvalOk (pushVal st (VCon tag ar emptyEnv))
    TLam body     => map EvalOk (pushVal st (VLam env body))
    TPi r dom cod => evalBind !(evalTerm arena st env dom k) (\dv => map EvalOk (pushVal st (VPi r dv env cod)))
    TLet val _ b  => evalBind !(evalTerm arena st env val k) (\vv => do env1 <- extendEnv st env vv; evalTerm arena st env1 b k)
    TRef rawDef   => case !(lookupDef arena (MkDefId rawDef)) of
      Just d => ifST (d.transparency == Transparent) (evalTerm arena st emptyEnv d.body k) (map EvalOk (pushVal st (VRef (MkDefId rawDef))))
      Nothing => map EvalOk (pushVal st (VRef (MkDefId rawDef)))
    TApp f a => evalBind !(evalTerm arena st env f k) (\fv => evalBind !(evalTerm arena st env a k) (\av => appVal arena st fv av k))
    TPrimOp op a b => evalBind !(evalTerm arena st env a k) (\av => evalBind !(evalTerm arena st env b k) (\bv =>
      case (!(readVal st av), !(readVal st bv)) of
        (VLit x, VLit y) => map EvalOk (pushVal st (VLit (evalPrimOp op x y)))
        _ => map EvalOk (pushVal st (VPrimApp op av bv))))
    TProj idx a => evalBind !(evalTerm arena st env a k) (map EvalOk . projVal arena st idx)
    TIf c t e => evalBind !(evalTerm arena st env c k) (\cv => case !(readVal st cv) of
      VLit x => ifST (x /= 0) (evalTerm arena st env t k) (evalTerm arena st env e k)
      _ => map EvalOk (pushVal st (VIf cv env t e)))
    TMatchTag tag s h m => evalBind !(evalTerm arena st env s k) (\sv => case !(readVal st sv) of
      VCon ctag _ _ => ifST (ctag == tag) (evalTerm arena st env h k) (evalTerm arena st env m k)
      _ => map EvalOk (pushVal st (VMatch tag sv env h m)))

  export evalTerm : TermArena s -> NbEState s -> EnvSlice -> TermId -> Nat -> ST s (EvalResult ValId)
  evalTerm _ _ _ _ Z = pure EvalExhausted
  evalTerm arena st env tid (S k) =
    ifST (env.len == 0)
      (case !(lookupST st.closedCache (cast tid.raw)) of
         Just vid => pure (EvalOk vid)
         Nothing  => do
           res <- evalNode arena st env !(readTerm arena tid) k
           case res of
             EvalOk vid => do insertST st.closedCache (cast tid.raw) vid; pure (EvalOk vid)
             EvalExhausted => pure EvalExhausted)
      (evalNode arena st env !(readTerm arena tid) k)

-- Readback (Level -> Index in 1 Subtraction, Zero Shifting)

export
quoteVal : TermArena s -> NbEState s -> Level -> ValId -> Nat -> ST s (EvalResult TermId)
quoteVal _ _ _ _ Z = pure EvalExhausted
quoteVal arena st lvl vid (S k) = case !(readVal st vid) of
  VType    => map EvalOk (mkType arena)
  VLit n   => map EvalOk (mkLit arena n)
  VVar l   => map EvalOk (mkLocal arena (if lvl.raw > l.raw then lvl.raw - 1 - l.raw else 0))
  VRef d   => map EvalOk (mkRef arena d)
  VApp f a => evalBind !(quoteVal arena st lvl f k) (\ft => evalBind !(quoteVal arena st lvl a k) (\at => map EvalOk (mkApp arena ft at)))
  VPrimApp op a b => evalBind !(quoteVal arena st lvl a k) (\at => evalBind !(quoteVal arena st lvl b k) (\bt => map EvalOk (mkPrim arena op at bt)))
  VProj idx a => evalBind !(quoteVal arena st lvl a k) (\at => map EvalOk (mkProj arena idx at))
  VLam env body => do
    env1 <- extendEnv st env !(pushVal st (VVar lvl))
    evalBind !(evalTerm arena st env1 body k) (\bv => evalBind !(quoteVal arena st (nextLevel lvl) bv k) (map EvalOk . mkLam arena))
  VPi r dom env cod => evalBind !(quoteVal arena st lvl dom k) (\dt => do
    env1 <- extendEnv st env !(pushVal st (VVar lvl))
    evalBind !(evalTerm arena st env1 cod k) (\cv => evalBind !(quoteVal arena st (nextLevel lvl) cv k) (map EvalOk . mkPi arena r dt)))
  VCon tag ar args => do
    hd <- mkCon arena tag ar
    foldRangeST 0 (cast args.len) (EvalOk hd) (\acc, i => evalBind acc (\cur => do
      mv <- readSTVec st.envSlab (cast args.offset + i)
      evalBind !(quoteVal arena st lvl (fromMaybe (MkValId 0) mv) k) (map EvalOk . mkApp arena cur)))
  VIf c env t e => evalBind !(quoteVal arena st lvl c k) (\ct =>
    evalBind !(evalTerm arena st env t k) (\tv => evalBind !(quoteVal arena st lvl tv k) (\tt =>
      evalBind !(evalTerm arena st env e k) (\ev => evalBind !(quoteVal arena st lvl ev k) (map EvalOk . mkIf arena ct tt)))))
  VMatch tag s env h m => evalBind !(quoteVal arena st lvl s k) (\sT =>
    evalBind !(evalTerm arena st env h k) (\hv => evalBind !(quoteVal arena st lvl hv k) (\ht =>
      evalBind !(evalTerm arena st env m k) (\mv => evalBind !(quoteVal arena st lvl mv k) (map EvalOk . mkMatchTag arena tag sT ht)))))

------------------------------------------------------------------------------
-- Conversion Checker (O(1) Identity + Lambda/Record Eta + Pair Memoization)
------------------------------------------------------------------------------

convAnd : ConvResult -> ST s ConvResult -> ST s ConvResult
convAnd ConvEq act = act
convAnd r _ = pure r

mutual
  convClosures : TermArena s -> NbEState s -> Level -> EnvSlice -> TermId -> EnvSlice -> TermId -> Nat -> ST s ConvResult
  convClosures arena st lvl e1 b1 e2 b2 k =
    ifST (b1 == b2 && !(envSliceEq st e1 e2)) (pure ConvEq) (do
      fresh <- pushVal st (VVar lvl)
      ifST (e1.offset == e2.offset && e1.len == e2.len)
        (do e' <- extendEnv st e1 fresh
            EvalOk r1 <- evalTerm arena st e' b1 k | EvalExhausted => pure ConvExhausted
            EvalOk r2 <- evalTerm arena st e' b2 k | EvalExhausted => pure ConvExhausted
            convVal arena st (nextLevel lvl) r1 r2 k)
        (do e1' <- extendEnv st e1 fresh; e2' <- extendEnv st e2 fresh
            EvalOk r1 <- evalTerm arena st e1' b1 k | EvalExhausted => pure ConvExhausted
            EvalOk r2 <- evalTerm arena st e2' b2 k | EvalExhausted => pure ConvExhausted
            convVal arena st (nextLevel lvl) r1 r2 k))

  convEtaLam : TermArena s -> NbEState s -> Level -> EnvSlice -> TermId -> ValId -> Nat -> ST s ConvResult
  convEtaLam arena st lvl env body other k = do
    fresh <- pushVal st (VVar lvl); env' <- extendEnv st env fresh
    EvalOk r1 <- evalTerm arena st env' body k | EvalExhausted => pure ConvExhausted
    EvalOk r2 <- appVal arena st other fresh k | EvalExhausted => pure ConvExhausted
    convVal arena st (nextLevel lvl) r1 r2 k

  convTermsInEnv : TermArena s -> NbEState s -> Level -> EnvSlice -> TermId -> EnvSlice -> TermId -> Nat -> ST s ConvResult
  convTermsInEnv arena st lvl e1 t1 e2 t2 k = do
    EvalOk v1 <- evalTerm arena st e1 t1 k | EvalExhausted => pure ConvExhausted
    EvalOk v2 <- evalTerm arena st e2 t2 k | EvalExhausted => pure ConvExhausted
    convVal arena st lvl v1 v2 k

  convEnvSlices : TermArena s -> NbEState s -> Level -> EnvSlice -> EnvSlice -> Nat -> ST s ConvResult
  convEnvSlices arena st lvl (MkEnvSlice o1 l1) (MkEnvSlice o2 l2) k =
    ifST (l1 /= l2) (pure ConvNeq)
      (foldRangeST 0 (cast l1) ConvEq (\acc, i => convAnd acc (do
        a <- readSTVec st.envSlab (cast o1 + i); b <- readSTVec st.envSlab (cast o2 + i)
        convVal arena st lvl (fromMaybe (MkValId 0) a) (fromMaybe (MkValId 0) b) k)))

  convEtaRecord : TermArena s -> NbEState s -> Level -> EnvSlice -> ValId -> Nat -> ST s ConvResult
  convEtaRecord arena st lvl (MkEnvSlice off len) other k =
    foldRangeST 0 (cast len) ConvEq (\acc, i => convAnd acc (do
      mv <- readSTVec st.envSlab (cast off + i); pv <- projVal arena st (cast i) other
      convVal arena st lvl (fromMaybe (MkValId 0) mv) pv k))

  export
  convVal : TermArena s -> NbEState s -> Level -> ValId -> ValId -> Nat -> ST s ConvResult
  convVal arena st lvl v1 v2 fuel =
    ifST (v1 == v2) (pure ConvEq) (do
      ifST !(containsPair st.convMemo v1.raw v2.raw)
        (do modifySTRef st.memoHitsRef S; pure ConvEq)
        (case fuel of
          Z => pure ConvExhausted
          S k => do
            modifySTRef st.convStepRef S
            res <- case (!(readVal st v1), !(readVal st v2)) of
              (VType, VType)             => pure ConvEq
              (VLit a, VLit b)           => pure (if a == b then ConvEq else ConvNeq)
              (VVar l1, VVar l2)         => pure (if l1 == l2 then ConvEq else ConvNeq)
              (VRef d1, VRef d2)         => pure (if d1 == d2 then ConvEq else ConvNeq)
              (VApp f1 a1, VApp f2 a2)   => convAnd !(convVal arena st lvl f1 f2 k) (convVal arena st lvl a1 a2 k)
              (VPrimApp o1 a1 b1, VPrimApp o2 a2 b2) =>
                ifST (o1 /= o2) (pure ConvNeq) (convAnd !(convVal arena st lvl a1 a2 k) (convVal arena st lvl b1 b2 k))
              (VProj i1 a1, VProj i2 a2) => ifST (i1 /= i2) (pure ConvNeq) (convVal arena st lvl a1 a2 k)
              (VLam e1 b1, VLam e2 b2)   => convClosures arena st lvl e1 b1 e2 b2 k
              (VLam e1 b1, _)            => convEtaLam arena st lvl e1 b1 v2 k
              (_, VLam e2 b2)            => convEtaLam arena st lvl e2 b2 v1 k
              (VPi r1 d1 e1 c1, VPi r2 d2 e2 c2) =>
                ifST (r1 /= r2) (pure ConvNeq) (convAnd !(convVal arena st lvl d1 d2 k) (convClosures arena st lvl e1 c1 e2 c2 k))
              (VCon t1 a1 xs1, VCon t2 a2 xs2) =>
                ifST (t1 /= t2 || a1 /= a2) (pure ConvNeq) (convEnvSlices arena st lvl xs1 xs2 k)
              (VCon t1 a1 xs1, _) =>
                ifST (xs1.len == a1 && !(isEtaRecordTag arena t1)) (convEtaRecord arena st lvl xs1 v2 k) (pure ConvNeq)
              (_, VCon t2 a2 xs2) =>
                ifST (xs2.len == a2 && !(isEtaRecordTag arena t2)) (convEtaRecord arena st lvl xs2 v1 k) (pure ConvNeq)
              (VIf c1 e1 t1 f1, VIf c2 e2 t2 f2) =>
                convAnd !(convVal arena st lvl c1 c2 k)
                  (convAnd !(convTermsInEnv arena st lvl e1 t1 e2 t2 k) (convTermsInEnv arena st lvl e1 f1 e2 f2 k))
              (VMatch g1 s1 e1 h1 m1, VMatch g2 s2 e2 h2 m2) =>
                ifST (g1 /= g2) (pure ConvNeq)
                  (convAnd !(convVal arena st lvl s1 s2 k)
                    (convAnd !(convTermsInEnv arena st lvl e1 h1 e2 h2 k) (convTermsInEnv arena st lvl e1 m1 e2 m2 k)))
              _ => pure ConvNeq
            whenST (res == ConvEq) (insertPair st.convMemo v1.raw v2.raw)
            pure res))

||| Top-level conversion of two interned terms under `env` at level `lvl`.
export
convTerm : TermArena s -> NbEState s -> Level -> EnvSlice -> TermId -> TermId -> Nat -> ST s ConvResult
convTerm arena st lvl env t1 t2 fuel =
  ifST (t1 == t2) (pure ConvEq) (do
    EvalOk v1 <- evalTerm arena st env t1 fuel | EvalExhausted => pure ConvExhausted
    EvalOk v2 <- evalTerm arena st env t2 fuel | EvalExhausted => pure ConvExhausted
    convVal arena st lvl v1 v2 fuel)
