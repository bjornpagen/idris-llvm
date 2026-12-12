-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Cranelift-style single-pass acyclic e-graph optimizer (`aegraph`) in `Linear.ST`.
||| Strictly O(N), zero saturation loops, bounded `maxEClassAlts = 4` per e-class,
||| `STUnionFind` congruence closure, dual-epoch `pureGvn`/`heapGvn` separation,
||| and target-aware deterministic extraction minimizing `(cost, opCode, nodeId)`.
module UOp.Pass.Aegraph

import Data.Bits
import Data.List
import Data.Maybe
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.RewritePure
import UOp.Pass.STTables
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- 1. Stats, FP contraction policy, target cost model, deterministic order, and barrier classification
public export maxEClassAlts : Nat; maxEClassAlts = 4
public export ChoiceKey : Type; ChoiceKey = (Nat, Bits8, UOpId)
||| Floating-point contraction policy: `FpStrict` enforces IEEE-754 two-rounding
||| semantics (never contracts `fmul + fadd -> fma` or unfuses explicit `AluFma`);
||| `FpAllowContract` permits bidirectional FMA fusion/unfusion according to `tgt.hasFma`.
public export data FpContract = FpStrict | FpAllowContract
public export Eq FpContract where FpStrict == FpStrict = True; FpAllowContract == FpAllowContract = True; _ == _ = False
public export
record AegraphStats where
  constructor MkAegraphStats
  eclassesMerged, rewritesAdded, gvnHits, nodesExtracted, nodesEliminated : Nat
public export
Eq AegraphStats where a == b = a.eclassesMerged == b.eclassesMerged && a.rewritesAdded == b.rewritesAdded && a.gvnHits == b.gvnHits && a.nodesExtracted == b.nodesExtracted && a.nodesEliminated == b.nodesEliminated
public export
Show AegraphStats where show s = "AegraphStats{merged=" ++ show s.eclassesMerged ++ ", rewrites=" ++ show s.rewritesAdded ++ ", gvn=" ++ show s.gvnHits ++ ", extracted=" ++ show s.nodesExtracted ++ ", elim=" ++ show s.nodesEliminated ++ "}"
public export zeroAegraphStats : AegraphStats; zeroAegraphStats = MkAegraphStats 0 0 0 0 0
public export addAegraphStats : AegraphStats -> AegraphStats -> AegraphStats
addAegraphStats a b = MkAegraphStats (a.eclassesMerged + b.eclassesMerged) (a.rewritesAdded + b.rewritesAdded) (a.gvnHits + b.gvnHits) (a.nodesExtracted + b.nodesExtracted) (a.nodesEliminated + b.nodesEliminated)

public export targetOpCost : HwTarget -> Op -> ArgPayload -> Nat
targetOpCost _ OpConst _ = 0; targetOpCost _ OpParam _ = 0; targetOpCost _ OpWhere _ = 2; targetOpCost _ OpArrayIndex _ = 4
targetOpCost tgt OpAlu (ArgAlu a) = case a of
  AluFma => if tgt.hasFma then 3 else 10; AluMul => 3; AluFAdd => 3; AluFSub => 3; AluFMul => 3; AluXor => 2
  AluUDiv => 18; AluURem => 18; AluEuclidDiv => 18; AluEuclidMod => 18; AluFDiv => 18; AluFPow => 18
  AluSqrt => 12; AluSin => 12; AluCos => 12; AluTan => 12; AluASin => 12; AluACos => 12; AluATan => 12; AluExp => 12; AluLog => 12; AluRecip => 12; _ => 1
targetOpCost _ _ _ = 1

||| Strict deterministic tie-breaking `(targetCost, opCode, nodeId)` for `stage 2 == stage 3`.
public export isBetterChoice : ChoiceKey -> ChoiceKey -> Bool
isBetterChoice (c1, o1, i1) (c2, o2, i2) = if c1 /= c2 then c1 < c2 else if o1 /= o2 then o1 < o2 else i1 < i2
isCommAlu : AluOp -> Bool
isCommAlu a = case a of AluAdd => True; AluMul => True; AluAnd => True; AluOr => True; AluXor => True; AluMin => True; AluMax => True; AluEq => True; AluNe => True; AluFAdd => True; AluFMul => True; AluFEq => True; AluFNe => True; _ => False
public export isMemBarrierStmt : UOpNode -> Bool
isMemBarrierStmt nd = case (nd.op, nd.arg) of
  (OpExtCall, ArgExtSym sid nm) => maybe True (\bs => let s = builtinExtSym bs in s.mem == MemWrite || s.flags.writesRc) (resolveBuiltinSym sid nm)
  (OpApply, _) => True; (OpBarrier, _) => True; (OpLoop, _) => True; (OpRange, _) => True; (OpReduce, _) => True; (OpJoin, _) => True; _ => opWritesMemory nd.op
isPureExtNode : UOpNode -> Bool
isPureExtNode nd = case (nd.op, nd.arg) of
  (OpExtCall, ArgExtSym sid nm) => maybe False (extCanHashCons . builtinExtSym) (resolveBuiltinSym sid nm)
  _ => False
isAePureNode : UOpNode -> Bool
isAePureNode nd = opRole nd.op == RolePure || isPureExtNode nd

-- 2. Dual-epoch `ScopedGvn`: `PlanePure` (never evicted) vs `PlaneHeap` (O(1) epoch barrier)
public export data GvnPlane = PlanePure | PlaneHeap
public export data ScopeMode = ScopeShare | ScopeBarrier | ScopeIsolated
public export
record GvnEntry where
  constructor MkGvnEntry
  epoch : Nat; op : Op; ty : Ty; srcs : List UOpId; arg : ArgPayload; id : UOpId
public export lookupEpochEntries : Nat -> Op -> Ty -> List UOpId -> ArgPayload -> List GvnEntry -> Maybe UOpId
lookupEpochEntries _ _ _ _ _ [] = Nothing; lookupEpochEntries ep o t ss a (e :: es) = if e.epoch == ep && e.op == o && e.ty == t && e.srcs == ss && e.arg == a then Just e.id else lookupEpochEntries ep o t ss a es
public export
data AllOlderEpoch : Nat -> List GvnEntry -> Type where
  AOENil  : AllOlderEpoch ep []
  AOECons : (e.epoch == ep) = False -> AllOlderEpoch ep es -> AllOlderEpoch ep (e :: es)
||| Universal barrier-eviction proof: monotonic heap epoch bump invalidates every pre-barrier heap read.
public export epochBarrierEvictsHeap : (ep : Nat) -> (o : Op) -> (t : Ty) -> (ss : List UOpId) -> (a : ArgPayload) -> (es : List GvnEntry) -> AllOlderEpoch ep es -> lookupEpochEntries ep o t ss a es = Nothing
epochBarrierEvictsHeap _ _ _ _ _ [] AOENil = Refl; epochBarrierEvictsHeap ep o t ss a (_ :: es) (AOECons neq rest) = rewrite neq in epochBarrierEvictsHeap ep o t ss a es rest

mix64 : Bits64 -> Bits64 -> Bits64; mix64 h v = xor h v * 0x100000001b3
hashGvnKey : Nat -> Op -> Ty -> List UOpId -> ArgPayload -> Bits64
hashGvnKey ep o t ss a =
  mix64 (foldl (\acc, u => mix64 acc (cast u)) (mix64 (mix64 (mix64 0xcbf29ce484222325 (cast ep)) (cast (opCode o))) (cast (tyTag t))) ss) $ case a of
    ArgNone => 0
    ArgAlu x => case x of AluLop3 imm => mix64 (mix64 11 62) (cast imm); _ => mix64 11 (cast (aluOpCode x))
    ArgCast x => mix64 12 (cast (castOpCode x))
    ArgField s c f => mix64 (mix64 (mix64 13 (cast s)) (cast c)) (cast f); ArgLoad m => mix64 14 (cast (loadModeCode m)); ArgArrayView rk => mix64 15 (cast rk); ArgExtSym sid _ => mix64 16 (cast sid)
    ArgConst cv => case cv of CBits w s r => mix64 (mix64 (cast (widthCode w)) (cast (signedCode s))) (cast (maskBits w r)); CF64 b => mix64 4 b; CBool b => if b then 2 else 3; CChar c => mix64 5 (cast (ord c)); CBig n => mix64 6 (cast n); CStr s => mix64 7 (cast (length s)); CAtom s c => mix64 (mix64 8 (cast s)) (cast c); _ => 9
    _ => 17
nextPow2 : Nat -> Nat; nextPow2 target = go 12 64 where go : Nat -> Nat -> Nat; go Z p = p; go (S k) p = if p >= target then p else go k (p * 2)
record GvnTable (0 s : Type) where
  constructor MkGvnTable
  mask : Bits64; buckets : STIdTable s (List GvnEntry); trail : STVec s Nat
export
record ScopedGvn (0 s : Type) where
  constructor MkScopedGvn
  pureTbl, heapTbl : GvnTable s; isoEp, nextIso, heapEp, nextHeap : STRef s Nat
export newScopedGvn : Nat -> ST s (ScopedGvn s)
newScopedGvn h = let szP = nextPow2 (max 64 (h * 2)); szH = nextPow2 (max 64 h) in pure (MkScopedGvn (MkGvnTable (cast (minus szP 1)) !(newSTIdTable szP []) !(newSTVec (max 32 h))) (MkGvnTable (cast (minus szH 1)) !(newSTIdTable szH []) !(newSTVec (max 32 h))) !(newSTRef 0) !(newSTRef 0) !(newSTRef 0) !(newSTRef 0))
export evictHeapGvn : ScopedGvn s -> ST s (); evictHeapGvn g = do n <- readSTRef g.nextHeap; writeSTRef g.nextHeap (S n); writeSTRef g.heapEp (S n)
export withGvnScope : ScopedGvn s -> ScopeMode -> ST s a -> ST s a
withGvnScope g mode act = do
  pl <- lenSTVec g.pureTbl.trail; hl <- lenSTVec g.heapTbl.trail; ie <- readSTRef g.isoEp; he <- readSTRef g.heapEp
  case mode of ScopeShare => pure (); ScopeBarrier => evictHeapGvn g; ScopeIsolated => do n <- readSTRef g.nextIso; writeSTRef g.nextIso (S n); writeSTRef g.isoEp (S n); evictHeapGvn g
  res <- act; rb g.pureTbl pl; rb g.heapTbl hl; writeSTRef g.isoEp ie; writeSTRef g.heapEp he; pure res
  where rb : GvnTable s -> Nat -> ST s (); rb t sv = forRangeST sv !(lenSTVec t.trail) (\_ => whenJustST !(popSTVec t.trail) (\b => modifyIdTable t.buckets b (drop 1)))
planeOf : ScopedGvn s -> GvnPlane -> (GvnTable s, STRef s Nat); planeOf g PlanePure = (g.pureTbl, g.isoEp); planeOf g PlaneHeap = (g.heapTbl, g.heapEp)
bucketIdx : GvnTable s -> Nat -> Op -> Ty -> List UOpId -> ArgPayload -> Nat; bucketIdx tbl ep o t ss a = cast (hashGvnKey ep o t ss a .&. tbl.mask)
export lookupGvn : ScopedGvn s -> GvnPlane -> Op -> Ty -> List UOpId -> ArgPayload -> ST s (Maybe UOpId); lookupGvn g pl o t ss a = let (tbl, epR) = planeOf g pl in do ep <- readSTRef epR; pure (lookupEpochEntries ep o t ss a !(readIdTableOr tbl.buckets (bucketIdx tbl ep o t ss a) []))
export insertGvn : ScopedGvn s -> GvnPlane -> Op -> Ty -> List UOpId -> ArgPayload -> UOpId -> ST s (); insertGvn g pl o t ss a u = let (tbl, epR) = planeOf g pl in do ep <- readSTRef epR; idx <- pure (bucketIdx tbl ep o t ss a); modifyIdTable tbl.buckets idx (MkGvnEntry ep o t ss a u ::); _ <- pushSTVec tbl.trail idx; pure ()

-- 3. Acyclic `AeGraph` backed by `STUnionFind` + unified `EClass` (`maxEClassAlts = 4`)
public export
record EClass where
  constructor MkEClass
  alts : List UOpId; best : ChoiceKey; rank : Nat; constOf : Maybe ConstVal
emptyClass : Nat -> EClass; emptyClass cap = MkEClass [] (999999999, 255, cap) 0 Nothing
export
record AeGraph (0 s : Type) where
  constructor MkAeGraph
  fpMode : FpContract; tgt : HwTarget; cap : Nat; nextId : STRef s UOpId; uf : STUnionFind s; nodes : STIdTable s (Maybe UOpNode); classes : STIdTable s EClass
  gvn : ScopedGvn s; conInfo : STNatMap s (Nat, ConInfo); resetSet : STBitSet s; inNodes : STIdTable s (Maybe UOpNode); pureDone : STBitSet s; keptStmts : STIdTable s (List UOpId)
  mergedRef, rwRef, gvnHitRef : STRef s Nat
export newAeGraph : FpContract -> HwTarget -> (inCap, aeCap, rgnCap : Nat) -> ST s (AeGraph s)
newAeGraph fpMode tgt inCap aeCap rgnCap = pure (MkAeGraph fpMode tgt aeCap !(newSTRef inCap) !(newSTUnionFind aeCap) !(newSTIdTable aeCap Nothing) !(newSTIdTable aeCap (emptyClass aeCap)) !(newScopedGvn (max 64 inCap)) !(newSTNatMap (max 16 (divNatNZ inCap 4 ItIsSucc))) !(newSTBitSet (max 1 inCap)) !(newSTIdTable (max 1 inCap) Nothing) !(newSTBitSet aeCap) !(newSTIdTable (max 1 rgnCap) []) !(newSTRef 0) !(newSTRef 0) !(newSTRef 0))
readClass : AeGraph s -> UOpId -> ST s EClass; readClass ae u = readIdTableOr ae.classes !(findUF ae.uf u) (emptyClass ae.cap)
export extractBest : AeGraph s -> UOpId -> ST s ChoiceKey; extractBest ae u = map (.best) (readClass ae u)
nodeTyOf : AeGraph s -> EClass -> ST s (Maybe Ty); nodeTyOf ae ec = map (map (.ty)) (readIdTableOr ae.nodes (snd (snd ec.best)) Nothing)
dedupUIds : List UOpId -> List UOpId; dedupUIds [] = []; dedupUIds (x :: xs) = if elem x xs then dedupUIds xs else x :: dedupUIds xs
mapListST : (a -> ST s b) -> List a -> ST s (List b); mapListST f xs = do acc <- newSTRef (the (List b) []); forEachST xs (\x => do y <- f x; modifySTRef acc (y ::)); map reverse (readSTRef acc)
maxRankOf : AeGraph s -> List UOpId -> ST s Nat; maxRankOf _ [] = pure 0; maxRankOf ae (u :: us) = do ec <- readClass ae u; map (max (S ec.rank)) (maxRankOf ae us)

nodeDagCost : AeGraph s -> Op -> ArgPayload -> List UOpId -> ST s Nat
nodeDagCost ae op arg repSrcs = let uniq = dedupUIds repSrcs in pure (targetOpCost ae.tgt op arg + minus !(goSum uniq 0) !(goSh uniq uniq 0))
  where
    cOf : UOpId -> ST s Nat; cOf r = map Builtin.fst (extractBest ae r)
    goSum : List UOpId -> Nat -> ST s Nat; goSum [] a = pure a; goSum (r :: rs) a = goSum rs (a + !(cOf r))
    anyRep : List UOpId -> UOpId -> ST s Bool; anyRep [] _ = pure False; anyRep (x :: xs) t = ifST (!(findUF ae.uf x) == t) (pure True) (anyRep xs t)
    inOth : UOpId -> List UOpId -> ST s Bool; inOth _ [] = pure False; inOth t (o :: os) = ifST (o == t) (inOth t os) (do (_, _, bid) <- extractBest ae o; hit <- (case !(readIdTableOr ae.nodes bid Nothing) of Just nd => if isAePureNode nd && nd.op /= OpConst then anyRep nd.src t else pure False; Nothing => pure False); ifST hit (pure True) (inOth t os))
    goSh : List UOpId -> List UOpId -> Nat -> ST s Nat; goSh [] _ a = pure a; goSh (r :: rs) u a = ifST !(inOth r u) (goSh rs u (a + !(cOf r))) (goSh rs u a)

unionInto : AeGraph s -> UOpId -> UOpId -> ST s UOpId
unionInto ae src dst = do
  rs <- findUF ae.uf src; rd <- findUF ae.uf dst
  ifST (rs == rd) (pure rd) (do
    cd <- readIdTableOr ae.classes rd (emptyClass ae.cap); cs <- readIdTableOr ae.classes rs (emptyClass ae.cap)
    whenST !(unionUF ae.uf rd rs) (modifySTRef ae.mergedRef S); rNew <- findUF ae.uf rd
    let keepSrc = cs.rank <= cd.rank && not (null cs.alts)
        alts' = if keepSrc then take maxEClassAlts (cd.alts ++ filter (\a => not (elem a cd.alts)) cs.alts) else cd.alts
        best' = if keepSrc && isBetterChoice cs.best cd.best then cs.best else cd.best
    writeIdTable ae.classes rNew (MkEClass alts' best' cd.rank (case cd.constOf of Just _ => cd.constOf; Nothing => cs.constOf)); pure rNew)
setClassNode : AeGraph s -> UOpId -> UOpNode -> Nat -> Nat -> Maybe ConstVal -> ST s UOpId
setClassNode ae u nd cost rk mcv = do writeIdTable ae.nodes u (Just nd); setBitST ae.pureDone u; r <- findUF ae.uf u; writeIdTable ae.classes r (MkEClass [u] (cost, opCode nd.op, u) rk mcv); pure r
canonSrcs : AeGraph s -> Op -> ArgPayload -> List UOpId -> ST s (List UOpId)
canonSrcs ae OpAlu (ArgAlu a) [r1, r2] = ifST (not (isCommAlu a)) (pure [r1, r2]) (do e1 <- readClass ae r1; e2 <- readClass ae r2; pure (case (e1.constOf, e2.constOf) of (Just _, Nothing) => [r2, r1]; (Nothing, Just _) => [r1, r2]; _ => if r1 <= r2 then [r1, r2] else [r2, r1]))
canonSrcs _ _ _ ss = pure ss
internFresh : AeGraph s -> Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> Maybe ConstVal -> ST s UOpId
internFresh ae op ty home rawSrcs arg mcv = do
  srcs <- canonSrcs ae op arg !(mapListST (findUF ae.uf) rawSrcs)
  case !(lookupGvn ae.gvn PlanePure op ty srcs arg) of
    Just h => findUF ae.uf h
    Nothing => do nid <- readSTRef ae.nextId; ifST (nid < ae.cap) (do writeSTRef ae.nextId (S nid); r <- setClassNode ae nid (MkUOpNode nid op 0 ty home srcs arg) !(nodeDagCost ae op arg srcs) !(maxRankOf ae srcs) mcv; insertGvn ae.gvn PlanePure op ty srcs arg r; pure r) (pure 0)
internConst : AeGraph s -> RegionId -> Ty -> ConstVal -> ST s UOpId; internConst ae h t c = internFresh ae OpConst t h [] (ArgConst c) (Just c)
attachAlt : AeGraph s -> UOpId -> Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> ST s ()
attachAlt ae cls op ty home rawSrcs arg = do
  repSrcs <- canonSrcs ae op arg !(mapListST (findUF ae.uf) rawSrcs); rCls <- findUF ae.uf cls; ec <- readIdTableOr ae.classes rCls (emptyClass ae.cap)
  whenST (not (elem rCls repSrcs) && length ec.alts < maxEClassAlts) (
    case !(ifST (not (isHeapReadOp op)) (lookupGvn ae.gvn PlanePure op ty repSrcs arg) (pure Nothing)) of
      Just h => do rh <- findUF ae.uf h; whenST (rh /= rCls) (do modifySTRef ae.gvnHitRef S; _ <- unionInto ae rCls rh; pure ())
      Nothing => do aid <- readSTRef ae.nextId; whenST (aid < ae.cap) (do
                      writeSTRef ae.nextId (S aid); writeIdTable ae.nodes aid (Just (MkUOpNode aid op 0 ty home repSrcs arg)); setBitST ae.pureDone aid
                      cost <- nodeDagCost ae op arg repSrcs; needRk <- maxRankOf ae repSrcs; _ <- unionUF ae.uf rCls aid; rNew <- findUF ae.uf rCls
                      let cand : ChoiceKey = (cost, opCode op, aid)
                      writeIdTable ae.classes rNew (MkEClass (if elem aid ec.alts then ec.alts else ec.alts ++ [aid]) (if isBetterChoice cand ec.best then cand else ec.best) (max ec.rank needRk) ec.constOf)
                      modifySTRef ae.rwRef S; whenST (not (isHeapReadOp op)) (insertGvn ae.gvn PlanePure op ty repSrcs arg rNew)))

-- 4. Pure algebraic, FMA, branchless `OpWhere`, strength-reduction, and bitwise rules
pow2Int : Nat -> Integer; pow2Int Z = 1; pow2Int (S k) = 2 * pow2Int k
exactPow2 : Width -> Integer -> Maybe Nat; exactPow2 w v = go 1 (widthBits w) where go : Nat -> Nat -> Maybe Nat; go _ Z = Nothing; go k (S r) = if k >= widthBits w then Nothing else if pow2Int k == v then Just k else go (S k) r
bitsVal : Maybe ConstVal -> Maybe (Width, Signedness, Integer); bitsVal (Just (CBits w s raw)) = Just (w, s, maskBits w raw); bitsVal _ = Nothing
invertCmp : AluOp -> Maybe (AluOp, Bool)
invertCmp AluEq = Just (AluNe, False); invertCmp AluNe = Just (AluEq, False); invertCmp AluSLt = Just (AluSLe, True); invertCmp AluSLe = Just (AluSLt, True); invertCmp AluULt = Just (AluULe, True); invertCmp AluULe = Just (AluULt, True); invertCmp _ = Nothing

foldBinId : AluOp -> Ty -> UOpId -> UOpId -> Maybe ConstVal -> Maybe ConstVal -> Maybe (Either UOpId ConstVal)
foldBinId aop ty r1 r2 (Just c1) (Just c2) = map Right (evalAluConst aop ty [c1, c2])
foldBinId aop ty r1 r2 _ mc2 =
  let zc : Maybe (Either UOpId ConstVal); zc = case ty of TInt w s => Just (Right (CBits w s 0)); _ => Nothing
      z2 = (case bitsVal mc2 of Just (_, _, 0) => True; _ => False); o2 = (case bitsVal mc2 of Just (_, _, 1) => True; _ => False); all2 = (case bitsVal mc2 of Just (w, _, u) => u == widthMod w - 1; _ => False) in
  case aop of
    AluAdd => if z2 then Just (Left r1) else Nothing; AluSub => if z2 then Just (Left r1) else if r1 == r2 then zc else Nothing
    AluMul => if o2 then Just (Left r1) else if z2 then zc else Nothing; AluAnd => if r1 == r2 || all2 then Just (Left r1) else if z2 then zc else Nothing
    AluOr  => if r1 == r2 || z2 then Just (Left r1) else if all2 then Just (Left r2) else Nothing; AluXor => if r1 == r2 then zc else if z2 then Just (Left r1) else Nothing
    AluShlS => if z2 then Just (Left r1) else Nothing; AluShlU => if z2 then Just (Left r1) else Nothing; AluShrS => if z2 then Just (Left r1) else Nothing; AluShrU => if z2 then Just (Left r1) else Nothing
    AluUDiv => if o2 then Just (Left r1) else Nothing; AluEuclidDiv => if o2 then Just (Left r1) else Nothing; AluURem => if o2 then zc else Nothing; AluEuclidMod => if o2 then zc else Nothing
    AluMin => (case ty of TInt _ _ => if r1 == r2 then Just (Left r1) else Nothing; _ => Nothing); AluMax => (case ty of TInt _ _ => if r1 == r2 then Just (Left r1) else Nothing; _ => Nothing)
    AluEq => if r1 == r2 then Just (Right (CBool True)) else Nothing; AluNe => if r1 == r2 then Just (Right (CBool False)) else Nothing
    AluSLe => if r1 == r2 then Just (Right (CBool True)) else Nothing; AluULe => if r1 == r2 then Just (Right (CBool True)) else Nothing
    AluSLt => if r1 == r2 then Just (Right (CBool False)) else Nothing; AluULt => if r1 == r2 then Just (Right (CBool False)) else Nothing; _ => Nothing

data AssocRes = ARNone | ARSelf | ARConst Integer | ARBin AluOp Integer
combineAssoc : Width -> AluOp -> AluOp -> Integer -> Integer -> AssocRes
combineAssoc w op1 op2 c1 c2 = case (op1, op2) of
  (AluAdd, AluAdd) => let c = bitAdd w c1 c2 in if c == 0 then ARSelf else ARBin AluAdd c
  (AluAdd, AluSub) => let c = bitSub w c2 c1 in if c == 0 then ARSelf else ARBin AluAdd c
  (AluSub, AluAdd) => let c = bitSub w c1 c2 in if c == 0 then ARSelf else ARBin AluAdd c
  (AluSub, AluSub) => let c = bitAdd w c1 c2 in if c == 0 then ARSelf else ARBin AluSub c
  (AluXor, AluXor) => let c = bitXor w c1 c2 in if c == 0 then ARSelf else ARBin AluXor c
  (AluMul, AluMul) => let c = bitMul w c1 c2 in if c == 0 then ARConst 0 else if c == 1 then ARSelf else ARBin AluMul c
  (AluAnd, AluAnd) => let c = bitAnd w c1 c2 in if c == 0 then ARConst 0 else ARBin AluAnd c
  (AluOr,  AluOr)  => let c = bitOr w c1 c2 in if c == widthMod w - 1 then ARConst c else ARBin AluOr c
  (AluOr,  AluAnd) => if bitOr w c1 c2 == widthMod w - 1 then ARBin AluOr c2 else ARNone
  (AluAnd, AluOr)  => let m = bitAnd w c1 c2 in if m == c2 then ARConst c2 else if m == 0 then ARBin AluAnd c2 else ARNone
  _ => ARNone

findAlt : AeGraph s -> UOpId -> (UOpNode -> Maybe a) -> ST s (Maybe a)
findAlt ae cls f = go !(map (.alts) (readClass ae cls)) where go : List UOpId -> ST s (Maybe a); go [] = pure Nothing; go (u :: us) = case !(readIdTableOr ae.nodes u Nothing) >>= f of Just x => pure (Just x); Nothing => go us
matchUn : AeGraph s -> UOpId -> AluOp -> ST s (Maybe UOpId)
matchUn ae c op = case !(findAlt ae c (\n => case (n.op, n.arg, n.src) of (OpAlu, ArgAlu a, [x]) => if a == op then Just x else Nothing; _ => Nothing)) of Just x => map Just (findUF ae.uf x); Nothing => pure Nothing
matchBin : AeGraph s -> UOpId -> (AluOp -> Bool) -> ST s (Maybe (AluOp, UOpId, UOpId))
matchBin ae c p = case !(findAlt ae c (\n => case (n.op, n.arg, n.src) of (OpAlu, ArgAlu a, [x, y]) => if p a then Just (a, x, y) else Nothing; _ => Nothing)) of Just (a, x, y) => pure (Just (a, !(findUF ae.uf x), !(findUF ae.uf y))); Nothing => pure Nothing
matchBinC : AeGraph s -> UOpId -> (AluOp -> Bool) -> ST s (Maybe (AluOp, UOpId, Integer))
matchBinC ae c p = case !(matchBin ae c p) of Nothing => pure Nothing; Just (a, rx, ry) => pure (case bitsVal !(map (.constOf) (readClass ae ry)) of Just (_, _, v) => Just (a, rx, v); Nothing => Nothing)

pairCancel : AeGraph s -> AluOp -> UOpId -> UOpId -> Bool -> Bool -> ST s (Maybe UOpId)
pairCancel ae op r1 r2 sym other = do
  m1 <- chk r1 r2; case m1 of Just u => pure (Just u); Nothing => if sym then chk r2 r1 else pure Nothing
  where chk : UOpId -> UOpId -> ST s (Maybe UOpId); chk a b = do m <- matchBin ae a (== op); pure (case m of Just (_, x, y) => if y == b then Just (if other then x else b) else if x == b then Just (if other then y else b) else Nothing; Nothing => Nothing)

mulStrength : AeGraph s -> UOpId -> RegionId -> Width -> Signedness -> UOpId -> Integer -> ST s ()
mulStrength ae cls home w sgn x u =
  let ty = TInt w sgn; shl = case sgn of Signed => AluShlS; Unsigned => AluShlU
      sc : Nat -> Maybe AluOp -> ST s ()
      sc k mop = do kc <- internConst ae home ty (canonicalBits w sgn (cast k))
                    case mop of Nothing => attachAlt ae cls OpAlu ty home [x, kc] (ArgAlu shl); Just op => (do sh <- internFresh ae OpAlu ty home [x, kc] (ArgAlu shl) Nothing; attachAlt ae cls OpAlu ty home [sh, x] (ArgAlu op)) in
  ifST (u == widthMod w - 1) (attachAlt ae cls OpAlu ty home [x] (ArgAlu AluNeg)) (ifST (u == 2) (attachAlt ae cls OpAlu ty home [x, x] (ArgAlu AluAdd))
    (case exactPow2 w u of
      Just k => sc k Nothing
      Nothing => case (if u >= 3 then exactPow2 w (u - 1) else Nothing) of
        Just k => sc k (Just AluAdd)
        Nothing => case (if u >= 7 then exactPow2 w (u + 1) else Nothing) of Just k => whenST (k >= 3) (sc k (Just AluSub)); Nothing => pure ()))
emitMulC : AeGraph s -> UOpId -> RegionId -> Width -> Signedness -> UOpId -> Integer -> ST s (Maybe UOpId)
emitMulC ae cls home w s x v = let ty = TInt w s in
  ifST (v == 0) (map Just (internConst ae home ty (CBits w s 0))) (ifST (v == 1) (pure (Just x)) (do
    kc <- internConst ae home ty (canonicalBits w s v); attachAlt ae cls OpAlu ty home [x, kc] (ArgAlu AluMul); mulStrength ae cls home w s x v; pure Nothing))

tryCollapse : AeGraph s -> Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> ST s (Maybe UOpId)
tryCollapse ae OpConst ty home _ (ArgConst cv) = map Just (internConst ae home ty cv)
tryCollapse ae OpCast ty home [r0] (ArgCast cop) = do
  e0 <- readClass ae r0
  case e0.constOf >>= evalCastConst cop ty of
    Just cv => map Just (internConst ae home ty cv)
    Nothing => ifST (!(nodeTyOf ae e0) == Just ty && (cop == CastBitcast || cop == CastSExt || cop == CastZExt || cop == CastTrunc)) (pure (Just r0))
      (case !(findAlt ae r0 (\i => case (cop, i.op, i.arg, i.src) of (CastTrunc, OpCast, ArgCast ic, [x]) => if ic == CastZExt || ic == CastSExt then Just x else Nothing; (CastBitcast, OpCast, ArgCast CastBitcast, [x]) => Just x; _ => Nothing)) of
        Nothing => pure Nothing; Just x => do rx <- findUF ae.uf x; ex <- readClass ae rx; pure (if !(nodeTyOf ae ex) == Just ty then Just rx else Nothing))
tryCollapse ae OpWhere _ _ [c, t, f] ArgNone = do
  ec <- readClass ae c; et <- readClass ae t; ef <- readClass ae f
  pure (case ec.constOf of Just (CBool True) => Just t; Just (CBool False) => Just f; _ => if t == f then Just t else case (et.constOf, ef.constOf) of (Just (CBool True), Just (CBool False)) => Just c; _ => Nothing)
tryCollapse ae OpAlu ty home [r0] (ArgAlu aop) = do e0 <- readClass ae r0; case e0.constOf >>= (\v => evalAluConst aop ty [v]) of Just cv => map Just (internConst ae home ty cv); Nothing => ifST (aop == AluNeg || aop == AluBitNot || aop == AluNot || aop == AluFNeg) (matchUn ae r0 aop) (pure Nothing)
tryCollapse ae OpAlu ty home [r1, r2] (ArgAlu aop) = do
  e1 <- readClass ae r1; e2 <- readClass ae r2
  case foldBinId aop ty r1 r2 e1.constOf e2.constOf of
    Just (Left u) => pure (Just u); Just (Right cv) => map Just (internConst ae home ty cv)
    Nothing => case aop of
      AluAdd => ifST (!(matchUn ae r2 AluNeg) == Just r1 || !(matchUn ae r1 AluNeg) == Just r2) (case ty of TInt w s => map Just (internConst ae home ty (CBits w s 0)); _ => pure Nothing) (do
        s1 <- matchBin ae r1 (== AluSub); s2 <- matchBin ae r2 (== AluSub)
        let r2Hit = case s2 of Just (_, x, y) => if y == r1 then Just x else Nothing; Nothing => Nothing
        pure (case s1 of Just (_, x, y) => if y == r2 then Just x else r2Hit; Nothing => r2Hit))
      AluSub => pairCancel ae AluAdd r1 r2 False True; AluAnd => pairCancel ae AluOr r1 r2 True False; AluOr => pairCancel ae AluAnd r1 r2 True False; AluXor => pairCancel ae AluXor r1 r2 True True; _ => pure Nothing
tryCollapse _ _ _ _ _ _ = pure Nothing

addEagerAlts : AeGraph s -> UOpId -> Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> ST s (Maybe UOpId)
addEagerAlts ae cls OpAlu _ home [r0] (ArgAlu AluNot) = do whenJustST !(matchBin ae r0 (isJust . invertCmp)) (\(a, x, y) => whenJustST (invertCmp a) (\(inv, sw) => attachAlt ae cls OpAlu TBool home (if sw then [y, x] else [x, y]) (ArgAlu inv))); pure Nothing
addEagerAlts ae cls OpAlu ty home [r1, r2] (ArgAlu aop) = do
  e2 <- readClass ae r2
  mAsc <- case (ty, bitsVal e2.constOf) of
    (TInt w s, Just (_, _, c2)) => do
      Just (ia, rx, c1) <- matchBinC ae r1 (\_ => True) | Nothing => pure Nothing
      case combineAssoc w aop ia c1 c2 of
        ARNone => pure Nothing; ARSelf => pure (Just rx); ARConst c => map Just (internConst ae home ty (canonicalBits w s c))
        ARBin AluMul c => emitMulC ae cls home w s rx c; ARBin op' c => do kc <- internConst ae home ty (canonicalBits w s c); attachAlt ae cls OpAlu ty home [rx, kc] (ArgAlu op'); pure Nothing
    _ => pure Nothing
  case mAsc of
    Just c => pure (Just c)
    Nothing => case aop of
      AluFAdd => do whenST (ae.fpMode == FpAllowContract && isFloatTy ty) (do whenJustST !(matchBin ae r1 (== AluFMul)) (\(_, a, b) => attachAlt ae cls OpAlu ty home [a, b, r2] (ArgAlu AluFma)); whenJustST !(matchBin ae r2 (== AluFMul)) (\(_, a, b) => attachAlt ae cls OpAlu ty home [a, b, r1] (ArgAlu AluFma))); pure Nothing
      AluAdd => case ty of TInt w s => (case (!(matchBinC ae r1 (== AluMul)), !(matchBinC ae r2 (== AluMul))) of (Just (_, x1, v1), Just (_, x2, v2)) => ifST (x1 == x2) (emitMulC ae cls home w s x1 (bitAdd w v1 v2)) (pure Nothing); _ => pure Nothing); _ => pure Nothing
      AluSub => do whenJustST !(matchUn ae r2 AluNeg) (\y => attachAlt ae cls OpAlu ty home [r1, y] (ArgAlu AluAdd)); pure Nothing
      AluMul => case (ty, bitsVal e2.constOf) of (TInt w s, Just (_, _, u)) => (do mulStrength ae cls home w s r1 u; pure Nothing); _ => pure Nothing
      AluXor => do whenJustST (bitsVal e2.constOf) (\(w, _, u) => whenST (u == widthMod w - 1) (attachAlt ae cls OpAlu ty home [r1] (ArgAlu AluBitNot))); pure Nothing
      AluAnd => (do deM AluOr; pure Nothing); AluOr => (do deM AluAnd; pure Nothing); _ => pure Nothing
  where deM : AluOp -> ST s (); deM dual = case (!(matchUn ae r1 AluBitNot), !(matchUn ae r2 AluBitNot)) of (Just a, Just b) => (do u <- internFresh ae OpAlu ty home [a, b] (ArgAlu dual) Nothing; attachAlt ae cls OpAlu ty home [u] (ArgAlu AluBitNot)); _ => pure ()
addEagerAlts ae cls OpAlu ty home [a, b, c] (ArgAlu AluFma) = do whenST (ae.fpMode == FpAllowContract && isFloatTy ty) (do m <- internFresh ae OpAlu ty home [a, b] (ArgAlu AluFMul) Nothing; attachAlt ae cls OpAlu ty home [m, c] (ArgAlu AluFAdd)); pure Nothing
addEagerAlts ae cls OpWhere ty home [c, t, f] ArgNone = do
  et <- readClass ae t; ef <- readClass ae f
  case (et.constOf, ef.constOf) of
    (Just (CBool False), Just (CBool True)) => do attachAlt ae cls OpAlu TBool home [c] (ArgAlu AluNot); pure Nothing
    _ => do
      whenJustST !(matchUn ae c AluNot) (\ci => attachAlt ae cls OpWhere ty home [ci, f, t] ArgNone)
      case ty of
        TInt w2 s2 => do
          whenJustST !(matchBin ae c (\a => a == AluSLt || a == AluSLe || a == AluULt || a == AluULe)) (\(cmp, rx, ry) =>
            whenST (((cmp == AluSLt || cmp == AluSLe) && s2 == Signed) || ((cmp == AluULt || cmp == AluULe) && s2 == Unsigned))
              (ifST (rx == t && ry == f) (attachAlt ae cls OpAlu ty home [rx, ry] (ArgAlu AluMin)) (whenST (rx == f && ry == t) (attachAlt ae cls OpAlu ty home [rx, ry] (ArgAlu AluMax)))))
          case (bitsVal et.constOf, bitsVal ef.constOf) of (Just (_, _, 1), Just (_, _, 0)) => tryZExt True w2 s2; (Just (_, _, 0), Just (_, _, 1)) => tryZExt False w2 s2; _ => pure Nothing
        _ => pure Nothing
  where tryZExt : Bool -> Width -> Signedness -> ST s (Maybe UOpId)
        tryZExt is10 w2 s2 = do
          Just (cmp, rx, kv) <- matchBinC ae c (\a => a == AluNe || a == AluEq) | Nothing => pure Nothing
          let ok = if is10 then (cmp == AluNe && kv == 0) || (cmp == AluEq && kv == 1) else (cmp == AluEq && kv == 0) || (cmp == AluNe && kv == 1)
          ifST (not ok) (pure Nothing) (case (!(matchBinC ae rx (\a => a == AluAnd || a == AluShrU)), !(nodeTyOf ae !(readClass ae rx))) of
            (Just (opB, _, bv), Just (TInt w1 s1)) => ifST (not ((opB == AluAnd && bv == 1) || (opB == AluShrU && bv == cast (minus (widthBits w1) 1)))) (pure Nothing)
              (ifST (widthBits w1 < widthBits w2) (do attachAlt ae cls OpCast ty home [rx] (ArgCast CastZExt); pure Nothing)
                (ifST (w1 == w2 && s1 == s2) (pure (Just rx)) (do attachAlt ae cls OpCast ty home [rx] (ArgCast (if w1 == w2 then CastBitcast else CastTrunc)); pure Nothing)))
            _ => pure Nothing)
addEagerAlts _ _ _ _ _ _ _ = pure Nothing

-- 5. Phase 1 (forward e-graph build) & Phase 2 (scoped elaboration + automatic DCE)
stmtKids : UOpNode -> (List (RegionId, ScopeMode), List RegionId)
stmtKids nd = case (nd.op, nd.arg) of
  (OpJoin, ArgRegion r) => ([], [r]); (OpLoop, ArgRegion r) => ([], [r]); (OpLambda, ArgLambda _ r) => ([(r, ScopeIsolated)], []); (OpMemoDelay, ArgMemoDelay _ r) => ([(r, ScopeIsolated)], [])
  (OpArrayUpdate, ArgArrayUpdate r) => ([(r, ScopeIsolated)], []); (OpArrayBuild, ArgArrayBuild _ r) => ([(r, ScopeBarrier)], []); (OpRange, ArgRange _ r) => ([(r, ScopeBarrier)], []); (OpReduce, ArgReduce _ r) => ([(r, ScopeBarrier)], []); _ => ([], [])
termKids : UOpNode -> List (RegionId, ScopeMode)
termKids tn = case (tn.op, tn.arg) of (OpSwitch, ArgSwitch arms d) => map (\(_, r) => (r, ScopeShare)) arms ++ [(d, ScopeShare)]; (OpWait, ArgWait r c) => [(r, ScopeBarrier), (c, ScopeBarrier)]; _ => []

mutual
  processPureId : Nat -> AeGraph s -> RegionId -> UOpId -> ST s UOpId
  processPureId Z ae _ u = findUF ae.uf u
  processPureId (S fuel) ae curR u = ifST !(testBitST ae.pureDone u) (findUF ae.uf u) (do
    Just nd <- readIdTableOr ae.inNodes u Nothing | Nothing => findUF ae.uf u
    ifST (not (isAePureNode nd)) (findUF ae.uf u) (do
      rSrcs <- canonSrcs ae nd.op nd.arg !(mapListST (processPureId fuel ae curR) nd.src)
      (isH, plane) <- pure (let h = isHeapReadOp nd.op in (h, if h then PlaneHeap else PlanePure))
      case !(ifST (nd.flags /= 0) (pure Nothing) (lookupGvn ae.gvn plane nd.op nd.ty rSrcs nd.arg)) of
        Just h => do setBitST ae.pureDone u; modifySTRef ae.gvnHitRef S; unionInto ae u h
        Nothing => case !(ifST (nd.flags /= 0 || isH) (pure Nothing) (tryCollapse ae nd.op nd.ty curR rSrcs nd.arg)) of
          Just t => do setBitST ae.pureDone u; modifySTRef ae.rwRef S; rT <- unionInto ae u t; whenST (nd.flags == 0) (insertGvn ae.gvn PlanePure nd.op nd.ty rSrcs nd.arg rT); pure rT
          Nothing => do
            r <- setClassNode ae u ({ src := rSrcs } nd) !(nodeDagCost ae nd.op nd.arg rSrcs) !(maxRankOf ae rSrcs) (case (nd.op, nd.arg) of (OpConst, ArgConst cv) => Just cv; _ => Nothing)
            whenST (nd.flags == 0) (insertGvn ae.gvn plane nd.op nd.ty rSrcs nd.arg r)
            case !(ifST (nd.flags /= 0 || isH) (pure Nothing) (addEagerAlts ae u nd.op nd.ty curR rSrcs nd.arg)) of Just t => (do modifySTRef ae.rwRef S; unionInto ae u t); Nothing => findUF ae.uf u))

  processRegionP1 : Nat -> AeGraph s -> STIdTable s (Maybe RegionNode) -> STBitSet s -> RegionId -> ST s ()
  processRegionP1 Z _ _ _ _ = pure ()
  processRegionP1 (S rFuel) ae rTbl vis rid = unlessST !(testBitST vis rid) (do
    setBitST vis rid; Just rn <- readIdTableOr rTbl rid Nothing | Nothing => pure ()
    withGvnScope ae.gvn (if isIsolatedRgnKind rn.kind then ScopeIsolated else ScopeShare) (do
      forEachST rn.params (\p => whenJustST !(readIdTableOr ae.inNodes p Nothing) (\nd => do _ <- setClassNode ae p nd 0 0 Nothing; pure ()))
      keptRev <- newSTRef (the (List UOpId) []); defRgns <- newSTRef (the (List RegionId) [])
      forEachST rn.stmts (\sid => whenJustST !(readIdTableOr ae.inNodes sid Nothing) (\nd => do
        rSrcs <- mapListST (processPureId (S ae.cap) ae rid) nd.src; nd1 <- pure ({ src := rSrcs } nd)
        ifST (isHeapReadOp nd1.op || nd1.op == OpLoad) (handleHeap rid sid nd1 keptRev)
          (ifST (isPureExtNode nd1 && nd1.flags == 0) (do _ <- processPureId (S ae.cap) ae rid sid; pure ()) (do
            _ <- setClassNode ae sid nd1 0 0 Nothing; modifySTRef keptRev (sid ::)
            case (nd1.op, nd1.arg) of (OpCon, ArgCon sId cId 0) => unlessST !(testBitST ae.resetSet sid) (insertNatMap ae.conInfo sid (!(readSTRef ae.gvn.heapEp), MkConInfo sid sId cId 0 rSrcs)); _ => pure ()
            (immK, latK) <- pure (stmtKids nd1); forEachST immK (\(kr, md) => withGvnScope ae.gvn md (processRegionP1 rFuel ae rTbl vis kr)); forEachST latK (\kr => modifySTRef defRgns (kr ::))
            whenST (isMemBarrierStmt nd1) (evictHeapGvn ae.gvn)))))
      writeIdTable ae.keptStmts rid !(map reverse (readSTRef keptRev))
      whenJustST !(readIdTableOr ae.inNodes rn.term Nothing) (\tn => do rSrcs <- mapListST (processPureId (S ae.cap) ae rid) tn.src; writeIdTable ae.nodes tn.nodeId (Just ({ src := rSrcs } tn)); forEachST (termKids tn) (\(kr, md) => withGvnScope ae.gvn md (processRegionP1 rFuel ae rTbl vis kr)))
      forEachST !(map reverse (readSTRef defRgns)) (\kr => withGvnScope ae.gvn ScopeBarrier (processRegionP1 rFuel ae rTbl vis kr))))
    where
      handleHeap : RegionId -> UOpId -> UOpNode -> STRef s (List UOpId) -> ST s ()
      handleHeap rid sid nd1 keptRev = do
        ep <- readSTRef ae.gvn.heapEp
        mFold <- case (nd1.op, nd1.arg, nd1.src) of
          (OpField, ArgField sId cId fi, [cell]) => case !(lookupNatMap ae.conInfo cell) of Just (cep, ci) => ifST (cep == ep && ci.sumId == sId && ci.ctorId == cId) (maybe (pure Nothing) (map Just . findUF ae.uf) (listNth fi ci.fields)) (pure Nothing); Nothing => pure Nothing
          (OpTag, ArgNone, [cell]) => case !(lookupNatMap ae.conInfo cell) of Just (cep, ci) => ifST (cep == ep) (map Just (internConst ae rid (TInt W32 Unsigned) (CBits W32 Unsigned (cast ci.ctorId)))) (pure Nothing); Nothing => do ec <- readClass ae cell; case ec.constOf of Just (CAtom _ cid) => map Just (internConst ae rid (TInt W32 Unsigned) (CBits W32 Unsigned (cast cid))); _ => pure Nothing
          _ => pure Nothing
        case mFold of
          Just t => do setBitST ae.pureDone sid; modifySTRef ae.rwRef S; _ <- unionInto ae sid t; pure ()
          Nothing => case !(ifST (nd1.flags == 0) (lookupGvn ae.gvn PlaneHeap nd1.op nd1.ty nd1.src nd1.arg) (pure Nothing)) of
            Just h => do setBitST ae.pureDone sid; modifySTRef ae.gvnHitRef S; _ <- unionInto ae sid h; pure ()
            Nothing => do _ <- setClassNode ae sid nd1 0 0 Nothing; whenST (nd1.flags == 0) (insertGvn ae.gvn PlaneHeap nd1.op nd1.ty nd1.src nd1.arg sid); modifySTRef keptRev (sid ::)

record ElabST (0 s : Type) where
  constructor MkElabST
  ae : AeGraph s; outN : STVec s UOpNode; outRTbl : STIdTable s (Maybe RegionNode); elabMap : STIdTable s (Maybe (Nat, UOpId)); elabTr : STVec s (UOpId, Maybe (Nat, UOpId)); isoEp, nextIso : STRef s Nat
bindElab : ElabST s -> UOpId -> UOpId -> ST s (); bindElab el rep oid = do _ <- pushSTVec el.elabTr (rep, !(readIdTableOr el.elabMap rep Nothing)); writeIdTable el.elabMap rep (Just (!(readSTRef el.isoEp), oid))
emitOut : ElabST s -> Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> ST s UOpId; emitOut el op fl ty h ss a = do oid <- lenSTVec el.outN; _ <- pushSTVec el.outN (MkUOpNode oid op fl ty h ss a); pure oid

mutual
  elabClass : Nat -> ElabST s -> RegionId -> UOpId -> ST s UOpId
  elabClass Z _ _ _ = pure 0
  elabClass (S f) el curR rawU = do
    rep <- findUF el.ae.uf rawU; ep <- readSTRef el.isoEp
    case !(readIdTableOr el.elabMap rep Nothing) of Just (e, oid) => ifST (e == ep) (pure oid) (mat f rep); Nothing => mat f rep
    where
      canonOut : Op -> ArgPayload -> List UOpId -> List UOpId -> ST s (List UOpId)
      canonOut OpAlu (ArgAlu a) [r1, r2] [o1, o2] = ifST (not (isCommAlu a)) (pure [o1, o2]) (do e1 <- readClass el.ae r1; e2 <- readClass el.ae r2; pure (case (e1.constOf, e2.constOf) of (Just _, Nothing) => [o2, o1]; (Nothing, Just _) => [o1, o2]; _ => if o1 <= o2 then [o1, o2] else [o2, o1]))
      canonOut _ _ _ os = pure os
      mat : Nat -> UOpId -> ST s UOpId; mat fuel rep = case !(readIdTableOr el.ae.nodes (snd (snd !(extractBest el.ae rep))) Nothing) of Nothing => pure 0; Just nd => do os <- canonOut nd.op nd.arg nd.src !(mapListST (elabClass fuel el curR) nd.src); oid <- emitOut el nd.op nd.flags nd.ty curR os nd.arg; bindElab el rep oid; pure oid

  elabRegionP2 : Nat -> ElabST s -> STIdTable s (Maybe RegionNode) -> STBitSet s -> RegionId -> ST s ()
  elabRegionP2 Z _ _ _ _ = pure ()
  elabRegionP2 (S rFuel) el rTbl vis rid = unlessST !(testBitST vis rid) (do
    setBitST vis rid; Just rn <- readIdTableOr rTbl rid Nothing | Nothing => pure ()
    savedTr <- lenSTVec el.elabTr; savedIso <- readSTRef el.isoEp
    whenST (isIsolatedRgnKind rn.kind) (do n <- readSTRef el.nextIso; writeSTRef el.nextIso (S n); writeSTRef el.isoEp (S n))
    outP <- mapListST (\p => case !(readIdTableOr el.ae.inNodes p Nothing) of Nothing => pure 0; Just nd => do oid <- emitOut el nd.op nd.flags nd.ty rid [] nd.arg; bindElab el !(findUF el.ae.uf p) oid; pure oid) rn.params
    outS <- newSTRef (the (List UOpId) []); defR <- newSTRef (the (List RegionId) [])
    forEachST !(readIdTableOr el.ae.keptStmts rid []) (\sid => whenJustST !(readIdTableOr el.ae.nodes sid Nothing) (\nd => do
      oid <- emitOut el nd.op nd.flags nd.ty rid !(mapListST (elabClass (S el.ae.cap) el rid) nd.src) nd.arg; bindElab el !(findUF el.ae.uf sid) oid; modifySTRef outS (oid ::)
      (immK, latK) <- pure (stmtKids nd); forEachST immK (\(kr, _) => elabRegionP2 rFuel el rTbl vis kr); forEachST latK (\kr => modifySTRef defR (kr ::))))
    Just tn <- readIdTableOr el.ae.nodes rn.term Nothing | Nothing => pure ()
    outT <- emitOut el tn.op tn.flags tn.ty rid !(mapListST (elabClass (S el.ae.cap) el rid) tn.src) tn.arg; writeIdTable el.outRTbl rid (Just (MkRegionNode rid rn.parent rn.kind outP !(map reverse (readSTRef outS)) outT))
    forEachST (termKids tn) (\(kr, _) => elabRegionP2 rFuel el rTbl vis kr); forEachST !(map reverse (readSTRef defR)) (\kr => elabRegionP2 rFuel el rTbl vis kr)
    forRangeST savedTr !(lenSTVec el.elabTr) (\_ => whenJustST !(popSTVec el.elabTr) (\(r, prev) => writeIdTable el.elabMap r prev)); writeSTRef el.isoEp savedIso)

public export aegraphFnWith : FpContract -> HwTarget -> TypeEnv -> FnGraph -> (FnGraph, AegraphStats)
aegraphFnWith fpMode tgt _ fg =
  let inCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes; rgnCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions; aeCap = max 32 (inCap + length fg.nodes * 8 + 32); rFuel = S (S (length fg.regions)) in
  runST (\s => do
    ae <- newAeGraph {s} fpMode tgt inCap aeCap rgnCap; rTbl <- newSTIdTable rgnCap (the (Maybe RegionNode) Nothing)
    forEachST fg.nodes (\nd => do writeIdTable ae.inNodes nd.nodeId (Just nd); case (nd.op, nd.src) of (OpReset, x :: _) => setBitST ae.resetSet x; _ => pure ())
    forEachST fg.regions (\rn => writeIdTable rTbl rn.rgnId (Just rn)); processRegionP1 rFuel ae rTbl !(newSTBitSet rgnCap) fg.root
    outN <- newSTVec (length fg.nodes); outRTbl <- newSTIdTable rgnCap (the (Maybe RegionNode) Nothing)
    elabRegionP2 rFuel (MkElabST ae outN outRTbl !(newSTIdTable aeCap Nothing) !(newSTVec (max 32 (length fg.nodes))) !(newSTRef 0) !(newSTRef 0)) rTbl !(newSTBitSet rgnCap) fg.root
    outR <- newSTVec (length fg.regions)
    forRangeST 0 rgnCap (\rid => whenJustST !(readIdTableOr outRTbl rid Nothing) (\rn => do _ <- pushSTVec outR rn; pure ()))
    ns' <- toListSTVec outN; rs' <- toListSTVec outR
    pure (MkFnGraph fg.fnName fg.params fg.retTy fg.root ns' rs', MkAegraphStats !(readSTRef ae.mergedRef) !(readSTRef ae.rwRef) !(readSTRef ae.gvnHitRef) (length ns') (minus (length fg.nodes) (length ns'))))

public export aegraphFn : HwTarget -> TypeEnv -> FnGraph -> (FnGraph, AegraphStats)
aegraphFn = aegraphFnWith FpAllowContract

public export aegraphModuleWith : FpContract -> HwTarget -> UIRModule -> (UIRModule, AegraphStats)
aegraphModuleWith fpMode tgt m = let tenv = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums) []; (fnsRev, st) = foldl (\(acc, s), fg => let (f1, s1) = aegraphFnWith fpMode tgt tenv fg in (f1 :: acc, addAegraphStats s s1)) ([], zeroAegraphStats) m.fns in ({ fns := reverse fnsRev } m, st)
public export aegraphModuleWithStats : HwTarget -> UIRModule -> (UIRModule, AegraphStats)
aegraphModuleWithStats = aegraphModuleWith FpStrict
public export aegraphModule : HwTarget -> UIRModule -> UIRModule; aegraphModule tgt m = Builtin.fst (aegraphModuleWithStats tgt m)
