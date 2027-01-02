-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified rewrite engine: sparse `(lo, hi)` interval + dominator path-condition
||| refinement (no 48x48 Miné DBM matrix), dominator-scoped pure & barrier-
||| invalidated read CSE, constructor eta/projection & switch folding, integrated
||| `SmallNat` (`TBig -> TInt W64 Signed`) unboxing over the shared `VBounds`
||| lattice, and interprocedural scalar-argument splitting.
module UOp.Pass.Rewrite.Engine

import Array
import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Pass.Body
import public UOp.Pass.Dce
import UOp.Pass.Graph
import UOp.Pass.OptNotes
import public UOp.Pass.Rewrite.Rules
import UOp.Pass.Tail.Loop
import UOp.Props
import UOp.Types
import UOp.Value

%hide Prelude.(>>)
%hide UOp.Pass.Graph.mkConstNode
%default total

-- ---------------------------------------------------------------------------
-- 1. Rewrite stats, errors, CSE key & dominator scope stack
-- ---------------------------------------------------------------------------

public export
record RewriteStats where
  constructor MkRewriteStats
  folded, csed, guardsEliminated, switchesFolded, dced : Nat

public export
Eq RewriteStats where
  a == b = a.folded == b.folded && a.csed == b.csed && a.guardsEliminated == b.guardsEliminated
        && a.switchesFolded == b.switchesFolded && a.dced == b.dced

public export
Show RewriteStats where
  show s = "RewriteStats{folded=" ++ show s.folded ++ ", csed=" ++ show s.csed
        ++ ", guards=" ++ show s.guardsEliminated ++ ", switches=" ++ show s.switchesFolded
        ++ ", dced=" ++ show s.dced ++ "}"

export zeroRewriteStats : RewriteStats
zeroRewriteStats = MkRewriteStats 0 0 0 0 0

public export
data RewriteError
  = ErrPureDepCycle UOpId | ErrRegionCycle RegionId | ErrMalformedSpine RegionId
  | ErrInvalidSplitPlan FnId | ErrMissingRef UOpId | ErrMissingRegion RegionId

public export
Show RewriteError where
  show (ErrPureDepCycle u)     = "pure dependency cycle at v" ++ show u
  show (ErrRegionCycle r)      = "region/splice cycle at r" ++ show r
  show (ErrMalformedSpine r)   = "malformed spine in region r" ++ show r
  show (ErrInvalidSplitPlan f) = "invalid split plan for fn" ++ show f
  show (ErrMissingRef u)       = "missing definition reference v" ++ show u
  show (ErrMissingRegion r)    = "missing region reference r" ++ show r

data CseKey = CKStr String | CKInt Nat Integer | CKAtom Nat Nat | CKOp Bits8 (List UOpId) | CKField UOpId Nat

cseTag : CseKey -> Nat
cseTag (CKStr _)     = 0
cseTag (CKInt _ _)   = 1
cseTag (CKAtom _ _)  = 2
cseTag (CKOp _ _)    = 3
cseTag (CKField _ _) = 4

Eq CseKey where
  CKStr a == CKStr b       = a == b
  CKInt t1 v1 == CKInt t2 v2 = t1 == t2 && v1 == v2
  CKAtom s1 c1 == CKAtom s2 c2 = s1 == s2 && c1 == c2
  CKOp o1 ss1 == CKOp o2 ss2 = o1 == o2 && ss1 == ss2
  CKField u i == CKField v j = u == v && i == j
  _ == _                   = False

Ord CseKey where
  compare (CKStr a) (CKStr b)       = compare a b
  compare (CKInt t1 v1) (CKInt t2 v2) = compare (t1, v1) (t2, v2)
  compare (CKAtom s1 c1) (CKAtom s2 c2) = compare (s1, c1) (s2, c2)
  compare (CKOp o1 ss1) (CKOp o2 ss2) = compare (o1, ss1) (o2, ss2)
  compare (CKField u i) (CKField v j) = compare (u, i) (v, j)
  compare a b                       = compare (cseTag a) (cseTag b)

cseKeyOf : Instruction -> List UOpId -> CseKey
cseKeyOf (InstConst cv) _ = case cv of
  CStr s        => CKStr s
  CUnit         => CKInt 0 0
  CBool b       => CKInt 1 (if b then 1 else 0)
  CBits w s raw => CKInt (2 + cast (widthCode w) * 2 + cast (signedCode s)) (maskBits w raw)
  CF64 bits     => CKInt 10 (cast bits)
  CChar c       => CKInt 11 (cast (ord c))
  CBig n        => CKInt 12 n
  CAtom sid cid => CKAtom sid cid
  CFin _ v      => CKInt 13 (cast v)
cseKeyOf (InstField _ _ i) [u] = CKField u i
cseKeyOf instr ss              = CKOp (opCode (instructionOp instr)) ss

data ConInfo = BuiltCell Nat | CheckedTag Integer | DefaultEdgeOf (List (Integer, RegionId)) RegionId

record ScopeLayer where
  constructor MkScopeLayer
  rgnId    : RegionId
  isolated : Bool
  pureCse  : SM.SortedMap CseKey (List UOpNode)
  heapCse  : SM.SortedMap CseKey (List UOpNode)
  cons     : SM.SortedMap UOpId ConInfo

ScopeStack : Type
ScopeStack = List ScopeLayer

pushScopeLayer : RegionId -> Bool -> ScopeStack -> ScopeStack
pushScopeLayer rid iso sc = MkScopeLayer rid iso SM.empty SM.empty SM.empty :: sc

isBarrierSensitiveCseOp : Op -> Bool
isBarrierSensitiveCseOp op = isHeapReadOp op || op == OpCall

insertCseLayer : UOpNode -> ScopeLayer -> ScopeLayer
insertCseLayer e l =
  let k = cseKeyOf e.instr e.src
      put = \m => SM.insert k (e :: fromMaybe [] (SM.lookup k m)) m
  in if isBarrierSensitiveCseOp e.op then { heapCse := put l.heapCse } l else { pureCse := put l.pureCse } l

barrierHeapReads : ScopeStack -> ScopeStack
barrierHeapReads = map { heapCse := SM.empty }

inScope : (ScopeLayer -> Maybe a) -> ScopeStack -> Maybe a
inScope _ []        = Nothing
inScope ask (l :: ls) = ask l <|> (if l.isolated then Nothing else inScope ask ls)

lookupCse : ScopeStack -> UOpNode -> Maybe UOpId
lookupCse sc nd =
  let heap = isBarrierSensitiveCseOp nd.op
  in inScope (\l => SM.lookup (cseKeyOf nd.instr nd.src) (if heap then l.heapCse else l.pureCse)
                >>= map (.nodeId) . find (\e => e.ty == nd.ty && e.src == nd.src && e.instr == nd.instr)) sc

lookupCon : ScopeStack -> UOpId -> Maybe ConInfo
lookupCon sc u = inScope (SM.lookup u . (.cons)) sc

dominatingScopesFor : RegionId -> ScopeStack -> ScopeStack
dominatingScopesFor _ []             = []
dominatingScopesFor target (l :: ls) = if l.rgnId == target then l :: ls else if l.isolated then [] else dominatingScopesFor target ls

updateScopeLayer : RegionId -> (ScopeLayer -> ScopeLayer) -> ScopeStack -> ScopeStack
updateScopeLayer _ _ []              = []
updateScopeLayer target f (l :: ls)  = if l.rgnId == target then f l :: ls else if l.isolated then l :: ls else l :: updateScopeLayer target f ls

remember : UOpId -> ConInfo -> ScopeStack -> ScopeStack
remember _ _ []             = []
remember u info (l :: ls)   = { cons := SM.insert u info l.cons } l :: ls

-- ---------------------------------------------------------------------------
-- 2. Rewrite state & sparse `(lo, hi)` interval + path-condition store
-- ---------------------------------------------------------------------------

data RelOp = RelLt | RelLe | RelEq

Eq RelOp where
  RelLt == RelLt = True
  RelLe == RelLe = True
  RelEq == RelEq = True
  _     == _     = False

record RelEdge where
  constructor MkRelEdge
  op  : RelOp
  rhs : UOpId

data BoundsState : (0 s : Type) -> Type where
  MkBoundsState :
    (bounds     : STMap UOpId s VBounds) ->
    (boundTrail : STVec s (UOpId, Maybe VBounds)) ->
    (rels       : STMap UOpId s (List RelEdge)) ->
    (relTrail   : STVec s (UOpId, List RelEdge)) ->
    (infeasible : STRef s Bool) ->
    BoundsState s

GuardZone : Type -> Type
GuardZone s = Maybe (BoundsState s)

data Rules = Projections | Optimizing (List Nat) (SS.SortedSet Nat) (CallPermissions ShareAndDiscard)

record RwST (0 s : Type) where
  constructor MkRwST
  rules        : Rules
  constructors : ConstructorRows
  tails        : STMap UOpId s (Slots UOpId)
  nodes        : STMap UOpId s UOpNode
  args         : STMap UOpId s BlockArg
  rgns         : STMap RegionId s RegionNode
  moves        : STMap RegionId s RegionId
  nextId       : STRef s (Bound Definitions)
  aliases      : STMap UOpId s UOpId
  aliasVis     : STRef s (Bound Definitions, STSet UOpId s)
  pureVisiting : STMap UOpId s ()
  rgnVis       : STSet RegionId s
  keepBinding  : STSet UOpId s
  pureDone     : STMap UOpId s Bool
  foldedRef, csedRef, guardsRef, switchesRef : STRef s Nat

aliasVisForST : RwST s -> Bound Definitions -> ST s (STSet UOpId s)
aliasVisForST st n = do
  (cap, vis) <- readSTRef st.aliasVis
  if n.limit <= cap.limit then pure vis else do
    let nextCap = boundAt (max n.size (cap.size + cap.size))
    vis' <- newSTBitSet nextCap
    writeSTRef st.aliasVis (nextCap, vis')
    pure vis'

resolveSt : RwST s -> UOpId -> ST s (Either RewriteError UOpId)
resolveSt st u = do
  n <- readSTRef st.nextId
  vis <- aliasVisForST st n
  Right v <- resolveChainST n st.aliases vis (const (pure True)) u | Left _ => pure (Left (ErrPureDepCycle u))
  pure (Right v)

resolveOkST : RwST s -> UOpId -> ST s (Maybe UOpId)
resolveOkST st u = map (either (const Nothing) Just) (resolveSt st u)

getConstST : RwST s -> UOpId -> ST s (Maybe ConstVal)
getConstST st u = map (\case { Just nd => case nd.instr of { InstConst cv => Just cv; _ => Nothing }; Nothing => Nothing }) (lookupNatMap st.nodes u)

getResolvedConstST : RwST s -> UOpId -> ST s (Maybe ConstVal)
getResolvedConstST st u = do
  Just ru <- resolveOkST st u | Nothing => pure Nothing
  getConstST st ru

getSignedConstST : RwST s -> UOpId -> ST s (Maybe Integer)
getSignedConstST st u = map (\case Just (CBits w _ raw) => Just (toSigned w raw); _ => Nothing) (getResolvedConstST st u)

newBoundsState : Bound Definitions -> ST s (BoundsState s)
newBoundsState cap =
  MkBoundsState <$> newSTTable cap <*> newSTVec 32 <*> newSTTable cap <*> newSTVec 32 <*> newSTRef False

rollbackST : STVec s (UOpId, v) -> Nat -> (UOpId -> v -> ST s ()) -> ST s ()
rollbackST tr snap restore = forRangeST snap !(lenSTVec tr) (\_ => whenJustST !(popSTVec tr) (uncurry restore))

withBoundsScope : BoundsState s -> ST s a -> ST s a
withBoundsScope (MkBoundsState bs bTr rs rTr inf) act = do
  bSnap <- lenSTVec bTr
  rSnap <- lenSTVec rTr
  infSnap <- readSTRef inf
  res <- act
  rollbackST bTr bSnap (\u => maybe (deleteST bs u) (insertST bs u))
  rollbackST rTr rSnap (\u, prev => if null prev then deleteST rs u else insertST rs u prev)
  writeSTRef inf infSnap
  pure res

tightenBound : BoundsState s -> UOpId -> VBounds -> ST s ()
tightenBound (MkBoundsState bs bTr _ _ inf) u next = unlessST !(readSTRef inf) $ do
  prev <- lookupST bs u
  case maybe (Just next) (meetBounds next) prev of
    Nothing => writeSTRef inf True
    Just b  => whenST (maybe True (\p => b.lo > p.lo || b.hi < p.hi) prev) $ do
      ignore (pushSTVec bTr (u, prev))
      insertST bs u b

addRel : BoundsState s -> RelOp -> UOpId -> UOpId -> ST s ()
addRel st@(MkBoundsState bs _ rs rTr inf) op a b = unlessST !(readSTRef inf) $
  ifST (a == b) (whenST (op == RelLt) (writeSTRef inf True)) $ do
    prev <- lookupNatMapOr rs a []
    unlessST (any (\x => x.op == op && x.rhs == b) prev) $ do
      ignore (pushSTVec rTr (a, prev))
      insertST rs a (MkRelEdge op b :: prev)
    mbA <- lookupST bs a
    mbB <- lookupST bs b
    let tight = \dst, lo, hi => whenJustST (mkBounds lo hi) (tightenBound st dst)
    case op of
      RelLt => do
        whenJustST mbB (\bb => tight a i64Min (bb.hi - 1))
        whenJustST mbA (\ba => tight b (ba.lo + 1) i64Max)
      RelLe => do
        whenJustST mbB (\bb => tight a i64Min bb.hi)
        whenJustST mbA (\ba => tight b ba.lo i64Max)
      RelEq => do
        whenJustST mbB (tightenBound st a)
        whenJustST mbA (tightenBound st b)

addAliasRel : BoundsState s -> UOpId -> UOpId -> ST s ()
addAliasRel st a b = addRel st RelEq a b >> addRel st RelEq b a

impliesRel : BoundsState s -> (strict : Bool) -> UOpId -> UOpId -> ST s Bool
impliesRel (MkBoundsState bs _ rs _ _) strict a b = do
  es <- lookupNatMapOr rs a []
  let ok = \o => if strict then o == RelLt else o == RelLt || o == RelLe || o == RelEq
  if any (\e => ok e.op && e.rhs == b) es then pure True else do
    (Just ba, Just bb) <- pure (!(lookupST bs a), !(lookupST bs b)) | _ => pure False
    pure (if strict then ba.hi < bb.lo else ba.hi <= bb.lo)

impliesGuardST : BoundsState s -> GuardKind -> List UOpId -> ST s Bool
impliesGuardST st@(MkBoundsState bs _ _ _ inf) gk xs = ifST !(readSTRef inf) (pure False) $
  case (gk, xs) of
    (GuardNonZero, [x]) => map (maybe False boundsNonZero) (lookupST bs x)
    (GuardFitsByte, [x]) => map (maybe False (\bx => guardSatisfied GuardFitsByte [bx])) (lookupST bs x)
    (GuardInBounds, [i, len]) => do
      Just bi <- lookupST bs i | Nothing => pure False
      if bi.lo < 0 then pure False else impliesRel st True i len
    (GuardInRange, [off, cnt, sz]) => do
      (Just bo, Just bc) <- pure (!(lookupST bs off), !(lookupST bs cnt)) | _ => pure False
      if bo.lo < 0 || bc.lo < 0 then pure False else do
        oLeS <- impliesRel st False off sz
        if not oLeS then pure False else if bc.hi <= 0 then pure True else do
          cLeS <- impliesRel st False cnt sz
          if bo.hi <= 0 && cLeS then pure True else
            map (maybe False (\bs' => bo.hi + bc.hi <= bs'.lo)) (lookupST bs sz)
    _ => pure False

usesBounds : Instruction -> Bool
usesBounds (InstGuard GuardInBounds _ _) = True
usesBounds (InstGuard GuardInRange _ _)  = True
usesBounds (InstGuard GuardFitsByte _ _) = True
usesBounds _                             = False

constBounds : ConstVal -> Maybe VBounds
constBounds (CBool b)       = Just (singletonBound (if b then 1 else 0))
constBounds (CBits w s raw) = Just (singletonBound (interpBits w s raw))
constBounds (CChar c)       = Just (singletonBound (cast (ord c)))
constBounds (CBig n)        = Just (singletonBound n)
constBounds (CFin b v)      = if isValidFinBound b && v < b then Just (singletonBound (cast v)) else Nothing
constBounds _               = Nothing

recordScalarFactsST : RwST s -> UOpId -> BoundsState s -> ST s ()
recordScalarFactsST st u bs = whenJustST !(lookupNatMap st.nodes u) (\nd => case (nd.instr, nd.src) of
  (InstConst cv, _) => whenJustST (constBounds cv) (tightenBound bs u)
  (InstCast CastBitcast, [s0Raw]) => whenJustST !(resolveOkST st s0Raw) (\s0 =>
    whenJustST !(lookupNatMap st.nodes s0) (\sn => case (nd.ty, sn.ty) of
      (TInt w Unsigned, TFin b) =>
        let bi : Integer = cast b
        in whenST (widthBits w <= 32 && isValidFinBound b && bi < widthMod w) $
             whenJustST (mkBounds 0 (bi - 1)) (tightenBound bs u)
      _ => pure ()))
  (InstCast CastZExt, [s0Raw]) => whenJustST !(resolveOkST st s0Raw) (\s0 =>
    whenJustST !(lookupNatMap st.nodes s0) (\sn => case sn.ty of
      TInt w _ => whenST (widthBits w <= 32) $
                    whenJustST (mkBounds 0 (widthMod w - 1)) (tightenBound bs u)
      _ => pure ()))
  _ => pure ())

checkGuardRedundantST : RwST s -> GuardView UOpId k xs -> GuardZone s -> ST s Bool
checkGuardRedundantST st check gz =
  let zOk = \gk, ys => maybe (pure False) (\z => impliesGuardST z gk ys) gz
  in case check of
    Guarded x NonZeroInt _ =>
      if !(map (maybe False (establishesUnary GuardNonZero)) (lookupNatMap st.nodes x))
        then pure True else zOk GuardNonZero [x]
    Guarded x FiniteFloat _ => map (maybe False (establishesUnary GuardFinite)) (lookupNatMap st.nodes x)
    Guarded i (SignedIndexBelow len) _ => do
      (mi, ml) <- pure (!(getSignedConstST st i), !(getSignedConstST st len))
      ifST (case (mi, ml) of (Just si, Just sl) => si >= 0 && si < sl; _ => False) (pure True)
        (zOk GuardInBounds [i, len])
    Guarded off (SignedSliceWithin cnt sz) _ => do
      (mo, mc, ms) <- pure (!(getSignedConstST st off), !(getSignedConstST st cnt), !(getSignedConstST st sz))
      ifST (case (mo, mc, ms) of (Just so, Just sc, Just ss) => so >= 0 && sc >= 0 && so <= ss && sc <= ss - so; _ => False) (pure True)
        (zOk GuardInRange [off, cnt, sz])
    Guarded x FitsByte _ => do
      mx <- getSignedConstST st x
      ifST (maybe False (\sx => sx >= 0 && sx < 256) mx) (pure True) (zOk GuardFitsByte [x])
    Guarded x NonEmptyString _ => map (\case Just (CStr s) => s /= ""; _ => False) (getResolvedConstST st x)
    Guarded _ (MatchesTag _) _ => pure False

recordGuardFactsST : UOpId -> GuardView UOpId k xs -> GuardZone s -> ST s ()
recordGuardFactsST _ _ Nothing = pure ()
recordGuardFactsST res check (Just st) = case check of
  Guarded x NonZeroInt _ => addAliasRel st res x
  Guarded i (SignedIndexBelow len) _ =>
    tightenBound st i (MkVBounds 0 i64Max) >> addRel st RelLt i len >> addAliasRel st res i
  Guarded off (SignedSliceWithin cnt sz) _ =>
    tightenBound st off (MkVBounds 0 i64Max) >> tightenBound st cnt (MkVBounds 0 i64Max)
      >> addRel st RelLe off sz >> addRel st RelLe cnt sz >> addAliasRel st res off
  Guarded x FitsByte _ =>
    tightenBound st x (MkVBounds 0 255) >> addAliasRel st res x
  _ => pure ()

refineBoolST : RwST s -> UOpId -> Bool -> BoundsState s -> ST s ()
refineBoolST st scrut0 val0 bs@(MkBoundsState bTbl _ _ _ _) = go (!(readSTRef st.nextId)).size scrut0 val0 where
  isScalar : Ty -> Bool
  isScalar (TInt _ _) = True; isScalar TBool = True; isScalar TChar = True; isScalar (TFin _) = True; isScalar _ = False
  unwrapBitcast : UOpId -> ST s (UOpId, Bool)
  unwrapBitcast u = do
    Just nd <- lookupNatMap st.nodes u | Nothing => pure (u, False)
    case (nd.ty, nd.instr, nd.src) of
      (TInt w Unsigned, InstCast CastBitcast, [srcRaw]) => do
        Just src <- resolveOkST st srcRaw | Nothing => pure (u, False)
        map (maybe (u, False) (\case TInt w' Signed => if w == w' then (src, True) else (u, False); _ => (u, False)))
            (lookupValueTyST st.nodes st.args src)
      _ => pure (u, False)
  refineUnsigned : UOpId -> UOpId -> Bool -> ST s ()
  refineUnsigned a b strict = do
    (aOrig, True) <- unwrapBitcast a | _ => pure ()
    (bOrig, bSigned) <- unwrapBitcast b
    let op = if strict then RelLt else RelLe
    ifST bSigned
      (do mb <- lookupST bTbl bOrig
          bNN <- ifST (maybe False (\r => r.lo >= 0) mb) (pure True) (map (maybe False (>= 0)) (getSignedConstST st bOrig))
          whenST bNN (tightenBound bs aOrig (MkVBounds 0 i64Max) >> addRel bs op aOrig bOrig))
      (whenJustST !(getSignedConstST st b) (\sb => whenST (sb >= 0) $ do
        whenJustST (mkBounds 0 (if strict then sb - 1 else sb)) (tightenBound bs aOrig)
        addRel bs op aOrig b))
  go : Nat -> UOpId -> Bool -> ST s ()
  go Z _ _ = pure ()
  go (S k) scrut val = whenJustST !(lookupNatMap st.nodes scrut) (\sn => case (sn.instr, sn.src) of
    (InstAlu AluNot, [inner]) => whenJustST !(resolveOkST st inner) (\rIn => go k rIn (not val))
    (InstAlu aop, [aRaw, bRaw]) => do
      (Just a, Just b) <- pure (!(resolveOkST st aRaw), !(resolveOkST st bRaw)) | _ => pure ()
      let eqAlias = whenST !(map (maybe False isScalar) (lookupValueTyST st.nodes st.args a)) (addAliasRel bs a b)
      case aop of
        AluSLt => ifST val (addRel bs RelLt a b) (addRel bs RelLe b a)
        AluSLe => ifST val (addRel bs RelLe a b) (addRel bs RelLt b a)
        AluULt => whenST val (refineUnsigned a b True)
        AluULe => whenST val (refineUnsigned a b False)
        AluEq  => whenST val eqAlias
        AluNe  => unlessST val eqAlias
        _ => pure ()
    _ => pure ())

withSwitchEntryST : RwST s -> GuardZone s -> UOpId -> Bool -> SwitchFact -> ST s a -> ST s a
withSwitchEntryST _ Nothing _ _ _ act = act
withSwitchEntryST st (Just bs) scrut scrutIsBool fact act = withBoundsScope bs $ do
  let refine = \b => whenST scrutIsBool (refineBoolST st scrut b bs)
  case fact of
    SoleKey key  => tightenBound bs scrut (singletonBound key) >> refine (key /= 0)
    ExcludesZero => refine True
    ExcludesOne  => refine False
    AnyKey       => pure ()
  act

withChildRegionZoneST : Bool -> GuardZone s -> (GuardZone s -> ST s a) -> ST s a
withChildRegionZoneST _ Nothing k              = k Nothing
withChildRegionZoneST True (Just _) k          = newBoundsState emptyBound >>= k . Just
withChildRegionZoneST False zone@(Just st) k   = withBoundsScope st (k zone)

-- ---------------------------------------------------------------------------
-- 3. Unified bottom-up `graphRewrite` engine
-- ---------------------------------------------------------------------------

setAliasSt : RwST s -> UOpId -> UOpId -> ST s ()
setAliasSt st from to = whenST (from /= to) (insertNatMap st.aliases from to)

allocConstSt : RwST s -> RegionId -> ConstVal -> ST s UOpId
allocConstSt st home cv = do
  cid <- allotST st.nextId
  insertNatMap st.nodes cid (mkConstNode cid home cv)
  pure cid

recordFactsSt : RwST s -> GuardZone s -> UOpId -> ST s ()
recordFactsSt _ Nothing _     = pure ()
recordFactsSt st (Just bs) u  = recordScalarFactsST st u bs

nonRootDiscardST : RwST s -> UOpId -> ST s Bool
nonRootDiscardST st u = do
  False <- testBitST st.keepBinding u | True => pure False
  case !(lookupNatMap st.pureDone u) of
    Just ok => pure ok
    Nothing => case !(lookupNatMap st.nodes u) of
      Nothing => map (maybe False (\a => a.argMode /= Unique)) (lookupNatMap st.args u)
      Just m  => pure (not (floatingRecipe m) || nodeDroppable m)

recipeNonRootDiscardST : RwST s -> UOpNode -> ST s Bool
recipeNonRootDiscardST st nd =
  if not (floatingRecipe nd) then pure True
  else if not (nodeDroppable nd) then pure False
  else allListST (nonRootDiscardST st) nd.src

foldToAliasST : RwST s -> GuardZone s -> UOpId -> UOpId -> ST s (Either RewriteError UOpId)
foldToAliasST st gz u raw = do
  Right t <- resolveSt st raw | Left err => pure (Left err)
  tDisc <- nonRootDiscardST st t
  setAliasSt st u t
  insertNatMap st.pureDone u tDisc
  modifySTRef st.foldedRef S
  recordFactsSt st gz t
  pure (Right t)

foldToConstST : RwST s -> GuardZone s -> RegionId -> UOpId -> ConstVal -> ST s UOpId
foldToConstST st gz home u cv = do
  cid <- allocConstSt st home cv
  setAliasSt st u cid
  insertNatMap st.pureDone u True
  insertNatMap st.pureDone cid True
  modifySTRef st.foldedRef S
  recordFactsSt st gz cid
  pure cid

cseOrKeepST : RegionId -> UOpNode -> Bool -> ScopeStack -> GuardZone s -> RwST s -> ST s (Bool, UOpId, ScopeStack)
cseOrKeepST layerR nd doFacts sc gz st =
  let u = nd.nodeId
      keep = \sc' => do
        whenST doFacts (recordFactsSt st gz u)
        insertNatMap st.pureDone u !(recipeNonRootDiscardST st nd)
        pure (True, u, sc')
  in case lookupCse (dominatingScopesFor layerR sc) nd of
       Just hit => ifST (hit == u) (keep sc) $ do
         hitDisc <- nonRootDiscardST st hit
         setAliasSt st u hit
         insertNatMap st.pureDone u hitDisc
         modifySTRef st.csedRef S
         pure (False, hit, sc)
       Nothing => keep (updateScopeLayer layerR (insertCseLayer nd) sc)

simplifyST : RwST s -> GuardZone s -> UOpNode -> UOpNode -> ST s (Either RewriteError SimplifyOutcome)
simplifyST st gz original n = if isNil n.src then pure (Right SimpNone) else do
  defs <- newSTRef (the (List (UOpId, Either Ty UOpNode)) [])
  aliases <- newSTRef (zip original.src n.src)
  errRef <- newSTRef (the (Maybe RewriteError) Nothing)
  let capture = \u => do
        m <- lookupNatMap st.nodes u
        case m of
          Just v  => modifySTRef defs ((u, Right v) ::)
          Nothing => whenJustST !(lookupNatMap st.args u) (\arg => modifySTRef defs ((u, Left arg.argTy) ::))
        pure m
  forEachST (if original.src == n.src then n.src else original.src ++ n.src) $ \u =>
    whenST (isNothing !(readSTRef errRef)) $ whenJustST !(capture u) (\v =>
      whenST (floatingRecipe v) $ forEachST v.src $ \x => whenST (isNothing !(readSTRef errRef)) $ do
        Right y <- resolveSt st x | Left err => writeSTRef errRef (Just err)
        modifySTRef aliases ((x, y) ::)
        child <- capture x
        whenST (x /= y) (ignore (capture y))
        case (n.instr, child) of
          (InstWhere, Just opnd) => case opnd.src of
            [_, k] => whenST (floatingRecipe opnd) (ignore (capture k))
            _ => pure ()
          _ => pure ())
  case !(readSTRef errRef) of
    Just err => pure (Left err)
    Nothing => do
      ds <- readSTRef defs
      pairs <- readSTRef aliases
      boundRows <- case gz of
        Nothing => pure []
        Just (MkBoundsState bs _ _ _ _) =>
          foldListST (\acc, (u, _) => map (maybe acc (\b => (u, b) :: acc)) (lookupST bs u)) [] ds
      let get = \u => case lookup u ds of { Just (Right v) => Just v; _ => Nothing }
          ty  = \u => map (either id (.ty)) (lookup u ds)
          res = \u => fromMaybe u (lookup u pairs)
          bOf = \u => lookup u boundRows
      case trySimplifyWithBounds bOf ty get res n of
        SimpNone => case st.rules of
          Optimizing _ _ _ => pure (Right (if floatingRecipe n then maybe SimpNone SimpRecipe (tryPeepNodeWith res get original n) else SimpNone))
          _ => pure (Right SimpNone)
        simple => pure (Right simple)

materialize : RwST s -> RegionId -> GuardZone s -> ScopeStack -> PureKey -> ST s (UOpId, ScopeStack)
materialize st home gz sc key = do
  (u, end) <- map allot (readSTRef st.nextId)
  let v = recipeNode u home key
  case lookupCse (dominatingScopesFor home sc) v of
    Just hit => pure (hit, sc)
    Nothing => do
      disc <- recipeNonRootDiscardST st v
      writeSTRef st.nextId end >> insertNatMap st.nodes u v >> insertNatMap st.pureDone u disc >> recordFactsSt st gz u
      pure (u, updateScopeLayer home (insertCseLayer v) sc)

install : RwST s -> RegionId -> GuardZone s -> ScopeStack -> PeepExpr -> ST s (Either RewriteError (UOpId, ScopeStack))
install st _ _ sc (PVar u) = map (map (, sc)) (resolveSt st u)
install st h gz sc (PConst c) = map Right (materialize st h gz sc (PKConst c))
install st h gz sc (PCast op ty x {scalar}) = do
  Right (u, nxt) <- install st h gz sc x | Left err => pure (Left err)
  map Right (materialize st h gz nxt (PKCast op ty u {scalar}))
install st h gz sc (PUnary op ty x {one}) = do
  Right (u, nxt) <- install st h gz sc x | Left err => pure (Left err)
  map Right (materialize st h gz nxt (PKAlu op ty [u] {size = one}))
install st h gz sc (PBin op ty x y {two}) = do
  Right (u, n1) <- install st h gz sc x | Left err => pure (Left err)
  Right (v, n2) <- install st h gz n1 y | Left err => pure (Left err)
  map Right (materialize st h gz n2 (PKAlu op ty [u, v] {size = two}))

mutual
  resolvePureST : Nat -> ScopeStack -> GuardZone s -> UOpId -> RwST s -> ST s (Either RewriteError (UOpId, ScopeStack))
  resolvePureST Z _ _ u _ = pure (Left (ErrPureDepCycle u))
  resolvePureST (S fuel) sc gz rawU st = do
    Right u <- resolveSt st rawU | Left err => pure (Left err)
    ifST !(containsNatMap st.pureDone u)
      (do whenJustST gz (\(MkBoundsState bs _ _ _ _) => whenST (isNothing !(lookupST bs u)) (recordFactsSt st gz u))
          pure (Right (u, sc)))
      (do False <- containsNatMap st.pureVisiting u | True => pure (Left (ErrPureDepCycle u))
          Just nd <- lookupNatMap st.nodes u | Nothing => do
            Just _ <- lookupNatMap st.args u | Nothing => pure (Left (ErrMissingRef u))
            pure (Right (u, sc))
          if not (floatingRecipe nd) then pure (Right (u, sc)) else do
            insertNatMap st.pureVisiting u ()
            res <- do
              Right (rSrc, sc1) <- resolvePureListST fuel sc gz nd.src st | Left err => pure (Left err)
              let nd1 = relabelNode u !(movedHome st.moves nd.home) nd rSrc
              insertNatMap st.nodes u nd1
              Right sOut <- simplifyST st gz nd nd1 | Left err => pure (Left err)
              let droppedOk = \kept => allListST (\x => if elem x kept then pure True else nonRootDiscardST st x) nd1.src
                  keepHere = do (_, resId, sc2) <- cseOrKeepST nd1.home nd1 True sc1 gz st; pure (Right (resId, sc2))
              case sOut of
                SimpAlias t  => ifST !(droppedOk [t]) (map (map (, sc1)) (foldToAliasST st gz u t)) keepHere
                SimpConst cv => ifST !(droppedOk []) (map (\r => Right (r, sc1)) (foldToConstST st gz nd1.home u cv)) keepHere
                SimpRewriteNode newInstr newSrc {ok} {arity} {contextual} => do
                  Right (Remapped rSrc2 same, sc2) <- resolvePureListST fuel sc1 gz newSrc st | Left err => pure (Left err)
                  reorderOk <- case (nd1.instr, nd1.src, newInstr, rSrc2) of
                    (InstWhere, [_, t1, f1], InstWhere, [_, t2, f2]) =>
                      if t1 /= t2 || f1 /= f2 then do
                        a <- nonRootDiscardST st t1
                        b <- nonRootDiscardST st f1
                        pure (a || b)
                      else pure True
                    _ => pure True
                  ifST (reorderOk && !(droppedOk rSrc2))
                    (do insertNatMap st.nodes u (mkPureNode nd1.nodeId nd1.ty nd1.home rSrc2 newInstr {ok}
                                                   {arity = rewrite same in arity} {result = rewrite contextual in Refl}).node
                        modifySTRef st.foldedRef S; deleteNatMap st.pureVisiting u; resolvePureST fuel sc2 gz u st)
                    keepHere
                SimpNone => keepHere
                SimpRecipe plan => ifST !(droppedOk (peepVars plan))
                  (do Right (v, sc2) <- install st nd1.home gz sc1 plan | Left err => pure (Left err)
                      map (map (, sc2)) (foldToAliasST st gz u v))
                  keepHere
            deleteNatMap st.pureVisiting u
            pure res)

  resolvePureListST : Nat -> ScopeStack -> GuardZone s -> (xs : List UOpId) -> RwST s -> ST s (Either RewriteError (Remap xs, ScopeStack))
  resolvePureListST _ sc _ [] _ = pure (Right (sameSrc [], sc))
  resolvePureListST fuel sc gz (u :: us) st = do
    Right (u1, sc1) <- resolvePureST fuel sc gz u st | Left err => pure (Left err)
    Right (Remapped us1 same, sc2) <- resolvePureListST fuel sc1 gz us st | Left err => pure (Left err)
    pure (Right (Remapped (u1 :: us1) (cong S same), sc2))

export strConcat : UOpNode -> Bool
strConcat nd = case nd.instr of InstExtCall (BuiltinCall SymStrConcat) => True; _ => False

flattenAndMergeStrsST : RwST s -> RegionId -> List UOpId -> ST s (List UOpId)
flattenAndMergeStrsST st home us = do
  (out, run) <- foldListST flat ([], []) us
  map reverse (flush out run)
  where
    flush : List UOpId -> List (UOpId, String) -> ST s (List UOpId)
    flush out []       = pure out
    flush out [(u, _)] = pure (u :: out)
    flush out run      = map (:: out) (allocConstSt st home (CStr (fastConcat (reverse (map snd run)))))
    add : (List UOpId, List (UOpId, String)) -> UOpId -> Maybe UOpNode -> ST s (List UOpId, List (UOpId, String))
    add acc@(out, run) u nd = case map (.instr) nd of
      Just (InstConst (CStr "")) => pure acc
      Just (InstConst (CStr s))  => pure (out, (u, s) :: run)
      _ => map (\done => (u :: done, [])) (flush out run)
    flat : (List UOpId, List (UOpId, String)) -> UOpId -> ST s (List UOpId, List (UOpId, String))
    flat acc u = lookupNatMap st.nodes u >>= \case
      Just n  => if strConcat n then foldListST (\a, x => lookupNatMap st.nodes x >>= add a x) acc n.src else add acc u (Just n)
      Nothing => add acc u Nothing

liveTag : ScopeStack -> Maybe UOpNode -> Maybe UOpId
liveTag sc (Just n) = case (n.instr, n.src) of
  (InstTag, [u]) => if lookupCse sc n == Just n.nodeId then Just u else Nothing
  _ => Nothing
liveTag _ _ = Nothing

checkConEtaST : RwST s -> ScopeStack -> Nat -> Nat -> List UOpId -> ST s (Maybe UOpId)
checkConEtaST st sc sid cid src = do
  Just cell <- fields 0 Nothing src | Nothing => pure Nothing
  False <- testBitST st.keepBinding cell | True => pure Nothing
  Just (TSum actual) <- lookupValueTyST st.nodes st.args cell | _ => pure Nothing
  let Just row = SM.lookup sid st.constructors | Nothing => pure Nothing
      Just fs = slotAt cid row | Nothing => pure Nothing
      True = actual == sid && length fs == length src && variant cell (slotCount row) | False => pure Nothing
  Just (InstCon _ _ (OpenFields _ _)) <- map (map (.instr)) (lookupNatMap st.nodes cell) | _ => pure (Just cell)
  pure Nothing
  where
    variant : UOpId -> Nat -> Bool
    variant _ 1 = True
    variant u count = case lookupCon sc u of
      Just (BuiltCell c) => c == cid
      Just (CheckedTag k) => k == cast cid
      Just (DefaultEdgeOf arms def) => defaultCtor count arms def == Just cid
      Nothing => False
    fields : Nat -> Maybe UOpId -> List UOpId -> ST s (Maybe UOpId)
    fields _ cell [] = pure cell
    fields i base (f :: fs) = do
      Just n <- lookupNatMap st.nodes f | Nothing => pure Nothing
      let [u] = n.src | _ => pure Nothing
      let True = n.instr == InstField sid cid i && maybe True (== u) base && lookupCse sc n == Just f | False => pure Nothing
      fields (S i) (Just u) fs

readProjection : RwST s -> ScopeStack -> UOpNode -> ST s SimplifyOutcome
readProjection st sc n = case (n.instr, n.src) of
  (InstField sid cid i, [u]) => do
    Just cell <- lookupNatMap st.nodes u | Nothing => pure SimpNone
    let InstCon s c hm = cell.instr | _ => pure SimpNone
    let plainOk = case (st.rules, hm) of
          (_, OpenFields _ _) => False
          (Optimizing _ plainSet _, FreshCell)  => SS.contains sid plainSet || (isUnboxedScalar n.ty && independentValue n.ty)
          (Optimizing _ plainSet _, StaticCell) => SS.contains sid plainSet
          _ => True
        packed = packedField (UOp.Op.Memory.holeMask hm) i
    Just (BuiltCell tag) <- pure (lookupCon sc u) | _ => pure SimpNone
    True <- pure (sid == s && cid == c && plainOk && tag == cid && isJust packed) | False => pure SimpNone
    True <- allListST (\(j, v) => if Just j == packed then pure True else safeDiscard v) (indexFrom 0 cell.src) | False => pure SimpNone
    select u (fieldAccess packed cell.src)
  (InstTag, [u]) => case lookupCon sc u of
    Just (BuiltCell c) => do
      ok <- case !(lookupNatMap st.nodes u) of
        Just cell => case cell.instr of { InstCon _ _ _ => allListST safeDiscard cell.src; _ => pure True }
        Nothing   => pure True
      pure (if ok then SimpConst (canonicalBits W32 Unsigned (cast c)) else SimpNone)
    Just (CheckedTag key) => pure (SimpConst (canonicalBits W32 Unsigned key))
    _ => map (\case Just (CAtom _ c) => SimpConst (canonicalBits W32 Unsigned (cast c)); _ => SimpNone) (getConstST st u)
  _ => pure SimpNone
  where
    safeDiscard : UOpId -> ST s Bool
    safeDiscard rawV = do
      Right v <- resolveSt st rawV | Left _ => pure False
      False <- testBitST st.keepBinding v | True => pure False
      -- Ownership is not laid out yet when projections alone are folded: it
      -- drops a component that nobody reads any more.
      let Optimizing _ _ _ = st.rules | _ => pure True
      case !(lookupNatMap st.nodes v) of
        Nothing => map (maybe False (\a => independentValue a.argTy && a.argMode /= Unique)) (lookupNatMap st.args v)
        Just m  =>
          let valOk = case m.instr of { InstConst (CAtom _ _) => True; _ => independentValue m.ty }
          in if not valOk then pure False
             else if not (floatingRecipe m) then pure True
             else if not (nodeDroppable m) then pure False
             else map (fromMaybe False) (lookupNatMap st.pureDone v)
    select : {0 pos : Maybe Nat} -> {0 ys : List UOpId} -> UOpId -> FieldAccess pos ys -> ST s SimplifyOutcome
    select _ (FirstInput x)    = pure (SimpAlias x)
    select u (LaterInput j xs) = do
      row <- lookupST st.tails u >>= maybe (let r = slotsOf xs in insertST st.tails u r $> r) pure
      pure (maybe SimpNone SimpAlias (slotAt j row))
    select _ _ = pure SimpNone

binaryKeys : RwST s -> ScopeStack -> UOpId -> Maybe UOpNode -> Maybe Ty -> ST s (Maybe (UOpId, Integer, Integer, List UOpId))
binaryKeys _ _ u source (Just TBool) =
  pure (Just (u, 1, 0, case map viewNode source of { Just (_, xs, InstAlu op) => case (aluSpec op).rule of { RFloatCmp => xs; _ => [u] }; _ => [u] }))
binaryKeys st sc _ source _ = do
  let tagged = liveTag sc source
  Just n <- maybe (pure source) (lookupST st.nodes) tagged | Nothing => pure Nothing
  let (InstWhere, [c, x, y]) = (n.instr, n.src) | _ => pure Nothing
  Just TBool <- lookupValueTyST st.nodes st.args c | _ => pure Nothing
  (Just a, Just b) <- pure (!(lookupST st.nodes x), !(lookupST st.nodes y)) | _ => pure Nothing
  pure $ case tagged of
    Nothing => do t <- switchConstKey a; f <- switchConstKey b; pure (c, t, f, [c])
    Just _  => do t <- tag n.ty a; f <- tag n.ty b; pure (c, t, f, c :: a.src ++ b.src)
  where
    tag : Ty -> UOpNode -> Maybe Integer
    tag ty n = do
      (sid, cid) <- matchConOrAtom n
      let True = ty == TSum sid | False => Nothing
          key = maskBits W32 (cast cid)
      case (n.instr, lookupCon sc n.nodeId) of
        (InstConst _, _) => Just key
        (InstCon _ _ FreshCell, Just (BuiltCell k)) => if cid == k then Just key else Nothing
        _ => Nothing

selectLeaves : RwST s -> ScopeStack -> UOpNode -> (Integer -> RegionId) -> (UOpId, Integer, Integer, List UOpId) -> ST s (Either RewriteError Bool)
selectLeaves st sc sw route (cond, yes, no, roots) = do
  Just owner <- lookupST st.rgns sw.home | Nothing => pure (Left (ErrMissingRegion sw.home))
  let False = isIsolatedKind owner.kind | True => pure (Right False)
  (Just a, Just b) <- pure (!(leaf (route yes)), !(leaf (route no))) | _ => pure (Right False)
  let True = a.instr == b.instr && length a.src == length b.src | False => pure (Right False)
      Just finish = exitWith a.instr | Nothing => pure (Right False)
  Just picks <- mapStrictST pair (zip a.src b.src) | Nothing => pure (Right False)
  True <- readyValuesST st.nodes st.args !(readSTRef st.nextId) available (roots ++ a.src ++ b.src) | False => pure (Right False)
  Right out <- mapCheckedST render picks | Left err => pure (Left err)
  insertST st.moves a.home sw.home >> insertST st.moves b.home sw.home
  insertST st.nodes sw.nodeId (finish out) >> modifySTRef st.switchesRef S
  pure (Right True)
  where
    leaf : RegionId -> ST s (Maybe UOpNode)
    leaf r = do
      Just rn <- lookupST st.rgns r | Nothing => pure Nothing
      if rn.kind == RgnSwitchArm && rn.parent == Just sw.home && null rn.args && null rn.stmts && null rn.decls
        then lookupST st.nodes rn.term else pure Nothing
    exitWith : Instruction -> Maybe (List UOpId -> UOpNode)
    exitWith InstReturn   = Just (\xs => (mkTermNode sw.nodeId sw.home xs InstReturn).node)
    exitWith (InstJump j) = Just (\xs => (mkTermNode sw.nodeId sw.home xs (InstJump j)).node)
    exitWith _            = Nothing
    available : UOpId -> ST s (Maybe Bool)
    available u = map (map (\a => classifyCapture (a.argTy, a.argMode) == PureCap)) (lookupST st.args u)
    pair : (UOpId, UOpId) -> ST s (Maybe PureKey)
    pair (x, y) = do
      (Just t, Just f) <- pure (!(lookupValueTyST st.nodes st.args x), !(lookupValueTyST st.nodes st.args y)) | _ => pure Nothing
      let True = t == f && isUnboxedScalar t && independentValue t | False => pure Nothing
          IsFalse scalar = decideBool (isManagedTy t) | IsTrue _ => pure Nothing
      pure (Just (PKWhere t cond x y {scalar}))
    emit : PureKey -> ST s (Either RewriteError UOpId)
    emit key = map (Right . fst) (materialize st sw.home Nothing sc key)
    render : PureKey -> ST s (Either RewriteError UOpId)
    render k@(PKWhere TBool _ _ _) = do
      let n = recipeNode sw.nodeId sw.home k
      Right out <- simplifyST st Nothing n n | Left err => pure (Left err)
      case out of
        SimpAlias u => pure (Right u)
        SimpRewriteNode (InstAlu AluNot) [u] => emit (PKAlu AluNot TBool [u])
        _ => emit k
    render k = emit k

eachST : List a -> (a -> ST s (Either e ())) -> ST s (Either e ())
eachST [] _ = pure (Right ())
eachST (x :: xs) visit = do
  Right () <- visit x | Left err => pure (Left err)
  eachST xs visit

inputsST : Nat -> ScopeStack -> GuardZone s -> (xs : List UOpId) -> RwST s -> ST s (Either RewriteError (Remap xs, ScopeStack))
inputsST fuel sc gz xs st = case st.rules of
  Projections      => map (map (, sc)) (checkProj xs)
  Optimizing _ _ _ => resolvePureListST fuel sc gz xs st
  where
    checkProj : (ys : List UOpId) -> ST s (Either RewriteError (Remap ys))
    checkProj [] = pure (Right (sameSrc []))
    checkProj (x :: rest) = do
      Right r <- resolveSt st x | Left err => pure (Left err)
      True <- ifST !(containsNatMap st.nodes r) (pure True) (containsNatMap st.args r) | False => pure (Left (ErrMissingRef r))
      Right (Remapped rs same) <- checkProj rest | Left err => pure (Left err)
      pure (Right (Remapped (r :: rs) (cong S same)))

foldExtST : RwST s -> GuardZone s -> RegionId -> UOpNode -> ScopeStack ->
            (List ConstVal -> Maybe ConstVal) -> Bool ->
            (UOpNode -> ScopeStack -> ST s (Either RewriteError (Maybe UOpId, ScopeStack))) ->
            ST s (Either RewriteError (Maybe UOpId, ScopeStack))
foldExtST st gz curR nd sc folder pureAlloc share = do
  args <- mapStrictST (getConstST st) nd.src
  case args >>= folder of
    Just cv => foldToConstST st gz curR nd.nodeId cv $> Right (Nothing, sc)
    Nothing => if isPureExtNode nd then share nd sc
               else pure (Right (Just nd.nodeId, if pureAlloc then sc else if instrInvalidatesHeapReads nd.instr then barrierHeapReads sc else sc))

mutual
  rewriteStmtST : Nat -> RegionId -> UOpId -> ScopeStack -> GuardZone s -> RwST s -> ST s (Either RewriteError (Maybe UOpId, ScopeStack))
  rewriteStmtST rgnFuel curR sid sc gz st = do
    Just nd <- lookupNatMap st.nodes sid | Nothing => pure (Left (ErrMissingRef sid))
    Right (rSrc, sc1) <- inputsST (S (!(readSTRef st.nextId)).size) sc gz nd.src st | Left err => pure (Left err)
    let nd1 = relabelNode sid curR nd rSrc
        keep = the (Either RewriteError (Maybe UOpId, ScopeStack)) (Right (Just sid, sc1))
        gone = the (Either RewriteError (Maybe UOpId, ScopeStack)) (Right (Nothing, sc1))
        full = case st.rules of Optimizing _ _ _ => True; _ => False
        afterWrite = \n, ls => if instrInvalidatesHeapReads n.instr then barrierHeapReads ls else ls
        share : UOpNode -> ScopeStack -> ST s (Either RewriteError (Maybe UOpId, ScopeStack))
        share = \n, s0 => do (k, _, s1) <- cseOrKeepST n.home n (isHeapReadOp n.op) s0 gz st; pure (Right (if k then Just n.nodeId else Nothing, s1))
    insertNatMap st.nodes sid nd1
    if nd1.op == OpField || nd1.op == OpTag || (full && (isHeapReadOp nd1.op || nd1.op == OpCast)) then do
      False <- testBitST st.keepBinding sid | True => pure keep
      Right simp <- (if nd1.op == OpCast then simplifyST st gz nd nd1 else map Right (readProjection st sc1 nd1)) | Left err => pure (Left err)
      case simp of
        SimpAlias target => do
          okTarget <- nonRootDiscardST st target
          if okTarget then foldToAliasST st gz sid target $> gone
            else case st.rules of
              Optimizing _ _ _ => if nd1.op == OpCast then recordFactsSt st gz sid $> keep else share nd1 sc1
              _ => pure (Right (Just sid, updateScopeLayer curR (insertCseLayer nd1) sc1))
        SimpConst cv =>
          insertNatMap st.nodes sid (mkConstNode sid curR cv) >> insertNatMap st.pureDone sid True
          >> modifySTRef st.foldedRef S >> recordFactsSt st gz sid $> gone
        _ => case st.rules of
          Optimizing _ _ _ => if nd1.op == OpCast then recordFactsSt st gz sid $> keep else share nd1 sc1
          _ => pure (Right (Just sid, updateScopeLayer curR (insertCseLayer nd1) sc1))
      else case (nd1.instr, st.rules) of
      (InstGuard kind _ _, _) => do
        let Just check = guardCondition kind nd1.src | Nothing => pure keep
        used <- testBitST st.keepBinding sid
        red <- if used || not full then pure False else checkGuardRedundantST st check gz
        dropArgsOk <- if red then allListST (\v => if v == check.subject then pure True else nonRootDiscardST st v) nd1.src else pure False
        sc2 <- case (check.condition, !(map (liveTag sc1) (lookupNatMap st.nodes check.subject))) of
          (MatchesTag rhs, Just cell) => map (\case Just (CBits W32 Unsigned i) => remember cell (CheckedTag (maskBits W32 i)) sc1; _ => sc1) (getConstST st rhs)
          _ => pure sc1
        if red && dropArgsOk then setAliasSt st sid check.subject >> modifySTRef st.guardsRef S $> Right (Nothing, sc2)
                             else recordGuardFactsST sid check gz $> Right (Just sid, sc2)
      (InstExtCall (BuiltinCall SymStrConcat), Optimizing _ _ _) => do
        flat <- flattenAndMergeStrsST st curR nd1.src
        case flat of
          []    => foldToConstST st gz curR sid (CStr "") $> gone
          [one] => foldToAliasST st gz sid one $> gone
          _     => whenST (flat /= nd1.src) (insertNatMap st.nodes sid (mkStmtNode sid TStr curR flat (InstExtCall (BuiltinCall SymStrConcat)) {result = Refl}).node >> modifySTRef st.foldedRef S) $> keep
      (InstExtCall (BuiltinCall bs), Optimizing _ _ _) =>
        foldExtST st gz curR nd1 sc1 (foldBuiltinExtCallWithTy bs nd1.ty) (isPureAllocatingBuiltin bs) share
      (InstExtCall (RustCall nm), Optimizing _ _ _) =>
        foldExtST st gz curR nd1 sc1 (foldRuntimeExtCallWithTy nm nd1.ty) (isPureSealedRuntime nm) share
      (InstExtCall _, _) => pure (Right (Just sid, afterWrite nd1 sc1))
      (InstCall callee _, Optimizing _ _ permit) => if canShare permit callee then share nd1 sc1 else pure (Right (Just sid, barrierHeapReads sc1))
      (InstReuse _ cid _, _) => pure (Right (Just sid, remember sid (CheckedTag (cast cid)) (afterWrite nd1 sc1)))
      (InstCon sId cId hm, _) => do
        False <- testBitST st.keepBinding sid | True => pure keep
        eta <- case hm of
          FreshCell => do
            p <- checkConEtaST st sc1 sId cId nd.src
            if isJust p || nd.src == nd1.src then pure p else checkConEtaST st sc1 sId cId nd1.src
          _ => pure Nothing
        case eta of
          Just base => setAliasSt st sid base >> modifySTRef st.foldedRef S $> gone
          Nothing   => pure (Right (Just sid, remember sid (BuiltCell cId) sc1))
      _ => do
        Right () <- eachST (childRegionsOfNode nd1) (\r => do
          Just child <- lookupNatMap st.rgns r | Nothing => pure (Left (ErrMissingRegion r))
          let iso = isIsolatedKind child.kind
          withChildRegionZoneST iso gz (\z => rewriteRegionST rgnFuel r (if iso then [] else barrierHeapReads sc1) z st)) | Left err => pure (Left err)
        recordFactsSt st gz sid $> Right (Just sid, afterWrite nd1 sc1)

  rewriteRegionTailST : Nat -> RegionId -> List SpineItem -> List SpineItem -> UOpId -> ScopeStack -> GuardZone s -> RwST s -> ST s (Either RewriteError ())
  rewriteRegionTailST Z curR _ _ _ _ _ _ = pure (Left (ErrRegionCycle curR))
  rewriteRegionTailST (S fuel) curR rev (Execute u :: rest) termId sc gz st = do
    Right (kept, next) <- rewriteStmtST fuel curR u sc gz st | Left err => pure (Left err)
    rewriteRegionTailST (S fuel) curR (maybe rev (\v => Execute v :: rev) kept) rest termId next gz st
  rewriteRegionTailST (S fuel) curR rev (Declare child :: rest) termId sc gz st = do
    Right () <- withChildRegionZoneST False gz (\z => rewriteRegionST fuel child (barrierHeapReads sc) z st) | Left err => pure (Left err)
    rewriteRegionTailST (S fuel) curR (Declare child :: rev) rest termId sc gz st
  rewriteRegionTailST (S rgnFuel) curR keptRev1 [] termId sc1 gz st = do
    Just tn <- lookupNatMap st.nodes termId | Nothing => pure (Left (ErrMissingRef termId))
    Right (rSrc, sc2) <- inputsST (S (!(readSTRef st.nextId)).size) sc1 gz tn.src st | Left err => pure (Left err)
    let tn1 = relabelNode termId curR tn rSrc
        fin = whenJustST !(lookupNatMap st.rgns curR) (\rn => insertNatMap st.rgns curR (withSpine ({ term := termId } rn) (reverse keptRev1)))
    insertNatMap st.nodes termId tn1
    case (tn1.instr, tn1.src) of
      (InstSwitch arms defR, [scrut]) => do
        msn <- lookupNatMap st.nodes scrut
        selected <- maybe (pure Nothing) (\k => spliceArm st.moves st.rgns curR (dispatch k arms defR)) (msn >>= switchConstKey)
        case selected of
          Just (body, exit) =>
            modifySTRef st.switchesRef S >> insertST st.nodes termId (mkUnitTombstoneNode termId curR)
            >> rewriteRegionTailST rgnFuel curR keptRev1 body exit sc2 gz st
          Nothing => do
            fin
            ty <- lookupValueTyST st.nodes st.args scrut
            keys <- case st.rules of { Projections => binaryKeys st sc2 scrut msn ty; _ => pure Nothing }
            Right False <- maybe (pure (Right False)) (selectLeaves st sc2 tn1 (\k => dispatch k arms defR)) keys
              | Right True => pure (Right ())
              | Left err => pure (Left err)
            let subject = liveTag sc2 msn
            eachST (switchEntries arms defR) (\(armR, fact) => do
              let entry = case (subject, fact) of
                    (Just u, SoleKey k) => remember u (CheckedTag k) sc2
                    (Just u, _) => if armR == defR && isNothing (lookupCon sc2 u) then remember u (DefaultEdgeOf arms defR) sc2 else sc2
                    _ => sc2
              withSwitchEntryST st gz scrut (ty == Just TBool) fact (rewriteRegionST rgnFuel armR entry gz st))
      _ => fin $> Right ()

  rewriteRegionST : Nat -> RegionId -> ScopeStack -> GuardZone s -> RwST s -> ST s (Either RewriteError ())
  rewriteRegionST Z curR _ _ _ = pure (Left (ErrRegionCycle curR))
  rewriteRegionST (S rgnFuel) curR sc gz st = do
    False <- testBitST st.rgnVis curR | True => pure (Left (ErrRegionCycle curR))
    Just rn <- lookupNatMap st.rgns curR | Nothing => pure (Left (ErrMissingRegion curR))
    Right body <- pure (orderedSpine rn) | Left _ => pure (Left (ErrMalformedSpine curR))
    setBitST st.rgnVis curR
    res <- rewriteRegionTailST (S rgnFuel) curR [] body rn.term (pushScopeLayer curR (isIsolatedKind rn.kind) sc) gz st
    clearBitST st.rgnVis curR
    pure res

public export
data SpineMode : Type where
  SpineProjections : ConstructorRows -> SpineMode
  SpineOptimize    : (0 plain : List Nat) -> (0 facts : CallPermissions ShareAndDiscard) -> (0 rows : ConstructorRows) -> SpineMode

rulesMode : Rules -> ConstructorRows -> SpineMode
rulesMode Projections rows                = SpineProjections rows
rulesMode (Optimizing plain _ facts) rows = SpineOptimize plain facts rows

export
data SpineEdit : (0 mode : SpineMode) -> (0 input : FnGraph) -> Type where
  EditedOps : List UOpNode -> List RegionNode -> SpineEdit mode f

walkBodyST : (rules : Rules) -> (rows : ConstructorRows) -> (f : FnGraph) ->
             ST s (Either RewriteError (Maybe (SpineEdit (rulesMode rules rows) f), RewriteStats))
walkBodyST rules rows fg = do
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
  nodes <- newSTNatMap nCap; rgns <- newSTNatMap rCap
  aliases <- newSTNatMap nCap; pDone <- newSTNatMap nCap; keep <- newSTBitSet nCap
  nextRef <- newSTRef nCap; tails <- newSTTable emptyBound; moves <- newSTTable emptyBound
  fRef <- newSTRef Z; cRef <- newSTRef Z; gRef <- newSTRef Z; sRef <- newSTRef Z
  need <- foldListST (\used, nd => do
    insertNatMap nodes nd.nodeId nd
    case nd.instr of
      InstReset _                 => forEachST nd.src (setBitST keep)
      InstExtCall (RustCall _) => forEachST nd.src (setBitST keep)
      _                           => pure ()
    pure (used || usesBounds nd.instr)) False fg.nodes
  forEachST fg.regions (\rn => do
    insertNatMap rgns rn.rgnId rn
    forEachST rn.args (\a => whenST (a.argMode == Unique) (setBitST keep a.argId)))
  args <- argumentTableST nCap fg.regions
  aVis <- newSTBitSet nCap; aVisRef <- newSTRef (nCap, aVis)
  let st = MkRwST rules rows tails nodes args rgns moves nextRef aliases aVisRef !(newSTNatMap nCap) !(newSTBitSet rCap) keep pDone fRef cRef gRef sRef
  gz <- case rules of { Optimizing _ _ _ => ifST need (map Just (newBoundsState nCap)) (pure Nothing); _ => pure Nothing }
  Right () <- rewriteRegionST (S (S (length fg.regions))) fg.root [] gz st | Left err => pure (Left err)
  let stats = MkRewriteStats !(readSTRef fRef) !(readSTRef cRef) !(readSTRef gRef) !(readSTRef sRef) 0
      sC = stats.switchesFolded
  finalCap <- readSTRef st.nextId
  remapVis <- aliasVisForST st finalCap
  let remapped : UOpNode -> ST s (Either RewriteError UOpNode)
      remapped nd = do
        let retire = case rules of { Projections => True; _ => floatingRecipe nd }
        False <- ifST retire (containsNatMap aliases nd.nodeId) (pure False) | True => pure (Right (mkUnitTombstoneNode nd.nodeId nd.home))
        h <- if sC == 0 then pure nd.home else movedHome moves nd.home
        Right ss <- resolveRemapCapST finalCap st.aliases remapVis (const (pure True)) nd.src | Left bad => pure (Left (ErrPureDepCycle bad))
        pure (Right (relabelNode nd.nodeId h nd ss))
  ifST (stats == zeroRewriteStats) (pure (Right (Nothing, stats))) $ do
    Right ns <- mapCheckedST remapped !(valuesNatMap nodes) | Left err => pure (Left err)
    live <- valuesNatMap rgns
    rs <- if sC == 0 then pure live else mapListST (movedParent moves) live
    pure (Right (Just (EditedOps ns rs), stats))

public export record FoldedBody where { constructor MkFoldedBody; graph : FnGraph; changed : Bool }

export installOps : {0 mode : SpineMode} -> (f : FnGraph) -> Maybe (SpineEdit mode f) -> FoldedBody
installOps f Nothing = MkFoldedBody f False
installOps f (Just (EditedOps ns rs)) = MkFoldedBody (withGraphBody ns rs f) True

||| Read what a body builds itself, and take the arms this decides.
export foldLocalST : ConstructorRows -> FnGraph -> ST s (Either RewriteError FoldedBody)
foldLocalST rows f = if any (\n => n.op == OpField || n.op == OpTag || n.op == OpSwitch) f.nodes
  then map (map (installOps f . fst)) (walkBodyST Projections rows f) else pure (Right (MkFoldedBody f False))

export optimizeOpsWithSetST : (plain : List Nat) -> SS.SortedSet Nat -> (facts : CallPermissions ShareAndDiscard) -> (rows : ConstructorRows) -> (f : FnGraph) ->
                              ST s (Either RewriteError (Maybe (SpineEdit (SpineOptimize plain facts rows) f), RewriteStats))
optimizeOpsWithSetST plain plainSet facts = walkBodyST (Optimizing plain plainSet facts)

-- ---------------------------------------------------------------------------
-- 4. Integrated `SmallNat` (`TBig -> TInt W64 Signed`) unboxing on `VBounds`
-- ---------------------------------------------------------------------------

public export
record SmallNatStats where
  constructor MkSmallNatStats
  valuesDemoted, opsDemoted, cmpsDemoted, guardsDemoted, loopsDemoted, narrowsEliminated : Nat

public export zeroSmallNatStats : SmallNatStats
zeroSmallNatStats = MkSmallNatStats 0 0 0 0 0 0

public export
Eq SmallNatStats where
  a == b = a.valuesDemoted == b.valuesDemoted && a.opsDemoted == b.opsDemoted
        && a.cmpsDemoted == b.cmpsDemoted && a.guardsDemoted == b.guardsDemoted
        && a.loopsDemoted == b.loopsDemoted && a.narrowsEliminated == b.narrowsEliminated

public export
Show SmallNatStats where
  show s = "smallNat(vals=" ++ show s.valuesDemoted ++ ",ops=" ++ show s.opsDemoted
        ++ ",cmps=" ++ show s.cmpsDemoted ++ ",guards=" ++ show s.guardsDemoted
        ++ ",loops=" ++ show s.loopsDemoted ++ ",narrows=" ++ show s.narrowsEliminated ++ ")"

addSnStats : SmallNatStats -> SmallNatStats -> SmallNatStats
addSnStats a b = MkSmallNatStats (a.valuesDemoted + b.valuesDemoted) (a.opsDemoted + b.opsDemoted)
  (a.cmpsDemoted + b.cmpsDemoted) (a.guardsDemoted + b.guardsDemoted)
  (a.loopsDemoted + b.loopsDemoted) (a.narrowsEliminated + b.narrowsEliminated)

public export
record SmallNatOut (0 before : List FnGraph) where
  constructor MkSmallNatOut
  outFns : List FnGraph
  delta  : DeltaRow before outFns
  stats  : SmallNatStats

record EdgeInfo where { constructor MkEdgeInfo; fromRgn : RegionId; actual : UOpId }

record SnCtx (0 s : Type) where
  constructor MkSnCtx
  defs     : STMap UOpId s Definition
  nodes    : STMap UOpId s UOpNode
  rgnTbl   : STMap RegionId s RegionNode
  incoming : STMap UOpId s (List EdgeInfo)
  ranges   : STMap UOpId s VBounds
  rewritten, bigUsed, demArgs, demNodes, removed : STSet UOpId s
  nextN    : STRef s (Bound Definitions)
  i64Of, reboxOf, substOut : STMap UOpId s UOpId
  added    : STVec s UOpNode
  replaced : STMap UOpId s UOpNode
  prepend  : STMap UOpId s (List UOpId)
  stats    : STRef s SmallNatStats

fitsI64Bounds : VBounds -> Bool
fitsI64Bounds b = fitsI64 b.lo && fitsI64 b.hi

topBounds : VBounds
topBounds = MkVBounds (i64Min - 1) (i64Max + 1)

clampRange : VBounds -> VBounds
clampRange b = if fitsI64Bounds b then b else topBounds

getFitRangeST : SnCtx s -> UOpId -> ST s (Maybe VBounds)
getFitRangeST c u = map (\case Just b => if fitsI64Bounds b then Just b else Nothing; Nothing => Nothing) (lookupST c.ranges u)

canWidenToI64 : Ty -> Bool
canWidenToI64 (TInt W64 Unsigned) = False
canWidenToI64 (TInt _ _)          = True
canWidenToI64 (TFin b)            = isValidFinBound b && cast b <= i64Max + 1
canWidenToI64 _                   = False

isIntroNode : UOpNode -> Bool
isIntroNode nd = case nd.instr of
  InstConst (CBig _)    => True
  InstCast CastNumWiden => nd.ty == TBig
  _ => maybe False isRawI64Intro (matchBigOp nd)

isBigGuardNode : UOpNode -> Bool
isBigGuardNode nd = case nd.instr of
  InstGuard GuardNonZero _ _ => nd.ty == TBig
  _ => False

bigDeps : UOpNode -> List UOpId
bigDeps nd = case (matchBigOp nd, nd.src) of
  (Just bop, [_])    => if isRawI64Intro bop then [] else nd.src
  (Just BOCmp, [a, b]) => [a, b]
  (Just bop, [a, b]) => if isJust (binSpec bop) then [a, b] else []
  _ => case (nd.instr, nd.src) of
    (InstCast CastNumNarrow, [a])     => [a]
    (InstGuard GuardNonZero _ _, [a]) => [a]
    (InstWhere, [_, t, f])            => [t, f]
    _ => []

resolveSubstST : Nat -> STMap UOpId s UOpId -> UOpId -> ST s UOpId
resolveSubstST Z _ u = pure u
resolveSubstST (S k) tbl u = case !(lookupST tbl u) of
  Just v  => if v == u then pure u else resolveSubstST k tbl v
  Nothing => pure u

emitSnPure : SnCtx s -> RegionId -> (ty : Ty) -> (xs : List UOpId) -> (ins : Instruction) ->
             {auto 0 ok : opRole (instructionOp ins) = RolePure} ->
             {auto 0 ar : Fits ins xs} -> {auto 0 res : Concludes ins ty} -> ST s UOpId
emitSnPure c home ty xs ins {ok} {ar} {res} = do
  nid <- allotST c.nextN
  ignore (pushSTVec c.added (mkPureNode nid ty home xs ins {ok} {arity = ar} {result = res}).node)
  pure nid

mkRebox : UOpId -> RegionId -> UOpId -> UOpNode
mkRebox nid home x = (mkPureNode nid TBig home [x] (InstCast CastNumWiden)).node

emitSnGuardNZ : SnCtx s -> RegionId -> UOpId -> ST s UOpId
emitSnGuardNZ c home x = do
  nid <- allotST c.nextN
  ignore (pushSTVec c.added (mkStmtNode nid i64Ty home [x] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "" 0 0))).node)
  pure nid

remapWithArgsST : (BlockArg -> UOpId -> ST s UOpId) -> (args : List BlockArg) -> (xs : List UOpId) -> ST s (Remap xs)
remapWithArgsST _ _ []               = pure (Remapped [] Refl)
remapWithArgsST _ [] (x :: xs)       = pure (Remapped (x :: xs) Refl)
remapWithArgsST f (a :: as) (x :: xs) = do
  y <- f a x
  Remapped ys eq <- remapWithArgsST f as xs
  pure (Remapped (y :: ys) (cong S eq))

isDescST : STMap RegionId s RegionNode -> Nat -> RegionId -> RegionId -> ST s Bool
isDescST _ Z _ _ = pure False
isDescST tbl (S k) target cur =
  if cur == target then pure True
  else lookupST tbl cur >>= maybe (pure False) (maybe (pure False) (isDescST tbl k target) . (.parent))

-- Every back edge preserves the lane or moves in the same direction.
-- Pred saturates at zero. A subtraction on Integer can cross it.
data Motion = FixedLane | DownLane | UpLane Integer Bool

-- A positive literal survives conversion to Nat unchanged. Nonpositive
-- literals cannot advance the counter, even when the conversion clamps.
stepConstant : STMap UOpId s UOpNode -> UOpId -> ST s (Maybe Integer)
stepConstant nodes u = do
  Just n <- lookupST nodes u | Nothing => pure Nothing
  Just c <- case (matchBigOp n, n.src) of
    (Just BONatFromBig, [x]) => lookupST nodes x
    _ => pure (Just n)
    | Nothing => pure Nothing
  let InstConst (CBig k) = c.instr | _ => pure Nothing
  pure (toMaybe (k > 0) k)

motionST : STMap UOpId s UOpNode -> UOpId -> List EdgeInfo -> ST s (Maybe Motion)
motionST nodes p = foldListST step (Just FixedLane)
  where
    step : Maybe Motion -> EdgeInfo -> ST s (Maybe Motion)
    step Nothing _ = pure Nothing
    step (Just dir) e = if e.actual == p then pure (Just dir) else do
      Just nd <- lookupST nodes e.actual | Nothing => pure Nothing
      case (matchBigOp nd, nd.src, dir) of
        (Just BOPred, [x], UpLane _ _) => pure Nothing
        (Just BOPred, [x], _) => pure (if x == p then Just DownLane else Nothing)
        (Just BOAdd, [x,y], DownLane) => pure Nothing
        (Just BOAdd, [x,y], _) => do
          True <- pure (x == p || y == p) | False => pure Nothing
          Just k <- stepConstant nodes (if x == p then y else x) | Nothing => pure Nothing
          let next = case dir of
                UpLane n same => UpLane (max n k) (same && n == k)
                _ => UpLane k True
          pure (Just next)
        _ => pure Nothing

-- Decode the inequality witnessed by the selected arm. A true select
-- of the form (p ? q : p) witnesses both p and q.
armLimitST : STMap UOpId s UOpNode -> UOpId -> RegionId -> UOpNode -> ST s (Maybe (UOpId, Bool))
armLimitST nodes p arm term = do
  let (InstSwitch [(k, hit)] miss, [u]) = (term.instr, term.src) | _ => pure Nothing
  False <- pure (hit == miss || (arm /= hit && arm /= miss)) | True => pure Nothing
  Just test <- lookupST nodes u | Nothing => pure Nothing
  let chosen = hit == arm
  if test.ty == TBool && (k == 0 || k == 1)
    then case (test.instr, test.src, chosen == (k == 1)) of
      (InstWhere, [x, y, z], True) => if x == z then do
        Nothing <- comparison x True | Just b => pure (Just b)
        comparison y True
        else pure Nothing
      (_, _, truth) => comparison u truth
    else pure (if k == -1 || k == 1 then bound test ((k == -1) == chosen) chosen else Nothing)
  where
    bound : UOpNode -> Bool -> Bool -> Maybe (UOpId, Bool)
    bound cmp lt strict = do
      (Just BOCmp, [a, b]) <- Just (matchBigOp cmp, cmp.src) | _ => Nothing
      let (lo, hi) = if lt then (a,b) else (b,a)
      if lo == p && hi /= p then Just (hi, strict) else Nothing

    comparison : UOpId -> Bool -> ST s (Maybe (UOpId, Bool))
    comparison u truth = do
      Just test <- lookupST nodes u | Nothing => pure Nothing
      let (InstAlu op, [x,y]) = (test.instr, test.src) | _ => pure Nothing
      True <- pure (op == AluSLt || op == AluSLe) | False => pure Nothing
      Just a <- lookupST nodes x | Nothing => pure Nothing
      Just b <- lookupST nodes y | Nothing => pure Nothing
      let zero = InstConst (CBits W32 Signed 0)
          strict = (op == AluSLt) == truth
      pure (if b.instr == zero then bound a truth strict
            else if a.instr == zero then bound b (not truth) strict else Nothing)

-- A limit need not be tested at the loop header. Walk the enclosing
-- regions of an advancing edge and require the arm to dominate every
-- other advance. An unchanged edge needs no bound.
stepLimitST : STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> Nat ->
              RegionId -> UOpId -> List EdgeInfo -> ST s (Maybe (UOpId, Bool))
stepLimitST nodes regions depth root p edges = case find (\e => e.actual /= p) edges of
  Nothing => pure Nothing
  Just e => go depth e.fromRgn
  where
    go : Nat -> RegionId -> ST s (Maybe (UOpId, Bool))
    go Z _ = pure Nothing
    go (S k) arm = do
      False <- pure (root == arm) | True => pure Nothing
      Just child <- lookupST regions arm | Nothing => pure Nothing
      let Just parent = child.parent | Nothing => pure Nothing
      Just rn <- lookupST regions parent | Nothing => pure Nothing
      Just term <- lookupST nodes rn.term | Nothing => pure Nothing
      Just cap <- armLimitST nodes p arm term | Nothing => go k parent
      ifST !(allListST (\e => if e.actual == p then pure True else isDescST regions depth arm e.fromRgn) edges)
           (pure (Just cap)) (go k parent)
joinEdgeRangesST : SnCtx s -> List EdgeInfo -> (requireNonNeg : Bool) -> ST s (Maybe VBounds)
joinEdgeRangesST c edges nonNeg =
  map (>>= id) (foldListST step (Just (the (Maybe VBounds) Nothing)) edges)
  where
    step : Maybe (Maybe VBounds) -> EdgeInfo -> ST s (Maybe (Maybe VBounds))
    step Nothing _    = pure Nothing
    step (Just cur) e = do
      Just r <- lookupST c.ranges e.actual | Nothing => pure Nothing
      if not (fitsI64Bounds r)
        then pure (Just (Just topBounds))
        else pure (if nonNeg && r.lo < 0 then Nothing else Just (Just (maybe r (clampRange . joinBounds r) cur)))

isNonNegI64Def : Definition -> Bool
isNonNegI64Def (Result sn) = case sn.instr of
  InstExtCall (BuiltinCall SymStrLength)              => True
  InstExtCall (BuiltinCall SymStrBytesLength)         => True
  InstExtCall (RustCall "idris_rt_str_length")        => True
  InstExtCall (RustCall "idris_rt_str_bytes_length")  => True
  _ => False
isNonNegI64Def _ = False

valueRangesST : STMap UOpId s Definition -> STMap UOpId s VBounds ->
                (UOpId -> VBounds -> ST s ()) -> FnGraph -> ST s ()
valueRangesST defs ranges setR fg = do
  let getR = lookupST ranges
  forEachST fg.nodes $ \nd => case (nd.instr, nd.src) of
    (InstConst cv@(CBig _), []) => whenJustST (constBounds cv) (setR nd.nodeId)
    (InstCast CastNumWiden, [x]) => whenST (nd.ty == TBig) $ do
      Nothing <- getR nd.nodeId | Just _ => pure ()
      whenJustST !(lookupST defs x) $ \dx =>
        whenJustST (if isNonNegI64Def dx then mkBounds 0 i64Max
                    else case defTy dx of TInt w s => widenBounds w s; TFin b => finBounds b; _ => Nothing) (setR nd.nodeId)
    (InstGuard GuardNonZero _ _, [x]) => whenST (nd.ty == TBig) $ whenJustST !(getR x) (setR nd.nodeId)
    (InstWhere, [_, t, f]) => whenST (nd.ty == TBig) $ do
      Just rt <- getR t | Nothing => pure ()
      Just rf <- getR f | Nothing => pure ()
      setR nd.nodeId (joinBounds rt rf)
    _ => case (matchBigOp nd, nd.src) of
      (Just BOFromIntS, [x]) => whenJustST !(lookupST defs x) $ \dx => whenST (defTy dx == i64Ty) $
        whenJustST (mkBounds (if isNonNegI64Def dx then 0 else i64Min) i64Max) (setR nd.nodeId)
      (Just BONatFromBig, [x]) => whenJustST !(getR x) (\r =>
        if not (fitsI64Bounds r) then setR nd.nodeId topBounds
        else setR nd.nodeId (if r.lo >= 0 then r else MkVBounds 0 (max 0 r.hi)))
      (Just BONeg,  [a]) => whenJustST !(getR a) (\r =>
        if not (fitsI64Bounds r) then setR nd.nodeId topBounds
        else whenJustST (mkBounds (negate r.hi) (negate r.lo)) (setR nd.nodeId))
      (Just BOPred, [a]) => whenJustST !(getR a) (\r =>
        if not (fitsI64Bounds r) then setR nd.nodeId topBounds
        else whenJustST (if r.lo >= 1 then mkBounds (r.lo - 1) (r.hi - 1) else if r.lo >= 0 then mkBounds 0 (max 0 (r.hi - 1)) else Nothing) (setR nd.nodeId))
      (Just bop, [a, b]) => whenJustST (binSpec bop) $ \sp => do
        Just ra <- getR a | Nothing => pure ()
        Just rb <- getR b | Nothing => pure ()
        if not (fitsI64Bounds ra) || not (fitsI64Bounds rb)
          then setR nd.nodeId topBounds
          else whenJustST (sp.xfer ra rb) (setR nd.nodeId)
      _ => pure ()

rangeStepST : SnCtx s -> FnGraph -> ST s Bool
rangeStepST c fg = do
  changed <- newSTRef False
  let setR : UOpId -> VBounds -> ST s ()
      setR u r0 = let r = clampRange r0 in case !(lookupST c.ranges u) of
        Nothing  => insertST c.ranges u r >> writeSTRef changed True
        Just old => let m = clampRange (joinBounds old r)
                    in whenST (m.lo /= old.lo || m.hi /= old.hi) (insertST c.ranges u m >> writeSTRef changed True)
      getR = lookupST c.ranges
  valueRangesST c.defs c.ranges setR fg
  let depth = S (length fg.regions)
  forEachST fg.regions $ \rn => whenST (isLabelKind rn.kind) $
    forEachST rn.args $ \arg => whenST (arg.argTy == TBig) $ do
      Just edges@(_ :: _) <- lookupST c.incoming arg.argId | _ => pure ()
      case rn.kind of
        RgnJoin => whenJustST !(joinEdgeRangesST c edges False) (setR arg.argId)
        RgnLoop => do
          curR <- getR arg.argId
          whenST (maybe True fitsI64Bounds curR) $ do
            (ents, backs) <- foldListST (\(es, bks), e => do
              bk <- isDescST c.rgnTbl depth rn.rgnId e.fromRgn
              pure (if bk then (es, e :: bks) else (e :: es, bks))) ([], []) edges
            whenJustST !(joinEdgeRangesST c ents True) $ \er =>
              if not (fitsI64Bounds er) then setR arg.argId topBounds
              else do
                case !(motionST c.nodes arg.argId backs) of
                  Nothing => pure ()
                  Just (UpLane k _) => do
                    Just (limit, strict) <- stepLimitST c.nodes c.rgnTbl depth rn.rgnId arg.argId backs
                      | Nothing => pure ()
                    Just lim <- getFitRangeST c limit
                      | Nothing => whenST (isJust curR) (setR arg.argId topBounds)
                    Just d <- lookupST c.defs limit | Nothing => pure ()
                    -- A changing endpoint could depend on the very counter
                    -- being bounded. Do not feed that cycle into widening.
                    stable <- case d of
                      Result n => case n.instr of
                        InstConst _ => pure True
                        _ => not <$> isDescST c.rgnTbl depth rn.rgnId n.home
                      Argument r _ => if r /= rn.rgnId then not <$> isDescST c.rgnTbl depth rn.rgnId r
                        else allListST (\e => if e.actual == limit then pure True
                                            else not <$> isDescST c.rgnTbl depth r e.fromRgn)
                                       !(lookupNatMapOr c.incoming limit [])
                    whenST stable $ setR arg.argId (MkVBounds er.lo (max er.hi (lim.hi + k - (if strict then 1 else 0))))
                  _ => setR arg.argId (MkVBounds 0 er.hi)
        _ => pure ()
  readSTRef changed

canDemoteNodeST : SnCtx s -> UOpNode -> ST s Bool
canDemoteNodeST c nd =
  let hasR = \u => map isJust (getFitRangeST c u)
      bothR = \a, b => do
        ra <- hasR a
        if ra then hasR b else pure False
  in case (matchBigOp nd, nd.src) of
    (Just BOCmp, [a, b]) => if nd.ty == i32Ty then bothR a b else pure False
    (Just BOToInt, [a])  => if nd.ty == i64Ty then hasR a else pure False
    (Just BOFromIntU, _) => pure False
    (Just bop, [x]) =>
      if nd.ty /= TBig then pure False
      else if isRawI64Intro bop then do
        okX <- map (maybe False (\d => defTy d == i64Ty)) (lookupST c.defs x)
        if okX then hasR nd.nodeId else pure False
      else case bop of
        BONeg        => bothR x nd.nodeId
        BONatFromBig => bothR x nd.nodeId
        BOPred       => bothR x nd.nodeId
        _            => pure False
    (Just bop, [a, b]) =>
      if nd.ty /= TBig || isNothing (binSpec bop) then pure False
      else do
        ab <- bothR a b
        if ab then hasR nd.nodeId else pure False
    (Just _, _) => pure False
    _ => case (nd.instr, nd.src) of
      (InstConst (CBig n), []) => pure (nd.ty == TBig && fitsI64 n)
      (InstCast CastNumWiden, [x]) =>
        if nd.ty /= TBig then pure False
        else do
          okX <- map (maybe False (canWidenToI64 . defTy)) (lookupST c.defs x)
          if okX then hasR nd.nodeId else pure False
      (InstCast CastNumNarrow, [a]) =>
        case nd.ty of
          TInt _ _ => do
            okA <- map (maybe False (\d => defTy d == TBig)) (lookupST c.defs a)
            if okA then hasR a else pure False
          _ => pure False
      (InstGuard GuardNonZero _ _, [a]) =>
        if nd.ty == TBig then bothR a nd.nodeId else pure False
      (InstWhere, [_, t, f]) =>
        if nd.ty /= TBig then pure False
        else do
          tf <- bothR t f
          if tf then hasR nd.nodeId else pure False
      _ => pure False

mutual
  ensureI64 : Nat -> SnCtx s -> UOpId -> ST s (Maybe UOpId)
  ensureI64 Z _ _ = pure Nothing
  ensureI64 (S fuel) c u = case !(lookupST c.i64Of u) of
    Just x  => pure (Just x)
    Nothing => do
      dem <- testBitST c.demNodes u
      done <- testBitST c.rewritten u
      ifST (dem && not done)
        (do whenJustST !(lookupST c.nodes u) (rewriteSnNodeST fuel c)
            lookupST c.i64Of u)
        (pure Nothing)

  rewriteSnNodeST : Nat -> SnCtx s -> UOpNode -> ST s ()
  rewriteSnNodeST Z _ _ = pure ()
  rewriteSnNodeST (S fuel) c nd = do
    done <- testBitST c.rewritten nd.nodeId
    False <- pure done | True => pure ()
    setBitST c.rewritten nd.nodeId
    hasBig <- testBitST c.bigUsed nd.nodeId
    let cI64 = \n => emitSnPure c nd.home i64Ty [] (InstConst (CBits W64 Signed n))
        cI32 = \n => emitSnPure c nd.home i32Ty [] (InstConst (CBits W32 Signed n))
        bindIntro = \x64 => do
          insertST c.i64Of nd.nodeId x64
          modifySTRef c.stats ({ valuesDemoted $= S })
          unlessST hasBig (setBitST c.removed nd.nodeId)
        finish = \x64 => do
          insertST c.i64Of nd.nodeId x64
          modifySTRef c.stats ({ opsDemoted $= S })
          if hasBig then insertST c.replaced nd.nodeId (mkRebox nd.nodeId nd.home x64) else setBitST c.removed nd.nodeId
        dropAs = \x, f => insertST c.substOut nd.nodeId x >> setBitST c.removed nd.nodeId >> modifySTRef c.stats f
    case (matchBigOp nd, nd.src) of
      (Just bop, [x]) => if isRawI64Intro bop then bindIntro x
        else do
          Just a64 <- ensureI64 fuel c x | Nothing => pure ()
          case bop of
            BOToInt => dropAs a64 ({ narrowsEliminated $= S })
            BONeg   => emitSnPure c nd.home i64Ty [a64] (InstAlu AluNeg) >>= finish
            BONatFromBig => do
              Just ra <- getFitRangeST c x | Nothing => pure ()
              if ra.lo >= 0 then finish a64 else do
                z <- cI64 0
                lt <- emitSnPure c nd.home TBool [a64, z] (InstAlu AluSLt)
                emitSnPure c nd.home i64Ty [lt, z, a64] InstWhere >>= finish
            BOPred => do
              Just ra <- getFitRangeST c x | Nothing => pure ()
              sub <- emitSnPure c nd.home i64Ty [a64, !(cI64 1)] (InstAlu AluSub)
              if ra.lo >= 1 then finish sub else do
                z <- cI64 0
                gt <- if ra.lo >= 0
                        then emitSnPure c nd.home TBool [z, a64] (InstAlu AluNe)
                        else emitSnPure c nd.home TBool [z, a64] (InstAlu AluSLt)
                emitSnPure c nd.home i64Ty [gt, sub, z] InstWhere >>= finish
            _ => pure ()
      (Just BOCmp, [a, b]) => do
        Just a64 <- ensureI64 fuel c a | Nothing => pure ()
        Just b64 <- ensureI64 fuel c b | Nothing => pure ()
        Just ra <- getFitRangeST c a | Nothing => pure ()
        Just rb <- getFitRangeST c b | Nothing => pure ()
        eq <- emitSnPure c nd.home TBool [a64, b64] (InstAlu AluEq)
        let choose = \n => do
              z <- cI32 0
              other <- cI32 n
              emitSnPure c nd.home i32Ty [eq, z, other] InstWhere
        out <- if ra.hi <= rb.lo then choose (-1) else if ra.lo >= rb.hi then choose 1 else do
          lt <- emitSnPure c nd.home TBool [a64, b64] (InstAlu AluSLt)
          emitSnPure c nd.home i32Ty [lt, !(cI32 (-1)), !(choose 1)] InstWhere
        dropAs out ({ cmpsDemoted $= S })
      (Just bop, [a, b]) => whenJustST (binSpec bop) $ \sp => do
        Just a64 <- ensureI64 fuel c a | Nothing => pure ()
        Just b64 <- ensureI64 fuel c b | Nothing => pure ()
        rhs <- if sp.guarded then do g <- emitSnGuardNZ c nd.home b64; insertST c.prepend nd.nodeId [g]; pure g else pure b64
        emitSnPure c nd.home i64Ty [a64, rhs] (InstAlu sp.alu) {ar = sp.arity} >>= finish
      _ => case (nd.instr, nd.src) of
        (InstConst (CBig n), []) => whenST (fitsI64 n) (cI64 n >>= bindIntro)
        (InstCast CastNumWiden, [x]) => whenJustST !(lookupST c.defs x) $ \dx =>
          case defTy dx of
            TInt W64 Signed   => bindIntro x
            TInt _   Signed   => emitSnPure c nd.home i64Ty [x] (InstCast CastSExt) >>= bindIntro
            TInt W64 Unsigned => pure ()
            TInt _   Unsigned => emitSnPure c nd.home i64Ty [x] (InstCast CastZExt) >>= bindIntro
            TFin b => whenST (isValidFinBound b && cast b <= i64Max + 1) $ do
              let uw = finBoundWidth b
              bc <- emitSnPure c nd.home (TInt uw Unsigned) [x] (InstCast CastBitcast)
              emitSnPure c nd.home i64Ty [bc] (InstCast (if uw == W64 then CastBitcast else CastZExt)) >>= bindIntro
            _ => pure ()
        (InstCast CastNumNarrow, [a]) => do
          Just a64 <- ensureI64 fuel c a | Nothing => pure ()
          case nd.ty of
            TInt W64 Signed   => dropAs a64 ({ narrowsEliminated $= S })
            TInt W64 Unsigned => emitSnPure c nd.home (TInt W64 Unsigned) [a64] (InstCast CastBitcast) >>= \t => dropAs t ({ narrowsEliminated $= S })
            TInt w s          => emitSnPure c nd.home (TInt w s) [a64] (InstCast CastTrunc) >>= \t => dropAs t ({ narrowsEliminated $= S })
            _                 => pure ()
        (InstGuard GuardNonZero cause loc, [a]) => do
          Just a64 <- ensureI64 fuel c a | Nothing => pure ()
          insertST c.replaced nd.nodeId (mkStmtNode nd.nodeId i64Ty nd.home [a64] (InstGuard GuardNonZero cause loc)).node
          insertST c.i64Of nd.nodeId nd.nodeId; modifySTRef c.stats ({ guardsDemoted $= S })
        (InstWhere, [cond, t, f]) => do
          Just t64 <- ensureI64 fuel c t | Nothing => pure ()
          Just f64 <- ensureI64 fuel c f | Nothing => pure ()
          emitSnPure c nd.home i64Ty [cond, t64, f64] InstWhere >>= finish
        _ => pure ()

-- The nonempty arm is useful only if every back edge takes the predecessor.
-- With a nonnegative seed this makes pred an exact subtraction in that arm.
countdownST : STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> Nat ->
              RegionNode -> STMap UOpId s (List EdgeInfo) -> ST s (Maybe (UOpId, RegionId))
countdownST nodes regions depth root incoming = do
  Just t <- lookupST nodes root.term | Nothing => pure Nothing
  let (InstSwitch [(k,hit)] miss, [u]) = (t.instr,t.src) | _ => pure Nothing
  False <- pure (hit == miss) | True => pure Nothing
  Just test <- lookupST nodes u | Nothing => pure Nothing
  Just (cmp, body, key) <- case (test.instr, test.src) of
    (InstAlu AluEq, [v,z]) => do
      Just zero <- lookupST nodes z | Nothing => pure Nothing
      True <- pure (zero.instr == InstConst (CBits W32 Signed 0) && (k == 0 || k == 1)) | False => pure Nothing
      map (map (\cmp => (cmp, if k == 1 then miss else hit, the Integer 0))) (lookupST nodes v)
    _ => pure (Just (test, if k == 0 then miss else hit, k))
    | Nothing => pure Nothing
  let (Just BOCmp,[a,b]) = (matchBigOp cmp,cmp.src) | _ => pure Nothing
  let zero = \v => map (maybe False (\n => n.instr == InstConst (CBig 0))) (lookupST nodes v)
  Just q <- ifST !(zero b) (pure (toMaybe (kIsZeroOr key 1) a))
             (ifST !(zero a) (pure (toMaybe (kIsZeroOr key (-1)) b)) (pure Nothing))
    | Nothing => pure Nothing
  Just es <- lookupST incoming q | Nothing => pure Nothing
  Just DownLane <- motionST nodes q es | _ => pure Nothing
  ok <- allListST (\e => if e.actual == q then pure False else isDescST regions depth body e.fromRgn) es
  pure (if ok then Just (q,body) else Nothing)
  where
    kIsZeroOr : Integer -> Integer -> Bool
    kIsZeroOr v sign = v == 0 || v == sign

-- A stored extent is part of the allocation, never a writable slot.
-- Keep the enclosing sum, its actual constructor and its field together.
data Backing = DirectBuffer UOpId | StoredBuffer UOpId Nat Nat Nat Ty

record Window where
  constructor Slice
  pos, remaining : UOpId
  stride : Integer
  limit : Maybe UOpId
  body : RegionId
  checks : SM.SortedMap UOpId (UOpId, Backing)

windowST : Integer -> FnGraph -> RegionNode -> STMap UOpId s UOpNode -> STMap RegionId s RegionNode ->
           STMap UOpId s (List EdgeInfo) -> STSet UOpId s -> ST s (Maybe Window)
windowST smallMax fg root nodes regions incoming required = do
  let depth = S (length fg.regions)
  Just (q,body) <- countdownST nodes regions depth root incoming | Nothing => pure Nothing
  True <- testBitST required q | False => pure Nothing
  foldListST (\win,nd => do
    Just w <- search depth q body win nd | Nothing => pure win
    pure (Just w)) Nothing fg.nodes
  where
    fixed : UOpId -> ST s Bool
    fixed u = do
      Just es <- lookupST incoming u | Nothing => pure False
      pure (all (\e => e.actual == u) es)

    buffer : UOpId -> ST s (Maybe Backing)
    buffer u = do
      -- A load from a fixed reference can still read a changing value.
      False <- fixed u
        | True => pure (toMaybe (any (\a => a.argId == u && hasStoredExtent a.argTy) root.args) (DirectBuffer u))
      Just f <- lookupST nodes u | Nothing => pure Nothing
      let (InstField sid cid i, [obj]) = (f.instr, f.src) | _ => pure Nothing
      True <- pure (hasStoredExtent f.ty) | False => pure Nothing
      True <- fixed obj | False => pure Nothing
      pure (Just (StoredBuffer obj sid cid i f.ty))

    search : Nat -> UOpId -> RegionId -> Maybe Window -> UOpNode -> ST s (Maybe Window)
    search depth q body win nd = do
      let (InstGuard GuardInBounds _ _, [x,cap]) = (nd.instr,nd.src) | _ => pure Nothing
      True <- isDescST regions depth body nd.home | False => pure Nothing
      Just ix <- lookupST nodes x | Nothing => pure Nothing
      let (InstCast CastNumNarrow, [p]) = (ix.instr,ix.src) | _ => pure Nothing
      Just ext <- lookupST nodes cap | Nothing => pure Nothing
      let (InstLoad,[buf]) = (ext.instr,ext.src) | _ => pure Nothing
      Just store <- buffer buf | Nothing => pure Nothing
      let add = SM.insert nd.nodeId (x,store)
      Nothing <- pure win
        | Just w => pure (toMaybe (w.pos == p) ({ checks $= add } w))
      Just es <- lookupST incoming p | Nothing => pure Nothing
      Just (UpLane step True) <- motionST nodes p es | _ => pure Nothing
      True <- pure (step <= smallMax && all (\e => e.actual /= p) es) | False => pure Nothing
      -- Even without a live logical length we can bound this counter
      -- against the immediate range. Never infer a logical bound from storage.
      limit <- case !(stepLimitST nodes regions depth root.rgnId p es) of
        Just (n,True) => pure (toMaybe (!(testBitST required n) && !(fixed n)) n)
        _ => pure Nothing
      setBitST required p
      pure (Just (Slice p q step limit body (add SM.empty)))

-- Build the fast entry after the successful range comparisons. Every
-- narrowing is dominated by the corresponding two arbitrary precision tests.
loopEntryST : STRef s (Bound Definitions) -> STRef s (Bound Regions) ->
              RegionNode -> RegionId -> RegionId -> RegionId -> RegionId ->
              Integer -> List UOpId -> STSet UOpId s -> Maybe Window ->
              ST s (Maybe (List UOpNode, List RegionNode, List (UOpId, VBounds)))
loopEntryST nextN nextR origRoot rNewRoot entry rFast rLoop smallMax guarded required win = do
  extra <- newSTVec 32
  let addN : UOpNode -> ST s UOpId
      addN nd = ignore (pushSTVec extra nd) $> nd.nodeId
      emitPure : RegionId -> (ty : Ty) -> (xs : List UOpId) -> (ins : Instruction) ->
                 {auto 0 ok : opRole (instructionOp ins) = RolePure} ->
                 {auto 0 ar : Fits ins xs} -> {auto 0 res : Concludes ins ty} -> ST s UOpId
      emitPure h ty xs ins {ok} {ar} {res} = do u <- allotST nextN; addN (mkPureNode u ty h xs ins {ok} {arity = ar} {result = res}).node
      emitStmt : RegionId -> (ty : Ty) -> (xs : List UOpId) -> (ins : Instruction) ->
                 {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
                 {auto 0 ar : Fits ins xs} -> {auto 0 res : Concludes ins ty} -> ST s UOpId
      emitStmt h ty xs ins {ok} {ar} {res} = do u <- allotST nextN; addN (mkStmtNode u ty h xs ins {ok} {arity = ar} {result = res}).node
      enter : ST s (List UOpId, UOpId, List (UOpId, VBounds))
      enter = do
        (args, stmts, seeds) <- foldListST (\(as, sts, sds), a =>
          if not !(testBitST required a.argId) then pure (a.argId :: as, sts, sds) else do
            u64  <- emitPure rFast i64Ty [a.argId] (InstCast CastNumNarrow)
            uBox <- emitPure rFast TBig  [u64]     (InstCast CastNumWiden)
            pure (uBox :: as, uBox :: u64 :: sts, (uBox, MkVBounds 0 smallMax) :: sds))
          (the (List UOpId) [], the (List UOpId) [], the (List (UOpId, VBounds)) []) origRoot.args
        jmp <- allotST nextN
        ignore (addN (mkTermNode jmp rFast (reverse args) (InstJump rLoop)).node)
        pure (reverse stmts, jmp, seeds)
  False <- pure (rFast == rNewRoot) | True => do
    (fastStmts, jmpId, seeds) <- enter
    let start = MkRegionNode rNewRoot Nothing RgnFnBody origRoot.args [(length fastStmts, rLoop)] fastStmts jmpId
    pure (Just (!(toListSTVec extra), [start], seeds))
  c0      <- emitPure rNewRoot TBig  [] (InstConst (CBig 0))
  cMax    <- emitPure rNewRoot TBig  [] (InstConst (CBig smallMax))
  cZero32 <- emitPure rNewRoot i32Ty [] (InstConst (CBits W32 Signed 0))
  cFalse  <- emitPure rNewRoot TBool [] (InstConst (CBool False))
  (mCond, rootStmtsRev) <- foldListST (\(mAcc, sts), p => do
    cLo <- emitStmt rNewRoot i32Ty [p, c0] (InstExtCall (BuiltinCall SymBigCmp))
    ge0 <- emitPure rNewRoot TBool [cZero32, cLo] (InstAlu AluSLe)
    upper <- case win of
      Just w => if p == w.remaining && w.stride > 1
        then emitPure rNewRoot TBig [] (InstConst (CBig (smallMax `div` w.stride)))
        else pure cMax
      Nothing => pure cMax
    cHi <- emitStmt rNewRoot i32Ty [p, upper] (InstExtCall (BuiltinCall SymBigCmp))
    leM <- emitPure rNewRoot TBool [cHi, cZero32] (InstAlu AluSLe)
    okP <- emitPure rNewRoot TBool [ge0, leM, cFalse] InstWhere
    nxt <- case mAcc of
      Nothing => pure okP
      Just a0 => emitPure rNewRoot TBool [a0, okP, cFalse] InstWhere
    pure (Just nxt, cHi :: cLo :: sts)) (Nothing, the (List UOpId) []) guarded
  Just condId <- pure mCond | Nothing => pure Nothing
  pres <- newSTVec 8
  let header : RegionId -> RegionId -> List UOpId -> UOpId -> ST s ()
      header r parent ss tr = ignore (pushSTVec pres (MkRegionNode r (Just parent) RgnSwitchArm [] [] ss tr))
      -- Each miss goes to the same untouched body with the original arguments.
      test : RegionId -> RegionId -> UOpId -> Integer -> ST s UOpId
      test r good val key = do
        bad <- allotST nextR
        out <- allotST nextN
        ignore (addN (mkTermNode out bad [] (InstJump origRoot.rgnId)).node)
        header bad r [] out
        branch <- allotST nextN
        addN (mkTermNode branch r [val] (InstSwitch [(key,good)] bad)).node
  (swId,parentOfFast) <- case win of
    Nothing => do
      sw <- allotST nextN
      ignore (addN (mkTermNode sw rNewRoot [condId] (InstSwitch [(1, entry)] origRoot.rgnId)).node)
      pure (sw,rNewRoot)
    Just w => do
      sw <- test rNewRoot entry condId 1
      p <- emitPure entry i64Ty [w.pos] (InstCast CastNumNarrow)
      q <- emitPure entry i64Ty [w.remaining] (InstCast CastNumNarrow)
      n <- emitPure entry i64Ty [fromMaybe cMax w.limit] (InstCast CastNumNarrow)
      z <- emitPure entry i64Ty [] (InstConst (CBits W64 Signed 0))
      nonempty <- emitPure entry TBool [z,q] (InstAlu AluSLt)
      -- The count is at most M / stride. Both the scaled distance
      -- and the start are at most M, so the sum fits signed i64.
      delta <- if w.stride == 1 then pure q else do
        step <- emitPure entry i64Ty [] (InstConst (CBits W64 Signed w.stride))
        emitPure entry i64Ty [q,step] (InstAlu AluMul)
      end <- emitPure entry i64Ty [p,delta] (InstAlu AluAdd)
      fits <- emitPure entry TBool [end,n] (InstAlu AluSLe)
      both <- emitPure entry TBool [nonempty,fits,cFalse] InstWhere
      let stores = map (snd . snd) (SM.toList w.checks)
      ready <- allotST nextR
      rest <- mapListST (\_ => allotST nextR) (drop 1 stores)
      header entry rNewRoot [p,q,n] !(test entry ready both 1)
      -- Each guard needs its own storage witness. Never touch any backing
      -- on a zero trip. A miss preserves the original order and blame.
      (_,parent) <- foldListST (\(cur,up),(store,next) => do
        (r,par,buf,reads) <- case store of
          DirectBuffer u => pure (cur,up,u,the (List UOpId) [])
          StoredBuffer obj sid cid i ty => do
            arm <- allotST nextR
            tag <- emitStmt cur (TInt W32 Unsigned) [obj] InstTag
            header cur up [tag] !(test cur arm tag (cast cid))
            field <- emitStmt arm ty [obj] (InstField sid cid i) {res = Refl}
            pure (arm,cur,field,[field])
        size <- emitStmt r i64Ty [buf] InstLoad
        enough <- emitPure r TBool [end,size] (InstAlu AluSLe)
        header r par (reads ++ [size]) !(test r next enough 1)
        pure (next,r)) (ready,entry) (zip stores (rest ++ [rFast]))
      pure (sw,parent)
  headers <- toListSTVec pres
  (fastStmts, jmpId, seeds) <- enter
  extraNodes <- toListSTVec extra
  let newRootRgn = MkRegionNode rNewRoot Nothing RgnFnBody origRoot.args (if isJust win then [(0,origRoot.rgnId)] else []) (reverse rootStmtsRev) swId
      fastRgn    = MkRegionNode rFast (Just parentOfFast) RgnSwitchArm [] [(length fastStmts, rLoop)] fastStmts jmpId
  pure (Just (extraNodes, newRootRgn :: fastRgn :: headers, seeds))

smallMax : Integer
smallMax = 4611686018427387903

-- Only facts independent of caller parameters can establish an entry
-- invariant. The scan never propagates assumptions around a call cycle.
-- A forward reference missing from this scan remains unknown.
entryFactsST : UIRModule -> ST s (STMap FnId s (List Bool))
entryFactsST m = do
  eligible <- newSTBitSet m.nextFn
  entries <- newSTTable m.nextFn
  forEachST m.fns $ \f =>
    whenST (any (\a => a.argTy == TBig) (fromMaybe [] f.rootArgs)
              && any (\n => n.instr == InstTailCall f.fnId Nothing) f.nodes && not (isGpuKernelFn f))
           (setBitST eligible f.fnId)
  forEachST (forget m.roots) (clearBitST eligible)
  forEachST m.fns $ \f => do
    sites <- filterListST (\n => case directCall n of
      Nothing => pure False
      Just t => if n.instr == InstTailCall f.fnId Nothing then pure False else testBitST eligible t.callee) f.nodes
    unlessST (null sites) $ do
      ranges <- newSTTable (definitionCapacity f)
      valueRangesST !(definitionTableST f) ranges (\u,b => insertST ranges u (clampRange b)) f
      forEachST sites $ \n => whenJustST (directCall n) $ \t => do
        actual <- mapListST (\u => map (maybe False (\b => b.lo >= 0 && b.hi <= smallMax)) (lookupST ranges u)) n.src
        -- Retain just the intersection, independent of caller count.
        modifyST entries t.callee $ \old => Just $ case old of
          Nothing => actual
          Just prev => zipWith (\x,y => x && y) prev actual
  pure entries

-- Every excluded self call must become a loop backedge. A physical
-- window still needs its original checks, including on the zero trip.
promoteSelfBigLoopST : List Bool -> FnGraph -> ST s (Maybe (FnGraph, List (UOpId, VBounds)))
promoteSelfBigLoopST facts fg = do
  let False = any (\r => r.kind == RgnLoop || isIsolatedKind r.kind) fg.regions
           || any (\n => n.op == OpHole) fg.nodes | True => pure Nothing
      Just origRoot = fastRootRegion fg | Nothing => pure Nothing
      arity = length origRoot.args
      selfTails = filter (\n => n.instr == InstTailCall fg.fnId Nothing && length n.src == arity) fg.nodes
  False <- pure (isNil selfTails) | True => pure Nothing
  nodes <- loadNodeTblST fg.nodes
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
  regions <- loadRgnTblST fg.regions
  incoming <- newSTTable nCap
  forEachST selfTails $ \tc => forEachST (zip origRoot.args tc.src) $ \(a,u) =>
    consNatMap incoming a.argId (MkEdgeInfo tc.home u)
  required <- newSTBitSet nCap
  forEachST origRoot.args $ \a => whenST (a.argTy == TBig) $ do
    let p = a.argId
    edges <- lookupNatMapOr incoming p []
    case !(motionST nodes p edges) of
      Just DownLane => setBitST required p
      Just (UpLane k _) => do
        Just (limit, _) <- stepLimitST nodes regions (S (length fg.regions)) origRoot.rgnId p edges
          | Nothing => pure ()
        Just limits <- lookupST incoming limit | Nothing => pure ()
        whenST (k <= smallMax && all (\e => e.actual == limit) limits)
               (setBitST required p >> setBitST required limit)
      _ => pure ()
  win <- windowST smallMax fg origRoot nodes regions incoming required
  mask <- mapListST (\a => testBitST required a.argId) origRoot.args
  let guarded = map fst (filter snd (zip (map (.argId) origRoot.args) mask))
  False <- pure (isNil guarded) | True => pure Nothing
  let direct = isNothing win && length facts == arity && all (\(need,ok) => ok || not need) (zip mask facts)
  nextN <- newSTRef nCap
  nextR <- newSTRef rCap
  idMap <- newSTTable nCap
  rMap  <- newSTTable rCap
  rNewRoot <- allotST nextR
  entry    <- allotST nextR
  rFast    <- ifST (isJust win) (allotST nextR) (pure (if direct then rNewRoot else entry))
  rLoop    <- allotST nextR
  insertST rMap origRoot.rgnId rLoop
  forEachST fg.regions (\rn => whenST (rn.rgnId /= origRoot.rgnId) (allotST nextR >>= insertST rMap rn.rgnId))
  forEachST fg.regions (\rn => forEachST rn.args (\a => allotST nextN >>= insertST idMap a.argId))
  forEachST fg.nodes (\nd => allotST nextN >>= insertST idMap nd.nodeId)
  let mapU : UOpId -> ST s UOpId
      mapU u = map (fromMaybe u) (lookupST idMap u)
      mapR : RegionId -> ST s RegionId
      mapR r = map (fromMaybe r) (lookupST rMap r)
  -- Each advance preserves p + stride*q. Here q is positive, so even
  -- a saturating predecessor is exact. There is no such premise on
  -- the terminating arm, where p can equal the bound.
  shortcuts <- case win of
    Nothing => pure []
    Just w => foldListST (\acc,nd => do
      let (Just BOCmp,[x,y]) = (matchBigOp nd,nd.src) | _ => pure acc
      True <- pure ((x == w.pos && Just y == w.limit) || (Just x == w.limit && y == w.pos)) | False => pure acc
      True <- isDescST regions (S (length fg.regions)) w.body nd.home | False => pure acc
      let val : Integer = if x == w.pos then -1 else 1
      pure ((nd.nodeId, val) :: acc)) (the (List (UOpId, Integer)) []) fg.nodes
  let known = SM.fromList shortcuts
      checks = maybe SM.empty (.checks) win
      omit = isJust . flip SM.lookup checks
  forEachST (SM.toList checks) $ \(u,(x,_)) => mapU x >>= insertST idMap u
  clonedNodes <- mapListST (\nd => do
    nid <- mapU nd.nodeId
    nh  <- mapR nd.home
    Nothing <- pure (SM.lookup nd.nodeId known)
      | Just k => pure (mkPureNode nid i32Ty nh [] (InstConst (CBits W32 Signed k))).node
    if nd.instr == InstTailCall fg.fnId Nothing && length nd.src == arity
      then do
        ss <- mapListST mapU nd.src
        pure (mkTermNode nid nh ss (InstJump rLoop)).node
      else do
        ss <- remapSrcM mapU nd.src
        nd1 <- traverseNodeRegions mapR (relabelNode nid nh nd ss)
        pure nd1) (filter (not . omit . (.nodeId)) fg.nodes)
  clonedRgns <- mapListST (\rn => do
    let rn = retainBindings rn (filter (\u => not (omit u || isJust (SM.lookup u known))) rn.stmts)
    rid  <- mapR rn.rgnId
    par  <- if rn.rgnId == origRoot.rgnId then pure (Just rFast) else maybe (pure Nothing) (map Just . mapR) rn.parent
    let knd = if rn.rgnId == origRoot.rgnId then RgnLoop else rn.kind
    as   <- mapListST (\a => map (\u => { argId := u } a) (mapU a.argId)) rn.args
    ds   <- mapListST (\(p, r) => map (p,) (mapR r)) rn.decls
    ss   <- mapListST mapU rn.stmts
    trm  <- mapU rn.term
    pure (MkRegionNode rid par knd as ds ss trm)) fg.regions
  Just (extraNodes,entries,seeds) <- loopEntryST nextN nextR origRoot rNewRoot entry rFast rLoop smallMax guarded required win
    | Nothing => pure Nothing
  False <- pure direct | True => do
    pure (Just (MkFnGraph fg.fnId fg.fnName fg.retTy rNewRoot (clonedNodes ++ extraNodes) (entries ++ clonedRgns), seeds))
  starts <- case win of
    Nothing => pure seeds
    Just w => do u <- mapU w.pos; pure ((u,MkVBounds 0 smallMax) :: seeds)
  let slowRgn = { parent := Just rNewRoot, kind := if isJust win then RgnJoin else RgnSwitchArm, args := [] } origRoot
      origRest = filter (\r => r.rgnId /= origRoot.rgnId) fg.regions
      fg' = MkFnGraph fg.fnId fg.fnName fg.retTy rNewRoot (fg.nodes ++ clonedNodes ++ extraNodes) (entries ++ slowRgn :: origRest ++ clonedRgns)
  pure (Just (fg', starts))

demoteFnCoreST : FnGraph -> List (UOpId, VBounds) -> ST s (Maybe (FnGraph, SmallNatStats))
demoteFnCoreST fg seedBounds = do
  let hasBig = any (\n => n.ty == TBig || isJust (matchBigOp n)) fg.nodes
            || any (\r => any (\a => a.argTy == TBig) r.args) fg.regions
  False <- pure (not hasBig) | True => pure Nothing
  let nCap = definitionCapacity fg
  defs <- definitionTableST fg; nodes <- loadNodeTblST fg.nodes; rgnTbl <- loadRgnTblST fg.regions
  incoming <- newSTTable nCap
  forEachST fg.nodes $ \nd => case nd.instr of
    InstJump t => whenJustST !(lookupST rgnTbl t) $ \rn =>
      forEachST (zip rn.args nd.src) $ \(a, u) => consNatMap incoming a.argId (MkEdgeInfo nd.home u)
    _ => pure ()
  c <- MkSnCtx defs nodes rgnTbl incoming <$> newSTTable nCap <*> newSTBitSet nCap <*> newSTBitSet nCap
        <*> newSTBitSet nCap <*> newSTBitSet nCap <*> newSTBitSet nCap <*> newSTRef nCap
        <*> newSTTable nCap <*> newSTTable nCap <*> newSTTable nCap
        <*> newSTVec 32 <*> newSTTable nCap <*> newSTTable nCap <*> newSTRef zeroSmallNatStats
  forEachST seedBounds (\(u, b) => insertST c.ranges u (clampRange b))
  let fixLoop : Nat -> ST s ()
      fixLoop Z     = pure ()
      fixLoop (S k) = whenST !(rangeStepST c fg) (fixLoop k)
  fixLoop (max 2 (min 8 (length fg.nodes)))
  forEachST fg.regions $ \rn => whenST (isLabelKind rn.kind) $
    forEachST rn.args $ \a => whenST (a.argTy == TBig) $
      whenJustST !(getFitRangeST c a.argId) (\_ => setBitST c.demArgs a.argId)
  forEachST fg.nodes (\nd => whenST !(canDemoteNodeST c nd) (setBitST c.demNodes nd.nodeId))
  let isBigDemotedST : UOpId -> ST s Bool
      isBigDemotedST u = do
        inA <- testBitST c.demArgs u
        if inA then pure True else do
          inN <- testBitST c.demNodes u
          if not inN then pure False
            else map (maybe False (\d => defTy d == TBig)) (lookupST c.defs u)
      clearBigGuardIfUsed : STRef s Bool -> UOpId -> ST s ()
      clearBigGuardIfUsed ch u = whenST !(testBitST c.demNodes u) $
        whenJustST !(lookupST c.nodes u) $ \un =>
          whenST (isBigGuardNode un) (clearBitST c.demNodes u >> writeSTRef ch True)
      pruneStep : ST s Bool
      pruneStep = do
        ch <- newSTRef False
        forEachST fg.nodes $ \nd => whenST !(testBitST c.demNodes nd.nodeId) $ do
          ok <- allListST isBigDemotedST (bigDeps nd)
          unlessST ok (clearBitST c.demNodes nd.nodeId >> writeSTRef ch True)
        forEachST fg.nodes $ \nd => case (nd.instr, nd.src) of
          (InstJump t, actuals) => whenJustST !(lookupST rgnTbl t) $ \rn =>
            forEachST (zip rn.args actuals) $ \(a, u) => whenST (a.argTy == TBig) $ do
              isDA <- testBitST c.demArgs a.argId
              ifST isDA
                (unlessST !(isBigDemotedST u) (clearBitST c.demArgs a.argId >> writeSTRef ch True))
                (clearBigGuardIfUsed ch u)
          _ => do
            dem <- if maybe False isRawI64Intro (matchBigOp nd) then pure False else testBitST c.demNodes nd.nodeId
            unlessST dem (forEachST nd.src (clearBigGuardIfUsed ch))
        readSTRef ch
      pruneFix : Nat -> ST s ()
      pruneFix Z     = pure ()
      pruneFix (S k) = whenST !pruneStep (pruneFix k)
  let totalArgs = foldl (\acc, rn => acc + length rn.args) 0 fg.regions
  pruneFix (S (length fg.nodes + totalArgs))
  forEachST fg.nodes $ \nd => case (nd.instr, nd.src) of
    (InstJump t, actuals) => whenJustST !(lookupST rgnTbl t) $ \rn =>
      forEachST (zip rn.args actuals) $ \(a, u) => whenST (a.argTy == TBig) $
        unlessST !(testBitST c.demArgs a.argId) (setBitST c.bigUsed u)
    _ => do
      dem <- if maybe False isRawI64Intro (matchBigOp nd) then pure False else testBitST c.demNodes nd.nodeId
      unlessST dem $ forEachST nd.src $ \u => whenJustST !(lookupST c.defs u) $ \du =>
        whenST (defTy du == TBig) (setBitST c.bigUsed u)
  emptyN <- isEmptyST c.demNodes
  emptyA <- isEmptyST c.demArgs
  False <- pure (emptyN && emptyA) | True => pure Nothing
  newRgns <- mapListST (\rn => do
    top <- newSTVec 4
    args' <- mapListST (\a => do
      if not !(testBitST c.demArgs a.argId) then pure a else do
        insertST c.i64Of a.argId a.argId
        modifySTRef c.stats ({ valuesDemoted $= S, loopsDemoted $= (if rn.kind == RgnLoop then S else id) })
        whenST !(testBitST c.bigUsed a.argId) $ do
          nid <- allotST c.nextN; ignore (pushSTVec c.added (mkRebox nid rn.rgnId a.argId))
          insertST c.reboxOf a.argId nid; ignore (pushSTVec top nid)
        pure ({ argTy := i64Ty } a)) rn.args
    topIds <- toListSTVec top
    let rn' = { args := args' } rn
    pure (if isNil topIds then rn' else insertBindings rn' (topIds ++ rn'.stmts))) fg.regions
  let rwFuel = S (length fg.nodes + length fg.nodes)
  -- Every demand is met before the first node goes out: meeting one can remove
  -- a node, also one that only a jump reads.
  forEachST fg.nodes $ \nd => case (nd.instr, nd.src) of
    (InstJump t, actuals) => whenJustST !(lookupST rgnTbl t) $ \rn =>
      forEachST (zip rn.args actuals) $ \(a, u) =>
        whenST !(testBitST c.demArgs a.argId) (ignore (ensureI64 rwFuel c u))
    _ => whenST (not (isIntroNode nd)) $
      whenST !(testBitST c.demNodes nd.nodeId) (rewriteSnNodeST rwFuel c nd)
  let rNonBig = resolveSubstST (S (length fg.nodes)) c.substOut
      rBig    = \u => map (fromMaybe u) (lookupST c.reboxOf u)
  outNodesRev <- foldListST (\acc, nd => case !(lookupST c.replaced nd.nodeId) of
    Just repl => map (\r => withNodeSrc repl r :: acc) (remapSrcM rNonBig repl.src)
    Nothing   => if !(testBitST c.removed nd.nodeId) then pure acc else case nd.instr of
      InstJump t => case !(lookupST c.rgnTbl t) of
        Nothing => pure (nd :: acc)
        Just rn => map (\r => withNodeSrc nd r :: acc)
          (remapWithArgsST (\a, u =>
            if a.argTy == TBig
              then if !(testBitST c.demArgs a.argId)
                     then lookupST c.i64Of u >>= rNonBig . fromMaybe u
                     else rBig u
              else rNonBig u) rn.args nd.src)
      _ => if isIntroNode nd
             then map (\r => withNodeSrc nd r :: acc) (remapSrcM rNonBig nd.src)
             else map (\r => withNodeSrc nd r :: acc)
                    (remapSrcM (\u => case !(lookupST c.defs u) of Just du => if defTy du == TBig then rBig u else rNonBig u; Nothing => rNonBig u) nd.src)) [] fg.nodes
  st <- readSTRef c.stats
  False <- pure (st == zeroSmallNatStats) | True => pure Nothing
  addedRaw <- toListSTVec c.added
  added <- mapListST (\nd => map (withNodeSrc nd) (remapSrcM rNonBig nd.src)) addedRaw
  outRgns <- mapListST (\rn => do
    withPre <- foldListST (\acc, sid => map (\pre => sid :: reverseOnto acc pre) (map (fromMaybe []) (lookupST c.prepend sid))) [] rn.stmts
    let rn1 = insertBindings rn (reverse withPre)
    kept <- foldListST (\acc, sid => map (\rm => if rm then acc else sid :: acc) (testBitST c.removed sid)) [] rn1.stmts
    pure (retainBindings rn1 (reverse kept))) newRgns
  let cand = MkFnGraph fg.fnId fg.fnName fg.retTy fg.root (reverse outNodesRev ++ added) outRgns
  pure $ case sameSignatureDec cand fg of Yes _ => Just (cand, st); No _ => Nothing

-- A function that also calls its own group outside tail position is split at
-- that call later, and a call inside a loop cannot be split.
demoteFnST : (suspends : Bool) -> List Bool -> FnGraph -> ST s (Maybe (FnGraph, SmallNatStats))
demoteFnST suspends facts fg = case !(if suspends then pure Nothing else promoteSelfBigLoopST facts fg) of
  Just (fgLoop, seeds) => case !(demoteFnCoreST fgLoop seeds) of
    Just (cand, st) =>
      if st.loopsDemoted > 0 then case sameSignatureDec cand fg of
        Yes _ => pure (Just (cand, st))
        No _  => demoteFnCoreST fg []
      else demoteFnCoreST fg []
    Nothing => demoteFnCoreST fg []
  Nothing => demoteFnCoreST fg []

export demoteSmallNats : (m : UIRModule) -> SmallNatOut m.fns
demoteSmallNats m = runST $ \s => do
  suspending <- newSTBitSet {s} m.nextFn
  forEachST (concat (suspendingGroups m)) (setBitST suspending)
  entries <- entryFactsST m
  statsRef <- newSTRef {s} zeroSmallNatStats
  let go : (rem : List FnGraph) -> ST s (ys : List FnGraph ** DeltaRow rem ys)
      go [] = pure ([] ** DeltaNil)
      go (f :: fs) = do
        res <- demoteFnST !(testBitST suspending f.fnId) !(lookupNatMapOr entries f.fnId []) f
        (ys ** tl) <- go fs
        case res of
          Nothing     => pure (f :: ys ** DeltaKeep tl)
          Just (g, st) => modifySTRef statsRef (addSnStats st) >> pure (g :: ys ** DeltaReplace tl)
  (outFns ** delta) <- go m.fns
  pure (MkSmallNatOut outFns delta !(readSTRef statsRef))

-- ---------------------------------------------------------------------------
-- 5. Sealed interprocedural scalar-argument splitter
-- ---------------------------------------------------------------------------

public export record ScalarSplitStats where { constructor MkScalarSplitStats; paramsSplit, callsRewritten : Nat }
public export Show ScalarSplitStats where show s = "ScalarSplit{params=" ++ show s.paramsSplit ++ ", calls=" ++ show s.callsRewritten ++ "}"

data ParamSplit = KeepParam | SplitParam Nat (List Ty)
export data SplitPlan : (0 source : UIRModule) -> Type where Chosen : Nat -> FnFacts (Maybe (Nat, List ParamSplit)) -> SplitPlan m

export
data SplitExecution : (0 before, after : UIRModule) -> Type where
  MkSplitExecution : {0 outFns : List FnGraph} -> (0 plan : SplitPlan before) -> (delta : DeltaRow before.fns outFns) ->
                     (dirtyFns : List FnId) -> (stats : ScalarSplitStats) ->
                     SplitExecution before (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)

public export data SplitEdit : (0 before : UIRModule) -> Type where SplitRows : (after : UIRModule) -> SplitExecution before after -> SplitEdit before
export 0 splitShape : {0 before, after : UIRModule} -> SplitExecution before after -> after = MkUIRModule before.roots before.nextFn before.sums before.closures after.fns
splitShape (MkSplitExecution _ _ _ _) = Refl
export splitDirtyFns : SplitExecution before after -> List FnId
splitDirtyFns (MkSplitExecution _ _ dirty _) = dirty
export splitStats : SplitExecution before after -> ScalarSplitStats
splitStats (MkSplitExecution _ _ _ stats) = stats

export checkSplit : (0 imports : RustRegistry) -> (before : UIRModule) -> LinkedProof PhPostArrays imports before ->
                    (after : UIRModule) -> SplitExecution before after -> Either VerifyError (LinkedProof PhPostArrays imports after)
checkSplit imports before linked (MkUIRModule _ _ _ _ outFns) (MkSplitExecution _ delta _ _) =
  checkSameSpaceDelta (UpgradeRefl PhPostArrays) imports before linked outFns delta

splitAtFn : SplitPlan m -> FnId -> Maybe (Nat, List ParamSplit)
splitAtFn (Chosen _ rows) = factAt rows

singleCtorTable : List (Nat, List (List Ty)) -> SM.SortedMap Nat (List Ty)
singleCtorTable = foldl (\acc, (sid, cs) => case cs of
  [fs] => if length fs >= 2 && all (\t => t /= TUnit && not (isStrictlyLinearTy t) && slotElementOk RetainSlot t) fs then SM.insert sid fs acc else acc
  _    => acc) SM.empty

planSplits : (m : UIRModule) -> OptNoteLog s -> ST s (Maybe (SplitPlan m))
planSplits m notes = do
  let singleMap = singleCtorTable m.sums
  if null singleMap then pure Nothing else do
    let arityOf = factsFrom Nothing m.nextFn (map (\fg => (fg.fnId, map (length . (.args)) (fastRootRegion fg))) m.fns)
    hits <- newSTIdTable m.nextFn (Just (the (SM.SortedMap Nat ()) SM.empty))
    blk <- newSTRef (the (SM.SortedMap Nat ()) SM.empty)
    let blockTy = \t => case t of { TSum sid => modifySTRef blk (SM.insert sid ()); _ => pure () }
    forEachST m.fns (\fg => do
      defs <- definitionTableST fg
      let close = writeIdTable hits fg.fnId Nothing
          blockSrcs = \xs => forEachST xs (\u => whenJustST !(lookupST defs u) (blockTy . defTy))
      whenST (exposedRoot m.roots fg) close
      forPromisedSumsST fg (\sid => modifySTRef blk (SM.insert sid ()) >> close)
      forEachST fg.nodes (\nd => case nd.instr of
        InstExtCall _ => blockTy nd.ty >> blockSrcs nd.src
        InstAlloc AllocCaf => blockTy nd.ty >> blockSrcs nd.src
        InstReset _ => blockSrcs nd.src; InstReuse sid _ _ => modifySTRef blk (SM.insert sid ())
        InstIsUnique => blockSrcs nd.src; InstHole _ => blockTy nd.ty >> blockSrcs nd.src
        InstCon sid _ (OpenFields _ _) => modifySTRef blk (SM.insert sid ())
        _ => whenJustST (directCall nd) (\ct =>
          if factAt arityOf ct.callee /= Just (length nd.src) then writeIdTable hits ct.callee Nothing
          else forEachST (indexFrom 0 nd.src) (\(idx, u) => do
            Just (Result arg) <- lookupST defs u | _ => pure ()
            InstCon sid 0 FreshCell <- pure arg.instr | _ => pure ()
            whenST (not (isStaticCell arg) && isJust (SM.lookup sid singleMap)) (modifyIdTable hits ct.callee (map (SM.insert idx ())))))))
    blocked <- readSTRef blk
    (pCount, planRows) <- foldListST (\acc@(tot, rows), fg => do
      Just (Just sites) <- readIdTable hits fg.fnId | _ => pure acc
      Just root <- pure (fastRootRegion fg) | Nothing => pure acc
      let projOk = projectedArgs fg root singleMap blocked sites
      (sp, cnt) <- foldListST (\(ps, c), (i, a) => case SM.lookup a.argId projOk of
        Nothing => pure (KeepParam :: ps, c)
        Just (sid, fs) => emitOptNoteST notes PassScalarSplit fg.fnName (SubjParam i) (OptApplied (AppScalarSplitLoop (length fs))) >> pure (SplitParam sid fs :: ps, S c)) ([], the Nat 0) (indexFrom 0 root.args)
      pure (if cnt == 0 then acc else (tot + cnt, (fg.fnId, Just (length root.args, reverse sp)) :: rows))) (the Nat 0, []) m.fns
    pure (if pCount == 0 then Nothing else Just (Chosen pCount (factsFrom Nothing m.nextFn planRows)))
  where
    projectedArgs : FnGraph -> RegionNode -> SM.SortedMap Nat (List Ty) -> SM.SortedMap Nat () -> SM.SortedMap Nat () -> SM.SortedMap UOpId (Nat, List Ty)
    projectedArgs fg root singleMap blocked sites =
      let seed = foldl (\m, (idx, a) => case a.argTy of
            TSum sid => case SM.lookup sid singleMap of
              Just fs => if a.argMode == Unique || isJust (SM.lookup sid blocked) || isNothing (SM.lookup idx sites) then m else SM.insert a.argId (idx, sid, fs) m
              Nothing => m
            _ => m) SM.empty (indexFrom 0 root.args)
      in if null seed then SM.empty else map (\(_, sid, fs) => (sid, fs)) (foldl step seed fg.nodes)
      where
        step : SM.SortedMap UOpId (Nat, Nat, List Ty) -> UOpNode -> SM.SortedMap UOpId (Nat, Nat, List Ty)
        step m nd = if null m then m else case (nd.instr, nd.src) of
          (InstField fsid 0 fi, [x]) => case SM.lookup x m of Just (_, sid, fs) => if fsid == sid && fi < length fs then m else SM.delete x m; Nothing => m
          (InstTag, [_]) => m
          _ => case directCall nd of
            Just ct => if ct.callee == fg.fnId && length nd.src == length root.args
                       then foldl (\acc, (i, u) => case SM.lookup u acc of Just (slotIdx, _, _) => if i == slotIdx then acc else SM.delete u acc; Nothing => acc) m (indexFrom 0 nd.src)
                       else foldl (flip SM.delete) m nd.src
            Nothing => foldl (flip SM.delete) m nd.src

export runSplitsST : (m : UIRModule) -> OptNoteLog s -> ST s (Maybe (SplitEdit m))
runSplitsST m notes = do
  Just plan@(Chosen pCount _) <- planSplits m notes | Nothing => pure Nothing
  calls <- newSTRef (the Nat 0)
  (rows ** (delta, dirty)) <- buildSplit plan calls m.fns (\ys, d, ds => (ys ** (d, ds)))
  pure (Just (SplitRows (MkUIRModule m.roots m.nextFn m.sums m.closures rows) (MkSplitExecution plan delta dirty (MkScalarSplitStats pCount !(readSTRef calls)))))
  where
    expandArgs : STRef s (Bound Definitions) -> STMap UOpId s (List UOpId) -> List BlockArg -> List ParamSplit -> ST s (List BlockArg)
    expandArgs nRef pMap (a :: as) (SplitParam _ fTys :: ps) = do
      cur <- readSTRef nRef
      let newAs = freshArgs cur (map (\t => (t, a.argMode)) fTys)
      writeSTRef nRef (spanning (.argId) cur newAs); insertST pMap a.argId (map argId newAs); map (newAs ++) (expandArgs nRef pMap as ps)
    expandArgs nRef pMap (a :: as) (KeepParam :: ps) = map (a ::) (expandArgs nRef pMap as ps)
    expandArgs _ _ as _ = pure as
    rewriteSplitFn : SplitPlan m -> STRef s Nat -> FnGraph -> ST s (Maybe FnGraph)
    rewriteSplitFn plan callsRef fg = do
      let myPlan = splitAtFn plan fg.fnId
          hasCall = any (\n => maybe False (isJust . splitAtFn plan . (.callee)) (directCall n)) fg.nodes
      if isNothing myPlan && not hasCall then pure Nothing else do
        let cap0 = definitionCapacity fg; rCap = regionCapacity fg; origRoot = fastRootRegion fg
        nextRef <- newSTRef cap0; nm <- loadNodeTblST fg.nodes; rm <- loadRgnTblST fg.regions; rVis <- newSTBitSet rCap
        paramMap <- newSTTable cap0; subst <- newSTTable cap0; repls <- newSTTable cap0; added <- newSTVec 16
        rootArgs' <- case (myPlan, origRoot) of
          (Just (arity, cuts), Just root) => if length root.args == arity then expandArgs nextRef paramMap root.args cuts else pure root.args
          (_, Just root) => pure root.args; (_, Nothing) => pure []
        whenJustST myPlan (\_ => forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
          (InstField _ 0 fi, [p]) => whenJustST !(lookupST paramMap p) (\fids => whenJustST (listNth fi fids) (\fid => insertST subst nd.nodeId fid >> insertST repls nd.nodeId (mkUnitTombstoneNode nd.nodeId nd.home, Nothing)))
          (InstTag, [p]) => whenST !(containsST paramMap p) (insertST repls nd.nodeId (knownTag nd 0, Nothing))
          _ => pure ()))
        let projLoop : RegionId -> Nat -> Nat -> List Ty -> UOpId -> ST s (List UOpId)
            projLoop _ _ _ [] _ = pure []
            projLoop h sid fi (t :: ts) u = do fid <- allotST nextRef; _ <- pushSTVec added (mkStmtNode fid t h [u] (InstField sid 0 fi) {result = Refl}).node; map (fid ::) (projLoop h sid (S fi) ts u)
            fields : RegionId -> Nat -> List Ty -> UOpId -> ST s (List UOpId, List UOpId)
            fields h sid tys u = case !(lookupST paramMap u) of
              Just xs => pure (xs, [])
              Nothing => do
                let project = map (\a => (a, a)) (projLoop h sid 0 tys u)
                Just (k, 0, xs) <- findKnownConST rCap rVis nm rm h u | _ => project
                if k == sid && length xs == length tys then pure (xs, []) else project
            expandCall : RegionId -> List ParamSplit -> List UOpId -> ST s (List UOpId, List UOpId)
            expandCall h (KeepParam :: ps) (u :: us) = map (\(rs, pr) => (u :: rs, pr)) (expandCall h ps us)
            expandCall h (SplitParam sid fTys :: ps) (u :: us) = do (xs, lds) <- fields h sid fTys u; (rs, pr) <- expandCall h ps us; pure (xs ++ rs, lds ++ pr)
            expandCall _ _ us = pure (us, [])
        forEachST fg.nodes (\nd => whenJustST (directCall nd) (\ct => whenJustST (splitAtFn plan ct.callee) (\(arity, cuts) =>
          whenST (length nd.src == arity) $ do (newSrc, pre) <- expandCall nd.home cuts nd.src; insertST repls nd.nodeId (retargetCall nd ct.callee newSrc, Just pre); modifySTRef callsRef S)))
        let remap = \nd => map (withNodeSrc nd) (remapSrcM (\u => lookupNatMapOr subst u u) nd.src)
        baseN <- mapListST (\nd => lookupST repls nd.nodeId >>= (remap . maybe nd fst)) fg.nodes
        extraN <- mapListST remap !(toListSTVec added)
        rgns' <- mapListST (\rn => do
          rn1 <- expandStmtsST (\u => case !(lookupST repls u) of Nothing => pure [u]; Just (_, pre) => pure (maybe [] (++ [u]) pre)) rn
          let termPre = fromMaybe (the (List UOpId) []) (!(lookupST repls rn.term) >>= Builtin.snd)
              rn2 = if null termPre then rn1 else { stmts $= (++ termPre) } rn1
          pure (if rn2.rgnId == fg.root then { args := rootArgs' } rn2 else rn2)) fg.regions
        pure (Just (compactInline ({ nodes := baseN ++ extraN, regions := rgns' } fg)))
    buildSplit : SplitPlan m -> STRef s Nat -> (fs : List FnGraph) ->
                 ((ys : List FnGraph) -> DeltaRow fs ys -> List FnId ->
                  (rows : List FnGraph ** (DeltaRow m.fns rows, List FnId))) ->
                 ST s (rows : List FnGraph ** (DeltaRow m.fns rows, List FnId))
    buildSplit _ _ [] resume = pure (resume [] DeltaNil [])
    buildSplit plan callsRef (fg :: rest) resume = do
      mEdited <- rewriteSplitFn plan callsRef fg
      case mEdited of
        Nothing => buildSplit plan callsRef rest (\ys, d, dirty => resume (fg :: ys) (DeltaKeep d) dirty)
        Just g  => buildSplit plan callsRef rest (\ys, d, dirty => resume (g :: ys) (DeltaReplace d) (fg.fnId :: dirty))
