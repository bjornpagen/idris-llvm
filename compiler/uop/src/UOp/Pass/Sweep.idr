-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep

import Concurrent.Parallel
import Control.WellFounded
import Data.Bits
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.Vect
import Decidable.Equality
import Front
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.Body
import UOp.Pass.Carrier
import UOp.Pass.Inline
import UOp.Pass.Tail
import UOp.Pass.Counted
import UOp.Pass.Perceus
import UOp.Pass.Rewrite
import UOp.Pass.Defunc
import UOp.Pass.Suspension
import UOp.Pass.StrWriter
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCycles
import UOp.Pass.FrameCredits
import UOp.Pass.SoAUnbox
import UOp.Pass.Transition
import UOp.Pass.DefuncTypes
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Proofs.Eval
import UOp.Proofs.Pass.Sweep
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%hide UOp.Arena.before
%hide UOp.Eval.place
%hide UOp.Eval.plain
%hide Data.List1.length
%hide Data.Vect.length
%default total

-- ---------------------------------------------------------------------------
-- 1. Non-lossy formal-aware occurrence & introduction algebra (HQ 07:02 UTC)
-- ---------------------------------------------------------------------------

public export
data EraseReason
  = EraseDeadPure
  | EraseProjectedCon
  | EraseFoldedProj
  | EraseDroppedFormal
  | EraseLoweredOp

public export
Eq EraseReason where
  EraseDeadPure == EraseDeadPure = True
  EraseProjectedCon == EraseProjectedCon = True
  EraseFoldedProj == EraseFoldedProj = True
  EraseDroppedFormal == EraseDroppedFormal = True
  EraseLoweredOp == EraseLoweredOp = True
  _ == _ = False

public export
data IntroReason = IntroWorker | IntroRewrite | IntroPhysical

public export
Eq IntroReason where
  IntroWorker == IntroWorker = True
  IntroRewrite == IntroRewrite = True
  IntroPhysical == IntroPhysical = True
  _ == _ = False

public export
data DefIn : (0 fg : FnGraph) -> (0 u : UOpId) -> Type where
  InFormal : (0 r : RegionNode) -> (0 rIn : Elem r fg.regions) ->
             (0 a : BlockArg) -> (0 aIn : Elem a r.args) -> (0 eq : a.argId = u) -> DefIn fg u
  InNode   : (0 nd : UOpNode) -> (0 nIn : Elem nd fg.nodes) -> (0 eq : nd.nodeId = u) -> DefIn fg u

public export
0 nodeInDefGo : (0 fn : FnId) -> (0 nm : String) -> (0 rt : Ty) -> (0 root : RegionId) ->
                (0 rs : List RegionNode) -> (0 u : UOpId) ->
                (0 xs : List UOpNode) -> Elem u (map (.nodeId) xs) ->
                DefIn (MkFnGraph fn nm rt root xs rs) u
nodeInDefGo _ _ _ _ _ _ [] el = absurd el
nodeInDefGo _ _ _ _ _ _ (nd :: _) Here = InNode nd Here Refl
nodeInDefGo fn nm rt root rs u (_ :: rest) (There p) =
  case nodeInDefGo fn nm rt root rs u rest p of
    InNode nd' nIn eq => InNode nd' (There nIn) eq
    InFormal r rIn a aIn eq => InFormal r rIn a aIn eq

public export
0 nodeInDef : {0 fg : FnGraph} -> {0 u : UOpId} -> Elem u (map (.nodeId) fg.nodes) -> DefIn fg u
nodeInDef {fg = MkFnGraph fn nm rt root ns rs} el = nodeInDefGo fn nm rt root rs u ns el

public export
record DefSite (0 fg : FnGraph) where
  constructor MkDefSite
  id : UOpId
  0 evidence : DefIn fg id

public export
data SiteOutcome : (0 after : FnGraph) -> Type where
  Survives : DefSite after -> SiteOutcome after
  Erased   : EraseReason -> SiteOutcome after

public export
0 FateOut : FnGraph -> Type
FateOut after = List1 (SiteOutcome after)

public export
data Endpoint
  = KeptNode UOpId
  | KeptFormal RegionId UOpId
  | Lost EraseReason

public export
Eq Endpoint where
  KeptNode a == KeptNode b = a == b
  KeptFormal r1 a == KeptFormal r2 b = r1 == r2 && a == b
  Lost e1 == Lost e2 = e1 == e2
  _ == _ = False

public export
0 siteEndpoint : SiteOutcome after -> Endpoint
siteEndpoint (Erased r) = Lost r
siteEndpoint (Survives (MkDefSite u (InNode _ _ _))) = KeptNode u
siteEndpoint (Survives (MkDefSite u (InFormal r _ _ _ _))) = KeptFormal r.rgnId u

public export
concatL1Go : List1 a -> List (List1 a) -> List1 a
concatL1Go xs [] = xs
concatL1Go (x ::: xs) (y :: ys) =
  let zs = concatL1Go y ys
  in x ::: (xs ++ forget zs)

public export
concatL1 : List1 (List1 a) -> List1 a
concatL1 (x ::: xs) = concatL1Go x xs

public export
concatMapL1 : (a -> List1 b) -> List1 a -> List1 b
concatMapL1 f xs = concatL1 (map f xs)

-- Compact typed occurrence chain with private constructors: no raw list forgery,
-- no dangling intermediates, both old (formals + nodes) and introduced sites
-- tracked non-lossily to endpoints.
export
data Group : (0 before, after : FnGraph) -> Type where
  GId    : (0 same : before = after) -> Group before after
  GStep  : (0 sameId : after.fnId = before.fnId) ->
           (0 sameName : after.fnName = before.fnName) ->
           (0 fate : (u : UOpId) -> DefIn before u -> FateOut after) ->
           (0 intros : List (DefSite after, IntroReason)) ->
           Group before after
  GChain : {0 mid : FnGraph} ->
           (0 first : Group before mid) ->
           (0 second : Group mid after) ->
           Group before after

export
0 composeGroup : {0 a, b, c : FnGraph} -> (0 _ : Group a b) -> (0 _ : Group b c) -> Group a c
composeGroup = GChain

mutual
  public export
  0 resolveFate : Group before after -> (u : UOpId) -> DefIn before u -> FateOut after
  resolveFate (GId Refl) u el = singleton (Survives (MkDefSite u el))
  resolveFate (GStep _ _ fate _) u el = fate u el
  resolveFate (GChain g1 g2) u el = stepFate g2 (resolveFate g1 u el)

  public export
  0 stepOneFate : Group mid after -> SiteOutcome mid -> FateOut after
  stepOneFate _ (Erased r) = singleton (Erased r)
  stepOneFate g2 (Survives (MkDefSite w el)) = resolveFate g2 w el

  public export
  0 stepFate : Group mid after -> FateOut mid -> FateOut after
  stepFate g2 outs = concatMapL1 (stepOneFate g2) outs

public export
0 resolveIntros : Group before after -> List (FateOut after, IntroReason)
resolveIntros (GId _) = []
resolveIntros (GStep _ _ _ is) = map (\(s, why) => (singleton (Survives s), why)) is
resolveIntros (GChain g1 g2) = map (mapFst (stepFate g2)) (resolveIntros g1) ++ resolveIntros g2

public export
0 resolveEndpoints : Group before after -> (u : UOpId) -> DefIn before u -> List1 Endpoint
resolveEndpoints g u el = map siteEndpoint (resolveFate g u el)

public export
0 resolveIntroEndpoints : Group before after -> List (List1 Endpoint, IntroReason)
resolveIntroEndpoints g = map (mapFst (map siteEndpoint)) (resolveIntros g)

public export
0 headFate : {0 x, u, v, t : UOpId} -> {0 r : RegionId} -> {0 args : List BlockArg} ->
             {0 con, field, ret : UOpNode} ->
             (w : UOpId) ->
             DefIn (MkFnGraph fn fnm TBool r [con, field, ret] [MkRegionNode r Nothing RgnFnBody args [] [u, v] t]) w ->
             FateOut (MkFnGraph fn fnm TBool r [(mkTermNode t r [x] InstReturn).node] [MkRegionNode r Nothing RgnFnBody args [] [] t])
headFate w (InFormal _ Here a aIn eq) =
  singleton (Survives (MkDefSite w (InFormal _ Here a aIn eq)))
headFate _ (InNode _ Here _) = singleton (Erased EraseProjectedCon)
headFate _ (InNode _ (There Here) _) = singleton (Erased EraseFoldedProj)
headFate _ (InNode _ (There (There Here)) _) =
  singleton (Survives (MkDefSite t (InNode (mkTermNode t r [x] InstReturn).node Here Refl)))

-- Erased sanity theorem: a 2-step chain 7 -> 9 -> 11 resolves directly to 11 with no dangling 9.
0 chainNoDangling : {0 f1, f2, f3 : FnGraph} -> {0 u7, u9, u11 : UOpId} ->
  (0 i12 : f2.fnId = f1.fnId) -> (0 n12 : f2.fnName = f1.fnName) ->
  (0 i23 : f3.fnId = f2.fnId) -> (0 n23 : f3.fnName = f2.fnName) ->
  (0 e7 : DefIn f1 u7) -> (0 e9 : DefIn f2 u9) -> (0 e11 : DefIn f3 u11) ->
  resolveEndpoints
    (GChain (GStep i12 n12 (\_, _ => singleton (Survives (MkDefSite u9 e9))) [])
            (GStep i23 n23 (\_, _ => singleton (Survives (MkDefSite u11 e11))) []))
    u7 e7 =
    singleton (siteEndpoint (Survives (MkDefSite u11 e11)))
chainNoDangling _ _ _ _ _ _ _ = Refl

-- ---------------------------------------------------------------------------
-- 2. Balanced AVL NatMap
-- ---------------------------------------------------------------------------

public export
data NatMap : Type -> Type where
  NLeaf : NatMap a
  NBin  : (height : Nat) -> (key : Nat) -> (val : a) ->
          (left : NatMap a) -> (right : NatMap a) -> NatMap a

public export
nmHeight : NatMap a -> Nat
nmHeight NLeaf = 0
nmHeight (NBin h _ _ _ _) = h

public export
nmNode : Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmNode k v l r = NBin (S (max (nmHeight l) (nmHeight r))) k v l r

public export
nmBalLR : Nat -> a -> NatMap a -> NatMap a -> Nat -> a -> NatMap a -> NatMap a
nmBalLR lk lv ll (NBin _ lrk lrv lrl lrr) k v r =
  nmNode lrk lrv (nmNode lk lv ll lrl) (nmNode k v lrr r)
nmBalLR lk lv ll NLeaf k v r =
  nmNode k v (NBin (S (max (nmHeight ll) 0)) lk lv ll NLeaf) r

public export
nmBalLeft : Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmBalLeft k v NLeaf r = nmNode k v NLeaf r
nmBalLeft k v (NBin _ lk lv ll lr) r =
  if nmHeight ll >= nmHeight lr
    then nmNode lk lv ll (nmNode k v lr r)
    else nmBalLR lk lv ll lr k v r

public export
nmBalRL : Nat -> a -> NatMap a -> Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmBalRL k v l rk rv (NBin _ rlk rlv rll rlr) rr =
  nmNode rlk rlv (nmNode k v l rll) (nmNode rk rv rlr rr)
nmBalRL k v l rk rv NLeaf rr =
  nmNode k v l (NBin (S (max 0 (nmHeight rr))) rk rv NLeaf rr)

public export
nmBalRight : Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmBalRight k v l NLeaf = nmNode k v l NLeaf
nmBalRight k v l (NBin _ rk rv rl rr) =
  if nmHeight rr >= nmHeight rl
    then nmNode rk rv (nmNode k v l rl) rr
    else nmBalRL k v l rk rv rl rr

public export
nmBalance : Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmBalance k v l r =
  if nmHeight l > S (nmHeight r) then nmBalLeft k v l r
  else if nmHeight r > S (nmHeight l) then nmBalRight k v l r
  else nmNode k v l r

public export
nmLookup : Nat -> NatMap a -> Maybe a
nmLookup _ NLeaf = Nothing
nmLookup q (NBin _ k v l r) =
  case compare q k of
    LT => nmLookup q l
    EQ => Just v
    GT => nmLookup q r

public export
nmInsert : Nat -> a -> NatMap a -> NatMap a
nmInsert k v NLeaf = NBin 1 k v NLeaf NLeaf
nmInsert k v (NBin _ k' v' l r) =
  case compare k k' of
    LT => nmBalance k' v' (nmInsert k v l) r
    EQ => nmNode k v l r
    GT => nmBalance k' v' l (nmInsert k v r)

public export
nmModify : Nat -> (Maybe a -> a) -> NatMap a -> NatMap a
nmModify k f tbl = nmInsert k (f (nmLookup k tbl)) tbl

public export
nmToList : NatMap a -> List (Nat, a)
nmToList NLeaf = []
nmToList (NBin _ k v l r) = nmToList l ++ ((k, v) :: nmToList r)

0 elemAppendLeft : Elem x xs -> Elem x (xs ++ ys)
elemAppendLeft Here = Here
elemAppendLeft (There p) = There (elemAppendLeft p)

0 elemAppendRight : (xs : List a) -> Elem x ys -> Elem x (xs ++ ys)
elemAppendRight [] p = p
elemAppendRight (_ :: xs) p = There (elemAppendRight xs p)

0 compareEqRefl : (q, k : Nat) -> compare q k = EQ -> q = k
compareEqRefl Z Z _ = Refl
compareEqRefl (S q) (S k) eq = cong S (compareEqRefl q k eq)
compareEqRefl Z (S _) eq = case eq of {}
compareEqRefl (S _) Z eq = case eq of {}

0 nmLookupInToList : (q : Nat) -> (v : a) -> (m : NatMap a) ->
                     nmLookup q m = Just v -> Elem (q, v) (nmToList m)
nmLookupInToList _ _ NLeaf eq = absurd eq
nmLookupInToList q v (NBin _ k v' l r) eq with (compare q k) proof cmp
  _ | LT = elemAppendLeft (nmLookupInToList q v l eq)
  _ | EQ =
    let qk = compareEqRefl q k cmp
        vv = injective eq
    in rewrite qk in rewrite vv in elemAppendRight (nmToList l) Here
  _ | GT = elemAppendRight (nmToList l) (There (nmLookupInToList q v r eq))

0 allElemGet : All p xs -> Elem x xs -> p x
allElemGet (px :: _) Here = px
allElemGet (_ :: pxs) (There el) = allElemGet pxs el

0 allElemSelf : (xs : List a) -> All (\x => Elem x xs) xs
allElemSelf [] = []
allElemSelf (x :: xs) = Here :: shiftAll (allElemSelf xs)
  where
    0 shiftAll : All (\y => Elem y ys) zs -> All (\y => Elem y (x :: ys)) zs
    shiftAll [] = []
    shiftAll (p :: ps) = There p :: shiftAll ps

checkAll0 : ((x : a) -> Maybe (Subset () (\_ => p x))) -> (xs : List a) -> Maybe (Subset () (\_ => All p xs))
checkAll0 _ [] = Just (Element () [])
checkAll0 f (x :: xs) = do
  Element () px <- f x
  Element () ps <- checkAll0 f xs
  pure (Element () (px :: ps))

-- ---------------------------------------------------------------------------
-- 3. Single unified pull classifier (replaces Sweep.ResidualJustified & ArraysFuse.pullST)
-- ---------------------------------------------------------------------------

public export
isRepeatingRegion : RegionKind -> Bool
isRepeatingRegion RgnRangeBody  = True
isRepeatingRegion RgnReduceBody = True
isRepeatingRegion RgnArrayBody  = True
isRepeatingRegion _             = False

public export
isArrayMutation : UOpNode -> Bool
isArrayMutation nd = nd.op == OpExchange || nd.op == OpArrayUpdate

0 notBuildOp : {0 o : Op} -> (o == OpArrayBuild) = False -> o = OpArrayBuild -> Void
notBuildOp eq Refl = absurd eq

public export
data PullLookupError
  = ErrMissingBuildBody UOpId RegionId
  | ErrMissingBuildTerm UOpId RegionId UOpId
  | ErrPullSubstUnresolved UOpId
  | ErrPullRemapFailed UOpId
  | ErrPullNoDecrease Nat Nat
  | ErrPullSignatureChanged FnId
  | ErrPullTableInvalid String

public export
Eq PullLookupError where
  ErrMissingBuildBody a r1 == ErrMissingBuildBody b r2 = a == b && r1 == r2
  ErrMissingBuildTerm a r1 t1 == ErrMissingBuildTerm b r2 t2 = a == b && r1 == r2 && t1 == t2
  ErrPullSubstUnresolved a == ErrPullSubstUnresolved b = a == b
  ErrPullRemapFailed a == ErrPullRemapFailed b = a == b
  ErrPullNoDecrease a1 b1 == ErrPullNoDecrease a2 b2 = a1 == a2 && b1 == b2
  ErrPullSignatureChanged a == ErrPullSignatureChanged b = a == b
  ErrPullTableInvalid a == ErrPullTableInvalid b = a == b
  _ == _ = False

public export
Show PullLookupError where
  show (ErrMissingBuildBody p r) = "missing build body region " ++ show r ++ " for producer " ++ show p
  show (ErrMissingBuildTerm p r t) = "missing terminator " ++ show t ++ " in body region " ++ show r ++ " for producer " ++ show p
  show (ErrPullSubstUnresolved u) = "unresolved substitution for " ++ show u
  show (ErrPullRemapFailed u) = "failed to remap operand for " ++ show u
  show (ErrPullNoDecrease after before) = "pull fusion did not reduce live builds: " ++ show after ++ " >= " ++ show before
  show (ErrPullSignatureChanged fn) = "pull fusion altered signature of function " ++ show fn
  show (ErrPullTableInvalid msg) = "invalid pull edit table: " ++ msg

public export
data ArrayResidualReason
  = ResidualMultiUse Nat
  | ResidualNoIndexConsumer
  | ResidualRepeatingOrUnrelatedHome
  | ResidualNonEmptyBody
  | ResidualNonReturnTerm
  | ResidualManagedNonImmortal
  | ResidualExtentUnproven
  | ResidualAxisUnbound

public export
Eq ArrayResidualReason where
  ResidualMultiUse a == ResidualMultiUse b = a == b
  ResidualNoIndexConsumer == ResidualNoIndexConsumer = True
  ResidualRepeatingOrUnrelatedHome == ResidualRepeatingOrUnrelatedHome = True
  ResidualNonEmptyBody == ResidualNonEmptyBody = True
  ResidualNonReturnTerm == ResidualNonReturnTerm = True
  ResidualManagedNonImmortal == ResidualManagedNonImmortal = True
  ResidualExtentUnproven == ResidualExtentUnproven = True
  ResidualAxisUnbound == ResidualAxisUnbound = True
  _ == _ = False

public export
record PullCandidate where
  constructor MkPullCandidate
  access   : UOpNode
  producer : UOpNode
  body     : RegionNode
  term     : UOpNode
  retVal   : UOpId
  bindings : List (UOpId, UOpId)

public export
data PullDecision : (0 prod : UOpNode) -> Type where
  CanFusePull   : (cand : PullCandidate) -> (0 sameProd : cand.producer = prod) -> PullDecision prod
  MustKeepPull  : ArrayResidualReason -> PullDecision prod
  PullMalformed : PullLookupError -> PullDecision prod

public export
record PurePullIndex where
  constructor MkPurePullIndex
  nodeMap  : NatMap UOpNode
  rgnMap   : NatMap RegionNode
  useMap   : NatMap Nat
  idxMap   : NatMap UOpNode
  boundMap : NatMap UOpId
  rgnCount : Nat

public export
bindParamsPure : NatMap RegionNode -> RegionId -> List UOpId -> NatMap UOpId -> NatMap UOpId
bindParamsPure rgnMap rid exts bm = case nmLookup rid.ordinal rgnMap of
  Nothing   => bm
  Just body => foldl (\acc, (iv, ext) => nmInsert iv.ordinal ext acc) bm (zip body.params exts)

public export
recordDomainPure : NatMap RegionNode -> NatMap UOpId -> UOpNode -> NatMap UOpId
recordDomainPure rgnMap bm nd = case (nd.instr, nd.src) of
  (InstRange _ body, [ext])       => bindParamsPure rgnMap body [ext] bm
  (InstReduce _ _ body, [ext, _]) => bindParamsPure rgnMap body [ext] bm
  (InstArrayBuild _ body, exts)   => bindParamsPure rgnMap body exts bm
  (InstGuard g _ _, xs) => case guardCondition g xs of
    Just (Guarded _ (SignedIndexBelow ext) _) => nmInsert nd.nodeId.ordinal ext bm
    _ => bm
  _ => bm

public export
addPullIndexNode : NatMap RegionNode ->
                   (NatMap UOpNode, NatMap Nat, NatMap UOpNode, NatMap UOpId) ->
                   UOpNode ->
                   (NatMap UOpNode, NatMap Nat, NatMap UOpNode, NatMap UOpId)
addPullIndexNode rm (nm, um, im, bm) nd =
  let nm' = nmInsert nd.nodeId.ordinal nd nm
      um' = foldl (\tbl, u => nmModify u.ordinal (maybe 1 S) tbl) um nd.src
      im' = case (nd.op, nd.src) of
              (OpArrayIndex, prodId :: _) => nmInsert prodId.ordinal nd im
              _ => im
      bm' = recordDomainPure rm bm nd
  in (nm', um', im', bm')

public export
buildPullIndex : FnGraph -> PurePullIndex
buildPullIndex fg =
  let rm = foldl (\tbl, r => nmInsert r.rgnId.ordinal r tbl) NLeaf fg.regions
      (nm, um, im, bm) = foldl (addPullIndexNode rm) (NLeaf, NLeaf, NLeaf, NLeaf) fg.nodes
  in MkPurePullIndex nm rm um im bm (length fg.regions)

public export
sameOrOuterNonRepeatingFrom : NatMap RegionNode -> Nat -> RegionId -> RegionId -> Bool
sameOrOuterNonRepeatingFrom _ Z _ _ = False
sameOrOuterNonRepeatingFrom rm (S k) cur anc =
  if cur == anc then True
  else case nmLookup cur.ordinal rm of
         Nothing => False
         Just rn =>
           if isRepeatingRegion rn.kind then False
           else case rn.parent of
                  Nothing => False
                  Just p  => sameOrOuterNonRepeatingFrom rm k p anc

pullLiteral : PurePullIndex -> UOpId -> Maybe Integer
pullLiteral idx u = nmLookup u.ordinal idx.nodeMap >>= extentLiteralVal

pullUpper : PurePullIndex -> UOpId -> Maybe Integer
pullUpper idx u = case nmLookup u.ordinal idx.boundMap of
  Just len => map (subtract 1) (pullLiteral idx len)
  Nothing  => case nmLookup u.ordinal idx.nodeMap of
    Nothing => Nothing
    Just nd => case nd.instr of
      InstGuard g _ _ => case guardCondition g nd.src of
        Just (Guarded _ (SignedSliceWithin _ len) _) => pullLiteral idx len
        _ => Nothing
      _ => extentLiteralVal nd

pullBinding : PurePullIndex -> UOpId -> UOpId -> UOpId -> Maybe (UOpId, UOpId)
pullBinding idx p i e =
  let bound = nmLookup i.ordinal idx.boundMap
  in if bound == Just e then Just (p, i)
     else do
       k <- pullLiteral idx e
       let ok = case bound of
                  Just len => maybe False (<= k) (pullUpper idx len)
                  Nothing  => maybe False (\v => 0 <= v && v < k) (pullLiteral idx i)
       if ok then Just (p, i) else Nothing

pullBindAxes : PurePullIndex -> Nat -> List UOpId -> List UOpId -> List UOpId -> Maybe (List (UOpId, UOpId))
pullBindAxes _   Z      []        []        []        = Just []
pullBindAxes idx (S rk) (p :: ps) (i :: is) (e :: es) = do
  pair <- pullBinding idx p i e
  map (pair ::) (pullBindAxes idx rk ps is es)
pullBindAxes _   _      _         _         _         = Nothing

public export
classifyPullFrom : PurePullIndex -> (prod : UOpNode) -> PullDecision prod
classifyPullFrom idx prod =
  let InstArrayBuild rank rid = prod.instr | _ => MustKeepPull ResidualNoIndexConsumer
      uCnt = fromMaybe 0 (nmLookup prod.nodeId.ordinal idx.useMap)
  in if uCnt /= 1 then MustKeepPull (ResidualMultiUse uCnt)
     else case nmLookup prod.nodeId.ordinal idx.idxMap of
       Nothing => MustKeepPull ResidualNoIndexConsumer
       Just c  => case (c.op, c.src) of
         (OpArrayIndex, p :: args) =>
           if p /= prod.nodeId then MustKeepPull ResidualNoIndexConsumer
           else if not (sameOrOuterNonRepeatingFrom idx.rgnMap idx.rgnCount c.home prod.home)
             then MustKeepPull ResidualRepeatingOrUnrelatedHome
           else case nmLookup rid.ordinal idx.rgnMap of
             Nothing   => PullMalformed (ErrMissingBuildBody prod.nodeId rid)
             Just body => case (body.stmts, body.decls) of
               ([], []) => case nmLookup body.term.ordinal idx.nodeMap of
                 Nothing   => PullMalformed (ErrMissingBuildTerm prod.nodeId rid body.term)
                 Just term => case (term.instr, term.src) of
                   (InstReturn, [v]) =>
                     let immOk = if isManagedTy c.ty
                                   then maybe False isImmortalVal (nmLookup v.ordinal idx.nodeMap)
                                   else True
                     in if not immOk then MustKeepPull ResidualManagedNonImmortal
                        else if not (fitsExtents (pullUpper idx) (denseArrayLimit rank (tySize c.ty)) prod.src)
                          then MustKeepPull ResidualExtentUnproven
                        else case pullBindAxes idx rank body.params args prod.src of
                          Nothing       => MustKeepPull ResidualAxisUnbound
                          Just bindings => CanFusePull (MkPullCandidate c prod body term v bindings) Refl
                   _ => MustKeepPull ResidualNonReturnTerm
               _ => MustKeepPull ResidualNonEmptyBody
         _ => MustKeepPull ResidualNoIndexConsumer

public export
classifyPull : FnGraph -> (prod : UOpNode) -> PullDecision prod
classifyPull fg = classifyPullFrom (buildPullIndex fg)

public export
countBuilds : FnGraph -> Nat
countBuilds fg = count (\nd => nd.op == OpArrayBuild) fg.nodes

public export
0 FnArrayComplete : FnGraph -> List UOpId -> Type
FnArrayComplete fg liveMuts =
  ( All (\nd => nd.op = OpArrayBuild -> (why : ArrayResidualReason ** classifyPull fg nd = MustKeepPull why)) fg.nodes
  , All (\nd => isArrayMutation nd = True -> Elem nd.nodeId liveMuts) fg.nodes )

public export
record ArrayPhaseComplete (0 mod : UIRModule) where
  constructor MkArrayPhaseComplete
  liveMutations : List (FnId, List UOpId)
  0 accounted   : All (\fg => (muts : List UOpId ** (Elem (fg.fnId, muts) liveMutations, FnArrayComplete fg muts))) mod.fns

-- ---------------------------------------------------------------------------
-- 4. Multi-rank PullCandidateLaw (dense soundness proofs live in UOp.Proofs.Pass.Sweep)

public export
candRank : PullCandidate -> Nat
candRank c = case c.producer.instr of
  InstArrayBuild rk _ => rk
  _ => 0

public export
0 PullCandidateLaw : PullCandidate -> Type
PullCandidateLaw c =
  {0 e : Ty} ->
  (extents, coords : Vect (candRank c) Nat) -> (0 inB : AllLT coords extents) ->
  (body : Vect (candRank c) Nat -> Value e) -> (a : Addr (Arrays e)) -> (h1 : Heap) ->
  (0 stored : stateAt a h1 = Right (Live 0 (Slots (map SlotVal (buildRowMajor extents body))))) ->
  (idx : Integer) -> (0 nonNeg : (idx < 0) = False) -> (0 idxMatch : cast idx = flatOffset extents coords) ->
  (0 slotAgree : slotOf idx (map SlotVal (buildRowMajor extents body)) =
                 listGetAt (flatOffset extents coords) (map SlotVal (buildRowMajor extents body))) ->
  map Builtin.fst (heldSlot a idx h1) = Right (body coords)

public export
0 pullCandidateSound : (c : PullCandidate) -> PullCandidateLaw c
pullCandidateSound c = pullDenseSound {rank = candRank c}

-- ---------------------------------------------------------------------------
-- 5a. HQ 07:19 UTC: PullEditTable, pullApplyGraph, ValidPullTable, pullExactFate
-- ---------------------------------------------------------------------------

public export
record PullEditTable where
  constructor MkPullEditTable
  substMap : NatMap UOpId
  moveMap  : NatMap RegionId
  remNodes : NatMap ()
  remRgns  : NatMap ()

public export
pullResolve : PullEditTable -> UOpId -> UOpId
pullResolve tbl u = fromMaybe u (nmLookup u.ordinal tbl.substMap)

public export
pullMove : PullEditTable -> RegionId -> RegionId
pullMove tbl r = fromMaybe r (nmLookup r.ordinal tbl.moveMap)

public export
isRemNode : PullEditTable -> UOpId -> Bool
isRemNode tbl u = isJust (nmLookup u.ordinal tbl.remNodes)

public export
isRemRgn : PullEditTable -> RegionId -> Bool
isRemRgn tbl r = isJust (nmLookup r.ordinal tbl.remRgns)

remapSrcPure : PullEditTable -> (xs : List UOpId) -> Remap xs
remapSrcPure _   []        = sameSrc []
remapSrcPure tbl (x :: xs) =
  let Remapped rxs same = remapSrcPure tbl xs
  in Remapped (pullResolve tbl x :: rxs) (cong S same)

pullRemapNode : PullEditTable -> UOpNode -> UOpNode
pullRemapNode tbl nd = relabelNode nd.nodeId (pullMove tbl nd.home) nd (remapSrcPure tbl nd.src)

pullRemapRegion : PullEditTable -> RegionNode -> RegionNode
pullRemapRegion tbl rn =
  let stmts' = filter (\u => not (isRemNode tbl u)) rn.stmts
  in MkRegionNode rn.rgnId rn.parent rn.kind rn.args (retainBindings rn stmts').decls stmts' rn.term

pullFilterMapNodes : PullEditTable -> List UOpNode -> List UOpNode
pullFilterMapNodes _   []          = []
pullFilterMapNodes tbl (nd :: rest) =
  if isRemNode tbl nd.nodeId
    then pullFilterMapNodes tbl rest
    else pullRemapNode tbl nd :: pullFilterMapNodes tbl rest

pullFilterMapRgns : PullEditTable -> List RegionNode -> List RegionNode
pullFilterMapRgns _   []          = []
pullFilterMapRgns tbl (rn :: rest) =
  if isRemRgn tbl rn.rgnId
    then pullFilterMapRgns tbl rest
    else pullRemapRegion tbl rn :: pullFilterMapRgns tbl rest

pullApplyGraph : PullEditTable -> FnGraph -> FnGraph
pullApplyGraph tbl (MkFnGraph fid fnm frt froot ns rs) =
  MkFnGraph fid fnm frt froot (pullFilterMapNodes tbl ns) (pullFilterMapRgns tbl rs)

0 pullApplySameName : (tbl : PullEditTable) -> (fg : FnGraph) ->
                      (pullApplyGraph tbl fg).fnName = fg.fnName
pullApplySameName _ (MkFnGraph _ _ _ _ _ _) = Refl

public export
candRetiredNodes : List PullCandidate -> List UOpId
candRetiredNodes [] = []
candRetiredNodes (c :: cs) = c.access.nodeId :: c.producer.nodeId :: c.body.term :: candRetiredNodes cs

public export
candRetiredRgns : List PullCandidate -> List RegionId
candRetiredRgns [] = []
candRetiredRgns (c :: cs) = c.body.rgnId :: candRetiredRgns cs

public export
countRemovedNodes : PullEditTable -> FnGraph -> Nat
countRemovedNodes tbl fg = count (\nd => isRemNode tbl nd.nodeId) fg.nodes

public export
0 BindPairOk : PullEditTable -> (UOpId, UOpId) -> Type
BindPairOk tbl (p, i) = (isRemNode tbl p = True, pullResolve tbl p = pullResolve tbl i)

public export
0 CandExact : PullEditTable -> PullCandidate -> Type
CandExact tbl c =
  ( isRemNode tbl c.access.nodeId = True
  , isRemNode tbl c.producer.nodeId = True
  , isRemNode tbl c.body.term = True
  , isRemRgn tbl c.body.rgnId = True
  , pullMove tbl c.body.rgnId = c.producer.home
  , All (BindPairOk tbl) c.bindings
  , pullResolve tbl c.access.nodeId = pullResolve tbl c.retVal )

public export
record ValidPullTable (0 before : FnGraph) (0 cands : List PullCandidate) (0 tbl : PullEditTable) where
  constructor MkValidPullTable
  0 noExtraNodeRem   : All (\nd => isRemNode tbl nd.nodeId = True -> Elem nd.nodeId (candRetiredNodes cands)) before.nodes
  0 noExtraRgnRem    : All (\rn => isRemRgn tbl rn.rgnId = True -> Elem rn.rgnId (candRetiredRgns cands)) before.regions
  0 keepSurvNodeId   : All (\nd => isRemNode tbl nd.nodeId = False -> nmLookup nd.nodeId.ordinal tbl.substMap = Nothing) before.nodes
  0 keepSurvFormalId : All (\rn => isRemRgn tbl rn.rgnId = False ->
                         All (\a => (isRemNode tbl a.argId = False, nmLookup a.argId.ordinal tbl.substMap = Nothing)) rn.args) before.regions
  0 keepSurvRgnHome  : All (\rn => isRemRgn tbl rn.rgnId = False -> nmLookup rn.rgnId.ordinal tbl.moveMap = Nothing) before.regions
  0 candsExact       : All (CandExact tbl) cands
  0 substTargetsDef  : All (\kv => DefIn (pullApplyGraph tbl before) (Builtin.snd kv)) (nmToList tbl.substMap)

0 elemFilterMapNode : (tbl : PullEditTable) -> (nd : UOpNode) -> (ns : List UOpNode) ->
                      Elem nd ns -> isRemNode tbl nd.nodeId = False ->
                      Elem (pullRemapNode tbl nd) (pullFilterMapNodes tbl ns)
elemFilterMapNode tbl nd (nd :: ns) Here keep with (isRemNode tbl nd.nodeId)
  _ | False = Here
  _ | True  = absurd keep
elemFilterMapNode tbl nd (n :: ns) (There el) keep with (isRemNode tbl n.nodeId)
  _ | False = There (elemFilterMapNode tbl nd ns el keep)
  _ | True  = elemFilterMapNode tbl nd ns el keep

0 elemFilterMapRgn : (tbl : PullEditTable) -> (rn : RegionNode) -> (rs : List RegionNode) ->
                     Elem rn rs -> isRemRgn tbl rn.rgnId = False ->
                     Elem (pullRemapRegion tbl rn) (pullFilterMapRgns tbl rs)
elemFilterMapRgn tbl rn (rn :: rs) Here keep with (isRemRgn tbl rn.rgnId)
  _ | False = Here
  _ | True  = absurd keep
elemFilterMapRgn tbl rn (r :: rs) (There el) keep with (isRemRgn tbl r.rgnId)
  _ | False = There (elemFilterMapRgn tbl rn rs el keep)
  _ | True  = elemFilterMapRgn tbl rn rs el keep

0 remapNodeKeepsId : (tbl : PullEditTable) -> (nd : UOpNode) -> (pullRemapNode tbl nd).nodeId = nd.nodeId
remapNodeKeepsId tbl nd with (remapSrcPure tbl nd.src)
  _ | Remapped _ _ = Refl

0 substTargetDef : {0 before : FnGraph} -> (0 tbl : PullEditTable) ->
                   (0 substOk : All (\kv => DefIn (pullApplyGraph tbl before) (Builtin.snd kv)) (nmToList tbl.substMap)) ->
                   (0 u, target : UOpId) -> (0 eq : nmLookup u.ordinal tbl.substMap = Just target) ->
                   DefIn (pullApplyGraph tbl before) target
substTargetDef tbl substOk u target eq = allElemGet substOk (nmLookupInToList u.ordinal target tbl.substMap eq)

public export
findDefInNode : (u : UOpId) -> (ns : List UOpNode) -> Maybe (nd : UOpNode ** (Elem nd ns, nd.nodeId = u))
findDefInNode _ [] = Nothing
findDefInNode u (nd :: rest) = case decEq nd.nodeId u of
  Yes eq => Just (nd ** (Here, eq))
  No _ => map (\(m ** (el, eq)) => (m ** (There el, eq))) (findDefInNode u rest)

public export
findDefInArg : (u : UOpId) -> (as : List BlockArg) -> Maybe (a : BlockArg ** (Elem a as, a.argId = u))
findDefInArg _ [] = Nothing
findDefInArg u (a :: rest) = case decEq a.argId u of
  Yes eq => Just (a ** (Here, eq))
  No _ => map (\(b ** (el, eq)) => (b ** (There el, eq))) (findDefInArg u rest)

public export
findDefInRgn : (u : UOpId) -> (rs : List RegionNode) ->
               Maybe (r : RegionNode ** a : BlockArg ** (Elem r rs, Elem a r.args, a.argId = u))
findDefInRgn _ [] = Nothing
findDefInRgn u (r :: rest) = case findDefInArg u r.args of
  Just (a ** (aIn, eq)) => Just (r ** a ** (Here, aIn, eq))
  Nothing => map (\(r' ** a ** (rIn, aIn, eq)) => (r' ** a ** (There rIn, aIn, eq))) (findDefInRgn u rest)

public export
findDefIn : (fg : FnGraph) -> (u : UOpId) -> Maybe (DefIn fg u)
findDefIn fg u = case findDefInNode u fg.nodes of
  Just (nd ** (el, eq)) => Just (InNode nd el eq)
  Nothing => map (\(r ** a ** (rIn, aIn, eq)) => InFormal r rIn a aIn eq) (findDefInRgn u fg.regions)

0 resolvedTargetFate : {0 before : FnGraph} -> (0 tbl : PullEditTable) ->
                      (0 substOk : All (\kv => DefIn (pullApplyGraph tbl before) (Builtin.snd kv)) (nmToList tbl.substMap)) ->
                      (0 u, target : UOpId) -> (0 eq : nmLookup u.ordinal tbl.substMap = Just target) ->
                      FateOut (pullApplyGraph tbl before)
resolvedTargetFate {before} tbl substOk u target eq =
  case findDefIn (pullApplyGraph tbl before) target of
    Just d  => singleton (Survives (MkDefSite target d))
    Nothing => singleton (Survives (MkDefSite target (substTargetDef tbl substOk u target eq)))

export
0 pullExactFate : (0 before : FnGraph) -> {0 cands : List PullCandidate} -> (0 tbl : PullEditTable) ->
                  (0 valid : ValidPullTable before cands tbl) ->
                  (u : UOpId) -> DefIn before u -> FateOut (pullApplyGraph tbl before)
pullExactFate (MkFnGraph fid fnm frt froot ns rs) tbl valid u (InNode nd nIn eq) with (isRemNode tbl nd.nodeId) proof rem
  _ | False =
        let 0 el' = elemFilterMapNode tbl nd ns nIn rem
            0 idEq = trans (remapNodeKeepsId tbl nd) eq
        in singleton (Survives (MkDefSite u (InNode (pullRemapNode tbl nd) el' idEq)))
  _ | True with (nmLookup u.ordinal tbl.substMap) proof sEq
    _ | Nothing = singleton (Erased EraseLoweredOp)
    _ | Just target = resolvedTargetFate {before = MkFnGraph fid fnm frt froot ns rs} tbl valid.substTargetsDef u target sEq
pullExactFate (MkFnGraph fid fnm frt froot ns rs) tbl valid u (InFormal r rIn a aIn eq) with (isRemRgn tbl r.rgnId) proof rem
  _ | False =
        let 0 rEl' = elemFilterMapRgn tbl r rs rIn rem
        in singleton (Survives (MkDefSite u (InFormal (pullRemapRegion tbl r) rEl' a aIn eq)))
  _ | True with (nmLookup u.ordinal tbl.substMap) proof sEq
    _ | Nothing = singleton (Erased EraseDroppedFormal)
    _ | Just target = resolvedTargetFate {before = MkFnGraph fid fnm frt froot ns rs} tbl valid.substTargetsDef u target sEq

-- ---------------------------------------------------------------------------
-- 5b. Pure CAF memoization wrap & tail-to-call specifications + checked issuer
-- ---------------------------------------------------------------------------

public export
cafWrapNewRoot : FnGraph -> RegionId
cafWrapNewRoot fg = fst (allot (regionCapacity fg))

public export
cafWrapMId : FnGraph -> UOpId
cafWrapMId fg = fst (allot (definitionCapacity fg))

public export
cafWrapFId : FnGraph -> UOpId
cafWrapFId fg = fst (allot (snd (allot (definitionCapacity fg))))

public export
cafWrapRId : FnGraph -> UOpId
cafWrapRId fg = fst (allot (snd (allot (snd (allot (definitionCapacity fg))))))

public export
cafWrapMNd : FnGraph -> UOpNode
cafWrapMNd fg = (mkStmtNode (cafWrapMId fg) (TMemo fg.retTy) (cafWrapNewRoot fg) [] (InstMemoDelay True fg.root)).node

public export
cafWrapFNd : FnGraph -> UOpNode
cafWrapFNd fg = (mkStmtNode (cafWrapFId fg) fg.retTy (cafWrapNewRoot fg) [cafWrapMId fg] (InstMemoForce (MkLoc "" 0 0)) {result = Refl}).node

public export
cafWrapRNd : FnGraph -> UOpNode
cafWrapRNd fg = (mkTermNode (cafWrapRId fg) (cafWrapNewRoot fg) [cafWrapFId fg] InstReturn).node

public export
cafWrapRgn : RegionId -> RegionId -> RegionNode -> RegionNode
cafWrapRgn oldRoot newRoot rn =
  if rn.rgnId == oldRoot then { parent := Just newRoot, kind := RgnMemo } rn else rn

0 cafWrapRgnArgs : (oldRoot, newRoot : RegionId) -> (rn : RegionNode) ->
                   (cafWrapRgn oldRoot newRoot rn).args = rn.args
cafWrapRgnArgs oldRoot newRoot (MkRegionNode rid par knd args ds ss trm) with (rid == oldRoot)
  _ | True  = Refl
  _ | False = Refl

public export
cafWrapGraph : FnGraph -> FnGraph
cafWrapGraph fg =
  let newRoot = cafWrapNewRoot fg
      mId = cafWrapMId fg
      fId = cafWrapFId fg
      rId = cafWrapRId fg
      rootRgn = MkRegionNode newRoot Nothing RgnFnBody [] [] [mId, fId] rId
      rgs' = map (cafWrapRgn fg.root newRoot) fg.regions ++ [rootRgn]
  in MkFnGraph fg.fnId fg.fnName fg.retTy newRoot (fg.nodes ++ [cafWrapMNd fg, cafWrapFNd fg, cafWrapRNd fg]) rgs'

0 cafWrapSameName : (fg : FnGraph) -> (cafWrapGraph fg).fnName = fg.fnName
cafWrapSameName _ = Refl

public export
0 cafWrapFate : (0 fg : FnGraph) -> (u : UOpId) -> DefIn fg u -> FateOut (cafWrapGraph fg)
cafWrapFate fg u (InNode nd nIn eq) =
  singleton (Survives (MkDefSite u (InNode nd (elemAppendLeft nIn) eq)))
cafWrapFate fg u (InFormal r rIn a aIn eq) =
  let 0 rIn' = elemAppendLeft (elemMap (cafWrapRgn fg.root (cafWrapNewRoot fg)) rIn)
      0 aIn' = replace {p = Elem a} (sym (cafWrapRgnArgs fg.root (cafWrapNewRoot fg) r)) aIn
  in singleton (Survives (MkDefSite u (InFormal (cafWrapRgn fg.root (cafWrapNewRoot fg) r) rIn' a aIn' eq)))

public export
0 cafWrapIntros : (0 fg : FnGraph) -> List (DefSite (cafWrapGraph fg), IntroReason)
cafWrapIntros fg =
  [ (MkDefSite (cafWrapMId fg) (InNode (cafWrapMNd fg) (elemAppendRight fg.nodes Here) Refl), IntroRewrite)
  , (MkDefSite (cafWrapFId fg) (InNode (cafWrapFNd fg) (elemAppendRight fg.nodes (There Here)) Refl), IntroRewrite)
  , (MkDefSite (cafWrapRId fg) (InNode (cafWrapRNd fg) (elemAppendRight fg.nodes (There (There Here))) Refl), IntroRewrite) ]

public export
record TailCallEdit where
  constructor MkTailCallEdit
  rgnId  : RegionId
  termId : UOpId
  callee : FnId
  callId : UOpId
  args   : List UOpId

public export
tailToCallNode : Ty -> NatMap TailCallEdit -> UOpNode -> UOpNode
tailToCallNode retTy byTerm nd = case nmLookup nd.nodeId.ordinal byTerm of
  Just e  => (mkTermNode nd.nodeId e.rgnId [e.callId] InstReturn).node
  Nothing => nd

0 tailToCallNodeId : (retTy : Ty) -> (byTerm : NatMap TailCallEdit) -> (nd : UOpNode) ->
                     (tailToCallNode retTy byTerm nd).nodeId = nd.nodeId
tailToCallNodeId _ byTerm nd with (nmLookup nd.nodeId.ordinal byTerm)
  _ | Just _  = Refl
  _ | Nothing = Refl

public export
tailToCallRgn : NatMap TailCallEdit -> RegionNode -> RegionNode
tailToCallRgn byRgn rn = case nmLookup rn.rgnId.ordinal byRgn of
  Just e  => { stmts := rn.stmts ++ [e.callId] } rn
  Nothing => rn

0 tailToCallRgnArgs : (byRgn : NatMap TailCallEdit) -> (rn : RegionNode) ->
                      (tailToCallRgn byRgn rn).args = rn.args
tailToCallRgnArgs byRgn (MkRegionNode rid par knd args ds ss trm) with (nmLookup rid.ordinal byRgn)
  _ | Just _  = Refl
  _ | Nothing = Refl

public export
tailToCallAddedNode : Ty -> TailCallEdit -> UOpNode
tailToCallAddedNode retTy e = (mkStmtNode e.callId retTy e.rgnId e.args (InstCall e.callee) {result = Refl}).node

public export
tailToCallAdded : Ty -> List TailCallEdit -> List UOpNode
tailToCallAdded retTy = map (tailToCallAddedNode retTy)

public export
tailToCallGraph : NatMap TailCallEdit -> NatMap TailCallEdit -> List TailCallEdit -> FnGraph -> FnGraph
tailToCallGraph byTerm byRgn edits fg =
  MkFnGraph fg.fnId fg.fnName fg.retTy fg.root
    (map (tailToCallNode fg.retTy byTerm) fg.nodes ++ tailToCallAdded fg.retTy edits)
    (map (tailToCallRgn byRgn) fg.regions)

0 tailToCallSameName : (byTerm, byRgn : NatMap TailCallEdit) -> (edits : List TailCallEdit) -> (fg : FnGraph) ->
                       (tailToCallGraph byTerm byRgn edits fg).fnName = fg.fnName
tailToCallSameName _ _ _ _ = Refl

export
0 tailToCallFate : (0 byTerm, byRgn : NatMap TailCallEdit) -> (0 edits : List TailCallEdit) -> (0 fg : FnGraph) ->
                   (u : UOpId) -> DefIn fg u -> FateOut (tailToCallGraph byTerm byRgn edits fg)
tailToCallFate byTerm byRgn edits fg u (InNode nd nIn eq) =
  let 0 el' = elemAppendLeft (elemMap (tailToCallNode fg.retTy byTerm) nIn)
      0 idEq = trans (tailToCallNodeId fg.retTy byTerm nd) eq
  in singleton (Survives (MkDefSite u (InNode (tailToCallNode fg.retTy byTerm nd) el' idEq)))
tailToCallFate byTerm byRgn edits fg u (InFormal r rIn a aIn eq) =
  let 0 rIn' = elemMap (tailToCallRgn byRgn) rIn
      0 aIn' = replace {p = Elem a} (sym (tailToCallRgnArgs byRgn r)) aIn
  in singleton (Survives (MkDefSite u (InFormal (tailToCallRgn byRgn r) rIn' a aIn' eq)))

0 tailToCallIntrosGo : (0 retTy : Ty) -> (0 base : List UOpNode) -> (0 es : List TailCallEdit) ->
                       (0 full : List UOpNode) ->
                       (0 sub : (nd : UOpNode) -> Elem nd (map (tailToCallAddedNode retTy) es) -> Elem nd full) ->
                       (0 fg : FnGraph) -> (0 eqN : fg.nodes = base ++ full) ->
                       List (DefSite fg, IntroReason)
tailToCallIntrosGo _ _ [] _ _ _ _ = []
tailToCallIntrosGo retTy base (e :: es) full sub fg eqN =
  let 0 el = replace {p = Elem (tailToCallAddedNode retTy e)} (sym eqN) (elemAppendRight base (sub (tailToCallAddedNode retTy e) Here))
  in (MkDefSite e.callId (InNode (tailToCallAddedNode retTy e) el Refl), IntroRewrite)
     :: tailToCallIntrosGo retTy base es full (\m, p => sub m (There p)) fg eqN

export
0 tailToCallIntros : (0 byTerm, byRgn : NatMap TailCallEdit) -> (0 edits : List TailCallEdit) -> (0 fg : FnGraph) ->
                     List (DefSite (tailToCallGraph byTerm byRgn edits fg), IntroReason)
tailToCallIntros byTerm byRgn edits fg =
  tailToCallIntrosGo fg.retTy (map (tailToCallNode fg.retTy byTerm) fg.nodes) edits
    (tailToCallAdded fg.retTy edits) (\_, p => p) (tailToCallGraph byTerm byRgn edits fg) Refl

public export
0 TailEditValid : NatMap TailCallEdit -> NatMap TailCallEdit -> FnGraph -> TailCallEdit -> Type
TailEditValid byTerm byRgn before e =
  ( nmLookup e.termId.ordinal byTerm = Just e
  , nmLookup e.rgnId.ordinal byRgn = Just e
  , Exists (\tn => (Elem tn before.nodes, tn.nodeId = e.termId, tn.home = e.rgnId,
                    tn.instr = InstTailCall e.callee, tn.src = e.args)) )

public export
0 ValidTailCallEdits : NatMap TailCallEdit -> NatMap TailCallEdit -> List TailCallEdit -> FnGraph -> Type
ValidTailCallEdits byTerm byRgn edits before = All (TailEditValid byTerm byRgn before) edits

0 allTailLaws : (retTy : Ty) -> (edits : List TailCallEdit) ->
                All (\e => TailToCallSteps retTy e.rgnId e.termId e.callId e.callee e.args) edits
allTailLaws _ [] = []
allTailLaws retTy (e :: es) = tailToCallSteps retTy e.rgnId e.termId e.callId e.callee e.args :: allTailLaws retTy es

-- ---------------------------------------------------------------------------
-- 5c. Sealed StaticPromote algebra & single-pass worklist certifiers (HQ 16:09)
-- ---------------------------------------------------------------------------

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
  _ | Just () = allElemGet closed.sumsClosed (nmLookupInToList sid () allowed lk)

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

export
0 promoNodeSameId : NodePromoRel allowed promoted nd nd' -> nd'.nodeId = nd.nodeId
promoNodeSameId (PromoUnchanged _) = Refl
promoNodeSameId (PromoFreshToStatic _ _ _ _ _ Refl) = Refl

export
0 promoNodeSameHome : NodePromoRel allowed promoted nd nd' -> nd'.home = nd.home
promoNodeSameHome (PromoUnchanged _) = Refl
promoNodeSameHome (PromoFreshToStatic _ _ _ _ _ Refl) = Refl

export
0 promoNodeSameSrc : NodePromoRel allowed promoted nd nd' -> nd'.src = nd.src
promoNodeSameSrc (PromoUnchanged _) = Refl
promoNodeSameSrc (PromoFreshToStatic _ _ _ _ _ Refl) = Refl

export
0 promoNodeSameTy : NodePromoRel allowed promoted nd nd' -> nd'.ty = nd.ty
promoNodeSameTy (PromoUnchanged _) = Refl
promoNodeSameTy {nd} (PromoFreshToStatic sid cid isFresh _ _ Refl) =
  replace {p = \i => pick nd.ty (intrinsicResult i) = nd.ty} isFresh (fixedTy nd)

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

indexSumMap : (0 allSums : List (Nat, List (List Ty))) ->
              (xs : List (Nat, List (List Ty))) ->
              (0 sub : All (\p => Elem p allSums) xs) ->
              NatMap (Subset (Nat, List (List Ty)) (\p => Elem p allSums))
indexSumMap _ [] [] = NLeaf
indexSumMap allSums (x@(sid, _) :: xs) (el :: rest) =
  nmInsert sid (Element x el) (indexSumMap allSums xs rest)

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
  let sumMap = indexSumMap mod.sums mod.sums (allElemSelf mod.sums)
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

rewriteOnePromoNode :
  (allowed : NatMap ()) -> (promoted : NatMap UOpId) -> (0 fg : FnGraph) ->
  (nd : UOpNode) -> (0 el : Elem nd fg.nodes) ->
  (prMap : NatMap (PromoEntry allowed fg)) ->
  Either String (nd' : UOpNode ** (NatMap (PromoEntry allowed fg), Subset () (\_ => NodePromoRel allowed promoted nd nd')))
rewriteOnePromoNode allowed promoted fg nd el prMap with (nmLookup nd.nodeId.ordinal promoted) proof lk
  _ | Nothing = Right (nd ** (prMap, Element () (PromoUnchanged lk)))
  _ | Just u' = case decEq u' nd.nodeId of
      No _ => Left ("promoted node id collision at " ++ show nd.nodeId)
      Yes uEq => checkFresh (replace {p = \x => nmLookup nd.nodeId.ordinal promoted = Just x} uEq lk) nd.instr Refl
  where
    checkFresh : (0 lkSelf : nmLookup nd.nodeId.ordinal promoted = Just nd.nodeId) ->
                 (ins : Instruction) -> (0 insEq : nd.instr = ins) ->
                 Either String (nd' : UOpNode ** (NatMap (PromoEntry allowed fg), Subset () (\_ => NodePromoRel allowed promoted nd nd')))
    checkFresh lkSelf (InstCon sid cid FreshCell) insEq = case decideBool (isAllowedSum allowed sid) of
      IsFalse _ => Left ("promoted sum not eligible: " ++ show sid)
      IsTrue sumOk =>
        let prMap' = nmInsert nd.nodeId.ordinal (Element nd (el, (sid ** cid ** (insEq, sumOk)))) prMap
        in Right ((mkStmtNode nd.nodeId (TSum sid) nd.home nd.src (InstCon sid cid StaticCell)).node **
                  (prMap', Element () (PromoFreshToStatic sid cid insEq sumOk lkSelf Refl)))
    checkFresh _ _ _ = Left ("promoted node is not FreshCell InstCon: " ++ show nd.nodeId)

rewriteAndIndexPromo :
  (allowed : NatMap ()) -> (promoted : NatMap UOpId) -> (0 fg : FnGraph) ->
  (xs : List UOpNode) -> (0 sub : All (\nd => Elem nd fg.nodes) xs) ->
  NatMap (ImmEntry fg) -> NatMap (PromoEntry allowed fg) ->
  Either String (ns : List UOpNode ** (NatMap (ImmEntry fg), NatMap (PromoEntry allowed fg), Subset () (\_ => All2 (NodePromoRel allowed promoted) xs ns)))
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
                Either String (Subset () (\_ => PromoDepOk fg earlier dep))
checkPromoDep fg earlier earlierSet immMap dep with (idGet dep earlierSet.trie) proof eEq
  _ | True  = Right (Element () (DepEarlier (idSetElem dep earlierSet eEq)))
  _ | False = case nmLookup dep.ordinal immMap of
      Just (Element dNd dPrf) => case decEq dNd.nodeId dep of
        Yes idEq => Right (Element () (DepImmortal dNd (Builtin.fst dPrf) idEq (Builtin.snd dPrf)))
        No _ => Left ("immortal map collision for " ++ show dep)
      Nothing => Left ("promoted node dependency not immortal or earlier: " ++ show dep)

checkPromoDeps : (0 fg : FnGraph) -> (0 earlier : List UOpId) ->
                 (earlierSet : IdKeySet earlier) ->
                 (immMap : NatMap (ImmEntry fg)) -> (deps : List UOpId) ->
                 Either String (Subset () (\_ => All (PromoDepOk fg earlier) deps))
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
                   Either String (Subset () (\_ => ClosedPromoOrder allowed fg earlier order))
verifyPromoOrder _ _ _ _ _ _ [] = Right (Element () PromoOrderNil)
verifyPromoOrder allowed fg immMap prMap earlier earlierSet (u :: rest) with (idGet u earlierSet.trie) proof seenEq
  _ | True  = Left ("duplicate id in promotion order: " ++ show u)
  _ | False = case nmLookup u.ordinal prMap of
      Nothing => Left ("promoted id missing from function graph: " ++ show u)
      Just (Element nd prf) => case decEq nd.nodeId u of
        No _ => Left ("promoted map id mismatch at " ++ show u)
        Yes idEq => do
          Element () dOk <- checkPromoDeps fg earlier earlierSet immMap nd.src
          let earlierSet' = insertIdKeySet u earlierSet
          Element () restOk <- verifyPromoOrder allowed fg immMap prMap (u :: earlier) earlierSet' rest
          Right (Element () (mkPromoCons (idSetNotElem u earlierSet seenEq) nd prf idEq dOk restOk))

export
promoteFnFromOrder : (allowed : NatMap ()) -> (fg : FnGraph) -> (order : List UOpId) ->
                     Either String (Subset FnGraph (\after => FnPromoProof allowed fg after))
promoteFnFromOrder _ fg [] = Right (Element fg (fnPromoRefl fg))
promoteFnFromOrder allowed fg order = do
  (ns ** (immMap, prMap, Element () rel)) <- rewriteAndIndexPromo allowed (promotedMapOf order) fg fg.nodes (allElemSelf fg.nodes) NLeaf NLeaf
  Element () orderOk <- verifyPromoOrder allowed fg immMap prMap [] emptyIdKeySet order
  Right (Element (MkFnGraph fg.fnId fg.fnName fg.retTy fg.root ns fg.regions)
                 (MkFnPromoProof order Refl Refl Refl Refl Refl rel orderOk))

0 revAll2 : {0 r : a -> b -> Type} -> {0 xs, ys : List a} -> {0 zs, ws : List b} ->
            All2 r xs zs -> All2 r ys ws -> All2 r (reverseOnto ys xs) (reverseOnto ws zs)
revAll2 Nil2 acc = acc
revAll2 (Cons2 h t) acc = revAll2 t (Cons2 h acc)

export
promoteFnsST : (allowed : NatMap ()) -> (fns : List FnGraph) ->
               (discover : FnGraph -> ST s (Maybe (List UOpId))) ->
               ST s (Either (String, String)
                      (out : List FnGraph ** (Nat, Subset () (\_ => All2 (FnPromoProof allowed) fns out))))
promoteFnsST allowed fns discover = go fns [] [] Nil2 0
  where
    go : (rem : List FnGraph) -> (accIn, accOut : List FnGraph) ->
         (0 accPrf : All2 (FnPromoProof allowed) accIn accOut) -> (cnt : Nat) ->
         ST s (Either (String, String)
                (out : List FnGraph ** (Nat, Subset () (\_ => All2 (FnPromoProof allowed) (reverseOnto rem accIn) out))))
    go [] accIn accOut accPrf cnt =
      pure (Right (reverseOnto [] accOut ** (cnt, Element () (revAll2 accPrf Nil2))))
    go (fg :: rest) accIn accOut accPrf cnt = do
      mOrd <- discover fg
      case mOrd of
        Nothing => go rest (fg :: accIn) (fg :: accOut) (Cons2 (fnPromoRefl fg) accPrf) cnt
        Just ord => case promoteFnFromOrder allowed fg ord of
          Left err => pure (Left (fg.fnName, err))
          Right (Element after prf) =>
            go rest (fg :: accIn) (after :: accOut) (Cons2 prf accPrf) (cnt + length ord)

-- ---------------------------------------------------------------------------
-- 5. Collapsed LocalPre + closed Rule algebra + live-intermediate chainEdit
-- ---------------------------------------------------------------------------

public export
plainAt : Maybe LayoutTable -> HwTarget -> UIRModule -> List Nat
plainAt place hw m = mapMaybe (\s => if s.needsRC then Nothing else Just s.sumId) (fromMaybe (computeLayouts m hw) place).sums

public export
copied : HwTarget -> UIRModule -> List Nat
copied = plainAt Nothing

||| Single sealed precondition separating logical (`Nothing`) from physical (`Just lay`)
||| edits so a physical rewrite can never pretend to be a pure logical step.
public export
data LocalPre : (0 place : Maybe LayoutTable) -> Type where
  PreLogical  : LocalPre Nothing
  PrePhysical : (plan : LayoutPlan lay) -> (0 exact : buildLayoutPlan lay = Right plan) ->
                LocalPre (Just lay)

-- Closed semantic rule algebra tied to fixed operational bisimulation (`FnModLaw`)
-- or proved-once `PullDenseLaw`.
export
data Rule : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) ->
            (0 before, after : FnGraph) -> (0 sites : Group before after) -> Type where
  RSeq : (0 first : Rule place p plain f mid g1) ->
         (0 second : Rule place p plain mid h g2) ->
         Rule place p plain f h (GChain g1 g2)
  Head : {0 a, b : OwnershipMode} -> {0 args : List BlockArg} -> (0 params : args = [MkBlockArg x TBool a, MkBlockArg y TBool b]) ->
         (0 apart : Data.List.nub [x,y,u,v,t] = [x,y,u,v,t]) -> (0 storage : elem sid plain = True) ->
         (0 box : readNode u (TSum sid) r [x,y] (InstCon sid cid FreshCell) = Right con) ->
         (0 read : readNode v TBool r [u] (InstField sid cid 0) = Right field) ->
         (0 give : readNode t TUnit r [v] InstReturn = Right ret) ->
         (0 boxId : con.nodeId = u) -> (0 readId : field.nodeId = v) -> (0 giveId : ret.nodeId = t) ->
         (0 law : HeadSteps sid cid con field ret (mkTermNode t r [x] InstReturn).node) ->
         Rule Nothing PhPostArrays plain
              (MkFnGraph fn name TBool r [con,field,ret] [MkRegionNode r Nothing RgnFnBody args [] [u,v] t])
              (MkFnGraph fn name TBool r [(mkTermNode t r [x] InstReturn).node] [MkRegionNode r Nothing RgnFnBody args [] [] t])
              (GStep Refl Refl Sweep.headFate [])
  PullStep : {0 ps : List PullCandidate} -> {0 tbl : PullEditTable} ->
             (0 sig : graphSignature (pullApplyGraph tbl before) = graphSignature before) ->
             (0 cands : All (\c => (Elem c.producer before.nodes, classifyPull before c.producer = CanFusePull c Refl)) ps) ->
             (0 nonEmpty : NonEmpty ps) ->
             (0 valid : ValidPullTable before ps tbl) ->
             (0 laws : All PullCandidateLaw ps) ->
             (0 shrinks : LT (countBuilds (pullApplyGraph tbl before)) (countBuilds before)) ->
             Rule Nothing PhPostDefunc plain before (pullApplyGraph tbl before)
               (GStep (cong (.fnId) sig) (pullApplySameName tbl before) (pullExactFate before tbl valid) [])
  CafWrapStep : {0 before : FnGraph} ->
                (0 sig : graphSignature (cafWrapGraph before) = graphSignature before) ->
                (0 nullary : before.rootArgs = Just []) ->
                (0 noTails : anyList ((== OpTailCall) . (.op)) before.nodes = False) ->
                (0 law : CafWrapSteps before.retTy before.root (cafWrapNewRoot before)
                                      (cafWrapMId before) (cafWrapFId before) (cafWrapRId before)) ->
                Rule Nothing PhPostArrays plain before (cafWrapGraph before)
                  (GStep (cong (.fnId) sig) (cafWrapSameName before) (cafWrapFate before) (cafWrapIntros before))
  TailToCallStep : {0 before : FnGraph} -> {0 byTerm, byRgn : NatMap TailCallEdit} ->
                   {0 edits : List TailCallEdit} ->
                   (0 sig : graphSignature (tailToCallGraph byTerm byRgn edits before) = graphSignature before) ->
                   (0 nonEmpty : NonEmpty edits) ->
                   (0 valid : ValidTailCallEdits byTerm byRgn edits before) ->
                   (0 laws : All (\e => TailToCallSteps before.retTy e.rgnId e.termId e.callId e.callee e.args) edits) ->
                   Rule Nothing PhPostArrays plain before (tailToCallGraph byTerm byRgn edits before)
                     (GStep (cong (.fnId) sig) (tailToCallSameName byTerm byRgn edits before)
                            (tailToCallFate byTerm byRgn edits before) (tailToCallIntros byTerm byRgn edits before))
  RSemStep : (0 pre : LocalPre place) ->
             (0 sig : graphSignature after = graphSignature before) ->
             (0 sites : Group before after) ->
             (0 law : {0 imports : RustRegistry} ->
                      (0 m : LinkedMod p imports plain) ->
                      (0 lAfter : LinkedProof p imports (replaceInMod after m.mod)) ->
                      FnModLaw m (MkLinkedMod {plain} (replaceInMod after m.mod) lAfter) before after) ->
             Rule place p plain before after sites

export
data Edit : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  Same : Edit place p plain f
  Used : (g : FnGraph) -> {0 group : Group f g} -> (0 paid : Rule place p plain f g group) -> Edit place p plain f

export keep : Edit place p plain f; keep = Same
export offer : (g : FnGraph) -> {0 group : Group f g} -> (0 paid : Rule place p plain f g group) -> Edit place p plain f; offer = Used

public export
0 ruleGroup : {0 grp : Group before after} -> Rule place p plain before after grp -> Group before after
ruleGroup _ = grp

public export
0 localRule : (0 pre : LocalPre place) ->
              (0 sig : graphSignature after = graphSignature before) ->
              (0 sameName : after.fnName = before.fnName) ->
              (0 fate : (u : UOpId) -> DefIn before u -> FateOut after) ->
              (0 intros : List (DefSite after, IntroReason)) ->
              (0 law : {0 imports : RustRegistry} ->
                       (0 m : LinkedMod p imports plain) ->
                       (0 lAfter : LinkedProof p imports (replaceInMod after m.mod)) ->
                       FnModLaw m (MkLinkedMod {plain} (replaceInMod after m.mod) lAfter) before after) ->
              Rule place p plain before after (GStep (cong (.fnId) sig) sameName fate intros)
localRule pre sig sameName fate intros law =
  RSemStep pre sig (GStep (cong (.fnId) sig) sameName fate intros) law

export
applyLocal : {0 before : FnGraph} -> (after : FnGraph) ->
             (0 pre : LocalPre place) ->
             (0 sig : graphSignature after = graphSignature before) ->
             (0 sameName : after.fnName = before.fnName) ->
             (0 fate : (u : UOpId) -> DefIn before u -> FateOut after) ->
             (0 intros : List (DefSite after, IntroReason)) ->
             (0 law : {0 imports : RustRegistry} ->
                      (0 m : LinkedMod p imports plain) ->
                      (0 lAfter : LinkedProof p imports (replaceInMod after m.mod)) ->
                      FnModLaw m (MkLinkedMod {plain} (replaceInMod after m.mod) lAfter) before after) ->
             Edit place p plain before
applyLocal after pre sig sameName fate intros law =
  Used after (localRule pre sig sameName fate intros law)

public export
0 chainRule : (0 _ : Rule place p plain f mid g1) -> (0 _ : Rule place p plain mid h g2) ->
              Rule place p plain f h (GChain g1 g2)
chainRule = RSeq

export
chainEdit : {0 f, g : FnGraph} -> {0 g1 : Group f g} ->
            (gLive : FnGraph) -> {0 eqG : gLive = g} ->
            (0 first : Rule place p plain f g g1) ->
            Edit place p plain g -> Edit place p plain f
chainEdit gLive {eqG = Refl} first Same = Used gLive first
chainEdit _ first (Used h second) = Used h (RSeq first second)

data Examined : (0 n : UOpNode) -> Type where
  Fields : (u : UOpId) -> (ty : Ty) -> (r : RegionId) -> (xs : List UOpId) -> (i : Instruction) ->
           (0 eq : readNode u ty r xs i = Right n) -> Examined n

examine : (n : UOpNode) -> Examined n
examine n = Fields n.nodeId n.ty n.home n.src n.instr (allocatedReadback n)

0 exact : (n : UOpNode) -> readNode n.nodeId n.ty n.home n.src n.instr = Right m -> m = n
exact n read = case trans (sym read) (allocatedReadback n) of Refl => Refl

export
project : (plain : List Nat) -> (f : FnGraph) -> Maybe (Edit Nothing PhPostArrays plain f)
project plain (MkFnGraph fn name TBool r [con,field,ret]
  [MkRegionNode region Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [u,v] t]) = do
  let Fields i (TSum sid) h [first,second] (InstCon s cid FreshCell) box = examine con | _ => Nothing
  let Fields j TBool k [p] (InstField s' c 0) read = examine field | _ => Nothing
  let Fields z TUnit l [q] InstReturn give = examine ret | _ => Nothing
  Yes ids <- pure (decEq [i,j,z,first,second,p,q] [u,v,t,x,y,u,v]) | No _ => Nothing
  Yes homes <- pure (decEq [region,h,k,l] [r,r,r,r]) | No _ => Nothing
  Yes tags <- pure (decEq [s,s',c] [sid,sid,cid]) | No _ => Nothing
  Yes apart <- pure (decEq (Data.List.nub [x,y,u,v,t]) [x,y,u,v,t]) | No _ => Nothing
  IsTrue ok <- pure (decideBool (elem sid plain)) | IsFalse _ => Nothing
  pure (issue sid cid ids homes tags apart ok box read give)
  where
    issue : {0 home : RegionId} -> (sid, cid : Nat) ->
            (0 ids : the (List UOpId) [i,j,z,first,second,p,q] = [u,v,t,x,y,u,v]) ->
            (0 homes : the (List RegionId) [home,h,k,l] = [r,r,r,r]) ->
            (0 tags : the (List Nat) [s,s',c] = [sid,sid,cid]) ->
            (0 apart : Data.List.nub [x,y,u,v,t] = [x,y,u,v,t]) ->
            (0 ok : elem sid plain = True) ->
            (0 box : readNode i (TSum sid) h [first,second] (InstCon s cid FreshCell) = Right con) ->
            (0 read : readNode j TBool k [p] (InstField s' c 0) = Right field) ->
            (0 give : readNode z TUnit l [q] InstReturn = Right ret) ->
            Edit Nothing PhPostArrays plain (MkFnGraph fn name TBool r [con,field,ret]
              [MkRegionNode home Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [u,v] t])
    issue sid cid Refl Refl Refl apart ok box read give =
      let 0 bEq = Sweep.exact (allocatedNode u (TSum sid) r [x,y] (InstCon sid cid FreshCell)) box
          0 rEq = Sweep.exact (allocatedNode v TBool r [u] (InstField sid cid 0)) read
          0 gEq = Sweep.exact (mkTermNode t r [v] InstReturn).node give
          0 steps : HeadSteps sid cid con field ret (mkTermNode t r [x] InstReturn).node =
            rewrite bEq in rewrite rEq in rewrite gEq in headSteps sid cid r x y u v t
      in Used (MkFnGraph fn name TBool r [(mkTermNode t r [x] InstReturn).node]
                [MkRegionNode r Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [] t])
              (Head {fn} {name} {a} {b} Refl apart ok box read give
                    (cong (.nodeId) bEq) (cong (.nodeId) rEq) (cong (.nodeId) gEq) steps)
project _ _ = Nothing

-- ---------------------------------------------------------------------------
-- 6. Single-pass ST pull-fusion engine producing licensed PullStep / ArrayPhaseComplete
-- ---------------------------------------------------------------------------

public export
data PullRoundResult : (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  NoPullCandidates : (muts : List UOpId) -> (0 complete : FnArrayComplete f muts) ->
                     PullRoundResult plain f
  FusedPullStep    : (after : FnGraph) -> {0 grp : Group f after} ->
                     (0 rule : Rule Nothing PhPostDefunc plain f after grp) ->
                     (fusedCount : Nat) -> (deltas : EditDeltas) ->
                     (0 shrinks : LT (countBuilds after) (countBuilds f)) ->
                     PullRoundResult plain f
  FuseStepFailed   : (err : PullLookupError) -> PullRoundResult plain f

indexElemMap : (xs : List a) -> (a -> Nat) -> NatMap (Subset a (\x => Elem x xs))
indexElemMap [] _ = NLeaf
indexElemMap (x :: xs) keyOf =
  let rest = indexElemMap xs keyOf
      lifted = mapNM (\(Element y el) => Element y (There el)) rest
  in nmInsert (keyOf x) (Element x Here) lifted
  where
    mapNM : (b -> c) -> NatMap b -> NatMap c
    mapNM _ NLeaf = NLeaf
    mapNM f (NBin h k v l r) = NBin h k (f v) (mapNM f l) (mapNM f r)

lookupElemInMap : DecEq a => (xs : List a) -> (a -> Nat) -> NatMap (Subset a (\y => Elem y xs)) -> (x : a) -> Maybe (Subset () (\_ => Elem x xs))
lookupElemInMap _ keyOf tbl x = case nmLookup (keyOf x) tbl of
  Nothing => Nothing
  Just (Element y el) => case decEq y x of
    Yes Refl => Just (Element () el)
    No _     => Nothing

indexNodesDefMap : (0 fg : FnGraph) -> (ns : List UOpNode) -> (0 sub : All (\nd => Elem nd fg.nodes) ns) ->
                   NatMap (Subset UOpId (\u => DefIn fg u)) -> NatMap (Subset UOpId (\u => DefIn fg u))
indexNodesDefMap _ [] [] acc = acc
indexNodesDefMap fg (nd :: rest) (el :: subRest) acc =
  indexNodesDefMap fg rest subRest (nmInsert nd.nodeId.ordinal (Element nd.nodeId (InNode nd el Refl)) acc)

indexArgsDefMap : (0 fg : FnGraph) -> (0 r : RegionNode) -> (0 rIn : Elem r fg.regions) ->
                  (as : List BlockArg) -> (0 sub : All (\a => Elem a r.args) as) ->
                  NatMap (Subset UOpId (\u => DefIn fg u)) -> NatMap (Subset UOpId (\u => DefIn fg u))
indexArgsDefMap _ _ _ [] [] acc = acc
indexArgsDefMap fg r rIn (a :: rest) (el :: subRest) acc =
  indexArgsDefMap fg r rIn rest subRest (nmInsert a.argId.ordinal (Element a.argId (InFormal r rIn a el Refl)) acc)

indexRgnsDefMap : (0 fg : FnGraph) -> (rs : List RegionNode) -> (0 sub : All (\r => Elem r fg.regions) rs) ->
                  NatMap (Subset UOpId (\u => DefIn fg u)) -> NatMap (Subset UOpId (\u => DefIn fg u))
indexRgnsDefMap _ [] [] acc = acc
indexRgnsDefMap fg (r :: rest) (rEl :: subRest) acc =
  indexRgnsDefMap fg rest subRest (indexArgsDefMap fg r rEl r.args (allElemSelf r.args) acc)

indexAfterDefs : (after : FnGraph) -> NatMap (Subset UOpId (\u => DefIn after u))
indexAfterDefs after =
  indexRgnsDefMap after after.regions (allElemSelf after.regions)
    (indexNodesDefMap after after.nodes (allElemSelf after.nodes) NLeaf)

checkNone : (m : Maybe a) -> Maybe (Subset () (\_ => m = Nothing))
checkNone Nothing = Just (Element () Refl)
checkNone (Just _) = Nothing

checkCandExact : (tbl : PullEditTable) -> (c : PullCandidate) -> Maybe (Subset () (\_ => CandExact tbl c))
checkCandExact tbl c = do
  Yes hAcc <- pure (decEq (isRemNode tbl c.access.nodeId) True) | No _ => Nothing
  Yes hPrd <- pure (decEq (isRemNode tbl c.producer.nodeId) True) | No _ => Nothing
  Yes hTrm <- pure (decEq (isRemNode tbl c.body.term) True) | No _ => Nothing
  Yes hRgn <- pure (decEq (isRemRgn tbl c.body.rgnId) True) | No _ => Nothing
  Yes hMov <- pure (decEq (pullMove tbl c.body.rgnId) c.producer.home) | No _ => Nothing
  Element () hBnd <- checkAll0 (\(p, i) => case (decEq (isRemNode tbl p) True, decEq (pullResolve tbl p) (pullResolve tbl i)) of
                                  (Yes hp, Yes heq) => Just (Element () (hp, heq))
                                  _ => Nothing) c.bindings
  Yes hRet <- pure (decEq (pullResolve tbl c.access.nodeId) (pullResolve tbl c.retVal)) | No _ => Nothing
  pure (Element () (hAcc, hPrd, hTrm, hRgn, hMov, hBnd, hRet))

checkValidPullTableAt : (before : FnGraph) -> (cands : List PullCandidate) -> (tbl : PullEditTable) ->
                        (after : FnGraph) -> (0 eqAfter : after = pullApplyGraph tbl before) ->
                        Either PullLookupError (Subset () (\_ => ValidPullTable before cands tbl))
checkValidPullTableAt before cands tbl after eqAfter = do
  let retNMap = indexElemMap (candRetiredNodes cands) (.ordinal)
      retRMap = indexElemMap (candRetiredRgns cands) (.ordinal)
      afterDefMap = indexAfterDefs after
  Element () nRem <- maybe (Left (ErrPullTableInvalid "extra removed node")) Right $
            checkAll0 (\nd => case decEq (isRemNode tbl nd.nodeId) True of
              No bad => Just (Element () (\eq => absurd (bad eq)))
              Yes _  => map (\(Element () el) => Element () (\_ => el)) (lookupElemInMap (candRetiredNodes cands) (.ordinal) retNMap nd.nodeId)) before.nodes
  Element () rRem <- maybe (Left (ErrPullTableInvalid "extra removed region")) Right $
            checkAll0 (\rn => case decEq (isRemRgn tbl rn.rgnId) True of
              No bad => Just (Element () (\eq => absurd (bad eq)))
              Yes _  => map (\(Element () el) => Element () (\_ => el)) (lookupElemInMap (candRetiredRgns cands) (.ordinal) retRMap rn.rgnId)) before.regions
  Element () keepN <- maybe (Left (ErrPullTableInvalid "surviving node remapped")) Right $
             checkAll0 (\nd => case decEq (isRemNode tbl nd.nodeId) False of
               No bad => Just (Element () (\eq => absurd (bad eq)))
               Yes _  => map (\(Element () prf) => Element () (\_ => prf)) (checkNone (nmLookup nd.nodeId.ordinal tbl.substMap))) before.nodes
  Element () keepF <- maybe (Left (ErrPullTableInvalid "surviving formal remapped or removed")) Right $
             checkAll0 (\rn => case decEq (isRemRgn tbl rn.rgnId) False of
               No bad => Just (Element () (\eq => absurd (bad eq)))
               Yes _  => map (\(Element () ps) => Element () (\_ => ps)) (checkAll0 (\a =>
                 case (decEq (isRemNode tbl a.argId) False, checkNone (nmLookup a.argId.ordinal tbl.substMap)) of
                   (Yes nr, Just (Element () ns)) => Just (Element () (nr, ns))
                   _ => Nothing) rn.args)) before.regions
  Element () keepR <- maybe (Left (ErrPullTableInvalid "surviving region moved")) Right $
             checkAll0 (\rn => case decEq (isRemRgn tbl rn.rgnId) False of
               No bad => Just (Element () (\eq => absurd (bad eq)))
               Yes _  => map (\(Element () prf) => Element () (\_ => prf)) (checkNone (nmLookup rn.rgnId.ordinal tbl.moveMap))) before.regions
  Element () cEx <- maybe (Left (ErrPullTableInvalid "candidate table mismatch")) Right $
           checkAll0 (checkCandExact tbl) cands
  Element () sDef <- maybe (Left (ErrPullTableInvalid "subst target missing in after")) Right $
            checkAll0 (\kv => case nmLookup (Builtin.snd kv).ordinal afterDefMap of
              Nothing => Nothing
              Just (Element u d) => case decEq u (Builtin.snd kv) of
                No _ => Nothing
                Yes uEq => Just (Element () (replace {p = \g => DefIn g (Builtin.snd kv)} eqAfter
                                              (replace {p = \w => DefIn after w} uEq d)))) (nmToList tbl.substMap)
  Right (Element () (MkValidPullTable nRem rRem keepN keepF keepR cEx sDef))

public export
record VerifiedPull (0 fg : FnGraph) (0 idx : PurePullIndex) where
  constructor MkVerifiedPull
  cand      : PullCandidate
  0 member  : Elem cand.producer fg.nodes
  0 decided : classifyPullFrom idx cand.producer = CanFusePull cand Refl

data ScanOut : (0 fg : FnGraph) -> (0 idx : PurePullIndex) -> (0 xs : List UOpNode) -> Type where
  ScanErr  : PullLookupError -> ScanOut fg idx xs
  ScanKeep : (muts : List UOpId) ->
             (0 kept : All (\nd => nd.op = OpArrayBuild -> (why : ArrayResidualReason ** classifyPullFrom idx nd = MustKeepPull why)) xs) ->
             (0 mutOk : All (\nd => isArrayMutation nd = True -> Elem nd.nodeId muts) xs) ->
             ScanOut fg idx xs
  ScanFuse : (cands : List (VerifiedPull fg idx)) ->
             (0 nonEmpty : NonEmpty cands) ->
             ScanOut fg idx xs

0 liftMutAll : {0 extra : UOpId} -> {0 ms : List UOpId} ->
               All (\x => isArrayMutation x = True -> Elem x.nodeId ms) zs ->
               All (\x => isArrayMutation x = True -> Elem x.nodeId (extra :: ms)) zs
liftMutAll [] = []
liftMutAll (p :: ps) = (\eq => There (p eq)) :: liftMutAll ps

mkVerified : {0 fg0 : FnGraph} -> {0 idx : PurePullIndex} -> {0 nd : UOpNode} ->
             (c : PullCandidate) -> (0 same : c.producer = nd) ->
             (0 el : Elem nd fg0.nodes) ->
             (0 eq : classifyPullFrom idx nd = CanFusePull c same) ->
             VerifiedPull fg0 idx
mkVerified c Refl el eq = MkVerifiedPull c el eq

scanBuild : {0 rest : List UOpNode} -> (0 fg0 : FnGraph) -> (idx : PurePullIndex) ->
            (nd : UOpNode) -> (0 el : Elem nd fg0.nodes) ->
            (dec : PullDecision nd) -> (0 eq : classifyPullFrom idx nd = dec) ->
            ScanOut fg0 idx rest -> ScanOut fg0 idx (nd :: rest)
scanBuild _ _ _ _ _ _ (ScanErr err) = ScanErr err
scanBuild fg0 idx nd el dec eq (ScanFuse cs ne) = case dec of
  PullMalformed err => ScanErr err
  MustKeepPull _ => ScanFuse cs ne
  CanFusePull c same => ScanFuse (mkVerified c same el eq :: cs) IsNonEmpty
scanBuild fg0 idx nd el dec eq (ScanKeep ms ks mutPs) = case dec of
  PullMalformed err => ScanErr err
  MustKeepPull why => case decEq (isArrayMutation nd) True of
    Yes _ => ScanKeep (nd.nodeId :: ms) ((\_ => (why ** eq)) :: ks) ((\_ => Here) :: liftMutAll mutPs)
    No bad => ScanKeep ms ((\_ => (why ** eq)) :: ks) ((\meq => absurd (bad meq)) :: mutPs)
  CanFusePull c same => ScanFuse [mkVerified c same el eq] IsNonEmpty

scanNodes : (0 fg0 : FnGraph) -> (idx : PurePullIndex) ->
            (xs : List UOpNode) -> (0 sub : All (\nd => Elem nd fg0.nodes) xs) ->
            ScanOut fg0 idx xs
scanNodes _ _ [] [] = ScanKeep [] [] []
scanNodes fg0 idx (nd :: rest) (el :: subRest) =
  let tailRes = scanNodes fg0 idx rest subRest
  in case decideBool (nd.op == OpArrayBuild) of
    IsTrue _ => scanBuild fg0 idx nd el (classifyPullFrom idx nd) Refl tailRes
    IsFalse neq => case tailRes of
      ScanErr err => ScanErr err
      ScanFuse cs ne => ScanFuse cs ne
      ScanKeep ms ks mutPs => case decEq (isArrayMutation nd) True of
        Yes _ => ScanKeep (nd.nodeId :: ms) ((\eq => absurd (notBuildOp neq eq)) :: ks) ((\_ => Here) :: liftMutAll mutPs)
        No bad => ScanKeep ms ((\eq => absurd (notBuildOp neq eq)) :: ks) ((\meq => absurd (bad meq)) :: mutPs)

0 nonEmptyMap : {0 xs : List a} -> {0 f : a -> b} -> NonEmpty xs -> NonEmpty (map f xs)
nonEmptyMap IsNonEmpty = IsNonEmpty

0 toCandAll : {0 fg0 : FnGraph} -> (fs : List (VerifiedPull fg0 (buildPullIndex fg0))) ->
              All (\c => (Elem c.producer fg0.nodes, classifyPull fg0 c.producer = CanFusePull c Refl)) (map (.cand) fs)
toCandAll [] = []
toCandAll (MkVerifiedPull _ mem dec :: rest) = (mem, dec) :: toCandAll rest

0 allPullLaws : (ps : List PullCandidate) -> All PullCandidateLaw ps
allPullLaws [] = []
allPullLaws (c :: cs) = pullCandidateSound c :: allPullLaws cs

finishPullRound : {0 plain : List Nat} -> (fg0 : FnGraph) ->
                  (fusable : List (VerifiedPull fg0 (buildPullIndex fg0))) ->
                  (0 ne : NonEmpty fusable) ->
                  (tbl : PullEditTable) ->
                  PullRoundResult plain fg0
finishPullRound {plain} fg0 fusable ne tbl =
  go (pullApplyGraph tbl fg0) Refl
  where
    mkRes : (after : FnGraph) -> {0 g : FnGraph} -> (0 eq : after = g) ->
            {0 grp : Group fg0 g} ->
            (0 rule : Rule Nothing PhPostDefunc plain fg0 g grp) ->
            (fusedCnt : Nat) -> (deltas : EditDeltas) ->
            (0 lt : LT (countBuilds g) (countBuilds fg0)) ->
            PullRoundResult plain fg0
    mkRes after Refl rule fc d lt = FusedPullStep after rule fc d lt

    go : (after : FnGraph) -> (0 eqAfter : after = pullApplyGraph tbl fg0) -> PullRoundResult plain fg0
    go after eqAfter =
      case checkValidPullTableAt fg0 (map (.cand) fusable) tbl after eqAfter of
           Left err => FuseStepFailed err
           Right (Element () valid) => case sameSignatureDec after fg0 of
             No _ => FuseStepFailed (ErrPullSignatureChanged fg0.fnId)
             Yes sigEq => case isLTE (S (countBuilds after)) (countBuilds fg0) of
               No _ => FuseStepFailed (ErrPullNoDecrease (countBuilds after) (countBuilds fg0))
               Yes ltProof =>
                 let fusedCnt = length fusable
                     remCnt = countRemovedNodes tbl fg0
                     deltas = MkEditDeltas remCnt 0 0 0 fusedCnt 0 fusedCnt 0 0
                     0 cands = toCandAll {fg0} fusable
                     0 sigP = replace {p = \g => graphSignature g = graphSignature fg0} eqAfter sigEq
                     0 ltP = replace {p = \g => LT (countBuilds g) (countBuilds fg0)} eqAfter ltProof
                     0 rule = PullStep {plain} {before = fg0} {tbl} sigP cands (nonEmptyMap ne) valid (allPullLaws (map (.cand) fusable)) ltP
                 in mkRes after eqAfter rule fusedCnt deltas ltP

export
fusePullRoundST : {0 plain : List Nat} -> (fg0 : FnGraph) -> ST s (PullRoundResult plain fg0)
fusePullRoundST fg0 = do
  case scanNodes fg0 (buildPullIndex fg0) fg0.nodes (allElemSelf fg0.nodes) of
    ScanErr err => pure (FuseStepFailed err)
    ScanKeep muts kept mutOk => pure (NoPullCandidates muts (kept, mutOk))
    ScanFuse fusable ne => do
      let ps = map (.cand) fusable
          nCap = definitionCapacity fg0
          mMap = foldl (\tbl, p => nmInsert p.body.rgnId.ordinal p.producer.home tbl) NLeaf ps
          rrMap = foldl (\tbl, p => nmInsert p.body.rgnId.ordinal () tbl) NLeaf ps
      subst <- newSTNatMap nCap
      vis <- newSTBitSet nCap
      removed <- newSTBitSet nCap
      rawSubst <- newSTRef (the (List UOpId) [])
      rnRef <- newSTRef (the (NatMap ()) NLeaf)
      forEachST ps (\p => do
        forEachST p.bindings (\(u, v) => do
          insertNatMap subst u v
          setBitST removed u
          modifySTRef rawSubst (u ::)
          modifySTRef rnRef (nmInsert u.ordinal ()))
        v <- lookupNatMapOr subst p.retVal p.retVal
        insertNatMap subst p.access.nodeId v
        modifySTRef rawSubst (p.access.nodeId ::)
        forEachST [p.access.nodeId, p.producer.nodeId, p.body.term] (\x => do
          setBitST removed x
          modifySTRef rnRef (nmInsert x.ordinal ())))
      let alive = \u => map not (testBitST removed u)
          resolve = resolveSubstCapST nCap subst vis alive
      badAccess <- findFirstBadST (\p => map isNothing (resolve p.access.nodeId)) ps
      case badAccess of
        Just p => pure (FuseStepFailed (ErrPullSubstUnresolved p.access.nodeId))
        Nothing => do
          badBind <- findFirstBadST (\p => map not (allListST (\(u, _) => map isJust (resolve u)) p.bindings)) ps
          case badBind of
            Just p => pure (FuseStepFailed (ErrPullSubstUnresolved p.producer.nodeId))
            Nothing => do
              sKeys <- readSTRef rawSubst
              rnMap <- readSTRef rnRef
              sMap <- foldListST (\tbl, u => do
                Just t <- resolve u | Nothing => pure tbl
                pure (nmInsert u.ordinal t tbl)) NLeaf sKeys
              pure (finishPullRound fg0 fusable ne (MkPullEditTable sMap mMap rnMap rrMap))
  where
    findFirstBadST : (a -> ST s Bool) -> List a -> ST s (Maybe a)
    findFirstBadST _ [] = pure Nothing
    findFirstBadST p (x :: xs) = ifST !(p x) (pure (Just x)) (findFirstBadST p xs)

-- HQ 07:19 UTC + 07:27 UTC: In-module 2x2 PullStep & pullExactFate falsifiers
-- (verifies private PullStep rejects swapped same-type & omitted strict-use outputs)
ids2x2 : (Vect 16 UOpId, Vect 4 RegionId, FnId)
ids2x2 =
  let (us, _) = allotAll 16 emptyBound
      (rs, _) = allotAll 4 emptyBound
      (fn, _) = allot emptyBound
  in (us, rs, fn)

i64Ty2x2 : Ty
i64Ty2x2 = TInt W64 Signed

mkConst2x2 : UOpId -> RegionId -> Integer -> UOpNode
mkConst2x2 u r v = allocatedNode u i64Ty2x2 r [] (InstConst (CBits W64 Signed v))

uX2, uE02, uE12, uC02, uC12, uPI2, uPJ2, uB2, uBT2, uA2, uS2, uRes2, uRet2 : UOpId
uX2   = index 0  (Builtin.fst ids2x2)
uE02  = index 1  (Builtin.fst ids2x2)
uE12  = index 2  (Builtin.fst ids2x2)
uC02  = index 3  (Builtin.fst ids2x2)
uC12  = index 4  (Builtin.fst ids2x2)
uPI2  = index 5  (Builtin.fst ids2x2)
uPJ2  = index 6  (Builtin.fst ids2x2)
uB2   = index 7  (Builtin.fst ids2x2)
uBT2  = index 8  (Builtin.fst ids2x2)
uA2   = index 9  (Builtin.fst ids2x2)
uS2   = index 10 (Builtin.fst ids2x2)
uRes2 = index 11 (Builtin.fst ids2x2)
uRet2 = index 12 (Builtin.fst ids2x2)

rRoot2, rBody2 : RegionId
rRoot2 = index 0 (Builtin.fst (Builtin.snd ids2x2))
rBody2 = index 1 (Builtin.fst (Builtin.snd ids2x2))

fn2Id : FnId
fn2Id = Builtin.snd (Builtin.snd ids2x2)

bNd2, btNd2, aNd2, sNd2, rNd2, tNd2 : UOpNode
bNd2  = allocatedNode uB2 (TArray 2 i64Ty2x2) rRoot2 [uE02, uE12] (InstArrayBuild 2 rBody2)
btNd2 = allocatedNode uBT2 i64Ty2x2 rBody2 [uPJ2] InstReturn
aNd2  = allocatedNode uA2 i64Ty2x2 rRoot2 [uB2, uC02, uC12] InstArrayIndex
sNd2  = allocatedNode uS2 i64Ty2x2 rRoot2 [uX2, uC02] (InstAlu AluAdd)
rNd2  = allocatedNode uRes2 (TSum 0) rRoot2 [uX2, uA2, uS2] (InstCon 0 0 FreshCell)
tNd2  = allocatedNode uRet2 (TSum 0) rRoot2 [uRes2] InstReturn

rootR2, bodyR2 : RegionNode
rootR2 = MkRegionNode rRoot2 Nothing RgnFnBody [MkBlockArg uX2 i64Ty2x2 Borrow] [] [uE02, uE12, uC02, uC12, uB2, uA2, uS2, uRes2] uRet2
bodyR2 = MkRegionNode rBody2 (Just rRoot2) RgnArrayBody [MkBlockArg uPI2 i64Ty2x2 Borrow, MkBlockArg uPJ2 i64Ty2x2 Borrow] [] [] uBT2

pull2x2Before : FnGraph
pull2x2Before =
  MkFnGraph fn2Id "pull2x2" (TSum 0) rRoot2
    [mkConst2x2 uE02 rRoot2 2, mkConst2x2 uE12 rRoot2 2, mkConst2x2 uC02 rRoot2 0, mkConst2x2 uC12 rRoot2 1, bNd2, btNd2, aNd2, sNd2, rNd2, tNd2]
    [rootR2, bodyR2]

pull2x2Tbl : PullEditTable
pull2x2Tbl = MkPullEditTable
  (nmInsert uA2.ordinal uC12 (nmInsert uPJ2.ordinal uC12 (nmInsert uPI2.ordinal uC02 NLeaf)))
  (nmInsert rBody2.ordinal rRoot2 NLeaf)
  (nmInsert uBT2.ordinal () (nmInsert uB2.ordinal () (nmInsert uA2.ordinal () (nmInsert uPJ2.ordinal () (nmInsert uPI2.ordinal () NLeaf)))))
  (nmInsert rBody2.ordinal () NLeaf)

pull2x2Cand : PullCandidate
pull2x2Cand = MkPullCandidate aNd2 bNd2 bodyR2 btNd2 uPJ2 [(uPI2, uC02), (uPJ2, uC12)]

0 pull2x2DenseDistinguishes :
  ( listGetAt (flatOffset [2, 2] [0, 1]) (buildRowMajor [2, 2] (\cs => the (Value (TSum 0)) (VPlain 0 (index 1 cs) []))) = Just (VPlain 0 1 [])
  , listGetAt (flatOffset [2, 2] [1, 0]) (buildRowMajor [2, 2] (\cs => the (Value (TSum 0)) (VPlain 0 (index 1 cs) []))) = Just (VPlain 0 0 []) )
pull2x2DenseDistinguishes = (Refl, Refl)

0 transpose2x2Rejected :
  listGetAt (flatOffset [2, 2] [0, 1]) (buildRowMajor [2, 2] (\cs => the (Value (TSum 0)) (VPlain 0 (index 1 cs) []))) = Just (VPlain 0 0 []) -> Void
transpose2x2Rejected eq = case eq of {}

0 droppedStrictUseRejected :
  ValidPullTable Sweep.pull2x2Before [Sweep.pull2x2Cand]
    (MkPullEditTable
      Sweep.pull2x2Tbl.substMap
      Sweep.pull2x2Tbl.moveMap
      (nmInsert Sweep.uS2.ordinal () Sweep.pull2x2Tbl.remNodes)
      Sweep.pull2x2Tbl.remRgns) -> Void
droppedStrictUseRejected v =
  let bad = v.noExtraNodeRem
      elS = allElemGet bad (There (There (There (There (There (There (There Here)))))))
  in case elS Refl of
       There (There (There p)) => case p of {}

0 survivingFormalRetargetRejected :
  ValidPullTable Sweep.pull2x2Before [Sweep.pull2x2Cand]
    (MkPullEditTable
      (nmInsert Sweep.uX2.ordinal Sweep.uC12 Sweep.pull2x2Tbl.substMap)
      Sweep.pull2x2Tbl.moveMap
      Sweep.pull2x2Tbl.remNodes
      Sweep.pull2x2Tbl.remRgns) -> Void
survivingFormalRetargetRejected v =
  let fAll = allElemGet v.keepSurvFormalId Here Refl
      (_, substEq) = allElemGet fAll Here
  in absurd substEq

0 unrelatedRgnMoveRejected :
  ValidPullTable Sweep.pull2x2Before [Sweep.pull2x2Cand]
    (MkPullEditTable
      Sweep.pull2x2Tbl.substMap
      (nmInsert Sweep.rRoot2.ordinal Sweep.rBody2 Sweep.pull2x2Tbl.moveMap)
      Sweep.pull2x2Tbl.remNodes
      Sweep.pull2x2Tbl.remRgns) -> Void
unrelatedRgnMoveRejected v =
  let mvEq = allElemGet v.keepSurvRgnHome Here Refl
  in absurd mvEq

0 pull2x2Endpoints :
  (0 v : ValidPullTable Sweep.pull2x2Before [Sweep.pull2x2Cand] Sweep.pull2x2Tbl) ->
  ( map Sweep.siteEndpoint (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl v Sweep.uX2 (InFormal Sweep.rootR2 Here (MkBlockArg Sweep.uX2 Sweep.i64Ty2x2 Borrow) Here Refl)) = singleton (KeptFormal Sweep.rRoot2 Sweep.uX2)
  , map Sweep.siteEndpoint (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl v Sweep.uS2 (InNode Sweep.sNd2 (There (There (There (There (There (There (There Here))))))) Refl)) = singleton (KeptNode Sweep.uS2)
  , map Sweep.siteEndpoint (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl v Sweep.uRet2 (InNode Sweep.tNd2 (There (There (There (There (There (There (There (There (There Here))))))))) Refl)) = singleton (KeptNode Sweep.uRet2)
  , map Sweep.siteEndpoint (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl v Sweep.uA2 (InNode Sweep.aNd2 (There (There (There (There (There (There Here)))))) Refl)) = singleton (KeptNode Sweep.uC12)
  , map Sweep.siteEndpoint (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl v Sweep.uPI2 (InFormal Sweep.bodyR2 (There Here) (MkBlockArg Sweep.uPI2 Sweep.i64Ty2x2 Borrow) Here Refl)) = singleton (KeptNode Sweep.uC02)
  , map Sweep.siteEndpoint (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl v Sweep.uPJ2 (InFormal Sweep.bodyR2 (There Here) (MkBlockArg Sweep.uPJ2 Sweep.i64Ty2x2 Borrow) (There Here) Refl)) = singleton (KeptNode Sweep.uC12)
  , map Sweep.siteEndpoint (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl v Sweep.uB2 (InNode Sweep.bNd2 (There (There (There (There Here)))) Refl)) = singleton (Lost EraseLoweredOp)
  , map Sweep.siteEndpoint (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl v Sweep.uBT2 (InNode Sweep.btNd2 (There (There (There (There (There Here))))) Refl)) = singleton (Lost EraseLoweredOp) )
pull2x2Endpoints _ = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

0 lyingFormalErasedRejected :
  (0 v : ValidPullTable Sweep.pull2x2Before [Sweep.pull2x2Cand] Sweep.pull2x2Tbl) ->
  map Sweep.siteEndpoint (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl v Sweep.uX2 (InFormal Sweep.rootR2 Here (MkBlockArg Sweep.uX2 Sweep.i64Ty2x2 Borrow) Here Refl)) =
    singleton (Lost EraseLoweredOp) -> Void
lyingFormalErasedRejected _ eq = case eq of {}

failing "Mismatch between"
  swappedSameTypeResultRejected :
    {0 plain : List Nat} ->
    {0 cands : All (\c => (Elem c.producer Sweep.pull2x2Before.nodes, classifyPull Sweep.pull2x2Before c.producer = CanFusePull c Refl)) [Sweep.pull2x2Cand]} ->
    {0 valid : ValidPullTable Sweep.pull2x2Before [Sweep.pull2x2Cand] Sweep.pull2x2Tbl} ->
    let swapped = MkFnGraph Sweep.fn2Id "pull2x2" (TSum 0) Sweep.rRoot2
                    [ Sweep.mkConst2x2 Sweep.uE02 Sweep.rRoot2 2, Sweep.mkConst2x2 Sweep.uE12 Sweep.rRoot2 2, Sweep.mkConst2x2 Sweep.uC02 Sweep.rRoot2 0, Sweep.mkConst2x2 Sweep.uC12 Sweep.rRoot2 1
                    , allocatedNode Sweep.uS2 Sweep.i64Ty2x2 Sweep.rRoot2 [Sweep.uX2, Sweep.uC02] (InstAlu AluAdd)
                    , allocatedNode Sweep.uRes2 (TSum 0) Sweep.rRoot2 [Sweep.uC12, Sweep.uX2, Sweep.uS2] (InstCon 0 0 FreshCell)
                    , allocatedNode Sweep.uRet2 (TSum 0) Sweep.rRoot2 [Sweep.uRes2] InstReturn ]
                    [ MkRegionNode Sweep.rRoot2 Nothing RgnFnBody [MkBlockArg Sweep.uX2 Sweep.i64Ty2x2 Borrow] [] [Sweep.uE02, Sweep.uE12, Sweep.uC02, Sweep.uC12, Sweep.uS2, Sweep.uRes2] Sweep.uRet2 ]
    in Rule Nothing PhPostDefunc plain Sweep.pull2x2Before swapped
         (GStep Refl Refl (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl valid) [])
  swappedSameTypeResultRejected =
    PullStep Refl cands IsNonEmpty valid (allPullLaws [Sweep.pull2x2Cand]) (LTESucc LTEZero)

failing "Mismatch between"
  omittedStrictUseAfterRejected :
    {0 plain : List Nat} ->
    {0 cands : All (\c => (Elem c.producer Sweep.pull2x2Before.nodes, classifyPull Sweep.pull2x2Before c.producer = CanFusePull c Refl)) [Sweep.pull2x2Cand]} ->
    {0 valid : ValidPullTable Sweep.pull2x2Before [Sweep.pull2x2Cand] Sweep.pull2x2Tbl} ->
    let dropped = MkFnGraph Sweep.fn2Id "pull2x2" (TSum 0) Sweep.rRoot2
                    [ Sweep.mkConst2x2 Sweep.uE02 Sweep.rRoot2 2, Sweep.mkConst2x2 Sweep.uE12 Sweep.rRoot2 2, Sweep.mkConst2x2 Sweep.uC02 Sweep.rRoot2 0, Sweep.mkConst2x2 Sweep.uC12 Sweep.rRoot2 1
                    , allocatedNode Sweep.uRes2 (TSum 0) Sweep.rRoot2 [Sweep.uX2, Sweep.uC12] (InstCon 0 0 FreshCell)
                    , allocatedNode Sweep.uRet2 (TSum 0) Sweep.rRoot2 [Sweep.uRes2] InstReturn ]
                    [ MkRegionNode Sweep.rRoot2 Nothing RgnFnBody [MkBlockArg Sweep.uX2 Sweep.i64Ty2x2 Borrow] [] [Sweep.uE02, Sweep.uE12, Sweep.uC02, Sweep.uC12, Sweep.uRes2] Sweep.uRet2 ]
    in Rule Nothing PhPostDefunc plain Sweep.pull2x2Before dropped
         (GStep Refl Refl (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl valid) [])
  omittedStrictUseAfterRejected =
    PullStep Refl cands IsNonEmpty valid (allPullLaws [Sweep.pull2x2Cand]) (LTESucc LTEZero)

-- ---------------------------------------------------------------------------
-- 6b. Checked CAF memoization wrap & tail-to-call issuer + controls
-- ---------------------------------------------------------------------------

eqTailCallEdit : (a, b : TailCallEdit) -> Dec (a = b)
eqTailCallEdit (MkTailCallEdit r1 t1 c1 k1 a1) (MkTailCallEdit r2 t2 c2 k2 a2) =
  case decEq r1 r2 of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEq t1 t2 of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => case decEq c1 c2 of
        No bad => No (\case Refl => bad Refl)
        Yes Refl => case decEq k1 k2 of
          No bad => No (\case Refl => bad Refl)
          Yes Refl => case decEq a1 a2 of
            No bad => No (\case Refl => bad Refl)
            Yes Refl => Yes Refl

checkTailLookupGo : (tbl : NatMap TailCallEdit) -> (k : Nat) -> (e : TailCallEdit) ->
                    (res : Maybe TailCallEdit) -> (0 eq : nmLookup k tbl = res) ->
                    Maybe (Subset () (\_ => nmLookup k tbl = Just e))
checkTailLookupGo _ _ _ Nothing _ = Nothing
checkTailLookupGo _ _ e (Just e') eq = case eqTailCallEdit e' e of
  Yes eEq => Just (Element () (trans eq (cong Just eEq)))
  No _    => Nothing

checkTailLookup : (tbl : NatMap TailCallEdit) -> (k : Nat) -> (e : TailCallEdit) ->
                  Maybe (Subset () (\_ => nmLookup k tbl = Just e))
checkTailLookup tbl k e = checkTailLookupGo tbl k e (nmLookup k tbl) Refl

0 liftTailNode : {0 e : TailCallEdit} -> {0 tn : UOpNode} -> {0 rest : List UOpNode} ->
                 Exists (\m => (Elem m rest, m.nodeId = e.termId, m.home = e.rgnId,
                                m.instr = InstTailCall e.callee, m.src = e.args)) ->
                 Exists (\m => (Elem m (tn :: rest), m.nodeId = e.termId, m.home = e.rgnId,
                                m.instr = InstTailCall e.callee, m.src = e.args))
liftTailNode (Evidence m (el, p)) = Evidence m (There el, p)

checkTailInstr : (e : TailCallEdit) -> (tn : UOpNode) -> (0 idEq : tn.nodeId = e.termId) ->
                 (0 hEq : tn.home = e.rgnId) -> (0 sEq : tn.src = e.args) ->
                 (ins : Instruction) -> (0 iEq : tn.instr = ins) ->
                 Maybe (Subset () (\_ => Exists (\m => (Elem m [tn], m.nodeId = e.termId, m.home = e.rgnId,
                                                        m.instr = InstTailCall e.callee, m.src = e.args))))
checkTailInstr e tn idEq hEq sEq (InstTailCall fn) iEq = case decEq fn e.callee of
  Yes fnEq => Just (Element () (Evidence tn (Here, idEq, hEq, trans iEq (cong InstTailCall fnEq), sEq)))
  No _     => Nothing
checkTailInstr _ _ _ _ _ _ _ = Nothing

0 liftHereTail : {0 e : TailCallEdit} -> {0 tn : UOpNode} -> {0 rest : List UOpNode} ->
                 Exists (\m => (Elem m [tn], m.nodeId = e.termId, m.home = e.rgnId,
                                m.instr = InstTailCall e.callee, m.src = e.args)) ->
                 Exists (\m => (Elem m (tn :: rest), m.nodeId = e.termId, m.home = e.rgnId,
                                m.instr = InstTailCall e.callee, m.src = e.args))
liftHereTail (Evidence m (Here, p)) = Evidence m (Here, p)

checkTailNode : (e : TailCallEdit) -> (ns : List UOpNode) ->
                Maybe (Subset () (\_ => Exists (\tn => (Elem tn ns, tn.nodeId = e.termId, tn.home = e.rgnId,
                                                        tn.instr = InstTailCall e.callee, tn.src = e.args))))
checkTailNode _ [] = Nothing
checkTailNode e (tn :: rest) =
  let fallback = map (\(Element () ex) => Element () (liftTailNode ex)) (checkTailNode e rest)
  in case (decEq tn.nodeId e.termId, decEq tn.home e.rgnId, decEq tn.src e.args) of
    (Yes idEq, Yes hEq, Yes sEq) => case checkTailInstr e tn idEq hEq sEq tn.instr Refl of
      Just (Element () ex) => Just (Element () (liftHereTail ex))
      Nothing => fallback
    _ => fallback

checkValidTailEdits : (byTerm, byRgn : NatMap TailCallEdit) -> (edits : List TailCallEdit) -> (before : FnGraph) ->
                      Maybe (Subset () (\_ => ValidTailCallEdits byTerm byRgn edits before))
checkValidTailEdits byTerm byRgn edits before = checkAll0 (\e => do
  Element () hT <- checkTailLookup byTerm e.termId.ordinal e
  Element () hR <- checkTailLookup byRgn e.rgnId.ordinal e
  Element () hN <- checkTailNode e before.nodes
  pure (Element () (hT, hR, hN))) edits

wrapNoTails : {0 plain : List Nat} -> (fg : FnGraph) ->
              (0 noTails : anyList ((== OpTailCall) . (.op)) fg.nodes = False) ->
              Edit Nothing PhPostArrays plain fg
wrapNoTails fg noTails with (fg.rootArgs) proof rEq
  _ | Just [] = case sameSignatureDec (cafWrapGraph fg) fg of
    No _      => keep
    Yes sigEq => Used (cafWrapGraph fg)
                      (CafWrapStep sigEq rEq noTails
                        (cafWrapSteps fg.retTy fg.root (cafWrapNewRoot fg) (cafWrapMId fg) (cafWrapFId fg) (cafWrapRId fg)))
  _ | _ = keep

wrapTailResult : {0 plain : List Nat} -> (fg : FnGraph) ->
                 (byTerm, byRgn : NatMap TailCallEdit) -> (edits : List TailCallEdit) ->
                 (0 ne : NonEmpty edits) ->
                 Edit Nothing PhPostArrays plain fg
wrapTailResult fg byTerm byRgn edits ne =
  case checkValidTailEdits byTerm byRgn edits fg of
    Nothing => keep
    Just (Element () valid) => case sameSignatureDec (tailToCallGraph byTerm byRgn edits fg) fg of
      No _ => keep
      Yes sig1 => case decideBool (anyList ((== OpTailCall) . (.op)) (tailToCallGraph byTerm byRgn edits fg).nodes) of
        IsTrue _ => keep
        IsFalse noTails1 =>
          let 0 r1 = TailToCallStep {plain} {before = fg} {byTerm} {byRgn} {edits}
                       sig1 ne valid (allTailLaws fg.retTy edits)
          in chainEdit (tailToCallGraph byTerm byRgn edits fg) {eqG = Refl} r1 (wrapNoTails (tailToCallGraph byTerm byRgn edits fg) noTails1)

export
wrapPureCaf : {0 plain : List Nat} -> (fg : FnGraph) -> Edit Nothing PhPostArrays plain fg
wrapPureCaf {plain} fg = case decideBool (anyList ((== OpTailCall) . (.op)) fg.nodes) of
  IsFalse noTails => wrapNoTails fg noTails
  IsTrue _ =>
    let edits = runST (\s => do
          nm <- loadNodeTblST {s} fg.nodes
          rm <- loadRgnTblST fg.regions
          kids <- buildChildRgnTblST True fg.regions
          sub <- collectSubtreeRegionsST (regionCapacity fg) kids fg.root
          nextN <- newSTRef (definitionCapacity fg)
          acc <- newSTVec 8
          forEachST sub (\r => whenJustST !(lookupST rm r) (\rn =>
            whenJustST !(lookupST nm rn.term) (\tn => case tn.instr of
              InstTailCall fn => do
                cid <- allotST nextN
                ignore (pushSTVec acc (MkTailCallEdit r tn.nodeId fn cid tn.src))
              _ => pure ())))
          toListSTVec acc)
    in case edits of
      [] => keep
      (e :: es) =>
        let byTerm = foldl (\m, ed => nmInsert ed.termId.ordinal ed m) NLeaf (e :: es)
            byRgn = foldl (\m, ed => nmInsert ed.rgnId.ordinal ed m) NLeaf (e :: es)
        in wrapTailResult fg byTerm byRgn (e :: es) IsNonEmpty

-- Concrete positive & negative CAF-wrap controls
cafDemoIds : (FnId, RegionId, UOpId)
cafDemoIds = (fst (allot emptyBound), fst (allot emptyBound), fst (allot emptyBound))

cafDemoNd : UOpNode
cafDemoNd = (mkTermNode (Builtin.snd (Builtin.snd cafDemoIds)) (Builtin.fst (Builtin.snd cafDemoIds)) [] InstReturn).node

cafDemoBefore : FnGraph
cafDemoBefore =
  MkFnGraph (Builtin.fst cafDemoIds) "caf_demo" TBool (Builtin.fst (Builtin.snd cafDemoIds))
    [cafDemoNd]
    [MkRegionNode (Builtin.fst (Builtin.snd cafDemoIds)) Nothing RgnFnBody [] [] [] (Builtin.snd (Builtin.snd cafDemoIds))]

0 cafDemoEndpoints :
  ( map Sweep.siteEndpoint (cafWrapFate Sweep.cafDemoBefore (Builtin.snd (Builtin.snd Sweep.cafDemoIds)) (InNode Sweep.cafDemoNd Here Refl)) =
      Data.List1.singleton (KeptNode (Builtin.snd (Builtin.snd Sweep.cafDemoIds)))
  , map (mapFst (map Sweep.siteEndpoint . Data.List1.singleton . Survives)) (cafWrapIntros Sweep.cafDemoBefore) =
      [ (Data.List1.singleton (KeptNode (cafWrapMId Sweep.cafDemoBefore)), IntroRewrite)
      , (Data.List1.singleton (KeptNode (cafWrapFId Sweep.cafDemoBefore)), IntroRewrite)
      , (Data.List1.singleton (KeptNode (cafWrapRId Sweep.cafDemoBefore)), IntroRewrite) ] )
cafDemoEndpoints = (Refl, Refl)

failing "Mismatch between"
  forgedCafWrongGraphRejected :
    {0 plain : List Nat} ->
    (0 sig : graphSignature Sweep.cafDemoBefore = graphSignature Sweep.cafDemoBefore) ->
    Rule Nothing PhPostArrays plain Sweep.cafDemoBefore Sweep.cafDemoBefore
      (GStep (cong (.fnId) sig) (cafWrapSameName Sweep.cafDemoBefore) (cafWrapFate Sweep.cafDemoBefore) (cafWrapIntros Sweep.cafDemoBefore))
  forgedCafWrongGraphRejected sig =
    CafWrapStep sig Refl Refl
      (cafWrapSteps Sweep.cafDemoBefore.retTy Sweep.cafDemoBefore.root (cafWrapNewRoot Sweep.cafDemoBefore)
                    (cafWrapMId Sweep.cafDemoBefore) (cafWrapFId Sweep.cafDemoBefore) (cafWrapRId Sweep.cafDemoBefore))

failing "Mismatch between"
  forgedCafNonNullaryRejected :
    {0 plain : List Nat} ->
    let argId = fst (allot emptyBound)
        nonNullary = MkFnGraph (Builtin.fst Sweep.cafDemoIds) "caf_non_nullary" TBool (Builtin.fst (Builtin.snd Sweep.cafDemoIds))
                       [Sweep.cafDemoNd]
                       [MkRegionNode (Builtin.fst (Builtin.snd Sweep.cafDemoIds)) Nothing RgnFnBody [MkBlockArg argId TBool Borrow] [] [] (Builtin.snd (Builtin.snd Sweep.cafDemoIds))]
    in (0 sig : graphSignature (cafWrapGraph nonNullary) = graphSignature nonNullary) ->
       Rule Nothing PhPostArrays plain nonNullary (cafWrapGraph nonNullary)
         (GStep (cong (.fnId) sig) (cafWrapSameName nonNullary) (cafWrapFate nonNullary) (cafWrapIntros nonNullary))
  forgedCafNonNullaryRejected sig =
    CafWrapStep sig Refl Refl
      (cafWrapSteps _ _ _ _ _ _)

failing "Mismatch between"
  forgedCafWithTailCallRejected :
    {0 plain : List Nat} ->
    let tailNd = (mkTermNode (Builtin.snd (Builtin.snd Sweep.cafDemoIds)) (Builtin.fst (Builtin.snd Sweep.cafDemoIds)) [] (InstTailCall (Builtin.fst Sweep.cafDemoIds))).node
        withTail = MkFnGraph (Builtin.fst Sweep.cafDemoIds) "caf_tail" TBool (Builtin.fst (Builtin.snd Sweep.cafDemoIds))
                     [tailNd]
                     [MkRegionNode (Builtin.fst (Builtin.snd Sweep.cafDemoIds)) Nothing RgnFnBody [] [] [] (Builtin.snd (Builtin.snd Sweep.cafDemoIds))]
    in (0 sig : graphSignature (cafWrapGraph withTail) = graphSignature withTail) ->
       Rule Nothing PhPostArrays plain withTail (cafWrapGraph withTail)
         (GStep (cong (.fnId) sig) (cafWrapSameName withTail) (cafWrapFate withTail) (cafWrapIntros withTail))
  forgedCafWithTailCallRejected sig =
    CafWrapStep sig Refl Refl
      (cafWrapSteps _ _ _ _ _ _)

-- ---------------------------------------------------------------------------
-- 7. Simultaneous caller + parameter rewrite algebra
-- ---------------------------------------------------------------------------

public export
0 UnreferencedIn : FnId -> List FnGraph -> Type
UnreferencedIn fn gs = (h : FnGraph) -> Elem h gs -> (n : UOpNode) -> Elem n h.nodes ->
                       (ct : CallTarget) -> directCall n = Just ct -> Not (ct.callee = fn)

public export
data ParamEdit : BlockArg -> List BlockArg -> Type where
  KeepArg : (a : BlockArg) -> ParamEdit a [a]
  DropArg : (a : BlockArg) -> (0 safe : Either (a.argMode = Borrow) (isManagedTy a.argTy = False)) -> ParamEdit a []
  SplitArg : (a : BlockArg) -> (sid : Nat) -> (0 isSum : a.argTy = TSum sid) -> (fields : List BlockArg) ->
             (0 modes : All (\f => f.argMode = a.argMode) fields) -> (0 nonUniq : Not (a.argMode = Unique)) -> ParamEdit a fields
  BorrowArg : (a : BlockArg) -> (0 owned : a.argMode = Owned) -> ParamEdit a [{ argMode := Borrow } a]

public export
data SigPlan : List BlockArg -> List BlockArg -> Type where
  PlanNil : SigPlan [] []
  PlanCons : ParamEdit a bs -> SigPlan as cs -> SigPlan (a :: as) (bs ++ cs)

-- A result change is shared by the definition and every incoming edge.
-- Reconstruct its old observation only in the erased simulation law.
public export
data ResultPlan : Ty -> Ty -> Type where
  KeepResult : ResultPlan t t
  UnboxResult : (sid : Nat) -> (field : Ty) -> ResultPlan (TSum sid) field

public export
0 ResultLayout : List (Nat, List (List Ty)) -> List Nat -> ResultPlan x y -> Type
ResultLayout _ _ KeepResult = ()
ResultLayout sums plain (UnboxResult sid field) =
  (Elem (sid, [[field]]) sums, Elem sid plain, slotElementOk RetainSlot field = True)

public export
0 observeResult : ResultPlan x y -> EvalOutcome -> EvalOutcome
observeResult KeepResult out = out
observeResult (UnboxResult sid _) (OutReturned v h) = OutReturned (TSum sid ** VPlain sid 0 [v]) h
observeResult (UnboxResult _ _) out = out

-- Each removed constructor forwards its single operand. Every other definition
-- keeps its identity, and the reverse inclusion rules out invented sites.
public export
0 ForwardsField : Nat -> FnGraph -> FnGraph -> UOpId -> Type
ForwardsField sid f g u =
  (n : UOpNode ** v : UOpId ** (Elem n f.nodes, n.nodeId = u, n.instr = InstCon sid 0 FreshCell,
                                 n.src = [v], DefIn g v))

export
0 unboxGroup : {0 f, g : FnGraph} -> (0 sid : Nat) ->
               (0 worker : f.retTy = TSum sid) ->
               (0 sameId : g.fnId = f.fnId) -> (0 sameName : g.fnName = f.fnName) ->
               (0 forward : (u : UOpId) -> DefIn f u -> Either (DefIn g u) (ForwardsField sid f g u)) ->
               (0 origin : (v : UOpId) -> DefIn g v -> DefIn f v) -> Group f g
unboxGroup sid worker sameId sameName forward origin = GStep sameId sameName fate []
  where
    0 fate : (u : UOpId) -> DefIn f u -> FateOut g
    fate u atSite = case forward u atSite of
      Left kept => singleton (Survives (MkDefSite u kept))
      Right (_ ** v ** (_, _, _, _, payload)) => singleton (Survives (MkDefSite v payload))

public export
data CallPlan : Type where
  PlanCall : {0 old, new : List BlockArg} -> {0 x, y : Ty} ->
             SigPlan old new -> ResultPlan x y -> CallPlan

public export
CalleePlans : Type
CalleePlans = FnId -> Maybe CallPlan

public export
data SplitField : (0 before, after : FnGraph) -> (0 sid : Nat) -> (0 oldArg : UOpId) ->
                  (0 idx : Nat) -> (0 f : BlockArg) -> (0 newArg : UOpId) -> Type where
  FromProjected : (nd : UOpNode) -> Elem nd after.nodes -> (0 hit : nd.instr = InstField sid 0 idx) ->
                  (0 src : nd.src = [oldArg]) -> (0 ty : nd.ty = f.argTy) -> (0 eq : nd.nodeId = newArg) ->
                  SplitField before after sid oldArg idx f newArg
  FromKnownCon : (nd : UOpNode) -> Elem nd before.nodes -> (0 hit : nd.instr = InstCon sid 0 FreshCell) ->
                 (0 def : nd.nodeId = oldArg) -> (0 src : listNth idx nd.src = Just newArg) ->
                 SplitField before after sid oldArg idx f newArg

public export
data SplitActuals : (0 before, after : FnGraph) -> (0 sid : Nat) -> (0 oldArg : UOpId) ->
                    (0 idx : Nat) -> (0 fields : List BlockArg) -> (0 newArgs : List UOpId) -> Type where
  SANil : SplitActuals before after sid oldArg idx [] []
  SACons : SplitField before after sid oldArg idx f w -> SplitActuals before after sid oldArg (S idx) fs ws ->
           SplitActuals before after sid oldArg idx (f :: fs) (w :: ws)

public export
data ActualsMap : (0 before, after : FnGraph) -> (0 binds : List (UOpId, Ty)) ->
                  (0 old, new : List BlockArg) -> SigPlan old new -> (0 oldArgs, newArgs : List UOpId) -> Type where
  MapNil : ActualsMap before after binds [] [] PlanNil [] []
  MapKeep : ActualsMap before after binds as cs rest us vs ->
            ActualsMap before after binds (a :: as) (a :: cs) (PlanCons (KeepArg a) rest) (u :: us) (u :: vs)
  MapBorrow : ActualsMap before after binds as cs rest us vs ->
              ActualsMap before after binds (a :: as) ({ argMode := Borrow } a :: cs) (PlanCons (BorrowArg a own) rest) (u :: us) (u :: vs)
  MapDrop : (0 tot : TotalDemand before binds u) -> ActualsMap before after binds as cs rest us vs ->
            ActualsMap before after binds (a :: as) cs (PlanCons (DropArg a sd) rest) (u :: us) vs
  MapSplit : SplitActuals before after sid u 0 fs ws -> ActualsMap before after binds as cs rest us vs ->
             ActualsMap before after binds (a :: as) (fs ++ cs) (PlanCons (SplitArg a sid isSum fs ms nu) rest) (u :: us) (ws ++ vs)

public export
directCalls : FnGraph -> List (UOpNode, CallTarget)
directCalls fg = mapMaybe (\n => map (n,) (directCall n)) fg.nodes

public export
0 ReadsPayload : Nat -> Ty -> UOpId -> UOpNode -> Type
ReadsPayload sid field u n = (n.instr = InstField sid 0 0, n.src = [u], n.ty = field)

public export
0 ResultAtCall : ResultPlan x y -> FnGraph -> CallTarget -> UOpNode -> UOpNode -> Type
ResultAtCall KeepResult _ _ n n' = n'.ty = n.ty
ResultAtCall (UnboxResult sid field) caller ct n n' =
  (ct.kind = DirectCall, n.ty = TSum sid, n'.ty = field,
   Exists (\use => (Elem use caller.nodes, ReadsPayload sid field n.nodeId use)),
   All (\use => Elem n.nodeId use.src -> ReadsPayload sid field n.nodeId use) caller.nodes)

public export
data CallsAligned : (0 plans : CalleePlans) -> (0 before, after : FnGraph) ->
                    List (UOpNode, CallTarget) -> List (UOpNode, CallTarget) -> Type where
  CallsNil : CallsAligned plans before after [] []
  CallsKept : (0 none : plans ct.callee = Nothing) -> (0 same : n' = n) ->
              CallsAligned plans before after oldCs newCs -> CallsAligned plans before after ((n, ct) :: oldCs) ((n', ct) :: newCs)
  CallsEdit : (0 entry : plans ct.callee = Just (PlanCall plan result)) ->
              (0 sameId : n'.nodeId = n.nodeId) -> (0 sameHome : n'.home = n.home) ->
              (0 uses : ResultAtCall result before ct n n') ->
              (0 mapped : ActualsMap before after (inScopeAt before n.home n.nodeId) old new plan n.src n'.src) ->
              CallsAligned plans before after oldCs newCs -> CallsAligned plans before after ((n, ct) :: oldCs) ((n', ct) :: newCs)

public export
data PlanValsRel : (0 old, new : List BlockArg) -> SigPlan old new -> List Val -> List Val -> Type where
  PVNil : PlanValsRel [] [] PlanNil [] []
  PVKeep : PlanValsRel as cs rest xs ys -> PlanValsRel (a :: as) (a :: cs) (PlanCons (KeepArg a) rest) (x :: xs) (x :: ys)
  PVBorrow : PlanValsRel as cs rest xs ys -> PlanValsRel (a :: as) ({ argMode := Borrow } a :: cs) (PlanCons (BorrowArg a own) rest) (x :: xs) (x :: ys)
  PVDrop : PlanValsRel as cs rest xs ys -> PlanValsRel (a :: as) cs (PlanCons (DropArg a sd) rest) (x :: xs) ys
  PVSplit : (0 eqTypes : map DPair.fst ws = map (.argTy) fs) -> PlanValsRel as cs rest xs ys ->
            PlanValsRel (a :: as) (fs ++ cs) (PlanCons (SplitArg a sid isSum fs ms nu) rest) ((TSum sid ** VPlain sid 0 ws) :: xs) (ws ++ ys)

public export
noPlans : CalleePlans
noPlans = const Nothing

export
0 noRootNoPlans : (fn : FnId) -> isJust (Sweep.noPlans fn) = True -> Not (Elem fn rs)
noRootNoPlans _ eq = absurd eq

export
0 callsUnplanned : (f : FnGraph) -> CallsAligned Sweep.noPlans f f (directCalls f) (directCalls f)
callsUnplanned f = go (directCalls f)
  where
    0 go : (cs : List (UOpNode, CallTarget)) -> CallsAligned Sweep.noPlans f f cs cs
    go [] = CallsNil
    go ((_, _) :: rest) = CallsKept Refl Refl (go rest)

public export
0 CallRespectsPlans : (0 plans : CalleePlans) -> (0 before, after : FnGraph) -> Type
CallRespectsPlans plans before after =
  Either ((fn : FnId) -> plans fn = Nothing)
         (CallsAligned plans before after (directCalls before) (directCalls after))

public export
data GeneratedWorkerOrigin : (0 before : UIRModule) -> (0 g : FnGraph) -> Type where
  FoldWorkerOrigin : {0 g : FnGraph} ->
                     (0 prodFn, obsFn : FnGraph) -> (0 sid : Nat) ->
                     (0 prodIn : Elem prodFn before.fns) ->
                     (0 obsIn : Elem obsFn before.fns) ->
                     (0 freshId : All (\f => Not (f.fnId = g.fnId)) before.fns) ->
                     (0 prodRet : prodFn.retTy = TSum sid) ->
                     (0 obsRet : g.retTy = obsFn.retTy) ->
                     (0 notSum : (g.retTy == TSum sid) = False) ->
                     (0 noAlloc : NoFreshSumAlloc sid g) ->
                     GeneratedWorkerOrigin before g
  DerivedWorkerOrigin : {0 g : FnGraph} ->
                      (0 ownerFn : FnGraph) ->
                      (0 ownerIn : Elem ownerFn before.fns) ->
                      (0 freshId : All (\f => Not (f.fnId = g.fnId)) before.fns) ->
                      (0 reason : IntroReason) ->
                      GeneratedWorkerOrigin before g

-- ---------------------------------------------------------------------------
-- 7b. Unified multi-function module revision algebra (HQ 16:46 / 17:00 / 17:06 / 17:17 / 17:20 / 17:28 UTC)
-- ---------------------------------------------------------------------------

public export
data Perm : List a -> List a -> Type where
  PermNil   : Perm [] []
  PermSkip  : (0 x : a) -> Perm xs ys -> Perm (x :: xs) (x :: ys)
  PermSwap  : (0 x, y : a) -> (0 xs : List a) -> Perm (x :: y :: xs) (y :: x :: xs)
  PermTrans : Perm xs ys -> Perm ys zs -> Perm xs zs

export
0 permRefl : (0 xs : List a) -> Perm xs xs
permRefl [] = PermNil
permRefl (x :: xs) = PermSkip x (permRefl xs)

export
0 permSym : Perm xs ys -> Perm ys xs
permSym PermNil = PermNil
permSym (PermSkip x p) = PermSkip x (permSym p)
permSym (PermSwap x y xs) = PermSwap y x xs
permSym (PermTrans p q) = PermTrans (permSym q) (permSym p)

export
0 permElem : Perm xs ys -> Elem x xs -> Elem x ys
permElem PermNil el = absurd el
permElem (PermSkip _ _) Here = Here
permElem (PermSkip _ p) (There el) = There (permElem p el)
permElem (PermSwap _ _ _) Here = There Here
permElem (PermSwap _ _ _) (There Here) = Here
permElem (PermSwap _ _ _) (There (There el)) = There (There el)
permElem (PermTrans p q) el = permElem q (permElem p el)

export
0 permElemRev : Perm xs ys -> Elem x ys -> Elem x xs
permElemRev p el = permElem (permSym p) el

public export
data DistinctFnIds : List FnGraph -> Type where
  DFNil  : DistinctFnIds []
  DFCons : {0 f : FnGraph} -> {0 fs : List FnGraph} ->
           (0 fresh : All (\g => Not (g.fnId = f.fnId)) fs) ->
           DistinctFnIds fs -> DistinctFnIds (f :: fs)

0 eqIdSelf : (x : Id space) -> (x == x) = True
eqIdSelf x = UOp.Arena.natEqSelf x.ordinal

0 eqIdFalse : (x, y : Id space) -> Not (x = y) -> (x == y) = False
eqIdFalse x y neq = UOp.Arena.natNeqBoolFalse x.ordinal y.ordinal (\h => neq (ordinalInjective h))

export
0 findUniqueFn : (fs : List FnGraph) -> DistinctFnIds fs -> (f : FnGraph) -> Elem f fs ->
                 (rid : FnId) -> f.fnId = rid -> find (\g => g.fnId == rid) fs = Just f
findUniqueFn [] _ _ el _ _ = absurd el
findUniqueFn (x :: xs) (DFCons _ _) x Here rid eq with (x.fnId == rid) proof cmp
  _ | True  = Refl
  _ | False = absurd (trans (sym (rewrite eq in eqIdSelf rid)) cmp)
findUniqueFn (x :: xs) (DFCons fresh rest) f (There el) rid eq =
  let 0 neq : Not (f.fnId = x.fnId)
      neq = allElemGet fresh el
      0 xNeq : Not (x.fnId = rid)
      xNeq = \h => neq (trans eq (sym h))
      0 xFalse : (x.fnId == rid) = False
      xFalse = eqIdFalse x.fnId rid xNeq
  in rewrite xFalse in findUniqueFn xs rest f el rid eq

public export
record CoupledTransferEdit (0 imports : RustRegistry) (0 p, q : Phase) (0 plain : List Nat)
                           (0 plans : CalleePlans)
                           (0 before, after : UIRModule)
                           (0 lBefore : LinkedProof p imports before)
                           (0 lAfter  : LinkedProof q imports after) where
  constructor MkCoupledTransferEdit
  0 callerBefore   : FnGraph
  0 callerPrePack  : FnGraph
  0 callerAfter    : FnGraph
  0 workerBefore   : FnGraph
  0 workerAfter    : FnGraph
  0 sid            : Nat
  0 beforeSiteId   : UOpId
  0 afterSiteId    : UOpId
  0 distinct       : Not (callerBefore.fnId = workerBefore.fnId)
  0 sameCallerId   : callerAfter.fnId = callerBefore.fnId
  0 sameWorkerId   : workerAfter.fnId = workerBefore.fnId
  0 workerNonRoot  : Not (Elem workerBefore.fnId (forget before.roots))
  0 callerNoPlan   : plans callerBefore.fnId = Nothing
  0 workerNoPlan   : plans workerBefore.fnId = Nothing
  0 callerCallsOk  : CallRespectsPlans plans callerBefore callerAfter
  0 workerCallsOk  : CallRespectsPlans plans workerBefore workerAfter
  0 callerSpecsEq  : RootParamSpecs callerAfter = RootParamSpecs callerBefore
  0 callerRetEq    : callerAfter.retTy = callerBefore.retTy
  0 workerOldRet   : workerBefore.retTy = TSum sid
  0 workerNewRet   : workerAfter.retTy = callerBefore.retTy
  0 workerNotSum   : (workerAfter.retTy == TSum sid) = False
  0 noRebuiltSum   : NoFreshSumAlloc sid workerAfter
  0 observedSite   : (nd : UOpNode ** (Elem nd callerBefore.nodes, nd.nodeId = beforeSiteId,
                                       directCall nd = Just (MkCallTarget DirectCall workerBefore.fnId)))
  0 soleBefore     : All (\fg => All (NoOtherCallToNode workerBefore.fnId callerBefore.fnId beforeSiteId fg) fg.nodes) before.fns
  0 sitePacked     : DensePackedSite callerPrePack callerAfter beforeSiteId afterSiteId
  0 tailSite       : (nd : UOpNode ** (Elem nd callerAfter.nodes, nd.nodeId = afterSiteId,
                                       directCall nd = Just (MkCallTarget TailCall workerBefore.fnId)))
  0 onlyTailAfter  : All (\fg => All (OnlyTailCallToNode workerBefore.fnId fg) fg.nodes) after.fns
  0 callerSteps    : DirectCallerStepProof (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) callerBefore callerAfter

public export
data ModuleEntry : (0 imports : RustRegistry) -> (0 p, q : Phase) -> (0 plain : List Nat) ->
                   (0 plans : CalleePlans) ->
                   (0 before, after : UIRModule) ->
                   (0 lBefore : LinkedProof p imports before) -> (0 lAfter : LinkedProof q imports after) ->
                   (0 bs, as : List FnGraph) -> Type where
  MEKeep : (0 f : FnGraph) ->
           (0 noPlan : plans f.fnId = Nothing) ->
           (0 callsOk : CallRespectsPlans plans f f) ->
           (0 bodyObs : FnModLaw (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) f f) ->
           ModuleEntry imports p q plain plans before after lBefore lAfter [f] [f]
  MECaller : (0 beforeFn, afterFn : FnGraph) ->
             (0 noPlan : plans beforeFn.fnId = Nothing) ->
             (0 sameId : afterFn.fnId = beforeFn.fnId) ->
             (0 sameSpecs : RootParamSpecs afterFn = RootParamSpecs beforeFn) ->
             (0 sameRet : afterFn.retTy = beforeFn.retTy) ->
             (0 callsOk : CallRespectsPlans plans beforeFn afterFn) ->
             (0 bodyObs : FnModLaw (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) beforeFn afterFn) ->
             ModuleEntry imports p q plain plans before after lBefore lAfter [beforeFn] [afterFn]
  MEPlanned : {0 beforeFn, afterFn : FnGraph} ->
              (0 nonRoot : Not (Elem beforeFn.fnId (forget before.roots))) ->
              (0 sameId : afterFn.fnId = beforeFn.fnId) ->
              (0 old, new : List BlockArg) ->
              (0 plan : SigPlan old new) ->
              {0 result : ResultPlan beforeFn.retTy afterFn.retTy} ->
              (0 entry : plans beforeFn.fnId = Just (PlanCall plan result)) ->
              (0 oldArgs : beforeFn.rootArgs = Just old) ->
              (0 newArgs : afterFn.rootArgs = Just new) ->
              (0 layout : ResultLayout before.sums plain result) ->
              (0 sites : Group beforeFn afterFn) ->
              (0 callsOk : CallRespectsPlans plans beforeFn afterFn) ->
              (0 bodyOk : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
                          (xs, ys : List Val) -> PlanValsRel old new plan xs ys ->
                          (h : Heap) -> (0 ent : LegalEntry before plain beforeFn xs h) ->
                          RunsEquiv (\k => runFnWith oracle k before.fns beforeFn xs h)
                                    (\k => observeResult result (runFnWith oracle k after.fns afterFn ys h))) ->
              ModuleEntry imports p q plain plans before after lBefore lAfter [beforeFn] [afterFn]
  MECoupledTransfer : (0 edit : CoupledTransferEdit imports p q plain plans before after lBefore lAfter) ->
                      ModuleEntry imports p q plain plans before after lBefore lAfter
                                  [edit.callerBefore, edit.workerBefore]
                                  [edit.callerAfter, edit.workerAfter]
  MERetire : (0 f : FnGraph) ->
             (0 nonRoot : Not (Elem f.fnId (forget before.roots))) ->
             (0 noPlan : plans f.fnId = Nothing) ->
             (0 dead : UnreferencedIn f.fnId after.fns) ->
             ModuleEntry imports p q plain plans before after lBefore lAfter [f] []
  MEGenerate : (0 g : FnGraph) ->
               (0 nonRoot : Not (Elem g.fnId (forget before.roots))) ->
               (0 noPlan : plans g.fnId = Nothing) ->
               (0 genCallsOk : Either ((fn : FnId) -> plans fn = Nothing)
                                      (All (\(_, ct) => plans ct.callee = Nothing) (directCalls g))) ->
               (0 origin : GeneratedWorkerOrigin before g) ->
               ModuleEntry imports p q plain plans before after lBefore lAfter [] [g]

public export
data ModulePlan : (0 imports : RustRegistry) -> (0 p, q : Phase) -> (0 plain : List Nat) ->
                  (0 plans : CalleePlans) ->
                  (0 before, after : UIRModule) ->
                  (0 lBefore : LinkedProof p imports before) -> (0 lAfter : LinkedProof q imports after) ->
                  (0 bs, as : List FnGraph) -> Type where
  MPNil  : ModulePlan imports p q plain plans before after lBefore lAfter [] []
  MPCons : {0 bs, as, bsRest, asRest : List FnGraph} ->
           (0 entry : ModuleEntry imports p q plain plans before after lBefore lAfter bs as) ->
           (0 rest  : ModulePlan imports p q plain plans before after lBefore lAfter bsRest asRest) ->
           ModulePlan imports p q plain plans before after lBefore lAfter (bs ++ bsRest) (as ++ asRest)

failing "Mismatch between"
  0 keepCannotChangeResult : ResultPlan (TSum 0) TBool
  keepCannotChangeResult = KeepResult

failing "Mismatch between"
  0 otherFieldCannotLicense : ResultLayout [(0, [[TUnit]])] [0] (UnboxResult 0 TBool)
  otherFieldCannotLicense = (Here, Here, Refl)

failing "Mismatch between"
  0 countedCannotLicense : ResultLayout [(0, [[TBool]])] [1] (UnboxResult 0 TBool)
  countedCannotLicense = (Here, Here, Refl)

0 elemAppendSplit : {0 xs, ys : List a} -> Elem x (xs ++ ys) -> Either (Elem x xs) (Elem x ys)
elemAppendSplit {xs = []} el = Right el
elemAppendSplit {xs = _ :: _} Here = Left Here
elemAppendSplit {xs = _ :: _} (There el) = case elemAppendSplit el of
  Left l  => Left (There l)
  Right r => Right r

0 moduleEntryRootIn :
  {0 imports : RustRegistry} -> {0 p, q : Phase} -> {0 plain : List Nat} ->
  {0 plans : CalleePlans} ->
  {0 before, after : UIRModule} ->
  {0 lBefore : LinkedProof p imports before} -> {0 lAfter : LinkedProof q imports after} ->
  {0 bs, as : List FnGraph} ->
  ModuleEntry imports p q plain plans before after lBefore lAfter bs as ->
  (f1 : FnGraph) -> Elem f1 bs -> (rid : FnId) -> f1.fnId = rid -> Elem rid (forget before.roots) ->
  (f2 : FnGraph ** (Elem f2 as, f2.fnId = rid, RootParamSpecs f2 = RootParamSpecs f1, f2.retTy = f1.retTy,
                    FnModLaw (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) f1 f2))
moduleEntryRootIn (MEKeep f _ _ law) f Here rid idEq _ =
  (f ** (Here, idEq, Refl, Refl, law))
moduleEntryRootIn (MEKeep _ _ _ _) _ (There el) _ _ _ = absurd el
moduleEntryRootIn (MECaller bf af _ sameId sameSpecs sameRet _ law) bf Here rid idEq _ =
  (af ** (Here, trans sameId idEq, sameSpecs, sameRet, law))
moduleEntryRootIn (MECaller _ _ _ _ _ _ _ _) _ (There el) _ _ _ = absurd el
moduleEntryRootIn (MEPlanned nonRoot _ _ _ _ _ _ _ _ _ _ _) _ Here rid idEq isRoot =
  absurd (nonRoot (rewrite idEq in isRoot))
moduleEntryRootIn (MEPlanned _ _ _ _ _ _ _ _ _ _ _ _) _ (There el) _ _ _ = absurd el
moduleEntryRootIn (MECoupledTransfer edit) _ Here rid idEq _ =
  (edit.callerAfter ** (Here, trans edit.sameCallerId idEq, edit.callerSpecsEq, edit.callerRetEq, stepProofToFnModLaw edit.callerSteps))
moduleEntryRootIn (MECoupledTransfer edit) _ (There Here) rid idEq isRoot =
  absurd (edit.workerNonRoot (rewrite idEq in isRoot))
moduleEntryRootIn (MECoupledTransfer _) _ (There (There el)) _ _ _ = absurd el
moduleEntryRootIn (MERetire _ nonRoot _ _) _ Here rid idEq isRoot =
  absurd (nonRoot (rewrite idEq in isRoot))
moduleEntryRootIn (MERetire _ _ _ _) _ (There el) _ _ _ = absurd el
moduleEntryRootIn (MEGenerate _ _ _ _ _) _ el _ _ _ = absurd el

0 modulePlanRootIn :
  {0 imports : RustRegistry} -> {0 p, q : Phase} -> {0 plain : List Nat} ->
  {0 plans : CalleePlans} ->
  {0 before, after : UIRModule} ->
  {0 lBefore : LinkedProof p imports before} -> {0 lAfter : LinkedProof q imports after} ->
  {0 bs, as : List FnGraph} ->
  ModulePlan imports p q plain plans before after lBefore lAfter bs as ->
  (f1 : FnGraph) -> Elem f1 bs -> (rid : FnId) -> f1.fnId = rid -> Elem rid (forget before.roots) ->
  (f2 : FnGraph ** (Elem f2 as, f2.fnId = rid, RootParamSpecs f2 = RootParamSpecs f1, f2.retTy = f1.retTy,
                    FnModLaw (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) f1 f2))
modulePlanRootIn MPNil _ el _ _ _ = absurd el
modulePlanRootIn (MPCons {as} entry rest) f1 el rid idEq isRoot = case elemAppendSplit el of
  Right elR =>
    let (f2 ** (elA, eq2, sp2, rt2, law)) = modulePlanRootIn rest f1 elR rid idEq isRoot
    in (f2 ** (elemAppendRight as elA, eq2, sp2, rt2, law))
  Left elL =>
    let (f2 ** (elA, eq2, sp2, rt2, law)) = moduleEntryRootIn entry f1 elL rid idEq isRoot
    in (f2 ** (elemAppendLeft elA, eq2, sp2, rt2, law))

export
0 moduleStepRootMatch :
  {0 imports : RustRegistry} -> {0 p, q : Phase} -> {0 plain : List Nat} ->
  {0 plans : CalleePlans} ->
  {0 before, after : UIRModule} ->
  {0 lBefore : LinkedProof p imports before} -> {0 lAfter : LinkedProof q imports after} ->
  {0 bFns, aFns : List FnGraph} ->
  (0 rootsInBefore : All (\rid => Exists (\f => (Elem f before.fns, f.fnId = rid))) (forget before.roots)) ->
  (0 uniqBefore : DistinctFnIds before.fns) ->
  (0 uniqAfter : DistinctFnIds after.fns) ->
  (0 beforePart : Perm bFns before.fns) ->
  (0 afterPart : Perm aFns after.fns) ->
  (0 plan : ModulePlan imports p q plain plans before after lBefore lAfter bFns aFns) ->
  (rid : FnId) -> (0 isRoot : Elem rid (forget before.roots)) ->
  (f1 : FnGraph ** f2 : FnGraph **
    ( find (\g => g.fnId == rid) before.fns = Just f1
    , find (\g => g.fnId == rid) after.fns = Just f2
    , RootParamSpecs f2 = RootParamSpecs f1
    , f2.retTy = f1.retTy
    , Elem f1 before.fns
    , FnModLaw (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) f1 f2 ))
moduleStepRootMatch rootsInBefore uniqBefore uniqAfter beforePart afterPart plan rid isRoot =
  let 0 Evidence f1 (el1, id1) = allElemGet rootsInBefore isRoot
      0 el1B = permElemRev beforePart el1
      0 (f2 ** (el2A, id2, spEq, rtEq, law)) = modulePlanRootIn plan f1 el1B rid id1 isRoot
      0 el2 = permElem afterPart el2A
      0 hit1 = findUniqueFn before.fns uniqBefore f1 el1 rid id1
      0 hit2 = findUniqueFn after.fns uniqAfter f2 el2 rid id2
  in (f1 ** f2 ** (hit1, hit2, spEq, rtEq, el1, law))

export
0 moduleStepObs :
  {0 imports : RustRegistry} -> {0 p, q : Phase} -> {0 plain : List Nat} ->
  {0 plans : CalleePlans} ->
  {0 before, after : UIRModule} ->
  {0 lBefore : LinkedProof p imports before} -> {0 lAfter : LinkedProof q imports after} ->
  {0 bFns, aFns : List FnGraph} ->
  (0 rootsInBefore : All (\rid => Exists (\f => (Elem f before.fns, f.fnId = rid))) (forget before.roots)) ->
  (0 uniqBefore : DistinctFnIds before.fns) ->
  (0 uniqAfter : DistinctFnIds after.fns) ->
  (0 beforePart : Perm bFns before.fns) ->
  (0 afterPart : Perm aFns after.fns) ->
  (0 plan : ModulePlan imports p q plain plans before after lBefore lAfter bFns aFns) ->
  LinkedModuleObs (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter)
moduleStepObs rootsInBefore uniqBefore uniqAfter beforePart afterPart plan rid isRoot =
  let 0 (f1 ** f2 ** (hit1, hit2, _, _, el1, law)) =
        moduleStepRootMatch rootsInBefore uniqBefore uniqAfter beforePart afterPart plan rid isRoot
  in rewrite hit1 in rewrite hit2 in
     fnModLawToRootObs {m1 = MkLinkedMod {plain} before lBefore} {m2 = MkLinkedMod {plain} after lAfter} el1 law

export
0 moduleStepRootAbi :
  {0 imports : RustRegistry} -> {0 p, q : Phase} -> {0 plain : List Nat} ->
  {0 plans : CalleePlans} ->
  {0 before, after : UIRModule} ->
  {0 lBefore : LinkedProof p imports before} -> {0 lAfter : LinkedProof q imports after} ->
  {0 bFns, aFns : List FnGraph} ->
  (0 rootsInBefore : All (\rid => Exists (\f => (Elem f before.fns, f.fnId = rid))) (forget before.roots)) ->
  (0 uniqBefore : DistinctFnIds before.fns) ->
  (0 uniqAfter : DistinctFnIds after.fns) ->
  (0 beforePart : Perm bFns before.fns) ->
  (0 afterPart : Perm aFns after.fns) ->
  (0 plan : ModulePlan imports p q plain plans before after lBefore lAfter bFns aFns) ->
  (rid : FnId) -> (0 isRoot : Elem rid (forget before.roots)) ->
  (f1 : FnGraph ** f2 : FnGraph **
    ( find (\g => g.fnId == rid) before.fns = Just f1
    , find (\g => g.fnId == rid) after.fns = Just f2
    , RootParamSpecs f2 = RootParamSpecs f1
    , f2.retTy = f1.retTy ))
moduleStepRootAbi rootsInBefore uniqBefore uniqAfter beforePart afterPart plan rid isRoot =
  let 0 (f1 ** f2 ** (hit1, hit2, spEq, rtEq, _, _)) =
        moduleStepRootMatch rootsInBefore uniqBefore uniqAfter beforePart afterPart plan rid isRoot
  in (f1 ** f2 ** (hit1, hit2, spEq, rtEq))

data Sweep : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) ->
             (0 stable, task : FnGraph -> Type) -> (0 input, rest, rev : List FnGraph) -> Type where
  Begin : Sweep place p plain a b xs xs []
  Kept : (0 prev : Sweep place p plain a b xs (f :: fs) acc) -> (0 reason : Verdict (a f) (b f)) -> Sweep place p plain a b xs fs (f :: acc)
  Changed : (0 prev : Sweep place p plain a b xs (f :: fs) acc) -> (0 job : b f) ->
            {0 group : Group f g} -> (0 rule : Rule place p plain f g group) -> Sweep place p plain a b xs fs (g :: acc)

export
defuncIdle : UIRModule -> Bool
defuncIdle m = null m.closures && allList (allList (closedTys DefuncTypes.Functions) . snd) m.sums && allList ready m.fns
  where
    settled : RegionNode -> Bool
    settled r = case r.kind of RgnLambda => False; RgnMemo => null r.args; RgnFnBody => not (anyList (\a => a.argMode == Owned) r.args); _ => True
    ready : FnGraph -> Bool
    ready f = allList settled f.regions && packedSource f && allClosed DefuncTypes.Functions f && allList (allowedInPhase PhPostDefunc . (.op)) f.nodes

export
arrayWork : FnGraph -> Maybe (Nat, List UOpId)
arrayWork f = scan f.nodes 0 0 []
  where
    scan : List UOpNode -> Nat -> Nat -> List UOpId -> Maybe (Nat, List UOpId)
    scan [] b r us = case (min b r, us) of (0, []) => Nothing; job => Just job
    scan (n :: ns) b r us = case n.op of
      OpArrayBuild => scan ns (S b) r us
      OpArrayIndex => scan ns b (S r) us
      OpExchange => scan ns b r (n.nodeId :: us)
      OpArrayUpdate => scan ns b r (n.nodeId :: us)
      _ => scan ns b r us

public export
0 PhaseStep : Maybe LayoutTable -> Phase -> Phase -> UIRModule -> UIRModule -> Type
PhaseStep Nothing  PhPreDefunc  PhPostDefunc _ after = defuncIdle after = True
PhaseStep Nothing  PhPostDefunc PhPostArrays _ after = allList (Data.Maybe.isNothing . Sweep.arrayWork) after.fns = True
PhaseStep (Just _) PhPostArrays PhPostMemory b after = (after.sums = b.sums, after.closures = [])
PhaseStep (Just _) PhPostMemory PhPostTRMC   b after = (after.sums = b.sums, after.closures = [])
PhaseStep (Just _) PhPostTRMC   PhPostFrames b after = (after.sums = b.sums, after.closures = [])
PhaseStep _        p            q            _ _     = p = q

-- The only projection available to this stage is the one carrying
-- the field read, materialization and return simulation above.
export
simplifyAfterArrays : (hw : HwTarget) -> (cfg : OptNotesConfig) -> (m : UIRModule) ->
                      Either RewriteError (Simplified hw cfg m)
simplifyAfterArrays hw cfg m =
  let plain = copied hw m
      head : FnGraph -> Maybe FnGraph
      head f = case project plain f of
        Just (Used g _) => Just g
        _ => Nothing
  in rewriteRows hw cfg m plain head

export
data Revision : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : SourceGraph hw imports) ->
                (0 pl0, pl1 : Maybe LayoutTable) -> (0 p, q : Phase) -> (0 before, after : UIRModule) -> Type where
  Still : (0 linked : LinkedProof p imports m) -> Revision src pl pl p p m m
  Pruned : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} ->
    {0 r : BodyRevision (\_ => ()) m.fns} ->
    (0 input : LinkedProof PhPostDefunc imports m) ->
    (0 exact : pruneDispatch m = Right r) ->
    (0 checked : LinkedProof PhPostDefunc imports (revisedModule m r)) ->
    Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (revisedModule m r)
  SplitColumns : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} ->
    {0 edits : BodyRevision (\_ => ()) m.fns} -> {0 stats : SoAStats} -> {0 deltas : EditDeltas} ->
    (0 prior : LinkedProof PhPostDefunc imports m) ->
    (0 exact : unboxColumns hw m = Right (edits, stats, deltas)) ->
    (0 checked : LinkedProof PhPostDefunc imports (revisedModule m edits)) ->
    Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (revisedModule m edits)
  LiftedFunctions : {0 src : SourceGraph hw imports} -> {0 out : ClosedImage} -> {0 stats : DefuncStats} ->
    {0 p : Program PhPostDefunc imports} -> (0 exact : liftFunctions src.input = Right (out, stats)) ->
    (0 opened : programModule p = installClosed src.input.mod out) ->
    Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod (programModule p)
  ClosedDelays : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 out : ClosedImage} ->
    (0 prior : LinkedProof PhPostArrays imports m) ->
    (0 exact : closeSuspensions hw m = Right out) ->
    (0 checked : LinkedProof PhPostArrays imports (installClosed m out)) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays m (installClosed m out)
  WriterWorkers : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} ->
    (0 prior : LinkedProof PhPostArrays imports m) ->
    (0 checked : LinkedProof PhPostArrays imports (lowerStringWriters m).written) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays m (lowerStringWriters m).written
  InlineImage : {0 src : SourceGraph hw imports} -> {0 cfg : OptNotesConfig} ->
    {0 p : Program PhPostDefunc imports} -> {0 d : Demands} -> {0 done : Inlined imports p.roots} ->
    (0 observed : demandProgram d = programModule p) ->
    (0 exact : runInlining cfg p d observed = Right done) ->
    Revision src Nothing Nothing PhPostDefunc PhPostDefunc (programModule p) done.inlinedModule
  Simplification : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 cfg : OptNotesConfig} ->
    {0 done : Simplified hw cfg m} -> (0 input : LinkedProof PhPostArrays imports m) ->
    (0 exact : simplifyAfterArrays hw cfg m = Right done) ->
    (0 checked : LinkedProof PhPostArrays imports done.simplified) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays m done.simplified
  Allocated : {0 src : SourceGraph hw imports} -> {0 d : Demands} -> {0 table : LayoutTable} ->
    {0 cfg : OptNotesConfig} -> {0 protect : FnId -> Bool} -> {0 fs : List FnGraph} ->
    {0 stats : MemoryStats} -> {0 notes : List OptNote} ->
    (0 prior : LinkedProof PhPostArrays imports (demandProgram d)) ->
    (0 exact : allocateRowsWithNotes imports cfg protect table d = Right (fs, stats, notes)) ->
    (0 checked : LinkedProof PhPostMemory imports (ownedGraph d fs)) ->
    (0 unique : checkUniquenessPromises (ownedGraph d fs) checked = Right ()) ->
    (0 paid : Charged table (demandProgram d).roots (linkedSignatures checked) fs) ->
    Revision src (Just table) (Just table) PhPostArrays PhPostMemory (demandProgram d) (ownedGraph d fs)
  LoopWorkers : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 table : LayoutTable} ->
    {0 cfg : OptNotesConfig} -> {0 entries, result : List FnGraph} -> {0 end : Bound Functions} ->
    {0 stats : TailStats} -> {0 notes : List OptNote} ->
    (0 input : LinkedProof PhPostMemory imports m) ->
    (0 exact : runTailPassWithNotes cfg table m = Right (entries, end, stats, notes)) ->
    (0 checked : LinkedProof PhPostTRMC imports (loopGraph m end entries)) ->
    (0 lowered : lowerCountedLoops table (loopGraph m end entries) = Right result) ->
    (0 valid : LinkedProof PhPostTRMC imports (loopGraph m end result)) ->
    Revision src (Just table) (Just table) PhPostMemory PhPostTRMC m (loopGraph m end result)
  Framed : {0 src : SourceGraph hw imports} -> {0 table : LayoutTable} -> {0 m, out : UIRModule} ->
    (0 prior : LinkedProof PhPostTRMC imports m) ->
    (0 credits : Counted table (linkedSignatures prior) m) ->
    (0 loans : FrameLoans table (linkedSignatures prior) m credits out) ->
    (0 checked : LinkedProof PhPostFrames imports out) -> (0 paid : FrameReceipt checked loans) ->
    Revision src (Just table) (Just table) PhPostTRMC PhPostFrames m out
  ReusedCells : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} ->
    {0 table : LayoutTable} -> {0 r : BodyRevision NoShallow m.fns} ->
    (0 input : LinkedProof PhPostMemory imports m) ->
    (0 paid : Charged table m.roots (linkedSignatures input) m.fns) ->
    (0 exact : runDropSpecAndExpandReuse table m paid = Right r) ->
    (0 checked : LinkedProof PhPostMemory imports (revisedModule m r)) ->
    (0 balanced : (checkSpecializations table m input paid r checked).fst = Right ()) ->
    Revision src (Just table) (Just table) PhPostMemory PhPostMemory m (revisedModule m r)
  CarrierImage : (0 linkedBefore : LinkedProof PhPostDefunc imports x) ->
                 (0 linkedAfter : LinkedProof PhPostDefunc imports y) ->
                 (0 step : CarrierStep x y) ->
                 Revision src Nothing Nothing PhPostDefunc PhPostDefunc x y
  Chain : (0 left : Revision src pl0 pl1 p q x y) -> (0 right : Revision src pl1 pl2 q r y z) -> Revision src pl0 pl2 p r x z
  Bodies : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 rev : List FnGraph} ->
           (0 linked : LinkedProof p imports m) -> (0 trace : Sweep pl p (plainAt pl hw m) a b m.fns [] rev) ->
           Revision src pl pl p p m (MkUIRModule m.roots m.nextFn m.sums m.closures (reverse rev))
  ModuleStep : {0 src : SourceGraph hw imports} -> {0 before, after : UIRModule} ->
               {0 bFns, aFns : List FnGraph} ->
               (0 phaseOk : PhaseStep pl p q before after) ->
               (0 linkedBefore : LinkedProof p imports before) ->
               (0 linkedAfter : LinkedProof q imports after) ->
               (0 plans : CalleePlans) ->
               (0 noRootPlan : (fn : FnId) -> isJust (plans fn) = True -> Not (Elem fn (forget before.roots))) ->
               (0 sameRoots : after.roots = before.roots) ->
               (0 rootsInBefore : All (\rid => Exists (\f => (Elem f before.fns, f.fnId = rid))) (forget before.roots)) ->
               (0 uniqBefore : DistinctFnIds before.fns) ->
               (0 uniqAfter : DistinctFnIds after.fns) ->
               (0 beforePart : Perm bFns before.fns) ->
               (0 afterPart : Perm aFns after.fns) ->
               (0 plan : ModulePlan imports p q (plainAt pl hw before) plans before after linkedBefore linkedAfter bFns aFns) ->
               Revision src pl pl p q before after
  NoClosures : (0 src : SourceGraph hw imports) -> (0 idle : defuncIdle src.input.mod = True) ->
               Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod src.input.mod
  NoPulls : {0 m : UIRModule} -> (0 linked : LinkedProof PhPostDefunc imports m) ->
            (0 idle : allList (Data.Maybe.isNothing . Sweep.arrayWork) m.fns = True) -> Revision src Nothing Nothing PhPostDefunc PhPostArrays m m
  CompleteArrays : {0 src : SourceGraph hw imports} -> {0 before, after : UIRModule} ->
                   (0 prev : Revision src Nothing Nothing PhPostDefunc PhPostDefunc before after) ->
                   (0 done : ArrayPhaseComplete after) ->
                   Revision src Nothing Nothing PhPostDefunc PhPostArrays before after
  CrossLayout : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 layouts : LayoutTable} ->
                (0 cfg : OptNotesConfig) -> (0 notes : List OptNote) ->
                (0 linked : LinkedProof PhPostArrays imports m) ->
                (0 exact : computeLayoutsWithNotesForImage src.product cfg m hw = Right (layouts, notes)) ->
                Revision src Nothing (Just layouts) PhPostArrays PhPostArrays m m
  PromoteStatic : {0 src : SourceGraph hw imports} -> {0 before, after : UIRModule} ->
                  (0 allowed : NatMap ()) ->
                  (0 linkedBefore : LinkedProof PhPostArrays imports before) ->
                  (0 linkedAfter : LinkedProof PhPostArrays imports after) ->
                  (0 sameRoots : after.roots = before.roots) ->
                  (0 sameNext : after.nextFn = before.nextFn) ->
                  (0 sameSums : after.sums = before.sums) ->
                  (0 sameClosures : after.closures = before.closures) ->
                  (0 sumsOk : ClosedPromoSums before allowed) ->
                  (0 fnsOk : All2 (FnPromoProof allowed) before.fns after.fns) ->
                  (0 stepLaw : StaticPromoteStepLaw) ->
                  Revision src Nothing Nothing PhPostArrays PhPostArrays before after

export
0 revisionRoots : {0 x, y : UIRModule} -> Revision src pl0 pl1 p q x y -> y.roots = x.roots
revisionRoots (Still _) = Refl
revisionRoots (Pruned {m=MkUIRModule _ _ _ _ _} _ _ _) = Refl
revisionRoots (SplitColumns {m=MkUIRModule _ _ _ _ _} _ _ _) = Refl
revisionRoots (LiftedFunctions {p} _ opened) = cong (.roots) opened
revisionRoots (ClosedDelays _ _ _) = Refl
revisionRoots (WriterWorkers {m} _ _) = writerRoots (lowerStringWriters m)
revisionRoots (InlineImage {p} {done} _ _) = trans (inlineRoots done) (sym (programRoots p))
revisionRoots (Simplification {done} _ _ _) = simplifiedRoots done
revisionRoots (Allocated _ _ _ _ _) = Refl
revisionRoots (LoopWorkers _ _ _ _ _) = Refl
revisionRoots (Framed _ _ loans _ _) = frameRoots loans
revisionRoots (ReusedCells {m=MkUIRModule _ _ _ _ _} _ _ _ _ _) = Refl
revisionRoots (CarrierImage _ _ step) = carrierRoots step
revisionRoots (Chain l r) = trans (revisionRoots r) (revisionRoots l)
revisionRoots (Bodies _ _) = Refl
revisionRoots (ModuleStep _ _ _ _ _ same _ _ _ _ _ _) = same
revisionRoots (NoClosures _ _) = Refl
revisionRoots (NoPulls _ _) = Refl
revisionRoots (CompleteArrays prev _) = revisionRoots prev
revisionRoots (CrossLayout _ _ _ _) = Refl
revisionRoots (PromoteStatic _ _ _ sameRoots _ _ _ _ _ _) = sameRoots

export
0 pruneRevision : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} ->
    {0 r : BodyRevision (\_ => ()) m.fns} ->
    (0 input : LinkedProof PhPostDefunc imports m) ->
    (0 exact : pruneDispatch m = Right r) ->
    (0 checked : LinkedProof PhPostDefunc imports (revisedModule m r)) ->
    Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (revisedModule m r)
pruneRevision = Pruned

export
0 columnRevision : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} ->
    {0 edits : BodyRevision (\_ => ()) m.fns} -> {0 stats : SoAStats} -> {0 deltas : EditDeltas} ->
    (0 prior : LinkedProof PhPostDefunc imports m) ->
    (0 exact : unboxColumns hw m = Right (edits, stats, deltas)) ->
    (0 checked : LinkedProof PhPostDefunc imports (revisedModule m edits)) ->
    Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (revisedModule m edits)
columnRevision = SplitColumns

export
0 functionRevision : {0 src : SourceGraph hw imports} -> {0 out : ClosedImage} -> {0 stats : DefuncStats} ->
    {0 p : Program PhPostDefunc imports} -> (0 exact : liftFunctions src.input = Right (out, stats)) ->
    (0 opened : programModule p = installClosed src.input.mod out) ->
    Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod (programModule p)
functionRevision = LiftedFunctions

export
0 delayRevision : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 out : ClosedImage} ->
    (0 prior : LinkedProof PhPostArrays imports m) ->
    (0 exact : closeSuspensions hw m = Right out) ->
    (0 checked : LinkedProof PhPostArrays imports (installClosed m out)) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays m (installClosed m out)
delayRevision = ClosedDelays

export
0 writerRevision : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} ->
    (0 prior : LinkedProof PhPostArrays imports m) ->
    (0 checked : LinkedProof PhPostArrays imports (lowerStringWriters m).written) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays m (lowerStringWriters m).written
writerRevision = WriterWorkers

export
0 inlineRevision : {0 src : SourceGraph hw imports} -> {0 cfg : OptNotesConfig} ->
    {0 p : Program PhPostDefunc imports} -> {0 d : Demands} -> {0 done : Inlined imports p.roots} ->
    (0 observed : demandProgram d = programModule p) ->
    (0 exact : runInlining cfg p d observed = Right done) ->
    Revision src Nothing Nothing PhPostDefunc PhPostDefunc (programModule p) done.inlinedModule
inlineRevision = InlineImage

export
0 rewriteRevision : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 cfg : OptNotesConfig} ->
    {0 done : Simplified hw cfg m} -> (0 input : LinkedProof PhPostArrays imports m) ->
    (0 exact : simplifyAfterArrays hw cfg m = Right done) ->
    (0 checked : LinkedProof PhPostArrays imports done.simplified) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays m done.simplified
rewriteRevision = Simplification

export
0 allocationRevision : {0 src : SourceGraph hw imports} -> {0 d : Demands} -> {0 table : LayoutTable} ->
    {0 cfg : OptNotesConfig} -> {0 protect : FnId -> Bool} -> {0 fs : List FnGraph} ->
    {0 stats : MemoryStats} -> {0 notes : List OptNote} ->
    (0 prior : LinkedProof PhPostArrays imports (demandProgram d)) ->
    (0 exact : allocateRowsWithNotes imports cfg protect table d = Right (fs, stats, notes)) ->
    (0 checked : LinkedProof PhPostMemory imports (ownedGraph d fs)) ->
    (0 unique : checkUniquenessPromises (ownedGraph d fs) checked = Right ()) ->
    (0 paid : Charged table (demandProgram d).roots (linkedSignatures checked) fs) ->
    Revision src (Just table) (Just table) PhPostArrays PhPostMemory (demandProgram d) (ownedGraph d fs)
allocationRevision = Allocated

export
0 loopRevision : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 table : LayoutTable} ->
    {0 cfg : OptNotesConfig} -> {0 entries, result : List FnGraph} -> {0 end : Bound Functions} ->
    {0 stats : TailStats} -> {0 notes : List OptNote} ->
    (0 input : LinkedProof PhPostMemory imports m) ->
    (0 exact : runTailPassWithNotes cfg table m = Right (entries, end, stats, notes)) ->
    (0 checked : LinkedProof PhPostTRMC imports (loopGraph m end entries)) ->
    (0 lowered : lowerCountedLoops table (loopGraph m end entries) = Right result) ->
    (0 valid : LinkedProof PhPostTRMC imports (loopGraph m end result)) ->
    Revision src (Just table) (Just table) PhPostMemory PhPostTRMC m (loopGraph m end result)
loopRevision = LoopWorkers

export
0 frameRevision : {0 src : SourceGraph hw imports} -> {0 table : LayoutTable} -> {0 m, out : UIRModule} ->
    (0 prior : LinkedProof PhPostTRMC imports m) ->
    (0 credits : Counted table (linkedSignatures prior) m) ->
    (0 loans : FrameLoans table (linkedSignatures prior) m credits out) ->
    (0 checked : LinkedProof PhPostFrames imports out) -> (0 paid : FrameReceipt checked loans) ->
    Revision src (Just table) (Just table) PhPostTRMC PhPostFrames m out
frameRevision = Framed

export
0 cellRevision : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} ->
    {0 table : LayoutTable} -> {0 r : BodyRevision NoShallow m.fns} ->
    (0 input : LinkedProof PhPostMemory imports m) ->
    (0 paid : Charged table m.roots (linkedSignatures input) m.fns) ->
    (0 exact : runDropSpecAndExpandReuse table m paid = Right r) ->
    (0 checked : LinkedProof PhPostMemory imports (revisedModule m r)) ->
    (0 balanced : (checkSpecializations table m input paid r checked).fst = Right ()) ->
    Revision src (Just table) (Just table) PhPostMemory PhPostMemory m (revisedModule m r)
cellRevision = ReusedCells

export
0 carrierRevision : {0 src : SourceGraph hw imports} ->
                    (0 linkedBefore : LinkedProof PhPostDefunc imports x) ->
                    (0 linkedAfter : LinkedProof PhPostDefunc imports y) ->
                    (0 step : CarrierStep x y) ->
                    Revision src Nothing Nothing PhPostDefunc PhPostDefunc x y
carrierRevision = CarrierImage

export
0 promoteStaticRevision :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : SourceGraph hw imports} ->
  {0 before, after : UIRModule} -> {0 allowed : NatMap ()} ->
  (0 linkedBefore : LinkedProof PhPostArrays imports before) ->
  (0 linkedAfter : LinkedProof PhPostArrays imports after) ->
  (0 sameRoots : after.roots = before.roots) ->
  (0 sameNext : after.nextFn = before.nextFn) ->
  (0 sameSums : after.sums = before.sums) ->
  (0 sameClosures : after.closures = before.closures) ->
  (0 sumsOk : ClosedPromoSums before allowed) ->
  (0 fnsOk : All2 (FnPromoProof allowed) before.fns after.fns) ->
  Revision src Nothing Nothing PhPostArrays PhPostArrays before after
promoteStaticRevision linkedBefore linkedAfter sameRoots sameNext sameSums sameClosures sumsOk fnsOk =
  PromoteStatic allowed linkedBefore linkedAfter sameRoots sameNext sameSums sameClosures sumsOk fnsOk staticPromoteStepLaw

export
0 alreadyClosed : (src : SourceGraph hw imports) -> defuncIdle src.input.mod = True ->
                  out = src.input.mod -> Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod out
alreadyClosed src idle Refl = NoClosures src idle

export
0 noArrayWork : (m : UIRModule) -> (0 linked : LinkedProof PhPostDefunc imports m) ->
                allList (Data.Maybe.isNothing . Sweep.arrayWork) m.fns = True -> Revision src Nothing Nothing PhPostDefunc PhPostArrays m m
noArrayWork m linked idle = NoPulls linked idle

export
0 completeArrays : {0 src : SourceGraph hw imports} -> {0 before, after : UIRModule} ->
                   (0 _ : Revision src Nothing Nothing PhPostDefunc PhPostDefunc before after) ->
                   (0 _ : ArrayPhaseComplete after) ->
                   Revision src Nothing Nothing PhPostDefunc PhPostArrays before after
completeArrays = CompleteArrays

export
0 commitModuleStep : {0 src : SourceGraph hw imports} -> {0 before, after : UIRModule} ->
                     {0 bFns, aFns : List FnGraph} ->
                     (0 phaseOk : PhaseStep pl p q before after) ->
                     (0 linkedBefore : LinkedProof p imports before) ->
                     (0 linkedAfter : LinkedProof q imports after) ->
                     (0 plans : CalleePlans) ->
                     (0 noRootPlan : (fn : FnId) -> isJust (plans fn) = True -> Not (Elem fn (forget before.roots))) ->
                     (0 sameRoots : after.roots = before.roots) ->
                     (0 rootsInBefore : All (\rid => Exists (\f => (Elem f before.fns, f.fnId = rid))) (forget before.roots)) ->
                     (0 uniqBefore : DistinctFnIds before.fns) ->
                     (0 uniqAfter : DistinctFnIds after.fns) ->
                     (0 beforePart : Perm bFns before.fns) ->
                     (0 afterPart : Perm aFns after.fns) ->
                     (0 plan : ModulePlan imports p q (plainAt pl hw before) plans before after linkedBefore linkedAfter bFns aFns) ->
                     Revision src pl pl p q before after
commitModuleStep = ModuleStep

export
0 unchanged : (0 linked : LinkedProof p imports m) -> Revision src pl pl p p m m
unchanged = Still

export
0 compose : (0 _ : Revision src pl0 pl1 p q x y) -> (0 _ : Revision src pl1 pl2 q r y z) -> Revision src pl0 pl2 p r x z
compose = Chain

export
0 crossLayout : {0 hw : HwTarget} -> {0 src : SourceGraph hw imports} -> {0 m : UIRModule} ->
                (0 cfg : OptNotesConfig) -> (0 layouts : LayoutTable) -> (0 notes : List OptNote) ->
                (0 linked : LinkedProof PhPostArrays imports m) ->
                (0 exact : computeLayoutsWithNotesForImage src.product cfg m hw = Right (layouts, notes)) ->
                Revision src Nothing (Just layouts) PhPostArrays PhPostArrays m m
crossLayout cfg _ notes = CrossLayout cfg notes

export
data Completed : (0 src : SourceGraph hw imports) -> (0 place : Maybe LayoutTable) -> (0 p : Phase) -> (0 input : UIRModule) -> Type where
  Closed : (out : UIRModule) -> (0 evidence : Revision src place place p p input out) -> Completed src place p input

export
output : Completed src place p input -> UIRModule
output (Closed out _) = out

export
0 evidence : (c : Completed src place p input) -> Revision src place place p p input (output c)
evidence (Closed _ rev) = rev

export
sweep : {0 stable, task : FnGraph -> Type} -> (0 src : SourceGraph hw imports) -> (0 place : Maybe LayoutTable) ->
        (0 p : Phase) -> (input : UIRModule) -> (0 linked : LinkedProof p imports input) ->
        (decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
        (worker : (f : FnGraph) -> task f -> ST s (Edit place p (plainAt place hw input) f)) ->
        (changed : FnId -> ST s ()) -> ST s (Completed src place p input)
sweep {hw} {stable} {task} src place p input linked decide worker changed = walk False input.fns [] Begin
  where
    walk : (dirty : Bool) -> (fs, acc : List FnGraph) ->
           (0 trace : Sweep place p (plainAt place hw input) stable task input.fns fs acc) ->
           ST s (Completed src place p input)
    walk False [] _ _ = pure (Closed input (Still linked))
    walk True [] acc trace = pure (Closed (MkUIRModule input.roots input.nextFn input.sums input.closures (reverse acc)) (Bodies linked trace))
    walk dirty (f :: fs) acc trace = decide f >>= \case
      Reuse why => walk dirty fs (f :: acc) (Kept trace (Reuse why))
      Run job => worker f job >>= \case
        Same => walk dirty fs (f :: acc) (Kept trace (Run job))
        Used g rule => changed f.fnId >> walk True fs (g :: acc) (Changed trace job rule)

-- ---------------------------------------------------------------------------
-- 8. Array-phase completion sweep (returns generic `r` -> 0 extra graph exports!)
-- ---------------------------------------------------------------------------

public export
data ArrayFnDone : (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  FnDoneSame : (muts : List UOpId) -> (0 done : FnArrayComplete f muts) ->
               ArrayFnDone plain f
  FnDoneEdit : (after : FnGraph) -> {0 grp : Group f after} ->
               (0 rule : Rule Nothing PhPostDefunc plain f after grp) ->
               (muts : List UOpId) -> (0 done : FnArrayComplete after muts) ->
               ArrayFnDone plain f

export
chainFnDone : {0 f, g : FnGraph} -> {0 g1 : Group f g} ->
              (gLive : FnGraph) -> {0 eqG : gLive = g} ->
              (0 first : Rule Nothing PhPostDefunc plain f g g1) ->
              ArrayFnDone plain g -> ArrayFnDone plain f
chainFnDone gLive {eqG = Refl} first (FnDoneSame muts done) =
  FnDoneEdit gLive first muts done
chainFnDone _ first (FnDoneEdit h second muts done) =
  FnDoneEdit h (RSeq first second) muts done

export
data CompletedArrays : (0 src : SourceGraph hw imports) -> (0 input : UIRModule) -> Type where
  ClosedArrays : (out : UIRModule) ->
                 (0 rev : Revision src Nothing Nothing PhPostDefunc PhPostArrays input out) ->
                 CompletedArrays src input

export
withCompletedArrays : CompletedArrays src input ->
                      ((out : UIRModule) -> (0 rev : Revision src Nothing Nothing PhPostDefunc PhPostArrays input out) -> r) -> r
withCompletedArrays (ClosedArrays out rev) k = k out rev

export
sweepArraysST : (0 src : SourceGraph hw imports) -> (input : UIRModule) ->
                (0 linked : LinkedProof PhPostDefunc imports input) ->
                (worker : (f : FnGraph) -> ST s (Either PullLookupError (ArrayFnDone (plainAt Nothing hw input) f))) ->
                ST s (Either PullLookupError (CompletedArrays src input))
sweepArraysST {hw} src input linked worker = walk input.fns [] [] Begin []
  where
    walk : (fs, acc : List FnGraph) -> (mutsAcc : List (FnId, List UOpId)) ->
           (0 trace : Sweep Nothing PhPostDefunc (plainAt Nothing hw input) (\_ => ()) (\_ => ()) input.fns fs acc) ->
           (0 doneAcc : All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) mutsAcc, FnArrayComplete fg ms))) acc) ->
           ST s (Either PullLookupError (CompletedArrays src input))
    walk [] acc mutsAcc trace doneAcc =
      finish (reverse acc) Refl
      where
        0 revAll : All p xs -> All p ys -> All p (reverseOnto ys xs)
        revAll [] ys = ys
        revAll (px :: pxs) ys = revAll pxs (px :: ys)

        finish : (outFns : List FnGraph) -> (0 eqFns : outFns = reverse acc) ->
                 ST s (Either PullLookupError (CompletedArrays src input))
        finish outFns eqFns =
          let 0 prev : Revision src Nothing Nothing PhPostDefunc PhPostDefunc input
                         (MkUIRModule input.roots input.nextFn input.sums input.closures outFns)
              prev = replace {p = \fs => Revision src Nothing Nothing PhPostDefunc PhPostDefunc input
                                           (MkUIRModule input.roots input.nextFn input.sums input.closures fs)}
                             (sym eqFns) (Bodies linked trace)
              0 doneOut : All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) mutsAcc, FnArrayComplete fg ms))) outFns
              doneOut = replace {p = All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) mutsAcc, FnArrayComplete fg ms)))}
                                (sym eqFns) (revAll doneAcc [])
              0 complete : ArrayPhaseComplete (MkUIRModule input.roots input.nextFn input.sums input.closures outFns)
              complete = MkArrayPhaseComplete mutsAcc doneOut
          in pure (Right (ClosedArrays (MkUIRModule input.roots input.nextFn input.sums input.closures outFns)
                                       (CompleteArrays prev complete)))
    walk (f :: fs) acc mutsAcc trace doneAcc = do
      Right res <- worker f | Left err => pure (Left err)
      case res of
        FnDoneSame muts ok =>
          walk fs (f :: acc) ((f.fnId, muts) :: mutsAcc) (Kept trace (Run ()))
               ((muts ** (Here, ok)) :: mapAllThere doneAcc)
        FnDoneEdit g rule muts ok =>
          walk fs (g :: acc) ((g.fnId, muts) :: mutsAcc) (Changed trace () rule)
               ((muts ** (Here, ok)) :: mapAllThere doneAcc)
      where
        0 mapAllThere : {0 hd : (FnId, List UOpId)} ->
                        All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) mutsAcc, FnArrayComplete fg ms))) xs ->
                        All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) (hd :: mutsAcc), FnArrayComplete fg ms))) xs
        mapAllThere [] = []
        mapAllThere ((ms ** (el, ok)) :: rest) = (ms ** (There el, ok)) :: mapAllThere rest
