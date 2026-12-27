-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep

import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Equality
import Front
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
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

public export
data Verdict : (0 stable, task : Type) -> Type where
  Reuse : (0 why : stable) -> Verdict stable task
  Run : task -> Verdict stable task

export
planned : (job : Maybe a) -> Verdict (job = Nothing) a
planned Nothing = Reuse Refl
planned (Just work) = Run work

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
  export
  0 resolveFate : Group before after -> (u : UOpId) -> DefIn before u -> FateOut after
  resolveFate (GId Refl) u el = singleton (Survives (MkDefSite u el))
  resolveFate (GStep _ _ fate _) u el = fate u el
  resolveFate (GChain g1 g2) u el = stepFate g2 (resolveFate g1 u el)

  export
  0 stepOneFate : Group mid after -> SiteOutcome mid -> FateOut after
  stepOneFate _ (Erased r) = singleton (Erased r)
  stepOneFate g2 (Survives (MkDefSite w el)) = resolveFate g2 w el

  export
  0 stepFate : Group mid after -> FateOut mid -> FateOut after
  stepFate g2 outs = concatMapL1 (stepOneFate g2) outs

export
0 resolveIntros : Group before after -> List (FateOut after, IntroReason)
resolveIntros (GId _) = []
resolveIntros (GStep _ _ _ is) = map (\(s, why) => (singleton (Survives s), why)) is
resolveIntros (GChain g1 g2) = map (mapFst (stepFate g2)) (resolveIntros g1) ++ resolveIntros g2

export
0 resolveEndpoints : Group before after -> (u : UOpId) -> DefIn before u -> List1 Endpoint
resolveEndpoints g u el = map siteEndpoint (resolveFate g u el)

export
0 resolveIntroEndpoints : Group before after -> List (List1 Endpoint, IntroReason)
resolveIntroEndpoints g = map (mapFst (map siteEndpoint)) (resolveIntros g)

export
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
-- 2. Pure Refl-reducing monad & balanced AVL NatMap
-- ---------------------------------------------------------------------------

public export
record Pure (a : Type) where
  constructor MkPure
  runPure : a

public export
Functor Pure where
  map f (MkPure x) = MkPure (f x)

public export
Applicative Pure where
  pure = MkPure
  MkPure f <*> MkPure x = MkPure (f x)

public export
Monad Pure where
  MkPure x >>= k = k x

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
nmBalance : Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmBalance k v l r =
  let hl = nmHeight l
      hr = nmHeight r
  in if hl > S hr
       then case l of
              NBin _ lk lv ll lr =>
                if nmHeight ll >= nmHeight lr
                  then nmNode lk lv ll (nmNode k v lr r)
                  else case lr of
                         NBin _ lrk lrv lrl lrr =>
                           nmNode lrk lrv (nmNode lk lv ll lrl) (nmNode k v lrr r)
                         NLeaf => nmNode k v l r
              NLeaf => nmNode k v l r
     else if hr > S hl
       then case r of
              NBin _ rk rv rl rr =>
                if nmHeight rr >= nmHeight rl
                  then nmNode rk rv (nmNode k v l rl) rr
                  else case rl of
                         NBin _ rlk rlv rll rlr =>
                           nmNode rlk rlv (nmNode k v l rll) (nmNode rk rv rlr rr)
                         NLeaf => nmNode k v l r
              NLeaf => nmNode k v l r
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

public export
isBuildOp : (o : Op) -> Dec (o = OpArrayBuild)
isBuildOp OpArrayBuild = Yes Refl
isBuildOp OpConst = No (\case Refl impossible)
isBuildOp OpAlu = No (\case Refl impossible)
isBuildOp OpCast = No (\case Refl impossible)
isBuildOp OpWhere = No (\case Refl impossible)
isBuildOp OpJump = No (\case Refl impossible)
isBuildOp OpSwitch = No (\case Refl impossible)
isBuildOp OpReturn = No (\case Refl impossible)
isBuildOp OpCall = No (\case Refl impossible)
isBuildOp OpTailCall = No (\case Refl impossible)
isBuildOp OpGuard = No (\case Refl impossible)
isBuildOp OpCrash = No (\case Refl impossible)
isBuildOp OpCon = No (\case Refl impossible)
isBuildOp OpField = No (\case Refl impossible)
isBuildOp OpTag = No (\case Refl impossible)
isBuildOp OpLambda = No (\case Refl impossible)
isBuildOp OpApply = No (\case Refl impossible)
isBuildOp OpMemoDelay = No (\case Refl impossible)
isBuildOp OpMemoForce = No (\case Refl impossible)
isBuildOp OpArrayIndex = No (\case Refl impossible)
isBuildOp OpArrayView = No (\case Refl impossible)
isBuildOp OpRange = No (\case Refl impossible)
isBuildOp OpReduce = No (\case Refl impossible)
isBuildOp OpSync = No (\case Refl impossible)
isBuildOp OpAlloc = No (\case Refl impossible)
isBuildOp OpLoad = No (\case Refl impossible)
isBuildOp OpStore = No (\case Refl impossible)
isBuildOp OpExchange = No (\case Refl impossible)
isBuildOp OpArrayUpdate = No (\case Refl impossible)
isBuildOp OpShuffle = No (\case Refl impossible)
isBuildOp OpDup = No (\case Refl impossible)
isBuildOp OpDrop = No (\case Refl impossible)
isBuildOp OpIsUnique = No (\case Refl impossible)
isBuildOp OpReset = No (\case Refl impossible)
isBuildOp OpReuse = No (\case Refl impossible)
isBuildOp OpHole = No (\case Refl impossible)
isBuildOp OpFrameOp = No (\case Refl impossible)
isBuildOp OpExtCall = No (\case Refl impossible)

public export
extentLiteralVal : UOpNode -> Maybe Integer
extentLiteralVal nd = case nd.instr of
  InstConst (CBits W64 Signed raw) => Just (interpBits W64 Signed raw)
  _ => Nothing

public export
fitsExtentsM : {0 mo : Type -> Type} -> Monad mo =>
               (UOpId -> mo (Maybe Integer)) -> Integer -> List UOpId -> mo Bool
fitsExtentsM _ capacity [] = pure (capacity > 0)
fitsExtentsM upper capacity (u :: us) = do
  Just k <- upper u | Nothing => pure False
  if k < 0 then pure False
    else if k == 0 then pure True
    else if k > capacity then pure False
    else fitsExtentsM upper (capacity `div` k) us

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
record PullLookup (mo : Type -> Type) where
  constructor MkPullLookup
  findNode    : UOpId -> mo (Maybe UOpNode)
  findRegion  : RegionId -> mo (Maybe RegionNode)
  useCount    : UOpId -> mo Nat
  findIndex   : UOpId -> mo (Maybe UOpNode)
  sameNonRep  : RegionId -> RegionId -> mo Bool
  lookupBound : UOpId -> mo (Maybe UOpId)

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

public export
indexedPullLookup : PurePullIndex -> PullLookup Pure
indexedPullLookup idx = MkPullLookup
  (\u => MkPure (nmLookup u.ordinal idx.nodeMap))
  (\r => MkPure (nmLookup r.ordinal idx.rgnMap))
  (\u => MkPure (fromMaybe 0 (nmLookup u.ordinal idx.useMap)))
  (\u => MkPure (nmLookup u.ordinal idx.idxMap))
  (\c, p => MkPure (sameOrOuterNonRepeatingFrom idx.rgnMap idx.rgnCount c p))
  (\u => MkPure (nmLookup u.ordinal idx.boundMap))

public export
pullLiteralM : {0 mo : Type -> Type} -> Monad mo => PullLookup mo -> UOpId -> mo (Maybe Integer)
pullLiteralM lk u = map (>>= extentLiteralVal) (lk.findNode u)

public export
pullUpperM : {0 mo : Type -> Type} -> Monad mo => PullLookup mo -> UOpId -> mo (Maybe Integer)
pullUpperM lk u = do
  mb <- lk.lookupBound u
  case mb of
    Just len => map (map (subtract 1)) (pullLiteralM lk len)
    Nothing => do
      mnd <- lk.findNode u
      case mnd of
        Nothing => pure Nothing
        Just nd => case nd.instr of
          InstGuard g _ _ => case guardCondition g nd.src of
            Just (Guarded _ (SignedSliceWithin _ len) _) => pullLiteralM lk len
            _ => pure Nothing
          _ => pure (extentLiteralVal nd)

public export
pullBindingM : {0 mo : Type -> Type} -> Monad mo => PullLookup mo -> UOpId -> UOpId -> UOpId -> mo (Maybe (UOpId, UOpId))
pullBindingM lk p i e = do
  bound <- lk.lookupBound i
  if bound == Just e
    then pure (Just (p, i))
    else do
      Just k <- pullLiteralM lk e | Nothing => pure Nothing
      ok <- case bound of
              Just len => map (maybe False (<= k)) (pullUpperM lk len)
              Nothing  => map (maybe False (\v => 0 <= v && v < k)) (pullLiteralM lk i)
      pure (if ok then Just (p, i) else Nothing)

public export
pullBindAxesM : {0 mo : Type -> Type} -> Monad mo => PullLookup mo -> Nat ->
                List UOpId -> List UOpId -> List UOpId -> mo (Maybe (List (UOpId, UOpId)))
pullBindAxesM _ Z [] [] [] = pure (Just [])
pullBindAxesM lk (S rk) (p :: ps) (i :: is) (e :: es) = do
  Just pair <- pullBindingM lk p i e | Nothing => pure Nothing
  map (map (pair ::)) (pullBindAxesM lk rk ps is es)
pullBindAxesM _ _ _ _ _ = pure Nothing

public export
decidePullM : {0 mo : Type -> Type} -> Monad mo => PullLookup mo -> (prod : UOpNode) -> mo (PullDecision prod)
decidePullM lk prod = do
  let InstArrayBuild rank rid = prod.instr | _ => pure (MustKeepPull ResidualNoIndexConsumer)
  uCnt <- lk.useCount prod.nodeId
  if uCnt /= 1
    then pure (MustKeepPull (ResidualMultiUse uCnt))
    else do
      Just c <- lk.findIndex prod.nodeId | Nothing => pure (MustKeepPull ResidualNoIndexConsumer)
      let (OpArrayIndex, p :: args) = (c.op, c.src) | _ => pure (MustKeepPull ResidualNoIndexConsumer)
      if p /= prod.nodeId
        then pure (MustKeepPull ResidualNoIndexConsumer)
        else do
          sameHome <- lk.sameNonRep c.home prod.home
          if not sameHome
            then pure (MustKeepPull ResidualRepeatingOrUnrelatedHome)
            else do
              Just body <- lk.findRegion rid | Nothing => pure (PullMalformed (ErrMissingBuildBody prod.nodeId rid))
              let ([], []) = (body.stmts, body.decls) | _ => pure (MustKeepPull ResidualNonEmptyBody)
              Just term <- lk.findNode body.term | Nothing => pure (PullMalformed (ErrMissingBuildTerm prod.nodeId rid body.term))
              let (InstReturn, [v]) = (term.instr, term.src) | _ => pure (MustKeepPull ResidualNonReturnTerm)
              immOk <- if isManagedTy c.ty
                         then map (maybe False isImmortalVal) (lk.findNode v)
                         else pure True
              if not immOk
                then pure (MustKeepPull ResidualManagedNonImmortal)
                else do
                  fits <- fitsExtentsM (pullUpperM lk) (denseArrayLimit rank (tySize c.ty)) prod.src
                  if not fits
                    then pure (MustKeepPull ResidualExtentUnproven)
                    else do
                      mb <- pullBindAxesM lk rank body.params args prod.src
                      case mb of
                        Nothing       => pure (MustKeepPull ResidualAxisUnbound)
                        Just bindings => pure (CanFusePull (MkPullCandidate c prod body term v bindings) Refl)

public export
classifyPullFrom : PurePullIndex -> (prod : UOpNode) -> PullDecision prod
classifyPullFrom idx prod = (decidePullM (indexedPullLookup idx) prod).runPure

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
-- 4. Multi-rank PullDenseLaw directly over UOp.Eval public exports
--    (note: Prelude.Types.getAt is `export`, so `slotAgree` links listGetAt to slotOf
--     pending A1 EVAL-491 exposing public export listGetAt / stateAtAllocArray)
-- ---------------------------------------------------------------------------

public export
prodNat : Vect rank Nat -> Nat
prodNat [] = 1
prodNat (k :: ks) = k * prodNat ks

public export
flatOffset : (extents, coords : Vect rank Nat) -> Nat
flatOffset [] [] = 0
flatOffset (_ :: ks) (i :: is) = i * prodNat ks + flatOffset ks is

public export
data AllLT : Vect rank Nat -> Vect rank Nat -> Type where
  AllLTNil  : AllLT [] []
  AllLTCons : {0 i, k : Nat} -> LT i k -> AllLT is ks -> AllLT (i :: is) (k :: ks)

public export
buildFrom : (start, cnt : Nat) -> (Nat -> List a) -> List a
buildFrom _ Z _ = []
buildFrom start (S k) f = f start ++ buildFrom (S start) k f

public export
buildRowMajor : (extents : Vect rank Nat) -> (body : Vect rank Nat -> Value e) -> List (Value e)
buildRowMajor [] body = [body []]
buildRowMajor (k :: ks) body = buildFrom 0 k (\i => buildRowMajor ks (\is => body (i :: is)))

public export
listLen : List a -> Nat
listLen [] = 0
listLen (_ :: xs) = S (listLen xs)

public export
listGetAt : Nat -> List a -> Maybe a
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

-- Closed semantic rule algebra tied to fixed operational bisimulation (`FnObsEquiv`)
-- or proved-once `PullDenseLaw`.
export
data Rule : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) ->
            (0 before, after : FnGraph) -> (0 sites : Group before after) -> Type where
  RSeq : (0 first : Rule place p plain f mid g1) ->
         (0 second : Rule place p plain mid h g2) ->
         Rule place p plain f h (GChain g1 g2)
  Head : {0 args : List BlockArg} -> (0 params : args = [MkBlockArg x TBool a, MkBlockArg y TBool b]) ->
         (0 apart : nub [x,y,u,v,t] = [x,y,u,v,t]) -> (0 storage : elem sid plain = True) ->
         (0 box : readNode u (TSum sid) r [x,y] (InstCon sid cid FreshCell) = Right con) ->
         (0 read : readNode v TBool r [u] (InstField sid cid 0) = Right field) ->
         (0 give : readNode t TUnit r [v] InstReturn = Right ret) ->
         (0 boxId : con.nodeId = u) -> (0 readId : field.nodeId = v) -> (0 giveId : ret.nodeId = t) ->
         (0 law : HeadSteps sid cid con field ret (mkTermNode t r [x] InstReturn).node) ->
         Rule Nothing PhPostArrays plain
              (MkFnGraph fn name TBool r [con,field,ret] [MkRegionNode r Nothing RgnFnBody args [] [u,v] t])
              (MkFnGraph fn name TBool r [(mkTermNode t r [x] InstReturn).node] [MkRegionNode r Nothing RgnFnBody args [] [] t])
              (GStep Refl Refl headFate [])
  PullStep : {0 ps : List PullCandidate} -> {0 tbl : PullEditTable} ->
             (0 sig : graphSignature (pullApplyGraph tbl before) = graphSignature before) ->
             (0 cands : All (\c => (Elem c.producer before.nodes, classifyPull before c.producer = CanFusePull c Refl)) ps) ->
             (0 nonEmpty : NonEmpty ps) ->
             (0 valid : ValidPullTable before ps tbl) ->
             (0 laws : All PullCandidateLaw ps) ->
             (0 shrinks : LT (countBuilds (pullApplyGraph tbl before)) (countBuilds before)) ->
             Rule Nothing PhPostDefunc plain before (pullApplyGraph tbl before)
               (GStep (cong (.fnId) sig) (pullApplySameName tbl before) (pullExactFate before tbl valid) [])
  RSemStep : (0 pre : LocalPre place) ->
             (0 sig : graphSignature after = graphSignature before) ->
             (0 sites : Group before after) ->
             (0 law : FnObsEquiv plain before after) ->
             Rule place p plain before after sites

export
data Edit : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  Same : Edit place p plain f
  Used : (g : FnGraph) -> {0 group : Group f g} -> (0 paid : Rule place p plain f g group) -> Edit place p plain f

export keep : Edit place p plain f; keep = Same
export offer : (g : FnGraph) -> {0 group : Group f g} -> (0 paid : Rule place p plain f g group) -> Edit place p plain f; offer = Used

export
0 ruleGroup : {0 grp : Group before after} -> Rule place p plain before after grp -> Group before after
ruleGroup _ = grp

export
0 localRule : (0 pre : LocalPre place) ->
              (0 sig : graphSignature after = graphSignature before) ->
              (0 sameName : after.fnName = before.fnName) ->
              (0 fate : (u : UOpId) -> DefIn before u -> FateOut after) ->
              (0 intros : List (DefSite after, IntroReason)) ->
              (0 law : FnObsEquiv plain before after) ->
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
             (0 law : FnObsEquiv plain before after) ->
             Edit place p plain before
applyLocal after pre sig sameName fate intros law =
  Used after (localRule pre sig sameName fate intros law)

export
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

export
bindEdit : {0 f : FnGraph} -> (fLive : FnGraph) -> {0 eqF : fLive = f} ->
           Edit place p plain f ->
           ((g : FnGraph) -> Edit place p plain g) ->
           Edit place p plain f
bindEdit fLive {eqF = Refl} Same k = k fLive
bindEdit _ (Used g first) k = chainEdit g {eqG = Refl} first (k g)

export
bindEditST : {0 f : FnGraph} -> (fLive : FnGraph) -> {0 eqF : fLive = f} ->
             Edit place p plain f ->
             ((g : FnGraph) -> ST s (Edit place p plain g)) ->
             ST s (Edit place p plain f)
bindEditST fLive {eqF = Refl} Same k = k fLive
bindEditST _ (Used g first) k = map (chainEdit g {eqG = Refl} first) (k g)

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
  Yes Refl <- pure (decEq [i,j,z,first,second,p,q] [u,v,t,x,y,u,v]) | No _ => Nothing
  Yes Refl <- pure (decEq [region,h,k,l] [r,r,r,r]) | No _ => Nothing
  Yes Refl <- pure (decEq [s,s',c] [sid,sid,cid]) | No _ => Nothing
  Yes apart <- pure (decEq (nub [x,y,u,v,t]) [x,y,u,v,t]) | No _ => Nothing
  IsTrue ok <- pure (decideBool (elem sid plain)) | IsFalse _ => Nothing
  let 0 bEq = exact (allocatedNode u (TSum sid) r [x,y] (InstCon sid cid FreshCell)) box
      0 rEq = exact (allocatedNode v TBool r [u] (InstField sid cid 0)) read
      0 gEq = exact (mkTermNode t r [v] InstReturn).node give
      0 steps : HeadSteps sid cid con field ret (mkTermNode t r [x] InstReturn).node =
        rewrite bEq in rewrite rEq in rewrite gEq in headSteps sid cid r x y u v t
  pure (Used (MkFnGraph fn name TBool r [(mkTermNode t r [x] InstReturn).node]
               [MkRegionNode r Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [] t])
             (Head {fn} {name} {a} {b} Refl apart ok box read give
                   (cong (.nodeId) (sym bEq)) (cong (.nodeId) (sym rEq)) (cong (.nodeId) (sym gEq)) steps))
project _ _ = Nothing

-- ---------------------------------------------------------------------------
-- 6. Single-pass ST pull-fusion engine producing licensed PullStep / ArrayPhaseComplete
-- ---------------------------------------------------------------------------

decEqOwnership : (a, b : OwnershipMode) -> Dec (a = b)
decEqOwnership a b = case sameOwnership a b of
  EYes eq    => Yes eq
  ENo contra => No contra

decEqParams : (xs, ys : List (Ty, OwnershipMode)) -> Dec (xs = ys)
decEqParams [] [] = Yes Refl
decEqParams [] (_ :: _) = No (\case Refl impossible)
decEqParams (_ :: _) [] = No (\case Refl impossible)
decEqParams ((t1, m1) :: xs) ((t2, m2) :: ys) =
  case decEqTy t1 t2 of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEqOwnership m1 m2 of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => case decEqParams xs ys of
        No bad => No (\case Refl => bad Refl)
        Yes Refl => Yes Refl

public export
sameSignatureDec : (a, b : FnGraph) -> Dec (graphSignature a = graphSignature b)
sameSignatureDec a b =
  case decEq a.fnId b.fnId of
    No bad => No (\eq => bad (cong (.fnId) eq))
    Yes idEq => case decEqParams a.params b.params of
      No bad => No (\eq => bad (cong (.params) eq))
      Yes psEq => case decEqTy a.retTy b.retTy of
        No bad => No (\eq => bad (cong (.retTy) eq))
        Yes retEq => Yes (mkEq idEq psEq retEq)
  where
    0 mkEq : {0 s1, s2 : FnSig} -> s1.fnId = s2.fnId -> s1.params = s2.params -> s1.retTy = s2.retTy -> s1 = s2
    mkEq {s1 = MkFnSig _ _ _} {s2 = MkFnSig _ _ _} Refl Refl Refl = Refl

public export
lteNotLt : LTE a Z -> LT b a -> Void
lteNotLt LTEZero lt = absurd lt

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

lookupElemInMap : DecEq a => (xs : List a) -> (a -> Nat) -> NatMap (Subset a (\y => Elem y xs)) -> (x : a) -> Maybe (Elem x xs)
lookupElemInMap _ keyOf tbl x = do
  Element y el <- nmLookup (keyOf x) tbl
  Yes Refl <- pure (decEq y x) | No _ => Nothing
  pure el

indexNodesDefMap : (0 fg : FnGraph) -> (ns : List UOpNode) -> (0 sub : All (\nd => Elem nd fg.nodes) ns) ->
                   NatMap (Subset UOpId (DefIn fg)) -> NatMap (Subset UOpId (DefIn fg))
indexNodesDefMap _ [] [] acc = acc
indexNodesDefMap fg (nd :: rest) (el :: subRest) acc =
  indexNodesDefMap fg rest subRest (nmInsert nd.nodeId.ordinal (Element nd.nodeId (InNode nd el Refl)) acc)

indexArgsDefMap : (0 fg : FnGraph) -> (0 r : RegionNode) -> (0 rIn : Elem r fg.regions) ->
                  (as : List BlockArg) -> (0 sub : All (\a => Elem a r.args) as) ->
                  NatMap (Subset UOpId (DefIn fg)) -> NatMap (Subset UOpId (DefIn fg))
indexArgsDefMap _ _ _ [] [] acc = acc
indexArgsDefMap fg r rIn (a :: rest) (el :: subRest) acc =
  indexArgsDefMap fg r rIn rest subRest (nmInsert a.argId.ordinal (Element a.argId (InFormal r rIn a el Refl)) acc)

indexRgnsDefMap : (0 fg : FnGraph) -> (rs : List RegionNode) -> (0 sub : All (\r => Elem r fg.regions) rs) ->
                  NatMap (Subset UOpId (DefIn fg)) -> NatMap (Subset UOpId (DefIn fg))
indexRgnsDefMap _ [] [] acc = acc
indexRgnsDefMap fg (r :: rest) (rEl :: subRest) acc =
  indexRgnsDefMap fg rest subRest (indexArgsDefMap fg r rEl r.args (allElemSelf r.args) acc)

indexAfterDefs : (after : FnGraph) -> NatMap (Subset UOpId (DefIn after))
indexAfterDefs after =
  indexRgnsDefMap after after.regions (allElemSelf after.regions)
    (indexNodesDefMap after after.nodes (allElemSelf after.nodes) NLeaf)

checkAll0 : ((x : a) -> Maybe (Subset () (\_ => p x))) -> (xs : List a) -> Maybe (Subset () (\_ => All p xs))
checkAll0 _ [] = Just (Element () [])
checkAll0 f (x :: xs) = do
  Element () px <- f x
  Element () ps <- checkAll0 f xs
  pure (Element () (px :: ps))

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
              Yes _  => map (\el => Element () (\_ => el)) (lookupElemInMap (candRetiredNodes cands) (.ordinal) retNMap nd.nodeId)) before.nodes
  Element () rRem <- maybe (Left (ErrPullTableInvalid "extra removed region")) Right $
            checkAll0 (\rn => case decEq (isRemRgn tbl rn.rgnId) True of
              No bad => Just (Element () (\eq => absurd (bad eq)))
              Yes _  => map (\el => Element () (\_ => el)) (lookupElemInMap (candRetiredRgns cands) (.ordinal) retRMap rn.rgnId)) before.regions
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
            checkAll0 (\kv => do
              Element u d <- nmLookup (Builtin.snd kv).ordinal afterDefMap
              Yes Refl <- pure (decEq u (Builtin.snd kv)) | No _ => Nothing
              pure (Element () (replace {p = \g => DefIn g (Builtin.snd kv)} eqAfter d))) (nmToList tbl.substMap)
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

0 allElemSelf : (xs : List a) -> All (\x => Elem x xs) xs
allElemSelf [] = []
allElemSelf (x :: xs) = Here :: shiftAll (allElemSelf xs)
  where
    0 shiftAll : All (\y => Elem y ys) zs -> All (\y => Elem y (x :: ys)) zs
    shiftAll [] = []
    shiftAll (p :: ps) = There p :: shiftAll ps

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
  in case isBuildOp nd.op of
    Yes _ => scanBuild fg0 idx nd el (classifyPullFrom idx nd) Refl tailRes
    No neq => case tailRes of
      ScanErr err => ScanErr err
      ScanFuse cs ne => ScanFuse cs ne
      ScanKeep ms ks mutPs => case decEq (isArrayMutation nd) True of
        Yes _ => ScanKeep (nd.nodeId :: ms) ((\eq => absurd (neq eq)) :: ks) ((\_ => Here) :: liftMutAll mutPs)
        No bad => ScanKeep ms ((\eq => absurd (neq eq)) :: ks) ((\meq => absurd (bad meq)) :: mutPs)

0 nonEmptyMap : {0 xs : List a} -> {0 f : a -> b} -> NonEmpty xs -> NonEmpty (map f xs)
nonEmptyMap IsNonEmpty = IsNonEmpty

0 toCandAll : {0 fg0 : FnGraph} -> (fs : List (VerifiedPull fg0 (buildPullIndex fg0))) ->
              All (\c => (Elem c.producer fg0.nodes, classifyPull fg0 c.producer = CanFusePull c Refl)) (map (.cand) fs)
toCandAll [] = []
toCandAll (MkVerifiedPull _ mem dec :: rest) = (mem, dec) :: toCandAll rest

0 allPullLaws : (ps : List PullCandidate) -> All PullCandidateLaw ps
allPullLaws [] = []
allPullLaws (c :: cs) = pullCandidateSound c :: allPullLaws cs

finishPullRoundWith : {0 plain : List Nat} -> (fg0 : FnGraph) ->
                      (fusable : List (VerifiedPull fg0 (buildPullIndex fg0))) ->
                      (0 ne : NonEmpty fusable) ->
                      (tbl : PullEditTable) ->
                      (after : FnGraph) ->
                      (0 eqAfter : after = pullApplyGraph tbl fg0) ->
                      PullRoundResult plain fg0
finishPullRoundWith {plain} fg0 fusable ne tbl after eqAfter =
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
                 0 sigApply : graphSignature (pullApplyGraph tbl fg0) = graphSignature fg0
                 sigApply = replace {p = \g => graphSignature g = graphSignature fg0} eqAfter sigEq
                 0 ltApply : LT (countBuilds (pullApplyGraph tbl fg0)) (countBuilds fg0)
                 ltApply = replace {p = \g => LT (countBuilds g) (countBuilds fg0)} eqAfter ltProof
                 0 rule = PullStep {plain} {before = fg0} {tbl} sigApply cands (nonEmptyMap ne) valid (allPullLaws (map (.cand) fusable)) ltApply
             in FusedPullStep after (replace {p = \g => Rule Nothing PhPostDefunc plain fg0 g (GStep (cong (.fnId) sigApply) (pullApplySameName tbl fg0) (pullExactFate fg0 tbl valid) [])} (sym eqAfter) rule) fusedCnt deltas ltProof

finishPullRound : {0 plain : List Nat} -> (fg0 : FnGraph) ->
                  (fusable : List (VerifiedPull fg0 (buildPullIndex fg0))) ->
                  (0 ne : NonEmpty fusable) ->
                  (tbl : PullEditTable) ->
                  PullRoundResult plain fg0
finishPullRound fg0 fusable ne tbl = finishPullRoundWith fg0 fusable ne tbl (pullApplyGraph tbl fg0) Refl

export
fusePullRoundST : {0 plain : List Nat} -> (fg0 : FnGraph) -> ST s (PullRoundResult plain fg0)
fusePullRoundST fg0 = do
  case scanNodes fg0 (buildPullIndex fg0) fg0.nodes (allElemSelf fg0.nodes) of
    ScanErr err => pure (FuseStepFailed err)
    ScanKeep muts kept mutOk => pure (NoPullCandidates muts (kept, mutOk))
    ScanFuse fusable ne => do
      let ps = map (.cand) fusable
          nCap = definitionCapacity fg0
          rCap = regionCapacity fg0
      subst <- newSTNatMap nCap
      moves <- newSTNatMap rCap
      vis <- newSTBitSet nCap
      removed <- newSTBitSet nCap
      rawSubst <- newSTRef (the (List UOpId) [])
      rawMoves <- newSTRef (the (List RegionId) [])
      rawRemN <- newSTRef (the (List UOpId) [])
      rawRemR <- newSTRef (the (List RegionId) [])
      forEachST ps (\p => do
        forEachST p.bindings (\(u, v) => do
          insertNatMap subst u v
          setBitST removed u
          modifySTRef rawSubst (u ::)
          modifySTRef rawRemN (u ::))
        v <- lookupNatMapOr subst p.retVal p.retVal
        insertNatMap subst p.access.nodeId v
        modifySTRef rawSubst (p.access.nodeId ::)
        insertNatMap moves p.body.rgnId p.producer.home
        modifySTRef rawMoves (p.body.rgnId ::)
        modifySTRef rawRemR (p.body.rgnId ::)
        forEachST [p.access.nodeId, p.producer.nodeId, p.body.term] (\x => do
          setBitST removed x
          modifySTRef rawRemN (x ::)))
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
              mKeys <- readSTRef rawMoves
              rnKeys <- readSTRef rawRemN
              rrKeys <- readSTRef rawRemR
              sMap <- foldListST (\tbl, u => do
                Just t <- resolve u | Nothing => pure tbl
                pure (nmInsert u.ordinal t tbl)) NLeaf sKeys
              mMap <- foldListST (\tbl, r => do
                t <- lookupNatMapOr moves r r
                pure (nmInsert r.ordinal t tbl)) NLeaf mKeys
              let rnMap = foldl (\tbl, u => nmInsert u.ordinal () tbl) NLeaf rnKeys
                  rrMap = foldl (\tbl, r => nmInsert r.ordinal () tbl) NLeaf rrKeys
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
  ( listGetAt (flatOffset [2, 2] [0, 1]) (buildRowMajor [2, 2] (\cs => VBits W64 Signed (cast (index 1 cs)))) = Just (VBits W64 Signed 1)
  , listGetAt (flatOffset [2, 2] [1, 0]) (buildRowMajor [2, 2] (\cs => VBits W64 Signed (cast (index 1 cs)))) = Just (VBits W64 Signed 0) )
pull2x2DenseDistinguishes = (Refl, Refl)

0 transpose2x2Rejected :
  listGetAt (flatOffset [2, 2] [0, 1]) (buildRowMajor [2, 2] (\cs => VBits W64 Signed (cast (index 1 cs)))) = Just (VBits W64 Signed 0) -> Void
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
    let swapped = MkFnGraph fn2Id "pull2x2" (TSum 0) rRoot2
                    [ mkConst2x2 uE02 rRoot2 2, mkConst2x2 uE12 rRoot2 2, mkConst2x2 uC02 rRoot2 0, mkConst2x2 uC12 rRoot2 1
                    , allocatedNode uS2 i64Ty2x2 rRoot2 [uX2, uC02] (InstAlu AluAdd)
                    , allocatedNode uRes2 (TSum 0) rRoot2 [uC12, uX2, uS2] (InstCon 0 0 FreshCell)
                    , allocatedNode uRet2 (TSum 0) rRoot2 [uRes2] InstReturn ]
                    [ MkRegionNode rRoot2 Nothing RgnFnBody [MkBlockArg uX2 i64Ty2x2 Borrow] [] [uE02, uE12, uC02, uC12, uS2, uRes2] uRet2 ]
    in Rule Nothing PhPostDefunc plain Sweep.pull2x2Before swapped
         (GStep Refl Refl (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl valid) [])
  swappedSameTypeResultRejected =
    PullStep Refl cands IsNonEmpty valid (allPullLaws [Sweep.pull2x2Cand]) (LTESucc LTEZero)

failing "Mismatch between"
  omittedStrictUseAfterRejected :
    {0 plain : List Nat} ->
    {0 cands : All (\c => (Elem c.producer Sweep.pull2x2Before.nodes, classifyPull Sweep.pull2x2Before c.producer = CanFusePull c Refl)) [Sweep.pull2x2Cand]} ->
    {0 valid : ValidPullTable Sweep.pull2x2Before [Sweep.pull2x2Cand] Sweep.pull2x2Tbl} ->
    let dropped = MkFnGraph fn2Id "pull2x2" (TSum 0) rRoot2
                    [ mkConst2x2 uE02 rRoot2 2, mkConst2x2 uE12 rRoot2 2, mkConst2x2 uC02 rRoot2 0, mkConst2x2 uC12 rRoot2 1
                    , allocatedNode uRes2 (TSum 0) rRoot2 [uX2, uC12] (InstCon 0 0 FreshCell)
                    , allocatedNode uRet2 (TSum 0) rRoot2 [uRes2] InstReturn ]
                    [ MkRegionNode rRoot2 Nothing RgnFnBody [MkBlockArg uX2 i64Ty2x2 Borrow] [] [uE02, uE12, uC02, uC12, uRes2] uRet2 ]
    in Rule Nothing PhPostDefunc plain Sweep.pull2x2Before dropped
         (GStep Refl Refl (pullExactFate Sweep.pull2x2Before Sweep.pull2x2Tbl valid) [])
  omittedStrictUseAfterRejected =
    PullStep Refl cands IsNonEmpty valid (allPullLaws [Sweep.pull2x2Cand]) (LTESucc LTEZero)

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

public export
CalleePlans : Type
CalleePlans = FnId -> Maybe (old : List BlockArg ** new : List BlockArg ** SigPlan old new)

public export
data SplitField : (0 before, after : FnGraph) -> (0 sid : Nat) -> (0 oldArg : UOpId) ->
                  (0 idx : Nat) -> (0 f : BlockArg) -> (0 newArg : UOpId) -> Type where
  FromProjected : (nd : UOpNode) -> Elem nd after.nodes -> (0 hit : nd.instr = InstField sid 0 idx) ->
                  (0 src : nd.src = [oldArg]) -> (0 ty : nd.ty = f.argTy) -> (0 eq : nd.nodeId = newArg) ->
                  SplitField before after sid oldArg idx f newArg
  FromKnownCon : (nd : UOpNode) -> Elem nd before.nodes -> (0 hit : nd.instr = InstCon sid 0 FreshCell) ->
                 (0 def : nd.nodeId = oldArg) -> (0 src : index' idx nd.src = Just newArg) ->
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
data CallsAligned : (0 plans : CalleePlans) -> (0 before, after : FnGraph) ->
                    List (UOpNode, CallTarget) -> List (UOpNode, CallTarget) -> Type where
  CallsNil : CallsAligned plans before after [] []
  CallsKept : (0 none : plans ct.callee = Nothing) -> (0 same : n' = n) ->
              CallsAligned plans before after oldCs newCs -> CallsAligned plans before after ((n, ct) :: oldCs) ((n', ct) :: newCs)
  CallsEdit : (0 entry : plans ct.callee = Just (old ** new ** plan)) ->
              (0 sameId : n'.nodeId = n.nodeId) -> (0 sameHome : n'.home = n.home) -> (0 sameTy : n'.ty = n.ty) ->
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

export
data SimSweep : (0 place : Maybe LayoutTable) -> (0 p : Phase) -> (0 plain : List Nat) ->
                (0 plans : CalleePlans) -> (0 before, after : UIRModule) -> (0 inFns, outFns : List FnGraph) -> Type where
  SimNil : SimSweep place p plain plans before after [] []
  SimKeep : (0 f : FnGraph) -> (0 none : plans f.fnId = Nothing) -> (0 callsOk : CallsAligned plans f f (directCalls f) (directCalls f)) ->
            SimSweep place p plain plans before after fs gs -> SimSweep place p plain plans before after (f :: fs) (f :: gs)
  SimCaller : {0 f, g : FnGraph} -> (0 none : plans f.fnId = Nothing) -> (0 sameSig : graphSignature g = graphSignature f) ->
              (0 sites : Group f g) -> (0 callsOk : CallsAligned plans f g (directCalls f) (directCalls g)) ->
              (0 bodyOk : FnModEquiv plain before.fns after.fns f g) ->
              SimSweep place p plain plans before after fs gs -> SimSweep place p plain plans before after (f :: fs) (g :: gs)
  SimPlanned : {0 f, g : FnGraph} -> (0 nonRoot : Not (Elem f.fnId (forget before.roots))) ->
               (0 old, new : List BlockArg) -> (0 plan : SigPlan old new) -> (0 entry : plans f.fnId = Just (old ** new ** plan)) ->
               (0 oldArgs : f.rootArgs = Just old) -> (0 newArgs : g.rootArgs = Just new) -> (0 sameRet : g.retTy = f.retTy) ->
               (0 sites : Group f g) -> (0 callsOk : CallsAligned plans f g (directCalls f) (directCalls g)) ->
               (0 bodyOk : (oracle : HostOracle) -> (0 okO : ValidOracle oracle) ->
                           (xs, ys : List Val) -> PlanValsRel old new plan xs ys ->
                           (h : Heap) -> (0 entry : LegalEntry before plain f xs h) ->
                           RunsEquiv (\k => runFnWith oracle k before.fns f xs h)
                                     (\k => runFnWith oracle k after.fns g ys h)) ->
               SimSweep place p plain plans before after fs gs -> SimSweep place p plain plans before after (f :: fs) (g :: gs)
  SimRetire : (0 f : FnGraph) -> (0 nonRoot : Not (Elem f.fnId (forget before.roots))) -> (0 dead : UnreferencedIn f.fnId after.fns) ->
              SimSweep place p plain plans before after fs gs -> SimSweep place p plain plans before after (f :: fs) gs
  SimAdd : (0 g : FnGraph) -> (0 nonRoot : Not (Elem g.fnId (forget after.roots))) -> (0 origin : IntroReason) ->
           SimSweep place p plain plans before after fs gs -> SimSweep place p plain plans before after fs (g :: gs)

data Sweep : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) ->
             (0 stable, task : FnGraph -> Type) -> (0 input, rest, rev : List FnGraph) -> Type where
  Begin : Sweep place p plain a b xs xs []
  Kept : (0 prev : Sweep place p plain a b xs (f :: fs) acc) -> (0 reason : Verdict (a f) (b f)) -> Sweep place p plain a b xs fs (f :: acc)
  Changed : (0 prev : Sweep place p plain a b xs (f :: fs) acc) -> (0 job : b f) ->
            {0 group : Group f g} -> (0 rule : Rule place p plain f g group) -> Sweep place p plain a b xs fs (g :: acc)

export
defuncIdle : UIRModule -> Bool
defuncIdle m = null m.closures && allList (allList (closedTys Functions) . snd) m.sums && allList ready m.fns
  where
    settled : RegionNode -> Bool
    settled r = case r.kind of RgnLambda => False; RgnMemo => null r.args; RgnFnBody => not (anyList (\a => a.argMode == Owned) r.args); _ => True
    ready : FnGraph -> Bool
    ready f = allList settled f.regions && packedSource f && allClosed Functions f && allList (allowedInPhase PhPostDefunc . (.op)) f.nodes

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

export
data Revision : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : SourceGraph hw imports) ->
                (0 pl0, pl1 : Maybe LayoutTable) -> (0 p, q : Phase) -> (0 before, after : UIRModule) -> Type where
  Still : (0 linked : LinkedProof p imports m) -> Revision src pl pl p p m m
  Chain : (0 left : Revision src pl0 pl1 p q x y) -> (0 right : Revision src pl1 pl2 q r y z) -> Revision src pl0 pl2 p r x z
  Bodies : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 rev : List FnGraph} ->
           (0 linked : LinkedProof p imports m) -> (0 trace : Sweep pl p (plainAt pl hw m) a b m.fns [] rev) ->
           Revision src pl pl p p m (MkUIRModule m.roots m.nextFn m.sums m.closures (reverse rev))
  ModuleStep : {0 src : SourceGraph hw imports} -> {0 before, after : UIRModule} ->
               (0 phaseOk : PhaseStep pl p q before after) ->
               (0 linkedBefore : LinkedProof p imports before) -> (0 linkedAfter : LinkedProof q imports after) ->
               (0 plans : CalleePlans) -> (0 noRoot : (fn : FnId) -> isJust (plans fn) = True -> Not (Elem fn (forget before.roots))) ->
               (0 sameRoots : after.roots = before.roots) ->
               (0 sim : SimSweep pl p (plainAt pl hw before) plans before after before.fns after.fns) ->
               (0 law : ModuleObsEquiv (plainAt pl hw before) before after) -> Revision src pl pl p q before after
  NoClosures : (0 src : SourceGraph hw imports) -> (0 idle : defuncIdle src.input.mod = True) ->
               Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod src.input.mod
  NoPulls : {0 m : UIRModule} -> (0 linked : LinkedProof PhPostDefunc imports m) ->
            (0 idle : allList (Data.Maybe.isNothing . Sweep.arrayWork) m.fns = True) -> Revision src Nothing Nothing PhPostDefunc PhPostArrays m m
  CompleteArrays : {0 src : SourceGraph hw imports} -> {0 before, after : UIRModule} ->
                   (0 prev : Revision src Nothing Nothing PhPostDefunc PhPostDefunc before after) ->
                   (0 done : ArrayPhaseComplete after) ->
                   Revision src Nothing Nothing PhPostDefunc PhPostArrays before after
  CrossLayout : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 layouts : LayoutTable} ->
                (0 cfg : OptNotesConfig) -> (0 linked : LinkedProof PhPostArrays imports m) ->
                (0 exact : fst (computeLayoutsWithNotes cfg m hw) = layouts) -> Revision src Nothing (Just layouts) PhPostArrays PhPostArrays m m

export
0 revisionRoots : {0 x, y : UIRModule} -> Revision src pl0 pl1 p q x y -> y.roots = x.roots
revisionRoots (Still _) = Refl
revisionRoots (Chain l r) = trans (revisionRoots r) (revisionRoots l)
revisionRoots (Bodies _ _) = Refl
revisionRoots (ModuleStep _ _ _ _ _ same _ _) = same
revisionRoots (NoClosures _ _) = Refl
revisionRoots (NoPulls _ _) = Refl
revisionRoots (CompleteArrays prev _) = revisionRoots prev
revisionRoots (CrossLayout _ _ _) = Refl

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
                   Revision src Nothing Nothing PhPostDefunc PhPostDefunc before after ->
                   ArrayPhaseComplete after ->
                   Revision src Nothing Nothing PhPostDefunc PhPostArrays before after
completeArrays = CompleteArrays

export
0 commitModuleStep : {0 src : SourceGraph hw imports} -> {0 before, after : UIRModule} ->
                     (0 phaseOk : PhaseStep pl p q before after) ->
                     (0 linkedBefore : LinkedProof p imports before) ->
                     (0 linkedAfter : LinkedProof q imports after) ->
                     (0 plans : CalleePlans) ->
                     (0 noRoot : (fn : FnId) -> isJust (plans fn) = True -> Not (Elem fn (forget before.roots))) ->
                     (0 sameRoots : after.roots = before.roots) ->
                     (0 sim : SimSweep pl p (plainAt pl hw before) plans before after before.fns after.fns) ->
                     (0 law : ModuleObsEquiv (plainAt pl hw before) before after) ->
                     Revision src pl pl p q before after
commitModuleStep = ModuleStep

export
0 unchanged : (0 linked : LinkedProof p imports m) -> Revision src pl pl p p m m
unchanged = Still

export
0 compose : Revision src pl0 pl1 p q x y -> Revision src pl1 pl2 q r y z -> Revision src pl0 pl2 p r x z
compose = Chain

export
0 crossLayout : {0 hw : HwTarget} -> {0 src : SourceGraph hw imports} -> {0 m : UIRModule} ->
                (0 cfg : OptNotesConfig) -> (0 layouts : LayoutTable) -> (0 linked : LinkedProof PhPostArrays imports m) ->
                (0 exact : fst (computeLayoutsWithNotes cfg m hw) = layouts) -> Revision src Nothing (Just layouts) PhPostArrays PhPostArrays m m
crossLayout cfg _ = CrossLayout cfg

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
followedBy : (0 first : Completed src place p input) -> Completed src place p (output first) -> Completed src place p input
followedBy first (Closed out right) = Closed out (compose (evidence first) right)

export
sweep : {0 stable, task : FnGraph -> Type} -> (0 src : SourceGraph hw imports) -> (0 place : Maybe LayoutTable) ->
        (0 p : Phase) -> (input : UIRModule) -> (0 linked : LinkedProof p imports input) ->
        (decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
        (worker : (f : FnGraph) -> task f -> ST s (Edit place p (plainAt place hw input) f)) ->
        (changed : FnId -> ST s ()) -> ST s (Completed src place p input)
sweep {hw} {stable} {task} src place p input linked decide worker changed = walk False input.fns [] Begin (\_ => Refl)
  where
    walk : (dirty : Bool) -> (fs, acc : List FnGraph) ->
           (0 trace : Sweep place p (plainAt place hw input) stable task input.fns fs acc) ->
           (0 same : dirty = False -> reverseOnto acc fs = input.fns) -> ST s (Completed src place p input)
    walk False [] _ _ _ = pure (Closed input (Still linked))
    walk True [] acc trace _ = pure (Closed (MkUIRModule input.roots input.nextFn input.sums input.closures (reverse acc)) (Bodies linked trace))
    walk dirty (f :: fs) acc trace same = decide f >>= \case
      Reuse why => walk dirty fs (f :: acc) (Kept trace (Reuse why)) same
      Run job => worker f job >>= \case
        Same => walk dirty fs (f :: acc) (Kept trace (Run job)) same
        Used g rule => changed f.fnId >> walk True fs (g :: acc) (Changed trace job rule) (\eq => absurd eq)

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
      let outFns = reverse acc
          outMod = MkUIRModule input.roots input.nextFn input.sums input.closures outFns
          0 prev : Revision src Nothing Nothing PhPostDefunc PhPostDefunc input outMod
          prev = Bodies linked trace
          0 doneOut : All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) mutsAcc, FnArrayComplete fg ms))) outFns
          doneOut = revAll doneAcc []
          0 complete : ArrayPhaseComplete outMod
          complete = MkArrayPhaseComplete mutsAcc doneOut
      in pure (Right (ClosedArrays outMod (CompleteArrays prev complete)))
      where
        0 revAll : All p xs -> All p ys -> All p (reverseOnto ys xs)
        revAll [] ys = ys
        revAll (px :: pxs) ys = revAll pxs (px :: ys)
    walk (f :: fs) acc mutsAcc trace doneAcc = do
      Right res <- worker f | Left err => pure (Left err)
      case res of
        FnDoneSame muts ok =>
          let muts' = (f.fnId, muts) :: mutsAcc
              0 done' = (muts ** (Here, ok)) :: mapAllThere doneAcc
          in walk fs (f :: acc) muts' (Kept trace (Run ())) done'
        FnDoneEdit g rule muts ok =>
          let muts' = (g.fnId, muts) :: mutsAcc
              0 done' = (muts ** (Here, ok)) :: mapAllThere doneAcc
          in walk fs (g :: acc) muts' (Changed trace () rule) done'
      where
        0 mapAllThere : {0 hd : (FnId, List UOpId)} ->
                        All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) mutsAcc, FnArrayComplete fg ms))) xs ->
                        All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) (hd :: mutsAcc), FnArrayComplete fg ms))) xs
        mapAllThere [] = []
        mapAllThere ((ms ** (el, ok)) :: rest) = (ms ** (There el, ok)) :: mapAllThere rest

public export
record Remapped where
  constructor MkRemapped
  nodes : List UOpNode
  regions : List RegionNode

export
remapNodesST : (UOpId -> ST s UOpId) -> (UOpId -> ST s (List UOpId)) -> List UOpNode -> List RegionNode -> ST s Remapped
remapNodesST resolve expandStmt ns rs = do
  ns' <- mapListST (\nd => map (withNodeSrc nd) (remapSrcM resolve nd.src)) ns
  rs' <- mapListST (expandStmtsST expandStmt) rs
  pure (MkRemapped ns' rs')
