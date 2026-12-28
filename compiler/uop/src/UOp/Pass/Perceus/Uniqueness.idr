-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verify exclusive ownership at every promised reset, including indirect loans.
module UOp.Pass.Perceus.Uniqueness

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.SortedMap
import Linear.ST
import UOp.DisplayName
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Props
import UOp.Typed
import UOp.Types
import UOp.Pass.Carrier
import UOp.Pass.Layout
import UOp.Pass.Perceus.Live
import UOp.Pass.Tail.Loop

%hide Prelude.(>>)
%default total

public export
record UniquenessRefusal where
  constructor MkUniquenessRefusal
  what, guidance : String

public export
Eq UniquenessRefusal where
  a == b = a.what == b.what && a.guidance == b.guidance

public export
Show UniquenessRefusal where
  show r = "unsupported (uniqueness): " ++ r.what ++ "\n  where: <module>:0:0\n  why: uniqueness\n  guidance: " ++ r.guidance

-- A single live constructor refines an obligation. Different constructors
-- meet at the full sum. Missing evidence never removes an incoming edge.
data Domain = EveryCtor | AtCtor Nat

cover : Domain -> Domain -> Domain
cover (AtCtor a) (AtCtor b) = if a == b then AtCtor a else EveryCtor
cover _ _ = EveryCtor

restricts : Domain -> Domain -> Bool
restricts (AtCtor a) (AtCtor b) = a /= b
restricts _ _ = False

0 Accepts : Domain -> Nat -> Type
Accepts EveryCtor _ = ()
Accepts (AtCtor a) x = a = x

0 notExcluded : (a,b : Domain) -> Accepts a x -> Accepts b x -> restricts a b = True -> Void
notExcluded (AtCtor i) (AtCtor j) ai bj diff =
  UOp.Switch.apart i j diff (trans ai (sym bj))
notExcluded EveryCtor _ _ _ Refl impossible
notExcluded (AtCtor _) EveryCtor _ _ Refl impossible

-- Field type and index do not identify the constructor whose
-- ownership is transferred. Each step must name the observed tag.
data Identifies : Domain -> Nat -> Type where
  KnownField : (0 agrees : {x : Nat} -> Accepts d x -> c = x) -> Identifies d c
  MissingField : Identifies d c

identify : (d : Domain) -> (c : Nat) -> Identifies d c
identify EveryCtor _ = MissingField
identify (AtCtor t) c with (t == c) proof equal
  _ | True = KnownField {d = AtCtor t} {c} (\prf => trans (sym (equalNatSound t c equal)) prf)
  _ | False = MissingField

-- A slot is scheduled once at a single constructor and at most once
-- again at the whole sum. A later refinement can never narrow a visit.
record Pressure (0 s : Type) where
  constructor Needed
  -- Keep the consumer that required the transfer even when the failure
  -- is several forwarding calls upstream of the actual projection.
  scope       : STNatMap s (Domain,Nat)
  jobs        : STWorklist Nat s
  overflow    : STRef s Bool

strengthen : Domain -> Maybe Domain -> Maybe Domain
strengthen d Nothing = Just d
strengthen d (Just EveryCtor) = Nothing
strengthen EveryCtor (Just (AtCtor _)) = Just EveryCtor
strengthen (AtCtor i) (Just (AtCtor j)) = if i == j then Nothing else Just EveryCtor

domainHeight : Maybe Domain -> Nat
domainHeight Nothing = 0
domainHeight (Just (AtCtor _)) = 1
domainHeight (Just EveryCtor) = 2

maxDomainHeight : Nat
maxDomainHeight = domainHeight (Just EveryCtor)

-- Every successful `strengthen` strictly advances the per-key domain height
-- within `0 -> 1 -> 2`, proving at most `maxDomainHeight` (2) rises per key.
0 domainRiseStep : (d : Domain) -> (cur : Maybe Domain) -> (next : Domain) ->
                   strengthen d cur = Just next ->
                   (LT (domainHeight cur) (domainHeight (Just next)), LTE (domainHeight (Just next)) Uniqueness.maxDomainHeight)
domainRiseStep EveryCtor    Nothing           EveryCtor Refl = (LTESucc LTEZero, LTESucc (LTESucc LTEZero))
domainRiseStep (AtCtor _)   Nothing           (AtCtor _) Refl = (LTESucc LTEZero, LTESucc LTEZero)
domainRiseStep EveryCtor    (Just (AtCtor _)) EveryCtor Refl = (LTESucc (LTESucc LTEZero), LTESucc (LTESucc LTEZero))
domainRiseStep (AtCtor i)   (Just (AtCtor j)) next eq with (i == j)
  domainRiseStep (AtCtor i) (Just (AtCtor j)) next Refl | True impossible
  domainRiseStep (AtCtor i) (Just (AtCtor j)) EveryCtor Refl | False = (LTESucc (LTESucc LTEZero), LTESucc (LTESucc LTEZero))

request : Pressure s -> Domain -> Nat -> Nat -> ST s ()
request asks want consumer k = do tryStep (map fst !(lookupST asks.scope k))
  where
    tryStep : Maybe Domain -> ST s ()
    tryStep cur with (strengthen want cur) proof eq
      _ | Nothing = pure ()
      _ | Just d  = do
        let 0 _ = domainRiseStep want cur d eq
        -- A queued slot may widen before it is popped. Keep its latest
        -- evidence without charging for a second copy of the same visit.
        InvalidSlot <- pushWorklist asks.jobs k
          | _ => insertST asks.scope k (d,consumer)
        writeSTRef asks.overflow True

public export
data DrainResult = Drained | Residual Nat

public export
Eq DrainResult where
  Drained == Drained = True
  Residual a == Residual b = a == b
  _ == _ = False

drainDomainST : Nat -> Pressure s -> (Nat -> ST s ()) -> ST s DrainResult
drainDomainST size asks step = do
  whileFuelST (maxDomainHeight * size) $ do
    over <- readSTRef asks.overflow
    ifST over (pure False) $ do
      mx <- popWorklist asks.jobs
      whenJustST mx step
      pure (isJust mx)
  rem <- worklistPending asks.jobs
  over <- readSTRef asks.overflow
  pure (if rem == 0 && not over then Drained else Residual (max 1 rem))

directTag : UOpNode -> Domain
directTag n = case n.instr of
  InstCon _ c _ => AtCtor c
  InstReuse _ c _ => AtCtor c
  InstConst (CAtom _ c) => AtCtor c
  _ => EveryCtor

-- Field inventory is closed only when external entries and calls
-- cannot supply an aggregate, including through a container.
plainInput : Ty -> Bool
plainInput (TSum _) = False
plainInput (TProd _) = False
plainInput (TIORef _) = False
plainInput (TIOArray _) = False
plainInput (TArray _ _) = False
plainInput (TLArray _ _) = False
plainInput (THolePtr _) = False
plainInput (TClosure _) = False
plainInput (TMemo _) = False
plainInput (TVec _ ty) = plainInput ty
plainInput _ = True

-- A binding or function result has one slot regardless of the number
-- of predecessors. A dynamic constructor or successful reuse starts a
-- lifetime. An extracted field needs both a retired parent and the
-- field's own exclusive origin at each reachable construction site.
record Endpoint where
  constructor Site
  result, inputs : Nat
  internal : Bool
  produces : Domain

FieldKey : Type
FieldKey = (Nat,Nat,Nat)

pressFields : (Domain -> FieldKey -> ST s ()) -> Domain -> FieldKey -> List FieldKey -> ST s ()
pressFields issue final key rest = do
  let demand = case rest of
        [] => final
        (_, c, _) :: _ => AtCtor c
  issue demand key
  case rest of
    [] => pure ()
    k :: ks => pressFields issue final k ks

-- A specific construction site can be irrelevant even when another
-- site with the same field key is under pressure. Never register a
-- disjoint producer in the shared list of suppliers.
data Arrival : Domain -> Nat -> Type where
  PossibleSite : Arrival d c
  ExcludedSite : (0 impossibleHere : Accepts d c -> Void) -> Arrival d c

arrival : (d : Domain) -> (c : Nat) -> Arrival d c
arrival d c with (restricts d (AtCtor c)) proof diff
  _ | True = ExcludedSite (\hit => notExcluded {x=c} d (AtCtor c) hit Refl diff)
  _ | False = PossibleSite

-- A constructor consumes its fields on entry. A reuse has the same
-- logical fields after its token, including fields whose bytes stay put.
fieldsOf : UOpNode -> Maybe (Nat,Nat,List UOpId)
fieldsOf n = case (n.instr,n.src) of
  (InstCon t c FreshCell, args) => Just (t,c,args)
  (InstReuse t c _, _ :: args) => Just (t,c,args)
  _ => Nothing

-- A failed source is the evidence against a handoff. Keep the original
-- value and the competing route, and resolve names only on refusal.
data Objection = Unproven | SharedRoot | SharedChild | BorrowedInput
               | UnknownInput | Selection (List UOpId) | Retained Nat

data Obstacle = AtValue FnId UOpId Objection | AtBoundary

-- Keep the identity of the deciding switch as well as its destination.
-- An unknown path conflicts with every possible choice.
data Exposure = Anywhere | Choice RegionId RegionId Exposure

-- A cell can be retired at most once per path. A retained field
-- has the same restriction on its copies. Only when
-- several appear do we need the index. A terminal cannot repeat, extend
-- any prior terminal, or be an ancestor of a prior terminal.
-- Each previously chosen arm indexes the next switch to compare.
-- Nothing at a visited arm means the copy occurs at that prefix.
Branches : Type
Branches = SortedMap (Maybe RegionId) (Maybe RegionId)

data Paths = One Exposure | Split Branches
data Copies = RetainedPaths Paths | Escaped

-- Every overlapping pair has a group at its shorter path: one use
-- there is direct. Equal field paths use one projection or climb fails.
-- Disjoint children require the selected path's complete supply proof.
-- A reset also sees earlier descendants, never just later ones.
record Offers where
  constructor Group
  direct : List Nat
  directPath : Exposure
  beforeCut : List (Exposure,Nat)
  afterCut : List (Exposure,Nat)
  cut : Maybe (Paths,Nat)

addDirect : Nat -> Offers -> Offers
addDirect slot g = { direct $= (slot ::), directPath := Anywhere } g

data Retirement = ReturnedCell | ResetCell

-- A retained projection can outlive its parent loan. Only a handoff
-- of the same value can carry that parent's in-place obligation.
data Ingress = SameValue Nat | BorrowedParent Nat

record Supply (0 s : Type) where
  constructor Links
  upstream : STNatMap s (List Ingress)
  downstream : STNatMap s (List Nat)
  lost : STNatMap s Obstacle
  promised, retains : STVec s Nat
  recycled : STBitSet s
  loans : STBitSet s
  uses : STRef s (List (FnId,UOpId,Offers))
  selected : STNatMap s (List (Nat,FieldKey,List FieldKey))
  variants : KeyIndex (Nat, Nat)
  fields : STNatMap s (List (FieldKey,Nat))
  boundaries : STRef s (List (Nat,Nat))
  failures : STNatMap s (List (Nat,Obstacle))
  resetTags : STNatMap s Domain
  inbound : STNatMap s Domain
  needsTag : STRef s (List (Nat,Nat,Nat,Obstacle))
  projections : STRef s (SortedMap FieldKey Domain)
  sealedInputs : STRef s Bool
  childLost : STRef s (List (Nat,FieldKey,Nat,Obstacle))

-- A selector can expose either input under another identity.
aliases : UOpNode -> List UOpId
aliases n = case n.ty of
  TSum _ => case n.instr of
    InstWhere => loanParents n
    InstGuard _ _ _ => loanParents n
    _ => []
  _ => []

extra : Nat -> UOpNode -> Nat
extra k n = case fieldsOf n of
  Just (_,_,xs) => S (k + length xs)
  Nothing => case n.instr of
    InstReset _ => S k
    _ => if isNil (aliases n) then k else S k

-- A direct result is known only when every possible return is covered.
-- Forwarded and multiple returns are left open.
resultDomain : FnGraph -> Domain
resultDomain f = case f.retTy of
  TSum _ => case foldl exit [] f.nodes of
    [Just u] => maybe EveryCtor directTag (find (\n => n.nodeId == u) f.nodes)
    _ => EveryCtor
  _ => EveryCtor
  where
    exit : List (Maybe UOpId) -> UOpNode -> List (Maybe UOpId)
    exit xs n = case n.instr of
      InstReturn => head' n.src :: xs
      InstTailCall _ => Nothing :: xs
      _ => xs

indexSlots : Demands -> (FnFacts (Maybe Endpoint), Nat)
indexSlots demands =
  let m = demandProgram demands
      (rows, limit) = foldl enter ([], 0) m.fns
  in (factsFrom Nothing m.nextFn rows, limit)
  where
    enter : (List (FnId, Maybe Endpoint), Nat) -> FnGraph -> (List (FnId, Maybe Endpoint), Nat)
    enter (rows, next) f =
      let (args, end) = foldl (\(start, pos), r =>
              (if f.root == r.rgnId then pos else start, pos + length r.args))
              (S next, S next) f.regions
          limit = foldl extra end f.nodes
      in ((f.fnId, Just (Site next args (privateBoundary demands f.fnId) (resultDomain f))) :: rows, limit)

-- A single activation assigns at most one successor to each switch.
-- Jumps into a join do not assign a switch. Two successive switches
-- on the same path can therefore never be mistaken for alternatives.
data Visits : Exposure -> (RegionId -> RegionId) -> Type where
  OpenPath : Visits Anywhere history
  Follow : (0 chose : history deciding = arm) -> Visits xs history ->
           Visits (Choice deciding arm xs) history

0 Separated : Exposure -> Exposure -> Type
Separated x y = {trace : RegionId -> RegionId} -> Visits x trace -> Visits y trace -> Void

0 diverged : (a,b : RegionId) -> (a /= b) = True -> p = q ->
             Separated (Choice p a xs) (Choice q b ys)
diverged a b different Refl (Follow left _) (Follow right _) =
  UOp.Switch.apart a.ordinal b.ordinal different (cong (.ordinal) (trans (sym left) right))

0 deeper : Separated x y -> Separated (Choice p a x) (Choice q b y)
deeper disjoint (Follow _ x) (Follow _ y) = disjoint x y

data Conflict : Exposure -> Exposure -> Type where
  Possible : Conflict x y
  Apart : (0 disjoint : Separated x y) -> Conflict x y

overlap : (x, y : Exposure) -> Conflict x y
overlap (Choice p a xs) (Choice q b ys) with (p == q) proof same
  _ | False = Possible
  _ | True with (a /= b) proof different
    _ | True = Apart (diverged a b different (ordinalInjective (equalNatSound p.ordinal q.ordinal same)))
    _ | False = case overlap xs ys of
      Apart separate => Apart (deeper separate)
      Possible => Possible
overlap _ _ = Possible

-- Only a switch arm or a checked lexical join shares this activation.
-- A loop backedge, memo or iterator body starts another history.
previous : RegionNode -> Maybe RegionId
previous r = case r.kind of
  RgnSwitchArm => r.parent
  RgnJoin => r.parent
  _ => Nothing

under : STMap RegionId s RegionNode -> List RegionNode -> RegionId -> RegionId -> ST s Exposure
under blocks regions home r = ifST (home == r) (pure Anywhere) (trace regions r Anywhere)
  where
    -- A region has one parent. A repeated parent can never newly reach home.
    trace : List RegionNode -> RegionId -> Exposure -> ST s Exposure
    trace [] _ _ = pure Anywhere
    trace (_ :: rest) use path = do
      Just block <- lookupST blocks use | Nothing => pure Anywhere
      Just p <- pure (previous block) | Nothing => pure Anywhere
      let longer = if block.kind == RgnSwitchArm then Choice p use path else path
      ifST (home == p) (pure longer) (trace rest p longer)

commonExposure : Exposure -> Exposure -> Exposure
commonExposure (Choice p a xs) (Choice q b ys) =
  if p == q && a == b then Choice p a (commonExposure xs ys) else Anywhere
commonExposure _ _ = Anywhere

admit : Maybe RegionId -> Branches -> Exposure -> Maybe Branches
admit here table Anywhere = case Data.SortedMap.lookup here table of
  Just _ => Nothing
  Nothing => Just (Data.SortedMap.insert here Nothing table)
admit here table (Choice p r rest) = case Data.SortedMap.lookup here table of
  Just Nothing => Nothing
  Just (Just q) => if p == q then admit (Just r) table rest else Nothing
  Nothing => admit (Just r) (Data.SortedMap.insert here (Just p) table) rest

-- A path already in the trie follows exact discriminators all the way
-- to a terminal. A prefix is not an occurrence of the longer path.
data Represented : Maybe RegionId -> Branches -> Exposure -> Type where
  Stops : (0 found : Data.SortedMap.lookup key table = Just Nothing) ->
          Represented key table Anywhere
  Branch : (0 found : Data.SortedMap.lookup key table = Just (Just p)) ->
           Represented (Just r) table xs -> Represented key table (Choice p r xs)

0 coRejected : (key : Maybe RegionId) -> (table : Branches) -> (x,y : Exposure) ->
               Represented key table x -> Visits x trace -> Visits y trace ->
               admit key table y = Nothing
coRejected key table Anywhere Anywhere (Stops found) _ _ = rewrite found in Refl
coRejected key table Anywhere (Choice _ _ _) (Stops found) _ _ = rewrite found in Refl
coRejected key table (Choice _ _ _) Anywhere (Branch found _) _ _ = rewrite found in Refl
coRejected key table (Choice p a xs) (Choice q b ys) (Branch found seen)
           (Follow left old) (Follow right new) with (q == p) proof equal
  _ | False = rewrite found in rewrite equal in Refl
  _ | True =
    let same = trans (sym right) (trans (cong trace (ordinalInjective (equalNatSound q.ordinal p.ordinal equal))) left)
    in rewrite found in rewrite equal in rewrite same in
      coRejected (Just a) table xs ys seen old new

0 disjointAdmission : (key : Maybe RegionId) -> (table : Branches) -> (x,y : Exposure) ->
    Represented key table x -> admit key table y = Just out -> Separated x y
disjointAdmission key table x y seen fresh old new =
  case trans (sym fresh) (coRejected key table x y seen old new) of
    Refl impossible


0 Recorded : Paths -> Exposure -> Type
Recorded (One y) x = y = x
Recorded (Split table) x = Represented Nothing table x

data Contact : Paths -> Exposure -> Type where
  MayMeet : Contact paths y
  Separate : (0 apart : (x : Exposure) -> Recorded paths x -> Separated x y) -> Contact paths y

contact : (paths : Paths) -> (y : Exposure) -> Contact paths y
contact (One x) y = case overlap x y of
  Possible => MayMeet
  Apart proofXY => Separate (\_, Refl => proofXY)
contact (Split table) y with (admit Nothing table y) proof fresh
  _ | Nothing = MayMeet
  _ | Just _ = Separate (\x, present => disjointAdmission Nothing table x y present fresh)

-- Keep the union of disjoint visits. A common prefix alone would
-- also cover unrelated siblings of two mutually exclusive resets.
extendPaths : Exposure -> Paths -> Maybe Paths
extendPaths x (One y) = case overlap x y of
  Possible => Nothing
  Apart _ => map Split (admit Nothing Data.SortedMap.empty y >>= \t => admit Nothing t x)
extendPaths x (Split tree) = map Split (admit Nothing tree x)

retainAt : Exposure -> Maybe Copies -> Copies
retainAt x Nothing = RetainedPaths (One x)
retainAt x (Just (RetainedPaths ps)) = maybe Escaped RetainedPaths (extendPaths x ps)
retainAt _ _ = Escaped

recordReset : Maybe Exposure -> Nat -> Offers -> Offers
recordReset (Just x) k (Group d p b a Nothing) = Group d p b a (Just (One x,k))
recordReset (Just x) k g@(Group d p b a (Just (prior,h))) =
  case extendPaths x prior of
    Nothing => addDirect k g
    Just paths => if k == h then Group d p b a (Just (paths,k)) else addDirect k g
recordReset Nothing k g = addDirect k g

unionSite : Exposure -> Maybe Exposure -> Maybe Exposure
unionSite x Nothing = Just x
unionSite x (Just y) = Just (commonExposure x y)

indexSupply : Demands -> FnFacts (Maybe Endpoint) -> Supply s -> FnGraph -> ST s ()
indexSupply calls names links f = do
  Just fn <- pure (factAt names f.fnId) | Nothing => pure ()
  let cap = definitionCapacity f
      height = regionCapacity f
      rootPromise = promisedSum f
  blocks <- fromListNatMap height (map (\r => (r.rgnId,r)) f.regions)
  returns <- computeFnRetRgnsST blocks f.regions height
  sites <- newSTNatMap height
  origin <- newSTNatMap {a = (RegionId,Nat)} cap
  defs <- definitionTableST f
  ancSeen <- newSTBitSet cap
  ancDirty <- newSTVec 16
  released <- newSTNatMap {a = List ((RegionId,Nat),Retirement)} cap
  exposures <- newSTNatMap {a = Copies} cap
  nested <- newSTNatMap {a = List (FieldKey,Nat,Exposure)} cap
  children <- newSTNatMap height
  histories <- newSTNatMap {a=List RegionId} height
  paths <- newSTRef (the (SortedMap (UOpId,Nat,Nat) Copies) Data.SortedMap.empty)
  retained <- newSTNatMap {a = List (RegionId,Nat)} cap
  offers <- newSTNatMap {a = Offers} cap
  copies <- newSTNatMap {a = Exposure} cap
  next <- newSTRef (S fn.result)
  unlessST (fn.internal || all (plainInput . fst) f.params) (writeSTRef links.sealedInputs False)
  let supplier : UOpId -> ST s Domain
      supplier u = do
        Just n <- resultAtST defs u | Nothing => pure EveryCtor
        case n.instr of
          InstCall callee => pure (maybe EveryCtor (.produces) (factAt names callee))
          _ => pure (directTag n)
      recordFields : Nat -> Nat -> Nat -> List UOpId -> ST s ()
      recordFields _ _ _ [] = pure ()
      recordFields t c i (u :: us) = do
        let key = (t,c,i)
        fact <- supplier u
        old <- readSTRef links.projections
        case Data.SortedMap.lookup key old of
          Just EveryCtor => pure ()
          prior => writeSTRef links.projections (Data.SortedMap.insert key (maybe fact (cover fact) prior) old)
        recordFields t c (S i) us
      refuse : Nat -> UOpId -> Objection -> ST s ()
      refuse dst v why = insertST links.lost dst (AtValue f.fnId v why)
      link : Nat -> Nat -> ST s ()
      link dst k = consNatMap links.upstream dst (SameValue k) >> consNatMap links.downstream k dst
      -- Follow every enclosing field once, retaining the root first.
      ancestry : UOpId -> ST s (List (UOpId,UOpId,FieldKey))
      ancestry start = do
        edges <- climb cap.size start []
        clearDirtyBitsST ancSeen ancDirty
        pure edges
        where
          reject : a -> ST s a
          reject acc = writeSTRef links.sealedInputs False >> pure acc
          climb : Nat -> UOpId -> List (UOpId,UOpId,FieldKey) -> ST s (List (UOpId,UOpId,FieldKey))
          climb 0 _ acc = reject acc
          climb (S left) v acc = do
            let True = v.ordinal < cap.size | False => reject acc
            False <- testBitST ancSeen v | True => reject acc
            setBitST ancSeen v
            ignore (pushSTVec ancDirty v)
            Just candidate <- resultAtST defs v | Nothing => pure acc
            let (TSum _, [parent], InstField t c i) = viewNode candidate | _ => pure acc
            climb left parent ((parent,v,(t,c,i)) :: acc)
      sourceOf : UOpId -> List (UOpId,UOpId,FieldKey) -> UOpId
      sourceOf u [] = u
      sourceOf _ ((root,_) :: _) = root
      retainedLoan : UOpId -> ST s ()
      retainedLoan u = do
        Just (_, source) <- lookupST origin u | Nothing => pure ()
        True <- testBitST links.loans source | False => pure ()
        ignore (pushSTVec links.retains source)
      -- A transferred extra credit can persist inside a different
      -- object even after the local count returns to one.
      siteOf : RegionId -> UOpId -> ST s Exposure
      siteOf r u = do
        Just (home, _) <- lookupST origin u | Nothing => pure Anywhere
        under blocks f.regions home r
      expose : Bool -> RegionId -> UOpId -> ST s ()
      expose dup r u = do
        edges <- ancestry u
        site <- siteOf r (sourceOf u edges)
        whenJustST (last' edges) $ \(_,_,leaf) =>
          forEachST edges $ \(p,_,(_,pc,_)) => do
            retainedLoan p
            consNatMap nested p (leaf,pc,site)
        retainedLoan u
        if isNil edges then modifyST copies u (unionSite site)
           else modifyST exposures u (if dup then Just . retainAt site else const (Just Escaped))
      dominates : RegionId -> RegionId -> ST s Bool
      dominates a b = elem a <$> lookupNatMapOr histories b []
      findDom : (a -> RegionId) -> RegionId -> List a -> ST s (Maybe a)
      findDom at r xs = go Nothing xs
        where
          go : Maybe a -> List a -> ST s (Maybe a)
          go acc [] = pure acc
          go acc (x :: rest) =
            ifST !(dominates (at x) r)
              (case acc of Nothing => go (Just x) rest; Just _ => pure Nothing)
              (go acc rest)
      before : (RegionId,Nat) -> (RegionId,Nat) -> ST s Bool
      before (a,i) (b,j) =
        ifST (a == b) (pure (i < j)) (dominates a b)
      fieldTag : UOpId -> UOpId -> Nat -> ST s Domain
      fieldTag parent child sid = do
        Just (_, sz) <- pure (lookupKey sid links.variants) | Nothing => supplier parent
        if sz == 1 then pure (AtCtor 0) else do
          Just v <- resultAtST defs child | Nothing => pure EveryCtor
          Nothing <- knownCtorIdWithCountST sz Nothing (resultAtST defs) (lookupST blocks) (S (length f.regions)) v.home parent
            | Just i => pure (AtCtor i)
          supplier parent
      -- Each independently retained prefix starts a new lifetime. Its
      -- old owner must be gone before the next copy or the final offer.
      detach : Nat -> RegionId -> Maybe (RegionId,Nat) -> UOpId ->
               List (UOpId,UOpId,FieldKey) -> ST s Bool
      detach _ _ _ _ [] = pure True
      detach dst atUse after owner ((parent,v,(sid,c,i)) :: rest) = do
        observed <- fieldTag parent v sid
        -- A narrowed private entry may have no switch left. Its tag
        -- obligation is discharged only after every caller was indexed.
        True <- (case identify observed c of
          KnownField _ => pure True
          MissingField => do
            EveryCtor <- pure observed | _ => pure False
            True <- pure (fn.internal && any (\a => a.argId == parent) (fromMaybe [] f.rootArgs)) | False => pure False
            Just (_,k) <- lookupST origin parent | Nothing => pure False
            modifySTRef links.needsTag ((k,c,dst,AtValue f.fnId v Unproven) ::)
            pure True) | False => pure False
        table <- readSTRef paths
        Just (RetainedPaths _) <- pure (Data.SortedMap.lookup (parent,c,i) table) | _ => pure False
        Just seen <- lookupST exposures v
          | Nothing => ifST (isNil rest) (pure False) (detach dst atUse after owner rest)
        Just copy <- findDom fst atUse !(lookupNatMapOr retained v []) | Nothing => pure False
        Just (retire,_) <- findDom (fst . fst) atUse !(lookupNatMapOr released owner []) | Nothing => pure False
        let False = (case seen of Escaped => True; _ => False) | True => pure False
        True <- maybe (pure True) (\pos => before pos copy) after | False => pure False
        True <- before copy retire | False => pure False
        detach dst atUse (Just retire) v rest
      intact : RegionId -> Nat -> UOpId -> RegionId -> ST s ()
      intact r dst root home = do
        Just threat <- lookupST copies root | Nothing => pure ()
        use <- under blocks f.regions home r
        case overlap threat use of
          Apart _ => pure ()
          Possible => refuse dst root SharedRoot
      readUses : UOpId -> ST s Offers
      readUses u = lookupNatMapOr offers u (Group [] Anywhere [] [] Nothing)
      pending : RegionId -> Nat -> UOpId -> Offers -> ST s Offers
      pending r dst p g = do
        path <- siteOf r p
        pure ({ beforeCut $= ((path,dst) ::) } g)
      projected : RegionId -> Nat -> UOpId -> Offers -> ST s Offers
      projected r dst p g = do
        Just ((from,_),reset) <- findDom (fst . fst) r !(lookupNatMapOr released p []) | Nothing => pending r dst p g
        True <- dominates f.root from | False => pending r dst p g
        case reset of
          ResetCell => do
            path <- siteOf r p
            pure ({ afterCut $= ((path,dst) ::) } g)
          ReturnedCell => pending from dst p g
      offer : Bool -> RegionId -> Nat -> UOpId -> ST s ()
      offer checkChildren r dst u = do
        -- Only a single direct offer in a non-reentrant scope can
        -- exclude a sibling projection. A second offer or any unproven
        -- retirement widens the path permanently.
        g <- readUses u
        path <- ifST (isNil g.direct)
                  (ifST !(dominates f.root r) (siteOf r u) (pure Anywhere))
                  (pure Anywhere)
        insertST offers u ({ direct := dst :: g.direct, directPath := path } g)
        edges <- ancestry u
        let root = sourceOf u edges
        forEachST edges $ \(p,_) => do
          insertST offers p !(projected r dst p !(readUses p))
          Just (_,src) <- lookupST origin p | Nothing => pure ()
          whenST !(testBitST links.loans src) (consNatMap links.upstream dst (BorrowedParent src))
        whenST checkChildren $ whenJustST !(lookupST nested u) $ \descendants => do
          use <- siteOf r root
          forEachST descendants $ \(leaf,pc,threat) =>
            case overlap threat use of
              Apart _ => pure ()
              Possible => modifySTRef links.childLost ((dst,leaf,pc,AtValue f.fnId u SharedChild) ::)
        Just (home, source) <- lookupST origin root | Nothing => do
          Just v <- resultAtST defs u | Nothing => refuse dst root Unproven
          let AtCtor c = directTag v | EveryCtor => refuse dst root Unproven
          consNatMap links.failures dst (c,AtValue f.fnId root Unproven)
        -- A projected reset starts at this root even if detachment fails.
        unlessST checkChildren (consNatMap links.downstream source dst)
        -- Require a distinct credit and retirement of every backing
        -- before accepting a projected field as a new exclusive source.
        True <- detach dst r Nothing root edges | False => refuse dst u Unproven
        case edges of
          [] => link dst source
          ((_,_,key) :: more) =>
            consNatMap links.selected dst (source,key,map (snd . snd) more)
        intact r dst root home
      actuals : RegionId -> Nat -> List UOpId -> ST s ()
      actuals _ _ [] = pure ()
      actuals r dst (u :: us) = offer True r dst u >> actuals r (S dst) us
      incoming : Nat -> List UOpId -> ST s ()
      incoming _ [] = pure ()
      incoming dst (u :: us) = do
        d <- supplier u
        modifyST links.inbound dst (\old => Just (maybe d (cover d) old))
        incoming (S dst) us
      transfer : RegionId -> Endpoint -> List UOpId -> ST s ()
      transfer r dest args = do
        whenST (dest.internal && (not fn.internal || externalCalls calls f.fnId /= 0)) (incoming dest.inputs args)
        actuals r dest.inputs args
  forEachST f.regions $ \r => do
    whenJustST r.parent (\p => consNatMap children p r.rgnId)
    pos <- readSTRef next
    insertST sites r.rgnId pos
    forEachST r.args $ \a => do
      k <- readSTRef next
      writeSTRef next (S k)
      let TSum t = a.argTy | _ => pure ()
      insertST origin a.argId (r.rgnId,k)
      whenST (r.kind == RgnFnBody && not (fn.internal)) $
        modifySTRef links.boundaries ((t,k) ::)
      whenST (a.argMode == Borrow) (setBitST links.loans k)
      whenJustST (rootPromise a) (\_ => ignore (pushSTVec links.promised k))
      -- External entries can rely only on their declared contract.
      let supplied = case r.kind of
            RgnFnBody => a.argMode == Unique || fn.internal
            _ => isLabelKind r.kind
      unlessST (supplied && a.argMode /= Borrow) $
        refuse k a.argId (if a.argMode == Borrow then BorrowedInput else UnknownInput)
  forEachST f.nodes $ \n => do
    let add = \k => insertST origin n.nodeId (n.home,k)
    case (n.ty,n.instr,n.src) of
      (TSum _, InstCall callee, _) => whenJustST (factAt names callee) (add . (.result))
      (_, InstField _ _ _, [_]) => pure ()
      _ => do
        k <- readSTRef next
        let new = extra k n
        whenST (k /= new) $ do
          writeSTRef next new
          add k
          unlessST (isNil (aliases n)) (refuse k n.nodeId (Selection (aliases n)))
  -- Foreign borrowers and retaining writes can keep a copy.
  forEachST f.nodes $ \n => do
    case (n.ty, n.instr, n.src) of
      (TSum _, InstField _ c i, [parent]) => do
        edges <- ancestry parent
        site <- siteOf n.home (sourceOf parent edges)
        modifySTRef paths (\old =>
          let key = (parent,c,i) in
          Data.SortedMap.insert key (retainAt site (Data.SortedMap.lookup key old)) old)
      _ => pure ()
    case n.instr of
      InstCon t c (OpenFields _ _) => writeSTRef links.sealedInputs False
      InstCon t c _ => recordFields t c 0 n.src
      InstReuse t c _ => recordFields t c 0 (drop 1 n.src)
      InstLoad => unlessST (plainInput n.ty) (writeSTRef links.sealedInputs False)
      InstExtCall _ => unlessST (plainInput n.ty) (writeSTRef links.sealedInputs False)
      _ => pure ()
    let retained = if instrRetainsInSlot n.instr then n.src else case n.instr of
          InstDup => n.src
          InstExchange _ _ => maybe [] (\(_, v) => [v]) (exchangeTransfer n.src)
          InstExtCall _ => n.src
          _ => aliases n
    forEachST retained (expose (n.op == OpDup) n.home)
  -- Arena admission proves every region reaches this root. Visit the
  -- parent before its children regardless of physical storage order.
  -- Linked jumps into a join must be in the declaring scope. The
  -- parent reaches its exit first. Never inherit the jumping arm's
  -- choice in the join. Loop and value bodies have fresh histories.
  Right _ <- visitOnceCheckedST height [f.root] (\rid => do
    Just r <- lookupST blocks rid | Nothing => pure []
    kids <- lookupNatMapOr children rid []
    path <- maybe (pure []) (\p => lookupNatMapOr histories p []) (previous r)
    insertST histories rid (rid :: path)
    pos <- newSTRef 0
    forEachST (r.stmts ++ [r.term]) $ \id => do
      i <- readSTRef pos
      writeSTRef pos (S i)
      Just n <- resultAtST defs id | Nothing => pure ()
      case (n.instr,n.src) of
        (InstDup,[u]) => consNatMap retained u (r.rgnId,i)
        (InstDrop DropFull,[u]) => consNatMap released u ((r.rgnId,i),ReturnedCell)
        (InstReset _,u :: _) => consNatMap released u ((r.rgnId,i),ResetCell)
        _ => pure ()
      whenJustST (fieldsOf n) $ \(t,c,xs) => do
        Just (_,k) <- lookupST origin id | Nothing => pure ()
        actuals r.rgnId (S k) xs
        forRangeST 0 (length xs) (\j => consNatMap links.fields k ((t,c,j),S k + j))

      case n.instr of
        InstReset _ => whenJustST (head' n.src) $ \u => do
          tag <- do
            Just subj <- lookupST defs u | Nothing => pure Nothing
            let TSum sid = defTy subj | _ => pure Nothing
            let Just (_, sz) = lookupKey sid links.variants | Nothing => pure Nothing
            knownCtorIdWithCountST sz (if sz == 1 then Just 0 else Nothing)
              (resultAtST defs) (lookupST blocks) (S (length f.regions)) n.home u
          let demand = maybe EveryCtor AtCtor tag
              mark = \k => do
                modifyST links.resetTags k (\old => Just (maybe demand (cover demand) old))
                setBitST links.recycled k
          case !(lookupST origin u) of
            Just (home,k) => do
              mark k
              g <- readUses u
              once <- dominates f.root n.home
              borrowed <- testBitST links.loans k
              -- Only disjoint retirements can share an obligation.
              cut <- ifST (once && not borrowed) (map Just (siteOf n.home u)) (pure Nothing)
              insertST offers u (recordReset cut k g)
              intact n.home k u home
            Nothing => whenJustST !(lookupST origin n.nodeId) $ \(_,k) => do
              offer False n.home k u
              mark k
        InstJump r => do
          Just slot <- lookupST sites r | Nothing => pure ()
          actuals n.home slot n.src
        InstCall callee => whenJustST (factAt names callee) (\dst => transfer n.home dst n.src)
        InstTailCall callee => whenJustST (factAt names callee) (\dst => do
          transfer n.home dst n.src
          exits <- testBitST returns n.home
          whenST exits (link fn.result dst.result))
        InstReturn => do
          exits <- testBitST returns n.home
          whenST exits (forEachST n.src (offer True n.home fn.result))
        _ => unlessST (isNil (aliases n)) $ do
          Just (_,k) <- lookupST origin n.nodeId | _ => pure ()
          forEachST (aliases n) (offer True n.home k)
    pure kids) | Left _ => writeSTRef links.sealedInputs False

  groups <- readSTRef links.uses
  writeSTRef links.uses !(foldIdMap (\acc, v, g => case g of
      Group [] _ _ _ Nothing => acc
      Group [] _ [] _ _ => acc
      Group [_] _ [] [] Nothing => acc
      _ => (f.fnId,v,g) :: acc) groups offers)

-- Preserve the actual loan occurrence for the rejection diagnostic.
record Retainer (0 slots : List Nat) where
  constructor Retains
  slot : Nat
  0 evidence : Elem slot slots

-- The intact owner can leave through a different switch arm. Discharge
-- a projected use only when the two arms cannot run together.
compete : Exposure -> List Nat -> (Exposure,Nat) -> List Nat
compete direct ks (path,k) = case overlap path direct of
  Apart _ => ks
  Possible => k :: ks

-- A borrower may retain a reference inside a different result. Trace
-- that possibility through intervening forwarding loans. Count each
-- group of actual uses once, even with many loans of the same object.
closeLoans : Nat -> Supply s -> ST s ()
closeLoans size links = do
  retSeeds <- toListSTVec links.retains
  Right retainsView <- visitOnceCheckedST size retSeeds (\k => do
    sources <- lookupNatMapOr links.upstream k []
    foldListST (\acc, source => do
      let a = case source of SameValue i => i; BorrowedParent i => i
      pure (if !(testBitST links.loans a) then a :: acc else acc))
      [] (reverse sources)) | Left bad => insertST links.lost bad AtBoundary
  groups <- readSTRef links.uses
  forEachST groups $ \(name,v,Group direct directPath priorUses later cut) => do
    -- Compare actual switch sites only after seeing every sibling.
    -- A projection before retirement may overlap a later reset.
    let classify : (List Nat,List Nat) -> (Exposure,Nat) -> (List Nat,List Nat)
        classify (xs,ys) (path,k) = case cut of
          Nothing => (xs,compete directPath ys (path,k))
          Just (ps,_) => case contact ps path of
            Separate _ => (xs,k :: ys)
            MayMeet => (k :: xs,ys)
    let post = foldl (compete directPath) [] (reverse later)
        (early,late) = foldl classify ([],post) priorUses
    let lose : Nat -> Nat -> ST s ()
        lose loan k = insertST links.lost k (AtValue name v (Retained loan))
        prior : Nat -> ST s ()
        prior loan = forEachST direct (lose loan) >> whenJustST cut (lose loan . snd)
    Just (Retains loan _) <- retaining retainsView direct
      | Nothing => do
          Just (Retains loan _) <- retaining retainsView early
            | Nothing => whenJustST !(retaining retainsView late) (\x => forEachST direct (lose x.slot))
          prior loan
    prior loan
    forEachST early (lose loan)
    forEachST late (lose loan)
  where
    retaining : VisitedView Nat s -> (xs : List Nat) -> ST s (Maybe (Retainer xs))
    retaining view xs = seek xs (\x => x)
      where
        seek : (ys : List Nat) -> (0 embed : {k : Nat} -> Elem k ys -> Elem k xs) ->
               ST s (Maybe (Retainer xs))
        seek [] _ = pure Nothing
        seek (x :: rest) embed = do
          True <- memberVisited view x | False => seek rest (\p => embed (There p))
          pure (Just (Retains x (embed Here)))

-- Slots follow indexSlots. No node is kept alive by a diagnostic.
slotLabel : FnFacts (Maybe Endpoint) -> List FnGraph -> Nat -> String
slotLabel names fs k = case foldl owner Nothing fs of
  Nothing => "slot " ++ show k
  Just (f,first) => ownershipSubject f.fnName ++ " " ++
    (if k == first then "result" else args (S first) f.regions f.nodes)
  where
    owner : Maybe (FnGraph,Nat) -> FnGraph -> Maybe (FnGraph,Nat)
    owner current f = case factAt names f.fnId of
      Just e => if e.result <= k then Just (f,e.result) else current
      Nothing => current
    body : Nat -> List UOpNode -> String
    body _ [] = "slot " ++ show k
    body start (n :: ns) =
      let end = extra start n in
      if k < end then "r" ++ show n.home ++ " v" ++ show n.nodeId ++
        (if k == start then "" else " field " ++ show (minus k (S start)))
      else body end ns
    args : Nat -> List RegionNode -> List UOpNode -> String
    args start [] ns = body start ns
    args start (r :: rs) ns =
      let end = start + length r.args in
      if k < end then "r" ++ show r.rgnId ++ " argument " ++ show (S (minus k start))
      else args end rs ns

refusal : FnFacts (Maybe Endpoint) -> List FnGraph -> Nat -> Nat -> Obstacle -> UniquenessRefusal
refusal names fs k consumer why =
  MkUniquenessRefusal ("cannot establish exclusive ownership for " ++ label k ++
    " from " ++ cause why ++ if consumer == k then "" else " required by " ++ label consumer)
    "transfer the sole owner without retaining aliases"
  where
    label : Nat -> String
    label = slotLabel names fs
    reason : Objection -> String
    reason Unproven = "no exclusive origin or ordered release of the parent"
    reason SharedRoot = "a copy may survive on this path"
    reason SharedChild = "a field may still be aliased"
    reason BorrowedInput = "a borrowed argument conveys no exclusive credit"
    reason UnknownInput = "entry does not guarantee a sole owner"
    reason (Selection vs) = "may alias inputs " ++ show vs
    reason (Retained loan) = "a loan through " ++ label loan ++ " may retain an alias"
    cause : Obstacle -> String
    cause AtBoundary = "an external input with unverified fields"
    cause (AtValue fn v why) =
      let row = find (\g => g.fnId == fn) fs
          loc = do
            f <- row
            case find (\n => n.nodeId == v) f.nodes of
              Just n => Just n.home
              Nothing => map (.rgnId) (find (\r => any (\a => a.argId == v) r.args) f.regions)
      in maybe ("f" ++ show fn) (displayFnName . (.fnName)) row ++ maybe "" (\r => " r" ++ show r) loc ++ " v" ++ show v ++ " (" ++ reason why ++ ")"

||| The count verifier proves the actual credit is live. Require also
||| that its provenance is exclusive and every route to a promised
||| reset preserves that exclusivity, independently of schedule order.
public export
checkUniquenessPromises : (m : UIRModule) ->
                          (0 linked : LinkedProof PhPostMemory imports m) ->
                          Either UniquenessRefusal ()
checkUniquenessPromises m _ =
  if not (any hasUniqueSumParam m.fns) then Right ()
  else let calls = observeCalls m; (names, size) = indexSlots calls in runST $ \s => do
    let variants = keyIndex fst (map (\(t,cs) => (t,length cs)) m.sums)
    let links = Links !(newSTNatMap {s} size) !(newSTNatMap size) !(newSTNatMap size)
                      !(newSTVec 16) !(newSTVec 16) !(newSTBitSet size) !(newSTBitSet size)
                      !(newSTRef []) !(newSTNatMap size) variants !(newSTNatMap size)
                      !(newSTRef []) !(newSTNatMap size) !(newSTNatMap size) !(newSTNatMap size)
                      !(newSTRef []) !(newSTRef Data.SortedMap.empty) !(newSTRef True) !(newSTRef [])
    forEachST m.fns (indexSupply calls names links)
    forEachST !(readSTRef links.needsTag) $ \(k,c,dst,why) => do
      fact <- lookupNatMapOr links.inbound k EveryCtor
      case identify fact c of
        KnownField _ => pure ()
        MissingField => insertST links.lost dst why
    closeLoans size links
    startSeeds <- toListSTVec links.promised
    Right startsView <- visitOnceCheckedST size startSeeds (\u => lookupNatMapOr links.downstream u [])
      | Left bad => pure (Left (refusal names m.fns bad bad AtBoundary))
    -- Start exactly at reached resets. Traverse their predecessors
    -- with the observed discriminator, widening at conflicting uses.
    let required = Needed !(newSTNatMap size) !(newSTWorklist size) !(newSTRef False)
    forEachBitST links.recycled $ \k => do
      True <- memberVisited startsView k | False => pure ()
      request required !(lookupNatMapOr links.resetTags k EveryCtor) k k
    inventory <- readSTRef links.projections
    closed <- readSTRef links.sealedInputs
    table <- newSTRef (the (SortedMap FieldKey (Maybe Domain, List Nat)) Data.SortedMap.empty)
    fault <- newSTRef (the (Maybe (Nat, Obstacle)) Nothing)
    let demand : Domain -> FieldKey -> ST s ()
        demand want key = do
          old <- readSTRef table
          let (prior,sites) = fromMaybe (Nothing,[]) (Data.SortedMap.lookup key old)
          Just d <- pure (strengthen want prior) | Nothing => pure ()
          writeSTRef table (Data.SortedMap.insert key (Just d,sites) old)
          forEachST sites (\i => request required d i i)
        reach : Nat -> Domain -> (Nat,FieldKey,List FieldKey) -> ST s ()
        reach dst want (root,key@(_,c,_),rest) = case rest of
          [] => do
            let fact = fromMaybe EveryCtor (Data.SortedMap.lookup key inventory)
            unlessST (closed && restricts want fact) $ do
              request required (AtCtor c) dst root
              demand want key
          _ => do
            request required (AtCtor c) dst root
            pressFields demand want key rest
    drain <- drainDomainST size required $ \k => do
      (want,consumer) <- lookupNatMapOr required.scope k (EveryCtor,k)
      whenJustST !(lookupST links.lost k) (\why => writeSTRef fault (Just (k,why)))
      forEachST !(lookupNatMapOr links.failures k []) $ \(c,why) =>
        unlessST (restricts want (AtCtor c)) (writeSTRef fault (Just (k,why)))
      forEachST !(lookupNatMapOr links.upstream k []) $ \source => case source of
        SameValue i => request required want consumer i
        BorrowedParent _ => pure ()
      forEachST !(lookupNatMapOr links.selected k []) (reach k want)
      forEachST !(lookupNatMapOr links.fields k []) $ \(key@(_,c,_),src) => do
        let PossibleSite = arrival want c | ExcludedSite _ => pure ()
        old <- readSTRef table
        let (d,sites) = fromMaybe (Nothing,[]) (Data.SortedMap.lookup key old)
        writeSTRef table (Data.SortedMap.insert key (d,src :: sites) old)
        whenJustST d (\needed => request required needed src src)
    case drain of
      Drained => pure ()
      Residual _ => writeSTRef fault (Just (0, AtBoundary))
    keys <- readSTRef table
    roots <- readSTRef links.boundaries
    let active = mapMaybe (\(key,val) => if isJust (fst val) then Just key else Nothing) (Data.SortedMap.toList keys)
    forEachST roots $ \(t,k) =>
      whenST (any (\(a,_,_) => a == t) active && !(containsST required.scope k))
        (writeSTRef fault (Just (k,AtBoundary)))
    forEachST !(readSTRef links.childLost) $ \(k,leaf,pc,why) => do
      Just (want,_) <- lookupST required.scope k | Nothing => pure ()
      let PossibleSite = arrival want pc | ExcludedSite _ => pure ()
      whenST (maybe False (isJust . fst) (Data.SortedMap.lookup leaf keys))
        (writeSTRef fault (Just (k,why)))
    case !(readSTRef fault) of
      Nothing => pure (Right ())
      Just (k,why) => do
        (_,consumer) <- lookupNatMapOr required.scope k (EveryCtor,k)
        pure (Left (refusal names m.fns k consumer why))
