-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Prove credit balance before expansion, after specialization and across frame cuts.
module UOp.Pass.ExpandReuse.Ledger

import Array
import Concurrent.Parallel
import Data.Bits
import Data.Either
import Data.DPair
import Data.Nat
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Destination
import UOp.Pass.Inline.Graph
import UOp.Pass.Layout
import UOp.Pass.Tail.Loop
import UOp.Props

%hide Prelude.(>>)
%default total

-- Shallow resets are the sole reason the post-expansion ledger would
-- consult a different tag environment on the same body.
public export
0 NoShallow : FnGraph -> Type
NoShallow f = filter Destination.takesFields f.nodes = []

public export
data ReuseEdits : (0 before, after, pending : List FnGraph) -> Type where
  ReNil  : ReuseEdits [] [] []
  ReKeep : {0 f : FnGraph} -> (0 clean : NoShallow f) -> ReuseEdits xs ys todo ->
           ReuseEdits (f :: xs) (f :: ys) todo
  ReEdit : {0 f, g : FnGraph} -> (0 sig : graphSignature g = graphSignature f) ->
           ReuseEdits xs ys todo -> ReuseEdits (f :: xs) (g :: ys) (g :: todo)

public export
record ReuseRevision (0 input : List FnGraph) where
  constructor MkReuseRevision
  bodies  : List FnGraph
  pending : List FnGraph
  delta   : DeltaRow input bodies
  0 edits : ReuseEdits input bodies pending

public export
reuseModule : (m : UIRModule) -> ReuseRevision m.fns -> UIRModule
reuseModule m r = MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies

export
0 reuseEditsSigs : ReuseEdits xs ys todo ->
                   map UOp.Arena.Graph.graphSignature ys = map UOp.Arena.Graph.graphSignature xs
reuseEditsSigs ReNil = Refl
reuseEditsSigs (ReKeep {f} _ rest) = cong (graphSignature f ::) (reuseEditsSigs rest)
reuseEditsSigs (ReEdit sig rest) = cong2 (::) sig (reuseEditsSigs rest)

export
0 reuseResidual : (before : FnGraph -> Either e ()) -> (after : FnGraph -> Either h ()) ->
                  ((f : FnGraph) -> NoShallow f -> before f = Right () -> after f = Right ()) ->
                  ReuseEdits xs ys todo -> firstResult before xs = Right () ->
                  firstResult after todo = firstResult after ys
reuseResidual _ _ _ ReNil _ = Refl
reuseResidual before after preserve (ReKeep {f} clean rest) ok with (before f) proof paid
  _ | Left _ = case ok of {}
  _ | Right () = rewrite preserve f clean paid in reuseResidual before after preserve rest ok
reuseResidual before after preserve (ReEdit {f} {g} _ rest) ok with (before f)
  _ | Left _ = case ok of {}
  _ | Right () with (after g)
    _ | Left _ = Refl
    _ | Right () = reuseResidual before after preserve rest ok

-- A probe is an observation of the count, valid only until a possible
-- write. Each branch needs positive evidence for its own action.
data CellFact = NoCellFact | Probed UOpId UOpId | Unpack UOpId | Unshare UOpId

Eq CellFact where
  NoCellFact == NoCellFact = True
  Probed u x == Probed v y = u == v && x == y
  Unpack x == Unpack y = x == y
  Unshare x == Unshare y = x == y
  _ == _ = False

branchFact : UOpId -> SwitchFact -> CellFact
branchFact x (SoleKey 1) = Unpack x
branchFact x ExcludesZero = Unpack x
branchFact x (SoleKey 0) = Unshare x
branchFact x ExcludesOne = Unshare x
branchFact _ _ = NoCellFact

public export
record ReuseMetrics where
  constructor MkReuseMetrics
  totalDups, totalDrops, unexpandedResets, unexpandedReuses, shallowResets, knownNonNullReuses, sameCtorReuses : Nat
  isUniqueSwitches, hotPathDups, hotPathDrops, maxMaskPopcount, minHotFieldWrites : Nat

public export measureReuseMetrics : FnGraph -> ReuseMetrics
measureReuseMetrics fg = runST (\s => do
  nMap <- loadNodeTblST {s} fg.nodes
  rootsVec <- newSTVec {s} 8
  forEachST fg.nodes (\n => case (n.instr, n.src) of
    (InstSwitch arms defR, [sc]) => do
      Just candidate <- lookupST nMap sc | Nothing => pure ()
      let (_, [x], InstIsUnique) = viewNode candidate | _ => pure ()
      forEachST (switchEntries arms defR) (\(r, fact) => whenST (branchFact x fact == Unpack x)
        (ignore (pushSTVec rootsVec r)))
    _ => pure ())
  hotRoots <- toListSTVec rootsVec
  cTbl <- buildChildRgnTblST False fg.regions
  -- Count every switch, but visit overlapping hot subtrees just once.
  let rCap = spanning id (regionCapacity fg) hotRoots
  hotRgns <- newSTBitSet rCap
  _ <- visitOnceCheckedST rCap hotRoots (\r => setBitST hotRgns r >> lookupNatMapOr cTbl r [])
  hDups <- newSTRef {s} (the Nat 0); hDrops <- newSTRef {s} (the Nat 0)
  forEachST fg.nodes (\n => do inH <- testBitST hotRgns n.home; whenST inH (ifST (n.op == OpDup) (modifySTRef hDups S) (whenST (n.op == OpDrop) (modifySTRef hDrops S))))
  hd <- readSTRef hDups; hdr <- readSTRef hDrops
  let uses = mapMaybe reuse fg.nodes
      held = count (needsToken . fst) uses
      same = map snd (filter (keepsTag . fst) uses)
      maxM = foldl (\m, p => max m (cast (countBits64 (reuseMask (fst p))))) Z uses
      minW = case same of [] => Z; (r0 :: rs) => foldl min r0 rs
  pure (MkReuseMetrics (cnt (\n => n.op == OpDup)) (cnt (\n => n.op == OpDrop))
    (cnt (\n => n.instr == InstReset ReleaseFields)) (minus (length uses) held)
    (cnt (\n => case n.instr of InstReset (TakeFields _ _) => True; _ => False)) held
    (length same) (length hotRoots) hd hdr maxM minW))
  where
    cnt : (UOpNode -> Bool) -> Nat; cnt p = count p fg.nodes
    reuse : UOpNode -> Maybe (ReusePlan, Nat)
    reuse n = case (n.instr, n.src) of
      (InstReuse _ _ plan, _ :: fs) => Just (plan, minus (length fs) (cast (countBits64 (reuseMask plan))))
      _ => Nothing

public export
SlotKey : Type
SlotKey = (UOpId, Nat, Nat, Nat)

-- A live name has one reference plus any duplicates. A non-null token
-- is linear. Its presence fact cannot outlive its only reference.
public export
data Credit = Copies Nat | NonNullToken Nat Nat

export
Eq Credit where
  Copies i == Copies j = i == j
  NonNullToken s c == NonNullToken t d = s == t && c == d
  _ == _ = False

positive : Credit -> Nat
positive (Copies k) = S k
positive (NonNullToken _ _) = 1

export
quantity : Maybe Credit -> Nat
quantity = maybe 0 positive

-- The dispatcher pays the first credit with its ordinary argument.
-- Neither that payment nor a saved bulk transfer can reissue a token.
afterFirst : Credit -> Maybe Credit
afterFirst (Copies (S k)) = Just (Copies k)
afterFirst _ = Nothing

record CreditChange (0 available : Credit) (0 paid : Credit) where
  constructor Remainder
  left : Maybe Credit
  0 exact : positive available = positive paid + quantity left

withdraw : (available, paid : Credit) -> Maybe (CreditChange available paid)
withdraw (NonNullToken s c) (NonNullToken t d) =
  if s == t && c == d then Just (Remainder Nothing Refl) else Nothing
withdraw (Copies _) (NonNullToken _ _) = Nothing
withdraw (NonNullToken _ _) (Copies Z) = Just (Remainder Nothing Refl)
withdraw (NonNullToken _ _) (Copies (S _)) = Nothing
withdraw (Copies Z) (Copies Z) = Just (Remainder Nothing Refl)
withdraw available@(Copies (S k)) (Copies Z) = Just (Remainder (afterFirst available) Refl)
withdraw (Copies n) (Copies (S k)) =
  let rest = case minus n (S k) of Z => Nothing; S j => Just (Copies j)
  in case decNat (S n) (S (S k) + quantity rest) of
    Yes exact => Just (Remainder rest exact)
    No _ => Nothing

-- The ordinary argument transfer accounts for the first reference.
-- The dispatcher pays exactly the remainder once, preserving slot order.
0 debitOne : Maybe Credit -> Maybe (Maybe Credit)
debitOne Nothing = Just Nothing
debitOne (Just k) = map (.left) (withdraw k (Copies 0))

0 firstDebit : (k : Maybe Credit) -> debitOne k = Just (k >>= Ledger.afterFirst)
firstDebit Nothing = Refl
firstDebit (Just (NonNullToken _ _)) = Refl
firstDebit (Just (Copies 0)) = Refl
firstDebit (Just (Copies (S _))) = Refl

0 debitRest : Maybe Credit -> Maybe (Maybe Credit)
debitRest Nothing = Just Nothing
debitRest (Just k) = map (.left) (withdraw k k)

0 copiesPaid : (n : Nat) -> debitRest (Just (Copies n)) = Just Nothing
copiesPaid Z = Refl
copiesPaid (S n) with (decNat (S (S n)) (S (S n) + 0)) proof decision
  _ | Yes eq = rewrite sym (minusZeroN n) in rewrite decision in Refl
  _ | No contra = void (contra (sym (plusZeroRightNeutral _)))

0 secondDebit : (k : Maybe Credit) -> debitRest (k >>= Ledger.afterFirst) = Just Nothing
secondDebit Nothing = Refl
secondDebit (Just (NonNullToken _ _)) = Refl
secondDebit (Just (Copies Z)) = Refl
secondDebit (Just (Copies (S k))) = copiesPaid k

0 Settles : List (Maybe Credit) -> List (Maybe Credit) -> Type
Settles counts rest =
  (map debitOne counts = map Just rest,
   map debitRest rest = replicate (length counts) (the (Maybe (Maybe Credit)) (Just Nothing)))

0 rowDebit : (counts : List (Maybe Credit)) -> Settles counts (map (>>= Ledger.afterFirst) counts)
rowDebit [] = (Refl, Refl)
rowDebit (k :: ks) =
  let (first, rest) = rowDebit ks in
  (cong2 (::) (firstDebit k) first, cong2 (::) (secondDebit k) rest)

export
dispatchCredits : (counts : List (Maybe Credit)) -> Subset (List (Maybe Credit)) (Settles counts)
dispatchCredits counts = Element (map (>>= afterFirst) counts) (rowDebit counts)

-- A repeated child can observe a captured credit but must retain its
-- own copy before transferring it. Equality uses canonical key order.
record Balance where
  constructor Credits
  owned : SM.SortedMap UOpId Credit
  pinned : List UOpId
  freshLoad : Maybe UOpId
  fact : CellFact

Eq Balance where
  a == b = SM.toList a.owned == SM.toList b.owned &&
           a.pinned == b.pinned &&
           a.freshLoad == b.freshLoad && a.fact == b.fact

emptyBalance : Balance
emptyBalance = Credits SM.empty [] Nothing NoCellFact

deposit : Credit -> UOpId -> Balance -> Balance
deposit amount u b =
  let merged = case SM.lookup u b.owned of
        Nothing => amount
        Just old => Copies (positive old + minus (positive amount) 1)
  in {owned $= SM.insert u merged} b

grant : UOpId -> Balance -> Balance
grant = deposit (Copies 0)

nonNull : UOpId -> Balance -> Bool
nonNull u b = case SM.lookup u b.owned of Just (NonNullToken _ _) => True; _ => False

export
projection : Definition -> Maybe SlotKey
projection (Result n) = case (n.src, n.instr) of
  ([cell], InstField sid cid fi) => Just (cell,sid,cid,fi)
  _ => Nothing
projection _ = Nothing

-- A direct constructor remains the producer after its cell crosses a
-- call. A saved switch arm, in contrast, is outside every resumed arm.
public export
data TagOrigin = KnownProducer KnownTag | KnownArm KnownTag

public export
sameTagOrigin : TagOrigin -> TagOrigin -> Bool
sameTagOrigin (KnownProducer x) (KnownProducer y) = x.sumId == y.sumId && x.ctorId == y.ctorId
sameTagOrigin (KnownArm x) (KnownArm y) = x.sumId == y.sumId && x.ctorId == y.ctorId
sameTagOrigin _ _ = False

public export
record SlotOrigin where
  constructor MkSlotOrigin
  tag       : Maybe TagOrigin
  projected : Maybe SlotKey
  tagOf     : Maybe UOpId
  savedNode : Maybe UOpNode

public export
noSlotOrigin : SlotOrigin
noSlotOrigin = MkSlotOrigin Nothing Nothing Nothing Nothing

public export
record Origins where
  constructor FromCall
  tags   : SM.SortedMap UOpId TagOrigin
  fields : SM.SortedMap UOpId SlotKey
  tagOf  : SM.SortedMap UOpId UOpId
  saved  : SM.SortedMap UOpId UOpNode

public export
emptyOrigins : Origins
emptyOrigins = FromCall SM.empty SM.empty SM.empty SM.empty

sameListBy : (a -> a -> Bool) -> List a -> List a -> Bool
sameListBy _ [] [] = True
sameListBy eq (x :: xs) (y :: ys) = eq x y && sameListBy eq xs ys
sameListBy _ _ _ = False

sameMapBy : Eq k => (v -> v -> Bool) -> SM.SortedMap k v -> SM.SortedMap k v -> Bool
sameMapBy eq a b =
  sameListBy (\(k1, v1), (k2, v2) => k1 == k2 && eq v1 v2) (SM.toList a) (SM.toList b)

public export
sameOrigins : Origins -> Origins -> Bool
sameOrigins a b =
  sameMapBy sameTagOrigin a.tags b.tags &&
  sameMapBy (==) a.fields b.fields &&
  sameMapBy (==) a.tagOf b.tagOf &&
  sameMapBy (==) a.saved b.saved

-- A reset claims one exact tag. Check its provenance independently
-- of the projection names, including tags transported by a frame.
resetTags : Origins -> LayoutTable -> (fg : FnGraph) -> PendingChecks fg -> SM.SortedMap UOpId KnownTag
resetTags origins layouts fg facts = case facts.shallowResets of
  [] => SM.empty
  resets => tagsFor resets
  where
    tagsFor : List UOpNode -> SM.SortedMap UOpId KnownTag
    tagsFor resets = runST $ \s => do
      let cap = definitionCapacity fg
          height = regionCapacity fg
      nodes <- loadNodeTblST {s} fg.nodes
      args <- argumentTableST cap fg.regions
      blocks <- loadRgnTblST fg.regions
      tags <- newSTRef SM.empty
      forEachST resets $ \n => case n.src of
        x :: _ => do
          let local = inferKnownTagWithTagST layouts (lookupST nodes) (\sc => pure (SM.lookup sc origins.tagOf))
                        (lookupValueTyST nodes args) (lookupST blocks) height.size n.home x
          kt <- case SM.lookup x origins.tags of
            Just (KnownProducer k) => pure (Just k)
            Just (KnownArm k) => map (<|> Just k) local
            Nothing => local
          whenJustST kt (\k => modifySTRef tags (SM.insert n.nodeId k))
        _ => pure ()
      readSTRef tags

-- Each restored word carries its original multiplicity, independently
-- of the number of machine words used to represent it. Nothing denotes
-- a loan in a typed dispatcher slot. Charge a whole save at its terminal
-- so a child projection and its owner are read in the same environment.
public export
record FrameRights where
  constructor FrameRules
  grants : SM.SortedMap UOpId (List UOpId)
  via : List (UOpId, (UOpId, List UOpId))
  received : SM.SortedMap UOpId (Maybe Credit)
  sent : SM.SortedMap UOpId (List (UOpId, Credit))
  origins : Origins

public export
noFrameRights : FrameRights
noFrameRights = FrameRules SM.empty [] SM.empty SM.empty emptyOrigins

-- A live credit stops the search at this value. An uncounted view
-- instead depends on every possible backing value, including both
-- alternatives of a select. Missing, cyclic, or spent sources fail closed.
data Backing = Pinned | Spent | Through UOpId (List UOpId)

checkReads : Nat -> (UOpId -> Backing) -> SS.SortedSet UOpId -> SS.SortedSet UOpId ->
             List UOpId -> Either OwnershipError (SS.SortedSet UOpId)
checkReads _ _ _ verified [] = Right verified
checkReads fuel source visiting verified (u :: us) =
  if SS.contains u verified then checkReads fuel source visiting verified us
  else if SS.contains u visiting then Left (ErrUseAfterConsume u)
  else case source u of
    Spent => Left (ErrUseAfterConsume u)
    Pinned => checkReads fuel source visiting (SS.insert u verified) us
    Through v vs => case fuel of
      Z => Left (ErrUseAfterConsume u)
      S shorter => do
        done <- checkReads shorter source (SS.insert u visiting) verified (v :: vs)
        checkReads fuel source visiting (SS.insert u done) us

record Values where
  constructor IndexedValues
  depth : Nat
  slots : ById UOpId (Definition, Backing)

valuesAt : FrameRights -> LayoutTable -> FnGraph -> Values
valuesAt rights layouts fg =
  let cap = definitionCapacity fg
      nodeRows = map (\n => let d = Result n in (n.nodeId, (d, support d))) fg.nodes
      argRows = concatMap (\r => map (\a => let d = Argument r.rgnId a in (a.argId, (d, support d))) r.args) fg.regions
  in IndexedValues cap.size (byIdFromPairs (nodeRows ++ argRows))
  where
    support : Definition -> Backing
    -- A restored field with no credit left is still read through its cell.
    support (Argument _ a) = if a.argMode /= Borrow && requiresCredit layouts a.argTy
      then maybe Spent (\(cell, _) => Through cell []) (SM.lookup a.argId rights.origins.fields)
      else maybe Pinned (uncurry Through) (Data.List.lookup a.argId rights.via)
    support (Result n) =
      if isImmortalVal n || not (requiresCredit layouts n.ty) then Pinned
      else case loanParents n of [] => Spent; v :: vs => Through v vs

backingAt : Values -> (UOpId -> Bool) -> UOpId -> Backing
backingAt values credit u = case atId u values.slots of
  Nothing => Spent
  Just (_, Pinned) => Pinned
  Just (_, support) => if credit u then Pinned else support

readValues : Values -> (UOpId -> Bool) -> List UOpId -> Either OwnershipError ()
readValues values credit us =
  map (const ()) (checkReads values.depth (backingAt values credit) SS.empty SS.empty us)

-- Only the original function, without local credits or restored grants,
-- can establish that a spill is pinned across suspension.
export
data SplitReads : (0 table : LayoutTable) -> (0 g : FnGraph) -> Type where
  SourceReads : (values : Values) -> (0 exact : values = valuesAt Ledger.noFrameRights table g) ->
                SplitReads table g

export
prepareSplit : (table : LayoutTable) -> (g : FnGraph) -> SplitReads table g
prepareSplit table g = SourceReads (valuesAt noFrameRights table g) Refl

export
readableAtSplit : SplitReads table g -> UOpId -> Bool
readableAtSplit (SourceReads values _) u = isRight (readValues values (const False) [u])

record Ledger where
  constructor Accounts
  values : Values
  blocks : ById RegionId RegionNode
  creditLayouts : LayoutTable
  payload : UOpNode -> UOpId -> Bool
  aborts : UOpId -> List UOpId
  known : SM.SortedMap UOpId KnownTag
  signatures : Callees
  frames : FrameRights

Own : Type -> Type
Own = Either OwnershipError

definedAt : Ledger -> UOpId -> Maybe Definition
definedAt l u = map fst (atId u l.values.slots)

receive : Ledger -> UOpId -> Balance -> Balance
receive l u b = case SM.lookup u l.frames.received of
  Nothing => grant u b
  Just Nothing => {pinned $= (u ::)} b
  Just (Just k) => deposit k u b

slot : Ledger -> UOpId -> Maybe SlotKey
slot l u = (definedAt l u >>= projection) <|> SM.lookup u l.frames.origins.fields

borrowable : Balance -> UOpId -> Bool
borrowable b u = isJust (SM.lookup u b.owned) || elem u b.pinned

spend : Ledger -> Credit -> Balance -> UOpId -> Own Balance
spend l amount b u = do
  Just d <- pure (definedAt l u) | Nothing => Left (ErrUseAfterConsume u)
  if not (requiresCredit l.creditLayouts (defTy d)) || immortal d then Right b
    else case SM.lookup u b.owned of
      Just available => do
        Just change <- pure (withdraw available amount) | Nothing => Left (ErrUseAfterConsume u)
        Right ({owned $= maybe (SM.delete u) (SM.insert u) change.left, fact := NoCellFact} b)
      Nothing => case d of
        Argument _ a => Left (if a.argMode == Borrow then ErrConsumeBorrowed u else ErrUseAfterConsume u)
        Result _ => Left (ErrUseAfterConsume u)
  where
    immortal : Definition -> Bool
    immortal (Result n) = isImmortalVal n
    immortal _ = False

debit : Ledger -> Balance -> UOpId -> Own Balance
debit l = spend l (Copies 0)

readAt : Ledger -> UOpNode -> Balance -> UOpId -> Bool
readAt l n b u = borrowable b u || l.payload n u

-- Read all actuals in the old environment. Arguments passed by loan
-- must still have backing after the last simultaneous transfer.
transfer : Ledger -> Balance -> OperandModes -> UOpNode -> Own Balance
transfer l b modes n = do
  (after, loans) <- foldOperandModes spend (b, []) modes n.src
  _ <- readValues l.values (readAt l n after) loans
  Right after
  where
    spend : (Balance,List UOpId) -> UOpId -> OwnershipMode -> Own (Balance,List UOpId)
    spend (s, xs) u Borrow = Right (s, u :: xs)
    spend (s, xs) u _ = do s' <- debit l s u; Right (s', xs)

callModes : Ledger -> UOpId -> FnId -> Own OperandModes
callModes l u fn = case lookupCallee fn l.signatures of
  Just sig => Right (BySignature sig.params)
  Nothing => Left (ErrUnverifiedCredit u (CFUnknownCallee fn))

-- There is exactly one transition for each tracked slot in physical
-- order. Neither a missing name nor an extra credit can finish the row.
handoff : Ledger -> UOpId -> UOpId -> Nat -> Nat ->
          List FieldSlot -> List UOpId -> Balance -> Own Balance
handoff _ _ _ _ _ [] [] b = Right b
handoff l u cell sid cid (f :: fs) (v :: vs) b =
  if slot l v == Just (cell, sid, cid, f.logicalIdx)
    then handoff l u cell sid cid fs vs (grant v b)
    else Left (ErrUnverifiedCredit v CFUnpackSlotMismatch)
handoff _ u _ _ _ _ _ _ = Left (ErrUnverifiedCredit u CFUnpackFieldCount)

-- Each transferred field is an actual use before retirement. Charge
-- the parent once, then credit exactly the ordered list of witnesses.
reset : Ledger -> UOpId -> ResetMode -> Balance -> UOpId -> List UOpId -> Own Balance
reset l u ReleaseFields b cell [] = grant u <$> debit l b cell
reset l u ReleaseFields _ _ _ = Left (ErrUnverifiedCredit u CFReleaseCarriesFields)
reset l u (TakeFields sid cid) b cell fields = do
  True <- pure (b.fact == Unpack cell) | False => Left (ErrShallowResetNotUnique u cell)
  Just kt <- pure (SM.lookup u l.known) | Nothing => Left (ErrShallowResetUnknownTag u cell)
  True <- pure (sid == kt.sumId && cid == kt.ctorId) | False => Left (ErrShallowResetUnknownTag u cell)
  spent <- debit l b cell
  handoff l u cell sid cid (transferSlots l.creditLayouts kt) fields
          (deposit (NonNullToken sid cid) u spent)

-- A skipped write must name the very same field of the cell consumed
-- by this reset. After a suspension both ends are compared in the
-- original graph, never across two SSA namespaces.
unchanged : Ledger -> UOpId -> Nat -> Nat -> Bits64 -> Bits64 -> List UOpId -> Bool
unchanged _ _ _ _ 0 _ _ = True
unchanged l token s c mask holes fields = case definedAt l token of
  Just (Result n) => fromReset n (slot l)
  Just (Argument _ _) => case SM.lookup token l.frames.origins.saved of
    Just n => fromReset n (\u => SM.lookup u l.frames.origins.saved >>= projection . Result)
    Nothing => False
  Nothing => False
  where
    verify : Nat -> UOpId -> (UOpId -> Maybe SlotKey) -> Nat -> Bits64 -> Bits64 -> List UOpId -> Bool
    verify Z _ _ _ bits _ _ = bits == 0
    verify (S k) x atSlot i bits hbits fs =
      if bits == 0 then True
      else if (hbits .&. 1) /= 0
        then (bits .&. 1) == 0 && verify k x atSlot (S i) (shiftR bits 1) (shiftR hbits 1) fs
        else case fs of
          [] => False
          u :: us => ((bits .&. 1) == 0 || atSlot u == Just (x,s,c,i)) &&
                     verify k x atSlot (S i) (shiftR bits 1) (shiftR hbits 1) us

    fromReset : UOpNode -> (UOpId -> Maybe SlotKey) -> Bool
    fromReset n atSlot = case (n.src,n.instr) of
      (x :: _, InstReset _) => verify 64 x atSlot 0 mask holes fields
      _ => False

-- A managed load lends only to its immediately following retain.
-- A pending probe can cross pure work but cannot survive an RC change.
charge : Ledger -> Balance -> UOpNode -> Own Balance
charge l before n = do
  let u = n.nodeId
      st = {freshLoad := Nothing} before
      read : UOpId -> Bool
      read v = (n.op == OpDup && before.freshLoad == Just v) || borrowable st v
      stable = case (st.fact, n.instr) of
        (Unshare _, InstDup) => st
        (_, InstDup) => {fact := NoCellFact} st
        _ => if instrInvalidatesHeapReads n.instr then {fact := NoCellFact} st else st
      produce : Balance -> Balance
      produce = if requiresCredit l.creditLayouts n.ty && not (isImmortalVal n) then grant u else id
  case (n.instr, n.src) of
    -- The original stack slot was moved into the loop. Its final take
    -- extracts the completed value, never a second copy of that credit.
    (InstHole HoleTake, [_]) => Right (produce stable)
    _ => do
      _ <- readValues l.values read n.src
      case n.instr of
        InstConst _ => Right (produce stable)
        InstAlu _ => Right stable
        InstCast _ => Right (if n.ty == TBig then produce stable else stable)
        InstWhere => Right stable
        InstGuard _ _ _ => Right stable
        InstSwitch _ _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpSwitch))
        InstCon _ _ _ => produce <$> foldlM (debit l) stable n.src
        InstField _ _ _ => Right stable
        InstTag => Right stable
        InstLambda _ _ => Left (ErrUnverifiedCredit u (CFUnloweredOp OpLambda))
        InstApply => Left (ErrUnverifiedCredit u (CFUnloweredOp OpApply))
        InstMemoDelay _ _ => Left (ErrUnverifiedCredit u (CFUnloweredOp OpMemoDelay))
        InstMemoForce _ => Left (ErrUnverifiedCredit u (CFUnloweredOp OpMemoForce))
        InstArrayBuild _ _ => Right (produce stable)
        InstArrayIndex => Right stable
        InstArrayView _ => Right stable
        InstRange _ _ => Right stable
        InstReduce _ _ _ => Right stable
        InstSync _ => Right stable
        InstAlloc _ => Right (produce stable)
        InstLoad => Right ({freshLoad := if requiresCredit l.creditLayouts n.ty then Just u else Nothing} stable)
        InstStore => Right stable
        InstExchange _ _ => do
          Just (loans, v) <- pure (exchangeTransfer n.src)
            | Nothing => Left (ErrUnverifiedCredit u CFInvalidExchange)
          after <- debit l stable v
          _ <- readValues l.values (borrowable after) loans
          Right (produce after)
        InstArrayUpdate _ => Right stable
        InstShuffle _ => Right stable
        InstDup => case n.src of
          [v] => do
            Just d <- pure (definedAt l v) | Nothing => Left (ErrUseAfterConsume v)
            False <- pure (isStrictlyLinearTy (defTy d)) | True => Left (ErrDupLinearCapability v)
            let keep = case d of Result val => not (isImmortalVal val); _ => True
            Right (if keep && requiresCredit l.creditLayouts (defTy d) then grant v stable else stable)
          _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpDup))
        InstDrop dk => case (dk, n.src) of
          (DropToken, [t]) => if nonNull t st then debit l stable t else Left (ErrDropTokenNotNonNull u t)
          (DropUnshare, [v]) =>
            if st.fact == Unshare v then debit l stable v
            else Left (if st.fact == Unpack v then ErrUnshareOnKnownUnique u v else ErrUnshareNotShared u v)
          (DropFull, [v]) =>
            case map defTy (definedAt l v) of
              Just TReuseTok => Left (ErrUnverifiedCredit u (CFInvalidStmt OpDrop))
              _ => debit l stable v
          (DropUniqueDeep, [v]) =>
            if st.fact == Unpack v then debit l stable v
            else Left (ErrUnshareNotShared u v)
          (DropMaybeToken, [v]) => debit l stable v
          _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpDrop))
        InstIsUnique => case n.src of
          [x] => Right ({fact := Probed u x} st)
          _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpIsUnique))
        InstReset mode => case n.src of
          v :: fields => reset l u mode st v fields
          [] => Left (ErrUnverifiedCredit u CFResetMissingCell)
        InstReuse sid cid plan => case n.src of
          t :: fs => do
            _ <- case SM.lookup t st.owned of
                   Just (NonNullToken s c) => do
                     let bytes = \sumId, tag => findSum sumId l.creditLayouts >>= (\si => cellBytes si tag)
                         mismatch = ErrUnverifiedCredit u CFReuseTagMismatch
                     _ <- when (keepsTag plan && (s /= sid || c /= cid)) (Left mismatch)
                     Just size <- pure (bytes s c) | Nothing => Left mismatch
                     unless (bytes sid cid == Just size) (Left mismatch)
                   _ => when (needsToken plan) (Left (ErrReuseKnownNonNullBadTok u t))
            _ <- unless (unchanged l t sid cid (reuseMask plan) (reuseHoleMask plan) fs)
                   (Left (ErrUnverifiedCredit u CFReuseMaskUnchanged))
            produce <$> foldlM (debit l) stable n.src
          [] => Left (ErrUnverifiedCredit u (CFInvalidStmt OpReuse))
        InstHole hk => case hk of
          HoleFill => foldlM (debit l) stable n.src
          HoleRoot => Right (produce stable)
          HoleField _ => Right (produce stable)
          HoleTake => Left (ErrUnverifiedCredit u (CFInvalidStmt OpHole))
        InstFrameOp fk _ => case fk of
          FrameFieldLoad =>
            if requiresCredit l.creditLayouts n.ty then Right (receive l u stable) else Right stable
          FramePush => Right stable
          FramePop => Right stable
          FrameTop => Right stable
          FrameFieldStore => Right stable
        InstCall callee => do modes <- callModes l u callee; produce <$> transfer l stable modes n
        InstTailCall _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpTailCall))
        InstExtCall target => produce <$> transfer l stable (externalModes target (length n.src)) n
        InstReturn => Left (ErrUnverifiedCredit u (CFInvalidStmt OpReturn))
        InstJump _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpJump))
        InstCrash _ _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpCrash))

-- Only executable edges move rights. Declarations themselves are free.
-- The residual state is measured after debiting actuals and before
-- rebinding block arguments, so even a nullary jump checks captures.
Headers : Type
Headers = List (RegionId, Balance)

-- A call snapshot shares the persistent credit table. The callee result
-- has its own continuation parameter and can never be a capture.
Residual : Type
Residual = SM.SortedMap UOpId Credit

Sites : Type
Sites = SM.SortedMap UOpId (List Residual)

-- A call is observed after paying its actuals. The walk cannot inspect
-- the observation state, and no observer can change the running balance.
Observe : Type -> Type
Observe history = UOpId -> Residual -> history -> history

record Seen (0 history : Type) where
  constructor Visited
  blocks : SM.SortedMap RegionId (List (Headers, Balance))
  sites : history

bindArgument : Ledger -> Balance -> BlockArg -> Own Balance
bindArgument l b a =
  if a.argMode == Borrow then
    if isStrictlyLinearTy a.argTy then Left (ErrConsumeBorrowed a.argId) else Right b
    else Right (if requiresCredit l.creditLayouts a.argTy then receive l a.argId b else b)

-- Expand a multiset only to render the complete diagnostic.
leaks : Balance -> List UOpId
leaks b = concatMap (\(u,k) => replicate (positive k) u) (SM.toList b.owned)

finish : RegionId -> Balance -> Own ()
finish rid b = if null b.owned then Right () else Left (ErrLeakAtTerminator (leaks b) rid)

capture : Balance -> Balance
capture b = {pinned := map fst (SM.toList b.owned) ++ b.pinned} emptyBalance

walk : {0 history : Type} -> Observe history -> Ledger -> Nat -> Headers -> RegionId ->
       Balance -> Seen history -> Own (Seen history)
walk observe l depth headers rid entry seen = do
  Just r <- pure (atId rid l.blocks) | Nothing => Left (ErrBranchOwnershipMismatch rid (leaks entry) [])
  let base = if isLabelKind r.kind then {fact := NoCellFact, freshLoad := Nothing} entry else entry
  case Data.List.lookup rid headers of
    Just invariant => if r.kind == RgnLoop && base == invariant then Right seen
                      else Left (ErrBranchOwnershipMismatch rid (leaks invariant) (leaks base))
    Nothing => case depth of
      Z => Left (ErrBranchOwnershipMismatch rid [] (leaks base))
      S less => do
        let arrivals = fromMaybe [] (SM.lookup rid seen.blocks)
        if elem (headers,base) arrivals then Right seen else do
          let more = if r.kind == RgnLoop then (rid,base) :: headers else headers
              visited = {blocks $= SM.insert rid ((headers,base) :: arrivals)} seen
          start <- foldlM (bindArgument l) base r.args
          (end, next) <- foldlM (step less) (start, visited) r.stmts
          t <- binding r.term
          _ <- readValues l.values (readAt l t end) t.src
          case (t.instr, t.src) of
            (InstReturn, _) => next <$ (foldlM (debit l) end t.src >>= discharge t)
            (InstTailCall callee, _) => do
              modes <- callModes l t.nodeId callee
              next <$ (transfer l end modes t >>= discharge t)
            (InstSwitch arms def, [sc]) =>
              foldlM (\acc, (dest, fact) => walk observe l less more dest (arm end sc fact) acc)
                     next (switchEntries arms def)
            (InstJump dest, _) => do
              Just target <- pure (atId dest l.blocks)
                | Nothing => Left (ErrBranchOwnershipMismatch dest t.src [])
              after <- transfer l end (ByArguments target.args) t
              walk observe l less more dest after next
            (InstCrash _ _, _) => next <$ (foldlM (debit l) end (l.aborts t.nodeId) >>= finish rid)
            _ => Left (ErrUnverifiedCredit t.nodeId CFInvalidTerminator)
  where
    move : Balance -> (UOpId, Credit) -> Own Balance
    move b (u, k) = spend l k b u

    discharge : UOpNode -> Balance -> Own ()
    discharge t b = case SM.lookup t.nodeId l.frames.sent of
      Nothing => finish rid b
      Just us => do final <- foldlM move b us; finish rid final

    binding : UOpId -> Own UOpNode
    binding u = case definedAt l u of
      Just (Result n) => Right n
      _ => Left (ErrUnverifiedCredit u CFMissingInstruction)

    arm : Balance -> UOpId -> SwitchFact -> Balance
    arm st sc f = case st.fact of
      Probed u x => if u == sc then {fact := branchFact x f} st else st
      _ => st

    step : Nat -> (Balance, Seen history) -> UOpId -> Own (Balance, Seen history)
    step less (b, visited) u = do
      n <- binding u
      after <- charge l b n
      next <- foldlM (\acc, child => do
        Just body <- pure (atId child l.blocks)
          | Nothing => Left (ErrBranchOwnershipMismatch child (leaks b) [])
        let initial = if isIsolatedKind body.kind then emptyBalance else capture b
        walk observe l less [] child initial acc) visited (childRegionsOfNode n)
      Right (after, if n.op == OpCall then {sites $= observe u after.owned} next else next)

||| A jump reads its entire actual vector in the old environment.
||| A Borrow slot must outlive every local credit that could move or
||| be spent in the destination. Assume that invariant on the source
||| slots, then check every edge, including repeats to an outer loop.
||| At the boundary the caller supplies the initial loans. A saved
||| frame can additionally pin a value at one particular transfer.
verifyTransfers : Ledger -> List UOpNode -> Own ()
verifyTransfers l = traverse_ incoming
  where
    authorized : UOpNode -> UOpId -> Bool
    authorized n u = l.payload n u ||
      maybe False (elem u) (SM.lookup n.nodeId l.frames.grants)

    recordLoan : List UOpId -> UOpId -> OwnershipMode -> Own (List UOpId)
    recordLoan loans u Borrow = Right (u :: loans)
    recordLoan loans _ _ = Right loans

    transfer : UOpNode -> OperandModes -> Own ()
    transfer n modes = do
      loans <- foldOperandModes recordLoan [] modes n.src
      case loans of
        [] => Right ()
        _ => readValues l.values (authorized n) loans

    incoming : UOpNode -> Own ()
    incoming n = case n.instr of
      InstJump bid => case atId bid l.blocks of
        Nothing => Left (ErrBranchOwnershipMismatch bid n.src [])
        Just target => transfer n (ByArguments target.args)
      InstTailCall callee => case lookupCallee callee l.signatures of
        Nothing => Left (ErrUseAfterConsume n.nodeId)
        Just sig => transfer n (BySignature sig.params)
      _ => Right ()

checkBalance : {0 roots : List1 FnId} -> {0 lifted : Maybe Handoff} ->
               Observe history -> history -> FrameRights -> (layouts : LayoutTable) ->
               SM.SortedMap UOpId KnownTag -> (sigs : Callees) ->
               (fg : FnGraph) -> Destinations layouts roots sigs lifted fg -> Own history
checkBalance observe initial rights layouts known sigs fg ok = do
  let ledger = Accounts (valuesAt rights layouts fg) (byIdFromKeyed (.rgnId) fg.regions)
                        layouts (anchored ok) (abortCredits ok) known sigs rights
  seen <- walk observe ledger (length fg.regions) [] fg.root emptyBalance (Visited SM.empty initial)
  _ <- verifyTransfers ledger fg.nodes
  Right seen.sites

audit : Observe ()
audit _ _ () = ()

remember : Observe Sites
remember u paid sites = SM.insert u (paid :: fromMaybe [] (SM.lookup u sites)) sites

expanded : {0 roots : List1 FnId} -> {0 lifted : Maybe Handoff} ->
           Observe history -> history -> FrameRights -> (layouts : LayoutTable) -> (sigs : Callees) ->
           (fg : FnGraph) -> PendingChecks fg -> Destinations layouts roots sigs lifted fg -> Own history
expanded observe initial rights layouts sigs fg facts =
  checkBalance observe initial rights layouts (resetTags rights.origins layouts fg facts) sigs fg

-- The post-tail walk is the only consumer of suspended balances. The
-- graph, the layout, the exact Callees environment, and the successful walk are erased indices.
export
data CallCredits : (0 table : LayoutTable) -> (0 sigs : Callees) -> (0 g : FnGraph) -> Type where
  Discharged : {0 roots : List1 FnId} -> {0 facts : PendingChecks g} ->
               {0 dest : Destinations table roots sigs Nothing g} ->
               (0 exact : expanded Ledger.audit () Ledger.noFrameRights table sigs g facts dest = Right ()) ->
               CallCredits table sigs g
  Saved : {0 roots : List1 FnId} -> {0 facts : PendingChecks g} ->
          {0 dest : Destinations table roots sigs Nothing g} -> (sites : Sites) ->
          (0 exact : expanded Ledger.remember SM.empty Ledger.noFrameRights table sigs g facts dest = Right sites) ->
          CallCredits table sigs g

export
remainingAmount : CallCredits table sigs g -> UOpId -> UOpId -> Either OwnershipError (Maybe Credit)
remainingAmount (Discharged _) site _ = Left (ErrUnverifiedCredit site CFMissingSuspension)
remainingAmount (Saved sites _) site u = do
  Just (b :: bs) <- pure (SM.lookup site sites)
    | _ => Left (ErrUnverifiedCredit site CFMissingSuspension)
  False <- pure (site == u) | True => Left (ErrUnverifiedCredit u CFCallResultNotCapture)
  foldlM agree (SM.lookup u b) bs
  where
    agree : Maybe Credit -> Residual -> Own (Maybe Credit)
    agree prior next = do
      let now = SM.lookup u next
      case (prior, now) of
        (Just (NonNullToken _ _), Just (Copies 0)) => Right now
        (Just (Copies 0), Just (NonNullToken _ _)) => Right prior
        _ => if prior == now then Right prior
               else Left (ErrUnverifiedCredit site (CFPathDependentCapture u))

export
remainingCredit : CallCredits table sigs g -> UOpId -> UOpId -> Either OwnershipError Nat
remainingCredit cs site u = quantity <$> remainingAmount cs site u

-- Keep each balance at its source position, including acyclic members.
-- A row stores the graph and its credits together, with no second list.
data PaidRows : (0 table : LayoutTable) -> (0 sigs : Callees) -> (0 fs : List FnGraph) -> Type where
  EmptyRows : PaidRows table sigs []
  PaidRow : (g : FnGraph) -> CallCredits table sigs g ->
            PaidRows table sigs gs -> PaidRows table sigs (g :: gs)

export
data Counted : (0 table : LayoutTable) -> (0 sigs : Callees) -> (0 m : UIRModule) -> Type where
  CheckedCalls : List (List FnId) -> PaidRows table sigs m.fns -> Counted table sigs m

export
foldCounted : Counted table sigs m -> a ->
              (a -> (g : FnGraph) -> CallCredits table sigs g -> a) -> a
foldCounted (CheckedCalls _ rows) initial step = go initial rows
  where
    go : a -> PaidRows table sigs fs -> a
    go acc EmptyRows = acc
    go acc (PaidRow g credit rest) = go (step acc g credit) rest

export
forCountedST : Counted table sigs m ->
               ((g : FnGraph) -> CallCredits table sigs g -> ST s ()) -> ST s ()
forCountedST (CheckedCalls _ rows) step = go rows
  where
    go : PaidRows table sigs fs -> ST s ()
    go EmptyRows = pure ()
    go (PaidRow g credit rest) = step g credit >> go rest

export
frameGroups : Counted table sigs m -> List (List FnId)
frameGroups (CheckedCalls groups _) = groups

-- Before reset expansion there are no shallow grants or open destinations.
verifyIndexed : (layouts : LayoutTable) -> (roots : List1 FnId) -> (sigs : Callees) ->
                FnGraph -> Either OwnershipError ()
verifyIndexed layouts roots sigs fg =
  initialRow {table = layouts} {roots} {sigs} fg
    (checkBalance audit () noFrameRights layouts SM.empty sigs fg)

export
data Charged : (0 table : LayoutTable) -> (0 roots : List1 FnId) ->
               (0 sigs : Callees) -> (0 fs : List FnGraph) -> Type where
  Accepted : (0 paid : firstResult (verifyIndexed table paidRoots sigs) fs = Right ()) ->
             Charged table paidRoots sigs fs

export
verifyModulePerceus : (table : LayoutTable) -> (m : UIRModule) ->
                      (p : LinkedProof PhPostMemory imports m) ->
                      Either OwnershipError (Charged table m.roots (linkedSignatures p) m.fns)
verifyModulePerceus table m p with (firstResult (verifyIndexed table m.roots (linkedSignatures p)) m.fns) proof valid
  _ | Left err = Left err
  _ | Right () = Right (Accepted valid)

recordSites : {0 roots : List1 FnId} -> Bool -> (table : LayoutTable) -> (sigs : Callees) ->
              (g : FnGraph) -> PendingChecks g ->
              Destinations table roots sigs Nothing g -> Own (CallCredits table sigs g)
recordSites False table sigs g facts dest with (expanded audit () noFrameRights table sigs g facts dest) proof exact
  _ | Left err = Left err
  _ | Right () = Right (Discharged {roots} {facts} {dest} exact)
recordSites True table sigs g facts dest with (expanded remember SM.empty noFrameRights table sigs g facts dest) proof exact
  _ | Left err = Left err
  _ | Right sites = Right (Saved {roots} {facts} {dest} sites exact)

export
verifySpecializations : (layouts : LayoutTable) -> (m : UIRModule) -> (linked : LinkedProof PhPostTRMC imports m) ->
                        Either (String, OwnershipError) (Counted layouts (linkedSignatures linked) m)
verifySpecializations layoutTable m linked = do
  let groups = suspendingGroups m
      suspending = factsFrom False m.nextFn (map (, True) (concat groups))
  CheckedCalls groups <$> collect (linkedSignatures linked) suspending m.fns
  where
    collect : (sigs : Callees) -> FnFacts Bool -> (gs : List FnGraph) ->
              Either (String, OwnershipError) (PaidRows layoutTable sigs gs)
    collect _ _ [] = Right EmptyRows
    collect sigs suspending (g :: gs) = do
      let keep = factAt suspending g.fnId
          facts = pendingChecks g
      balance <- linkedRow layoutTable m.roots sigs g facts (recordSites keep layoutTable sigs g facts)
      PaidRow g balance <$> collect sigs suspending gs

export
verifyRestored : {0 roots : List1 FnId} -> {0 lifted : Maybe Handoff} ->
                 FrameRights -> (layouts : LayoutTable) -> (sigs : Callees) -> (fg : FnGraph) ->
                 PendingChecks fg -> Destinations layouts roots sigs lifted fg -> Either OwnershipError ()
verifyRestored = expanded audit ()

specialized : LayoutTable -> List1 FnId -> Callees -> FnGraph -> Either (String, OwnershipError) ()
specialized layouts roots sigs f =
  let facts = pendingChecks f in
  linkedRow layouts roots sigs f facts (verifyRestored noFrameRights layouts sigs f facts)

-- Without a shallow reset, the two walks have identical rights, layout,
-- tag map and signature environment. A successful standalone check has
-- also proved the absence of any open destination.
0 kept : (table : LayoutTable) -> (roots : List1 FnId) -> (sigs : Callees) ->
         (f : FnGraph) -> NoShallow f -> verifyIndexed table roots sigs f = Right () ->
         specialized table roots sigs f = Right ()
kept table roots sigs f none ok =
  trans (cong (\tags => linkedRow table roots sigs f (pendingChecks f)
                  (checkBalance audit () noFrameRights table tags sigs f)) noTags)
        (initialPaid table roots sigs f (checkBalance audit () noFrameRights table SM.empty sigs f) ok)
  where
    0 noTags : resetTags Ledger.noFrameRights.origins table f (pendingChecks f) = SM.empty
    noTags = rewrite trans (sym (pendingChecks f).exactResets) none in Refl

-- The residual scan checks only `r.pending` and proves the answer equals a
-- full post-expansion scan over `r.bodies`. Unchanged `NoShallow` bodies reuse
-- their pre-expansion credit proof via `linkedSignaturesEq` + `kept`.
export
checkSpecializations : (table : LayoutTable) -> (m : UIRModule) ->
                       (0 prior : LinkedProof PhPostMemory imports m) ->
                       (0 paid : Charged table m.roots (linkedSignatures prior) m.fns) ->
                       (r : ReuseRevision m.fns) ->
                       (linked : LinkedProof PhPostMemory imports (reuseModule m r)) ->
                       Subset (Either (String, OwnershipError) ())
                         (\answer => answer = firstResult
                           (specialized table m.roots (linkedSignatures linked)) r.bodies)
checkSpecializations table m prior (Accepted paid) r admission =
  Element (firstResult (specialized table m.roots (linkedSignatures admission)) r.pending)
          (reuseResidual (verifyIndexed table m.roots (linkedSignatures prior))
                         (specialized table m.roots (linkedSignatures admission))
                         preserve r.edits paid)
  where
    0 sameSigs : linkedSignatures admission = linkedSignatures prior
    sameSigs = linkedSignaturesEq {m1 = m} {m2 = reuseModule m r}
                 Refl Refl (reuseEditsSigs r.edits) prior admission

    0 preserve : (f : FnGraph) -> NoShallow f ->
                 verifyIndexed table m.roots (linkedSignatures prior) f = Right () ->
                 specialized table m.roots (linkedSignatures admission) f = Right ()
    preserve f clean ok =
      rewrite sameSigs in kept table m.roots (linkedSignatures prior) f clean ok
