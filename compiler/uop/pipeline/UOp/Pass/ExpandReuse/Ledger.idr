-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Credit balance checker before expansion, after specialization and across frame cuts.
module UOp.Pass.ExpandReuse.Ledger

import Data.Bits
import Data.DPair
import Data.Either
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Destination
import UOp.Pass.Graph
import UOp.Pass.Layout
import UOp.Pass.Tail.Loop
import UOp.Props

%hide Prelude.(>>)
%default total

public export
record ReuseRevision (0 input : List FnGraph) where
  constructor MkReuseRevision
  bodies  : List FnGraph
  pending : List FnGraph
  delta   : DeltaRow input bodies

public export
reuseModule : (m : UIRModule) -> ReuseRevision m.fns -> UIRModule
reuseModule m r = MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies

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

afterFirst : Credit -> Maybe Credit
afterFirst (Copies (S k)) = Just (Copies k)
afterFirst _ = Nothing

-- The ordinary argument transfer accounts for the first reference.
-- The dispatcher pays the remainder once, preserving slot order.
export
dispatchCredits : List (Maybe Credit) -> List (Maybe Credit)
dispatchCredits = map (>>= afterFirst)

withdraw : Credit -> Credit -> Maybe (Maybe Credit)
withdraw (NonNullToken s c) (NonNullToken t d) = if s == t && c == d then Just Nothing else Nothing
withdraw (Copies _) (NonNullToken _ _) = Nothing
withdraw (NonNullToken _ _) (Copies Z) = Just Nothing
withdraw (NonNullToken _ _) (Copies (S _)) = Nothing
withdraw (Copies Z) (Copies Z) = Just Nothing
withdraw available@(Copies (S _)) (Copies Z) = Just (afterFirst available)
withdraw (Copies n) (Copies (S k)) =
  if n < S k then Nothing
  else Just (case minus n (S k) of Z => Nothing; S j => Just (Copies j))

record Balance where
  constructor Credits
  owned     : SM.SortedMap UOpId Credit
  pinned    : SS.SortedSet UOpId
  freshLoad : Maybe UOpId
  fact      : CellFact

sameOwnedMap : SM.SortedMap UOpId Credit -> SM.SortedMap UOpId Credit -> Bool
sameOwnedMap a b = case (SM.leftMost a, SM.leftMost b) of
  (Nothing, Nothing) => True
  (Just x, Just y) => x == y && SM.toList a == SM.toList b
  _ => False

samePinnedSet : SS.SortedSet UOpId -> SS.SortedSet UOpId -> Bool
samePinnedSet a b =
  if null a && null b then True
  else if null a || null b then False
  else a == b

Eq Balance where
  a == b = a.fact == b.fact && a.freshLoad == b.freshLoad &&
           samePinnedSet a.pinned b.pinned && sameOwnedMap a.owned b.owned

emptyBalance : Balance
emptyBalance = Credits SM.empty SS.empty Nothing NoCellFact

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
  ([cell], InstField sid cid fi) => Just (cell, sid, cid, fi)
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

resetTags : Origins -> LayoutTable -> (fg : FnGraph) -> PendingChecks fg -> SM.SortedMap UOpId KnownTag
resetTags origins layouts fg facts = case facts.shallowResets of
  [] => SM.empty
  resets => runST $ \s => do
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

public export
record FrameRights where
  constructor FrameRules
  grants   : SM.SortedMap UOpId (List UOpId)
  via      : List (UOpId, (UOpId, List UOpId))
  received : SM.SortedMap UOpId (Maybe Credit)
  sent     : SM.SortedMap UOpId (List (UOpId, Credit))
  origins  : Origins

public export
noFrameRights : FrameRights
noFrameRights = FrameRules SM.empty [] SM.empty SM.empty emptyOrigins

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
      withArgs : List (UOpId, (Definition, Backing))
      withArgs = foldl (\acc, r => foldl (\xs, a =>
        let d = Argument r.rgnId a in (a.argId, (d, support d)) :: xs) acc r.args) [] fg.regions
      allRows : List (UOpId, (Definition, Backing))
      allRows = foldl (\acc, n => let d = Result n in (n.nodeId, (d, support d)) :: acc) withArgs fg.nodes
  in IndexedValues cap.size (byIdFromPairs allRows)
  where
    support : Definition -> Backing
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

-- Fast path avoids allocating `SS.SortedSet` when operands resolve directly
-- to `Pinned` or an active credit (scalars, immortal constants, live owners).
readValues : Values -> (UOpId -> Bool) -> List UOpId -> Either OwnershipError ()
readValues values credit = fast
  where
    fast : List UOpId -> Either OwnershipError ()
    fast [] = Right ()
    fast (u :: rest) = case backingAt values credit u of
      Pinned => fast rest
      Spent => Left (ErrUseAfterConsume u)
      Through v vs => case values.depth of
        Z => Left (ErrUseAfterConsume u)
        S shorter => do
          done <- checkReads shorter (backingAt values credit) (SS.singleton u) SS.empty (v :: vs)
          map (const ()) (checkReads values.depth (backingAt values credit) SS.empty (SS.insert u done) rest)

export
data SplitReads : (0 table : LayoutTable) -> (0 g : FnGraph) -> Type where
  SourceReads : Values -> SplitReads table g

export
prepareSplit : (table : LayoutTable) -> (g : FnGraph) -> SplitReads table g
prepareSplit table g = SourceReads (valuesAt noFrameRights table g)

export
readableAtSplit : SplitReads table g -> UOpId -> Bool
readableAtSplit (SourceReads values) u = isRight (readValues values (const False) [u])

record Ledger where
  constructor Accounts
  values        : Values
  blocks        : ById RegionId RegionNode
  creditLayouts : LayoutTable
  payload       : UOpNode -> UOpId -> Bool
  aborts        : UOpId -> List UOpId
  known         : SM.SortedMap UOpId KnownTag
  signatures    : Callees
  frames        : FrameRights

Own : Type -> Type
Own = Either OwnershipError

definedAt : Ledger -> UOpId -> Maybe Definition
definedAt l u = map fst (atId u l.values.slots)

receive : Ledger -> UOpId -> Balance -> Balance
receive l u b = case SM.lookup u l.frames.received of
  Nothing => grant u b
  Just Nothing => {pinned $= SS.insert u} b
  Just (Just k) => deposit k u b

slot : Ledger -> UOpId -> Maybe SlotKey
slot l u = (definedAt l u >>= projection) <|> SM.lookup u l.frames.origins.fields

borrowable : Balance -> UOpId -> Bool
borrowable b u = isJust (SM.lookup u b.owned) || SS.contains u b.pinned

spend : Ledger -> Credit -> Balance -> UOpId -> Own Balance
spend l amount b u = do
  Just d <- pure (definedAt l u) | Nothing => Left (ErrUseAfterConsume u)
  if not (requiresCredit l.creditLayouts (defTy d)) || immortal d then Right b
    else case SM.lookup u b.owned of
      Just available => do
        Just left <- pure (withdraw available amount) | Nothing => Left (ErrUseAfterConsume u)
        Right ({owned $= maybe (SM.delete u) (SM.insert u) left, fact := NoCellFact} b)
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

transfer : Ledger -> Balance -> OperandModes -> UOpNode -> Own Balance
transfer l b modes n = do
  (after, loans) <- foldOperandModes spendArg (b, []) modes n.src
  _ <- readValues l.values (readAt l n after) loans
  Right after
  where
    spendArg : (Balance, List UOpId) -> UOpId -> OwnershipMode -> Own (Balance, List UOpId)
    spendArg (s, xs) u Borrow = Right (s, u :: xs)
    spendArg (s, xs) u _ = do s' <- debit l s u; Right (s', xs)

callModes : Ledger -> UOpId -> FnId -> Own OperandModes
callModes l u fn = case lookupCallee fn l.signatures of
  Just sig => Right (BySignature sig.params)
  Nothing => Left (ErrUnverifiedCredit u (CFUnknownCallee fn))

handoff : Ledger -> UOpId -> UOpId -> Nat -> Nat ->
          List FieldSlot -> List UOpId -> Balance -> Own Balance
handoff _ _ _ _ _ [] [] b = Right b
handoff l u cell sid cid (f :: fs) (v :: vs) b =
  if slot l v == Just (cell, sid, cid, f.logicalIdx)
    then handoff l u cell sid cid fs vs (grant v b)
    else Left (ErrUnverifiedCredit v CFUnpackSlotMismatch)
handoff _ u _ _ _ _ _ _ = Left (ErrUnverifiedCredit u CFUnpackFieldCount)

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
          u :: us => ((bits .&. 1) == 0 || atSlot u == Just (x, s, c, i)) &&
                     verify k x atSlot (S i) (shiftR bits 1) (shiftR hbits 1) us

    fromReset : UOpNode -> (UOpId -> Maybe SlotKey) -> Bool
    fromReset n atSlot = case (n.src, n.instr) of
      (x :: _, InstReset _) => verify 64 x atSlot 0 mask holes fields
      _ => False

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
          _ => Right stable
        InstCall callee => do modes <- callModes l u callee; produce <$> transfer l stable modes n
        InstTailCall _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpTailCall))
        InstExtCall target => produce <$> transfer l stable (externalModes target (length n.src)) n
        InstReturn => Left (ErrUnverifiedCredit u (CFInvalidStmt OpReturn))
        InstJump _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpJump))
        InstCrash _ _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpCrash))

Headers : Type
Headers = List (RegionId, Balance)

Residual : Type
Residual = SM.SortedMap UOpId Credit

Sites : Type
Sites = SM.SortedMap UOpId (List Residual)

Observe : Type -> Type
Observe history = UOpId -> Residual -> history -> history

record Seen (0 history : Type) where
  constructor Visited
  blocks : SM.SortedMap RegionId (List (Headers, Balance))
  sites  : history

bindArgument : Ledger -> Balance -> BlockArg -> Own Balance
bindArgument l b a =
  if a.argMode == Borrow then
    if isStrictlyLinearTy a.argTy then Left (ErrConsumeBorrowed a.argId) else Right b
    else Right (if requiresCredit l.creditLayouts a.argTy then receive l a.argId b else b)

leaks : Balance -> List UOpId
leaks b = concatMap (\(u, k) => replicate (positive k) u) (SM.toList b.owned)

finish : RegionId -> Balance -> Own ()
finish rid b = if null b.owned then Right () else Left (ErrLeakAtTerminator (leaks b) rid)

capture : Balance -> Balance
capture b = {pinned := foldl (flip SS.insert) b.pinned (SM.keys b.owned)} emptyBalance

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
        if elem (headers, base) arrivals then Right seen else do
          let more = if r.kind == RgnLoop then (rid, base) :: headers else headers
              visited = {blocks $= SM.insert rid ((headers, base) :: arrivals)} seen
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

verifyTransfers : Ledger -> List UOpNode -> Own ()
verifyTransfers l = traverse_ incoming
  where
    authorized : UOpNode -> UOpId -> Bool
    authorized n u = l.payload n u ||
      maybe False (elem u) (SM.lookup n.nodeId l.frames.grants)

    recordLoan : List UOpId -> UOpId -> OwnershipMode -> Own (List UOpId)
    recordLoan loans u Borrow = Right (u :: loans)
    recordLoan loans _ _ = Right loans

    transferLoans : UOpNode -> OperandModes -> Own ()
    transferLoans n modes = do
      loans <- foldOperandModes recordLoan [] modes n.src
      case loans of
        [] => Right ()
        _ => readValues l.values (authorized n) loans

    incoming : UOpNode -> Own ()
    incoming n = case n.instr of
      InstJump bid => case atId bid l.blocks of
        Nothing => Left (ErrBranchOwnershipMismatch bid n.src [])
        Just target => transferLoans n (ByArguments target.args)
      InstTailCall callee => case lookupCallee callee l.signatures of
        Nothing => Left (ErrUseAfterConsume n.nodeId)
        Just sig => transferLoans n (BySignature sig.params)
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

export
data CallCredits : (0 table : LayoutTable) -> (0 sigs : Callees) -> (0 g : FnGraph) -> Type where
  Discharged : CallCredits table sigs g
  Saved      : Sites -> CallCredits table sigs g

export
remainingAmount : CallCredits table sigs g -> UOpId -> UOpId -> Either OwnershipError (Maybe Credit)
remainingAmount Discharged site _ = Left (ErrUnverifiedCredit site CFMissingSuspension)
remainingAmount (Saved sites) site u = do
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

export
data Counted : (0 table : LayoutTable) -> (0 sigs : Callees) -> (0 m : UIRModule) -> Type where
  CheckedCalls : List (List FnId) -> List (g : FnGraph ** CallCredits table sigs g) -> Counted table sigs m

export
foldCounted : Counted table sigs m -> a ->
              (a -> (g : FnGraph) -> CallCredits table sigs g -> a) -> a
foldCounted (CheckedCalls _ rows) initial step = foldl (\acc, (g ** c) => step acc g c) initial rows

export
forCountedST : Counted table sigs m ->
               ((g : FnGraph) -> CallCredits table sigs g -> ST s ()) -> ST s ()
forCountedST (CheckedCalls _ rows) step = forEachST rows (\(g ** c) => step g c)

export
frameGroups : Counted table sigs m -> List (List FnId)
frameGroups (CheckedCalls groups _) = groups

verifyIndexed : (layouts : LayoutTable) -> (roots : List1 FnId) -> (sigs : Callees) ->
                FnGraph -> Either OwnershipError ()
verifyIndexed layouts roots sigs fg =
  initialRow {table = layouts} {roots} {sigs} fg
    (checkBalance audit () noFrameRights layouts SM.empty sigs fg)

export
data Charged : (0 table : LayoutTable) -> (0 roots : List1 FnId) ->
               (0 sigs : Callees) -> (0 fs : List FnGraph) -> Type where
  Accepted : Charged table paidRoots sigs fs

export
verifyModulePerceus : (table : LayoutTable) -> (m : UIRModule) ->
                      (p : LinkedProof PhPostMemory imports m) ->
                      Either OwnershipError (Charged table m.roots (linkedSignatures p) m.fns)
verifyModulePerceus table m p = case traverse_ (verifyIndexed table m.roots (linkedSignatures p)) m.fns of
  Left err => Left err
  Right () => Right Accepted

recordSites : {0 roots : List1 FnId} -> Bool -> (table : LayoutTable) -> (sigs : Callees) ->
              (g : FnGraph) -> PendingChecks g ->
              Destinations table roots sigs Nothing g -> Own (CallCredits table sigs g)
recordSites False table sigs g facts dest =
  Discharged <$ expanded audit () noFrameRights table sigs g facts dest
recordSites True table sigs g facts dest =
  Saved <$> expanded remember SM.empty noFrameRights table sigs g facts dest

export
verifySpecializations : (layouts : LayoutTable) -> (m : UIRModule) -> (linked : LinkedProof PhPostTRMC imports m) ->
                        Either (String, OwnershipError) (Counted layouts (linkedSignatures linked) m)
verifySpecializations layoutTable m linked = do
  let groups = suspendingGroups m
      suspending = factsFrom False m.nextFn (map (, True) (concat groups))
  rows <- traverse (\g => do
    let keep = factAt suspending g.fnId
        facts = pendingChecks g
    balance <- linkedRow layoutTable m.roots (linkedSignatures linked) g facts (recordSites keep layoutTable (linkedSignatures linked) g facts)
    Right (MkDPair g balance)) m.fns
  Right (CheckedCalls groups rows)

export
verifyRestored : {0 roots : List1 FnId} -> {0 lifted : Maybe Handoff} ->
                 FrameRights -> (layouts : LayoutTable) -> (sigs : Callees) -> (fg : FnGraph) ->
                 PendingChecks fg -> Destinations layouts roots sigs lifted fg -> Either OwnershipError ()
verifyRestored = expanded audit ()

specialized : LayoutTable -> List1 FnId -> Callees -> FnGraph -> Either (String, OwnershipError) ()
specialized layouts roots sigs f =
  let facts = pendingChecks f in
  linkedRow layouts roots sigs f facts (verifyRestored noFrameRights layouts sigs f facts)

export
checkSpecializations : (table : LayoutTable) -> (m : UIRModule) ->
                       (0 prior : LinkedProof PhPostMemory imports m) ->
                       (0 paid : Charged table m.roots (linkedSignatures prior) m.fns) ->
                       (r : ReuseRevision m.fns) ->
                       (linked : LinkedProof PhPostMemory imports (reuseModule m r)) ->
                       Subset (Either (String, OwnershipError) ()) (\_ => ())
checkSpecializations table m _ _ r admission =
  Element (traverse_ (specialized table m.roots (linkedSignatures admission)) r.pending) ()
