-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Credit balance checker and reset/reuse expansion with branch-local ownership
||| transfers (unified ledger + sparse `BodyTx` editor).
module UOp.Pass.ExpandReuse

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
import UOp.Pass.Destination
import UOp.Pass.Graph
import UOp.Pass.Rewrite.Rules
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.Tail.Loop
import UOp.Props
import UOp.Types

%hide Prelude.(>>)
%default total

-- ---------------------------------------------------------------------------
-- 1. Credit balance ledger, frame rights, and split-read verification
-- ---------------------------------------------------------------------------

public export
record ReuseRevision (0 input : List FnGraph) where
  constructor MkReuseRevision
  bodies  : List FnGraph
  pending : List FnGraph
  delta   : DeltaRow input bodies

reuseMod : (m : UIRModule) -> ReuseRevision m.fns -> UIRModule
reuseMod m r = MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies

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

export
dispatchCredits : List (Maybe Credit) -> List (Maybe Credit)
dispatchCredits = map (>>= afterFirst)

withdraw : Credit -> Credit -> Maybe (Maybe Credit)
withdraw (NonNullToken s c) (NonNullToken t d) = if s == t && c == d then Just Nothing else Nothing
withdraw (NonNullToken _ _) (Copies Z) = Just Nothing
withdraw (Copies n) (Copies k) =
  if n < k then Nothing
  else Just (case minus n k of Z => Nothing; S j => Just (Copies j))
withdraw _ _ = Nothing

record Balance where
  constructor Credits
  owned     : SM.SortedMap UOpId Credit
  pinned    : SS.SortedSet UOpId
  freshLoad : Maybe UOpId
  fact      : CellFact

Eq Balance where
  a == b = a.fact == b.fact && a.freshLoad == b.freshLoad &&
           a.pinned == b.pinned && SM.toList a.owned == SM.toList b.owned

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

Eq TagOrigin where (==) = sameTagOrigin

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

public export
sameOrigins : Origins -> Origins -> Bool
sameOrigins a b =
  SM.toList a.tags == SM.toList b.tags &&
  SM.toList a.fields == SM.toList b.fields &&
  SM.toList a.tagOf == SM.toList b.tagOf &&
  SM.toList a.saved == SM.toList b.saved

resetTags : Origins -> LayoutTable -> (fg : FnGraph) -> PendingChecks fg -> SM.SortedMap UOpId KnownTag
resetTags origins layouts fg facts = case facts.shallowResets of
  [] => SM.empty
  resets => runST $ \s => do
    nodes <- loadNodeTblST {s} fg.nodes
    args <- argumentTableST (definitionCapacity fg) fg.regions
    blocks <- loadRgnTblST fg.regions
    let height = (regionCapacity fg).size
    foldListST (\acc, n => case n.src of
      x :: _ => do
        let local = inferKnownTagWithTagST layouts (lookupST nodes) (\sc => pure (SM.lookup sc origins.tagOf))
                      (lookupValueTyST nodes args) (lookupST blocks) height n.home x
        kt <- case SM.lookup x origins.tags of
          Just (KnownProducer k) => pure (Just k)
          Just (KnownArm k) => map (<|> Just k) local
          Nothing => local
        pure (maybe acc (\k => SM.insert n.nodeId k acc) kt)
      _ => pure acc) SM.empty resets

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
  let withArgs : List (UOpId, (Definition, Backing))
      withArgs = foldl (\acc, r => foldl (\xs, a =>
        let d = Argument r.rgnId a in (a.argId, (d, support d)) :: xs) acc r.args) [] fg.regions
      allRows : List (UOpId, (Definition, Backing))
      allRows = foldl (\acc, n => let d = Result n in (n.nodeId, (d, support d)) :: acc) withArgs fg.nodes
  in IndexedValues (definitionCapacity fg).size (byIdFromPairs allRows)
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
  let imm = case d of Result n => isImmortalVal n; _ => False
  if not (requiresCredit l.creditLayouts (defTy d)) || imm then Right b
    else case SM.lookup u b.owned of
      Just available => do
        Just left <- pure (withdraw available amount) | Nothing => Left (ErrUseAfterConsume u)
        Right ({owned $= maybe (SM.delete u) (SM.insert u) left, fact := NoCellFact} b)
      Nothing => case d of
        Argument _ a => Left (if a.argMode == Borrow then ErrConsumeBorrowed u else ErrUseAfterConsume u)
        Result _ => Left (ErrUseAfterConsume u)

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
    spendArg (s, xs) u _ = map (, xs) (debit l s u)

callModes : Ledger -> UOpId -> FnId -> Own OperandModes
callModes l u fn = maybe (Left (ErrUnverifiedCredit u (CFUnknownCallee fn))) (Right . BySignature . (.params))
                         (lookupCallee fn l.signatures)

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
reset _ u ReleaseFields _ _ _ = Left (ErrUnverifiedCredit u CFReleaseCarriesFields)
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
  Just (Argument _ _) => maybe False (\n => fromReset n (\u => SM.lookup u l.frames.origins.saved >>= projection . Result))
                               (SM.lookup token l.frames.origins.saved)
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
      read = \v => (n.op == OpDup && before.freshLoad == Just v) || borrowable st v
      stable = case (st.fact, n.instr) of
        (Unshare _, InstDup) => st
        (_, InstDup) => {fact := NoCellFact} st
        _ => if instrInvalidatesHeapReads n.instr then {fact := NoCellFact} st else st
      produce = if requiresCredit l.creditLayouts n.ty && not (isImmortalVal n) then grant u else id
  case (n.instr, n.src) of
    (InstHole HoleTake, [_]) => Right (produce stable)
    _ => case readValues l.values read n.src of
      Left err => Left err
      Right () => case n.instr of
        InstConst _ => Right (produce stable)
        InstArrayBuild _ _ => Right (produce stable)
        InstAlloc _ => Right (produce stable)
        InstCast _ => Right (if n.ty == TBig then produce stable else stable)
        InstCon _ _ _ => produce <$> foldlM (debit l) stable n.src
        InstLoad => Right ({freshLoad := if requiresCredit l.creditLayouts n.ty then Just u else Nothing} stable)
        InstExchange _ _ => do
          Just (loans, v) <- pure (exchangeTransfer n.src) | Nothing => Left (ErrUnverifiedCredit u CFInvalidExchange)
          after <- debit l stable v
          _ <- readValues l.values (borrowable after) loans
          Right (produce after)
        InstDup => case n.src of
          [v] => do
            Just d <- pure (definedAt l v) | Nothing => Left (ErrUseAfterConsume v)
            False <- pure (isStrictlyLinearTy (defTy d)) | True => Left (ErrDupLinearCapability v)
            let keep = case d of Result val => not (isImmortalVal val); _ => True
            Right (if keep && requiresCredit l.creditLayouts (defTy d) then grant v stable else stable)
          _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpDup))
        InstDrop dk => case (dk, n.src) of
          (DropToken, [t]) => case SM.lookup t st.owned of
            Just (NonNullToken _ _) => debit l stable t
            _ => Left (ErrDropTokenNotNonNull u t)
          (DropUnshare, [v]) =>
            if st.fact == Unshare v then debit l stable v
            else Left (if st.fact == Unpack v then ErrUnshareOnKnownUnique u v else ErrUnshareNotShared u v)
          (DropFull, [v]) => case map defTy (definedAt l v) of
            Just TReuseTok => Left (ErrUnverifiedCredit u (CFInvalidStmt OpDrop))
            _ => debit l stable v
          (DropUniqueDeep, [v]) =>
            if st.fact == Unpack v then debit l stable v else Left (ErrUnshareNotShared u v)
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
        InstHole HoleFill => foldlM (debit l) stable n.src
        InstHole HoleTake => Left (ErrUnverifiedCredit u (CFInvalidStmt OpHole))
        InstHole _ => Right (produce stable)
        InstFrameOp FrameFieldLoad _ => Right (if requiresCredit l.creditLayouts n.ty then receive l u stable else stable)
        InstFrameOp _ _ => Right stable
        InstCall callee _ => do modes <- callModes l u callee; produce <$> transfer l stable modes n
        InstExtCall target => produce <$> transfer l stable (externalModes target (length n.src)) n
        InstLambda _ _ => Left (ErrUnverifiedCredit u (CFUnloweredOp OpLambda))
        InstApply => Left (ErrUnverifiedCredit u (CFUnloweredOp OpApply))
        InstMemoDelay _ _ => Left (ErrUnverifiedCredit u (CFUnloweredOp OpMemoDelay))
        InstMemoForce _ => Left (ErrUnverifiedCredit u (CFUnloweredOp OpMemoForce))
        InstSwitch _ _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpSwitch))
        InstTailCall _ _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpTailCall))
        InstReturn => Left (ErrUnverifiedCredit u (CFInvalidStmt OpReturn))
        InstJump _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpJump))
        InstCrash _ _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpCrash))
        _ => Right stable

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

leaks : Balance -> List UOpId
leaks b = concatMap (\(u, k) => replicate (positive k) u) (SM.toList b.owned)

finish : RegionId -> Balance -> Own ()
finish rid b = if null b.owned then Right () else Left (ErrLeakAtTerminator (leaks b) rid)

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
          start <- foldlM bindArg base r.args
          (end, next) <- foldlM (step less) (start, visited) r.stmts
          t <- binding r.term
          _ <- readValues l.values (readAt l t end) t.src
          case (t.instr, t.src) of
            (InstReturn, _) => next <$ (foldlM (debit l) end t.src >>= discharge t)
            (InstTailCall callee _, _) => do
              modes <- callModes l t.nodeId callee
              next <$ (transfer l end modes t >>= discharge t)
            (InstSwitch arms def, [sc]) =>
              foldlM (\acc, (dest, fact) => walk observe l less more dest (arm end sc fact) acc)
                     next (switchEntries arms def)
            (InstJump dest, _) => do
              Just target <- pure (atId dest l.blocks) | Nothing => Left (ErrBranchOwnershipMismatch dest t.src [])
              after <- transfer l end (ByArguments target.args) t
              walk observe l less more dest after next
            (InstCrash _ _, _) => next <$ (foldlM (debit l) end (l.aborts t.nodeId) >>= finish rid)
            _ => Left (ErrUnverifiedCredit t.nodeId CFInvalidTerminator)
  where
    bindArg : Balance -> BlockArg -> Own Balance
    bindArg b a =
      if a.argMode == Borrow
        then if isStrictlyLinearTy a.argTy then Left (ErrConsumeBorrowed a.argId) else Right b
        else Right (if requiresCredit l.creditLayouts a.argTy then receive l a.argId b else b)

    discharge : UOpNode -> Balance -> Own ()
    discharge t b = case SM.lookup t.nodeId l.frames.sent of
      Nothing => finish rid b
      Just us => foldlM (\s, (u, k) => spend l k s u) b us >>= finish rid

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
        Just body <- pure (atId child l.blocks) | Nothing => Left (ErrBranchOwnershipMismatch child (leaks b) [])
        let initial = if isIsolatedKind body.kind then emptyBalance
                      else {pinned := foldl (flip SS.insert) b.pinned (SM.keys b.owned)} emptyBalance
        walk observe l less [] child initial acc) visited (childRegionsOfNode n)
      Right (after, if n.op == OpCall then {sites $= observe u after.owned} next else next)

verifyTransfers : Ledger -> List UOpNode -> Own ()
verifyTransfers l = traverse_ $ \n => case n.instr of
  InstJump bid => case atId bid l.blocks of
    Nothing => Left (ErrBranchOwnershipMismatch bid n.src [])
    Just target => transferLoans n (ByArguments target.args)
  InstTailCall callee _ => case lookupCallee callee l.signatures of
    Nothing => Left (ErrUseAfterConsume n.nodeId)
    Just sig => transferLoans n (BySignature sig.params)
  _ => Right ()
  where
    authorized : UOpNode -> UOpId -> Bool
    authorized n u = l.payload n u || maybe False (elem u) (SM.lookup n.nodeId l.frames.grants)

    transferLoans : UOpNode -> OperandModes -> Own ()
    transferLoans n modes = do
      loans <- foldOperandModes (\xs, u, m => Right (if m == Borrow then u :: xs else xs)) [] modes n.src
      unless (isNil loans) (readValues l.values (authorized n) loans)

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

export
data CallCredits : (0 table : LayoutTable) -> (0 sigs : Callees) -> (0 g : FnGraph) -> Type where
  Discharged : CallCredits table sigs g
  Saved      : Sites -> CallCredits table sigs g

export
remainingAmount : CallCredits table sigs g -> UOpId -> UOpId -> Either OwnershipError (Maybe Credit)
remainingAmount Discharged site _ = Left (ErrUnverifiedCredit site CFMissingSuspension)
remainingAmount (Saved sites) site u = do
  Just (b :: bs) <- pure (SM.lookup site sites) | _ => Left (ErrUnverifiedCredit site CFMissingSuspension)
  False <- pure (site == u) | True => Left (ErrUnverifiedCredit u CFCallResultNotCapture)
  foldlM agree (SM.lookup u b) bs
  where
    agree : Maybe Credit -> Residual -> Own (Maybe Credit)
    agree prior next = case (prior, SM.lookup u next) of
      (Just (NonNullToken _ _), Just (Copies 0)) => Right (Just (Copies 0))
      (Just (Copies 0), Just (NonNullToken _ _)) => Right prior
      (_, now) => if prior == now then Right prior else Left (ErrUnverifiedCredit site (CFPathDependentCapture u))

export
remainingCredit : CallCredits table sigs g -> UOpId -> UOpId -> Either OwnershipError Nat
remainingCredit cs site u = quantity <$> remainingAmount cs site u

export
data Counted : (0 table : LayoutTable) -> (0 sigs : Callees) -> (0 m : UIRModule) -> Type where
  CheckedCalls : List (List FnId) -> List (g : FnGraph ** CallCredits table sigs g) -> Counted table sigs m

export
forCountedST : Counted table sigs m -> ((g : FnGraph) -> CallCredits table sigs g -> ST s ()) -> ST s ()
forCountedST (CheckedCalls _ rows) step = forEachST rows (\(g ** c) => step g c)

export
frameGroups : Counted table sigs m -> List (List FnId)
frameGroups (CheckedCalls groups _) = groups

export
data Charged : (0 table : LayoutTable) -> (0 roots : List1 FnId) ->
               (0 sigs : Callees) -> (0 fs : List FnGraph) -> Type where
  Accepted : Charged table paidRoots sigs fs

export
verifyModulePerceus : (table : LayoutTable) -> (m : UIRModule) ->
                      (p : LinkedProof PhPostMemory imports m) ->
                      Either OwnershipError (Charged table m.roots (linkedSignatures p) m.fns)
verifyModulePerceus table m p =
  Accepted <$ traverse_ (\fg => initialRow {table} {roots = m.roots} {sigs = linkedSignatures p} fg
                (checkBalance audit () noFrameRights table SM.empty (linkedSignatures p) fg)) m.fns

-- A post-memory row has exactly the same destinations and balance if
-- its statements, layouts and every consulted call signature are equal.
-- A changed mode therefore invalidates even an unchanged caller.
export
verifyMemoryEdit : (table : LayoutTable) -> (m : UIRModule) ->
  (prior : LinkedProof PhPostMemory imports m) ->
  (0 paid : Charged table m.roots (linkedSignatures prior) m.fns) ->
  (cap : Bound Functions) -> (fs : List FnGraph) -> DeltaRow m.fns fs ->
  (valid : LinkedProof PhPostMemory imports (MkUIRModule m.roots cap m.sums m.closures fs)) ->
  Either OwnershipError (Charged table m.roots (linkedSignatures valid) fs)
verifyMemoryEdit table m prior paid cap fs delta valid =
  Accepted <$ visit m.fns fs delta
  where
    changed : UOpNode -> Bool
    changed n = case directCall n of
      Nothing => False
      Just c => lookupCallee c.callee (linkedSignatures prior) /= lookupCallee c.callee (linkedSignatures valid)
    check : FnGraph -> Either OwnershipError ()
    check g = initialRow {table} {roots = m.roots} {sigs = linkedSignatures valid} g
                (checkBalance audit () noFrameRights table SM.empty (linkedSignatures valid) g)
    visit : (xs, ys : List FnGraph) -> DeltaRow xs ys -> Either OwnershipError ()
    visit [] [] DeltaNil = Right ()
    visit _ ys DeltaAdd = traverse_ check ys
    visit (_ :: xs) ys (DeltaDrop d) = visit xs ys d
    visit (_ :: xs) (g :: ys) (DeltaReplace d) = check g >>= \_ => visit xs ys d
    visit (_ :: xs) (g :: ys) (DeltaKeep d) =
      if any changed g.nodes then check g >>= \_ => visit xs ys d else visit xs ys d

export
verifyRestored : {0 roots : List1 FnId} -> {0 lifted : Maybe Handoff} ->
                 FrameRights -> (layouts : LayoutTable) -> (sigs : Callees) -> (fg : FnGraph) ->
                 PendingChecks fg -> Destinations layouts roots sigs lifted fg -> Either OwnershipError ()
verifyRestored rights layouts sigs fg facts =
  checkBalance audit () rights layouts (resetTags rights.origins layouts fg facts) sigs fg

export
verifySpecializations : (layouts : LayoutTable) -> (m : UIRModule) -> (linked : LinkedProof PhPostTRMC imports m) ->
                        Either (String, OwnershipError) (Counted layouts (linkedSignatures linked) m)
verifySpecializations layoutTable m linked = do
  let groups = suspendingGroups m
      suspending = factsFrom False m.nextFn (map (, True) (concat groups))
      sigs = linkedSignatures linked
  rows <- traverse (\g => do
    let facts = pendingChecks g
        known = resetTags emptyOrigins layoutTable g facts
        recordFn = if factAt suspending g.fnId
                     then map Saved . checkBalance (\u, paid, st => SM.insert u (paid :: fromMaybe [] (SM.lookup u st)) st)
                                        SM.empty noFrameRights layoutTable known sigs g
                     else (Discharged <$) . checkBalance audit () noFrameRights layoutTable known sigs g
    balance <- linkedRow layoutTable m.roots sigs g facts recordFn
    Right (MkDPair g balance)) m.fns
  Right (CheckedCalls groups rows)

export
checkSpecializations : (table : LayoutTable) -> (m : UIRModule) ->
                       (0 prior : LinkedProof PhPostMemory imports m) ->
                       (0 paid : Charged table m.roots (linkedSignatures prior) m.fns) ->
                       (r : ReuseRevision m.fns) ->
                       (linked : LinkedProof PhPostMemory imports (MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies)) ->
                       Subset (Either (String, OwnershipError) ()) (\_ => ())
checkSpecializations table m _ _ r admission =
  let sigs = linkedSignatures admission in
  Element (traverse_ (\f => let facts = pendingChecks f in
    linkedRow table m.roots sigs f facts (verifyRestored noFrameRights table sigs f facts)) r.pending) ()

-- ---------------------------------------------------------------------------
-- 2. Sparse `BodyTx` reset/reuse expansion and drop specialization
-- ---------------------------------------------------------------------------

record ReuseTx (0 s : Type) (0 ph : Phase) (0 ds : Declarations) where
  constructor MkReuseTx
  tx         : BodyTx s ph ds
  users      : STMap UOpId s (List UOpId)
  nodesByRgn : STMap RegionId s (List UOpId)

usersOfST : ReuseTx s ph ds -> UOpId -> ST s (List UOpId)
usersOfST st at = lookupNatMapOr st.users at [] >>= filterListST (\u => map isJust (txNodeST st.tx u))

putNodeST : ReuseTx s ph ds -> UOpNode -> ST s ()
putNodeST st nd = do
  Just old <- txNodeST st.tx nd.nodeId
    | Nothing => indexReaders st.users nd >> consNatMap st.nodesByRgn nd.home nd.nodeId >> txPutNodeST st.tx nd
  unlessST (old.src == nd.src) $ do
    forEachST old.src (\v => modifyST st.users v (map (filter (/= old.nodeId))))
    indexReaders st.users nd
  unlessST (old.home == nd.home) (consNatMap st.nodesByRgn nd.home nd.nodeId)
  txPutNodeST st.tx nd

initReuseTxST : CheckedBody ph ds -> ST s (ReuseTx s ph ds)
initReuseTxST cb = do
  tx <- thawBodyST cb
  users <- newSTNatMap !(txNodeBoundST tx)
  nodesByRgn <- newSTNatMap !(txRgnBoundST tx)
  forEachST (checkedGraph cb).nodes (\nd => indexReaders users nd >> consNatMap nodesByRgn nd.home nd.nodeId)
  pure (MkReuseTx tx users nodesByRgn)

numberClone : ReuseTx s ph ds -> STMap UOpId s UOpId -> UOpId -> ST s ()
numberClone st nm u = unlessST !(containsST nm u) (txFreshNodeST st.tx >>= insertST nm u)

emitCheckedNodeST : ReuseTx s ph ds -> CheckedNode k -> ST s UOpId
emitCheckedNodeST st cn = do
  let nd = cn.node
  indexReaders st.users nd
  consNatMap st.nodesByRgn nd.home nd.nodeId
  txPutNodeST st.tx nd
  pure nd.nodeId

freshStmtNodeST : ReuseTx s ph ds -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                  {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
                  {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
freshStmtNodeST st ty home srcs ins {ok} = do
  nid <- txFreshNodeST st.tx
  emitCheckedNodeST st (mkStmtNode nid ty home srcs ins {ok})

freshTermNodeST : ReuseTx s ph ds -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                  {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
                  {auto 0 arity : Fits ins xs} -> ST s UOpId
freshTermNodeST st home srcs ins {ok} = do
  nid <- txFreshNodeST st.tx
  emitCheckedNodeST st (mkTermNode nid home srcs ins {ok})

remapIdsST : STMap UOpId s UOpId -> List UOpId -> ST s (List UOpId)
remapIdsST nm = mapListST (\u => lookupNatMapOr nm u u)

lookupNodesST : ReuseTx s ph ds -> List UOpId -> ST s (List UOpNode)
lookupNodesST st = map reverse . foldListST (\ns, u => map (maybe ns (:: ns)) (txNodeST st.tx u)) []

subtreeST : ReuseTx s ph ds -> Bound Regions -> List RegionId -> ST s (Maybe (VisitedView RegionId s, List RegionNode))
subtreeST st cap roots = do
  found <- newSTRef (the (List RegionNode) [])
  Right inside <- visitOnceCheckedST cap roots (\r => do
    Just rn <- txRegionST st.tx r | Nothing => pure []
    modifySTRef found (rn ::)
    foldListST (\acc, u => map (maybe acc (\nd => childRegionsOfNode nd ++ acc)) (txNodeST st.tx u))
               (map snd rn.decls) (rn.term :: rn.stmts))
    | Left _ => pure Nothing
  map (\rs => Just (inside, sortBy (\a, b => compare a.rgnId b.rgnId) rs)) (readSTRef found)

regionNodesST : ReuseTx s ph ds -> List RegionNode -> ST s (List UOpNode)
regionNodesST st regions = do
  seen <- newSTBitSet !(txNodeBoundST st.tx)
  out <- newSTVec 16
  forEachST regions (\r => forEachST !(lookupNatMapOr st.nodesByRgn r.rgnId []) (\u =>
    unlessST !(testBitST seen u) $ whenJustST !(txNodeST st.tx u) (\nd =>
      whenST (nd.home == r.rgnId) (setBitST seen u >> ignore (pushSTVec out nd)))))
  map (sortBy (\a, b => compare a.nodeId b.nodeId)) (toListSTVec out)

isFieldConsumeOp : Instruction -> Bool
isFieldConsumeOp ins@(InstAlloc _) = instrRetainsInSlot ins
isFieldConsumeOp InstWhere         = True
isFieldConsumeOp (InstGuard _ _ _) = True
isFieldConsumeOp (InstExtCall _)   = True
isFieldConsumeOp (InstLambda _ _)  = False
isFieldConsumeOp (InstHole h)      = case h of HoleFill => True; _ => False
isFieldConsumeOp InstDup           = False
isFieldConsumeOp (InstFrameOp _ _) = False
isFieldConsumeOp (InstSync _)      = False
isFieldConsumeOp (InstShuffle _)   = False
isFieldConsumeOp ins               = case (instrProps ins).memory of IMemPure => False; _ => True

isCellBarrier : UOpId -> UOpNode -> Bool
isCellBarrier xId nd =
  not (null (childRegionsOfNode nd))
  || (case nd.instr of
        InstExtCall (RustCall key) => not (isPureSealedRuntime key)
        _ => elem nd.op [OpCall, OpExtCall, OpGuard, OpStore, OpExchange, OpArrayUpdate, OpSync, OpCrash, OpMemoForce])
  || (elem xId nd.src && (nd.op == OpDup || isFieldConsumeOp nd.instr))

fieldIdxOfCellST : ReuseTx s ph ds -> UOpId -> KnownTag -> UOpId -> ST s (Maybe (Nat, Ty))
fieldIdxOfCellST st xId kt uid = map (>>= \nd => case (nd.instr, nd.src) of
  (InstField sid cid fi, [c]) => if c == xId && sid == kt.sumId && cid == kt.ctorId then Just (fi, nd.ty) else Nothing
  _ => Nothing) (txNodeST st.tx uid)

-- Only a same-slot projection returned directly to the owner can be
-- recovered across a call. Other transfers require a local witness.
unpackReadsST : LayoutTable -> ReuseTx s ph ds -> UOpId -> KnownTag -> List UOpId -> List UOpId ->
                ST s (STNatMap s UOpId, List FieldTransfer)
unpackReadsST layouts st xId kt preRev forwarded = do
  let size = S (foldl (\m, sl => max m sl.logicalIdx) 0 (ctorFields kt.ctor))
  blocked <- newSTBitSet size
  reads <- newSTNatMap size
  candidates <- walk reads blocked preRev []
  transfers <- filterListST (\t => do
    local <- lookupST reads t.fieldIdx
    pure (local == Just t.projectionId || (getAt t.fieldIdx forwarded == Just t.projectionId &&
          count (== t.projectionId) forwarded == 1))) candidates
  pure (reads, transfers)
  where
    walk : STNatMap s UOpId -> STBitSet s -> List UOpId -> List FieldTransfer -> ST s (List FieldTransfer)
    walk _ _ [] acc = pure acc
    walk reads blocked (uid :: rest) acc = do
      Just nd <- txNodeST st.tx uid | Nothing => pure acc
      False <- pure (isCellBarrier xId nd) | True => pure acc
      case (nd.instr, nd.src) of
        (InstField sid cid i, [x]) => do
          whenST (x == xId && sid == kt.sumId && cid == kt.ctorId) $
            unlessST !(containsST reads i) (insertST reads i uid)
          walk reads blocked rest acc
        (InstDup, [v]) => do
          Just (i, ty) <- fieldIdxOfCellST st xId kt v | Nothing => walk reads blocked rest acc
          used <- testBitST blocked i
          setBitST blocked i
          walk reads blocked rest (if used || not (isTrackedLayoutTy ty layouts) then acc else Transfer i v uid :: acc)
        _ => do
          whenST (isFieldConsumeOp nd.instr) $ forEachST nd.src (\v =>
            whenJustST !(fieldIdxOfCellST st xId kt v) (\p => setBitST blocked (fst p)))
          walk reads blocked rest acc

emitHotUnpackPrefixST : LayoutTable -> UOpId -> KnownTag -> List FieldTransfer ->
                        STNatMap s UOpId -> RegionId -> ReuseTx s ph ds -> ST s (UOpId, List UOpId)
emitHotUnpackPrefixST layouts xId kt absorbed existing hotR st = do
  loads <- newSTVec 8
  drops <- newSTVec 8
  grants <- mapListST (\sl => do
    Nothing <- pure (transferred sl.logicalIdx absorbed) | Just u => pure u
    v <- case !(lookupST existing sl.logicalIdx) of
      Just u => pure u
      Nothing => do
        u <- freshStmtNodeST st sl.ty hotR [xId] (InstField kt.sumId kt.ctorId sl.logicalIdx) {result = Refl}
        ignore (pushSTVec loads u)
        pure u
    drop <- freshStmtNodeST st TUnit hotR [v] (InstDrop DropFull)
    ignore (pushSTVec drops drop)
    pure v) (transferSlots layouts kt)
  tok <- freshStmtNodeST st TReuseTok hotR (xId :: grants) (InstReset (TakeFields kt.sumId kt.ctorId))
  pure (tok, !(toListSTVec loads) ++ (tok :: !(toListSTVec drops)))

emitColdPrefixST : DropKind -> UOpId -> List FieldTransfer -> RegionId -> ReuseTx s ph ds -> ST s (List UOpId)
emitColdPrefixST mode xId absorbed coldR st = do
  copies <- mapListST (\x => freshStmtNodeST st TUnit coldR [x.projectionId] InstDup) absorbed
  release <- freshStmtNodeST st TUnit coldR [xId] (InstDrop mode)
  pure (copies ++ [release])

visitSlice : ReuseTx s ph ds -> RegionId -> List UOpId -> (UOpNode -> ST s ()) -> ST s (Maybe (VisitedView UOpId s))
visitSlice st curR roots visit = do
  cap <- txNodeBoundST st.tx
  res <- visitOnceCheckedST cap roots (\u => do
    whenJustST !(txNodeST st.tx u) visit
    lookupNatMapOr st.users u [] >>= filterListST (\v => map (maybe False (\n => n.home == curR && floatingRecipe n)) (txNodeST st.tx v)))
  pure (either (const Nothing) Just res)

record TailPlan where
  constructor SealedTail
  owner     : RegionId
  remaining : List (Nat, RegionId)
  rest      : List UOpId
  final     : UOpId
  moved     : List UOpNode
  children  : List RegionId

planTailST : ReuseTx s ph ds -> RegionNode -> List UOpId -> List UOpId ->
             Maybe UOpId -> ST s (Maybe TailPlan)
planTailST st rn keep post param = do
  let roots = rn.term :: post
  moving <- newSTRef (the (List UOpNode) [])
  Just moved <- visitSlice st rn.rgnId (maybe roots (:: roots) param) (\n => modifySTRef moving (n ::)) | Nothing => pure Nothing
  True <- allListST (\u => not <$> memberVisited moved u) keep | False => pure Nothing
  nodes <- readSTRef moving
  let cut = minus (length rn.stmts) (length post)
      tailDecls = mapMaybe (\(pos, r) => if pos >= cut then Just (minus pos cut, r) else Nothing) rn.decls
      kids = map snd tailDecls ++ concatMap childRegionsOfNode nodes
  cap <- txRgnBoundST st.tx
  kidSet <- newSTBitSet cap
  forEachST kids (\k => whenST (k /= rn.rgnId && within cap k) (setBitST kidSet k))
  vis <- newSTBitSet cap; dirty <- newSTVec 8
  True <- allListST (\n => lookupNatMapOr st.users n.nodeId [] >>= allListST (userOk moved kidSet vis dirty cap)) nodes
    | False => pure Nothing
  pure (Just (SealedTail rn.rgnId tailDecls post rn.term nodes kids))
  where
    below : STSet RegionId s -> STSet RegionId s -> STVec s RegionId -> Bound Regions -> RegionId -> ST s Bool
    below kidSet vis dirty cap atR =
      ifST (atR == rn.rgnId) (pure False) $ do
        curRef <- newSTRef atR; hitRef <- newSTRef False
        _ <- whileFuelST (S cap.size) $ do
          r <- readSTRef curRef
          ifST (r.raw >= cap.limit) (pure False) $ do
            True <- markBitDirtyST vis dirty r | False => pure False
            ifST !(testBitST kidSet r) (writeSTRef hitRef True >> pure False) $ do
              Just reg <- txRegionST st.tx r | Nothing => pure False
              case reg.parent of
                Just p => ifST (p == rn.rgnId) (pure False) (writeSTRef curRef p >> pure True)
                Nothing => pure False
        clearDirtyBitsST vis dirty
        readSTRef hitRef

    userOk : VisitedView UOpId s -> STSet RegionId s -> STSet RegionId s -> STVec s RegionId ->
             Bound Regions -> UOpId -> ST s Bool
    userOk moved kidSet vis dirty cap u =
      ifST !(memberVisited moved u) (pure True) $ do
        Just user <- txNodeST st.tx u | Nothing => pure True
        ifST (user.home == rn.rgnId) (pure False) (below kidSet vis dirty cap user.home)

moveTailToJoinST : TailPlan -> RegionId -> Maybe (UOpId, BlockArg) -> ReuseTx s ph ds -> ST s ()
moveTailToJoinST plan joinR param st = do
  forEachST plan.moved (\n => txPutNodeST st.tx (rehomeNode joinR n) >> consNatMap st.nodesByRgn joinR n.nodeId)
  forEachST plan.children (\rid => whenJustST !(txRegionST st.tx rid) (\cr => txPutRegionST st.tx ({ parent := Just joinR } cr)))
  whenJustST param (\(old, new) => forEachST !(lookupNatMapOr st.users old []) (\u =>
    whenJustST !(txNodeST st.tx u) (\nd => putNodeST st (withNodeSrc nd (remapSrc (\v => if v == old then new.argId else v) nd.src)))))
  txPutRegionST st.tx (MkRegionNode joinR (Just plan.owner) RgnJoin (maybe [] (\(_, v) => [v]) param) plan.remaining plan.rest plan.final)

branchAt : RegionNode -> TailPlan -> List UOpId -> RegionId -> UOpId -> UOpId -> RegionNode
branchAt rn plan kept joinR probe sw =
  let cut = minus (length rn.stmts) (length plan.rest)
      prior = takeWhile (\(pos, _) => pos < cut) rn.decls
  in {decls $= (++ [(length kept, joinR)]), stmts $= (++ [probe]), term := sw} (retainBindings ({decls := prior} rn) kept)

isSafeFlatStmt : UOpId -> UOpNode -> Bool
isSafeFlatStmt xId nd = nd.op /= OpReset && not (elem xId nd.src) && null (childRegionsOfNode nd)

collectMidPuresST : ReuseTx s ph ds -> RegionId -> List UOpId -> ST s (Maybe (List UOpNode))
collectMidPuresST st curR seedIds = do
  let seeds = SS.fromList seedIds
  nodes <- newSTRef (the (List UOpNode) [])
  Just _ <- visitSlice st curR seedIds (\nd => whenST (not (SS.contains nd.nodeId seeds)) (modifySTRef nodes (nd ::))) | Nothing => pure Nothing
  map (Just . sortBy (\a, b => compare a.nodeId b.nodeId)) (readSTRef nodes)

noDeadOrCellRefST : LayoutTable -> ReuseTx s ph ds -> UOpId -> KnownTag -> List FieldTransfer -> List UOpNode -> ST s Bool
noDeadOrCellRefST layouts st xId kt absorbed = allListST (allListST live . (.src))
  where
    live : UOpId -> ST s Bool
    live u = do
      let False = u == xId | True => pure False
      Just (i, ty) <- fieldIdxOfCellST st xId kt u | Nothing => pure True
      pure (not (isTrackedLayoutTy ty layouts) || transferred i absorbed == Just u)

cloneFlatSliceST : RegionId -> List UOpNode -> List (UOpId, UOpId) -> ReuseTx s ph ds -> ST s (STMap UOpId s UOpId)
cloneFlatSliceST dstR nodes initPairs st = do
  nMap <- fromListNatMap !(txNodeBoundST st.tx) initPairs
  forEachST nodes (numberClone st nMap . (.nodeId))
  forEachST nodes (\nd => do
    nid <- lookupNatMapOr nMap nd.nodeId nd.nodeId
    inputs <- remapSrcM (\u => lookupNatMapOr nMap u u) nd.src
    putNodeST st (relabelNode nid dstR nd inputs))
  pure nMap

data SplitStage = ExpandResets | SpecializeDrops

data CloneSlice = Cloned (List UOpId) (List UOpNode) (List UOpId)

data TagCheck = InScope | MatchBeforeTake

data CellPlan
  = PlanSameRegion UOpId UOpId UOpId KnownTag (List UOpId) CloneSlice TailPlan (List FieldTransfer) Nat Nat Bits64 (List UOpId)
  | PlanCrossSubtree UOpId UOpId KnownTag (List UOpId) CloneSlice (List FieldTransfer) (List RegionNode)
  | PlanDrop TagCheck UOpId UOpId KnownTag (List UOpId) TailPlan (List FieldTransfer)

noEscapeST : ReuseTx s ph ds -> Bound Definitions -> List UOpId -> List UOpNode -> List UOpId ->
             (UOpNode -> ST s Bool) -> ST s Bool
noEscapeST st cap ids ps post allowed = do
  cloned <- newSTBitSet cap
  forEachST ids (setBitST cloned)
  forEachST ps (setBitST cloned . (.nodeId))
  False <- anyListST (testBitST cloned) post | True => pure False
  let safe = \u => usersOfST st u >>= allListST (\v =>
        ifST !(testBitST cloned v) (pure True) (txNodeST st.tx v >>= maybe (pure False) allowed))
  True <- allListST safe ids | False => pure False
  allListST (safe . (.nodeId)) ps

findCellST : SplitStage -> LayoutTable -> ReuseTx s ph ds -> STRef s (SS.SortedSet RegionId) ->
             Bound Definitions -> Bound Regions -> RegionNode -> ST s (Maybe (CellPlan, STNatMap s UOpId))
findCellST stage layouts st crossCloned nCap rCap rn = go [] rn.stmts
  where
    scanReuse : UOpId -> List UOpId -> List UOpId -> ST s (Maybe (List UOpId, UOpNode, List UOpId))
    scanReuse _ _ [] = pure Nothing
    scanReuse tokId rev (s :: ss) =
      txNodeST st.tx s >>= maybe (scanReuse tokId (s :: rev) ss) (\nd => case (nd.op, nd.src) of
        (OpReuse, t :: _) => if t == tokId then pure (Just (reverse rev, nd, ss)) else scanReuse tokId (s :: rev) ss
        _ => scanReuse tokId (s :: rev) ss)

    trySameRegion : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldTransfer -> ST s (Maybe CellPlan)
    trySameRegion resetId xId kt pre after absGrps = do
      Just (ids, nd, post) <- scanReuse resetId [] after | Nothing => pure Nothing
      let (InstReuse sid cid (TryReuse mask), _ :: fields) = (nd.instr, nd.src) | _ => pure Nothing
      let start = length pre; end = S (start + length ids)
      let False = any (\(i, _) => i > start && i <= end) rn.decls | True => pure Nothing
      nodes <- lookupNodesST st ids
      let True = all (isSafeFlatStmt xId) nodes | False => pure Nothing
      Just ps <- collectMidPuresST st rn.rgnId ids | Nothing => pure Nothing
      True <- map (all (== nd.nodeId)) (usersOfST st resetId) | False => pure Nothing
      True <- noEscapeST st nCap ids ps (pre ++ post) (\n => pure (n.nodeId == nd.nodeId)) | False => pure Nothing
      True <- noDeadOrCellRefST layouts st xId kt absGrps (nd :: nodes ++ ps) | False => pure Nothing
      Just tail <- planTailST st rn (pre ++ ids) post (Just nd.nodeId) | Nothing => pure Nothing
      pure (Just (PlanSameRegion resetId nd.nodeId xId kt pre (Cloned ids (ps ++ nodes) (ids ++ map (.nodeId) ps)) tail absGrps sid cid mask fields))

    -- Structural non-recloning rule (zero magic size/budget thresholds): each
    -- switch-arm/join subtree is cloned at most once per function pass.
    tryCrossSubtree : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldTransfer -> ST s (Maybe CellPlan)
    tryCrossSubtree resetId xId kt pre midIds absGrps = do
      False <- map (SS.contains rn.rgnId) (readSTRef crossCloned) | True => pure Nothing
      Just term <- txNodeST st.tx rn.term | Nothing => pure Nothing
      let False = term.op /= OpSwitch || any (\(i, _) => i > length pre) rn.decls | True => pure Nothing
      nodes <- lookupNodesST st midIds
      Just (inside, regions) <- subtreeST st rCap (childRegionsOfNode term) | Nothing => pure Nothing
      let True = all (isSafeFlatStmt xId) nodes && all (\r => r.kind == RgnSwitchArm || r.kind == RgnJoin) regions | False => pure Nothing
      children <- regionNodesST st regions
      let True = any (\n => n.op == OpReuse && head' n.src == Just resetId) children | False => pure Nothing
      Just ps <- collectMidPuresST st rn.rgnId (resetId :: midIds) | Nothing => pure Nothing
      let valid = \u => do
            Just n <- txNodeST st.tx u | Nothing => pure False
            True <- memberVisited inside n.home | False => pure False
            pure (case (n.instr, n.src) of (InstReuse _ _ _, t :: _) => t == resetId; (InstDrop DropMaybeToken, [t]) => t == resetId; _ => False)
      True <- allListST valid !(usersOfST st resetId) | False => pure Nothing
      True <- noEscapeST st nCap midIds ps pre (\n => ifST (n.nodeId == rn.term) (pure True) (memberVisited inside n.home)) | False => pure Nothing
      True <- noDeadOrCellRefST layouts st xId kt absGrps (term :: nodes ++ ps ++ children) | False => pure Nothing
      pure (Just (PlanCrossSubtree resetId xId kt pre (Cloned midIds (ps ++ nodes ++ (term :: children)) (midIds ++ map (.nodeId) ps ++ map (.nodeId) children)) absGrps regions))

    plan : TagCheck -> UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldTransfer -> ST s (Maybe CellPlan)
    plan checkTag sid x kt pre rest absorbed = case stage of
      ExpandResets => trySameRegion sid x kt pre rest absorbed >>= maybe (tryCrossSubtree sid x kt pre rest absorbed) (pure . Just)
      SpecializeDrops => do
        let fields = ctorFields kt.ctor
        let True = any (\sl => isTrackedLayoutTy sl.ty layouts) fields | False => pure Nothing
        let False = isNil absorbed && (any (\sl => sl.ty == TSum kt.sumId) fields || case sumKind kt.sumInfo of Single => True; _ => False) | True => pure Nothing
        -- Pay for an extra tag test only when multiple moves share it
        -- and no managed fields would need to be dropped separately.
        let True = case (checkTag, absorbed) of
              (InScope, _) => True
              (MatchBeforeTake, _ :: _ :: _) => length absorbed == count (requiresCredit layouts . (.ty)) fields
              _ => False
            | False => pure Nothing
        map (map (\tail => PlanDrop checkTag sid x kt pre tail absorbed)) (planTailST st rn pre rest Nothing)

    cell : UOpNode -> Maybe UOpId
    cell nd = case (stage, nd.instr, nd.src) of
      (ExpandResets, InstReset ReleaseFields, [x]) => Just x
      (SpecializeDrops, InstDrop DropFull, [x]) => Just x
      _ => Nothing

    -- A projection suggests a constructor to test, never a proof. Only
    -- attempt a complete transfer on an owned input at its last use.
    candidate : UOpId -> List UOpId -> ST s (Maybe KnownTag)
    candidate x (last :: _) = do
      Just (InstDup, [v]) <- map (map (\n => (n.instr, n.src))) (txNodeST st.tx last) | _ => pure Nothing
      Just (InstField sid cid _, [u]) <- map (map (\n => (n.instr, n.src))) (txNodeST st.tx v) | _ => pure Nothing
      Just (Argument r a) <- txDefST st.tx x | _ => pure Nothing
      pure (if u == x && r == rn.rgnId && a.argMode == Owned then mkKnownTag layouts sid cid else Nothing)
    candidate _ _ = pure Nothing

    go : List UOpId -> List UOpId -> ST s (Maybe (CellPlan, STNatMap s UOpId))
    go _ [] = pure Nothing
    go preRev (sid :: rest) = do
      Just x <- map (>>= cell) (txNodeST st.tx sid) | Nothing => go (sid :: preRev) rest
      known <- inferKnownTagWithST layouts (txNodeST st.tx) (map (map defTy) . txDefST st.tx) (txRegionST st.tx) rCap.size rn.rgnId x
      Just kt <- (case (known, stage) of (Nothing, SpecializeDrops) => candidate x preRev; _ => pure known)
        | Nothing => go (sid :: preRev) rest
      forwarded <- case (stage, rest) of
        (ExpandResets, next :: _) => do
          Just n <- txNodeST st.tx next | Nothing => pure []
          let (InstReuse s c (TryReuse mask), t :: fs) = (n.instr, n.src) | _ => pure []
          pure (if t == sid && s == kt.sumId && c == kt.ctorId && mask /= 0 then fs else [])
        _ => pure []
      (reads, absorbed) <- unpackReadsST layouts st x kt preRev forwarded
      Just p <- plan (maybe MatchBeforeTake (const InScope) known) sid x kt (reverse preRev) rest absorbed | Nothing => go (sid :: preRev) rest
      pure (Just (p, reads))

setupUniqueSplitST : Maybe RegionId -> LayoutTable -> STNatMap s UOpId -> RegionId -> UOpId -> KnownTag -> List UOpId -> List FieldTransfer ->
                     ReuseTx s ph ds -> ST s (RegionId, RegionId, List UOpId, UOpId, UOpId, List UOpId, List UOpId, UOpId)
setupUniqueSplitST slow layouts existing curR x kt pre absorbed st = do
  hotR <- txFreshRegionST st.tx; coldR <- txFreshRegionST st.tx
  kept <- ifST (isNil absorbed) (pure pre) $ do
    bits <- newSTBitSet !(txNodeBoundST st.tx)
    forEachST absorbed (setBitST bits . dupId)
    filterListST (map not . testBitST bits) pre
  uniq <- freshStmtNodeST st TBool curR [x] InstIsUnique
  (tok, hot) <- emitHotUnpackPrefixST layouts x kt absorbed existing hotR st
  cold <- emitColdPrefixST (maybe DropUnshare (const DropFull) slow) x absorbed (fromMaybe coldR slow) st
  sw <- freshTermNodeST st curR [uniq] (InstSwitch [(1, hotR)] coldR)
  pure (hotR, coldR, kept, uniq, tok, hot, cold, sw)

heldReuse : KnownTag -> Nat -> Nat -> Bits64 -> ReusePlan
heldReuse kt sid cid bits = if sid == kt.sumId && cid == kt.ctorId then SameCtor bits else RetagCell

cloneSubtreeArmST : Bool -> UOpId -> KnownTag -> RegionNode -> RegionId -> CloneSlice ->
                    List RegionNode -> UOpId -> List UOpId -> ReuseTx s ph ds -> ST s ()
cloneSubtreeArmST isHot resetId kt rn armR (Cloned midIds nodes _) descRgns tokHot pfxStmts st = do
  let curR = rn.rgnId
  rCap <- txRgnBoundST st.tx; nCap <- txNodeBoundST st.tx
  rMap <- newSTNatMap rCap
  forEachST descRgns (\r => txFreshRegionST st.tx >>= insertST rMap r.rgnId)
  let skipCold = \n => not isHot && n.instr == InstDrop DropMaybeToken && n.src == [resetId]
      keptNodes = if isHot then nodes else filter (not . skipCold) nodes
  nMap <- fromListNatMap nCap (if isHot then [(resetId, tokHot)] else [])
  forEachST keptNodes (numberClone st nMap . (.nodeId))
  forEachST descRgns (\r => forEachST r.args (numberClone st nMap . argId))
  forEachST keptNodes (\nd => do
    nid <- lookupNatMapOr nMap nd.nodeId nd.nodeId; hm <- lookupNatMapOr rMap nd.home armR
    let copyNode = do ss <- remapSrcM (\u => lookupNatMapOr nMap u u) nd.src
                      traverseNodeRegions (\r => lookupNatMapOr rMap r r) (relabelNode nid hm nd ss) >>= putNodeST st
    case (nd.instr, nd.src) of
      (InstReuse rSid rCid (TryReuse uMask), t :: fs) => ifST (t /= resetId) copyNode $ do
        fs' <- remapIdsST nMap fs
        putNodeST st $ if isHot
          then (mkStmtNode nid (TSum rSid) hm (tokHot :: fs') (InstReuse rSid rCid (heldReuse kt rSid rCid uMask))).node
          else (mkStmtNode nid (TSum rSid) hm fs' (InstCon rSid rCid FreshCell)).node
      (InstDrop DropMaybeToken, [t]) => ifST (isHot && t == resetId)
        (putNodeST st (mkStmtNode nid TUnit hm [tokHot] (InstDrop DropToken)).node) copyNode
      _ => copyNode)
  txPutRegionST st.tx (MkRegionNode armR (Just curR) RgnSwitchArm [] [] (pfxStmts ++ !(remapIdsST nMap midIds)) !(lookupNatMapOr nMap rn.term rn.term))
  -- The arm owns the copied suffix. Backedges still enter the original
  -- region with its arguments, so reparent only after copying the jumps.
  insertST rMap curR armR
  forEachST descRgns (\r => do
    ids <- if isHot then pure r.stmts else filterListST (map (not . maybe False skipCold) . txNodeST st.tx) r.stmts
    Right mv <- relocateRegionST nMap rMap ({ parent := Just (fromMaybe curR r.parent) } (retainBindings r ids)) | Left _ => pure ()
    txPutRegionST st.tx mv)

applyCellST : LayoutTable -> ReuseTx s ph ds -> RegionNode -> STNatMap s UOpId -> CellPlan -> ST s ()
applyCellST layouts st rn reads (PlanSameRegion resetId reuseId xId kt pre (Cloned midIds nodes old)
                                         tail absGrps rSid rCid uMask rFields) = do
  let curR = rn.rgnId
  mDirectTerm <- if not (null tail.rest && null tail.remaining && null tail.children) then pure Nothing else
    map (\m => m >>= \tn => if tn.instr == InstReturn && tn.src == [reuseId] then Just tail.final else Nothing) (txNodeST st.tx tail.final)
  -- A frame split turns earlier projections into independent arguments.
  -- Recover them here from the owner so both arms see the exact loan.
  refreshed <- mapListST (\t => do
    local <- lookupST reads t.fieldIdx
    False <- pure (local == Just t.projectionId) | True => pure t
    Just n <- txNodeST st.tx t.projectionId | Nothing => pure t
    v <- freshStmtNodeST st n.ty curR [xId] (InstField kt.sumId kt.ctorId t.fieldIdx) {result = Refl}
    pure ({projectionId := v} t)) absGrps
  let moved = mapMaybe (\(a,b) => if a.projectionId == b.projectionId then Nothing else Just (a.projectionId, b.projectionId)) (zip absGrps refreshed)
      fields = if null moved then rFields else map (\u => fromMaybe u (lookup u moved)) rFields
      before = if null moved then pre else pre ++ map snd moved
  (hotR, coldR, preAnc, uniqNd, tokHot, hotPfx, coldPfx, swId) <- setupUniqueSplitST Nothing layouts reads curR xId kt before refreshed st
  nMapH <- cloneFlatSliceST hotR nodes [(resetId, tokHot)] st; hFields <- remapIdsST nMapH fields; hMids <- remapIdsST nMapH midIds
  resHot <- freshStmtNodeST st (TSum rSid) hotR (tokHot :: hFields) (InstReuse rSid rCid (heldReuse kt rSid rCid uMask))
  nMapC <- cloneFlatSliceST coldR nodes [] st; cFields <- remapIdsST nMapC fields; cMids <- remapIdsST nMapC midIds
  resCold <- freshStmtNodeST st (TSum rSid) coldR cFields (InstCon rSid rCid FreshCell)
  let retired = resetId :: reuseId :: (map dupId absGrps ++ old)
      emit = \exit => do
        txPutRegionST st.tx (MkRegionNode hotR (Just curR) RgnSwitchArm [] [] (hotPfx ++ hMids ++ [resHot]) !(exit hotR resHot))
        txPutRegionST st.tx (MkRegionNode coldR (Just curR) RgnSwitchArm [] [] (coldPfx ++ cMids ++ [resCold]) !(exit coldR resCold))
  case mDirectTerm of
    Just termId => do
      emit (\r, v => freshTermNodeST st r [v] InstReturn)
      txPutRegionST st.tx ({ stmts $= (++ [uniqNd]), term := swId } (retainBindings rn preAnc))
      forEachST (termId :: retired) (txDeleteNodeST st.tx)
    Nothing => do
      joinR <- txFreshRegionST st.tx; u <- txFreshNodeST st.tx
      emit (\r, v => freshTermNodeST st r [v] (InstJump joinR))
      moveTailToJoinST tail joinR (Just (reuseId, MkBlockArg u (TSum rSid) Owned)) st
      txPutRegionST st.tx (branchAt rn tail preAnc joinR uniqNd swId)
      forEachST retired (txDeleteNodeST st.tx)
applyCellST layouts st rn reads (PlanCrossSubtree rid x kt pre slice@(Cloned _ _ old) ds rs) = do
  let curR = rn.rgnId
  (hotR, coldR, kept, uniq, tok, hot, cold, sw) <- setupUniqueSplitST Nothing layouts reads curR x kt pre ds st
  cloneSubtreeArmST True rid kt rn hotR slice rs tok hot st
  cloneSubtreeArmST False rid kt rn coldR slice rs tok cold st
  txPutRegionST st.tx ({ stmts $= (++ [uniq]), term := sw } (retainBindings rn kept))
  forEachST (rid :: rn.term :: (map dupId ds ++ old)) (txDeleteNodeST st.tx)
  forEachST rs (txDeleteRegionST st.tx . (.rgnId))
applyCellST layouts st rn reads (PlanDrop checkTag dropId x kt pre tail absorbed) = do
  let curR = rn.rgnId
  joinR <- txFreshRegionST st.tx
  (probe, slow) <- case checkTag of
    InScope => pure (curR, Nothing)
    MatchBeforeTake => do
      guardR <- txFreshRegionST st.tx
      pure (guardR, Just !(txFreshRegionST st.tx))
  (uniqR, sharedR, kept, uniq, tok, hot, cold, sw) <- setupUniqueSplitST slow layouts reads probe x kt pre absorbed st
  let send : RegionId -> RegionId -> RegionKind -> List UOpId -> RegionId -> ST s ()
      send r parent kind body dest = do
        jmp <- freshTermNodeST st r [] (InstJump dest)
        txPutRegionST st.tx (MkRegionNode r (Just parent) kind [] [] body jmp)
  release <- freshStmtNodeST st TUnit uniqR [tok] (InstDrop DropToken)
  send uniqR probe RgnSwitchArm (hot ++ [release]) joinR
  moveTailToJoinST tail joinR Nothing st
  case slow of
    Nothing => do
      send sharedR curR RgnSwitchArm cold joinR
      txPutRegionST st.tx (branchAt rn tail kept joinR uniq sw)
    -- Both failed probes keep the original retains and full release.
    -- Only a matching tag and a unique owner reach TakeFields.
    Just copy => do
      miss <- txFreshRegionST st.tx
      tag <- freshStmtNodeST st (TInt W32 Unsigned) curR [x] InstTag
      choose <- freshTermNodeST st curR [tag] (InstSwitch [(cast kt.ctorId, probe)] miss)
      txPutRegionST st.tx (MkRegionNode probe (Just curR) RgnSwitchArm [] [] [uniq] sw)
      send miss curR RgnSwitchArm [] copy
      send sharedR probe RgnSwitchArm [] copy
      send copy curR RgnJoin cold joinR
      txPutRegionST st.tx ({decls $= (++ [(length kept, copy)])} (branchAt rn tail kept joinR tag choose))
  forEachST (dropId :: map dupId absorbed) (txDeleteNodeST st.tx)

splitCellsST : LayoutTable -> ReuseTx s ph ds -> RegionId -> SplitStage -> Nat -> ST s Bool
splitCellsST _ _ _ _ Z = pure False
splitCellsST layouts st root stage n = do
  crossCloned <- newSTRef (the (SS.SortedSet RegionId) SS.empty)
  cap0 <- txRgnBoundST st.tx
  let maxEdits = S n
  visit crossCloned (cap0.size + 5 * maxEdits + 1024) maxEdits SS.empty [root] False
  where
    markNew : Nat -> Bound Regions -> SS.SortedSet RegionId -> SS.SortedSet RegionId
    markNew Z _ acc = acc
    markNew (S k) at acc = let (rid, next) = allot at in markNew k next (SS.insert rid acc)

    childrenOfST : RegionNode -> ST s (List RegionId)
    childrenOfST rn = foldListST (\acc, u => map (maybe acc (\nd => childRegionsOfNode nd ++ acc)) (txNodeST st.tx u))
                                 (map snd rn.decls) (rn.term :: rn.stmts)

    visit : STRef s (SS.SortedSet RegionId) -> Nat -> Nat -> SS.SortedSet RegionId -> List RegionId -> Bool -> ST s Bool
    visit _ Z _ _ _ changed = pure changed
    visit _ _ Z _ _ changed = pure changed
    visit _ _ _ _ [] changed = pure changed
    visit cloned (S fuel) editsLeft done (rid :: work) changed =
      if SS.contains rid done then visit cloned fuel editsLeft done work changed
      else do
        Just rn <- txRegionST st.tx rid | Nothing => visit cloned fuel editsLeft (SS.insert rid done) work changed
        cap <- txRgnBoundST st.tx; nCap <- txNodeBoundST st.tx
        case !(findCellST stage layouts st cloned nCap cap rn) of
          Just (p, reads) => do
            applyCellST layouts st rn reads p
            case p of
              PlanCrossSubtree _ _ _ _ _ _ _ => do
                newCap <- txRgnBoundST st.tx
                modifySTRef cloned (markNew (minus newCap.size cap.size) cap)
              _ => pure ()
            visit cloned fuel (pred editsLeft) done (rid :: work) True
          Nothing => do
            kids <- childrenOfST rn
            visit cloned fuel editsLeft (SS.insert rid done) (kids ++ work) changed

editCells : LayoutTable -> CheckedBody ph ds -> Maybe (List UOpNode, List RegionNode)
editCells layouts cb =
  let f = checkedGraph cb
      (resets, drops) = foldl step (0, 0) f.nodes in
  if (drops == 0 && resets == 0) || isNil f.regions then Nothing else runST (\s => do
    st <- initReuseTxST {s} cb
    expanded <- splitCellsST layouts st f.root ExpandResets resets
    n <- if expanded then txFoldNodesST st.tx 0 (\i, nd => case nd.instr of InstDrop DropFull => S i; _ => i) else pure drops
    specialized <- splitCellsST layouts st f.root SpecializeDrops n
    ifST (expanded || specialized) (map Just (commitTxST st.tx)) (pure Nothing))
  where
    step : (Nat, Nat) -> UOpNode -> (Nat, Nat)
    step (r, d) n = case (n.instr, n.src) of
      (InstReset ReleaseFields, _) => (S r, d)
      (InstDrop DropFull, [x]) => case map defTy (bodyDef cb x) of Just (TSum _) => (r, S d); _ => (r, d)
      _ => (r, d)

cellAction : LayoutTable -> (cb : CheckedBody PhPostMemory ds) -> Either VerifyError (Maybe FnGraph)
cellAction layouts cb = let f = checkedGraph cb in case editCells layouts cb of
  Nothing => Right (if null (pendingChecks f).shallowResets then Nothing else Just f)
  Just (ns, rs) => case (f.rootArgs, map (.args) (lookupRegion f.root rs)) of
    (Just a, Just b) => if a == b then Right (Just (MkFnGraph f.fnId f.fnName f.retTy f.root ns rs))
                        else Left (ErrInFunction f.fnName (ErrBadRootRegion f.root))
    _ => Left (ErrInFunction f.fnName (ErrMissingRegion f.root))

walkReuse : LayoutTable -> (cbs : List (CheckedBody PhPostMemory ds)) ->
            Either VerifyError (ReuseRevision (map UOp.Arena.Body.checkedGraph cbs))
walkReuse _ [] = Right (MkReuseRevision [] [] DeltaNil)
walkReuse table (cb :: cbs) = do
  step <- cellAction table cb
  MkReuseRevision ys todo d <- walkReuse table cbs
  pure $ case step of
    Nothing => MkReuseRevision (checkedGraph cb :: ys) todo (DeltaKeep d)
    Just g  => MkReuseRevision (g :: ys) (g :: todo) (DeltaReplace d)

export
runDropSpecAndExpandReuse : {0 imports : RustRegistry} ->
  (table : LayoutTable) -> (m : UIRModule) ->
  (linked : LinkedProof PhPostMemory imports m) ->
  (0 paid : Charged table m.roots (linkedSignatures linked) m.fns) ->
  Either VerifyError (ReuseRevision m.fns)
runDropSpecAndExpandReuse table _ linked _ =
  replace {p = \fs => Either VerifyError (ReuseRevision fs)}
          (linkedBodiesGraphs linked)
          (walkReuse table (linkedBodies linked))
