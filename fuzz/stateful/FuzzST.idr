-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Dependent stateful `Test.Search.Machine` verification for `Linear.ST`
||| (`STArray`, `STVec`, `STTable`, `STBitSet`).
module FuzzST

import Array
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import Linear.Notation
import Linear.ST
import Test.Search

%default total

------------------------------------------------------------------------------
-- Generic Tagged Vocabulary + Pure Model & Assertion Helpers
------------------------------------------------------------------------------

record Tag (0 tag : Type) (n : Nat) where
  constructor MkTag
  idx : Fin n

{0 tag : Type} -> {0 n : Nat} -> Eq (Tag tag n) where a == b = a.idx == b.idx

{0 tag : Type} -> {n : Nat} -> Finite (Tag tag n) where
  count = n; toFin = (.idx); fromFin = MkTag; toFrom (MkTag _) = Refl; fromTo _ = Refl

chk : Bool -> String -> Either String ()
chk True  _   = Right ()
chk False msg = Left msg

chkStep : Bool -> String -> StepOutcome r -> Either String (StepOutcome r)
chkStep ok msg out = out <$ chk ok msg

acc : k -> Situation (StepFeature k r)
acc k = Single (MkStepFeature k StepAccepted)

ref : k -> r -> Situation (StepFeature k r)
ref k r = Single (MkStepFeature k (StepRefused r))

seq : k -> k -> Situation (StepFeature k r)
seq a b = Pair (MkStepFeature a StepAccepted) (MkStepFeature b StepAccepted)

listSet : Nat -> a -> List a -> List a
listSet _     _ []        = []
listSet Z     v (_ :: xs) = v :: xs
listSet (S k) v (x :: xs) = x :: listSet k v xs

listPop : List a -> Maybe (List a, a)
listPop []        = Nothing
listPop [x]       = Just ([], x)
listPop (x :: xs) = map (\(ys, z) => (x :: ys, z)) (listPop xs)

assocPut : Nat -> a -> List (Nat, a) -> List (Nat, a)
assocPut k v [] = [(k, v)]
assocPut k v ((k', v') :: rest) = case compare k k' of
  LT => (k, v) :: (k', v') :: rest; EQ => (k, v) :: rest; GT => (k', v') :: assocPut k v rest

assocDel : Nat -> List (Nat, a) -> List (Nat, a)
assocDel _ [] = []
assocDel k ((k', v) :: rest) = if k == k' then rest else (k', v) :: assocDel k rest

setIns : Nat -> List Nat -> List Nat
setIns x [] = [x]
setIns x (y :: ys) = case compare x y of LT => x :: y :: ys; EQ => y :: ys; GT => y :: setIns x ys

setDel : Nat -> List Nat -> List Nat
setDel _ [] = []
setDel x (y :: ys) = case compare x y of LT => y :: ys; EQ => ys; GT => y :: setDel x ys

genKey : List (Nat, Int) -> List Nat -> Gen Nat
genKey present deleted =
  let fresh = do
        raw <- genFreq [(3, map (* 4) (pickNatRange 0 7)), (4, pickNatRange 0 28)]
        pure (bump 32 raw)
  in case (present, deleted) of
       ([], [])         => fresh
       (p :: ps, [])    => genFreq [(3, map (\i => fst (index i (p ::: fromList ps))) (genFin (S (length ps)))), (3, fresh)]
       ([], d :: ds)    => genFreq [(3, map (\i => index i (d ::: fromList ds)) (genFin (S (length ds)))), (3, fresh)]
       (p :: ps, d :: ds) => genFreq
         [ (4, map (\i => fst (index i (p ::: fromList ps))) (genFin (S (length ps))))
         , (3, map (\i => index i (d ::: fromList ds)) (genFin (S (length ds))))
         , (3, fresh) ]
  where
    bump : Nat -> Nat -> Nat
    bump Z k = k
    bump (S left) k = if isJust (lookup k present) || elem k deleted then bump left (S k) else k

stepSits : List (StepFeature k r) -> List (Situation (StepFeature k r))
stepSits feats = map Single feats ++ pairs feats
  where
    pairs : List (StepFeature k r) -> List (Situation (StepFeature k r))
    pairs (a :: b :: rest) = Pair a b :: pairs (b :: rest)
    pairs _ = []

stStateful : {0 st, k, r : Type} -> {0 cmd : st -> Type}
          -> Finite k => Show k => Finite r => Show r => Eq r
          => {auto 0 nz : NonZero (Finite.count {a = k})}
          -> (mac : Machine st cmd k r)
          -> (minSteps, maxSteps : Nat) -> {auto 0 ok : LTE minSteps maxSteps}
          -> (Steps cmd mac.judge mac.initial -> Either (MachineError k r) (st, List (StepFeature k r)))
          -> List (Situation (StepFeature k r))
          -> List (String, String, Steps cmd mac.judge mac.initial -> Either (MachineError k r) (st, List (StepFeature k r)))
          -> Budget -> Property
stStateful {k} @{finK} @{_} @{finR} @{_} @{_} @{nz} mac minS maxS @{ok} runAll reqSits kills bdg =
  exploreAs KindStateful $ MkExploreSpec
    (Plain (genStepsSwarm {k} @{finK} @{nz} mac minS maxS @{ok}))
    reqSits (either (Left . show) (Right . stepSits . snd) . runAll)
    (\steps => "[" ++ fastConcat (intersperse ", " (showSteps mac steps)) ++ "]")
    [] (map (\(nm, why, bad) => MkKill nm why (either (Left . show) (const (Right ())) . bad)) kills) bdg

------------------------------------------------------------------------------
-- 1. STArray + STRef + withBorrowArray
------------------------------------------------------------------------------

data ArrKTag : Type where
ArrKind : Type; ArrKind = Tag ArrKTag 5
Show (Tag ArrKTag 5) where show (MkTag i) = index i ["ArrRead", "ArrWrite", "ArrModify", "ArrSwap", "ArrFreeze"]
kArrRead, kArrWrite, kArrModify, kArrSwap, kArrFreeze : ArrKind
kArrRead = MkTag 0; kArrWrite = MkTag 1; kArrModify = MkTag 2; kArrSwap = MkTag 3; kArrFreeze = MkTag 4

data ArrCmd : List Int -> Type where
  ArrRead   : Nat -> ArrCmd s
  ArrWrite  : Nat -> Int -> ArrCmd s
  ArrModify : Nat -> Int -> ArrCmd s
  ArrSwap   : Nat -> Nat -> ArrCmd s
  ArrFreeze : ArrCmd s

genArrIdx : Gen Nat
genArrIdx = genFreq [(5, pickNatRange 0 7), (2, pure 8), (1, pickNatRange 9 20)]

arrMachine : Machine (List Int) ArrCmd ArrKind ()
arrMachine = MkMachine (replicate 8 0) (const 3) kOf gCmd jdg shCmd
  where
    kOf : {0 s : List Int} -> ArrCmd s -> ArrKind
    kOf (ArrRead _) = kArrRead; kOf (ArrWrite _ _) = kArrWrite
    kOf (ArrModify _ _) = kArrModify; kOf (ArrSwap _ _) = kArrSwap; kOf ArrFreeze = kArrFreeze

    gCmd : (k : ArrKind) -> (s : List Int) -> Maybe (Gen (ArrCmd s))
    gCmd k _ = Just $ case finToNat k.idx of
      0 => map ArrRead genArrIdx
      1 => [| ArrWrite genArrIdx (pickIntRange (-20) 20) |]
      2 => [| ArrModify genArrIdx (pickIntRange (-5) 5) |]
      3 => [| ArrSwap genArrIdx genArrIdx |]
      _ => pure ArrFreeze

    jdg : (s : List Int) -> ArrCmd s -> Verdict (List Int) ()
    jdg s (ArrRead i)     = if i < 8 then Accepted s else Refused ()
    jdg s (ArrWrite i v)  = if i < 8 then Accepted (listSet i v s) else Refused ()
    jdg s (ArrModify i d) = if i < 8 then Accepted (listSet i (fromMaybe 0 (getAt i s) + d) s) else Refused ()
    jdg s (ArrSwap i j)   = if i < 8 && j < 8 then Accepted (fromMaybe s (do vi <- getAt i s; vj <- getAt j s; pure (listSet j vi (listSet i vj s)))) else Refused ()
    jdg s ArrFreeze       = Accepted s

    shCmd : {0 s : List Int} -> ArrCmd s -> String
    shCmd (ArrRead i) = "ArrRead(" ++ show i ++ ")"; shCmd (ArrWrite i v) = "ArrWrite(" ++ show i ++ "," ++ show v ++ ")"
    shCmd (ArrModify i d) = "ArrModify(" ++ show i ++ ",+" ++ show d ++ ")"; shCmd (ArrSwap i j) = "ArrSwap(" ++ show i ++ "," ++ show j ++ ")"
    shCmd ArrFreeze = "ArrFreeze"

checkArr : Array [<8] Int -> List Int -> Either String ()
checkArr arr expected =
  chk (map (index1 arr) (toList (Vect.allFins 8)) == expected) "STArray freeze mismatch"

freezeChk : STArray s 8 Int -> List Int -> Bool -> ST s (Either String (StepOutcome ()))
freezeChk arr after ok = do
  frozen <- freezeSTArray arr
  pure (map (\() => if ok then StepAccepted else StepRefused ()) (checkArr frozen after))

-- mut: 0=healthy, 1=drop last slot, 2=OOB clobbers slot 0
execArrStep : Nat -> STArray s 8 Int -> STRef s Int -> (mdl : List Int) -> ArrCmd mdl -> List Int -> Verdict (List Int) ()
           -> ST s (Either String (StepOutcome ()))
execArrStep mut arr wc mdl (ArrRead i) _ _ = do
  got <- readSTArrayNat arr i
  case natToFin i 8 of
    Just fi => do
      finGot <- readSTArrayFin arr fi
      pure $ chkStep (got == Just (fromMaybe 0 (getAt i mdl)) && finGot == fromMaybe 0 (getAt i mdl))
                     ("readSTArray mismatch at " ++ show i) StepAccepted
    Nothing => pure $ chkStep (isNothing got) ("OOB readSTArrayNat(" ++ show i ++ ")") (StepRefused ())
execArrStep mut arr wc _ (ArrWrite i v) after _ = do
  _ <- if (mut == 1 && i == 7) then pure ()
       else if (mut == 2 && i >= 8) then writeSTArrayNat arr 0 v
       else writeSTArrayNat arr i v
  _ <- whenST (i < 8) (modifySTRef wc (+ 1))
  freezeChk arr after (i < 8)
execArrStep _ arr _ _ (ArrModify i d) after _ = modifySTArrayNat arr i (+ d) >> freezeChk arr after (i < 8)
execArrStep _ arr _ _ (ArrSwap i j) after _   = swapSTArrayNat arr i j >> freezeChk arr after (i < 8 && j < 8)
execArrStep _ arr wc _ ArrFreeze after _ = do
  frozen <- freezeSTArray arr
  c <- readSTRef wc
  let MkBang borrowOk = LArray.withArray [<8] (the Int 0) (\la =>
        let la1 = foldl (\a, fk => LArray.write1 a fk (index1 frozen fk)) la (toList (Vect.allFins 8))
            ok # la2 = withBorrowArray la1 (\s, br => do
              oob <- readBorrowArrayNat br 8
              vals <- foldRangeST 0 8 (the (List Int) []) (\acc, k => map (\mv => acc ++ maybe [] pure mv) (readBorrowArrayNat br k))
              pure (isNothing oob && vals == after && lenBorrowArray br == 8))
            MkBang _ = LArray.freeze la2
        in MkBang ok)
  pure $ do chk (c >= 0) "negative writeCount"; checkArr frozen after; chkStep borrowOk "withBorrowArray mismatch" StepAccepted

runArrSteps : Nat -> Steps ArrCmd FuzzST.arrMachine.judge FuzzST.arrMachine.initial
           -> Either (MachineError ArrKind ()) (List Int, List (StepFeature ArrKind ()))
runArrSteps mut steps = runST (\s => do
  arr <- newSTArray 8 0; wc <- newSTRef (the Int 0)
  runStepsM arrMachine (execArrStep mut arr wc) steps)

propSTArray : NamedProperty
propSTArray = named "st/array-machine" $ stStateful arrMachine 4 18 (runArrSteps 0)
  [ acc kArrRead, ref kArrRead (), acc kArrWrite, ref kArrWrite (), acc kArrModify, acc kArrSwap, ref kArrSwap (), acc kArrFreeze, seq kArrWrite kArrRead ]
  [ ("arr-drop-last-slot", "silently drops writes to index cap-1", runArrSteps 1)
  , ("arr-oob-clobbers-0", "out-of-bounds write clobbers slot 0", runArrSteps 2) ]
  (MkBudget 80 60 (Just 400) (Bounded 400))

------------------------------------------------------------------------------
-- 2. STVec
------------------------------------------------------------------------------

data VecKTag : Type where
VecKind : Type; VecKind = Tag VecKTag 6
Show (Tag VecKTag 6) where show (MkTag i) = index i ["Push", "Pop", "Read", "Write", "Resize", "Length"]
kVPush, kVPop, kVRead, kVWrite, kVResize, kVLength : VecKind
kVPush = MkTag 0; kVPop = MkTag 1; kVRead = MkTag 2; kVWrite = MkTag 3; kVResize = MkTag 4; kVLength = MkTag 5

data VecRTag : Type where
VecRefusal : Type; VecRefusal = Tag VecRTag 3
Show (Tag VecRTag 3) where show (MkTag i) = index i ["EmptyPop", "OobHigh", "OobNeg"]
rEmptyPop, rOobHigh, rOobNeg : VecRefusal
rEmptyPop = MkTag 0; rOobHigh = MkTag 1; rOobNeg = MkTag 2

data VecCmd : List Int -> Type where
  VPush   : Int -> VecCmd s
  VPop    : VecCmd s
  VRead   : Int -> VecCmd s
  VWrite  : Int -> Int -> VecCmd s
  VResize : Nat -> Int -> VecCmd s
  VLength : VecCmd s

genVecIdx : Nat -> Gen Int
genVecIdx Z     = genFreq [(2, map cast (pickNatRange 0 8)), (2, pickIntRange (-16) (-1))]
genVecIdx (S k) = genFreq [(5, map cast (pickNatRange 0 k)), (2, map (\d => cast (S k + d)) (pickNatRange 0 8)), (1, pickIntRange (-16) (-1))]

vecMachine : Machine (List Int) VecCmd VecKind VecRefusal
vecMachine = MkMachine [] (\k => index k.idx [5, 3, 4, 3, 2, 2]) kOf gCmd jdg shCmd
  where
    kOf : {0 s : List Int} -> VecCmd s -> VecKind
    kOf (VPush _) = kVPush; kOf VPop = kVPop; kOf (VRead _) = kVRead
    kOf (VWrite _ _) = kVWrite; kOf (VResize _ _) = kVResize; kOf VLength = kVLength

    gCmd : (k : VecKind) -> (s : List Int) -> Maybe (Gen (VecCmd s))
    gCmd k s = Just $ case finToNat k.idx of
      0 => map VPush (pickIntRange (-50) 50)
      1 => pure VPop
      2 => map VRead (genVecIdx (length s))
      3 => [| VWrite (genVecIdx (length s)) (pickIntRange (-50) 50) |]
      4 => [| VResize (pickNatRange 0 14) (pickIntRange (-20) 20) |]
      _ => pure VLength

    jdg : (s : List Int) -> VecCmd s -> Verdict (List Int) VecRefusal
    jdg s (VPush x)     = Accepted (s ++ [x])
    jdg s VPop          = maybe (Refused rEmptyPop) (Accepted . fst) (listPop s)
    jdg s (VRead i)     = if i < 0 then Refused rOobNeg else if cast i < length s then Accepted s else Refused rOobHigh
    jdg s (VWrite i v)  = if i < 0 then Refused rOobNeg else if cast i < length s then Accepted (listSet (cast i) v s) else Refused rOobHigh
    jdg s (VResize n f) = Accepted (if n <= length s then take n s else s ++ replicate (minus n (length s)) f)
    jdg s VLength       = Accepted s

    shCmd : {0 s : List Int} -> VecCmd s -> String
    shCmd (VPush x) = "Push " ++ show x; shCmd VPop = "Pop"; shCmd (VRead i) = "Read(" ++ show i ++ ")"
    shCmd (VWrite i v) = "Write(" ++ show i ++ "," ++ show v ++ ")"; shCmd (VResize n f) = "Resize(" ++ show n ++ "," ++ show f ++ ")"; shCmd VLength = "Length"

popVerifyLoop : STVec s Int -> List Int -> ST s (Either String ())
popVerifyLoop _ [] = pure (Right ())
popVerifyLoop v (exp :: rest) = do got <- popSTVec v; if got == Just exp then popVerifyLoop v rest else pure (Left "resize-shrink pop mismatch")

-- mut: 0=healthy, 1=drop resize copy past cap 4, 2=empty pop returns Just 0, 3=OOB read wraps to 0
execVecStep : Nat -> STVec s Int -> (mdl : List Int) -> VecCmd mdl -> List Int -> Verdict (List Int) VecRefusal
           -> ST s (Either String (StepOutcome VecRefusal))
execVecStep mut v mdl (VPush x) _ _ = do
  let oldLen = length mdl
  idx <- pushSTVec v x
  _ <- whenST (mut == 1 && oldLen == 4) (ignore (replaceSTVec v 0 999999))
  newLen <- lenSTVec v
  pure $ chkStep (idx == oldLen && newLen == S oldLen) "pushSTVec len mismatch" StepAccepted
execVecStep mut v mdl VPop _ _ = do
  got0 <- popSTVec v
  let got = if mut == 2 && null mdl && isNothing got0 then Just 0 else got0
  pure $ case (listPop mdl, got) of
    (Nothing, Nothing)     => Right (StepRefused rEmptyPop)
    (Just (_, e), Just a)  => chkStep (a == e) "popSTVec value mismatch" StepAccepted
    _                      => Left "popSTVec diverged"
execVecStep mut v mdl (VRead i) _ _ =
  if i < 0 then pure (Right (StepRefused rOobNeg))
  else do
    let u : Nat = cast i
    got0 <- readSTVec v u
    got <- if mut == 3 && u >= length mdl && not (null mdl) then readSTVec v 0 else pure got0
    pure $ if u < length mdl
           then chkStep (got == getAt u mdl) "readSTVec mismatch" StepAccepted
           else chkStep (isNothing got) "OOB readSTVec returned Just" (StepRefused rOobHigh)
execVecStep _ v mdl (VWrite i val) after _ =
  if i < 0 then pure (Right (StepRefused rOobNeg))
  else do
    let u : Nat = cast i
    old <- replaceSTVec v u val
    if u < length mdl then do
      got <- readSTVec v u
      pure $ chkStep (old == getAt u mdl && got == Just val) "replaceSTVec mismatch" StepAccepted
    else do
      xs <- toListSTVec v
      pure $ chkStep (isNothing old && xs == after) "OOB replaceSTVec altered vec" (StepRefused rOobHigh)
execVecStep mut v mdl (VResize target fill) after _ = do
  let cur = length mdl
  res <- if target == 0 then clearSTVec v >> pure (Right ())
         else if target < cur then popVerifyLoop v (reverse (drop target mdl))
         else do
           _ <- forRangeST 0 (minus target cur) (\_ => ignore (pushSTVec v fill))
           _ <- whenST (mut == 1 && cur <= 4 && target > 4) (ignore (replaceSTVec v 0 999999))
           pure (Right ())
  case res of
    Left e => pure (Left e)
    Right () => do xs <- toListSTVec v; pure $ chkStep (xs == after) "resize mismatch" StepAccepted
execVecStep _ v _ VLength after _ = do
  n <- lenSTVec v; xs <- toListSTVec v
  pure $ chkStep (n == length after && xs == after) "lenSTVec/toListSTVec mismatch" StepAccepted

runVecSteps : Nat -> Steps VecCmd FuzzST.vecMachine.judge FuzzST.vecMachine.initial
           -> Either (MachineError VecKind VecRefusal) (List Int, List (StepFeature VecKind VecRefusal))
runVecSteps mut steps = runST (\s => do v <- newSTVec 4; runStepsM vecMachine (execVecStep mut v) steps)

propSTVec : NamedProperty
propSTVec = named "st/vec-machine" $ stStateful vecMachine 6 24 (runVecSteps 0)
  [ acc kVPush, acc kVPop, ref kVPop rEmptyPop, acc kVRead, ref kVRead rOobHigh, ref kVRead rOobNeg
  , acc kVWrite, ref kVWrite rOobHigh, acc kVResize, acc kVLength, seq kVPush kVPop, seq kVResize kVLength ]
  [ ("vec-drop-resize-copy", "loses slot 0 when growing past initial cap 4", runVecSteps 1)
  , ("vec-empty-pop-zero", "empty pop returns Just 0 instead of Nothing", runVecSteps 2)
  , ("vec-oob-read-wraps", "OOB high read wraps to slot 0 instead of Nothing", runVecSteps 3) ]
  (MkBudget 100 80 (Just 400) (Bounded 500))

------------------------------------------------------------------------------
-- 3. STTable
------------------------------------------------------------------------------

data TableKTag : Type where
TableKind : Type; TableKind = Tag TableKTag 6
Show (Tag TableKTag 6) where show (MkTag i) = index i ["Insert", "Modify", "Delete", "Lookup", "Size", "Clear"]
kTInsert, kTModify, kTDelete, kTLookup, kTSize, kTClear : TableKind
kTInsert = MkTag 0; kTModify = MkTag 1; kTDelete = MkTag 2; kTLookup = MkTag 3; kTSize = MkTag 4; kTClear = MkTag 5

record TableModel where
  constructor MkTableModel
  present : List (Nat, Int)
  deleted : List Nat

data TableCmd : TableModel -> Type where
  TInsert : Nat -> Int -> TableCmd st
  TModify : Nat -> Maybe Int -> TableCmd st
  TDelete : Nat -> TableCmd st
  TLookup : Nat -> TableCmd st
  TSize   : TableCmd st
  TClear  : TableCmd st

tableMachine : Machine TableModel TableCmd TableKind ()
tableMachine = MkMachine (MkTableModel [] []) (\k => index k.idx [5, 2, 3, 4, 2, 1]) kOf gCmd jdg shCmd
  where
    kOf : {0 s : TableModel} -> TableCmd s -> TableKind
    kOf (TInsert _ _) = kTInsert; kOf (TModify _ _) = kTModify; kOf (TDelete _) = kTDelete
    kOf (TLookup _) = kTLookup; kOf TSize = kTSize; kOf TClear = kTClear

    gCmd : (k : TableKind) -> (s : TableModel) -> Maybe (Gen (TableCmd s))
    gCmd k s = let gk = genKey s.present s.deleted in Just $ case finToNat k.idx of
      0 => [| TInsert gk (pickIntRange (-40) 40) |]
      1 => [| TModify gk (genFreq [(2, pure Nothing), (3, map Just (pickIntRange (-40) 40))]) |]
      2 => map TDelete gk
      3 => map TLookup gk
      4 => pure TSize
      _ => pure TClear

    jdg : (s : TableModel) -> TableCmd s -> Verdict TableModel ()
    jdg s (TInsert k v)        = Accepted (MkTableModel (assocPut k v s.present) (setDel k s.deleted))
    jdg s (TModify k Nothing)  = maybe (Accepted s) (\_ => Accepted (MkTableModel (assocDel k s.present) (setIns k s.deleted))) (lookup k s.present)
    jdg s (TModify k (Just v)) = Accepted (MkTableModel (assocPut k v s.present) (setDel k s.deleted))
    jdg s (TDelete k)          = maybe (Refused ()) (\_ => Accepted (MkTableModel (assocDel k s.present) (setIns k s.deleted))) (lookup k s.present)
    jdg s (TLookup k)          = maybe (Refused ()) (\_ => Accepted s) (lookup k s.present)
    jdg s TSize                = Accepted s
    jdg s TClear               = Accepted (MkTableModel [] (foldl (\acc, (k, _) => setIns k acc) s.deleted s.present))

    shCmd : {0 s : TableModel} -> TableCmd s -> String
    shCmd (TInsert k v) = "Insert(" ++ show k ++ "," ++ show v ++ ")"; shCmd (TModify k m) = "Modify(" ++ show k ++ "," ++ show m ++ ")"
    shCmd (TDelete k) = "Delete(" ++ show k ++ ")"; shCmd (TLookup k) = "Lookup(" ++ show k ++ ")"; shCmd TSize = "Size"; shCmd TClear = "Clear"

-- mut: 0=healthy, 1=broken tombstone reinsert, 2=drop growth copy, 3=stale delete
execTableStep : Nat -> STTable s Int -> (mdl : TableModel) -> TableCmd mdl -> TableModel -> Verdict TableModel () -> ST s (Either String (StepOutcome ()))
execTableStep mut tbl mdl (TInsert k v) _ _ = do
  _ <- unlessST (mut == 1 && elem k mdl.deleted) (insertST tbl k v >> whenST (mut == 2 && k >= 4) (deleteST tbl 0))
  pure $ chkStep (!(lookupST tbl k) == Just v && !(containsST tbl k)) "insertST mismatch" StepAccepted
execTableStep _ tbl _ (TModify k mv) _ _ = modifyST tbl k (const mv) >> map (\g => chkStep (g == mv) "modifyST mismatch" StepAccepted) (lookupST tbl k)
execTableStep mut tbl mdl (TDelete k) _ _ = do
  was <- containsST tbl k; _ <- unlessST (mut == 3) (deleteST tbl k); now <- containsST tbl k
  pure $ if now then Left "deleteST left key" else Right (if was then StepAccepted else StepRefused ())
execTableStep _ tbl mdl (TLookup k) _ _ = do
  got <- lookupST tbl k; has <- containsST tbl k
  pure $ case (lookup k mdl.present, got, has) of
    (Nothing, Nothing, False) => Right (StepRefused ()); (Just e, Just a, True) => chkStep (a == e) "lookupST value" StepAccepted
    _ => Left "lookupST diverged"
execTableStep _ tbl _ TSize after _ = do
  gotList <- toListST tbl; foldSum <- foldST (\acc, k, v => acc + cast k + v) (the Int 0) tbl
  let expSum = foldl (\acc, (k, v) => acc + cast k + v) (the Int 0) after.present
  pure $ chkStep (gotList == after.present && length gotList == length after.present && foldSum == expSum) "STTable Size mismatch" StepAccepted
execTableStep _ tbl _ TClear _ _ = clearST tbl >> map (\g => chkStep (null g) "clearST left entries" StepAccepted) (toListST tbl)

runTableSteps : Nat -> Steps TableCmd FuzzST.tableMachine.judge FuzzST.tableMachine.initial
             -> Either (MachineError TableKind ()) (TableModel, List (StepFeature TableKind ()))
runTableSteps mut steps = runST (\s => do tbl <- newSTTable 4; runStepsM tableMachine (execTableStep mut tbl) steps)

propSTTable : NamedProperty
propSTTable = named "st/table-machine" $ stStateful tableMachine 8 28 (runTableSteps 0)
  [ acc kTInsert, acc kTModify, acc kTDelete, ref kTDelete (), acc kTLookup, ref kTLookup (), acc kTSize, acc kTClear
  , Pair (MkStepFeature kTDelete StepAccepted) (MkStepFeature kTLookup (StepRefused ())), seq kTDelete kTInsert ]
  [ ("table-broken-tombstone-reinsert", "fails to re-insert a deleted key", runTableSteps 1)
  , ("table-drop-growth-copy", "corrupts slot 0 on growth past cap 4", runTableSteps 2)
  , ("table-stale-delete", "delete leaves entry visible", runTableSteps 3) ]
  (MkBudget 100 80 (Just 400) (Bounded 500))

------------------------------------------------------------------------------
-- 4. STBitSet
------------------------------------------------------------------------------

data BitKTag : Type where
BitKind : Type; BitKind = Tag BitKTag 7
Show (Tag BitKTag 7) where show (MkTag i) = index i ["Set", "Clear", "Test", "ClearAll", "Count", "UnionLarge", "Intersect"]
kBSet, kBClear, kBTest, kBClearAll, kBCount, kBUnion, kBIntersect : BitKind
kBSet = MkTag 0; kBClear = MkTag 1; kBTest = MkTag 2; kBClearAll = MkTag 3
kBCount = MkTag 4; kBUnion = MkTag 5; kBIntersect = MkTag 6

bsCap : Nat; bsCap = 260

data BitCmd : List Nat -> Type where
  BSet        : Nat -> BitCmd s
  BClear      : Nat -> BitCmd s
  BTest       : Nat -> BitCmd s
  BClearAll   : BitCmd s
  BCount      : BitCmd s
  BUnionLarge : List Nat -> BitCmd s
  BIntersect  : List Nat -> BitCmd s

genBoundaryNat : Gen Nat
genBoundaryNat = map (\i => index i (the (Vect 16 Nat) [0, 1, 62, 63, 64, 65, 126, 127, 128, 129, 191, 192, 254, 255, 256, 259])) (genFin 16)

genBitPos : Gen Nat
genBitPos = genFreq [(5, genBoundaryNat), (3, pickNatRange 0 259), (2, pickNatRange 260 320)]

bitMachine : Machine (List Nat) BitCmd BitKind ()
bitMachine = MkMachine [] (\k => index k.idx [5, 3, 4, 1, 3, 2, 2]) kOf gCmd jdg shCmd
  where
    kOf : {0 s : List Nat} -> BitCmd s -> BitKind
    kOf (BSet _) = kBSet; kOf (BClear _) = kBClear; kOf (BTest _) = kBTest
    kOf BClearAll = kBClearAll; kOf BCount = kBCount
    kOf (BUnionLarge _) = kBUnion; kOf (BIntersect _) = kBIntersect

    gCmd : (k : BitKind) -> (s : List Nat) -> Maybe (Gen (BitCmd s))
    gCmd k _ = Just $ case finToNat k.idx of
      0 => map BSet genBitPos
      1 => map BClear genBitPos
      2 => map BTest genBitPos
      3 => pure BClearAll
      4 => pure BCount
      5 => map BUnionLarge (genListRange 1 5 (genFreq [(2, genBoundaryNat), (2, pickNatRange 260 319)]))
      _ => map BIntersect (genListRange 0 5 (genFreq [(3, genBoundaryNat), (2, pickNatRange 0 191)]))

    jdg : (s : List Nat) -> BitCmd s -> Verdict (List Nat) ()
    jdg s (BSet b)         = if b < bsCap then Accepted (setIns b s) else Refused ()
    jdg s (BClear b)       = if b < bsCap then Accepted (setDel b s) else Refused ()
    jdg s (BTest b)        = if b < bsCap then Accepted s else Refused ()
    jdg _ BClearAll        = Accepted []
    jdg s BCount           = Accepted s
    jdg s (BUnionLarge xs) = Accepted (foldl (flip setIns) s (filter (< bsCap) xs))
    jdg s (BIntersect xs)  = Accepted (filter (\x => elem x (filter (< 192) xs)) s)

    shCmd : {0 s : List Nat} -> BitCmd s -> String
    shCmd (BSet p) = "Set(" ++ show p ++ ")"; shCmd (BClear p) = "Clear(" ++ show p ++ ")"; shCmd (BTest p) = "Test(" ++ show p ++ ")"
    shCmd BClearAll = "ClearAll"; shCmd BCount = "Count"; shCmd (BUnionLarge xs) = "Union(" ++ show xs ++ ")"; shCmd (BIntersect xs) = "Intersect(" ++ show xs ++ ")"

mkBitSrc : Nat -> List Nat -> ST s (STBitSet s)
mkBitSrc cap xs = do src <- newSTBitSet cap; _ <- forEachST xs (setBitST src); pure src

-- mut: 0=healthy, 1=off-by-1 word64, 2=leak tailMask, 3=ignore word 2
execBitStep : Nat -> STBitSet s -> (mdl : List Nat) -> BitCmd mdl -> List Nat -> Verdict (List Nat) ()
           -> ST s (Either String (StepOutcome ()))
execBitStep mut bs _ (BSet b) _ _ =
  if b < bsCap then do
    _ <- setBitST bs (if mut == 1 && b == 64 then 63 else b)
    pure $ chkStep !(testBitST bs b) "setBitST read back False" StepAccepted
  else do
    c0 <- countBitsST bs; _ <- setBitST bs b; c1 <- countBitsST bs; t <- testBitST bs b
    pure $ chkStep (c0 == c1 && not t) "OOB setBitST altered bitset" (StepRefused ())
execBitStep _ bs _ (BClear b) _ _ =
  if b < bsCap then do
    _ <- clearBitST bs b
    pure $ chkStep (not !(testBitST bs b)) "clearBitST left bit True" StepAccepted
  else do
    c0 <- countBitsST bs; _ <- clearBitST bs b; c1 <- countBitsST bs
    pure $ chkStep (c0 == c1) "OOB clearBitST altered bitset" (StepRefused ())
execBitStep _ bs mdl (BTest b) _ _ = do
  got <- testBitST bs b
  pure $ if b < bsCap then chkStep (got == elem b mdl) "testBitST mismatch" StepAccepted
         else chkStep (not got) "OOB testBitST returned True" (StepRefused ())
execBitStep _ bs _ BClearAll _ _ = do
  _ <- clearAllST bs; emp <- isEmptyST bs; cnt <- countBitsST bs
  pure $ chkStep (emp && cnt == 0) "clearAllST mismatch" StepAccepted
execBitStep mut bs _ BCount after _ = do
  cnt0 <- countBitsST bs
  let cnt = if mut == 3 && any (\b => b >= 128 && b < 192) after then minus cnt0 1 else cnt0
  emp <- isEmptyST bs; accRef <- newSTRef (the (SnocList Nat) [<])
  _ <- forEachBitST bs (\b => modifySTRef accRef (:< b)); seen <- readSTRef accRef
  pure $ chkStep (cnt == length after && emp == null after && (seen <>> []) == after)
                 "STBitSet Count/forEach mismatch" StepAccepted
execBitStep mut bs mdl (BUnionLarge xs) after _ = do
  src <- mkBitSrc 320 xs; changed0 <- unionInPlaceChangedST bs src
  let changed = if mut == 2 && any (\b => b >= bsCap && b < 320) xs then True else changed0
  cnt <- countBitsST bs
  pure $ chkStep (changed == (after /= mdl) && cnt == length after) "unionInPlaceChangedST mismatch" StepAccepted
execBitStep _ bs _ (BIntersect xs) after _ = do
  src <- mkBitSrc 192 xs; _ <- intersectInPlaceST bs src; cnt <- countBitsST bs
  pure $ chkStep (cnt == length after) "intersectInPlaceST mismatch" StepAccepted

runBitSteps : Nat -> Steps BitCmd FuzzST.bitMachine.judge FuzzST.bitMachine.initial
           -> Either (MachineError BitKind ()) (List Nat, List (StepFeature BitKind ()))
runBitSteps mut steps = runST (\s => do bs <- newSTBitSet bsCap; runStepsM bitMachine (execBitStep mut bs) steps)

propSTBitSet : NamedProperty
propSTBitSet = named "st/bitset-machine" $ stStateful bitMachine 8 28 (runBitSteps 0)
  [ acc kBSet, ref kBSet (), acc kBClear, acc kBTest, ref kBTest (), acc kBClearAll, acc kBCount, acc kBUnion, acc kBIntersect, seq kBSet kBCount ]
  [ ("bitset-off-by-one-word64", "writes bit 63 instead of bit 64", runBitSteps 1)
  , ("bitset-leak-tailmask", "unmasked high bits >= cap report changed=True", runBitSteps 2)
  , ("bitset-ignore-word2", "popcount drops word 2 (bits 128..191)", runBitSteps 3) ]
  (MkBudget 100 80 (Just 400) (Bounded 500))

public export
stProperties : List NamedProperty
stProperties = [propSTArray, propSTVec, propSTTable, propSTBitSet]
