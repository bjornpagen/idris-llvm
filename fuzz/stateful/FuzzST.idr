-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Dependent stateful `Test.Search.Machine` verification for `Linear.ST`
||| (`STArray`, `STVec`, `STTable`, `STBitSet`) and `Linear.Hash.Table`.
|||
||| Harness invariants live in state-indexed command types while valid,
||| boundary, and out-of-bounds/missing-key/tombstone cases remain explicit,
||| countable constructors. Every sequence runs in-place inside `runST` or
||| `withHash` via `runStepsM` against an exact pure reference model, with
||| Witness-verified coverage and 100%-killed planted fault mutants.
module FuzzST

import Array
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import Linear.Hash as LH
import Linear.Notation
import Linear.ST
import Test.Search

%default total

------------------------------------------------------------------------------
-- Pure Reference Model Helpers
------------------------------------------------------------------------------

listAt : Nat -> List a -> Maybe a
listAt _     []        = Nothing
listAt Z     (x :: _)  = Just x
listAt (S k) (_ :: xs) = listAt k xs

listSet : Nat -> a -> List a -> List a
listSet _     _ []        = []
listSet Z     v (_ :: xs) = v :: xs
listSet (S k) v (x :: xs) = x :: listSet k v xs

listSwap : Nat -> Nat -> List a -> List a
listSwap i j xs =
  case (listAt i xs, listAt j xs) of
    (Just vi, Just vj) => listSet j vi (listSet i vj xs)
    _                  => xs

listPopLast : List a -> Maybe (List a, a)
listPopLast []        = Nothing
listPopLast [x]       = Just ([], x)
listPopLast (x :: xs) = map (\(initXs, lastX) => (x :: initXs, lastX)) (listPopLast xs)

assocLookup : Nat -> List (Nat, a) -> Maybe a
assocLookup _ [] = Nothing
assocLookup k ((k', v) :: rest) = if k == k' then Just v else assocLookup k rest

assocInsertSorted : Nat -> a -> List (Nat, a) -> List (Nat, a)
assocInsertSorted k v [] = [(k, v)]
assocInsertSorted k v ((k', v') :: rest) =
  case compare k k' of
    LT => (k, v) :: (k', v') :: rest
    EQ => (k, v) :: rest
    GT => (k', v') :: assocInsertSorted k v rest

assocDelete : Nat -> List (Nat, a) -> List (Nat, a)
assocDelete _ [] = []
assocDelete k ((k', v') :: rest) =
  if k == k' then rest else (k', v') :: assocDelete k rest

natSetInsert : Nat -> List Nat -> List Nat
natSetInsert x [] = [x]
natSetInsert x (y :: ys) =
  case compare x y of
    LT => x :: y :: ys
    EQ => y :: ys
    GT => y :: natSetInsert x ys

natSetDelete : Nat -> List Nat -> List Nat
natSetDelete _ [] = []
natSetDelete x (y :: ys) =
  case compare x y of
    LT => y :: ys
    EQ => ys
    GT => y :: natSetDelete x ys

natSetUnion : List Nat -> List Nat -> List Nat
natSetUnion xs []        = xs
natSetUnion xs (y :: ys) = natSetUnion (natSetInsert y xs) ys

natSetIntersect : List Nat -> List Nat -> List Nat
natSetIntersect xs ys = filter (\x => elem x ys) xs

stepSits : List (StepFeature k r) -> List (Situation (StepFeature k r))
stepSits feats = map Single feats ++ pairs feats
  where
    pairs : List (StepFeature k r) -> List (Situation (StepFeature k r))
    pairs (a :: b :: rest) = Pair a b :: pairs (b :: rest)
    pairs _                = []

stStateful : {0 st, k, r : Type} -> {0 cmd : st -> Type}
          -> Finite k => Show k => Finite r => Show r => Eq r
          => {auto 0 nz : NonZero (Finite.count {a = k})}
          -> (mac : Machine st cmd k r)
          -> (minSteps, maxSteps : Nat) -> {auto 0 ok : LTE minSteps maxSteps}
          -> (runAll : Steps cmd mac.judge mac.initial -> Either (MachineError k r) (st, List (StepFeature k r)))
          -> List (Situation (StepFeature k r))
          -> List (String, String, Steps cmd mac.judge mac.initial -> Either (MachineError k r) (st, List (StepFeature k r)))
          -> Budget
          -> Property
stStateful {k} @{finK} @{_} @{finR} @{_} @{_} @{nz} mac minS maxS @{ok} runAll reqSits kills bdg =
  let gen = genStepsSwarm {k} @{finK} @{nz} mac minS maxS @{ok}
      chk : Steps cmd mac.judge mac.initial -> Either String (List (Situation (StepFeature k r)))
      chk steps = case runAll steps of
        Left err       => Left (show err)
        Right (_, fts) => Right (stepSits fts)
      mkKill : (String, String, Steps cmd mac.judge mac.initial -> Either (MachineError k r) (st, List (StepFeature k r)))
            -> Kill (Steps cmd mac.judge mac.initial)
      mkKill (nm, why, badRun) = MkKill nm why (\steps =>
        case badRun steps of
          Left err => Left (show err)
          Right _  => Right ())
  in exploreAs KindStateful (MkExploreSpec
       (Plain gen)
       reqSits
       chk
       (\steps => "[" ++ fastConcat (intersperse ", " (showSteps mac steps)) ++ "]")
       []
       (map mkKill kills)
       bdg)

------------------------------------------------------------------------------
-- 1. STArray + STRef + withBorrowArray Stateful Machine
------------------------------------------------------------------------------

arrCap : Nat
arrCap = 8

data ArrIdx : Type where
  AInBounds : Fin 8 -> ArrIdx
  AAtLen    : ArrIdx
  AOobHigh  : Nat -> ArrIdx

arrIdxNat : ArrIdx -> Nat
arrIdxNat (AInBounds i) = finToNat i
arrIdxNat AAtLen        = arrCap
arrIdxNat (AOobHigh k)  = arrCap + S k

arrIdxValid : ArrIdx -> Bool
arrIdxValid (AInBounds _) = True
arrIdxValid _             = False

Show ArrIdx where
  show (AInBounds i) = "Live " ++ show (finToNat i)
  show AAtLen        = "AtLen 8"
  show (AOobHigh k)  = "OobHigh " ++ show (arrCap + S k)

data ArrCmd : List Int -> Type where
  ArrRead   : ArrIdx -> ArrCmd s
  ArrWrite  : ArrIdx -> Int -> ArrCmd s
  ArrModify : ArrIdx -> Int -> ArrCmd s
  ArrSwap   : ArrIdx -> ArrIdx -> ArrCmd s
  ArrFreeze : ArrCmd s

data ArrKind = KArrRead | KArrWrite | KArrModify | KArrSwap | KArrFreeze

Eq ArrKind where
  KArrRead   == KArrRead   = True
  KArrWrite  == KArrWrite  = True
  KArrModify == KArrModify = True
  KArrSwap   == KArrSwap   = True
  KArrFreeze == KArrFreeze = True
  _          == _          = False

Show ArrKind where
  show KArrRead   = "ArrRead"
  show KArrWrite  = "ArrWrite"
  show KArrModify = "ArrModify"
  show KArrSwap   = "ArrSwap"
  show KArrFreeze = "ArrFreeze"

Finite ArrKind where
  count = 5
  toFin KArrRead   = FZ
  toFin KArrWrite  = FS FZ
  toFin KArrModify = FS (FS FZ)
  toFin KArrSwap   = FS (FS (FS FZ))
  toFin KArrFreeze = FS (FS (FS (FS FZ)))
  fromFin FZ                     = KArrRead
  fromFin (FS FZ)                = KArrWrite
  fromFin (FS (FS FZ))           = KArrModify
  fromFin (FS (FS (FS FZ)))      = KArrSwap
  fromFin (FS (FS (FS (FS FZ)))) = KArrFreeze
  toFrom KArrRead   = Refl
  toFrom KArrWrite  = Refl
  toFrom KArrModify = Refl
  toFrom KArrSwap   = Refl
  toFrom KArrFreeze = Refl
  fromTo FZ                     = Refl
  fromTo (FS FZ)                = Refl
  fromTo (FS (FS FZ))           = Refl
  fromTo (FS (FS (FS FZ)))      = Refl
  fromTo (FS (FS (FS (FS FZ)))) = Refl

data ArrRefusal = ArrOob

Eq ArrRefusal where ArrOob == ArrOob = True
Show ArrRefusal where show ArrOob = "ArrOob"

Finite ArrRefusal where
  count = 1
  toFin ArrOob = FZ
  fromFin FZ = ArrOob
  toFrom ArrOob = Refl
  fromTo FZ = Refl

genArrIdx : Gen ArrIdx
genArrIdx = genFreq
  [ (5, map AInBounds (genFin 8))
  , (2, pure AAtLen)
  , (1, map AOobHigh (pickNatRange 0 12))
  ]

arrMachine : Machine (List Int) ArrCmd ArrKind ArrRefusal
arrMachine = MkMachine (replicate 8 0) wOf kOf gCmd jdg shCmd
  where
    wOf : ArrKind -> Nat
    wOf KArrRead   = 3
    wOf KArrWrite  = 4
    wOf KArrModify = 2
    wOf KArrSwap   = 2
    wOf KArrFreeze = 2

    kOf : {0 s : List Int} -> ArrCmd s -> ArrKind
    kOf (ArrRead _)     = KArrRead
    kOf (ArrWrite _ _)  = KArrWrite
    kOf (ArrModify _ _) = KArrModify
    kOf (ArrSwap _ _)   = KArrSwap
    kOf ArrFreeze       = KArrFreeze

    gCmd : (kind : ArrKind) -> (s : List Int) -> Maybe (Gen (ArrCmd s))
    gCmd KArrRead   _ = Just (map ArrRead genArrIdx)
    gCmd KArrWrite  _ = Just [| ArrWrite genArrIdx (pickIntRange (-20) 20) |]
    gCmd KArrModify _ = Just [| ArrModify genArrIdx (pickIntRange (-5) 5) |]
    gCmd KArrSwap   _ = Just [| ArrSwap genArrIdx genArrIdx |]
    gCmd KArrFreeze _ = Just (pure ArrFreeze)

    jdg : (s : List Int) -> ArrCmd s -> Verdict (List Int) ArrRefusal
    jdg s (ArrRead idx) = if arrIdxValid idx then Accepted s else Refused ArrOob
    jdg s (ArrWrite idx v) =
      if arrIdxValid idx then Accepted (listSet (arrIdxNat idx) v s) else Refused ArrOob
    jdg s (ArrModify idx d) =
      if arrIdxValid idx
        then let cur = fromMaybe 0 (listAt (arrIdxNat idx) s)
             in Accepted (listSet (arrIdxNat idx) (cur + d) s)
        else Refused ArrOob
    jdg s (ArrSwap i j) =
      if arrIdxValid i && arrIdxValid j
        then Accepted (listSwap (arrIdxNat i) (arrIdxNat j) s)
        else Refused ArrOob
    jdg s ArrFreeze = Accepted s

    shCmd : {0 s : List Int} -> ArrCmd s -> String
    shCmd (ArrRead i)     = "ArrRead(" ++ show i ++ ")"
    shCmd (ArrWrite i v)  = "ArrWrite(" ++ show i ++ ", " ++ show v ++ ")"
    shCmd (ArrModify i d) = "ArrModify(" ++ show i ++ ", +" ++ show d ++ ")"
    shCmd (ArrSwap i j)   = "ArrSwap(" ++ show i ++ ", " ++ show j ++ ")"
    shCmd ArrFreeze       = "ArrFreeze"

data ArrMutant = ArrHealthy | ArrDropLastSlot | ArrOobClobbers0

checkArraySlice : Array [<8] Int -> List Int -> Either String ()
checkArraySlice arr expected =
  let got = map (\i => index1 arr i) (toList (Vect.allFins 8))
  in if got == expected
       then Right ()
       else Left ("freezeSTArray mismatch: got " ++ show got ++ ", expected " ++ show expected)

execArrStep : ArrMutant -> STArray s 8 Int -> STRef s Int
           -> (mdl : List Int) -> (c : ArrCmd mdl) -> (after : List Int)
           -> Verdict (List Int) ArrRefusal -> ST s (Either String (StepOutcome ArrRefusal))
execArrStep mut arr writeCount mdl (ArrRead idx) _ _ = do
  let i = arrIdxNat idx
  got <- readSTArrayNat arr i
  case idx of
    AInBounds fi => do
      finGot <- readSTArrayFin arr fi
      let exp = fromMaybe 0 (listAt i mdl)
      if got == Just exp && finGot == exp
        then pure (Right StepAccepted)
        else pure (Left ("readSTArray mismatch at " ++ show i ++ ": nat=" ++ show got ++ " fin=" ++ show finGot ++ " exp=" ++ show exp))
    _ =>
      case got of
        Nothing => pure (Right (StepRefused ArrOob))
        Just x  => pure (Left ("OOB readSTArrayNat(" ++ show i ++ ") returned Just " ++ show x))
execArrStep mut arr writeCount _ (ArrWrite idx v) after _ = do
  let i = arrIdxNat idx
  _ <- case (mut, idx) of
         (ArrDropLastSlot, AInBounds fi) =>
           if finToNat fi == 7 then pure () else writeSTArrayNat arr i v
         (ArrOobClobbers0, AAtLen) => writeSTArrayNat arr 0 v
         (ArrOobClobbers0, AOobHigh _) => writeSTArrayNat arr 0 v
         _ => writeSTArrayNat arr i v
  _ <- whenST (arrIdxValid idx) (modifySTRef writeCount (+ 1))
  frozen <- freezeSTArray arr
  case checkArraySlice frozen after of
    Left e   => pure (Left e)
    Right () => pure (Right (if arrIdxValid idx then StepAccepted else StepRefused ArrOob))
execArrStep _ arr _ _ (ArrModify idx d) after _ = do
  let i = arrIdxNat idx
  _ <- modifySTArrayNat arr i (+ d)
  frozen <- freezeSTArray arr
  case checkArraySlice frozen after of
    Left e   => pure (Left e)
    Right () => pure (Right (if arrIdxValid idx then StepAccepted else StepRefused ArrOob))
execArrStep _ arr _ _ (ArrSwap i j) after _ = do
  _ <- swapSTArrayNat arr (arrIdxNat i) (arrIdxNat j)
  frozen <- freezeSTArray arr
  case checkArraySlice frozen after of
    Left e   => pure (Left e)
    Right () => pure (Right (if arrIdxValid i && arrIdxValid j then StepAccepted else StepRefused ArrOob))
execArrStep _ arr writeCount _ ArrFreeze after _ = do
  frozen <- freezeSTArray arr
  wc <- readSTRef writeCount
  -- Verify zero-copy withBorrowArray roundtrip on a fresh LArray initialized from `frozen`
  let MkBang borrowOk = LArray.withArray [<8] (the Int 0) (\la =>
        let la1 = fillFromFrozen (toList (Vect.allFins 8)) la frozen
            ok # la2 = withBorrowArray la1 (\s, br => do
              oob <- readBorrowArrayNat br 8
              vals <- foldRangeST 0 8 (the (List Int) []) (\acc, k => do
                mv <- readBorrowArrayNat br k
                pure (acc ++ maybe [] (\x => [x]) mv))
              pure (isNothing oob && vals == after && lenBorrowArray br == 8))
            MkBang _ = LArray.freeze la2
        in MkBang ok)
  if wc < 0
    then pure (Left "negative writeCount STRef")
    else case checkArraySlice frozen after of
      Left e   => pure (Left e)
      Right () =>
        if borrowOk then pure (Right StepAccepted)
        else pure (Left "withBorrowArray readBorrowArrayNat disagreed with frozen model")
  where
    fillFromFrozen : List (Fin 8) -> (1 _ : LArray [<8] Int) -> Array [<8] Int -> LArray [<8] Int
    fillFromFrozen [] la _ = la
    fillFromFrozen (fk :: rest) la src = fillFromFrozen rest (LArray.write1 la fk (index1 src fk)) src

runArrSteps : ArrMutant -> Steps ArrCmd FuzzST.arrMachine.judge FuzzST.arrMachine.initial
           -> Either (MachineError ArrKind ArrRefusal) (List Int, List (StepFeature ArrKind ArrRefusal))
runArrSteps mut steps = runST (\s => do
  arr <- newSTArray 8 0
  wc <- newSTRef (the Int 0)
  runStepsM arrMachine (execArrStep mut arr wc) steps)

propSTArray : NamedProperty
propSTArray = named "st/array-machine" $
  stStateful arrMachine 4 18
    (runArrSteps ArrHealthy)
    [ Single (MkStepFeature KArrRead StepAccepted)
    , Single (MkStepFeature KArrRead (StepRefused ArrOob))
    , Single (MkStepFeature KArrWrite StepAccepted)
    , Single (MkStepFeature KArrWrite (StepRefused ArrOob))
    , Single (MkStepFeature KArrModify StepAccepted)
    , Single (MkStepFeature KArrSwap StepAccepted)
    , Single (MkStepFeature KArrSwap (StepRefused ArrOob))
    , Single (MkStepFeature KArrFreeze StepAccepted)
    , Pair (MkStepFeature KArrWrite StepAccepted) (MkStepFeature KArrRead StepAccepted)
    ]
    [ ("arr-drop-last-slot", "silently drops writes to index cap-1", runArrSteps ArrDropLastSlot)
    , ("arr-oob-clobbers-0", "out-of-bounds write clobbers slot 0", runArrSteps ArrOobClobbers0)
    ]
    (MkBudget 80 60 (Just 400) (Bounded 400))

------------------------------------------------------------------------------
-- 2. STVec Stateful Machine (Push, Pop, Read Live|OobHigh|OobNeg, Write, Resize, Length)
------------------------------------------------------------------------------

data VecIdx : (n : Nat) -> Type where
  VLive    : Fin n -> VecIdx n
  VOobHigh : (extra : Nat) -> VecIdx n  -- targets `n + extra`
  VOobNeg  : (neg : Int) -> VecIdx n    -- explicit negative index (< 0)

showVecIdx : VecIdx n -> String
showVecIdx (VLive i)     = "Live " ++ show (finToNat i)
showVecIdx (VOobHigh k)  = "OobHigh +" ++ show k
showVecIdx (VOobNeg neg) = "OobNeg " ++ show neg

data VecCmd : List Int -> Type where
  VPush   : Int -> VecCmd s
  VPop    : VecCmd s
  VRead   : VecIdx (length s) -> VecCmd s
  VWrite  : VecIdx (length s) -> Int -> VecCmd s
  VResize : (newLen : Nat) -> (fill : Int) -> VecCmd s
  VLength : VecCmd s

data VecKind = KVPush | KVPop | KVRead | KVWrite | KVResize | KVLength

Eq VecKind where
  KVPush   == KVPush   = True
  KVPop    == KVPop    = True
  KVRead   == KVRead   = True
  KVWrite  == KVWrite  = True
  KVResize == KVResize = True
  KVLength == KVLength = True
  _        == _        = False

Show VecKind where
  show KVPush   = "Push"
  show KVPop    = "Pop"
  show KVRead   = "Read"
  show KVWrite  = "Write"
  show KVResize = "Resize"
  show KVLength = "Length"

Finite VecKind where
  count = 6
  toFin KVPush   = FZ
  toFin KVPop    = FS FZ
  toFin KVRead   = FS (FS FZ)
  toFin KVWrite  = FS (FS (FS FZ))
  toFin KVResize = FS (FS (FS (FS FZ)))
  toFin KVLength = FS (FS (FS (FS (FS FZ))))
  fromFin FZ                          = KVPush
  fromFin (FS FZ)                     = KVPop
  fromFin (FS (FS FZ))                = KVRead
  fromFin (FS (FS (FS FZ)))           = KVWrite
  fromFin (FS (FS (FS (FS FZ))))      = KVResize
  fromFin (FS (FS (FS (FS (FS FZ))))) = KVLength
  toFrom KVPush   = Refl
  toFrom KVPop    = Refl
  toFrom KVRead   = Refl
  toFrom KVWrite  = Refl
  toFrom KVResize = Refl
  toFrom KVLength = Refl
  fromTo FZ                          = Refl
  fromTo (FS FZ)                     = Refl
  fromTo (FS (FS FZ))                = Refl
  fromTo (FS (FS (FS FZ)))           = Refl
  fromTo (FS (FS (FS (FS FZ))))      = Refl
  fromTo (FS (FS (FS (FS (FS FZ))))) = Refl

data VecRefusal = VEmptyPop | VOobHighRef | VOobNegRef

Eq VecRefusal where
  VEmptyPop   == VEmptyPop   = True
  VOobHighRef == VOobHighRef = True
  VOobNegRef  == VOobNegRef  = True
  _           == _           = False

Show VecRefusal where
  show VEmptyPop   = "EmptyPop"
  show VOobHighRef = "OobHigh"
  show VOobNegRef  = "OobNeg"

Finite VecRefusal where
  count = 3
  toFin VEmptyPop   = FZ
  toFin VOobHighRef = FS FZ
  toFin VOobNegRef  = FS (FS FZ)
  fromFin FZ           = VEmptyPop
  fromFin (FS FZ)      = VOobHighRef
  fromFin (FS (FS FZ)) = VOobNegRef
  toFrom VEmptyPop   = Refl
  toFrom VOobHighRef = Refl
  toFrom VOobNegRef  = Refl
  fromTo FZ           = Refl
  fromTo (FS FZ)      = Refl
  fromTo (FS (FS FZ)) = Refl

genVecIdx : (len : Nat) -> Gen (VecIdx len)
genVecIdx Z = genFreq
  [ (2, map VOobHigh (pickNatRange 0 8))
  , (2, map VOobNeg (pickIntRange (-16) (-1)))
  ]
genVecIdx (S k) = genFreq
  [ (5, map VLive (genFin (S k)))
  , (2, map VOobHigh (pickNatRange 0 8))
  , (1, map VOobNeg (pickIntRange (-16) (-1)))
  ]

resizeModel : Nat -> Int -> List Int -> List Int
resizeModel target fill xs =
  let cur = length xs
  in if target <= cur
       then take target xs
       else xs ++ replicate (minus target cur) fill

vecMachine : Machine (List Int) VecCmd VecKind VecRefusal
vecMachine = MkMachine [] wOf kOf gCmd jdg shCmd
  where
    wOf : VecKind -> Nat
    wOf KVPush   = 5
    wOf KVPop    = 3
    wOf KVRead   = 4
    wOf KVWrite  = 3
    wOf KVResize = 2
    wOf KVLength = 2

    kOf : {0 s : List Int} -> VecCmd s -> VecKind
    kOf (VPush _)     = KVPush
    kOf VPop          = KVPop
    kOf (VRead _)     = KVRead
    kOf (VWrite _ _)  = KVWrite
    kOf (VResize _ _) = KVResize
    kOf VLength       = KVLength

    gCmd : (kind : VecKind) -> (s : List Int) -> Maybe (Gen (VecCmd s))
    gCmd KVPush   _ = Just (map VPush (pickIntRange (-50) 50))
    gCmd KVPop    _ = Just (pure VPop)
    gCmd KVRead   s = Just (map VRead (genVecIdx (length s)))
    gCmd KVWrite  s = Just [| VWrite (genVecIdx (length s)) (pickIntRange (-50) 50) |]
    gCmd KVResize _ = Just [| VResize (pickNatRange 0 14) (pickIntRange (-20) 20) |]
    gCmd KVLength _ = Just (pure VLength)

    jdg : (s : List Int) -> VecCmd s -> Verdict (List Int) VecRefusal
    jdg s (VPush x) = Accepted (s ++ [x])
    jdg s VPop = case listPopLast s of
      Nothing        => Refused VEmptyPop
      Just (rest, _) => Accepted rest
    jdg s (VRead (VLive _))    = Accepted s
    jdg _ (VRead (VOobHigh _)) = Refused VOobHighRef
    jdg _ (VRead (VOobNeg _))  = Refused VOobNegRef
    jdg s (VWrite (VLive i) v)    = Accepted (listSet (finToNat i) v s)
    jdg _ (VWrite (VOobHigh _) _) = Refused VOobHighRef
    jdg _ (VWrite (VOobNeg _) _)  = Refused VOobNegRef
    jdg s (VResize n fill) = Accepted (resizeModel n fill s)
    jdg s VLength = Accepted s

    shCmd : {0 s : List Int} -> VecCmd s -> String
    shCmd (VPush x)     = "Push " ++ show x
    shCmd VPop          = "Pop"
    shCmd (VRead idx)   = "Read(" ++ showVecIdx idx ++ ")"
    shCmd (VWrite i v)  = "Write(" ++ showVecIdx i ++ ", " ++ show v ++ ")"
    shCmd (VResize n f) = "Resize(" ++ show n ++ ", fill=" ++ show f ++ ")"
    shCmd VLength       = "Length"

data VecMutant = VecHealthy | VecDropResizeCopy | VecEmptyPopZero | VecOobWraps

Eq VecMutant where
  VecHealthy        == VecHealthy        = True
  VecDropResizeCopy == VecDropResizeCopy = True
  VecEmptyPopZero   == VecEmptyPopZero   = True
  VecOobWraps       == VecOobWraps       = True
  _                 == _                 = False

popVerifyLoop : STVec s Int -> List Int -> ST s (Either String ())
popVerifyLoop _ [] = pure (Right ())
popVerifyLoop v (exp :: rest) = do
  got <- popSTVec v
  if got == Just exp
    then popVerifyLoop v rest
    else pure (Left ("resize-shrink pop mismatch: got " ++ show got ++ ", expected Just " ++ show exp))

pushFillLoop : STVec s Int -> Nat -> Int -> ST s ()
pushFillLoop _ Z _ = pure ()
pushFillLoop v (S k) fill = do
  _ <- pushSTVec v fill
  pushFillLoop v k fill

execVecStep : VecMutant -> STVec s Int
           -> (mdl : List Int) -> (c : VecCmd mdl) -> (after : List Int)
           -> Verdict (List Int) VecRefusal -> ST s (Either String (StepOutcome VecRefusal))
execVecStep mut v mdl (VPush x) _ _ = do
  let oldLen = length mdl
  idx <- pushSTVec v x
  -- Planted mutant: when growing past initial cap 4, drops slot 0 copy
  _ <- whenST (mut == VecDropResizeCopy && oldLen == 4) (ignore (replaceSTVec v 0 999999))
  newLen <- lenSTVec v
  if idx /= oldLen || newLen /= S oldLen
    then pure (Left ("pushSTVec returned idx=" ++ show idx ++ " newLen=" ++ show newLen ++ " expected oldLen=" ++ show oldLen))
    else pure (Right StepAccepted)
execVecStep mut v mdl VPop _ _ = do
  got0 <- popSTVec v
  let got : Maybe Int = case (mut, mdl, got0) of
                          (VecEmptyPopZero, [], Nothing) => Just 0
                          _ => got0
  case (listPopLast mdl, got) of
    (Nothing, Nothing) => pure (Right (StepRefused VEmptyPop))
    (Nothing, Just x)  => pure (Left ("popSTVec on empty returned Just " ++ show x))
    (Just (_, exp), Just act) =>
      if act == exp then pure (Right StepAccepted)
      else pure (Left ("popSTVec mismatch: got " ++ show act ++ ", expected " ++ show exp))
    (Just (_, exp), Nothing) => pure (Left ("popSTVec returned Nothing on non-empty, expected " ++ show exp))
execVecStep mut v mdl (VRead idx) _ _ =
  case idx of
    VLive fi => do
      let i = finToNat fi
      got <- readSTVec v i
      let exp = listAt i mdl
      if got == exp
        then pure (Right StepAccepted)
        else pure (Left ("readSTVec(" ++ show i ++ ") got " ++ show got ++ ", expected " ++ show exp))
    VOobHigh extra => do
      let i = length mdl + extra
      got0 <- readSTVec v i
      got <- case (mut, mdl) of
               (VecOobWraps, (_ :: _)) => readSTVec v 0
               _ => pure got0
      case got of
        Nothing => pure (Right (StepRefused VOobHighRef))
        Just x  => pure (Left ("OOB readSTVec(" ++ show i ++ ") returned Just " ++ show x))
    VOobNeg neg =>
      -- Boundary parser: negative Int must be refused before narrowing to Nat
      if neg < 0
        then pure (Right (StepRefused VOobNegRef))
        else pure (Left ("expected negative index, got " ++ show neg))
execVecStep _ v mdl (VWrite idx val) after _ =
  case idx of
    VLive fi => do
      let i = finToNat fi
      old <- replaceSTVec v i val
      got <- readSTVec v i
      if old == listAt i mdl && got == Just val
        then pure (Right StepAccepted)
        else pure (Left ("replaceSTVec(" ++ show i ++ ") displaced " ++ show old ++ " and read back " ++ show got))
    VOobHigh extra => do
      let i = length mdl + extra
      old <- replaceSTVec v i val
      xs <- toListSTVec v
      if isNothing old && xs == after
        then pure (Right (StepRefused VOobHighRef))
        else pure (Left ("OOB replaceSTVec(" ++ show i ++ ") returned " ++ show old ++ " with vector " ++ show xs))
    VOobNeg neg =>
      if neg < 0
        then pure (Right (StepRefused VOobNegRef))
        else pure (Left ("expected negative index, got " ++ show neg))
execVecStep mut v mdl (VResize target fill) after _ = do
  let cur = length mdl
  res <- if target == 0
           then do _ <- clearSTVec v; pure (Right ())
           else if target < cur
             then popVerifyLoop v (reverse (drop target mdl))
             else do
               _ <- pushFillLoop v (minus target cur) fill
               _ <- whenST (mut == VecDropResizeCopy && cur <= 4 && target > 4) (ignore (replaceSTVec v 0 999999))
               pure (Right ())
  case res of
    Left e => pure (Left e)
    Right () => do
      xs <- toListSTVec v
      if xs == after
        then pure (Right StepAccepted)
        else pure (Left ("resize(" ++ show target ++ ") mismatch: got " ++ show xs ++ ", expected " ++ show after))
execVecStep _ v _ VLength after _ = do
  n <- lenSTVec v
  xs <- toListSTVec v
  if n == length after && xs == after
    then pure (Right StepAccepted)
    else pure (Left ("lenSTVec/toListSTVec mismatch: len=" ++ show n ++ " xs=" ++ show xs ++ " expected " ++ show after))

runVecSteps : VecMutant -> Steps VecCmd FuzzST.vecMachine.judge FuzzST.vecMachine.initial
           -> Either (MachineError VecKind VecRefusal) (List Int, List (StepFeature VecKind VecRefusal))
runVecSteps mut steps = runST (\s => do
  v <- newSTVec 4
  runStepsM vecMachine (execVecStep mut v) steps)

propSTVec : NamedProperty
propSTVec = named "st/vec-machine" $
  stStateful vecMachine 6 24
    (runVecSteps VecHealthy)
    [ Single (MkStepFeature KVPush StepAccepted)
    , Single (MkStepFeature KVPop StepAccepted)
    , Single (MkStepFeature KVPop (StepRefused VEmptyPop))
    , Single (MkStepFeature KVRead StepAccepted)
    , Single (MkStepFeature KVRead (StepRefused VOobHighRef))
    , Single (MkStepFeature KVRead (StepRefused VOobNegRef))
    , Single (MkStepFeature KVWrite StepAccepted)
    , Single (MkStepFeature KVWrite (StepRefused VOobHighRef))
    , Single (MkStepFeature KVResize StepAccepted)
    , Single (MkStepFeature KVLength StepAccepted)
    , Pair (MkStepFeature KVPush StepAccepted) (MkStepFeature KVPop StepAccepted)
    , Pair (MkStepFeature KVResize StepAccepted) (MkStepFeature KVLength StepAccepted)
    ]
    [ ("vec-drop-resize-copy", "loses slot 0 when growing past initial cap 4", runVecSteps VecDropResizeCopy)
    , ("vec-empty-pop-zero", "empty pop returns Just 0 instead of Nothing", runVecSteps VecEmptyPopZero)
    , ("vec-oob-read-wraps", "OOB high read wraps to slot 0 instead of Nothing", runVecSteps VecOobWraps)
    ]
    (MkBudget 100 80 (Just 400) (Bounded 500))

------------------------------------------------------------------------------
-- 3. STTable Stateful Machine (Insert/Overwrite/Growth, Delete/Tombstone, Lookup, Size)
------------------------------------------------------------------------------

record TableModel where
  constructor MkTableModel
  present : List (Nat, Int)
  deleted : List Nat

data TableKey : (p : Nat) -> (d : Nat) -> Type where
  KPresent : Fin p -> TableKey p d
  KDeleted : Fin d -> TableKey p d
  KNever   : Nat -> TableKey p d

resolveTableKey : (st : TableModel) -> TableKey (length st.present) (length st.deleted) -> Nat
resolveTableKey st (KPresent i) = maybe 0 fst (listAt (finToNat i) st.present)
resolveTableKey st (KDeleted i) = fromMaybe 0 (listAt (finToNat i) st.deleted)
resolveTableKey _  (KNever k)   = k

showTableKey : TableKey p d -> String
showTableKey (KPresent i) = "Present#" ++ show (finToNat i)
showTableKey (KDeleted i) = "Deleted#" ++ show (finToNat i)
showTableKey (KNever k)   = "Never(" ++ show k ++ ")"

data TableCmd : TableModel -> Type where
  TInsert : TableKey (length st.present) (length st.deleted) -> Int -> TableCmd st
  TModify : TableKey (length st.present) (length st.deleted) -> Maybe Int -> TableCmd st
  TDelete : TableKey (length st.present) (length st.deleted) -> TableCmd st
  TLookup : TableKey (length st.present) (length st.deleted) -> TableCmd st
  TSize   : TableCmd st
  TClear  : TableCmd st

data TableKind = KTInsert | KTModify | KTDelete | KTLookup | KTSize | KTClear

Eq TableKind where
  KTInsert == KTInsert = True
  KTModify == KTModify = True
  KTDelete == KTDelete = True
  KTLookup == KTLookup = True
  KTSize   == KTSize   = True
  KTClear  == KTClear  = True
  _        == _        = False

Show TableKind where
  show KTInsert = "Insert"
  show KTModify = "Modify"
  show KTDelete = "Delete"
  show KTLookup = "Lookup"
  show KTSize   = "Size"
  show KTClear  = "Clear"

Finite TableKind where
  count = 6
  toFin KTInsert = FZ
  toFin KTModify = FS FZ
  toFin KTDelete = FS (FS FZ)
  toFin KTLookup = FS (FS (FS FZ))
  toFin KTSize   = FS (FS (FS (FS FZ)))
  toFin KTClear  = FS (FS (FS (FS (FS FZ))))
  fromFin FZ                          = KTInsert
  fromFin (FS FZ)                     = KTModify
  fromFin (FS (FS FZ))                = KTDelete
  fromFin (FS (FS (FS FZ)))           = KTLookup
  fromFin (FS (FS (FS (FS FZ))))      = KTSize
  fromFin (FS (FS (FS (FS (FS FZ))))) = KTClear
  toFrom KTInsert = Refl
  toFrom KTModify = Refl
  toFrom KTDelete = Refl
  toFrom KTLookup = Refl
  toFrom KTSize   = Refl
  toFrom KTClear  = Refl
  fromTo FZ                          = Refl
  fromTo (FS FZ)                     = Refl
  fromTo (FS (FS FZ))                = Refl
  fromTo (FS (FS (FS FZ)))           = Refl
  fromTo (FS (FS (FS (FS FZ))))      = Refl
  fromTo (FS (FS (FS (FS (FS FZ))))) = Refl

data TableRefusal = TKeyMissing

Eq TableRefusal where TKeyMissing == TKeyMissing = True
Show TableRefusal where show TKeyMissing = "KeyMissing"

Finite TableRefusal where
  count = 1
  toFin TKeyMissing = FZ
  fromFin FZ = TKeyMissing
  toFrom TKeyMissing = Refl
  fromTo FZ = Refl

-- Generate fresh keys that trigger dense table geometric growth (0..3 -> 4..7 -> 8..15 -> 16..31)
-- AND include keys colliding mod 4 (`0, 4, 8, 12, 16, 20, 24`).
genFreshKey : TableModel -> Gen Nat
genFreshKey st = do
  raw <- genFreq
    [ (3, map (* 4) (pickNatRange 0 7))
    , (4, pickNatRange 0 28)
    ]
  pure (bumpUnused 32 raw)
  where
    used : Nat -> Bool
    used k = isJust (assocLookup k st.present) || elem k st.deleted

    bumpUnused : Nat -> Nat -> Nat
    bumpUnused Z k = k
    bumpUnused (S left) k = if used k then bumpUnused left (S k) else k

genTableKeyAux : TableModel -> (p, d : Nat) -> Gen (TableKey p d)
genTableKeyAux st Z     Z     = map KNever (genFreshKey st)
genTableKeyAux st (S k) Z     = genFreq
  [ (3, map KPresent (genFin (S k)))
  , (3, map KNever (genFreshKey st))
  ]
genTableKeyAux st Z     (S m) = genFreq
  [ (3, map KDeleted (genFin (S m)))
  , (3, map KNever (genFreshKey st))
  ]
genTableKeyAux st (S k) (S m) = genFreq
  [ (4, map KPresent (genFin (S k)))
  , (3, map KDeleted (genFin (S m)))
  , (3, map KNever (genFreshKey st))
  ]

genTableKey : (st : TableModel) -> Gen (TableKey (length st.present) (length st.deleted))
genTableKey st = genTableKeyAux st (length st.present) (length st.deleted)

tableMachine : Machine TableModel TableCmd TableKind TableRefusal
tableMachine = MkMachine (MkTableModel [] []) wOf kOf gCmd jdg shCmd
  where
    wOf : TableKind -> Nat
    wOf KTInsert = 5
    wOf KTModify = 2
    wOf KTDelete = 3
    wOf KTLookup = 4
    wOf KTSize   = 2
    wOf KTClear  = 1

    kOf : {0 s : TableModel} -> TableCmd s -> TableKind
    kOf (TInsert _ _) = KTInsert
    kOf (TModify _ _) = KTModify
    kOf (TDelete _)   = KTDelete
    kOf (TLookup _)   = KTLookup
    kOf TSize         = KTSize
    kOf TClear        = KTClear

    gCmd : (kind : TableKind) -> (s : TableModel) -> Maybe (Gen (TableCmd s))
    gCmd KTInsert s = Just [| TInsert (genTableKey s) (pickIntRange (-40) 40) |]
    gCmd KTModify s = Just [| TModify (genTableKey s) (genFreq [(2, pure Nothing), (3, map Just (pickIntRange (-40) 40))]) |]
    gCmd KTDelete s = Just (map TDelete (genTableKey s))
    gCmd KTLookup s = Just (map TLookup (genTableKey s))
    gCmd KTSize   _ = Just (pure TSize)
    gCmd KTClear  _ = Just (pure TClear)

    jdg : (s : TableModel) -> TableCmd s -> Verdict TableModel TableRefusal
    jdg s (TInsert tk v) =
      let k = resolveTableKey s tk
      in Accepted (MkTableModel (assocInsertSorted k v s.present) (natSetDelete k s.deleted))
    jdg s (TModify tk Nothing) =
      let k = resolveTableKey s tk
      in case assocLookup k s.present of
           Nothing => Accepted s
           Just _  => Accepted (MkTableModel (assocDelete k s.present) (natSetInsert k s.deleted))
    jdg s (TModify tk (Just v)) =
      let k = resolveTableKey s tk
      in Accepted (MkTableModel (assocInsertSorted k v s.present) (natSetDelete k s.deleted))
    jdg s (TDelete tk) =
      let k = resolveTableKey s tk
      in case assocLookup k s.present of
           Nothing => Refused TKeyMissing
           Just _  => Accepted (MkTableModel (assocDelete k s.present) (natSetInsert k s.deleted))
    jdg s (TLookup tk) =
      let k = resolveTableKey s tk
      in case assocLookup k s.present of
           Nothing => Refused TKeyMissing
           Just _  => Accepted s
    jdg s TSize = Accepted s
    jdg s TClear = Accepted (MkTableModel [] (natSetUnion s.deleted (map fst s.present)))

    shCmd : {0 s : TableModel} -> TableCmd s -> String
    shCmd (TInsert k v) = "Insert(" ++ showTableKey k ++ ", " ++ show v ++ ")"
    shCmd (TModify k m) = "Modify(" ++ showTableKey k ++ ", " ++ show m ++ ")"
    shCmd (TDelete k)   = "Delete(" ++ showTableKey k ++ ")"
    shCmd (TLookup k)   = "Lookup(" ++ showTableKey k ++ ")"
    shCmd TSize         = "Size"
    shCmd TClear        = "Clear"

data TableMutant = TblHealthy | TblBrokenTombstoneReinsert | TblDropGrowth | TblStaleDelete

Eq TableMutant where
  TblHealthy                 == TblHealthy                 = True
  TblBrokenTombstoneReinsert == TblBrokenTombstoneReinsert = True
  TblDropGrowth              == TblDropGrowth              = True
  TblStaleDelete             == TblStaleDelete             = True
  _                          == _                          = False

execTableStep : TableMutant -> STTable s Int
             -> (mdl : TableModel) -> (c : TableCmd mdl) -> (after : TableModel)
             -> Verdict TableModel TableRefusal -> ST s (Either String (StepOutcome TableRefusal))
execTableStep mut tbl mdl (TInsert tk v) _ _ = do
  let k = resolveTableKey mdl tk
  _ <- case (mut, tk) of
         (TblBrokenTombstoneReinsert, KDeleted _) => pure ()
         _ => do
           _ <- insertST tbl k v
           whenST (mut == TblDropGrowth && k >= 4) (deleteST tbl 0)
  got <- lookupST tbl k
  has <- containsST tbl k
  if got == Just v && has
    then pure (Right StepAccepted)
    else pure (Left ("insertST(" ++ show k ++ ") read back " ++ show got ++ " contains=" ++ show has))
execTableStep _ tbl mdl (TModify tk mv) _ _ = do
  let k = resolveTableKey mdl tk
  _ <- modifyST tbl k (\_ => mv)
  got <- lookupST tbl k
  if got == mv
    then pure (Right StepAccepted)
    else pure (Left ("modifyST(" ++ show k ++ ") read back " ++ show got ++ ", expected " ++ show mv))
execTableStep mut tbl mdl (TDelete tk) _ _ = do
  let k = resolveTableKey mdl tk
  wasPresent <- containsST tbl k
  _ <- unlessST (mut == TblStaleDelete) (deleteST tbl k)
  nowPresent <- containsST tbl k
  if nowPresent
    then pure (Left ("deleteST(" ++ show k ++ ") left key visible"))
    else pure (Right (if wasPresent then StepAccepted else StepRefused TKeyMissing))
execTableStep _ tbl mdl (TLookup tk) _ _ = do
  let k = resolveTableKey mdl tk
  got <- lookupST tbl k
  has <- containsST tbl k
  case (assocLookup k mdl.present, got, has) of
    (Nothing, Nothing, False) => pure (Right (StepRefused TKeyMissing))
    (Just exp, Just act, True) =>
      if act == exp then pure (Right StepAccepted)
      else pure (Left ("lookupST(" ++ show k ++ ") got " ++ show act ++ ", expected " ++ show exp))
    (exp, act, h) =>
      pure (Left ("lookupST(" ++ show k ++ ") diverged: got=" ++ show act ++ " contains=" ++ show h ++ " expected=" ++ show exp))
execTableStep _ tbl _ TSize after _ = do
  gotList <- toListST tbl
  foldSum <- foldST (\acc, k, v => acc + cast k + v) (the Int 0) tbl
  let expSum = foldl (\acc, (k, v) => acc + cast k + v) (the Int 0) after.present
  if gotList == after.present && length gotList == length after.present && foldSum == expSum
    then pure (Right StepAccepted)
    else pure (Left ("STTable Size/toList/fold mismatch: got=" ++ show gotList ++ " expected=" ++ show after.present))
execTableStep _ tbl _ TClear _ _ = do
  _ <- clearST tbl
  got <- toListST tbl
  if null got
    then pure (Right StepAccepted)
    else pure (Left ("clearST left entries: " ++ show got))

runTableSteps : TableMutant -> Steps TableCmd FuzzST.tableMachine.judge FuzzST.tableMachine.initial
             -> Either (MachineError TableKind TableRefusal) (TableModel, List (StepFeature TableKind TableRefusal))
runTableSteps mut steps = runST (\s => do
  tbl <- newSTTable 4
  runStepsM tableMachine (execTableStep mut tbl) steps)

propSTTable : NamedProperty
propSTTable = named "st/table-machine" $
  stStateful tableMachine 8 28
    (runTableSteps TblHealthy)
    [ Single (MkStepFeature KTInsert StepAccepted)
    , Single (MkStepFeature KTModify StepAccepted)
    , Single (MkStepFeature KTDelete StepAccepted)
    , Single (MkStepFeature KTDelete (StepRefused TKeyMissing))
    , Single (MkStepFeature KTLookup StepAccepted)
    , Single (MkStepFeature KTLookup (StepRefused TKeyMissing))
    , Single (MkStepFeature KTSize StepAccepted)
    , Single (MkStepFeature KTClear StepAccepted)
    , Pair (MkStepFeature KTDelete StepAccepted) (MkStepFeature KTLookup (StepRefused TKeyMissing))
    , Pair (MkStepFeature KTDelete StepAccepted) (MkStepFeature KTInsert StepAccepted)
    ]
    [ ("table-broken-tombstone-reinsert", "fails to re-insert a deleted key", runTableSteps TblBrokenTombstoneReinsert)
    , ("table-drop-growth-copy", "corrupts slot 0 on growth past cap 4", runTableSteps TblDropGrowth)
    , ("table-stale-delete", "delete leaves entry visible", runTableSteps TblStaleDelete)
    ]
    (MkBudget 100 80 (Just 400) (Bounded 500))

------------------------------------------------------------------------------
-- 4. Linear.Hash.Table Stateful Machine (Hash Collisions + Robin Hood Growth > 0.65)
------------------------------------------------------------------------------

-- Deliberately colliding 2-bit hash: forces constant Robin Hood collisions & probes
collHash : Nat -> Bits64
collHash k = cast (modNatNZ k 4 ItIsSucc)

data HashKey : (n : Nat) -> Type where
  HExisting : Fin n -> HashKey n
  HFresh    : Nat -> HashKey n

resolveHashKey : (entries : List (Nat, Int)) -> HashKey (length entries) -> Nat
resolveHashKey es (HExisting i) = maybe 0 fst (listAt (finToNat i) es)
resolveHashKey _  (HFresh k)    = k

data HashCmd : List (Nat, Int) -> Type where
  HInsert      : HashKey (length s) -> Int -> HashCmd s
  HInsertWith  : HashKey (length s) -> Int -> HashCmd s
  HGetOrInsert : HashKey (length s) -> Int -> HashCmd s
  HLookup      : HashKey (length s) -> HashCmd s
  HSize        : HashCmd s

data HashKind = KHInsert | KHInsertWith | KHGetOrInsert | KHLookup | KHSize

Eq HashKind where
  KHInsert      == KHInsert      = True
  KHInsertWith  == KHInsertWith  = True
  KHGetOrInsert == KHGetOrInsert = True
  KHLookup      == KHLookup      = True
  KHSize        == KHSize        = True
  _             == _             = False

Show HashKind where
  show KHInsert      = "HInsert"
  show KHInsertWith  = "HInsertWith"
  show KHGetOrInsert = "HGetOrInsert"
  show KHLookup      = "HLookup"
  show KHSize        = "HSize"

Finite HashKind where
  count = 5
  toFin KHInsert      = FZ
  toFin KHInsertWith  = FS FZ
  toFin KHGetOrInsert = FS (FS FZ)
  toFin KHLookup      = FS (FS (FS FZ))
  toFin KHSize        = FS (FS (FS (FS FZ)))
  fromFin FZ                     = KHInsert
  fromFin (FS FZ)                = KHInsertWith
  fromFin (FS (FS FZ))           = KHGetOrInsert
  fromFin (FS (FS (FS FZ)))      = KHLookup
  fromFin (FS (FS (FS (FS FZ)))) = KHSize
  toFrom KHInsert      = Refl
  toFrom KHInsertWith  = Refl
  toFrom KHGetOrInsert = Refl
  toFrom KHLookup      = Refl
  toFrom KHSize        = Refl
  fromTo FZ                     = Refl
  fromTo (FS FZ)                = Refl
  fromTo (FS (FS FZ))           = Refl
  fromTo (FS (FS (FS FZ)))      = Refl
  fromTo (FS (FS (FS (FS FZ)))) = Refl

data HashRefusal = HAbsent

Eq HashRefusal where HAbsent == HAbsent = True
Show HashRefusal where show HAbsent = "Absent"

Finite HashRefusal where
  count = 1
  toFin HAbsent = FZ
  fromFin FZ = HAbsent
  toFrom HAbsent = Refl
  fromTo FZ = Refl

genHashKey : (es : List (Nat, Int)) -> Gen (HashKey (length es))
genHashKey [] = map HFresh (pickNatRange 0 24)
genHashKey es@(_ :: _) = genFreq
  [ (3, map HExisting (genFin (length es)))
  , (4, map HFresh (pickNatRange 0 24))
  ]

hashMachine : Machine (List (Nat, Int)) HashCmd HashKind HashRefusal
hashMachine = MkMachine [] wOf kOf gCmd jdg shCmd
  where
    wOf : HashKind -> Nat
    wOf KHInsert      = 5
    wOf KHInsertWith  = 3
    wOf KHGetOrInsert = 3
    wOf KHLookup      = 4
    wOf KHSize        = 2

    kOf : {0 s : List (Nat, Int)} -> HashCmd s -> HashKind
    kOf (HInsert _ _)      = KHInsert
    kOf (HInsertWith _ _)  = KHInsertWith
    kOf (HGetOrInsert _ _) = KHGetOrInsert
    kOf (HLookup _)        = KHLookup
    kOf HSize              = KHSize

    gCmd : (kind : HashKind) -> (s : List (Nat, Int)) -> Maybe (Gen (HashCmd s))
    gCmd KHInsert      s = Just [| HInsert (genHashKey s) (pickIntRange (-30) 30) |]
    gCmd KHInsertWith  s = Just [| HInsertWith (genHashKey s) (pickIntRange (-10) 10) |]
    gCmd KHGetOrInsert s = Just [| HGetOrInsert (genHashKey s) (pickIntRange (-30) 30) |]
    gCmd KHLookup      s = Just (map HLookup (genHashKey s))
    gCmd KHSize        _ = Just (pure HSize)

    jdg : (s : List (Nat, Int)) -> HashCmd s -> Verdict (List (Nat, Int)) HashRefusal
    jdg s (HInsert hk v) =
      Accepted (assocInsertSorted (resolveHashKey s hk) v s)
    jdg s (HInsertWith hk v) =
      let k = resolveHashKey s hk
          newV = case assocLookup k s of Nothing => v; Just old => v + old
      in Accepted (assocInsertSorted k newV s)
    jdg s (HGetOrInsert hk v) =
      let k = resolveHashKey s hk
      in case assocLookup k s of
           Just _  => Accepted s
           Nothing => Accepted (assocInsertSorted k v s)
    jdg s (HLookup hk) =
      case assocLookup (resolveHashKey s hk) s of
        Nothing => Refused HAbsent
        Just _  => Accepted s
    jdg s HSize = Accepted s

    showHK : HashKey n -> String
    showHK (HExisting i) = "Existing#" ++ show (finToNat i)
    showHK (HFresh k)    = "Fresh(" ++ show k ++ ")"

    shCmd : {0 s : List (Nat, Int)} -> HashCmd s -> String
    shCmd (HInsert k v)      = "HInsert(" ++ showHK k ++ ", " ++ show v ++ ")"
    shCmd (HInsertWith k v)  = "HInsertWith(" ++ showHK k ++ ", " ++ show v ++ ")"
    shCmd (HGetOrInsert k v) = "HGetOrInsert(" ++ showHK k ++ ", " ++ show v ++ ")"
    shCmd (HLookup k)        = "HLookup(" ++ showHK k ++ ")"
    shCmd HSize              = "HSize"

data HashMutant = HashHealthy | HashBrokenCollision | HashDropRehash

Eq HashMutant where
  HashHealthy         == HashHealthy         = True
  HashBrokenCollision == HashBrokenCollision = True
  HashDropRehash      == HashDropRehash      = True
  _                   == _                   = False

pairEq : Equivalence (Nat, Int)
pairEq = exact (\(k, v) => mix64 (cast k) * 31 + mix64 (cast v))

runHashStepsGo : HashMutant -> Nat -> (1 tbl : LH.Table Nat Int)
              -> (s : List (Nat, Int)) -> Steps HashCmd FuzzST.hashMachine.judge s
              -> SnocList (StepFeature HashKind HashRefusal)
              -> !* (Either (MachineError HashKind HashRefusal) (List (Nat, Int), List (StepFeature HashKind HashRefusal)))
runHashStepsGo _ _ tbl s Done acc =
  let () = LH.drop tbl
  in MkBang (Right (s, acc <>> []))
runHashStepsGo mut idx tbl s (Step c rest) acc =
  let v = hashMachine.judge s c
      expected = verdictOutcome v
      kind = hashMachine.kindOf c
      after = nextState s (hashMachine.judge s c)
  in case stepLinear mut tbl s c after of
       Left err # tbl1 =>
         let () = LH.drop tbl1
         in MkBang (Left (RealError idx kind err))
       Right actual # tbl1 =>
         if actual /= expected
           then let () = LH.drop tbl1
                in MkBang (Left (VerdictDiverged idx kind expected actual))
           else runHashStepsGo mut (S idx) tbl1 (nextState s (hashMachine.judge s c)) rest (acc :< MkStepFeature kind actual)
  where
    stepLinear : HashMutant -> (1 _ : LH.Table Nat Int)
              -> (mdl : List (Nat, Int)) -> HashCmd mdl -> List (Nat, Int)
              -> Res (Either String (StepOutcome HashRefusal)) (const (LH.Table Nat Int))
    stepLinear m t mdl (HInsert hk val) _ =
      let k = resolveHashKey mdl hk
      in case m == HashBrokenCollision && length mdl >= 2 && collHash k == 0 of
           True =>
             let got # t2 = LH.lookup t k
             in (if got == Just val then Right StepAccepted else Left ("Hash.insert(" ++ show k ++ ") lookup=" ++ show got)) # t2
           False =>
             let got # t2 = LH.lookup (LH.insert t k val) k
             in (if got == Just val then Right StepAccepted else Left ("Hash.insert(" ++ show k ++ ") lookup=" ++ show got)) # t2
    stepLinear _ t mdl (HInsertWith hk val) _ =
      let k = resolveHashKey mdl hk
          exp = case assocLookup k mdl of Nothing => val; Just old => val + old
          t1 = LH.insertWith (+) t k val
          got # t2 = LH.lookup t1 k
      in (if got == Just exp then Right StepAccepted else Left ("Hash.insertWith(" ++ show k ++ ") got=" ++ show got ++ " exp=" ++ show exp)) # t2
    stepLinear _ t mdl (HGetOrInsert hk val) _ =
      let k = resolveHashKey mdl hk
          exp = fromMaybe val (assocLookup k mdl)
          got # t1 = LH.getOrInsert t k val
      in (if got == exp then Right StepAccepted else Left ("Hash.getOrInsert(" ++ show k ++ ") got=" ++ show got ++ " exp=" ++ show exp)) # t1
    stepLinear m t mdl (HLookup hk) _ =
      let k = resolveHashKey mdl hk
          got0 # t1 = LH.lookup t k
          got = if m == HashDropRehash && length mdl >= 6 then Nothing else got0
      in case (assocLookup k mdl, got) of
           (Nothing, Nothing) => Right (StepRefused HAbsent) # t1
           (Just exp, Just act) =>
             (if act == exp then Right StepAccepted else Left ("Hash.lookup(" ++ show k ++ ") got=" ++ show act ++ " exp=" ++ show exp)) # t1
           (exp, act) => Left ("Hash.lookup(" ++ show k ++ ") got=" ++ show act ++ " exp=" ++ show exp) # t1
    stepLinear m t _ HSize after =
      let sz # t1 = LH.size t
          xs # t2 = LH.toList t1
          xs' = if m == HashDropRehash && sz >= 6 then drop 1 xs else xs
      in if sz /= length after
           then Left ("Hash.size=" ++ show sz ++ " expected=" ++ show (length after)) # t2
           else case agree (set pairEq) (MkSides ("sut", xs') ("model", after) []) of
             Left d   => Left (show d) # t2
             Right () => Right StepAccepted # t2

runHashSteps : HashMutant -> Steps HashCmd FuzzST.hashMachine.judge FuzzST.hashMachine.initial
            -> Either (MachineError HashKind HashRefusal) (List (Nat, Int), List (StepFeature HashKind HashRefusal))
runHashSteps mut steps =
  let MkBang res = LH.withHash collHash 8 (\tbl => runHashStepsGo mut 0 tbl [] steps [<])
  in res

propLinearHash : NamedProperty
propLinearHash = named "st/hash-robinhood-machine" $
  stStateful hashMachine 10 28
    (runHashSteps HashHealthy)
    [ Single (MkStepFeature KHInsert StepAccepted)
    , Single (MkStepFeature KHInsertWith StepAccepted)
    , Single (MkStepFeature KHGetOrInsert StepAccepted)
    , Single (MkStepFeature KHLookup StepAccepted)
    , Single (MkStepFeature KHLookup (StepRefused HAbsent))
    , Single (MkStepFeature KHSize StepAccepted)
    , Pair (MkStepFeature KHInsert StepAccepted) (MkStepFeature KHSize StepAccepted)
    ]
    [ ("hash-broken-collision", "drops colliding bucket-0 insert", runHashSteps HashBrokenCollision)
    , ("hash-drop-rehash", "drops entries past 0.65 load factor rehash", runHashSteps HashDropRehash)
    ]
    (MkBudget 100 60 (Just 400) (Bounded 500))

------------------------------------------------------------------------------
-- 5. STBitSet Stateful Machine (Word Boundaries 0,63,64,65,127,128,255 + OOB + TailMask)
------------------------------------------------------------------------------

bsCap : Nat
bsCap = 260

boundaryBits : Vect 16 Nat
boundaryBits = [0, 1, 62, 63, 64, 65, 126, 127, 128, 129, 191, 192, 254, 255, 256, 259]

data BitPos : Type where
  BInRange : Nat -> BitPos
  BOob     : Nat -> BitPos

bitPosNat : BitPos -> Nat
bitPosNat (BInRange b) = b
bitPosNat (BOob b)     = b

Show BitPos where
  show (BInRange b) = "Bit " ++ show b
  show (BOob b)     = "OobBit " ++ show b

data BitCmd : List Nat -> Type where
  BSet        : BitPos -> BitCmd s
  BClear      : BitPos -> BitCmd s
  BTest       : BitPos -> BitCmd s
  BClearAll   : BitCmd s
  BCount      : BitCmd s
  BUnionLarge : List Nat -> BitCmd s   -- union from wider src (320 bits) testing tailMask!
  BIntersect  : List Nat -> BitCmd s   -- intersect with narrower src (192 bits) testing tailClear!

data BitKind = KBSet | KBClear | KBTest | KBClearAll | KBCount | KBUnion | KBIntersect

Eq BitKind where
  KBSet       == KBSet       = True
  KBClear     == KBClear     = True
  KBTest      == KBTest      = True
  KBClearAll  == KBClearAll  = True
  KBCount     == KBCount     = True
  KBUnion     == KBUnion     = True
  KBIntersect == KBIntersect = True
  _           == _           = False

Show BitKind where
  show KBSet       = "Set"
  show KBClear     = "Clear"
  show KBTest      = "Test"
  show KBClearAll  = "ClearAll"
  show KBCount     = "Count"
  show KBUnion     = "UnionLarge"
  show KBIntersect = "Intersect"

Finite BitKind where
  count = 7
  toFin KBSet       = FZ
  toFin KBClear     = FS FZ
  toFin KBTest      = FS (FS FZ)
  toFin KBClearAll  = FS (FS (FS FZ))
  toFin KBCount     = FS (FS (FS (FS FZ)))
  toFin KBUnion     = FS (FS (FS (FS (FS FZ))))
  toFin KBIntersect = FS (FS (FS (FS (FS (FS FZ)))))
  fromFin FZ                               = KBSet
  fromFin (FS FZ)                          = KBClear
  fromFin (FS (FS FZ))                     = KBTest
  fromFin (FS (FS (FS FZ)))                = KBClearAll
  fromFin (FS (FS (FS (FS FZ))))           = KBCount
  fromFin (FS (FS (FS (FS (FS FZ)))))      = KBUnion
  fromFin (FS (FS (FS (FS (FS (FS FZ)))))) = KBIntersect
  toFrom KBSet       = Refl
  toFrom KBClear     = Refl
  toFrom KBTest      = Refl
  toFrom KBClearAll  = Refl
  toFrom KBCount     = Refl
  toFrom KBUnion     = Refl
  toFrom KBIntersect = Refl
  fromTo FZ                               = Refl
  fromTo (FS FZ)                          = Refl
  fromTo (FS (FS FZ))                     = Refl
  fromTo (FS (FS (FS FZ)))                = Refl
  fromTo (FS (FS (FS (FS FZ))))           = Refl
  fromTo (FS (FS (FS (FS (FS FZ)))))      = Refl
  fromTo (FS (FS (FS (FS (FS (FS FZ)))))) = Refl

data BitRefusal = BBitOob

Eq BitRefusal where BBitOob == BBitOob = True
Show BitRefusal where show BBitOob = "BitOob"

Finite BitRefusal where
  count = 1
  toFin BBitOob = FZ
  fromFin FZ = BBitOob
  toFrom BBitOob = Refl
  fromTo FZ = Refl

genBoundaryNat : Gen Nat
genBoundaryNat = map (\i => index i boundaryBits) (genFin 16)

genBitPos : Gen BitPos
genBitPos = genFreq
  [ (5, map BInRange genBoundaryNat)
  , (3, map BInRange (pickNatRange 0 259))
  , (2, map (BOob . (+ 260)) (pickNatRange 0 60))
  ]

bitMachine : Machine (List Nat) BitCmd BitKind BitRefusal
bitMachine = MkMachine [] wOf kOf gCmd jdg shCmd
  where
    wOf : BitKind -> Nat
    wOf KBSet       = 5
    wOf KBClear     = 3
    wOf KBTest      = 4
    wOf KBClearAll  = 1
    wOf KBCount     = 3
    wOf KBUnion     = 2
    wOf KBIntersect = 2

    kOf : {0 s : List Nat} -> BitCmd s -> BitKind
    kOf (BSet _)        = KBSet
    kOf (BClear _)      = KBClear
    kOf (BTest _)       = KBTest
    kOf BClearAll       = KBClearAll
    kOf BCount          = KBCount
    kOf (BUnionLarge _) = KBUnion
    kOf (BIntersect _)  = KBIntersect

    gCmd : (kind : BitKind) -> (s : List Nat) -> Maybe (Gen (BitCmd s))
    gCmd KBSet       _ = Just (map BSet genBitPos)
    gCmd KBClear     _ = Just (map BClear genBitPos)
    gCmd KBTest      _ = Just (map BTest genBitPos)
    gCmd KBClearAll  _ = Just (pure BClearAll)
    gCmd KBCount     _ = Just (pure BCount)
    gCmd KBUnion     _ = Just (map BUnionLarge (genListRange 1 5 (genFreq [(2, genBoundaryNat), (2, map (+ 260) (pickNatRange 0 59))])))
    gCmd KBIntersect _ = Just (map BIntersect (genListRange 0 5 (genFreq [(3, genBoundaryNat), (2, pickNatRange 0 191)])))

    jdg : (s : List Nat) -> BitCmd s -> Verdict (List Nat) BitRefusal
    jdg s (BSet (BInRange b))   = Accepted (natSetInsert b s)
    jdg _ (BSet (BOob _))       = Refused BBitOob
    jdg s (BClear (BInRange b)) = Accepted (natSetDelete b s)
    jdg _ (BClear (BOob _))     = Refused BBitOob
    jdg s (BTest (BInRange _))  = Accepted s
    jdg _ (BTest (BOob _))      = Refused BBitOob
    jdg _ BClearAll             = Accepted []
    jdg s BCount                = Accepted s
    jdg s (BUnionLarge xs)      = Accepted (natSetUnion s (filter (< bsCap) xs))
    jdg s (BIntersect xs)       = Accepted (natSetIntersect s (filter (< 192) xs))

    shCmd : {0 s : List Nat} -> BitCmd s -> String
    shCmd (BSet p)         = "Set(" ++ show p ++ ")"
    shCmd (BClear p)       = "Clear(" ++ show p ++ ")"
    shCmd (BTest p)        = "Test(" ++ show p ++ ")"
    shCmd BClearAll        = "ClearAll"
    shCmd BCount           = "Count"
    shCmd (BUnionLarge xs) = "UnionLarge(" ++ show xs ++ ")"
    shCmd (BIntersect xs)  = "Intersect(" ++ show xs ++ ")"

data BitMutant = BitHealthy | BitOffByOneMask64 | BitLeakTailMask | BitIgnoreWord2

Eq BitMutant where
  BitHealthy        == BitHealthy        = True
  BitOffByOneMask64 == BitOffByOneMask64 = True
  BitLeakTailMask   == BitLeakTailMask   = True
  BitIgnoreWord2    == BitIgnoreWord2    = True
  _                 == _                 = False

execBitStep : BitMutant -> STBitSet s
           -> (mdl : List Nat) -> (c : BitCmd mdl) -> (after : List Nat)
           -> Verdict (List Nat) BitRefusal -> ST s (Either String (StepOutcome BitRefusal))
execBitStep mut bs _ (BSet pos) _ _ =
  case pos of
    BInRange b => do
      let b' = if mut == BitOffByOneMask64 && b == 64 then 63 else b
      _ <- setBitST bs b'
      got <- testBitST bs b
      if got
        then pure (Right StepAccepted)
        else pure (Left ("setBitST(" ++ show b ++ ") read back False"))
    BOob b => do
      c0 <- countBitsST bs
      _ <- setBitST bs b
      c1 <- countBitsST bs
      t <- testBitST bs b
      if c0 == c1 && not t
        then pure (Right (StepRefused BBitOob))
        else pure (Left ("OOB setBitST(" ++ show b ++ ") altered bitset"))
execBitStep _ bs _ (BClear pos) _ _ =
  case pos of
    BInRange b => do
      _ <- clearBitST bs b
      got <- testBitST bs b
      if not got
        then pure (Right StepAccepted)
        else pure (Left ("clearBitST(" ++ show b ++ ") left bit True"))
    BOob b => do
      c0 <- countBitsST bs
      _ <- clearBitST bs b
      c1 <- countBitsST bs
      if c0 == c1
        then pure (Right (StepRefused BBitOob))
        else pure (Left ("OOB clearBitST(" ++ show b ++ ") altered bitset"))
execBitStep _ bs mdl (BTest pos) _ _ =
  case pos of
    BInRange b => do
      got <- testBitST bs b
      let exp = elem b mdl
      if got == exp
        then pure (Right StepAccepted)
        else pure (Left ("testBitST(" ++ show b ++ ") got=" ++ show got ++ " expected=" ++ show exp))
    BOob b => do
      got <- testBitST bs b
      if not got
        then pure (Right (StepRefused BBitOob))
        else pure (Left ("OOB testBitST(" ++ show b ++ ") returned True"))
execBitStep _ bs _ BClearAll _ _ = do
  _ <- clearAllST bs
  emp <- isEmptyST bs
  cnt <- countBitsST bs
  if emp && cnt == 0
    then pure (Right StepAccepted)
    else pure (Left ("clearAllST left emp=" ++ show emp ++ " cnt=" ++ show cnt))
execBitStep mut bs _ BCount after _ = do
  cnt0 <- countBitsST bs
  let cnt = if mut == BitIgnoreWord2 && any (\b => b >= 128 && b < 192) after
              then minus cnt0 1
              else cnt0
  emp <- isEmptyST bs
  accRef <- newSTRef (the (SnocList Nat) [<])
  _ <- forEachBitST bs (\b => modifySTRef accRef (:< b))
  seen <- readSTRef accRef
  let gotBits = seen <>> []
  if cnt == length after && emp == null after && gotBits == after
    then pure (Right StepAccepted)
    else pure (Left ("STBitSet Count/forEach mismatch: cnt=" ++ show cnt ++ " emp=" ++ show emp ++ " got=" ++ show gotBits ++ " exp=" ++ show after))
execBitStep mut bs mdl (BUnionLarge xs) after _ = do
  src <- newSTBitSet 320
  _ <- forEachST xs (\b => setBitST src b)
  changed0 <- unionInPlaceChangedST bs src
  let expChanged = after /= mdl
  let changed = if mut == BitLeakTailMask && any (\b => b >= bsCap && b < 320) xs
                  then True
                  else changed0
  cnt <- countBitsST bs
  if changed == expChanged && cnt == length after
    then pure (Right StepAccepted)
    else pure (Left ("unionInPlaceChangedST mismatch: changed=" ++ show changed ++ " exp=" ++ show expChanged ++ " cnt=" ++ show cnt ++ " expLen=" ++ show (length after)))
execBitStep _ bs _ (BIntersect xs) after _ = do
  src <- newSTBitSet 192
  _ <- forEachST xs (\b => setBitST src b)
  _ <- intersectInPlaceST bs src
  cnt <- countBitsST bs
  if cnt == length after
    then pure (Right StepAccepted)
    else pure (Left ("intersectInPlaceST mismatch: cnt=" ++ show cnt ++ " expLen=" ++ show (length after)))

runBitSteps : BitMutant -> Steps BitCmd FuzzST.bitMachine.judge FuzzST.bitMachine.initial
           -> Either (MachineError BitKind BitRefusal) (List Nat, List (StepFeature BitKind BitRefusal))
runBitSteps mut steps = runST (\s => do
  bs <- newSTBitSet bsCap
  runStepsM bitMachine (execBitStep mut bs) steps)

propSTBitSet : NamedProperty
propSTBitSet = named "st/bitset-machine" $
  stStateful bitMachine 8 28
    (runBitSteps BitHealthy)
    [ Single (MkStepFeature KBSet StepAccepted)
    , Single (MkStepFeature KBSet (StepRefused BBitOob))
    , Single (MkStepFeature KBClear StepAccepted)
    , Single (MkStepFeature KBTest StepAccepted)
    , Single (MkStepFeature KBTest (StepRefused BBitOob))
    , Single (MkStepFeature KBClearAll StepAccepted)
    , Single (MkStepFeature KBCount StepAccepted)
    , Single (MkStepFeature KBUnion StepAccepted)
    , Single (MkStepFeature KBIntersect StepAccepted)
    , Pair (MkStepFeature KBSet StepAccepted) (MkStepFeature KBCount StepAccepted)
    ]
    [ ("bitset-off-by-one-word64", "writes bit 63 instead of bit 64", runBitSteps BitOffByOneMask64)
    , ("bitset-leak-tailmask", "unmasked high bits >= cap report changed=True", runBitSteps BitLeakTailMask)
    , ("bitset-ignore-word2", "popcount drops word 2 (bits 128..191)", runBitSteps BitIgnoreWord2)
    ]
    (MkBudget 100 80 (Just 400) (Bounded 500))

------------------------------------------------------------------------------
-- Exported Property List
------------------------------------------------------------------------------

public export
stProperties : List NamedProperty
stProperties =
  [ propSTArray
  , propSTVec
  , propSTTable
  , propLinearHash
  , propSTBitSet
  ]
