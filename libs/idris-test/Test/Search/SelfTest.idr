-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| End-to-end self-verification suite for `idris-test` exercising every module:
||| Tape tokens & shortlex, Swarm gates, Shrink minimization (List/Vect/Sorted/Steps),
||| Features Good-Turing & 95% bound & WitnessTable, Oracle set/ULP/Kill,
||| SockPuppet dependent Machine UAF detection + minimal shrink + token replay,
||| Deterministic Interleave lost-update race (SleepSets & PCT), and Golden CLI.
module Test.Search.SelfTest

import Data.Bits
import Data.Either
import Data.Fin
import Data.List
import Data.List1
import Data.Nat
import Data.String
import Data.Vect
import System
import Test.Search
import Test.Search.Golden

------------------------------------------------------------------------------
-- Assertion Helpers
------------------------------------------------------------------------------

check : String -> Bool -> IO Bool
check name True  = do putStrLn ("  [PASS] " ++ name); pure True
check name False = do putStrLn ("  [FAIL] " ++ name); pure False

checkEq : (Eq a, Show a) => String -> a -> a -> IO Bool
checkEq name got expected =
  if got == expected
    then do putStrLn ("  [PASS] " ++ name); pure True
    else do
      putStrLn ("  [FAIL] " ++ name ++ "\n    got:      " ++ show got ++ "\n    expected: " ++ show expected)
      pure False

------------------------------------------------------------------------------
-- 1. Tape Token Roundtrip & Shortlex Transitivity
------------------------------------------------------------------------------

testTape : IO Bool
testTape = do
  putStrLn "1. Tape tokens & shortlex"
  let samples : List (List Bits64)
      samples = [[], [0], [1], [0, 35, 36, 1295], [0xFFFFFFFFFFFFFFFF, 0, 42], [7, 8, 9, 10, 11]]
      roundtripOk = all (\xs => decodeToken (encodeValues xs) == Just xs) samples
      badDecodeOk = isNothing (decodeToken (MkReplayToken "12.!@#"))
      -- Check shortlex transitivity over 60 generated tapes
      genList = genListRange 0 5 (pickRange (mkRange 0 10))
      tapes = map (\i => snd (generateWith genList (caseSeed (floorSeed "tape-shortlex") i))) [0..59]
      transOk = all (\a => all (\b => all (\c =>
                  not (shortlex a b == LT && shortlex b c == LT) || shortlex a c == LT)
                  (take 12 tapes)) (take 12 tapes)) (take 12 tapes)
      reflOk = all (\a => shortlex a a == EQ) tapes
  r1 <- check "encodeToken/decodeToken exact roundtrip (incl. empty, 0, max Bits64)" (roundtripOk && badDecodeOk)
  r2 <- check "shortlex reflexivity & transitivity on generated tapes" (reflOk && transOk)
  -- Check exact small-scope enumeration & tape mutation
  let enumGen : Gen (Bool, Nat)
      enumGen = [| MkPair genBool (pickNatRange 0 2) |]
      enumPairs = enumerate 4 100 enumGen
      enumOk = length enumPairs == 6 && map fst enumPairs == [(False, 0), (False, 1), (False, 2), (True, 0), (True, 1), (True, 2)]
      baseTape = snd (generateWith genList (caseSeed (floorSeed "mut-base") 7))
      donorTape = snd (generateWith genList (caseSeed (floorSeed "mut-donor") 11))
      mutVals = fst (mutateTape baseTape (Just donorTape) (caseSeed (floorSeed "mut-step") 0))
      mutTape = snd (generate genList (prefixList mutVals (RandomChooser (caseSeed (floorSeed "mut-tail") 0))))
      mutOk = decodeToken (encodeToken mutTape) == Just (tapeValuesList mutTape)
      exhProp = exhaust (MkExhaustSpec
        enumGen 4 100 "Bool x [0..2]"
        [Single False, Single True]
        (\(b, n) => if n <= 2 then Right [Single b] else Left "oob")
        show [] [MkKill "bad-box" "refuses (True,2)" (\(b, n) => if b && n == 2 then Left "caught" else Right ())])
      exhOk = isPassed (exhProp.run "exh-box" 1) && all isKilled (exhProp.verifyKills "exh-box")
  replay <- check "empty, ASCII and Unicode labels replay the original seeds" $
    the (List Bits64) (map (raw . floorSeed) ["", "tape-shortlex", "a🪶z"]) ==
      [15073162240914660774, 9942656083156016966, 3146727623708882056]
  r3 <- check "enumerate visits all 6 branches of Bool x [0..2] in exact order" enumOk
  r4 <- check "mutateTape + Exhaust property (with Kill verification) work end-to-end" (mutOk && exhOk)
  pure (r1 && r2 && replay && r3 && r4)

------------------------------------------------------------------------------
-- 2. Dependent Weighted Draw & Swarm 18-Gate Omission Tiers
------------------------------------------------------------------------------

data DemoFeat = FAlpha | FBeta | FGamma | FDelta

Eq DemoFeat where
  FAlpha == FAlpha = True
  FBeta  == FBeta  = True
  FGamma == FGamma = True
  FDelta == FDelta = True
  _      == _      = False

Show DemoFeat where
  show FAlpha = "alpha"
  show FBeta  = "beta"
  show FGamma = "gamma"
  show FDelta = "delta"

Finite DemoFeat where
  count = 4
  toFin FAlpha = FZ
  toFin FBeta  = FS FZ
  toFin FGamma = FS (FS FZ)
  toFin FDelta = FS (FS (FS FZ))
  fromFin FZ                = FAlpha
  fromFin (FS FZ)           = FBeta
  fromFin (FS (FS FZ))      = FGamma
  fromFin (FS (FS (FS FZ))) = FDelta
  toFrom FAlpha = Refl
  toFrom FBeta  = Refl
  toFrom FGamma = Refl
  toFrom FDelta = Refl
  fromTo FZ                = Refl
  fromTo (FS FZ)           = Refl
  fromTo (FS (FS FZ))      = Refl
  fromTo (FS (FS (FS FZ))) = Refl

testSwarm : IO Bool
testSwarm = do
  putStrLn "2. Dependent weighted & Swarm 18-part gates"
  let wOk = weighted [3, 0, 2] FZ == FZ
            && weighted [3, 0, 2] (FS (FS FZ)) == FZ
            && weighted [3, 0, 2] (FS (FS (FS FZ))) == FS (FS FZ)
            && weighted [3, 0, 2] (FS (FS (FS (FS FZ)))) == FS (FS FZ)
      swarms = sample (genSwarm {f = DemoFeat}) (floorSeed "swarm-active") 200
      allNonEmpty = all hasActiveFeature swarms
      offCount : Omission -> Nat
      offCount o = length (filter (== Off) (sample (drawGate o) (floorSeed ("gate-" ++ show o)) 360))
      off56 = offCount FiveSixths
      off12 = offCount Half
      off16 = offCount OneSixth
      -- Expected off counts out of 360: ~300, ~180, ~60; strictly ordered
      tiersOk = off56 > 240 && off12 > 120 && off12 < 240 && off16 < 110 && off56 > off12 && off12 > off16
      -- Floor fallback when all chosen options are Off
      onlyDelta : Swarm DemoFeat
      onlyDelta = MkSwarm [Off, Off, Off, Always]
      floorRes = generateWith (swarmChoice onlyDelta [FAlpha, FBeta]) (caseSeed (floorSeed "floor") 0)
      floorOk = fst floorRes == FAlpha && (snd floorRes).len == 0
  r1 <- check "dependent weighted skips 0-weight arm and maps exact boundaries" wOk
  r2 <- check "genSwarm always activates >= 1 feature across 200 seeds" allNonEmpty
  r3 <- check ("18-part gate tiers match omission rates (off/360: " ++ show off56 ++ ", " ++ show off12 ++ ", " ++ show off16 ++ ")") tiersOk
  r4 <- check "swarmChoice falls back to floor head with 0 decisions when all Off" floorOk
  pure (r1 && r2 && r3 && r4)

------------------------------------------------------------------------------
-- 3. Deterministic Shortlex Shrinking (List, Vect, Sorted)
------------------------------------------------------------------------------

testShrink : IO Bool
testShrink = do
  putStrLn "3. Deterministic shortlex shrinking (List, Vect, Sorted)"
  -- 3a. List shrink: fails when length >= 2 && sum >= 10 -> minimal [0, 10]
  let listGen = genListRange 0 10 (pickNatRange 0 50)
      listCheck : List Nat -> Maybe String
      listCheck xs = if length xs >= 2 && sum xs >= 10 then Just "sum>=10" else Nothing
      -- Seeded failing case
      listFail = head' (mapMaybe (\i =>
                   let pair = generateWith listGen (caseSeed (floorSeed "shrink-list") i)
                   in map (\e => MkFailing (snd pair) (fst pair, e)) (listCheck (fst pair))) [0..100])
  r1 <- case listFail of
    Nothing => check "found failing List case" False
    Just fc =>
      let s1 = shrinkTape listGen fc listCheck Complete
          s2 = shrinkTape listGen fc listCheck Complete
          minList = fst s1.best.failure
          detOk = encodeToken s1.best.tape == encodeToken s2.best.tape && s1.candidates == s2.candidates
      in do
        a <- checkEq "List shrinks to minimal [0, 10] under Complete (well-founded)" minList [0, 10]
        b <- check "shrinkTape is 100% deterministic across reruns" detOk
        pure (a && b)

  -- 3b. Constructive Sorted Vect shrink: fails when head >= 3 && last >= 12 -> minimal [3, 3, 3, 12]
  let sortedGen = genSorted 4 0 40
      sortedCheck : (xs : Vect 4 Nat ** Sorted xs) -> Maybe String
      sortedCheck (xs ** _) = if head xs >= 3 && last xs >= 12 then Just "bounds" else Nothing
      sortedFail = head' (mapMaybe (\i =>
                     let pair = generateWith sortedGen (caseSeed (floorSeed "shrink-sorted") i)
                     in map (\e => MkFailing (snd pair) (fst pair, e)) (sortedCheck (fst pair))) [0..200])
  r2 <- case sortedFail of
    Nothing => check "found failing Sorted Vect case" False
    Just fc =>
      let s = shrinkTape sortedGen fc sortedCheck (Bounded 500)
          (minVec ** _) = fst s.best.failure
      in checkEq "Sorted Vect 4 shrinks to [3, 3, 3, 12] preserving Sorted proof" (toList minVec) [3, 3, 3, 12]
  pure (r1 && r2)

------------------------------------------------------------------------------
-- 4. Features: Good-Turing, 95% Telescoping Bound, Witness Coverage & WitnessTable
------------------------------------------------------------------------------

testFeatures : IO Bool
testFeatures = do
  putStrLn "4. Features: Good-Turing, 95% bound, Witness-only coverage, WitnessTable"
  let b183 = riskBoundOf 0 183
      b182 = riskBoundOf 0 182
      exact2_10 = 1.0 - pow (0.05 / 12.0) 0.1
      got2_10 = riskBoundOf 2 10
      boundFormulaOk = b183 <= 0.02 && b182 > 0.02 && casesToTarget 0 0 == 183
                       && riskBoundOf 0 0 == 1.0 && abs (got2_10 - exact2_10) < 1.0e-12
      indTally : Tally Independent DemoFeat
      indTally = addCases
        [ [Single FAlpha]
        , [Single FBeta]
        , [Single FGamma]
        , [Single FGamma]
        , [Single FGamma, Single FAlpha] -- FAlpha now count 2, FBeta count 1, FGamma count 3 => f1=1, f2=1, n=5
        ] emptyTally
      res = residualOf indTally
      gtOk = case res.risk of
        Estimated est bnd => abs (est - 0.2) < 1.0e-12 && res.singletons == 1 && res.doubletons == 1
                             && res.unseen == Just 0.5 && abs (bnd - riskBoundOf 3 2) < 1.0e-12
        _ => False

      -- Witness-only coverage check: unreachable FDelta must fail deterministically across seeds
      badCovProp = explore (MkExploreSpec
        (Plain (pickNatRange 0 3))
        [Single FAlpha, Single FDelta]
        (\n => Right (if n == 0 then [Single FAlpha] else [Single FBeta]))
        show [] [] (MkBudget 20 10 (Just 20) (Bounded 50)))
      vSeed1 = badCovProp.run "cov-unreach" 1
      vSeed9 = badCovProp.run "cov-unreach" 99999
      unreachFails = case (vSeed1, vSeed9) of
        (PropFailed (UnreachedSituations ["delta"]), PropFailed (UnreachedSituations ["delta"])) => True
        _ => False

      goodCovProp = explore (MkExploreSpec
        (Plain (pickNatRange 0 3))
        [Single FAlpha, Single FBeta]
        (\n => Right (if n == 0 then [Single FAlpha] else [Single FBeta]))
        show [] [] (MkBudget 20 10 (Just 20) (Bounded 50)))
      reachPasses = isPassed (goodCovProp.run "cov-reach" 42)

      -- WitnessTable finds shortest-printing witness per required situation
      wtRes = findWitnesses {f = DemoFeat} "wt-demo" 200
                (pickNatRange 0 99) show [Single FAlpha, Single FBeta]
                (\n => Right (if n < 10 then [Single FAlpha] else [Single FBeta]))
      wtOk = case wtRes of
        Right tbl =>
          case (witnessFor tbl (Single FAlpha), witnessFor tbl (Single FBeta)) of
            (Just a, Just b) => a < 10 && b >= 10 && length (show a) == 1 && length (show b) == 2
            _ => False
        Left _ => False

  r1 <- check "95% telescoping bound & casesToTarget match exact hand-verified formulas" boundFormulaOk
  r2 <- check "Good-Turing f1/n, Chao1 unseen, and independent tally counts exact" gtOk
  r3 <- check "Witness-only coverage fails on unreachable situation (seed-invariant) & passes when reached" (unreachFails && reachPasses)
  r4 <- check "WitnessTable discovers shortest-printing witnesses per Situation" wtOk
  pure (r1 && r2 && r3 && r4)

------------------------------------------------------------------------------
-- 5. Oracle: set, withinUlp, Sides (>= 2), and Witness-only Kill Verification
------------------------------------------------------------------------------

testOracle : IO Bool
testOracle = do
  putStrLn "5. Oracle: set (no multisets), exact IEEE-754 withinUlp, Kill verification"
  let setEq = set exactNat
      permOk = isRight (agree setEq (MkSides ("lhs", [1, 2, 3]) ("rhs", [3, 1, 2]) [("third", [2, 3, 1])]))
      dupRejected = isLeft (agree setEq (MkSides ("lhs", [1, 1, 2]) ("rhs", [1, 2]) []))
      bothDupRejected = isLeft (agree setEq (MkSides ("lhs", [1, 1]) ("rhs", [1, 1]) []))
      eps1 : Double = 2.220446049250313e-16
      eps2 : Double = 4.440892098500626e-16
      bitsOk = doubleToIEEEBits 1.0 == 0x3FF0000000000000
               && doubleToIEEEBits (-2.0) == 0xC000000000000000
               && ulpDistance (-0.0) 0.0 == Just 0
               && ulpDistance 1.0 (1.0 + eps1) == Just 1
               && ulpDistance 1.0 (1.0 + eps2) == Just 2
      ulp1Pass = isRight (agree (withinUlp 1) (MkSides ("ref", 1.0) ("cand", 1.0 + eps1) []))
      ulp2Fail = isLeft (agree (withinUlp 1) (MkSides ("ref", 1.0) ("cand", 1.0 + eps2) []))

      -- Kill check: planted mutant killed vs vacuous check survived
      realKill : Kill Nat
      realKill = MkKill "off-by-one" "wrong add" (\n => if n + 1 == n then Right () else Left "mismatch")
      vacuousKill : Kill Nat
      vacuousKill = MkKill "vacuous" "always passes" (\_ => Right ())
      killProp = explore (MkExploreSpec
        (Plain (pickNatRange 0 10))
        [Single True]
        (\_ => Right [Single True])
        show [] [realKill, vacuousKill] (MkBudget 10 0 (Just 10) (Bounded 20)))
      kRes = killProp.verifyKills "oracle-kills"
      killsOk = case kRes of
        [k1, k2] => isKilled k1 && not (isKilled k2)
        _        => False

  r1 <- check "Oracle.set accepts permutations and rejects duplicates on either side" (permOk && dupRejected && bothDupRejected)
  r2 <- check "pure IEEE-754 doubleToIEEEBits + withinUlp 1 accepts 1 ULP and rejects 2 ULP" (bitsOk && ulp1Pass && ulp2Fail)
  r3 <- check "Kill verification catches real mutant and flags vacuous check as SURVIVED" killsOk
  pure (r1 && r2 && r3)

------------------------------------------------------------------------------
-- 6. SockPuppet Dependent Machine Test (Find UAF -> Shrink -> Replay Token)
------------------------------------------------------------------------------

data SockOpt = NoDelay | Linger | MinMTU

Show SockOpt where
  show NoDelay = "NoDelay"
  show Linger  = "Linger"
  show MinMTU  = "MinMTU"

Finite SockOpt where
  count = 3
  toFin NoDelay = FZ
  toFin Linger  = FS FZ
  toFin MinMTU  = FS (FS FZ)
  fromFin FZ           = NoDelay
  fromFin (FS FZ)      = Linger
  fromFin (FS (FS FZ)) = MinMTU
  toFrom NoDelay = Refl
  toFrom Linger  = Refl
  toFrom MinMTU  = Refl
  fromTo FZ           = Refl
  fromTo (FS FZ)      = Refl
  fromTo (FS (FS FZ)) = Refl

data Desc : (opened : Nat) -> (closed : Nat) -> Type where
  Live  : Fin o -> Desc o c
  Stale : Fin c -> Desc o c
  Wild  : Int   -> Desc o c

showDesc : Desc o c -> String
showDesc (Live i)  = "Live " ++ show (finToNat i)
showDesc (Stale i) = "Stale " ++ show (finToNat i)
showDesc (Wild n)  = "Wild " ++ show n

data SockCmd : (Nat, Nat) -> Type where
  Socket     : SockCmd (o, c)
  Connect    : Desc o c -> SockCmd (o, c)
  Disconnect : Desc o c -> SockCmd (o, c)
  SetOpt     : Desc o c -> SockOpt -> SockCmd (o, c)
  Close      : Fin (S o) -> SockCmd (S o, c)

data SockKind = KSocket | KConnect | KDisconnect | KSetOpt | KClose

Show SockKind where
  show KSocket     = "Socket"
  show KConnect    = "Connect"
  show KDisconnect = "Disconnect"
  show KSetOpt     = "SetOpt"
  show KClose      = "Close"

Finite SockKind where
  count = 5
  toFin KSocket     = FZ
  toFin KConnect    = FS FZ
  toFin KDisconnect = FS (FS FZ)
  toFin KSetOpt     = FS (FS (FS FZ))
  toFin KClose      = FS (FS (FS (FS FZ)))
  fromFin FZ                     = KSocket
  fromFin (FS FZ)                = KConnect
  fromFin (FS (FS FZ))           = KDisconnect
  fromFin (FS (FS (FS FZ)))      = KSetOpt
  fromFin (FS (FS (FS (FS FZ)))) = KClose
  toFrom KSocket     = Refl
  toFrom KConnect    = Refl
  toFrom KDisconnect = Refl
  toFrom KSetOpt     = Refl
  toFrom KClose      = Refl
  fromTo FZ                     = Refl
  fromTo (FS FZ)                = Refl
  fromTo (FS (FS FZ))           = Refl
  fromTo (FS (FS (FS FZ)))      = Refl
  fromTo (FS (FS (FS (FS FZ)))) = Refl

data SockRefusal = BadFd

Eq SockRefusal where BadFd == BadFd = True

Show SockRefusal where show BadFd = "BadFd"

Finite SockRefusal where
  count = 1
  toFin BadFd = FZ
  fromFin FZ = BadFd
  toFrom BadFd = Refl
  fromTo FZ = Refl

genDesc : (o, c : Nat) -> Gen (Desc o c)
genDesc Z     Z     = map Wild (pickIntRange (-1) 99)
genDesc (S k) Z     = genFreq [(4, map Live (genFin (S k))), (1, map Wild (pickIntRange (-1) 99))]
genDesc Z     (S m) = genFreq [(2, map Stale (genFin (S m))), (1, map Wild (pickIntRange (-1) 99))]
genDesc (S k) (S m) = genFreq [(4, map Live (genFin (S k))), (1, map Stale (genFin (S m))), (1, map Wild (pickIntRange (-1) 99))]

sockMachine : Machine (Nat, Nat) SockCmd SockKind SockRefusal
sockMachine = MkMachine (0, 0) wOf kOf gCmd jdg shCmd
  where
    wOf : SockKind -> Nat
    wOf KSocket     = 2
    wOf KConnect    = 2
    wOf KDisconnect = 3
    wOf KSetOpt     = 3
    wOf KClose      = 1

    kOf : {0 s : (Nat, Nat)} -> SockCmd s -> SockKind
    kOf Socket           = KSocket
    kOf (Connect _)      = KConnect
    kOf (Disconnect _)   = KDisconnect
    kOf (SetOpt _ _)     = KSetOpt
    kOf (Close _)        = KClose

    gCmd : (kind : SockKind) -> (s : (Nat, Nat)) -> Maybe (Gen (SockCmd s))
    gCmd KSocket     (_, _)    = Just (pure Socket)
    gCmd KConnect    (o, c)    = Just (map Connect (genDesc o c))
    gCmd KDisconnect (o, c)    = Just (map Disconnect (genDesc o c))
    gCmd KSetOpt     (o, c)    = Just [| SetOpt (genDesc o c) (genFinite {a = SockOpt}) |]
    gCmd KClose      (Z, _)    = Nothing
    gCmd KClose      (S k, _)  = Just (map Close (genFin (S k)))

    jdg : (s : (Nat, Nat)) -> SockCmd s -> Verdict (Nat, Nat) SockRefusal
    jdg (o, c) Socket               = Accepted (S o, c)
    jdg (o, c) (Connect (Live _))   = Accepted (o, c)
    jdg _      (Connect _)          = Refused BadFd
    jdg (o, c) (Disconnect (Live _)) = Accepted (o, c)
    jdg _      (Disconnect _)       = Refused BadFd
    jdg (o, c) (SetOpt (Live _) _)  = Accepted (o, c)
    jdg _      (SetOpt _ _)         = Refused BadFd
    jdg (S k, c) (Close _)          = Accepted (k, S c)

    shCmd : {0 s : (Nat, Nat)} -> SockCmd s -> String
    shCmd Socket         = "Socket"
    shCmd (Connect d)    = "Connect (" ++ showDesc d ++ ")"
    shCmd (Disconnect d) = "Disconnect (" ++ showDesc d ++ ")"
    shCmd (SetOpt d opt) = "SetOpt (" ++ showDesc d ++ ") " ++ show opt
    shCmd (Close i)      = "Close (Live " ++ show (finToNat i) ++ ")"

data SockState = SFresh | SConnected | SDisconnected

updateAtNat : Nat -> a -> List a -> List a
updateAtNat _ _ [] = []
updateAtNat Z v (_ :: xs) = v :: xs
updateAtNat (S k) v (x :: xs) = x :: updateAtNat k v xs

removeAtNat : Nat -> List a -> List a
removeAtNat _ [] = []
removeAtNat Z (_ :: xs) = xs
removeAtNat (S k) (x :: xs) = x :: removeAtNat k xs

atNat : Nat -> List a -> Maybe a
atNat _ [] = Nothing
atNat Z (x :: _) = Just x
atNat (S k) (_ :: xs) = atNat k xs

||| Toy kernel SUT with the planted SockPuppet UAF bug:
||| `SetOpt (Live i) Linger` after `Disconnect (Live i)` triggers UAF!
execBuggyKernel : List SockState -> (s : (Nat, Nat)) -> (c : SockCmd s) -> (after : (Nat, Nat))
               -> Verdict (Nat, Nat) SockRefusal -> Either String (List SockState, StepOutcome SockRefusal)
execBuggyKernel socks _ Socket _ _ = Right (socks ++ [SFresh], StepAccepted)
execBuggyKernel socks _ (Connect (Live i)) _ _ = Right (updateAtNat (finToNat i) SConnected socks, StepAccepted)
execBuggyKernel socks _ (Connect _) _ _ = Right (socks, StepRefused BadFd)
execBuggyKernel socks _ (Disconnect (Live i)) _ _ = Right (updateAtNat (finToNat i) SDisconnected socks, StepAccepted)
execBuggyKernel socks _ (Disconnect _) _ _ = Right (socks, StepRefused BadFd)
execBuggyKernel socks _ (SetOpt (Live i) Linger) _ _ =
  case atNat (finToNat i) socks of
    Just SDisconnected => Left "UAF: SetOpt Linger on disconnected socket"
    _                  => Right (socks, StepAccepted)
execBuggyKernel socks _ (SetOpt (Live _) _) _ _ = Right (socks, StepAccepted)
execBuggyKernel socks _ (SetOpt _ _) _ _ = Right (socks, StepRefused BadFd)
execBuggyKernel socks _ (Close i) _ _ = Right (removeAtNat (finToNat i) socks, StepAccepted)

testSockPuppet : IO Bool
testSockPuppet = do
  putStrLn "6. SockPuppet dependent Machine (find UAF -> shrink -> replay token)"
  let sockProp = stateful (MkStatefulSpec
        sockMachine 0 12 LTEZero [] execBuggyKernel [] [] []
        (MkBudget 200 0 (Just 50) (Bounded 800)))
  case sockProp.run "sockpuppet" 1 of
    PropPassed _ => check "SockPuppet finds planted UAF bug" False
    PropFailed (Counterexample _ minStr msg tok _ _) => do
      let expectedTrace = "[Socket, Disconnect (Live 0), SetOpt (Live 0) Linger]"
      r1 <- checkEq "SockPuppet shrinks UAF trace to exact minimal sequence" minStr expectedTrace
      r2 <- check ("UAF error detected: " ++ msg) (isInfixOf "UAF" msg)
      let replayed = sockProp.replay "sockpuppet" tok
      r3 <- case replayed of
        PropFailed (Counterexample "replay" repStr repMsg _ _ _) =>
          check "ReplayToken reproduces exact UAF failure & trace" (repStr == expectedTrace && isInfixOf "UAF" repMsg)
        _ => check "ReplayToken reproduces exact UAF failure" False
      pure (r1 && r2 && r3)
    PropFailed other => check ("unexpected SockPuppet failure: " ++ show other) False

------------------------------------------------------------------------------
-- 7. Deterministic Interleave Test (Two-Client Lost-Update Race)
------------------------------------------------------------------------------

data RaceMove = ReadCounter | WriteCounter | AtomicInc

record RaceState where
  constructor MkRaceState
  counter : Nat
  locals  : Vect 2 Nat

raceDriver : SimDriver 2 RaceState RaceMove Nat
raceDriver = MkSimDriver (MkRaceState 0 [0, 0]) stepFn commuteFn
  where
    setLoc : Fin 2 -> Nat -> Vect 2 Nat -> Vect 2 Nat
    setLoc FZ v [_, b] = [v, b]
    setLoc (FS FZ) v [a, _] = [a, v]

    stepFn : Fin 2 -> RaceMove -> RaceState -> (RaceState, Nat)
    stepFn s ReadCounter  st = (MkRaceState st.counter (setLoc s st.counter st.locals), st.counter)
    stepFn s WriteCounter st = let v = S (index s st.locals) in (MkRaceState v st.locals, v)
    stepFn _ AtomicInc    st = (MkRaceState (S st.counter) st.locals, S st.counter)

    commuteFn : RaceMove -> RaceMove -> Bool
    commuteFn ReadCounter ReadCounter = True
    commuteFn _           _           = False

buggySpec : InterleaveSpec 2 RaceMove
buggySpec = MkInterleaveSpec
  [ MkSessionSpec "A" (ReadCounter ::: [WriteCounter]) Nothing
  , MkSessionSpec "B" (ReadCounter ::: [WriteCounter]) Nothing
  ] []

fixedSpec : InterleaveSpec 2 RaceMove
fixedSpec = MkInterleaveSpec
  [ MkSessionSpec "A" (ReadCounter ::: [AtomicInc]) Nothing
  , MkSessionSpec "B" (ReadCounter ::: [AtomicInc]) Nothing
  ] []

judgeLostUpdate : Interleaving 2 RaceMove Nat RaceState -> Either String ()
judgeLostUpdate run =
  if run.finalState.counter == 2 then Right ()
  else Left ("lost update: counter=" ++ show run.finalState.counter)

testInterleave : IO Bool
testInterleave = do
  putStrLn "7. Deterministic Interleave (lost-update bug: SleepSets, PCT, Script)"
  let rSleep = runInterleave raceDriver buggySpec (Every SleepSets) judgeLostUpdate
      rPct   = runInterleave raceDriver buggySpec (Pct [FZ, FS FZ] [1]) judgeLostUpdate
      sleepCaught : Maybe (List (Choice 2))
      sleepCaught = case rSleep of Left (JudgeFailed sched _) => Just sched; _ => Nothing
      pctCaught : Maybe (List (Choice 2))
      pctCaught = case rPct of Left (JudgeFailed sched _) => Just sched; _ => Nothing
      replayOk = case sleepCaught of
        Nothing => False
        Just sched => case runInterleave raceDriver buggySpec (Script sched) judgeLostUpdate of
          Left (JudgeFailed _ msg) => isInfixOf "lost update" msg
          _ => False
      fullFixed  = runInterleave raceDriver fixedSpec (Every Full) judgeLostUpdate
      sleepFixed = runInterleave raceDriver fixedSpec (Every SleepSets) judgeLostUpdate
      porPrunes = case (fullFixed, sleepFixed) of
        (Right rf, Right rs) => rf.explored == 6 && rf.pruned == 0 && rs.explored < rf.explored && rs.pruned > 0
        _ => False
  r1 <- check "Every SleepSets finds lost-update race" (isJust sleepCaught)
  r2 <- check "Pct [S0, S1] [1] finds lost-update race deterministically" (isJust pctCaught)
  r3 <- check "Script replays failing interleaving deterministically" replayOk
  r4 <- check "SleepSets prunes redundant commuting schedules on fixed spec (4 vs 6)" porPrunes
  pure (r1 && r2 && r3 && r4)

------------------------------------------------------------------------------
-- 8. Test.Search.Golden CLI Integration Test
------------------------------------------------------------------------------

testGoldenCli : IO Bool
testGoldenCli = do
  putStrLn "8. Test.Search.Golden CLI (--only, --except, --seed, --replay, --timing, --check-kills)"
  let pAdd = named "arith/add-comm" $ explore (MkExploreSpec
        (Plain [| MkPair (pickNatRange 0 20) (pickNatRange 0 20) |])
        [Single True]
        (\(a, b) => if a + b == b + a then Right [Single True] else Left "not comm")
        show []
        [MkKill "swap-fail" "planted bad comm" (\(a, b) => if a + 1 == b then Right () else Left "caught")]
        (MkBudget 15 0 (Just 15) (Bounded 50)))
      pMul = named "arith/mul-zero" $ explore (MkExploreSpec
        (Plain (pickNatRange 0 20))
        [Single True]
        (\a => if a * 0 == 0 then Right [Single True] else Left "nonzero")
        show [] [] (MkBudget 10 0 (Just 10) (Bounded 50)))
      suite = [pAdd, pMul]
  res1 <- runPropertiesArgs ["self", "--no-color", "--timing", "--seed", "42", "--only", "add-comm", "--check-kills"] suite
  r1 <- check "CLI --only + --timing + --seed + --check-kills runs selected prop and kills mutant" $
    case res1 of
      Right s => s.success == ["arith/add-comm"] && null s.failure
      Left _  => False
  res2 <- runPropertiesArgs ["self", "--no-color", "--except", "add-comm"] suite
  r2 <- check "CLI --except filters out excluded property" $
    case res2 of
      Right s => s.success == ["arith/mul-zero"] && null s.failure
      Left _  => False
  res3 <- runPropertiesArgs ["self", "--no-color", "--only", "add-comm", "--replay", "3.5"] suite
  r3 <- check "CLI --replay replays exact token cleanly" $
    case res3 of
      Right s => s.success == ["arith/add-comm"] && null s.failure
      Left _  => False
  Right none <- runPropertiesArgs ["self", "--no-color", "--only", "no-such-property"] suite
    | Left err => check err False
  passed <- finishSummary (defaultSearchOptions False 1) (MkSummary ["arith/add-comm"] [])
  empty  <- finishSummary (defaultSearchOptions False 1) none
  r4 <- check "a selection that matches nothing fails" $ case (passed, empty) of
    (ExitSuccess, ExitFailure _) => True
    _ => False
  pure (r1 && r2 && r3 && r4)

------------------------------------------------------------------------------
-- Main Entrypoint
------------------------------------------------------------------------------

main : IO ()
main = do
  putStrLn "=== idris-test Self-Verification Suite ==="
  ok1 <- testTape
  ok2 <- testSwarm
  ok3 <- testShrink
  ok4 <- testFeatures
  ok5 <- testOracle
  ok6 <- testSockPuppet
  ok7 <- testInterleave
  ok8 <- testGoldenCli
  let allOk = ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8
  putStrLn (if allOk then "\nALL 8 SELF-TEST SUITES PASSED." else "\nSELF-TEST FAILED.")
  if allOk then exitSuccess else exitFailure
