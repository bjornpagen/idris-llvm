-- expect-stdout: [37, 1, 35, 37, 35, 0, 101214, 171921, 1, 1, 1]\n
-- SPDX-License-Identifier: 0BSD
module Main

import Concurrent.Parallel
import Concurrent.Process
import Concurrent.Sharded
import Data.Either
import Data.Fin
import Data.Maybe
import Data.Vect
import System

%default total

selectSlot : PhysicalDomain root w -> (i : Fin w) -> PhysicalHome root w (finToNat i)
selectSlot = physicalHome

0 noZeroWidth : PhysicalDomain root Z -> Void
noZeroWidth = nonzeroPhysical

renamedSlot : PhysicalDomain root 4 -> PhysicalHome root 4 2
renamedSlot g = selectSlot g (FS (FS FZ))

checkBounds : PhysicalDomain root 4 -> (Bool, Bool, Bool)
checkBounds g =
  (isJust (checkPhysicalHome g 3), isNothing (checkPhysicalHome g 4), isNothing (checkPhysicalHome g 99))

code : Withdrawal -> Bits64
code Withdrawn = 1
code (AlreadyApplied v) = v

cap3 : Bits64 -> Bits64 -> Bits64 -> List Bits64 -> List Bits64 -> List Bits64
cap3 a b c l r =
  withOutput (\_, out => mapSchedule (\x => x * a + b + c) (Beside (Slice l) (Slice r)) out)

cap4 : Bits64 -> Bits64 -> Bits64 -> Bits64 -> List Bits64 -> Bits64
cap4 a b c d = foldOrdered (\x => x * a + b + c + d) (\acc, v => acc * 100 + v) 0

budgetPolicyOk : Bool
budgetPolicyOk =
  let bad = all (isLeft . parseProcessRequest) (the (List String) ["", "0", "auto", "-1", "2x", "4294967296"])
      oneOk = either (const False) (\r => isLeft (checkBudget 0 r) && eitherToMaybe (checkBudget 1 r) == Just 1 && eitherToMaybe (checkBudget 8 r) == Just 1) (parseProcessRequest "1")
      twoOk = either (const False) (\r => isLeft (checkBudget 1 r) && eitherToMaybe (checkBudget 2 r) == Just 2 && eitherToMaybe (checkBudget 8 r) == Just 2) (parseProcessRequest "2")
      statusOk = statusToRefusal 0 == Nothing
              && statusToRefusal 1 == Just WidthRefused
              && statusToRefusal 2 == Just DuplicateRoot
              && statusToRefusal 3 == Just BusyDomain
              && statusToRefusal 4 == Just AttachFailed
              && statusToRefusal 5 == Just Cancelled
              && statusToRefusal 6 == Just InvalidContract
  in bad && oneOk && twoOk && statusOk

capturePairWitness : Sendable (Bits64, Double)
capturePairWitness = SendPair SendBits64 SendDouble

probeRootWith : Fin 2 -> Bits64 -> Bits64 -> IO Bool
probeRootWith home bias x = do
  Right answer <- withPhysicalDomain 1 (\_, d, gate =>
    atPhysicalHomeWith SendBits64 bias d (physicalHome d home) (close gate) OnWord (+) x)
    | Left _ => pure False
  pure (answer == bias + x)

orderedPieces : Bool
orderedPieces =
  let run : {0 xs : List Bits64} -> Schedule xs -> List Bits64
      run tree = withOutput (\_, dst => mapSchedule (+ 7) tree dst)
      want = the (List Bits64) [7, 10, 13, 16, 19]
      uneven, singles : Schedule (the (List Bits64) [0,3,6,9,12])
      uneven = Beside (Slice [0,3]) (Beside (Slice [6,9]) (Slice [12]))
      singles = Beside (Beside (Slice [0]) (Slice [3]))
                       (Beside (Slice [6]) (Beside (Slice [9]) (Slice [12])))
      tripled = cap3 3 0 0 [0..65536] [65537..131071]
      doubled = cap3 2 0 0 [] tripled
  in run (Slice []) == [] && run (Slice [0]) == [7] &&
     run (Slice [0,3,6,9,12]) == want && run uneven == want && run singles == want &&
     run (Beside (Slice []) (Beside uneven (Slice []))) == want &&
     tripled == [0,3..393213] && doubled == [0,6..786426]

probeRoot : Fin 2 -> Bits64 -> IO Bool
probeRoot home x = do
  Right answer <- withPhysicalDomain 1 (\_, d, gate =>
    atPhysicalHome d (physicalHome d home) (close gate) OnWord (+ 1) x)
    | Left _ => pure False
  pure (answer == x + 1)

main : IO ()
main = do
  let n : Bits64 = cast (length !(getArgs))
  primary <- probeRoot FZ (9 + n)
  worker <- probeRoot (FS FZ) (0x9000000000000000 + n)
  let logical = withShards 3 $ \_, dom, gate =>
        let ticket # g1 = admit gate
            svcs = start dom ticket (\_, s => the Bits64 (cast (finToNat (ordinal s)) * 10))
            s3 = locate dom (FS (FS (FS FZ)))
            r1 # (svcs1 # g2) = Sharded.updateAt g1 (locate dom (FS FZ)) (Affine 3 7) svcs
            sigA # (reqA # g3) = requestAt g2 s3 (Affine 1 999) svcs1
            wb # (svcs2 # g4) = abortAt sigA reqA g3 First
            sigB # (reqB # g5) = requestAt g4 s3 (Affine 1 5) svcs2
            wa # (svcs3 # g6) = abortAt sigB (claimAt reqB) g5 First
            fs # g7 = stop svcs3 (close g6) First id
            err = either id (const (the Bits64 9)) (firstResult (\x => if x == 0 then Left (the Bits64 0) else Right ()) [2, 0, 5])
            c3 = foldl (\acc, v => acc * 100 + v) 0 (cap3 2 3 5 [1, 2] [3])
            c4 = cap4 2 3 5 7 [1, 2, 3]
        in settle g7 (the (List Bits64) [r1, code wb, code wa, index (FS FZ) fs, index (FS (FS (FS FZ))) fs, err, c3, c4])
  printLn (logical ++ [if budgetPolicyOk then 1 else 0, if orderedPieces then 1 else 0,
                       if primary && worker then 1 else 0])
