-- SPDX-License-Identifier: 0BSD
module Main

import Concurrent.Parallel
import Concurrent.Process
import Concurrent.Sharded
import Data.Either
import Data.Fin
import Data.Maybe
import Data.Vect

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
  let bad = all isLeft (the (List (Either String ProcessRequest))
              [requestProcesses 0, parseProcessRequest "", parseProcessRequest "0",
               parseProcessRequest "auto", parseProcessRequest "-1",
               parseProcessRequest "2x", parseProcessRequest "4294967296"])
      oneOk = either (const False) (\r => isLeft (checkBudget 0 r) && checkBudget 1 r == Right 1 && checkBudget 8 r == Right 1) (parseProcessRequest "1")
      twoOk = either (const False) (\r => isLeft (checkBudget 1 r) && checkBudget 2 r == Right 2 && checkBudget 8 r == Right 2) (parseProcessRequest "2")
  in bad && oneOk && twoOk

probeRoot : Bool -> IO Bits64
probeRoot pick = do
  res <- withPhysicalDomain 1 (\_, phys, gate =>
    let ans = if pick then atPhysicalHome phys (physicalHome phys (FS FZ)) (+ 1) (the Bits64 10)
                      else atPhysicalHome phys (physicalHome phys FZ) (+ 1) (the Bits64 10)
    in settle (close gate) (either (const (the Bits64 77)) id ans))
  pure $ case res of
    Left MissingCompilerLink => 1
    _ => 0

main : IO ()
main = do
  absent <- admitProcessBudget Nothing
  rootOk <- probeRoot True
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
  printLn (logical ++ [if budgetPolicyOk && isLeft absent then 1 else 0, rootOk])
