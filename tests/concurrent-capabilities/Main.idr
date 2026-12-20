-- SPDX-License-Identifier: 0BSD
module Main

import Concurrent.Parallel
import Concurrent.Sharded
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

main : IO ()
main = printLn $ withShards 3 $ \_, dom, gate =>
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
  in settle g7 (the (List Bits64) [r1, code wb, code wa, index (FS FZ) fs, index (FS (FS (FS FZ))) fs, err])
