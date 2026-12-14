-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen

export
data Closed : (0 s : Type) -> Type -> Type where
  Finished : Outcome a -> Closed s a

export
data Ended : (0 s : Type) -> Type where
  EndedWith : Outcome () -> Ended s

public export
data Advance : (0 s : Type) -> (0 h : Type) -> Type -> Type where
  More : a -> (1 next : h) -> Advance s h a
  End : (1 done : Ended s) -> Advance s h a

mapOutcome : (a -> b) -> Outcome a -> Outcome b
mapOutcome f (Completed x) = Completed (f x)
mapOutcome f Cancelled = Cancelled
mapOutcome f NotAdmitted = NotAdmitted
mapOutcome f (DriverError e) = DriverError e

export
finish : (1 end : Ended s) -> a -> LinearAction (Closed s a)
finish (EndedWith result) value = Action (pure (Finished (mapOutcome (const value) result)))

-- A pull reuses the result area. The continuation has no outstanding
-- foreign reference to the bytes once the receipt has been delivered.
advance : Operation -> Buffer -> IO (Maybe Bits64) -> IO Bits64 -> (Bits64 -> Buffer -> h) ->
          (Bits64 -> Buffer -> IO (Outcome a)) ->
          ({0 r, k : Type} -> (1 t : Task r k Running a) -> LinearAction (Receipt r k a)) ->
          LinearAction (Advance s h a)
advance op output start retire wrap decode body = Action $ do
  -- Only a host-side conversion failure leaves the old ticket here.
  -- Rust owns it once entered, even if the new future is not admitted.
  Just key <- start | Nothing => do
    code <- retire
    pure (End (EndedWith (if code == 0 then NotAdmitted else DriverError (cast code))))
  False <- pure (key == 0) | True => pure (End (EndedWith NotAdmitted))
  Joined status <- execute (body {r = ()} {k = ()} (Live op key output))
  if status == 5 then pure (End (EndedWith (Completed ()))) else do
    Completed item <- decode status output
      | Cancelled => pure (End (EndedWith Cancelled))
      | NotAdmitted => pure (End (EndedWith NotAdmitted))
      | DriverError e => pure (End (EndedWith (DriverError e)))
    next <- getBits64 output (receiptOffset + 8)
    pure (More item (wrap next output))
