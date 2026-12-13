-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen

public export
data Outcome a = Completed a | Cancelled | NotAdmitted | DriverError Int32

public export
data Stage = Running | Draining

||| The constructor and interpreter stay in this module. Ordinary IO bind
||| would give callers an unrestricted copy of a live ticket.
export
data LinearAction : Type -> Type where
  Action : (1 run : IO a) -> LinearAction a

execute : (1 act : LinearAction a) -> IO a
execute (Action run) = run

export
bindAction : (1 act : LinearAction a) ->
             (1 next : (1 value : a) -> LinearAction b) -> LinearAction b
bindAction (Action run) next = Action (io_bind run (\v => execute (next v)))

export
liftAction : (1 act : IO a) -> LinearAction a
liftAction = Action

export
data Task : (0 s : Type) -> (0 k : Type) -> (0 state : Stage) -> (0 result : Type) -> Type where
  Live : Operation -> Bits64 -> Buffer -> Task s k Running a
  Retiring : Operation -> Bits64 -> Buffer -> Task s k Draining a
  Settled : Bits64 -> Task s k Draining a

export
data Receipt : (0 s : Type) -> (0 k : Type) -> (0 result : Type) -> Type where
  Joined : Bits64 -> Receipt s k a

public export
data Step : (0 s : Type) -> (0 k : Type) -> (0 result : Type) -> Type where
  Pending : (1 next : Task s k Running a) -> Step s k a
  Ready : (1 next : Task s k Draining a) -> Step s k a

export
poll : (1 t : Task s k Running a) -> LinearAction (Step s k a)
poll (Live op key output) = Action $ do
  status <- stepPoll op key output
  pure (if status == 0 then Pending (Live op key output) else Ready (Settled status))

export
requestCancel : (1 t : Task s k Running a) -> LinearAction (Task s k Draining a)
requestCancel (Live op key output) = Action $ do
  status <- stepRequest op key output
  pure (if status == 0 then Retiring op key output else Settled status)

export
join : (1 t : Task s k Draining a) -> LinearAction (Receipt s k a)
join (Settled status) = Action (pure (Joined status))
join (Retiring op key output) = Action (map Joined (stepCancel op key output))

export
await : (1 t : Task s k Running a) -> LinearAction (Receipt s k a)
await (Live op key output) = Action (map Joined (stepWait op key output))

export
cancelAndJoin : (1 t : Task s k Running a) -> LinearAction (Receipt s k a)
cancelAndJoin (Live op key output) = Action (map Joined (stepCancel op key output))

-- Each scope admits exactly one generation. Submission may fail, so
-- the body cannot capture an unrelated linear value.
scoped : Operation -> Int -> IO Bits64 -> (Bits64 -> Buffer -> IO (Outcome b)) ->
         ({0 s, k : Type} -> (1 t : Task s k Running a) -> LinearAction (Receipt s k a)) ->
         IO (Outcome b)
scoped op bytes start decode body = do
  Just output <- newBuffer (receiptOffset + bytes) | Nothing => pure NotAdmitted
  key <- start
  if key == 0 then pure NotAdmitted else do
    Joined status <- execute (body {s = ()} {k = ()} (Live op key output))
    decode status output
