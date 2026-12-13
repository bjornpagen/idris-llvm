-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Scope

import public Concurrent.Task
import public Concurrent.Sharded

%default total

||| Admit only through an open gate. Keep the subscription unrestricted
||| and pass the unique ticket directly into the queued task.
export
spawn : (1 gate : Gate scope Open next live) -> Shard scope n home ->
        (1 state : st) -> ((1 state : st) -> Step st e a) -> ((1 state : st) -> ()) ->
        Res (Abort scope next) (\_ =>
          LPair (Queued scope next home st e a) (Gate scope Open (S next) (next :: live)))
spawn gate dst state step drop =
  let ticket # later = admit gate
      signal # ready = subscribe ticket
  in signal # (queue dst ready state step drop # later)
