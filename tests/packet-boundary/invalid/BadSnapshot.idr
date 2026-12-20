-- SPDX-License-Identifier: 0BSD
module BadSnapshot

import Capture

%default total

-- The saved source and callback disagree at the second position.
wrong : Snapshot 2
wrong = Keep (Cons False (Cons True Empty)) (\_ => False) (\i => Refl)
