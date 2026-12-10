-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| `compare` at an `Ord` nested 2 to 4 deep, base only: each level's
||| implementation builds its record over the one inside. The stock Idris
||| inlines each implementation with its argument substituted into every
||| method, so the compiled definitions grow geometrically with the depth.
module Nested

cmp2 : Maybe (Maybe Bool) -> Maybe (Maybe Bool) -> Ordering
cmp2 a b = compare a b

cmp3 : Maybe (Maybe (Maybe Bool)) -> Maybe (Maybe (Maybe Bool)) -> Ordering
cmp3 a b = compare a b

cmp4 : Maybe (Maybe (Maybe (Maybe Bool))) -> Maybe (Maybe (Maybe (Maybe Bool))) -> Ordering
cmp4 a b = compare a b
