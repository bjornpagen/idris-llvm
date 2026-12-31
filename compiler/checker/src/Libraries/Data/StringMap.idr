-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.StringMap

-- Thin wrapper over `Data.SortedMap String v`.

import Data.SortedMap

%default total

public export
data StringMap : Type -> Type where
  MkSM : SortedMap String v -> StringMap v

export
empty : StringMap v
empty = MkSM SortedMap.empty

export
lookup : String -> StringMap v -> Maybe v
lookup k (MkSM m) = SortedMap.lookup k m

export
insert : String -> v -> StringMap v -> StringMap v
insert k v (MkSM m) = MkSM (SortedMap.insert k v m)

export
delete : String -> StringMap v -> StringMap v
delete k (MkSM m) = MkSM (SortedMap.delete k m)

export
toList : StringMap v -> List (String, v)
toList (MkSM m) = SortedMap.toList m
