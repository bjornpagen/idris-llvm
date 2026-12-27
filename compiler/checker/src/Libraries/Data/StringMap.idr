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
singleton : String -> v -> StringMap v
singleton k v = MkSM (SortedMap.singleton k v)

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
fromList : List (String, v) -> StringMap v
fromList = MkSM . SortedMap.fromList

export
toList : StringMap v -> List (String, v)
toList (MkSM m) = SortedMap.toList m

export
Functor StringMap where
  map f (MkSM m) = MkSM (map f m)

export
merge : Semigroup v => StringMap v -> StringMap v -> StringMap v
merge (MkSM x) (MkSM y) = MkSM (mergeWith (<+>) x y)

export
Show v => Show (StringMap v) where
  show m = show $ map (\(k, v) => k ++ "->" ++ show v) (StringMap.toList m)

export
Semigroup v => Semigroup (StringMap v) where
  (<+>) = merge

export
Semigroup v => Monoid (StringMap v) where
  neutral = empty
