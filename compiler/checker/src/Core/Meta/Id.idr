-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| The number of an unknown: its place in the `MetaStore`, which says nothing
||| of the place a definition has in the `Context`. Only the store turns one
||| into the other's type.
module Core.Meta.Id

import Libraries.Data.IntMap

%default total

-- Not even this module sees through it outside this namespace.
namespace Slot
  ||| `Int` itself at run time, and no `Int` to any other module.
  export
  MetaId : Type
  MetaId = Int

  public export
  MetaMap : Type -> Type
  MetaMap = KeyMap MetaId

  export %hint
  0 metaKey : IntKey MetaId
  metaKey = IsInt

  export %inline
  slotOf : MetaId -> Int
  slotOf mid = mid

  export
  firstMetaId : MetaId
  firstMetaId = 0

  export %inline
  nextMetaId : MetaId -> MetaId
  nextMetaId mid = mid + 1

export
Eq MetaId where
  x == y = slotOf x == slotOf y

export
Ord MetaId where
  compare x y = compare (slotOf x) (slotOf y)

export
Show MetaId where
  show = show . slotOf
