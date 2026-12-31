-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.VarSet

import Core.Name.Scoped
import Core.TT.Var
import Libraries.Data.NatSet

%default total

-- Not public: read as a `NatSet` it would leave its scope unsolved.
export
VarSet : Scoped
VarSet vars = NatSet

export %inline
empty : VarSet vs
empty = NatSet.empty

export %inline
elem : Var vs -> VarSet vs -> Bool
elem (MkVar (MkIx ix)) = NatSet.elemInt ix

export %inline
isEmpty : VarSet vs -> Bool
isEmpty = NatSet.isEmpty

export %inline
insert : Var vs -> VarSet vs -> VarSet vs
insert (MkVar (MkIx ix)) = NatSet.insertInt ix
