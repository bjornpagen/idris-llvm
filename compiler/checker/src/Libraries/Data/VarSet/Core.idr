-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.VarSet.Core

import Libraries.Data.NatSet

import Core.Name.Scoped
import Core.TT.Var

import Libraries.Data.List.SizeOf

%default total

export
VarSet : Scoped
VarSet vars = NatSet

export %inline
empty : VarSet vs
empty = NatSet.empty

export %inline
elem : Var vs -> VarSet vs -> Bool
elem (MkVar {varIdx} _) = NatSet.elem varIdx

export %inline
isEmpty : VarSet vs -> Bool
isEmpty = NatSet.isEmpty

export %inline
insert : Var vs -> VarSet vs -> VarSet vs
insert (MkVar {varIdx} _) = NatSet.insert varIdx

-- Pop the zero (whether or not in the set) and shift all the
-- other positions by -1 (useful when coming back from under
-- a binder)
export %inline
dropFirst : VarSet (v :: vs) -> VarSet vs
dropFirst = NatSet.popZ

export %hint
varSetFreelyEmbeddable : FreelyEmbeddable VarSet
varSetFreelyEmbeddable = MkFreelyEmbeddable id

export %hint
varSetWeaken : Weaken VarSet
varSetWeaken = MkWeaken (NatSet.addNs 1) (\ inn, vs => NatSet.addNs inn.size vs)
