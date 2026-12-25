-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Case.Util

import Core.Case.CaseTree
import Core.Context
import Core.Value

import Libraries.Data.List.SizeOf

%default total

public export
record DataCon where
  constructor MkDataCon
  name  : Name
  tag   : Int
  arity : Nat

||| The data constructors a case on a value of a normalised type can meet, or
||| `Nothing` where the type does not say: a primitive's and `Type`'s values
||| are too many to list, and a type that does not compute yet may become
||| any. A delay and the world are each one alternative of their own.
export
getCons : Defs -> NF vars -> Core (Maybe (List DataCon))
getCons defs (NTCon _ tn _ _)
    = case !(lookupDefExact tn (gamma defs)) of
           Just (TCon _ _ _ _ _ cons _) =>
                do cs' <- traverse addTy (fromMaybe [] cons)
                   pure (Just (catMaybes cs'))
           _ => throw (InternalError "Called `getCons` on something that is not a Type constructor")
  where
    addTy : Name -> Core (Maybe DataCon)
    addTy cn
        = do Just gdef <- lookupCtxtExact cn (gamma defs)
                  | _ => pure Nothing
             case gdef.definition of
                  DCon t arity _ => pure . Just $ MkDataCon cn t arity
                  _ => pure Nothing
getCons defs (NDelayed {}) = pure (Just [])
getCons defs (NPrimVal _ (PrT WorldType)) = pure (Just [])
getCons defs _ = pure Nothing

-- The alternatives are walked by functions of their own, so that every
-- recursive call is on a part of its argument.
mutual
  emptyRHS : FC -> CaseTree vars -> CaseTree vars
  emptyRHS fc (Case idx el sc alts) = Case idx el sc (emptyRHSalts fc alts)
  emptyRHS fc (STerm i s) = STerm i (Erased fc Placeholder)
  emptyRHS fc sc = sc

  emptyRHSalts : FC -> List (CaseAlt vars) -> List (CaseAlt vars)
  emptyRHSalts fc [] = []
  emptyRHSalts fc (alt :: alts) = emptyRHSalt fc alt :: emptyRHSalts fc alts

  emptyRHSalt : FC -> CaseAlt vars -> CaseAlt vars
  emptyRHSalt fc (ConCase n t args sc) = ConCase n t args (emptyRHS fc sc)
  emptyRHSalt fc (DelayCase c arg sc) = DelayCase c arg (emptyRHS fc sc)
  emptyRHSalt fc (ConstCase c sc) = ConstCase c (emptyRHS fc sc)
  emptyRHSalt fc (DefaultCase sc) = DefaultCase (emptyRHS fc sc)

-- Covering: it weakens a case tree (`Weaken CaseTree`).
export covering
mkAlt : FC -> CaseTree vars -> DataCon -> CaseAlt vars
mkAlt fc sc (MkDataCon cn t ar)
    = ConCase cn t (map (MN (known Km)) (take ar [0..]))
              (weakenNs (map take) (emptyRHS fc sc))

export
tagIs : Int -> CaseAlt vars -> Bool
tagIs t (ConCase _ t' _ _) = t == t'
tagIs t (ConstCase {}) = False
tagIs t (DelayCase {}) = False
tagIs t (DefaultCase _) = True
