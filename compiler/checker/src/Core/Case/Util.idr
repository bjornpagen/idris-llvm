-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module Core.Case.Util

import Core.Case.CaseTree
import Core.Context
import Core.NbE
import Core.Normalise.Eval
import Core.Value

%default covering

public export
record DataCon where
  constructor MkDataCon
  name  : Name
  tag   : Int
  arity : Nat

||| The data constructors a case on a value of a normalised type can meet, or
||| `Nothing` where the type does not say: a primitive's and `Type`'s values
||| are too many to list, and a type not computed or not defined yet may become
||| any. A delay and the world are each one alternative of their own.
export
getCons : Defs -> NF vars -> Core (Maybe (List DataCon))
getCons defs nfRaw = do
  nf <- liftNbE (whnfView defs nfRaw)
  case nf of
    NTCon _ tn _ _ => do
      Just (TCon _ _ _ _ _ cons _) <- lookupDefExact tn (gamma defs)
        | _ => throw (InternalError "Called `getCons` on something that is not a Type constructor")
      traverseOpt (Core.traverse dataCon) cons
    NDelayed {} => pure (Just [])
    NPrimVal _ (PrT WorldType) => pure (Just [])
    _ => pure Nothing
  where
    dataCon : Name -> Core DataCon
    dataCon cn
        = do Just (DCon t arity _) <- lookupDefExact cn (gamma defs)
                  | _ => throw (InternalError ("Not a data constructor: " ++ show cn))
             pure (MkDataCon cn t arity)

||| Of a type's constructors, those a case with these alternatives leaves to
||| its default, in the type's order.
export
leftToDefault : List (CaseAlt vars) -> List DataCon -> List DataCon
leftToDefault alts = filter (\con => not (any (takes con.tag) alts))
  where
    takes : Int -> CaseAlt vars -> Bool
    takes t (ConCase _ t' _ _) = t == t'
    takes t (DelayCase {}) = False
    takes t (ConstCase {}) = False
    takes t (DefaultCase _) = False
