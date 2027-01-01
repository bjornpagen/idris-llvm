-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Admission of sums, closure families and signatures at the module boundary.
module UOp.Arena.Declare

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Arena.Error
import UOp.Arena.Graph
import UOp.Arena.Index
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types

%default total

public export
ClosureTable : Type
ClosureTable = Ranked ClosSig

||| One fact for each function of a module, sized by population (never max FnId).
||| In a verified module `absent` is never read for a callee: `checkCall` found a row.
export
data FnFacts : Type -> Type where
  MkFnFacts : (absent : a) -> (entries : ById FnId a) -> FnFacts a

export
factsFrom : (absent : a) -> (end : Bound Functions) -> List (FnId, a) -> FnFacts a
factsFrom absent _ rows = MkFnFacts absent (byIdFromPairs rows)

export
factAt : FnFacts a -> FnId -> a
factAt (MkFnFacts absent entries) fn = fromMaybe absent (atId fn entries)

-- Only verified module indexing can mint a callee table.
export
data Callees : Type where
  MkCallees : FnFacts (Maybe FnSig) -> Callees

export
lookupCallee : FnId -> Callees -> Maybe FnSig
lookupCallee fn (MkCallees rows) = factAt rows fn

SumFields : Type
SumFields = ById Nat (Ranked (Ranked Ty))

public export
sumMapOk : SumMap Bool -> SumId -> Bool
sumMapOk tbl sid = fromMaybe False (SM.lookup sid tbl)

public export
sumMapVisit : SumMap Bool -> SumId -> () -> Maybe ()
sumMapVisit tbl sid _ = if sumMapOk tbl sid then Just () else Nothing

public export
immutableResultTyIn : SumMap Bool -> Ty -> Bool
immutableResultTyIn tbl t = isJust (inspectTy ImmutableResult (sumMapVisit tbl) t ())

enqueueBad : SumMap Bool -> List SumId -> List SumId -> (SumMap Bool, List SumId)
enqueueBad good q [] = (good, q)
enqueueBad good q (p :: ps) = case SM.lookup p good of
  Just True => enqueueBad (SM.insert p False good) (p :: q) ps
  _         => enqueueBad good q ps

drainBad : Nat -> SumMap Bool -> List SumId -> SumMap (List SumId) -> SumMap Bool
drainBad _ good [] _ = good
drainBad Z good _ _ = good
drainBad (S k) good (u :: q) rev =
  let (good', q') = enqueueBad good q (fromMaybe [] (SM.lookup u rev))
  in drainBad k good' q' rev

finishImmutableBase : SumMap (List (List Ty)) -> SumRows -> SumMap Bool
finishImmutableBase base rows =
  let step : (SumMap Bool, List SumId, SumMap (List SumId)) -> (SumId, List (List Ty)) ->
             (SumMap Bool, List SumId, SumMap (List SumId))
      step (good, q, rev) (sid, cs) =
        case inspectCtors ImmutableResult (\d, ds => Just (d :: ds)) cs (the (List SumId) []) of
          Nothing =>
            let (g', q') = enqueueBad good q [sid] in (g', q', rev)
          Just deps =>
            if all (\d => isJust (SM.lookup d base)) deps
              then (good, q, foldl (\m, d => SM.insert d (sid :: fromMaybe [] (SM.lookup d m)) m) rev deps)
              else let (g', q') = enqueueBad good q [sid] in (g', q', rev)
  in case foldl step (map (const True) base, [], map (const []) base) rows of
       (good0, q0, rev0) => drainBad (length rows) good0 q0 rev0

||| Sealed per-sum `ImmutableResult` table admitted strictly by
||| `admitImmutableSums`. Constructor stays private so no caller can mint
||| an unproved table; retains the single checked `base` map so downstream
||| admission (`UOp.Contract`) reuses it without rebuilding.
export
data ImmutableSumTable : (0 ss : SumRows) -> Type where
  MkImmutableSumTable : {0 ss : SumRows} ->
                        (base      : SumMap (List (List Ty))) ->
                        (table     : SumMap Bool) ->
                        (0 baseBuilt : buildUniqueSums ss = Right base) ->
                        ImmutableSumTable ss

export
admitImmutableSums : (ss : SumRows) -> Either VerifyError (ImmutableSumTable ss)
admitImmutableSums ss with (buildUniqueSums ss) proof h
  _ | Left d     = Left (ErrDuplicateSum d)
  _ | Right base = Right (MkImmutableSumTable base (finishImmutableBase base ss) h)

export
sumBaseTree : {0 ss : SumRows} -> ImmutableSumTable ss -> SumMap (List (List Ty))
sumBaseTree (MkImmutableSumTable base _ _) = base

export
0 sumBaseTreeBuilt : {0 ss : SumRows} -> (t : ImmutableSumTable ss) ->
                     buildUniqueSums ss = Right (sumBaseTree t)
sumBaseTreeBuilt (MkImmutableSumTable _ _ built) = built

export
immutableTree : {0 ss : SumRows} -> ImmutableSumTable ss -> SumMap Bool
immutableTree (MkImmutableSumTable _ tbl _) = tbl

||| What a module declares around its functions. A body is checked against
||| this alone, so no change to another function can undo the answer.
export
record Declarations where
  constructor MkDeclarations
  sumFields : SumFields
  0 rawSums : SumRows
  sumImmutable : ImmutableSumTable rawSums
  families : ClosureTable
  externals : RustRegistry

export
0 declaredSums : Declarations -> SumRows
declaredSums = (.rawSums)

export
sumImmutableTable : (ds : Declarations) -> ImmutableSumTable (declaredSums ds)
sumImmutableTable = (.sumImmutable)

export
declaredSumTree : Declarations -> SumMap (List (List Ty))
declaredSumTree ds = sumBaseTree (sumImmutableTable ds)

export
0 declaredSumTreeBuilt : (ds : Declarations) ->
                         buildUniqueSums (declaredSums ds) = Right (declaredSumTree ds)
declaredSumTreeBuilt ds = sumBaseTreeBuilt ds.sumImmutable

-- Close every declaration against the complete tables. An edge needs
-- only one lookup even in mutually recursive storage and call families.
-- `inspectTy (Undeclared _)` enforces both `TVec lanes > 0` and `isValidFinBound`.
export
declaredTy : Declarations -> Ty -> Either VerifyError ()
declaredTy ix t =
  case inspectTy (Undeclared (Just (rankCount ix.families))) (\sid, _ => () <$ atId sid ix.sumFields) t () of
    Just () => Right ()
    Nothing => Left (ErrOpenType t)

-- Each signature takes a unique slot below the next id, sized by population.
export
buildSigs : Bound Functions -> List FnSig -> Either VerifyError Callees
buildSigs end sigs = do
  traverse_ (\sig => unless (within end sig.fnId) (Left (ErrUnissuedFunction sig.fnId))) sigs
  entries <- buildById (length sigs) ErrDuplicateFunction (map (\sig => (sig.fnId, Just sig)) sigs)
  Right (MkCallees (MkFnFacts Nothing entries))

checkDeclaredDecls : Declarations -> SumRows -> ClosEnv -> Either VerifyError ()
checkDeclaredDecls ds sums closures = do
  traverse_ (traverse_ (traverse_ (declaredTy ds)) . snd) sums
  traverse_ (\sig => do
    declaredTy ds sig.resTy
    traverse_ (declaredTy ds . fst) sig.argParams) closures

finishDeclare : (ds : Declarations) -> SumRows -> ClosEnv -> Either VerifyError Declarations
finishDeclare ds sums closures with (checkDeclaredDecls ds sums closures)
  _ | Left err = Left err
  _ | Right () = Right ds

sumRows : SumRows -> List (Nat, Ranked (Ranked Ty))
sumRows = map (\(sid, cs) => (sid, ranked (map ranked cs)))

buildDeclaration : Bool -> RustRegistry -> SumRows -> ClosEnv -> Either VerifyError Declarations
buildDeclaration admitted imports sums closures with (admitted)
  _ | False = Left ErrResidualClosures
  _ | True with (admitImmutableSums sums)
    _ | Left err = Left err
    _ | Right imm =
      finishDeclare
        (MkDeclarations (byIdFromPairs (sumRows sums)) sums imm (ranked closures) imports)
        sums closures

public export
declare : Phase -> RustRegistry -> SumRows -> ClosEnv -> Either VerifyError Declarations
declare ph imports sums closures = buildDeclaration (allowedInPhase ph OpLambda || isNil closures) imports sums closures

export
checkRoots : (FnId -> Bool) -> List1 FnId -> Either VerifyError ()
checkRoots present roots = go SS.empty (forget roots)
  where
    go : SS.SortedSet FnId -> List FnId -> Either VerifyError ()
    go _ [] = Right ()
    go seen (fn :: fs) = do
      unless (present fn) (Left (ErrMissingEntryFn fn))
      when (SS.contains fn seen) (Left (ErrDuplicateFunction fn))
      go (SS.insert fn seen) fs

export
calleesFor : List1 FnId -> Bound Functions -> List FnSig -> Either VerifyError Callees
calleesFor roots next sigs = do
  callees <- buildSigs next sigs
  callees <$ checkRoots (\fn => isJust (lookupCallee fn callees)) roots

export
ctorFieldsAt : Declarations -> (sumId, ctorId : Nat) -> Maybe (Ranked Ty)
ctorFieldsAt ix sid cid = atId sid ix.sumFields >>= atRank cid

export
checkSignature : UOpId -> FnSig -> List Ty -> Ty -> CallKind -> Either VerifyError ()
checkSignature uid sig tys ret kind =
  if tys == map Builtin.fst sig.params && ret == sig.retTy then Right ()
  else Left (ErrTypeMismatch uid (TCRCallSigMismatch (MkCallTarget kind sig.fnId)))

||| Decide whether `t` is an immutable CAF result using the sealed per-sum
||| `ImmutableResult` table precomputed once in `Declarations`.
||| Reuses A4's `UOp.Types.inspectTy ImmutableResult` directly (O(log V) per `TSum`).
export
immutableResultTy : Declarations -> Ty -> Bool
immutableResultTy ix t = immutableResultTyIn (immutableTree ix.sumImmutable) t

0 bindRightUnit : {0 a : Type} -> {0 x : Either VerifyError ()} ->
                  {0 k : () -> Either VerifyError a} -> {0 v : a} ->
                  (x >>= k) = Right v -> (x = Right (), k () = Right v)
bindRightUnit {x = Left _} eq = case eq of {}
bindRightUnit {x = Right ()} eq = (Refl, eq)

0 buildSigsSame : (e1, e2 : Bound Functions) -> (sigs : List FnSig) ->
                  {0 c1, c2 : Callees} ->
                  buildSigs e1 sigs = Right c1 ->
                  buildSigs e2 sigs = Right c2 ->
                  c1 = c2
buildSigsSame e1 e2 sigs h1 h2 =
  let 0 t1 = snd (bindRightUnit h1)
      0 t2 = snd (bindRightUnit h2)
  in go {eqAB = Refl} t1 t2
  where
    0 go : {0 a, b : Either VerifyError (ById FnId (Maybe FnSig))} ->
           {0 eqAB : a = b} -> {0 c1, c2 : Callees} ->
           (a >>= (\entries => Right (MkCallees (MkFnFacts Nothing entries)))) = Right c1 ->
           (b >>= (\entries => Right (MkCallees (MkFnFacts Nothing entries)))) = Right c2 ->
           c1 = c2
    go {a = Left _} ha _ = case ha of {}
    go {eqAB = Refl} {a = Right _} ha hb = case trans (sym ha) hb of Refl => Refl

export
0 calleesForSame : (r1, r2 : List1 FnId) -> (e1, e2 : Bound Functions) -> (sigs : List FnSig) ->
                   {0 c1, c2 : Callees} ->
                   calleesFor r1 e1 sigs = Right c1 ->
                   calleesFor r2 e2 sigs = Right c2 ->
                   c1 = c2
calleesForSame r1 r2 e1 e2 sigs h1 h2 with (buildSigs e1 sigs) proof b1
  _ | Left _ = case h1 of {}
  _ | Right x1 with (buildSigs e2 sigs) proof b2
    _ | Left _ = case h2 of {}
    _ | Right x2 with (checkRoots (\fn => isJust (lookupCallee fn x1)) r1)
      _ | Left _ = case h1 of {}
      _ | Right () with (checkRoots (\fn => isJust (lookupCallee fn x2)) r2)
        _ | Left _ = case h2 of {}
        _ | Right () =
          case (h1, h2) of
            (Refl, Refl) => buildSigsSame e1 e2 sigs b1 b2

export
constructorsAt : Declarations -> Nat -> Maybe (Ranked (Ranked Ty))
constructorsAt ds sid = atId sid ds.sumFields

export
closureTable : Declarations -> ClosureTable
closureTable = (.families)

export
externalRegistry : Declarations -> RustRegistry
externalRegistry = (.externals)
