-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Compare one constructor boundary and its receiver, as observed independently
||| in the defining installation and the dependent package. This is an
||| invalidation check. Even two identical observations prove no laws.
module Front.Replay

import Core.Context.Context
import Data.Fin
import Data.List
import Data.List1
import Hash.KT128
import Libraries.Data.NatSet
import UOp.Arena
import UOp.ExtSym
import UOp.Request
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

public export
data Difference
  = Format | Hardware | Package | Declaration | Telescope | Quantity
  | NoRealization | MultipleRealizations | FieldCoverage | FieldOrder
  | Receiver | Ownership | Root | Home | Action | Graph
  | MissingProof | DuplicateProof | AmbiguousProof | ProofClosure
  | Artifact | BuildIdentity

||| A stored input digest is only one observation. Keep the actual package
||| and interface bytes bound to the resolved module until comparison.
public export
record Image where
  constructor MkImage
  origin : ModuleIdent
  descriptor : List1 Bits8
  inputDigest : Digest
  payload : List1 Bits8

public export
record Signature where
  constructor MkSignature
  full : Name
  ty : ClosedTerm
  quantity : RigCount
  erased : NatSet

export
project : GlobalDef -> Signature
project gd = MkSignature gd.fullname gd.type gd.multiplicity gd.eraseArgs

||| Logical slots are positions in the checked telescope before erasure.
||| The list is in physical order. Equal target types cannot identify slots.
public export
record Realization where
  constructor MkRealization
  carrier : Signature
  fields : List (Nat, Ty, OwnershipMode)

||| An observed requirement has no facility handle. A worker destination
||| has a positive width and an ordinal strictly below it.
public export
data Requirement : Type where
  LocalOnly : Requirement
  AtHome : Name -> (others : Nat) -> Fin (S others) -> Requirement

public export
record Observation where
  constructor Observe
  ttcFormat : Int
  keyFormat : Bits32
  target : ConcreteTarget
  owner : Image
  cons : Signature
  realizations : List Realization
  method : Signature
  receiving : OwnershipMode
  proofs : List Image
  root : Signature
  required : Requirement
  graph : UIRModule

-- Intern numbers are local to one table. Retain component boundaries,
-- namespace order, basic vs field identity, and no display aliases.
components : ModuleIdent -> List String
components = map (.text) . unsafeUnfoldModuleIdent

sameName : Name -> Name -> Bool
sameName (NS a x) (NS b y) =
  components (nsAsModuleIdent a) == components (nsAsModuleIdent b) && sameName x y
sameName (UN (Basic x)) (UN (Basic y)) = x.text == y.text
sameName (UN (Field x)) (UN (Field y)) = x.text == y.text
sameName (UN Underscore) (UN Underscore) = True
sameName (MN x i) (MN y j) = x.text == y.text && i == j
sameName _ _ = False

sameKind : NameType -> NameType -> Bool
sameKind Func Func = True
sameKind (TyCon n) (TyCon m) = n == m
sameKind (DataCon t n) (DataCon u m) = t == u && n == m
sameKind _ _ = False

-- Compare only closed first-order telescopes. The checker's ordinary
-- conversion test intentionally ignores some reference and universe facts.
-- Refuse unresolved metas, erased placeholders and unsupported forms.
sameType : Term xs -> Term ys -> Bool
sameType (Local _ l i _) (Local _ k j _) = l == k && i == j
sameType (Ref _ a x) (Ref _ b y) = sameKind a b && sameName x y
sameType (TType _ x) (TType _ y) = sameName x y
sameType (PrimVal _ x) (PrimVal _ y) = identicalConstants x y
sameType (App _ f x) (App _ g y) = sameType f g && sameType x y
sameType (Bind _ x (Pi _ q p a) b) (Bind _ y (Pi _ r s c) d) =
  q == r && sameName x y && sameInfo p s && sameType a c && sameType b d
  where
    sameInfo : PiInfo (Term xs) -> PiInfo (Term ys) -> Bool
    sameInfo Explicit Explicit = True
    sameInfo Implicit Implicit = True
    sameInfo AutoImplicit AutoImplicit = True
    sameInfo _ _ = False
sameType _ _ = False

compareValue : Eq a => Difference -> a -> a -> Either Difference ()
compareValue problem x y = if x == y then Right () else Left problem

compareSignature : Difference -> Signature -> Signature -> Either Difference ()
compareSignature part a b = do
  True <- pure (sameName a.full b.full) | _ => Left part
  compareValue Quantity a.quantity b.quantity
  compareValue Quantity (NatSet.toList a.erased) (NatSet.toList b.erased)
  True <- pure (sameType a.ty b.ty) | _ => Left part
  Right ()

retained : NatSet -> Nat -> Term vs -> List Nat
retained es i (Bind _ _ (Pi _ q _ _) rest) =
  let tail = retained es (S i) rest in
    if q == Rig0 || NatSet.elem i es then tail else i :: tail
retained _ _ _ = []

-- One closed realization after the checker's coherence judgement. Repeated
-- records are still malformed, even where their bytes happen to agree.
unique : Observation -> Either Difference Realization
unique obs = case obs.realizations of
  [] => Left NoRealization
  [one] => do
    compareValue FieldCoverage (retained obs.cons.erased 0 obs.cons.ty)
                               (sort (map fst one.fields))
    Right one
  _ => Left MultipleRealizations

compareImage : Image -> Image -> Either Difference ()
compareImage a b = do
  compareValue Package (components a.origin) (components b.origin)
  compareValue Package a.descriptor b.descriptor
  compareValue Artifact a.payload b.payload
  compareValue BuildIdentity a.inputDigest b.inputDigest

-- The dependency relation is a set keyed by resolved module. Collecting
-- into a last-writer-wins map before checking would hide competing owners.
proofSet : List Image -> Either Difference (List Image)
proofSet [] = Left MissingProof
proofSet xs = do
  let ordered = sortBy (\a,b => compare (components a.origin) (components b.origin)) xs
  scan ordered
  Right ordered
  where
    scan : List Image -> Either Difference ()
    scan (x :: rest@(y :: _)) =
      if components x.origin == components y.origin
        then case compareImage x y of
          Right () => Left DuplicateProof
          Left _ => Left AmbiguousProof
        else scan rest
    scan _ = Right ()

compareProofs : List Image -> List Image -> Either Difference ()
compareProofs [] [] = Right ()
compareProofs (x :: xs) (y :: ys) = case compareImage x y of
  Left _ => Left ProofClosure
  Right () => compareProofs xs ys
compareProofs _ _ = Left ProofClosure

compareDemand : Requirement -> Requirement -> Either Difference ()
compareDemand LocalOnly LocalOnly = Right ()
compareDemand (AtHome d n x) (AtHome e m y) = do
  True <- pure (sameName d e) | _ => Left Home
  compareValue Home (n, finToNat x) (m, finToNat y)
compareDemand _ _ = Left Action

||| First differing input. Compare physical facts before transitive build
||| identities so a changed ABI cannot be obscured by a stale proof.
export
compareInputs : Observation -> Observation -> Either Difference ()
compareInputs a b = do
  compareValue Format (a.ttcFormat, a.keyFormat) (b.ttcFormat, b.keyFormat)
  compareValue Hardware a.target b.target
  True <- pure (sameName a.cons.full b.cons.full) | _ => Left Declaration
  compareSignature Telescope a.cons b.cons
  x <- unique a
  y <- unique b
  compareSignature Declaration x.carrier y.carrier
  compareValue FieldOrder x.fields y.fields
  compareSignature Receiver a.method b.method
  compareValue Ownership a.receiving b.receiving
  compareSignature Root a.root b.root
  compareDemand a.required b.required
  compareValue Graph (encodeModule a.graph) (encodeModule b.graph)
  ps <- proofSet a.proofs
  qs <- proofSet b.proofs
  compareProofs ps qs
  compareImage a.owner b.owner

||| No v17 request can supply the package evidence. Malformed requests
||| remain distinct from well-formed inputs that require a rebuild.
public export
data Refusal = InvalidRequest RequestError | MissingEvidence Bits8

export
inspectRequest : HwTarget -> List Bits8 -> Refusal
inspectRequest hw bytes = case decodeRequest hw bytes of
  Left err => InvalidRequest err
  Right _ => MissingEvidence wireVersion
