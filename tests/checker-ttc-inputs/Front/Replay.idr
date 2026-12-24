-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Replay one monomorphic round trip. The fresh input must come from
||| checked declarations. Byte equality cannot establish a theorem.
module Front.Replay

import Core.Binary
import Core.BuildKey
import Core.TT
import Data.Fin
import Data.List
import Data.List1
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

public export
data Difference = Format | Hardware | Telescope | FieldCoverage | FieldOrder
                | Ambiguous | ProofClosure | Artifact | Unsafe | Graph

public export
record Image where
  constructor MkImage
  origin : ModuleIdent
  descriptor : List1 Bits8
  inputDigest : Digest
  imports : List (ModuleIdent, Digest)
  payload : List1 Bits8

public export
record Signature where
  constructor MkSignature
  full : Name
  ty : ClosedTerm
  quantity : RigCount
  erased : NatSet

public export
record Realization where
  constructor MkRealization
  carrier : Signature
  fields : List (Nat, Ty, OwnershipMode)

public export
data Requirement : Type where
  LocalOnly : Requirement
  AtHome : Name -> (others : Nat) -> Fin (S others) -> Requirement

public export
data Release = Transfer | Drop

data Discharge = Kept UOpId | Forwarded Signature UOpId

||| Old sites are the argument, inner conversion, outer conversion and
||| return, in that order. Both conversions forward the same owned input.
public export
record Evidence where
  constructor RoundTrip
  ttcFormat : Int
  keyFormat : Bits32
  target : ConcreteTarget
  owner : Image
  proofs : List Image
  cons, into, outOf, root : Signature
  realizations : List Realization
  receiving : OwnershipMode
  release : Release
  effects : Effects
  required : Requirement
  graph : UIRModule

-- The only admitted normalization. Constructor ordinal is the tag.
export
identity : OwnershipMode -> UIRModule
identity mode =
  let f = MkFnGraph "boundary" (TSum 0) 0 [(mkTermNode 1 0 [0] InstReturn).node]
            [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) mode] [] [] 1]
  in MkUIRModule f.fnName [(0, [[], [TChar, TSum 0]])] [] [f]

public export
Bytes : Type
Bytes = List Bits8

components : ModuleIdent -> Bytes
components = encodeList (encodeString . (.text)) . unsafeUnfoldModuleIdent

-- Preserve namespace segments, binder kinds and arity across intern tables.
nameKey : Name -> Either Difference Bytes
nameKey (NS n x) = map ((0 :: components (nsAsModuleIdent n)) ++) (nameKey x)
nameKey (UN (Basic x)) = Right (1 :: encodeString x.text)
nameKey (UN (Field x)) = Right (2 :: encodeString x.text)
nameKey (UN Underscore) = Right [3]
nameKey (MN x i) = Right (4 :: encodeString x.text ++ encodeInteger (cast i))
nameKey _ = Left Telescope

rig : RigCount -> Bits8
rig q = if q == Rig0 then 0 else if q == Rig1 then 1 else 2

term : Term vs -> Either Difference Bytes
term (Local _ l i _) = Right (0 :: encodeMaybe encodeBool l ++ encodeNat i)
term (Ref _ k n) = do
  x <- nameKey n
  case k of
    Func => Right (1 :: x)
    TyCon ar => Right (2 :: encodeNat ar ++ x)
    DataCon t ar => Right (3 :: encodeInteger (cast t) ++ encodeNat ar ++ x)
    _ => Left Telescope
term (App _ f x) = [| (\a,b => 4 :: a ++ b) (term f) (term x) |]
term (TType _ n) = map (5 ::) (nameKey n)
term (PrimVal _ (PrT CharType)) = Right [6]
term (Bind _ x (Pi _ q p a) b) = do
  h <- nameKey x
  i <- case p of
    Explicit => Right 0
    Implicit => Right 1
    AutoImplicit => Right 2
    _ => Left Telescope
  [| (\u,v => 7 :: rig q :: i :: h ++ u ++ v) (term a) (term b) |]
term _ = Left Telescope

sig : Signature -> Either Difference Bytes
sig s = do
  NS _ _ <- pure s.full | _ => Left Telescope
  [| (\n,t => n ++ t ++ [rig s.quantity] ++ encodeList encodeNat (NatSet.toList s.erased))
     (nameKey s.full) (term s.ty) |]

route : Discharge -> Either Difference Bytes
route (Kept i) = Right (0 :: encodeNat i)
route (Forwarded s i) = map (\def => 1 :: def ++ encodeNat i) (sig s)

retained : NatSet -> Nat -> Term vs -> List Nat
retained es i (Bind _ _ (Pi _ q _ _) rest) =
  let tail = retained es (S i) rest in
    if q == Rig0 || NatSet.elem i es then tail else i :: tail
retained _ _ _ = []

image : Image -> Bytes
image x =
  let (a,b,c,d) = toWordsLE x.inputDigest
      frame = \bs => encodeNat (length (forget bs)) ++ forget bs
  in components x.origin ++ frame x.descriptor ++ concatMap encodeBits64LE [a,b,c,d] ++ frame x.payload

owns : Image -> Signature -> Bool
owns x s = case s.full of
  NS ns _ => components x.origin == components (nsAsModuleIdent ns)
  _ => False

export
closure : Evidence -> Either Difference Bytes
closure e = do
  [p] <- pure e.proofs | _ => Left Ambiguous
  True <- pure (owns e.owner e.root && all (owns p) [e.cons,e.into,e.outOf]) | _ => Left ProofClosure
  False <- pure (components e.owner.origin == components p.origin) | _ => Left Ambiguous
  [expected] <- pure [d | (m,d) <- e.owner.imports, components m == components p.origin]
    | _ => Left ProofClosure
  True <- pure (expected == p.inputDigest) | _ => Left ProofClosure
  Right (encodeList image [e.owner,p])

export
demand : Requirement -> Either Difference Bytes
demand LocalOnly = Right [0]
demand (AtHome d n k) = map (\nm => 1 :: nm ++ encodeNat n ++ encodeNat (finToNat k)) (nameKey d)

export
field : (Nat, Ty, OwnershipMode) -> Bytes
field (i,p) = encodeNat i ++ encodeParameter p

-- Each source site has exactly one destination. Forwarding is restricted
-- to a pure, local, non-dropping identity with an exact single-return body.
export
physical : Evidence -> Either Difference Bytes
physical e = do
  True <- pure (e.ttcFormat == ttcVersion && e.keyFormat == buildKeySchemaVersion) | _ => Left Format
  [r] <- pure e.realizations | _ => Left Ambiguous
  True <- pure (retained e.cons.erased 0 e.cons.ty == sort (map fst r.fields)) | _ => Left FieldCoverage
  [(_,TChar,Owned),(_,TSum 0,Owned)] <- pure r.fields | _ => Left FieldOrder
  False <- pure (!(nameKey e.into.full) == !(nameKey e.outOf.full)) | _ => Left Ambiguous
  Transfer <- pure e.release | _ => Left Unsafe
  Owned <- pure e.receiving | _ => Left Unsafe
  True <- pure (canEliminate e.effects) | _ => Left Unsafe
  LocalOnly <- pure e.required | _ => Left Unsafe
  True <- pure (encodeModule e.graph == encodeModule (identity Owned)) | _ => Left Graph
  slots <- traverse sig [e.cons, r.carrier, e.root]
  routed <- traverse route [Kept 0, Forwarded e.into 0, Forwarded e.outOf 0, Kept 1]
  home <- demand e.required
  let abi = encodeParameter (TSum 0, e.receiving) ++ encodeTy (TSum 0)
  Right (encodeBits64LE (cast e.ttcFormat) ++ encodeBits64LE (cast e.keyFormat) ++
         concat slots ++ encodeList field r.fields ++ abi ++ [0, effectsToBits e.effects] ++
         home ++ encodeList (encodeList encodeByte) routed)

||| Canonical replay preimage for this fixture. Compare it whole, including
||| the graph. The diagnostic source path is not a cache key.
export
requestKey : Evidence -> Either Difference Bytes
requestKey e = do
  abi <- physical e
  deps <- closure e
  Right ([0x55,0x49,0x52,0x45,wireVersion,concreteTargetCode e.target] ++
         encodeList encodeByte abi ++ encodeList encodeByte deps ++ encodeModule e.graph)

export
compareInputs : Evidence -> Evidence -> Either Difference ()
compareInputs a b = do
  True <- pure (a.target == b.target) | _ => Left Hardware
  True <- pure (!(physical a) == !(physical b)) | _ => Left FieldOrder
  True <- pure (image a.owner == image b.owner) | _ => Left Artifact
  True <- pure (!(closure a) == !(closure b)) | _ => Left ProofClosure
  Right ()

export
replay : Evidence -> List Bits8 -> Either Difference ()
replay fresh bytes = do
  True <- pure (!(requestKey fresh) == bytes) | _ => Left Format
  Right ()
