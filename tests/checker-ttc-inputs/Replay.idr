-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Replay

import Core.TT
import Data.Buffer
import Data.Fin
import Data.List
import Data.List1
import Front.Replay
import Hash.KT128
import Libraries.Data.NatSet
import System
import System.File.Buffer
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Request
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

readBytes : String -> IO (List1 Bits8)
readBytes path = do
  Right buf <- createBufferFromFile path | Left _ => die ("cannot read " ++ path)
  n <- rawSize buf
  first :: rest <- gather buf (cast n) [] | [] => die ("empty input " ++ path)
  pure (first ::: rest)
  where
    gather : Buffer -> Nat -> List Bits8 -> IO (List Bits8)
    gather _ Z acc = pure acc
    gather buf (S i) acc = do
      byte <- getBits8 buf (cast i)
      gather buf i (byte :: acc)

-- Manufacture independent sessions so the same integer can denote different
-- identifiers, and the same identifier can have two different integers.
ident : String -> Ident
ident text = fst (internIn text seeded)

namespaceOf : String -> Namespace
namespaceOf n = unsafeFoldNamespace [ident n]

named : String -> Name
named n = NS (namespaceOf "Cells") (UN (Basic (ident n)))

cell : ClosedTerm
cell = Ref EmptyFC (TyCon 0) (named "Cell")

-- The numerical type and ownership of both fields deliberately coincide.
two : ClosedTerm
two = Bind EmptyFC (UN (Basic (ident "x"))) (Pi EmptyFC RigW Explicit (PrimVal EmptyFC (PrT Bits64Type)))
     (Bind EmptyFC (UN (Basic (ident "y"))) (Pi EmptyFC RigW Explicit (PrimVal EmptyFC (PrT Bits64Type)))
       (Ref EmptyFC (TyCon 0) (named "Cell")))

receiver : RigCount -> PiInfo ClosedTerm -> ClosedTerm -> ClosedTerm
receiver rig info arg = Bind EmptyFC (UN (Basic (ident "self"))) (Pi EmptyFC rig info arg)
                         (PrimVal EmptyFC (PrT Bits64Type))

signature : String -> ClosedTerm -> Signature
signature n t = MkSignature (named n) t RigW NatSet.empty

word : Ty
word = TInt W64 Unsigned

body : Nat -> UIRModule
body result =
  let f = MkFnGraph "project" word 0 [(mkTermNode 2 0 [result] InstReturn).node]
            [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 word Borrow, MkBlockArg 1 word Borrow] [] [] 2]
  in MkUIRModule f.fnName [] [] [f]

slots : List Nat -> Realization
slots positions = MkRealization (signature "Pair" two) (map (\i => (i, word, Owned)) positions)

record Inputs where
  constructor Loaded
  pkg, ownerBytes, proofBytes, revisedProof : List1 Bits8

-- This arbitrary value is held fixed across mutations. It is never evidence
-- that any of the images was produced from an authentic set of inputs.
claim : Digest
claim = fromWordsLE 1 2 3 4

observations : Inputs -> Observation
observations f =
  let moduleId = \s => unsafeFoldModuleIdent [ident s, ident "Concurrent"]
      a = MkImage (moduleId "Parallel") f.pkg claim f.ownerBytes
      dep = MkImage (moduleId "Partition") f.pkg claim f.proofBytes
  in Observe 1_2026_12_19_00 1 (TgtMac MacHost) a (signature "MkCell" two)
       [slots [0,1]] (signature "first" (receiver Rig1 Explicit cell)) Unique [dep]
       (signature "run" two) (AtHome (named "scope") 1 FZ) (body 0)

agree : String -> Observation -> Observation -> IO ()
agree label a b = do
  Right () <- pure (compareInputs a b) | Left _ => die ("unexpected invalidation " ++ label)
  putStrLn ("equal " ++ label)

differ : String -> Observation -> Observation -> IO ()
differ label a b = do
  Left _ <- pure (compareInputs a b) | Right _ => die ("missed change " ++ label)
  putStrLn ("rejected " ++ label)

-- Exhaust every length 0..3 list of positions in {0,1,2}. The sole matching
-- assignment is [0,1]. Only it and [1,0] are bijective on a two-field cell.
orders : Nat -> List (List Nat)
orders Z = [[]]
orders (S k) = [x :: xs | x <- [0,1,2], xs <- orders k]

checkSlots : Observation -> IO ()
checkSlots base = do
  let all = concatMap orders [0,1,2,3]
  for_ all $ \xs => do
    let other = {realizations := [slots xs]} base
    case (xs, compareInputs base other) of
      ([0,1], Right ()) => pure ()
      ([1,0], Left FieldOrder) => agree "reordered physical facts after rebuild" other other
      (_, Left FieldCoverage) =>
        if xs == [0,1] || xs == [1,0] then die "missed bijection" else pure ()
      _ => die ("bad disposition for " ++ show xs)
  putStrLn ("slot assignments " ++ show (length all))

requests : Observation -> IO ()
requests base = do
  let hw = targetAppleHost
      req = encodeRequestHeader hw "B" base.graph ++ concatMap encodeFnBody base.graph.fns
  Right _ <- pure (verifyModule PhPreDefunc noImports base.graph) | _ => die "invalid UIR"
  Right (_, m) <- pure (decodeRequest hw req) | _ => die "base decoder rejected UIRQ"
  True <- pure (m == base.graph) | _ => die "changed UIR"
  MissingEvidence 17 <- pure (inspectRequest hw req) | _ => die "missed stale UIRQ"
  InvalidRequest (ErrTargetMismatch _ _ _) <- pure (inspectRequest targetWasm64 req)
    | _ => die "accepted wrong target"
  InvalidRequest _ <- pure (inspectRequest hw (req ++ [0])) | _ => die "accepted trailing byte"
  putStrLn ("base verified and decoded, stale for replay " ++ show req)

main : IO ()
main = do
  [_, descriptor, ownerPath, proofPath, changedPath] <- getArgs
    | _ => die "expected package descriptor, owner TTC, proof TTC and proof-only revision TTC"
  files <- [| Loaded (readBytes descriptor) (readBytes ownerPath)
                     (readBytes proofPath) (readBytes changedPath) |]
  putStrLn ("descriptor, owner, original proof, changed proof bytes " ++
    show (map (length . forget) [files.pkg, files.ownerBytes, files.proofBytes, files.revisedProof]))
  let a = observations files
  [p] <- pure a.proofs | _ => die "missing input"
  let changed = {payload := files.revisedProof} p
      updated = {proofs := [changed]} a
      test = differ "stale proof" a
  agree "same inputs" a (observations files)
  Left ProofClosure <- pure (compareInputs a updated) | _ => die "missed proof-only change"
  test updated
  agree "new proof on both sides" updated updated
  differ "missing proof" a ({proofs := []} a)
  differ "duplicate proof" a ({proofs := [p,p]} a)
  differ "ambiguous proof" a ({proofs := [changed,p]} a)
  differ "missing realization" a ({realizations := []} a)
  differ "duplicate realization" a ({realizations := [slots [0,1],slots [0,1]]} a)
  differ "ambiguous realization" a ({realizations := [slots [1,0],slots [0,1]]} a)
  checkSlots a
  let first ::: rest = a.owner.payload
      forged = {owner.payload := (first + 1) ::: rest} a
  True <- pure (forged.owner.inputDigest == a.owner.inputDigest) | _ => die "not same claim"
  Left Artifact <- pure (compareInputs a forged) | _ => die "accepted transplanted digest"
  differ "forged bytes under same digest" a forged
  differ "digest changed alone" a ({owner.inputDigest := fromWordsLE 1 2 3 5} a)
  differ "package" a ({owner.descriptor := p.payload} a)
  differ "module" a ({owner.origin := p.origin} a)
  differ "TTC" a ({ttcFormat := 2_025_081_600} a)
  differ "key schema" a ({keyFormat := 0} a)
  differ "carrier" a ({realizations := [{carrier.full := named "Reversed"} (slots [0,1])]} a)
  differ "declaration quantity" a ({cons.quantity := Rig0} a)
  differ "receiver 1 to omega" a ({method.ty := receiver RigW Explicit cell} a)
  differ "receiver 1 to 0" a ({method.ty := receiver Rig0 Explicit cell} a)
  differ "receiver implicit" a ({method.ty := receiver Rig1 Implicit cell} a)
  differ "receiver ownership" a ({receiving := Borrow} a)
  let altered = Ref EmptyFC (TyCon 1) (named "Cell")
  True <- pure (eqTerm cell altered) | _ => die "control did not reach weak comparator"
  differ "reference kind same checker equality" a ({method.ty := receiver Rig1 Explicit altered} a)
  let rename = named "other"
  True <- pure (a.method.full == rename) | _ => die "different test indices"
  differ "same session indices different texts" a ({method.full := rename} a)
  let (_, fresh) = internIn "reserve" seeded
      later = NS (namespaceOf "Cells") (UN (Basic (fst (internIn "first" fresh))))
  False <- pure (later == a.method.full) | _ => die "expected relocated index"
  agree "same component texts different session indices" a ({method.full := later} a)
  differ "root" a ({root.full := named "otherRoot"} a)
  differ "logical only" a ({required := LocalOnly} a)
  differ "width" a ({required := AtHome (named "scope") 2 FZ} a)
  differ "home" a ({required := AtHome (named "scope") 1 (FS FZ)} a)
  differ "domain" a ({required := AtHome (named "foreign") 1 FZ} a)
  differ "graph" a ({graph := body 1} a)
  let profiles = mapMaybe concreteTargetFromCode (map cast [0..255])
  for_ profiles $ \t => case (t, compareInputs a ({target := t} a)) of
    (TgtMac MacHost, Right ()) => pure ()
    (TgtMac MacHost, Left _) => die "same target"
    (_, Left Hardware) => pure ()
    _ => die "different target"
  putStrLn ("concrete targets " ++ show (length profiles))
  requests a
