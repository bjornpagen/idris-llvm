-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Replay

import Core.Binary
import Core.BuildKey
import Core.Context
import Core.Core
import Core.TT
import Data.Buffer
import Data.Fin
import Data.List
import Data.List1
import Front.Replay
import Libraries.Data.NatSet
import Libraries.Utils.Binary
import System
import System.File.Error
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Request
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

bytes : Binary -> IO (List1 Bits8)
bytes file = do
  first :: rest <- traverse (getBits8 file.buf) [0 .. file.used - 1] | [] => die "empty image"
  pure (first ::: rest)

-- Deliberately use independent name tables. Same integers, distinct texts.
ident : String -> Ident
ident text = fst (internIn text seeded)

load : String -> String -> String -> IO Image
load name desc path = do
  Right file <- readFromFile path | _ => die path
  Right pkg <- readFromFile desc | _ => die desc
  let verify : Core (Maybe (CheckedTTC TTCHead ModuleFile))
      verify = do ids <- newRef Interned !(coreLift seededSession)
                  verifyTTCSource ids (InSession path file)
  Just checked <- coreRun verify (const (die path)) pure | _ => die ("invalid TTC " ++ path)
  let hd = ttcHead checked
  pure (MkImage (unsafeFoldModuleIdent [ident name]) !(bytes pkg)
                hd.headKey hd.headDepDigests !(bytes file))

named : String -> String -> Name
named ns n = NS (unsafeFoldNamespace [ident ns]) (UN (Basic (ident n)))

family : ClosedTerm
family = Ref EmptyFC (TyCon 2) (named "Sequence" "Packet")

carrier : ClosedTerm
carrier = Ref EmptyFC (TyCon 1) (named "Prelude" "List")

arrow : RigCount -> PiInfo ClosedTerm -> ClosedTerm -> ClosedTerm -> ClosedTerm
arrow q info t u = Bind EmptyFC (UN (Basic (ident "x"))) (Pi EmptyFC q info t) (weaken u)

signature : String -> String -> ClosedTerm -> Signature
signature ns n t = MkSignature (named ns n) t RigW NatSet.empty

-- Physical order stays head then tail even when logical positions move.
slots : List Nat -> Realization
slots positions = MkRealization (signature "Prelude" "List" carrier)
                     (zipWith (\i,t => (i,t,Owned)) positions [TChar,TSum 0,TChar])

fixture : Image -> Image -> Evidence
fixture b a =
  let char = PrimVal EmptyFC (PrT CharType)
      fn = arrow RigW Explicit
  in RoundTrip ttcVersion buildKeySchemaVersion (TgtMac MacHost) b [a]
       (signature "Sequence" "Cons" (fn char (fn family family)))
       (signature "Sequence" "remember" (fn carrier family))
       (signature "Sequence" "forget" (fn family carrier))
       (signature "Bridge" "boundary" (fn carrier carrier))
       [slots [0,1]] Owned Transfer pureEff LocalOnly (identity Owned)

agree : Evidence -> Evidence -> IO ()
agree a b = do
  Right () <- pure (compareInputs a b) | _ => die "unexpected invalidation"
  Right bytes <- pure (requestKey a) | _ => die "missing key"
  either (const (die "stale after rebuild")) pure (replay b bytes)

differ : Evidence -> String -> Evidence -> IO ()
differ a label b = do
  Left _ <- pure (compareInputs a b) | _ => die ("accepted " ++ label)
  Right old <- pure (requestKey a) | _ => die "bad baseline"
  Left _ <- pure (replay b old) | _ => die ("reused " ++ label)
  putStrLn ("rejected " ++ label)

orders : Nat -> List (List Nat)
orders Z = [[]]
orders (S k) = [x :: xs | x <- [0,1,2], xs <- orders k]

checkSlots : Evidence -> IO ()
checkSlots base = do
  False <- pure (field (0,TChar,Owned) == field (1,TChar,Owned)) | _ => die "collapsed equal fields"
  let all = concatMap orders [0,1,2,3]
  for_ all $ \xs => do
    let other = {realizations := [slots xs]} base
    case (xs, compareInputs base other) of
      ([0,1], Right ()) => pure ()
      ([1,0], Left FieldOrder) => agree other other
      (_, Left FieldCoverage) =>
        if xs == [0,1] || xs == [1,0] then die "missed bijection" else pure ()
      _ => die ("bad disposition for " ++ show xs)
  putStrLn ("slot assignments " ++ show (length all))

requests : Evidence -> IO ()
requests base = do
  let hw = targetAppleHost
      req = encodeRequestHeader hw "B" base.graph ++ concatMap encodeFnBody base.graph.fns
  Right _ <- pure (verifyModule PhPreDefunc noImports base.graph) | _ => die "invalid UIR"
  Right (_, m) <- pure (decodeRequest hw req) | _ => die "base decoder rejected UIRQ"
  True <- pure (m == base.graph) | _ => die "changed UIR"
  Left (ErrTargetMismatch _ _ _) <- pure (decodeRequest targetWasm64 req) | _ => die "target"
  Left _ <- pure (decodeRequest hw (req ++ [0])) | _ => die "trailing byte"
  Right key <- pure (requestKey base) | _ => die "key"
  Left _ <- pure (decodeRequest hw key) | _ => die "evidence treated as executable"
  Left _ <- pure (decodeRequest hw (take 4 req ++ [17] ++ drop 5 req)) | _ => die "obsolete UIRQ"
  for_ allGpuProfiles $ \p => do
    let device = gpuProfileTarget p
        packet = encodeRequestHeader device "B" base.graph ++ concatMap encodeFnBody base.graph.fns
    Right _ <- pure (decodeRequest device packet) | _ => die "GPU request refused"
    for_ (the (List Nat) [0..255]) $ \n => do
      let b : Bits8 = cast n
      case decodeRequest device (take 6 packet ++ [b] ++ drop 7 packet) of
        Right _ => unless (b == gpuProfileCode p) (die "foreign GPU profile accepted")
        Left (ErrProfileMismatch expected actual) =>
          unless (expected == p && actual == b && b /= gpuProfileCode p) (die "wrong profile refusal")
        _ => die "profile byte was not checked before payload"
  for_ [req, take 6 key, take 5 key ++ drop 6 key, key ++ [0], key ++ key,
        take 4 key ++ [17] ++ drop 5 key, take 5 key ++ [255] ++ drop 6 key] $ \bad => do
    Left _ <- pure (replay base bad) | _ => die "accepted foreign wire"
    pure ()
  putStrLn "request version, target, truncation and framing"

main : IO ()
main = do
  [_, b, aPkg, ownerPath, proofPath, changedPath, rebuilt] <- getArgs
    | _ => die "expected B and A descriptors, original B A and revised A B interfaces"
  owner <- load "Bridge" b ownerPath
  p <- load "Sequence" aPkg proofPath
  changed <- load "Sequence" aPkg changedPath
  freshOwner <- load "Bridge" b rebuilt
  let a = fixture owner p
      updated = fixture owner changed
      reject = differ a
  agree a (fixture owner p)
  Left ProofClosure <- pure (compareInputs a updated) | _ => die "missed proof-only change"
  Right _ <- pure (physical updated) | _ => die "proof became ABI"
  reject "stale proof" updated
  Left ProofClosure <- pure (requestKey updated) | _ => die "stale edge accepted twice"
  agree (fixture freshOwner changed) (fixture freshOwner changed)
  reject "missing proof" ({proofs := []} a)
  reject "duplicate proof" ({proofs := [p,p]} a)
  reject "ambiguous proof" ({proofs := [changed,p]} a)
  reject "self edge" ({proofs := [owner]} a)
  reject "missing realization" ({realizations := []} a)
  reject "duplicate realization" ({realizations := [slots [0,1],slots [0,1]]} a)
  reject "ambiguous realization" ({realizations := [slots [1,0],slots [0,1]]} a)
  checkSlots a
  let first ::: rest = a.owner.payload
      forged = {owner.payload := (first + 1) ::: rest} a
  True <- pure (forged.owner.inputDigest == a.owner.inputDigest) | _ => die "not same claim"
  Left Artifact <- pure (compareInputs a forged) | _ => die "accepted transplanted digest"
  reject "forged bytes under same digest" forged
  reject "digest" ({owner.inputDigest := fromWordsLE 1 2 3 5} a)
  reject "package" ({owner.descriptor := p.payload} a)
  reject "module" ({owner.origin := p.origin} a)
  reject "TTC" ({ttcFormat := 2_025_081_600} a)
  reject "key schema" ({keyFormat := 0} a)
  reject "carrier" ({realizations := [{carrier.full := a.cons.full} (slots [0,1])]} a)
  reject "declaration quantity" ({cons.quantity := Rig0} a)
  let receiver = \q,i,t => {outOf.ty := arrow q i t carrier} a
  let linear = receiver Rig1 Explicit family
  differ linear "1 to omega" a
  differ linear "1 to 0" (receiver Rig0 Explicit family)
  reject "implicit" (receiver RigW Implicit family)
  reject "ownership" ({receiving := Borrow} a)
  reject "drop" ({release := Drop} a)
  for_ [effIO,effCrash,MkEffects False False True False False,effExit,effWait] $ \e => reject (show e) ({effects := e} a)
  let altered = Ref EmptyFC (TyCon 1) (named "Sequence" "Packet")
  True <- pure (eqTerm family altered) | _ => die "weak comparator control"
  reject "reference kind" (receiver RigW Explicit altered)
  let rename = named "Sequence" "other"
  True <- pure (a.outOf.full == rename) | _ => die "different test indices"
  reject "same interned id" ({outOf.full := rename} a)
  let (_, fresh) = internIn "reserve" seeded
      later = NS (unsafeFoldNamespace [ident "Sequence"]) (UN (Basic (fst (internIn "forget" fresh))))
  False <- pure (later == a.outOf.full) | _ => die "expected relocated index"
  agree a ({outOf.full := later} a)
  reject "root" ({root.full := rename} a)
  let scope = named "Bridge" "scope"
      demands = [AtHome scope 1 FZ, AtHome scope 2 FZ, AtHome scope 1 (FS FZ), AtHome rename 1 FZ]
  Right keys <- pure (traverse demand (LocalOnly :: demands)) | _ => die "grant"
  True <- pure (length (nub keys) == 5) | _ => die "collapsed domain, home or width"
  for_ demands $ \g => reject "unrequested grant" ({required := g} a)
  reject "graph" ({graph := identity Borrow} a)
  reject "tag layout" ({graph.sums := [(0,[[TChar,TSum 0],[]])]} a)
  reject "aliased occurrences" ({into := a.outOf} a)
  let profiles = mapMaybe concreteTargetFromCode (map cast [0..255])
  True <- pure (map concreteTargetCode profiles == map cast (the (List Nat) ([0..14] ++ [16,19,21,22,23])))
    | _ => die "wrong target inventory"
  for_ profiles $ \t => case (t, compareInputs a ({target := t} a)) of
    (TgtMac MacHost, Right ()) => pure ()
    (TgtMac MacHost, Left _) => die "same target"
    (_, Left Hardware) => reject "hardware" ({target := t} a)
    _ => die "different target"
  putStrLn ("concrete targets " ++ show (length profiles))
  requests a
