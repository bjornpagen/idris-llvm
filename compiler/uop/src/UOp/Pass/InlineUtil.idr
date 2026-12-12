-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared constants, list utilities, op classification predicates,
||| machine-checked block-op proofs, and pure `ArgPayload`/graph helpers for
||| `UOp.Pass.Inline` (100% total, zero escape hatches).
module UOp.Pass.InlineUtil

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

public export
nfMustTailBit : Bits16
nfMustTailBit = 2

public export
nfGpuKernelBit : Bits16
nfGpuKernelBit = 4

-- Pure list & small graph helpers

public export
lookupAssoc : Eq k => k -> List (k, v) -> Maybe v
lookupAssoc _ [] = Nothing
lookupAssoc k ((a, b) :: rest) = if k == a then Just b else lookupAssoc k rest

public export
nthList : Nat -> List a -> Maybe a
nthList _ [] = Nothing
nthList Z (x :: _) = Just x
nthList (S k) (_ :: xs) = nthList k xs

public export
setNth : Nat -> a -> List a -> List a
setNth _ _ [] = []
setNth Z v (_ :: xs) = v :: xs
setNth (S k) v (x :: xs) = x :: setNth k v xs

public export
spliceReplace : Nat -> List a -> List a -> List a
spliceReplace _ rep [] = rep
spliceReplace Z rep (_ :: xs) = rep ++ xs
spliceReplace (S k) rep (x :: xs) = x :: spliceReplace k rep xs

public export
removeAt : Nat -> List a -> List a
removeAt _ [] = []
removeAt Z (_ :: xs) = xs
removeAt (S k) (x :: xs) = x :: removeAt k xs

public export
splitAtN : Nat -> List a -> (List a, List a)
splitAtN Z xs = ([], xs)
splitAtN _ [] = ([], [])
splitAtN (S k) (x :: xs) =
  let (l, r) = splitAtN k xs in (x :: l, r)

public export
addUniq : Eq a => a -> List a -> List a
addUniq x xs = if elem x xs then xs else x :: xs

public export
findStmtIdx : UOpId -> List UOpId -> Maybe Nat
findStmtIdx target xs = go 0 xs
  where
    go : Nat -> List UOpId -> Maybe Nat
    go _ [] = Nothing
    go i (x :: rest) = if x == target then Just i else go (S i) rest

public export
replaceNode : UOpNode -> List UOpNode -> List UOpNode
replaceNode _ [] = []
replaceNode nd (x :: xs) =
  if x.nodeId == nd.nodeId then nd :: xs else x :: replaceNode nd xs

public export
replaceRegion : RegionNode -> List RegionNode -> List RegionNode
replaceRegion _ [] = []
replaceRegion rn (x :: xs) =
  if x.rgnId == rn.rgnId then rn :: xs else x :: replaceRegion rn xs

public export
findSumCtors : Nat -> List (Nat, List (List Ty)) -> Maybe (List (List Ty))
findSumCtors _ [] = Nothing
findSumCtors sid ((s, cs) :: rest) = if s == sid then Just cs else findSumCtors sid rest

public export
fastRootRegion : FnGraph -> Maybe RegionNode
fastRootRegion f =
  case f.regions of
    []        => Nothing
    (r0 :: _) => if r0.rgnId == f.root then Just r0 else lookupRegion f.root f.regions

-- Op classification, managed-value predicate & machine-checked structural proofs

public export
isNoClauseCrash : UOpNode -> Bool
isNoClauseCrash nd =
  nd.op == OpCrash &&
  case nd.arg of
    ArgCrash CrashNoClauseMatched _ => True
    _ => False

public export
isBlockOp : Op -> Bool
isBlockOp OpLoop        = True
isBlockOp OpRange       = True
isBlockOp OpReduce      = True
isBlockOp OpAlloc       = True
isBlockOp OpArrayBuild  = True
isBlockOp OpArrayUpdate = True
isBlockOp OpWait        = True
isBlockOp OpLambda      = True
isBlockOp OpApply       = True
isBlockOp OpMemoDelay   = True
isBlockOp OpHole        = True
isBlockOp OpFrameOp     = True
isBlockOp OpDup         = True
isBlockOp OpDrop        = True
isBlockOp OpReset       = True
isBlockOp OpReuse       = True
isBlockOp OpIsUnique    = True
isBlockOp _             = False

||| Machine-checked invariant: `OpGuard` is never a blocking op (Guard is a leaf
||| for inlining classification so guarded tiny helpers inline cleanly).
public export
0 guardNotBlockOp : isBlockOp OpGuard = False
guardNotBlockOp = Refl

||| Machine-checked invariant: no `RolePure` op is ever classified as a block op.
public export
0 pureOpsNotBlockOp : (op : Op) -> opRole op = RolePure -> isBlockOp op = False
pureOpsNotBlockOp OpConst       _ = Refl
pureOpsNotBlockOp OpParam       _ = Refl
pureOpsNotBlockOp OpAlu         _ = Refl
pureOpsNotBlockOp OpCast        _ = Refl
pureOpsNotBlockOp OpWhere       _ = Refl
pureOpsNotBlockOp OpField       _ = Refl
pureOpsNotBlockOp OpTag         _ = Refl
pureOpsNotBlockOp OpArrayIndex  _ = Refl
pureOpsNotBlockOp OpArrayView   _ = Refl
pureOpsNotBlockOp OpJoin        Refl impossible
pureOpsNotBlockOp OpJump        Refl impossible
pureOpsNotBlockOp OpSwitch      Refl impossible
pureOpsNotBlockOp OpLoop        Refl impossible
pureOpsNotBlockOp OpReturn      Refl impossible
pureOpsNotBlockOp OpGuard       Refl impossible
pureOpsNotBlockOp OpCrash       Refl impossible
pureOpsNotBlockOp OpUnreachable Refl impossible
pureOpsNotBlockOp OpCall        Refl impossible
pureOpsNotBlockOp OpTailCall    Refl impossible
pureOpsNotBlockOp OpExtCall     Refl impossible
pureOpsNotBlockOp OpCon         Refl impossible
pureOpsNotBlockOp OpLambda      Refl impossible
pureOpsNotBlockOp OpApply       Refl impossible
pureOpsNotBlockOp OpMemoDelay   Refl impossible
pureOpsNotBlockOp OpMemoForce   Refl impossible
pureOpsNotBlockOp OpArrayBuild  Refl impossible
pureOpsNotBlockOp OpRange       Refl impossible
pureOpsNotBlockOp OpReduce      Refl impossible
pureOpsNotBlockOp OpBarrier     Refl impossible
pureOpsNotBlockOp OpAlloc       Refl impossible
pureOpsNotBlockOp OpLoad        Refl impossible
pureOpsNotBlockOp OpStore       Refl impossible
pureOpsNotBlockOp OpExchange    Refl impossible
pureOpsNotBlockOp OpMma         Refl impossible
pureOpsNotBlockOp OpArrayUpdate Refl impossible
pureOpsNotBlockOp OpShuffle     Refl impossible
pureOpsNotBlockOp OpAsyncCopy   Refl impossible
pureOpsNotBlockOp OpDup         Refl impossible
pureOpsNotBlockOp OpDrop        Refl impossible
pureOpsNotBlockOp OpIsUnique    Refl impossible
pureOpsNotBlockOp OpReset       Refl impossible
pureOpsNotBlockOp OpReuse       Refl impossible
pureOpsNotBlockOp OpHole        Refl impossible
pureOpsNotBlockOp OpFrameOp     Refl impossible
pureOpsNotBlockOp OpWait        Refl impossible

public export
isCallNode : UOpNode -> Bool
isCallNode nd =
  (nd.op == OpCall || nd.op == OpTailCall) &&
  case nd.arg of
    ArgCall _ _ => True
    _           => False

startsWithStr : String -> String -> Bool
startsWithStr pref s =
  let plen = length pref
  in length s >= plen && substr 0 plen s == pref

containsSubstr : String -> String -> Bool
containsSubstr needle hay =
  let nlen = length needle
      hlen = length hay
  in if nlen == 0 then True
     else if hlen < nlen then False
     else go 0 (S (minus hlen nlen)) nlen
  where
    go : Nat -> Nat -> Nat -> Bool
    go _ Z _ = False
    go i (S rem) nlen =
      if substr i nlen hay == needle then True else go (S i) rem nlen

public export
isHelperName : String -> Bool
isHelperName n =
     startsWithStr "__idris_lam_" n
  || startsWithStr "__idris_apply_clos_" n
  || containsSubstr "_case_block_in_" n
  || containsSubstr "_with_block_in_" n

public export
isLamHelperName : String -> Bool
isLamHelperName = startsWithStr "__idris_lam_"

public export
matchConOrAtom : UOpNode -> Maybe (Nat, Nat)
matchConOrAtom nd =
  case (nd.op, nd.arg) of
    (OpCon, ArgCon sid cid mask) => if mask == 0 then Just (sid, cid) else Nothing
    (OpConst, ArgConst (CAtom sid cid)) => Just (sid, cid)
    _ => Nothing

public export
isManagedValueTy : Ty -> Bool
isManagedValueTy (TSum _)      = True
isManagedValueTy TStr          = True
isManagedValueTy TBig          = True
isManagedValueTy (TClosure _)  = True
isManagedValueTy (TMemo _)     = True
isManagedValueTy THandle       = True
isManagedValueTy (TArray _ _)  = True
isManagedValueTy (TLArray _ _) = True
isManagedValueTy (TIOArray _)  = True
isManagedValueTy TBuffer       = True
isManagedValueTy TBuilder      = True
isManagedValueTy (TProd es)    = anyM es
  where
    anyM : List Ty -> Bool
    anyM [] = False
    anyM (x :: xs) = isManagedValueTy x || anyM xs
isManagedValueTy _             = False

-- Region payload & simple graph edit helpers

public export
argChildRegions : ArgPayload -> List RegionId
argChildRegions (ArgRegion r)       = [r]
argChildRegions (ArgSwitch arms d)  = map Builtin.snd arms ++ [d]
argChildRegions (ArgWait r c)       = [r, c]
argChildRegions (ArgLambda _ r)     = [r]
argChildRegions (ArgMemoDelay _ r)  = [r]
argChildRegions (ArgArrayBuild _ r) = [r]
argChildRegions (ArgRange _ r)      = [r]
argChildRegions (ArgReduce _ r)     = [r]
argChildRegions (ArgArrayUpdate r)  = [r]
argChildRegions _                   = []

public export
remapArgPayload : (RegionId -> RegionId) -> ArgPayload -> ArgPayload
remapArgPayload f (ArgRegion r)       = ArgRegion (f r)
remapArgPayload f (ArgJump r)         = ArgJump (f r)
remapArgPayload f (ArgSwitch arms d)  = ArgSwitch (map (\(k, r) => (k, f r)) arms) (f d)
remapArgPayload f (ArgWait r c)       = ArgWait (f r) (f c)
remapArgPayload f (ArgLambda cid r)   = ArgLambda cid (f r)
remapArgPayload f (ArgMemoDelay fl r) = ArgMemoDelay fl (f r)
remapArgPayload f (ArgArrayBuild k r) = ArgArrayBuild k (f r)
remapArgPayload f (ArgRange ax r)     = ArgRange ax (f r)
remapArgPayload f (ArgReduce op r)    = ArgReduce op (f r)
remapArgPayload f (ArgArrayUpdate r)  = ArgArrayUpdate (f r)
remapArgPayload _ other               = other

public export
switchArmFor : UOpNode -> Integer -> RegionId
switchArmFor sw key =
  case sw.arg of
    ArgSwitch arms defR => findArm arms defR
    _                   => 0
  where
    findArm : List (Integer, RegionId) -> RegionId -> RegionId
    findArm [] d = d
    findArm ((k, r) :: rest) d = if k == key then r else findArm rest d

public export
addDenseNode : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> FnGraph -> (UOpId, FnGraph)
addDenseNode op fl ty home src arg fg =
  let nid = length fg.nodes
  in (nid, { nodes := fg.nodes ++ [MkUOpNode nid op fl ty home src arg] } fg)

public export
killNode : UOpId -> RegionId -> FnGraph -> FnGraph
killNode uid home fg =
  { nodes := replaceNode (MkUOpNode uid OpConst 0 TUnit home [] (ArgConst CUnit)) fg.nodes } fg

public export
replaceAllUses : UOpId -> UOpId -> FnGraph -> FnGraph
replaceAllUses oldId newId fg =
  { nodes := map (\nd => { src := map (\s => if s == oldId then newId else s) nd.src } nd) fg.nodes } fg

public export
reparentRegion : RegionId -> RegionId -> FnGraph -> FnGraph
reparentRegion oldR newR fg =
  let nds' = map (\nd => if nd.home == oldR then { home := newR } nd else nd) fg.nodes
      rgs' = map (\rn => if rn.parent == Just oldR then { parent := Just newR } rn else rn) fg.regions
  in { nodes := nds', regions := rgs' } fg

public export
demoteTailCall : UOpId -> RegionId -> Ty -> Op -> ArgPayload -> FnGraph -> FnGraph
demoteTailCall tid home callTy newTermOp newTermArg fg =
  case lookupNode tid fg.nodes of
    Nothing => fg
    Just tn =>
      let cFlags = tn.flags .&. complement nfMustTailBit
          (cid, fg1) = addDenseNode OpCall cFlags callTy home tn.src tn.arg fg
          tn' = MkUOpNode tid newTermOp 0 TUnit home [cid] newTermArg
          rgs' = case lookupRegion home fg1.regions of
                   Nothing => fg1.regions
                   Just rn => replaceRegion ({ stmts := rn.stmts ++ [cid] } rn) fg1.regions
      in { nodes := replaceNode tn' fg1.nodes, regions := rgs' } fg1
