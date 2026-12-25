-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared constants, list utilities, op classification predicates,
||| machine-checked block-op proofs, and pure instruction/graph helpers for
||| `UOp.Pass.Inline` (100% total, zero escape hatches).
module UOp.Pass.InlineUtil

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Pure list & small graph helpers

public export
lookupAssoc : Eq k => k -> List (k, v) -> Maybe v
lookupAssoc = lookup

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
splitAtN = splitAt

||| Preserve the first header and the second exit. Declarations at the
||| end of the first body remain before declarations opening the second.
export
appendRegion : RegionNode -> RegionNode -> RegionNode
appendRegion a b =
  let shift = length a.stmts
      ds = a.decls ++ map (\(i, k) => (shift + i, k)) b.decls
  in { stmts := a.stmts ++ b.stmts, decls := ds, term := b.term } a

||| Excise a statement, keeping preceding declarations with its prefix.
||| Both fragments retain the old header and exit until reattached.
export
splitAtStatement : Nat -> RegionNode -> (RegionNode, RegionNode)
splitAtStatement i r =
  let (before, rest) = splitAtN i r.stmts
      (left, right) = span (\(j, _) => j <= i) r.decls
      after = drop 1 rest
  in ({ stmts := before, decls := left } r,
      { stmts := after, decls := map (\(j, k) => (minus j (S i), k)) right } r)

export
spliceRegion : Nat -> RegionNode -> RegionNode -> RegionNode
spliceRegion i middle r =
  let (before, after) = splitAtStatement i r
  in appendRegion before (appendRegion middle after)

public export
freshArgs : UOpId -> List (Ty, OwnershipMode) -> List BlockArg
freshArgs _ [] = []
freshArgs n ((t, m) :: rest) = MkBlockArg n t m :: freshArgs (S n) rest

public export
filterListST : (a -> ST s Bool) -> List a -> ST s (List a)
filterListST p xs = map reverse $ foldListST
  (\acc, x => do keep <- p x; pure (if keep then x :: acc else acc)) [] xs

public export
findStmtIdx : UOpId -> List UOpId -> Maybe Nat
findStmtIdx target xs = go 0 xs
  where
    go : Nat -> List UOpId -> Maybe Nat
    go _ [] = Nothing
    go i (x :: rest) = if x == target then Just i else go (S i) rest

public export
replaceNode : UOpNode -> List UOpNode -> List UOpNode
replaceNode nd = map (\x => if x.nodeId == nd.nodeId then nd else x)

public export
replaceRegion : RegionNode -> List RegionNode -> List RegionNode
replaceRegion rn = map (\x => if x.rgnId == rn.rgnId then rn else x)

-- Op classification, managed-value predicate & machine-checked structural proofs

public export
isNoClauseCrash : UOpNode -> Bool
isNoClauseCrash nd = case nd.instr of
  InstCrash CrashNoClauseMatched _ => True
  _ => False

public export
isBlockOp : Op -> Bool
isBlockOp OpRange       = True
isBlockOp OpReduce      = True
isBlockOp OpAlloc       = True
isBlockOp OpArrayBuild  = True
isBlockOp OpArrayUpdate = True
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
isBlockOp OpSync     = True
isBlockOp _             = False

||| Machine-checked invariant: `OpGuard` is never a blocking op (Guard is a leaf
||| for inlining classification so guarded tiny helpers inline cleanly).
public export
0 guardNotBlockOp : isBlockOp OpGuard = False
guardNotBlockOp = Refl

||| Machine-checked invariant: `OpSync` is always both a blocking op and
||| a hard inline blocker (synchronization barriers never cross call boundaries).
public export
0 barrierIsBlockOp : isBlockOp OpSync = True
barrierIsBlockOp = Refl

-- The Prelude's `any` and `all` test every element and keep a frame for
-- each. A scan of a whole body stops at its answer.
public export
anyList, allList : (a -> Bool) -> List a -> Bool
anyList _ [] = False
anyList p (x :: xs) = p x || anyList p xs
allList _ [] = True
allList p (x :: xs) = p x && allList p xs

public export
isCallNode : UOpNode -> Bool
isCallNode = isJust . directCall

public export
retargetCall : UOpNode -> String -> List UOpId -> UOpNode
retargetCall nd name args = case nd.instr of
  InstCall _ => (mkStmtNode nd.nodeId nd.ty nd.home args (InstCall name)).node
  InstTailCall _ => (mkTermNode nd.nodeId nd.home args (InstTailCall name)).node
  _ => nd

public export
matchConOrAtom : UOpNode -> Maybe (Nat, Nat)
matchConOrAtom nd = case nd.instr of
  InstCon _ _ (OpenFields _ _) => Nothing
  InstCon sid cid _ => Just (sid, cid)
  InstConst (CAtom sid cid) => Just (sid, cid)
  _ => Nothing

-- Capabilities have transfer obligations even when stored in a single word.
export
independentValue : Ty -> Bool
independentValue ty = not (isManagedTy ty || isStrictlyLinearTy ty)

export
switchConstKey : UOpNode -> Maybe Integer
switchConstKey nd = case nd.instr of
  InstConst c => switchKey c
  _ => Nothing

||| Role-checked `InstConst CUnit` tombstone replacing a dead/eliminated node
||| while preserving dense ID stability prior to DCE compaction.
public export
mkUnitTombstoneNode : UOpId -> RegionId -> UOpNode
mkUnitTombstoneNode nid home = (mkPureNode nid TUnit home [] (InstConst CUnit)).node

public export
demoteTailCall : UOpNode -> RegionId -> FnGraph -> FnGraph
demoteTailCall tn home fg =
  case tn.instr of
    InstTailCall nm =>
      let cid = definitionCapacity fg
          call = (mkStmtNode cid fg.retTy home tn.src (InstCall nm) {result = Refl}).node
          tn' = (mkTermNode tn.nodeId home [cid] InstReturn).node
          rgs' = case lookupRegion home fg.regions of
                   Nothing => fg.regions
                   Just rn => replaceRegion ({ stmts := rn.stmts ++ [cid] } rn) fg.regions
      in { nodes := replaceNode tn' (fg.nodes ++ [call]), regions := rgs' } fg
    _ => fg
