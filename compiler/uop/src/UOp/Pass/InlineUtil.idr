-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared constants, list utilities, op classification predicates,
||| machine-checked block-op proofs, and pure instruction/graph helpers for
||| `UOp.Pass.Inline` (100% total, zero escape hatches).
module UOp.Pass.InlineUtil

import Data.List
import Data.Maybe
import Data.SortedSet
import Linear.ST
import UOp.Arena
import UOp.Contract
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

||| Called from outside the module.
export
exposedRoot : FnId -> FnGraph -> Bool
exposedRoot entry f = f.fnId == entry || f.fnName == "idris_main" || isLibraryRoot f.fnName || isGpuKernelFn f

export
indexFnsST : UIRModule -> ST s (STMap FnId s FnGraph)
indexFnsST m = fromListNatMap m.nextFn (map (\f => (f.fnId, f)) m.fns)

||| Count every call occurrence, including tail calls inside nested regions.
export
targetsST : List UOpNode -> (FnId -> ST s ()) -> ST s ()
targetsST ns visit = forEachST ns (\n => whenJustST (directCall n) (visit . (.callee)))

||| The emitted names a module already uses. Calls go by id.
export
moduleLabels : UIRModule -> SortedSet String
moduleLabels m = fromList (map (.fnName) m.fns)

||| `stem`, or the first numbered variant that is free.
export
freshLabel : SortedSet String -> String -> String
freshLabel used stem = if contains stem used then pick (length (SortedSet.toList used)) 1 else stem
  where
    pick : Nat -> Nat -> String
    pick fuel k = let label = stem ++ "_" ++ show k in case fuel of
      Z => label
      S rest => if contains label used then pick rest (S k) else label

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
freshArgs : Bound Definitions -> List (Ty, OwnershipMode) -> List BlockArg
freshArgs _ [] = []
freshArgs end ((t, m) :: rest) = let (u, next) = allot end in MkBlockArg u t m :: freshArgs next rest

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
    InstTailCall fn =>
      let cid = fst (allot (definitionCapacity fg))
          call = (mkStmtNode cid fg.retTy home tn.src (InstCall fn) {result = Refl}).node
          tn' = (mkTermNode tn.nodeId home [cid] InstReturn).node
          rgs' = case lookupRegion home fg.regions of
                   Nothing => fg.regions
                   Just rn => replaceRegion ({ stmts := rn.stmts ++ [cid] } rn) fg.regions
      in { nodes := replaceNode tn' (fg.nodes ++ [call]), regions := rgs' } fg
    _ => fg
