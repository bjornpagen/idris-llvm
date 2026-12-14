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
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

public export
nfMustTailBit : Bits16
nfMustTailBit = 2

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
      after = case rest of [] => []; _ :: xs => xs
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
freshArgs n ((t, m) :: rest) = MkBlockArg n 0 t m :: freshArgs (S n) rest

public export
mapListST : (a -> ST s b) -> List a -> ST s (List b)
mapListST _ [] = pure []
mapListST f xs = do
  acc <- newSTRef (the (List b) [])
  forEachST xs (\x => do y <- f x; modifySTRef acc (y ::))
  rev <- readSTRef acc
  pure (reverse rev)

public export
filterListST : (a -> ST s Bool) -> List a -> ST s (List a)
filterListST _ [] = pure []
filterListST p xs = do
  acc <- newSTRef (the (List a) [])
  forEachST xs (\x => do keep <- p x; whenST keep (modifySTRef acc (x ::)))
  rev <- readSTRef acc
  pure (reverse rev)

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
pureOpsNotBlockOp OpAlu         _ = Refl
pureOpsNotBlockOp OpCast        _ = Refl
pureOpsNotBlockOp OpWhere       _ = Refl
pureOpsNotBlockOp OpField       Refl impossible
pureOpsNotBlockOp OpTag         Refl impossible
pureOpsNotBlockOp OpArrayIndex  Refl impossible
pureOpsNotBlockOp OpArrayView   Refl impossible
pureOpsNotBlockOp OpJump        Refl impossible
pureOpsNotBlockOp OpSwitch      Refl impossible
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
pureOpsNotBlockOp OpArrayUpdate Refl impossible
pureOpsNotBlockOp OpShuffle     Refl impossible
pureOpsNotBlockOp OpDup         Refl impossible
pureOpsNotBlockOp OpDrop        Refl impossible
pureOpsNotBlockOp OpIsUnique    Refl impossible
pureOpsNotBlockOp OpReset       Refl impossible
pureOpsNotBlockOp OpReuse       Refl impossible
pureOpsNotBlockOp OpHole        Refl impossible
pureOpsNotBlockOp OpFrameOp     Refl impossible

public export
isCallNode : UOpNode -> Bool
isCallNode nd = case nd.instr of
  InstCall _ _ => True
  InstTailCall _ _ => True
  _ => False

public export
retargetCall : UOpNode -> Nat -> String -> List UOpId -> UOpNode
retargetCall nd idx nm args = case nd.instr of
  InstCall _ _     => (mkStmtNode nd.nodeId nd.flags nd.ty nd.home args (InstCall idx nm)).node
  InstTailCall _ _ => (mkTermNode nd.nodeId nd.flags nd.ty nd.home args (InstTailCall idx nm)).node
  _                => nd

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

-- A payload denotes a fixed-width bit pattern. Keys denote the resulting
-- mathematical value, including the sign of the scrutinee.
export
switchConstKey : UOpNode -> Maybe Integer
switchConstKey nd = case nd.instr of
  InstConst (CBits w s raw) => Just (interpBits w s raw)
  InstConst (CBool b) => Just (if b then 1 else 0)
  InstConst (CChar c) => Just (cast (ord c))
  _ => Nothing

public export
lookupSwitchArm : List (Integer, RegionId) -> RegionId -> Integer -> RegionId
lookupSwitchArm arms defR key = fromMaybe defR (Data.List.lookup key arms)

public export
switchArmFor : UOpNode -> Integer -> RegionId
switchArmFor sw key =
  case sw.instr of
    InstSwitch arms defR => lookupSwitchArm arms defR key
    _                    => 0

||| Role-checked `InstConst CUnit` tombstone replacing a dead/eliminated node
||| while preserving dense ID stability prior to DCE compaction.
public export
mkUnitTombstoneNode : UOpId -> RegionId -> UOpNode
mkUnitTombstoneNode nid home = (mkPureNode nid 0 TUnit home [] (InstConst CUnit)).node

||| Role- and trust-checked node reconstruction for cloning/remapping passes.
public export
rebuildNodeChecked : UOpId -> Bits16 -> Ty -> RegionId -> List UOpId -> Instruction -> Maybe UOpNode
rebuildNodeChecked nid fl ty home srcs ins with (opRole (instructionOp ins)) proof roleEq
  _ | RolePure  = Just (mkPureNode nid fl ty home srcs ins {ok = roleEq}).node
  _ | RoleStmt  = Just (mkStmtNode nid fl ty home srcs ins {ok = roleEq}).node
  _ | RoleTerm with (exitAllowed ins) proof admitted
    _ | False = Nothing
    _ | True  = Just (mkTermNode nid fl ty home srcs ins {ok = roleEq} {trOk = rewrite admitted in ()}).node

public export
addDenseStmtNode : Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                   {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
                   FnGraph -> (UOpId, FnGraph)
addDenseStmtNode fl ty home src ins {ok} fg =
  let nid = definitionCapacity fg
      nd  = (mkStmtNode nid fl ty home src ins {ok}).node
  in (nid, { nodes := fg.nodes ++ [nd] } fg)

public export
addDenseTermNode : Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                   {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
                   {auto 0 trOk : InstTrustedUnreachable ins} ->
                   FnGraph -> (UOpId, FnGraph)
addDenseTermNode fl ty home src ins {ok} {trOk} fg =
  let nid = definitionCapacity fg
      nd  = (mkTermNode nid fl ty home src ins {ok} {trOk}).node
  in (nid, { nodes := fg.nodes ++ [nd] } fg)

public export
demoteTailCall : UOpNode -> RegionId -> FnGraph -> FnGraph
demoteTailCall tn home fg =
  case tn.instr of
    InstTailCall idx nm =>
      let cFlags = tn.flags .&. complement nfMustTailBit
          (cid, fg1) = addDenseStmtNode cFlags fg.retTy home tn.src (InstCall idx nm) fg
          tn' = (mkTermNode tn.nodeId 0 TUnit home [cid] InstReturn).node
          rgs' = case lookupRegion home fg1.regions of
                   Nothing => fg1.regions
                   Just rn => replaceRegion ({ stmts := rn.stmts ++ [cid] } rn) fg1.regions
      in { nodes := replaceNode tn' fg1.nodes, regions := rgs' } fg1
    _ => fg
