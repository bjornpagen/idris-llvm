-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared per-edit delta accounting, effect/capture classification, list
||| utilities, and the single finite-domain cycle-detecting alias resolver.
module UOp.Pass.InlineUtil

import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedSet
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Per-edit delta accounting vector derived once at each edit site
-- (no full-module rescanning and no global weighted scalar price as authority).
public export
record EditDeltas where
  constructor MkEditDeltas
  defsRemoved   : Nat
  defsAdded     : Nat
  callsRemoved  : Nat
  callsAdded    : Nat
  allocsRemoved : Nat
  allocsAdded   : Nat
  loopsRemoved  : Nat
  loopsAdded    : Nat
  clonesCreated : Nat

public export
zeroDeltas : EditDeltas
zeroDeltas = MkEditDeltas 0 0 0 0 0 0 0 0 0

public export
addDeltas : EditDeltas -> EditDeltas -> EditDeltas
addDeltas a b = MkEditDeltas
  (a.defsRemoved + b.defsRemoved)
  (a.defsAdded + b.defsAdded)
  (a.callsRemoved + b.callsRemoved)
  (a.callsAdded + b.callsAdded)
  (a.allocsRemoved + b.allocsRemoved)
  (a.allocsAdded + b.allocsAdded)
  (a.loopsRemoved + b.loopsRemoved)
  (a.loopsAdded + b.loopsAdded)
  (a.clonesCreated + b.clonesCreated)

-- Shared capture/effect classification.
public export
data CaptureClass = PureCap | ManagedCap | LinearCap

public export
Eq CaptureClass where
  PureCap    == PureCap    = True
  ManagedCap == ManagedCap = True
  LinearCap  == LinearCap  = True
  _          == _          = False

public export
classifyCapture : (Ty, OwnershipMode) -> CaptureClass
classifyCapture (ty, mode) =
  if mode == Unique || isStrictlyLinearTy ty then LinearCap
  else if isManagedTy ty then ManagedCap
  else PureCap

-- Single finite-domain alias resolution: cycle-detecting, path-compressing
-- (including self-roots `a -> b -> c -> c`), and fail-closed on cycles,
-- bound exhaustion, or removed/non-surviving roots.
export
resolveSubstCapST : Bound Definitions -> STMap UOpId s UOpId -> STSet UOpId s ->
                    (UOpId -> ST s Bool) -> UOpId -> ST s (Maybe UOpId)
resolveSubstCapST cap subst vis survives start = go cap.size [] start
  where
    finishRoot : List UOpId -> UOpId -> ST s (Maybe UOpId)
    finishRoot path root = do
      alive <- survives root
      ifST alive
        (do forEachST path (\x => insertNatMap subst x root)
            forEachST (root :: path) (clearBitST vis)
            pure (Just root))
        (do forEachST (root :: path) (clearBitST vis)
            pure Nothing)

    go : Nat -> List UOpId -> UOpId -> ST s (Maybe UOpId)
    go Z path _ = do
      forEachST path (clearBitST vis)
      pure Nothing
    go (S k) path u = do
      False <- testBitST vis u | True => do
        forEachST path (clearBitST vis)
        pure Nothing
      setBitST vis u
      mv <- lookupNatMap subst u
      case mv of
        Nothing => finishRoot path u
        Just v  =>
          ifST (v == u)
            (finishRoot path u)
            (go k (u :: path) v)

export
resolveRemapCapST : Bound Definitions -> STMap UOpId s UOpId -> STSet UOpId s ->
                    (UOpId -> ST s Bool) -> (xs : List UOpId) -> ST s (Either UOpId (Remap xs))
resolveRemapCapST _ _ _ _ [] = pure (Right (sameSrc []))
resolveRemapCapST cap subst vis alive (x :: xs) = do
  Just rx <- resolveSubstCapST cap subst vis alive x | Nothing => pure (Left x)
  Right (Remapped rxs same) <- resolveRemapCapST cap subst vis alive xs | Left bad => pure (Left bad)
  pure (Right (Remapped (rx :: rxs) (cong S same)))

-- Module & label helpers
export
exposedRoot : List1 FnId -> FnGraph -> Bool
exposedRoot roots f = elem f.fnId roots

export
indexFnsST : UIRModule -> ST s (STMap FnId s FnGraph)
indexFnsST m = fromListNatMap m.nextFn (map (\f => (f.fnId, f)) m.fns)

export
targetsST : List UOpNode -> (FnId -> ST s ()) -> ST s ()
targetsST ns visit = forEachST ns (\n => whenJustST (directCall n) (visit . (.callee)))

export
moduleLabels : UIRModule -> SortedSet String
moduleLabels m = fromList (map (.fnName) m.fns)

export
freshLabel : SortedSet String -> String -> String
freshLabel used stem =
  if contains stem used then pick (length (SortedSet.toList used)) 1 else stem
  where
    pick : Nat -> Nat -> String
    pick Z k = stem ++ "_" ++ show k
    pick (S rest) k =
      let label = stem ++ "_" ++ show k
      in if contains label used then pick rest (S k) else label

-- List & region helpers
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
removeAt : Nat -> List a -> List a
removeAt _ [] = []
removeAt Z (_ :: xs) = xs
removeAt (S k) (x :: xs) = x :: removeAt k xs

public export
extentLiteralVal : UOpNode -> Maybe Integer
extentLiteralVal nd = case nd.instr of
  InstConst (CBits W64 Signed raw) => Just (interpBits W64 Signed raw)
  _ => Nothing

export
appendRegion : RegionNode -> RegionNode -> RegionNode
appendRegion a b =
  let shift = length a.stmts
      ds = a.decls ++ map (\(i, k) => (shift + i, k)) b.decls
  in { stmts := a.stmts ++ b.stmts, decls := ds, term := b.term } a

export
splitAtStatement : Nat -> RegionNode -> (RegionNode, RegionNode)
splitAtStatement i r =
  let (before, rest) = splitAt i r.stmts
      (left, right) = span (\(j, _) => j <= i) r.decls
  in ({ stmts := before, decls := left } r,
      { stmts := drop 1 rest, decls := map (\(j, k) => (minus j (S i), k)) right } r)

export
spliceRegion : Nat -> RegionNode -> RegionNode -> RegionNode
spliceRegion i middle r =
  let (before, after) = splitAtStatement i r
  in appendRegion before (appendRegion middle after)

public export
freshArgs : Bound Definitions -> List (Ty, OwnershipMode) -> List BlockArg
freshArgs _ [] = []
freshArgs end ((t, m) :: rest) =
  let (u, next) = allot end
  in MkBlockArg u t m :: freshArgs next rest

public export
filterListST : (a -> ST s Bool) -> List a -> ST s (List a)
filterListST p xs = map reverse $ foldListST
  (\acc, x => map (\k => if k then x :: acc else acc) (p x)) [] xs

public export
findStmtIdx : UOpId -> List UOpId -> Maybe Nat
findStmtIdx target = go 0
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

public export
isNoClauseCrash : UOpNode -> Bool
isNoClauseCrash nd = case nd.instr of
  InstCrash CrashNoClauseMatched _ => True
  _ => False

public export
isBlockOp : Op -> Bool
isBlockOp op = elem op
  [ OpRange, OpReduce, OpAlloc, OpArrayBuild, OpArrayUpdate, OpLambda, OpApply
  , OpMemoDelay, OpHole, OpFrameOp, OpDup, OpDrop, OpReset, OpReuse, OpIsUnique, OpSync ]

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

export
independentValue : Ty -> Bool
independentValue ty = not (isManagedTy ty || isStrictlyLinearTy ty)

export
switchConstKey : UOpNode -> Maybe Integer
switchConstKey nd = case nd.instr of
  InstConst c => switchKey c
  _ => Nothing

public export
mkUnitTombstoneNode : UOpId -> RegionId -> UOpNode
mkUnitTombstoneNode nid home = (mkPureNode nid TUnit home [] (InstConst CUnit)).node

public export
demoteTailCall : UOpNode -> RegionId -> FnGraph -> FnGraph
demoteTailCall tn home fg = case tn.instr of
  InstTailCall fn =>
    let cid = fst (allot (definitionCapacity fg))
        call = (mkStmtNode cid fg.retTy home tn.src (InstCall fn) {result = Refl}).node
        tn' = (mkTermNode tn.nodeId home [cid] InstReturn).node
        rgs' = maybe fg.regions (\rn => replaceRegion ({ stmts := rn.stmts ++ [cid] } rn) fg.regions)
                     (lookupRegion home fg.regions)
    in { nodes := replaceNode tn' (fg.nodes ++ [call]), regions := rgs' } fg
  _ => fg

-- ---------------------------------------------------------------------------
-- Canonical specialization keys and positional slot origins (HQ 06:30 / 06:37).
-- ---------------------------------------------------------------------------

public export
OrigConId : Type
OrigConId = (FnId, UOpId)

public export
data SpecPat : Type where
  PAny  : SpecPat
  PCtor : (sid : Nat) -> (cid : Nat) -> (fields : List SpecPat) -> SpecPat

mutual
  public export
  eqPat : SpecPat -> SpecPat -> Bool
  eqPat PAny PAny = True
  eqPat (PCtor s1 c1 fs1) (PCtor s2 c2 fs2) = s1 == s2 && c1 == c2 && eqPats fs1 fs2
  eqPat _ _ = False

  public export
  eqPats : List SpecPat -> List SpecPat -> Bool
  eqPats [] [] = True
  eqPats (x :: xs) (y :: ys) = eqPat x y && eqPats xs ys
  eqPats _ _ = False

mutual
  public export
  cmpPat : SpecPat -> SpecPat -> Ordering
  cmpPat PAny PAny = EQ
  cmpPat PAny (PCtor _ _ _) = LT
  cmpPat (PCtor _ _ _) PAny = GT
  cmpPat (PCtor s1 c1 fs1) (PCtor s2 c2 fs2) =
    case compare s1 s2 of
      EQ => case compare c1 c2 of
        EQ => cmpPats fs1 fs2
        o => o
      o => o

  public export
  cmpPats : List SpecPat -> List SpecPat -> Ordering
  cmpPats [] [] = EQ
  cmpPats [] (_ :: _) = LT
  cmpPats (_ :: _) [] = GT
  cmpPats (x :: xs) (y :: ys) =
    case cmpPat x y of
      EQ => cmpPats xs ys
      o => o

public export
Eq SpecPat where
  (==) = eqPat

public export
Ord SpecPat where
  compare = cmpPat

mutual
  public export
  decEqPat : (x, y : SpecPat) -> Dec (x = y)
  decEqPat PAny PAny = Yes Refl
  decEqPat PAny (PCtor _ _ _) = No (\case Refl impossible)
  decEqPat (PCtor _ _ _) PAny = No (\case Refl impossible)
  decEqPat (PCtor s1 c1 fs1) (PCtor s2 c2 fs2) =
    case decEq s1 s2 of
      No contra => No (\case Refl => contra Refl)
      Yes Refl => case decEq c1 c2 of
        No contra => No (\case Refl => contra Refl)
        Yes Refl => case decEqPats fs1 fs2 of
          No contra => No (\case Refl => contra Refl)
          Yes Refl => Yes Refl

  public export
  decEqPats : (xs, ys : List SpecPat) -> Dec (xs = ys)
  decEqPats [] [] = Yes Refl
  decEqPats [] (_ :: _) = No (\case Refl impossible)
  decEqPats (_ :: _) [] = No (\case Refl impossible)
  decEqPats (x :: xs) (y :: ys) =
    case decEqPat x y of
      No contra => No (\eq => contra (fst (consInjective eq)))
      Yes Refl => case decEqPats xs ys of
        No contra => No (\eq => contra (snd (consInjective eq)))
        Yes Refl => Yes Refl

public export
DecEq SpecPat where
  decEq = decEqPat

public export
FormalPath : Type
FormalPath = (Nat, List Nat)

public export
SpecKey : Type
SpecKey = (FnId, List SpecPat)

public export
InlineKey : Type
InlineKey = (SpecKey, SpecKey, Maybe Nat)

-- Positional slot origins: exact length = length root.args, never keyed by UOpId,
-- so compaction/renumbering (`compactInlineMap` / `normalizeDenseIds`) preserves
-- every slot identity without needing a separate UOpId map for formals.
public export
record SpecOrigin where
  constructor MkSpecOrigin
  origFn    : FnId
  pat       : List SpecPat
  slotPaths : List (FormalPath, List OrigConId)

public export
baseSlotPaths : Nat -> Nat -> List (FormalPath, List OrigConId)
baseSlotPaths _ Z = []
baseSlotPaths i (S k) = ((i, []), []) :: baseSlotPaths (S i) k

public export
baseOriginOf : FnId -> Nat -> SpecOrigin
baseOriginOf fn arity = MkSpecOrigin fn (replicate arity PAny) (baseSlotPaths 0 arity)

public export
originSpecKey : SpecOrigin -> SpecKey
originSpecKey o = (o.origFn, o.pat)

public export
elemOrigCon : OrigConId -> List OrigConId -> Bool
elemOrigCon _ [] = False
elemOrigCon target@(f1, u1) ((f2, u2) :: rest) =
  (f1.ordinal == f2.ordinal && u1.ordinal == u2.ordinal) || elemOrigCon target rest

public export
admitConOpening : OrigConId -> List OrigConId -> Bool
admitConOpening site ancSites = not (elemOrigCon site ancSites)

public export
setPatAt : List Nat -> SpecPat -> SpecPat -> SpecPat
setPatAt [] newPat _ = newPat
setPatAt (i :: rest) newPat (PCtor s c fs) =
  PCtor s c (go i fs)
  where
    go : Nat -> List SpecPat -> List SpecPat
    go _ [] = []
    go Z (x :: xs) = setPatAt rest newPat x :: xs
    go (S k) (x :: xs) = x :: go k xs
setPatAt _ _ p = p

public export
extendPat : List SpecPat -> FormalPath -> SpecPat -> List SpecPat
extendPat pats (oi, childPath) newPat = go oi pats
  where
    go : Nat -> List SpecPat -> List SpecPat
    go _ [] = []
    go Z (x :: xs) = setPatAt childPath newPat x :: xs
    go (S k) (x :: xs) = x :: go k xs

public export
childSlotOrigins : FormalPath -> Nat -> Nat -> List OrigConId -> List (FormalPath, List OrigConId)
childSlotOrigins _ _ Z _ = []
childSlotOrigins (oi, path) fi (S rem) ancs =
  ((oi, path ++ [fi]), ancs) :: childSlotOrigins (oi, path) (S fi) rem ancs

public export
extendSlotPositional : List (FormalPath, List OrigConId) ->
                       List (Maybe (Nat, Nat, Nat, OrigConId)) ->
                       List (FormalPath, List OrigConId)
extendSlotPositional [] _ = []
extendSlotPositional ((fp, ancs) :: rest) [] = (fp, ancs) :: extendSlotPositional rest []
extendSlotPositional ((fp, ancs) :: rest) (Nothing :: ops) =
  (fp, ancs) :: extendSlotPositional rest ops
extendSlotPositional ((fp, ancs) :: rest) (Just (_, _, arity, site) :: ops) =
  childSlotOrigins fp 0 arity (site :: ancs) ++ extendSlotPositional rest ops

public export
mergeSpecPatPositional : List SpecPat ->
                         List (FormalPath, List OrigConId) ->
                         List (Maybe (Nat, Nat, Nat, OrigConId)) ->
                         List SpecPat
mergeSpecPatPositional pats [] _ = pats
mergeSpecPatPositional pats _ [] = pats
mergeSpecPatPositional pats ((fp, _) :: rest) (Nothing :: ops) =
  mergeSpecPatPositional pats rest ops
mergeSpecPatPositional pats ((fp, _) :: rest) (Just (sid, cid, arity, _) :: ops) =
  mergeSpecPatPositional (extendPat pats fp (PCtor sid cid (replicate arity PAny))) rest ops

-- Compile-time controls moved to `UOp.Proofs.Pass.InlineUtil` (R6).
