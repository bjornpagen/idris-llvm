-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared per-edit delta accounting, effect/capture classification, list
||| utilities, and the single finite-domain cycle-detecting alias resolver.
module UOp.Pass.InlineUtil

import Control.WellFounded
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.STTables
import UOp.Props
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

-- Shared execution-frequency lattice and capture/effect classification.
public export
data ExecFreq = Zero | Once | Many

public export
Eq ExecFreq where
  Zero == Zero = True
  Once == Once = True
  Many == Many = True
  _    == _    = False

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

public export
isEffectfulInstr : Instruction -> Bool
isEffectfulInstr ins = case ins of
  InstLoad                      => True
  InstStore                     => True
  InstExchange _ _              => True
  InstArrayUpdate _             => True
  InstAlloc _                   => True
  InstSync _                    => True
  InstCrash _ _                 => True
  InstGuard _ _ _               => True
  InstApply                     => True
  InstCall _                    => True
  InstTailCall _                => True
  InstExtCall (RustCall _)      => True
  InstExtCall (BuiltinCall bs)  =>
    let sym = builtinExtSym bs
    in not (canEliminate sym.effects) || extSymInvalidatesHeapReads sym
  InstAlu op                    => aluRequiresNonZero op
  InstCast op                   => castNeedsFinite op
  InstShuffle _                 => True
  InstRange _ _                 => True
  InstReduce _ _ _              => True
  _                             => retainsInSlot ins || opWritesMemory (instructionOp ins) || not (canEliminate (localEffects ins))

public export
isPureTotalInstr : Instruction -> Bool
isPureTotalInstr = not . isEffectfulInstr

-- Single finite-domain alias resolution: cycle-detecting, path-compressing
-- (including self-roots `a -> b -> c -> c`), and fail-closed on cycles,
-- bound exhaustion, or removed/non-surviving roots.
export
resolveSubstCapST : Bound Definitions -> STMap UOpId s UOpId -> STSet UOpId s ->
                    (UOpId -> ST s Bool) -> UOpId -> ST s (Maybe UOpId)
resolveSubstCapST cap subst vis survives start = go cap.size [] start
  where
    clearPath : List UOpId -> ST s ()
    clearPath [] = pure ()
    clearPath (x :: xs) = do
      clearBitST vis x
      clearPath xs

    finishRoot : List UOpId -> UOpId -> ST s (Maybe UOpId)
    finishRoot path root = do
      alive <- survives root
      ifST alive
        (do forEachST path (\x => insertNatMap subst x root)
            clearPath (root :: path)
            pure (Just root))
        (do clearPath (root :: path)
            pure Nothing)

    go : Nat -> List UOpId -> UOpId -> ST s (Maybe UOpId)
    go Z path _ = do
      clearPath path
      pure Nothing
    go (S k) path u = do
      False <- testBitST vis u | True => do
        clearPath path
        pure Nothing
      setBitST vis u
      mv <- lookupNatMap subst u
      case mv of
        Nothing => finishRoot path u
        Just v  =>
          ifST (v == u)
            (finishRoot path u)
            (go k (u :: path) v)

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
splitAtN : Nat -> List a -> (List a, List a)
splitAtN = splitAt

export
appendRegion : RegionNode -> RegionNode -> RegionNode
appendRegion a b =
  let shift = length a.stmts
      ds = a.decls ++ map (\(i, k) => (shift + i, k)) b.decls
  in { stmts := a.stmts ++ b.stmts, decls := ds, term := b.term } a

export
splitAtStatement : Nat -> RegionNode -> (RegionNode, RegionNode)
splitAtStatement i r =
  let (before, rest) = splitAtN i r.stmts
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
-- Canonical specialization keys, positional slot origins, erased finite
-- universe, pigeonhole bound, and well-founded SparseTable (HQ 06:30 / 06:37).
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

public export
record ValidIn (0 xs : List a) (0 x : a) where
  constructor MkValidIn
  0 here : Elem x xs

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

-- ---------------------------------------------------------------------------
-- 100% erased (0-quantity) finite universe & constructive pigeonhole theorem.
-- Zero runtime Nat product is materialized at runtime.
-- ---------------------------------------------------------------------------

public export
0 CtorSpec : Type
CtorSpec = (Nat, Nat, Nat)

public export
0 allListsOf : Nat -> List a -> List (List a)
allListsOf Z _ = [[]]
allListsOf (S n) xs = concatMap (\x => map (x ::) (allListsOf n xs)) xs

public export
0 allSpecPats : (depth : Nat) -> List CtorSpec -> List SpecPat
allSpecPats Z _ = [PAny]
allSpecPats (S d) cs =
  PAny :: concatMap (\(s, c, ar) => map (PCtor s c) (allListsOf ar (allSpecPats d cs))) cs

public export
0 allSpecKeys : List (FnId, Nat) -> List CtorSpec -> (depth : Nat) -> List SpecKey
allSpecKeys fns cs d = concatMap (\(fn, ar) => map (fn,) (allListsOf ar (allSpecPats d cs))) fns

public export
0 allInlineKeys : List SpecKey -> List (Maybe Nat) -> List InlineKey
allInlineKeys keys arms =
  concatMap (\c => concatMap (\g => map (\a => (c, g, a)) arms) keys) keys

public export
data ValidSpecPat : (depth : Nat) -> List CtorSpec -> SpecPat -> Type where
  VPAny  : ValidSpecPat d cs PAny
  VPCtor : (0 inCs : Elem (s, c, length fs) cs) ->
           (0 okFs : All (ValidSpecPat d cs) fs) ->
           ValidSpecPat (S d) cs (PCtor s c fs)

0 elemAppendLeft : Elem x xs -> Elem x (xs ++ ys)
elemAppendLeft Here = Here
elemAppendLeft (There p) = There (elemAppendLeft p)

0 elemAppendRight : (xs : List a) -> Elem x ys -> Elem x (xs ++ ys)
elemAppendRight [] p = p
elemAppendRight (_ :: xs) p = There (elemAppendRight xs p)

0 elemConcatMap : {0 f : a -> List b} -> Elem x xs -> Elem y (f x) -> Elem y (concatMap f xs)
elemConcatMap Here py = elemAppendLeft py
elemConcatMap {f} (There px) py = elemAppendRight (f _) (elemConcatMap px py)

0 memAllListsOf : {0 xs : List a} -> All (\x => Elem x u) xs -> Elem xs (allListsOf (length xs) u)
memAllListsOf [] = Here
memAllListsOf {xs = x :: xs} (px :: pxs) = elemConcatMap px (elemMap (x ::) (memAllListsOf pxs))

0 memAllSpecPats : {0 p : SpecPat} -> ValidSpecPat d cs p -> Elem p (allSpecPats d cs)
memAllSpecPats {d = Z} VPAny = Here
memAllSpecPats {d = S _} VPAny = Here
memAllSpecPats {d = S d} {cs} (VPCtor inCs okFs) =
  There (elemConcatMap inCs (elemMap (PCtor _ _) (memAllListsOf (mapProp memAllSpecPats okFs))))
  where
    mapProp : (forall y. ValidSpecPat d cs y -> Elem y (allSpecPats d cs)) ->
              All (ValidSpecPat d cs) ys -> All (\y => Elem y (allSpecPats d cs)) ys
    mapProp _ [] = []
    mapProp f (h :: t) = f h :: mapProp f t

public export
0 memAllSpecKeys : {0 fnArs : List (FnId, Nat)} -> {0 cs : List CtorSpec} -> {0 d : Nat} ->
                   {0 fn : FnId} -> {0 pats : List SpecPat} ->
                   Elem (fn, length pats) fnArs ->
                   All (ValidSpecPat d cs) pats ->
                   Elem (fn, pats) (allSpecKeys fnArs cs d)
memAllSpecKeys inFns allOk =
  elemConcatMap inFns (elemMap (fn,) (memAllListsOf (mapAll allOk)))
  where
    mapAll : {0 ys : List SpecPat} -> All (ValidSpecPat d cs) ys -> All (\y => Elem y (allSpecPats d cs)) ys
    mapAll [] = []
    mapAll (h :: t) = memAllSpecPats h :: mapAll t

public export
0 memAllInlineKeys : {0 keys : List SpecKey} -> {0 arms : List (Maybe Nat)} ->
                     {0 c, g : SpecKey} -> {0 a : Maybe Nat} ->
                     Elem c keys -> Elem g keys -> Elem a arms ->
                     Elem (c, g, a) (allInlineKeys keys arms)
memAllInlineKeys {keys} {arms} {c} {g} inC inG inA =
  elemConcatMap {f = \x => concatMap (\y => map (\z => (x, y, z)) arms) keys} inC
    (elemConcatMap {f = \y => map (\z => (c, y, z)) arms} inG
      (elemMap (\z => (c, g, z)) inA))

mutual
  public export
  checkValidSpecPat : (d : Nat) -> (cs : List CtorSpec) -> (p : SpecPat) -> Maybe (ValidSpecPat d cs p)
  checkValidSpecPat _ _ PAny = Just VPAny
  checkValidSpecPat Z _ (PCtor _ _ _) = Nothing
  checkValidSpecPat (S d) cs (PCtor s c fs) =
    case isElem (s, c, length fs) cs of
      No _ => Nothing
      Yes inCs => case checkValidSpecPats d cs fs of
        Nothing => Nothing
        Just okFs => Just (VPCtor inCs okFs)

  public export
  checkValidSpecPats : (d : Nat) -> (cs : List CtorSpec) -> (ps : List SpecPat) ->
                       Maybe (All (ValidSpecPat d cs) ps)
  checkValidSpecPats _ _ [] = Just []
  checkValidSpecPats d cs (p :: ps) = do
    hp <- checkValidSpecPat d cs p
    tp <- checkValidSpecPats d cs ps
    pure (hp :: tp)

public export
checkValidSpecKey : (fnArs : List (FnId, Nat)) -> (cs : List CtorSpec) -> (d : Nat) ->
                    (k : SpecKey) -> Maybe (ValidIn (allSpecKeys fnArs cs d) k)
checkValidSpecKey fnArs cs d (fn, pats) =
  case isElem (fn, length pats) fnArs of
    No _ => Nothing
    Yes inFns => map (\ok => MkValidIn (memAllSpecKeys inFns ok)) (checkValidSpecPats d cs pats)

public export
checkValidInlineKey : (fnArs : List (FnId, Nat)) -> (cs : List CtorSpec) -> (d : Nat) ->
                      (arms : List (Maybe Nat)) -> (ik : InlineKey) ->
                      Maybe (ValidIn (allInlineKeys (allSpecKeys fnArs cs d) arms) ik)
checkValidInlineKey fnArs cs d arms (c, g, a) = do
  MkValidIn inC <- checkValidSpecKey fnArs cs d c
  MkValidIn inG <- checkValidSpecKey fnArs cs d g
  case isElem a arms of
    No _ => Nothing
    Yes inA => Just (MkValidIn (memAllInlineKeys inC inG inA))

public export
data Distinct : List a -> Type where
  DNil  : Distinct []
  DCons : (0 fresh : Not (Elem x xs)) -> (0 rest : Distinct xs) -> Distinct (x :: xs)

public export
0 removeElem : (x : a) -> (xs : List a) -> Elem x xs ->
               (ys : List a ** (length xs = S (length ys), (z : a) -> Elem z xs -> Either (z = x) (Elem z ys)))
removeElem x (x :: xs) Here =
  (xs ** (Refl, \z, el => case el of
    Here => Left Refl
    There p => Right p))
removeElem x (y :: xs) (There p) =
  let (ys ** (lenEq, split)) = removeElem x xs p
  in (y :: ys ** (cong S lenEq, \z, el => case el of
       Here => Right Here
       There q => case split z q of
         Left eq => Left eq
         Right r => Right (There r)))

public export
0 distinctLenLe : {0 xs, u : List a} -> Distinct xs -> All (\x => Elem x u) xs -> LTE (length xs) (length u)
distinctLenLe DNil [] = LTEZero
distinctLenLe {xs = x :: xs} {u} (DCons fresh rest) (inU :: allInU) =
  let (u' ** (lenEq, split)) = removeElem x u inU
      allInU' : All (\z => Elem z u') xs
      allInU' = narrow split allInU fresh
      sub : LTE (length xs) (length u')
      sub = distinctLenLe rest allInU'
  in rewrite lenEq in LTESucc sub
  where
    narrow : {0 ys : List a} ->
             ((z : a) -> Elem z u -> Either (z = x) (Elem z u')) ->
             All (\z => Elem z u) ys ->
             (0 _ : Not (Elem x ys)) -> All (\z => Elem z u') ys
    narrow _ [] _ = []
    narrow sp (pz :: pzs) notX =
      case sp _ pz of
        Left eq => absurd (notX (rewrite eq in Here))
        Right inU' => inU' :: narrow sp pzs (\el => notX (There el))

-- ---------------------------------------------------------------------------
-- Sparse finite-domain table: O(log N) SortedMap hits at runtime, erased
-- cover + Accessible LT witness on remaining unseen universe keys.
-- ---------------------------------------------------------------------------

public export
record SparseTable (k : Type) (0 univ : List k) (v : Type) where
  constructor MkSparseTable
  fast    : SM.SortedMap k v
  seen    : List k
  0 avail : List k
  0 cover : (x : k) -> Elem x univ -> Either (Elem x seen) (Elem x avail)
  0 acc   : Accessible LT (length avail)

public export
emptySparse : Ord k => (0 univ : List k) -> SparseTable k univ v
emptySparse univ = MkSparseTable SM.empty [] univ (\_, el => Right el) (sizeAccessible (length univ))

public export
lookupSparse : Ord k => k -> SparseTable k univ v -> Maybe v
lookupSparse key t = SM.lookup key t.fast

0 lteSelf : (n : Nat) -> LTE n n
lteSelf Z = LTEZero
lteSelf (S k) = LTESucc (lteSelf k)

0 mkInsertStep : {0 visited : List k} -> {0 univ : List k} -> (key : k) -> (0 inU : Elem key univ) ->
                 (0 notSeen : Not (Elem key visited)) ->
                 (0 avail : List k) ->
                 (0 cover : (x : k) -> Elem x univ -> Either (Elem x visited) (Elem x avail)) ->
                 (0 acc : Accessible LT (length avail)) ->
                 (avail' : List k **
                   (LT (length avail') (length avail),
                    (x : k) -> Elem x univ -> Either (Elem x (key :: visited)) (Elem x avail'),
                    Accessible LT (length avail')))
mkInsertStep key inU notSeen avail cover acc =
  let inAvail : Elem key avail
      inAvail = case cover key inU of
        Left elSeen => absurd (notSeen elSeen)
        Right elAvail => elAvail
  in case removeElem key avail inAvail of
       (avail' ** (lenEq, split)) =>
         let ltStep : LT (length avail') (length avail)
             ltStep = rewrite lenEq in LTESucc (lteSelf (length avail'))
             cover' : (x : k) -> Elem x univ -> Either (Elem x (key :: visited)) (Elem x avail')
             cover' x el = case cover x el of
               Left elS => Left (There elS)
               Right elA => case split x elA of
                 Left Refl => Left Here
                 Right elA' => Right elA'
             acc' : Accessible LT (length avail')
             acc' = case acc of
               Access f => f (length avail') ltStep
         in (avail' ** (ltStep, cover', acc'))

public export
record SparseInsert (k : Type) (0 univ : List k) (v : Type) (0 oldAvail : List k) where
  constructor MkSparseInsert
  next : SparseTable k univ v
  0 lt : LT (length next.avail) (length oldAvail)

export
insertSparse : (Ord k, DecEq k) => (key : k) -> v -> (0 inU : Elem key univ) ->
               (t : SparseTable k univ v) ->
               Either (Maybe v) (SparseInsert k univ v t.avail)
insertSparse key val inU t =
  case SM.lookup key t.fast of
    Just old => Left (Just old)
    Nothing => case isElem key t.seen of
      Yes _ => Left Nothing
      No notSeen =>
        let 0 step = mkInsertStep key inU notSeen t.avail t.cover t.acc
        in Right (MkSparseInsert
                    (MkSparseTable (SM.insert key val t.fast) (key :: t.seen)
                       (fst step) (fst (snd (snd step))) (snd (snd (snd step))))
                    (fst (snd step)))

public export
record SparseEntry (k : Type) (0 univ : List k) (v : Type) where
  constructor MkSparseEntry
  key   : k
  val   : v
  0 inU : Elem key univ

export
saturateSparse : (Ord k, DecEq k) => (t : SparseTable k univ v) ->
                 (step : SparseTable k univ v -> Maybe (SparseEntry k univ v)) ->
                 SparseTable k univ v
saturateSparse t step = go t t.acc
  where
    go : (cur : SparseTable k univ v) -> (0 _ : Accessible LT (length cur.avail)) -> SparseTable k univ v
    go cur (Access rec) =
      case step cur of
        Nothing => cur
        Just (MkSparseEntry k v inU) =>
          case insertSparse k v inU cur of
            Left _ => cur
            Right (MkSparseInsert nxt lt) => go nxt (rec (length nxt.avail) lt)

export
saturateEither : (Ord k, DecEq k) => (t : SparseTable k univ v) ->
                 (step : SparseTable k univ v -> Either e (Maybe (SparseEntry k univ v))) ->
                 Either e (SparseTable k univ v)
saturateEither t step = go t t.acc
  where
    go : (cur : SparseTable k univ v) -> (0 _ : Accessible LT (length cur.avail)) ->
         Either e (SparseTable k univ v)
    go cur (Access rec) =
      case step cur of
        Left err => Left err
        Right Nothing => Right cur
        Right (Just (MkSparseEntry k v inU)) =>
          case insertSparse k v inU cur of
            Left _ => Right cur
            Right (MkSparseInsert nxt lt) => go nxt (rec (length nxt.avail) lt)

-- ---------------------------------------------------------------------------
-- Live compile-time positive & negative controls (HQ 06:30 / 06:37 UTC).
-- ---------------------------------------------------------------------------

0 eqNatSelfL : (n : Nat) -> (n == n) = True
eqNatSelfL Z = Refl
eqNatSelfL (S n) = eqNatSelfL n

-- 1. Any two distinct concrete Cons cells are both admitted (nested depth 2).
public export
0 twoConcreteConsAdmitted :
  (fn : FnId) -> (u0, u1 : UOpId) ->
  (diff : (u1.ordinal == u0.ordinal) = False) ->
  (admitConOpening (fn, u1) [(fn, u0)] = True,
   mergeSpecPatPositional
     (mergeSpecPatPositional (baseOriginOf fn 1).pat (baseOriginOf fn 1).slotPaths [Just (10, 1, 2, (fn, u0))])
     (extendSlotPositional (baseOriginOf fn 1).slotPaths [Just (10, 1, 2, (fn, u0))])
     [Nothing, Just (10, 1, 2, (fn, u1))]
   = [PCtor 10 1 [PAny, PCtor 10 1 [PAny, PAny]]])
twoConcreteConsAdmitted fn u0 u1 diff =
  (rewrite eqNatSelfL fn.ordinal in rewrite diff in Refl, Refl)

-- 2. Any recursive backedge reusing the same OrigConId is rejected.
public export
0 backedgeRejected : (site : OrigConId) -> admitConOpening site [site] = False
backedgeRejected (f, u) =
  rewrite eqNatSelfL f.ordinal in rewrite eqNatSelfL u.ordinal in Refl

-- 3. L inner and R inner specialized to Inner.K yield distinct, order-independent SpecKeys.
public export
0 distinctLRKeys :
  (fn : FnId) -> (u0, u1 : UOpId) ->
  let b  = baseOriginOf fn 1
      wL = mergeSpecPatPositional
             (mergeSpecPatPositional b.pat b.slotPaths [Just (1, 0, 1, (fn, u0))])
             (extendSlotPositional b.slotPaths [Just (1, 0, 1, (fn, u0))])
             [Just (2, 0, 0, (fn, u1))]
      wR = mergeSpecPatPositional
             (mergeSpecPatPositional b.pat b.slotPaths [Just (1, 1, 1, (fn, u0))])
             (extendSlotPositional b.slotPaths [Just (1, 1, 1, (fn, u0))])
             [Just (2, 0, 0, (fn, u1))]
  in (eqPats wL wR = False, wL = [PCtor 1 0 [PCtor 2 0 []]], wR = [PCtor 1 1 [PCtor 2 0 []]])
distinctLRKeys _ _ _ = (Refl, Refl, Refl)

-- 4. Single outer Wrap with two independent inner sum fields produces both nested ctors.
public export
0 nestedWrapAdmitted :
  (fn : FnId) -> (u0, u1, u2 : UOpId) ->
  let b  = baseOriginOf fn 1
      p1 = mergeSpecPatPositional b.pat b.slotPaths [Just (3, 0, 2, (fn, u0))]
      s1 = extendSlotPositional b.slotPaths [Just (3, 0, 2, (fn, u0))]
  in mergeSpecPatPositional p1 s1 [Just (4, 1, 0, (fn, u1)), Just (5, 2, 0, (fn, u2))]
     = [PCtor 3 0 [PCtor 4 1 [], PCtor 5 2 []]]
nestedWrapAdmitted _ _ _ _ = Refl
