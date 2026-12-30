-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Reserve and seal constructor layouts in the world that owns their declarations.
module Front.Builder.Sums

import Core.Context
import Core.Name.Ident
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Front.Diag
import Front.Lower.Env
import Front.Prims.Types
import Idris.Snapshot
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Data.SortedMap
import Libraries.Data.IntMap
import UOp.Arena
import UOp.Typed
import UOp.Types
import Front.Builder.Signature
import Front.Builder.Sequence

%default total

||| Authenticated constructor layout record. Constructor `MkCtorInfo` is private
||| to `Front.Builder.Sums`; all nominal, union, and poly constructors are issued solely
||| by `SumRegistry` operations.
export
data CtorInfo : Type where
  MkCtorInfo : Nat -> Name -> Nat -> Nat -> List Bool -> List Ty -> Bool -> CtorInfo

export
(.ctorSum) : CtorInfo -> Nat
(.ctorSum) (MkCtorInfo s _ _ _ _ _ _) = s

export
(.ctorName) : CtorInfo -> Name
(.ctorName) (MkCtorInfo _ n _ _ _ _ _) = n

export
(.ctorId) : CtorInfo -> Nat
(.ctorId) (MkCtorInfo _ _ i _ _ _ _) = i

export
(.arity) : CtorInfo -> Nat
(.arity) (MkCtorInfo _ _ _ a _ _ _) = a

export
(.erasedPos) : CtorInfo -> List Bool
(.erasedPos) (MkCtorInfo _ _ _ _ e _ _) = e

export
(.fieldTys) : CtorInfo -> List Ty
(.fieldTys) (MkCtorInfo _ _ _ _ _ f _) = f

export
(.isImpossible) : CtorInfo -> Bool
(.isImpossible) (MkCtorInfo _ _ _ _ _ _ imp) = imp

||| One captured member of a polymorphic function family (single source of
||| truth shared by `Builder.PolyArm`, `State`, `Expr`, and `Lower`).
public export
record PolyMember where
  constructor MkPolyMember
  pmCtor   : CtorInfo
  pmCapTm  : ClosedTerm
  pmCapKey : List KeyNode
  pmFc     : FC

distinctNames : NameMap () -> List Name -> Bool
distinctNames seen [] = True
distinctNames seen (n :: ns) = case NameMap.lookup n seen of
  Just _ => False
  Nothing => distinctNames (NameMap.insert n () seen) ns

public export
data PolySiteState
  = SiteUnbuilt FnInfo
  | SiteBuiltAt Nat FnInfo
  | SiteSealed FnInfo

cmpTyList : List Ty -> List Ty -> Ordering
cmpTyList [] [] = EQ
cmpTyList [] (_ :: _) = LT
cmpTyList (_ :: _) [] = GT
cmpTyList (x :: xs) (y :: ys) = case cmpTy x y of EQ => cmpTyList xs ys; ord => ord

record UnionKey where
  constructor MkUnionKey
  ukName    : Name
  ukUniq    : List Ty
  ukNumeric : List Ty

Eq UnionKey where
  a == b = a.ukName == b.ukName && a.ukUniq == b.ukUniq && a.ukNumeric == b.ukNumeric

Ord UnionKey where
  compare a b = case compare a.ukName b.ukName of
    EQ => case cmpTyList a.ukUniq b.ukUniq of
      EQ => cmpTyList a.ukNumeric b.ukNumeric
      ord => ord
    ord => ord

||| A union keeps the actual arms that carry numbers, including child
||| unions. Their tags were assigned when this layout was made.
public export
data SumOrigin = Nominal (List ClosedTerm) | Union (List CtorInfo) | Functions ClosedTerm

||| Read-only sum metadata projected strictly from `SumRegistry`.
||| Constructor `MkSumInfo` is private to `Front.Builder.Sums`.
export
data SumInfo : Type where
  MkSumInfo : Nat -> Name -> List CtorInfo -> SumOrigin -> SumInfo

export
(.sumId) : SumInfo -> Nat
(.sumId) (MkSumInfo s _ _ _) = s

export
(.tyName) : SumInfo -> Name
(.tyName) (MkSumInfo _ n _ _) = n

export
(.ctors) : SumInfo -> List CtorInfo
(.ctors) (MkSumInfo _ _ c _) = c

export
(.origin) : SumInfo -> SumOrigin
(.origin) (MkSumInfo _ _ _ o) = o

export
(.isUnion) : SumInfo -> Bool
info.isUnion = case info.origin of Union _ => True; Nominal _ => False; Functions _ => False

export
numbers : SumInfo -> List CtorInfo
numbers (MkSumInfo _ _ _ (Union arms)) = arms
numbers _ = []

||| Resolve a data constructor to its certified `CertifiedSequence` and role when
||| its owning family lowers to `List`. Refuses malformed contracted families.
public export
data CtorProjection : (0 source : Name) -> Type where
  Project : {0 w : CheckedWorld} -> {0 fam : DeclHandle w} -> {0 source : Name} ->
            (0 rep : CertifiedSequence w fam) -> Name -> Nat -> List Bool -> CtorProjection source

public export total
projTag : CtorProjection source -> Nat
projTag (Project _ _ tag _) = tag

public export
data PlacedCtor : (0 info : SumInfo) -> (0 src : Name) -> (0 ci : CtorInfo) -> Type where
  PlacedDirect    : (0 inSum : Elem ci layout.ctors) ->
                    (0 sameSum : ci.ctorSum = layout.sumId) ->
                    (0 sameName : (ci.ctorName == source) = True) ->
                    PlacedCtor layout source ci
  PlacedProjected : (0 proj : CtorProjection source) ->
                    (0 inSum : Elem ci layout.ctors) ->
                    (0 sameSum : ci.ctorSum = layout.sumId) ->
                    (0 sameTag : ci.ctorId = projTag proj) ->
                    PlacedCtor layout source ci

total
getAtElem : (n : Nat) -> (xs : List a) -> Maybe (x : a ** Elem x xs)
getAtElem _     []        = Nothing
getAtElem Z     (x :: _)  = Just (x ** Here)
getAtElem (S k) (_ :: xs) = map (\(y ** el) => (y ** There el)) (getAtElem k xs)

||| A certified source must fit exactly the tag and payload of the selected sum.
export total
placeCtorProof : (info : SumInfo) -> (src : Name) -> Maybe (CtorProjection src) ->
                 Maybe (Subset (CtorInfo, Name, List Bool) (\r => PlacedCtor info src (Builtin.fst r)))
placeCtorProof info src Nothing = do
  (ci ** (inSum, sameName)) <- findElem (\c => c.ctorName == src) info.ctors
  case decEq ci.ctorSum info.sumId of
    Yes sameSum => Just (Element (ci, src, ci.erasedPos) (PlacedDirect inSum sameSum sameName))
    No _ => Nothing
placeCtorProof info src (Just proj@(Project _ name tag mask)) = do
  guard (isExactListName info.tyName)
  (ci ** inSum) <- getAtElem tag info.ctors
  let layout = if tag == 0 then [True] else [True, False, False]
  guard (ci.ctorName == name && ci.erasedPos == layout &&
         ci.arity == length layout && S (length ci.fieldTys) == ci.arity)
  case (decEq ci.ctorSum info.sumId, decEq ci.ctorId (projTag proj)) of
    (Yes sameSum, Yes sameId) => Just (Element (ci, src, mask) (PlacedProjected proj inSum sameSum sameId))
    _ => Nothing

||| Single authoritative sum-layout registry indexed by `CheckedWorld`.
||| Constructor `MkSumRegistry` is private: every nominal, union, and poly sum
||| ID and every `CtorInfo` is allocated and sealed exclusively here.
export
record SumRegistry (0 w : CheckedWorld) where
  constructor MkSumRegistry
  srNext     : Nat
  srNominal  : SortedMap (DeclHandle w, List (List KeyNode)) Nat
  srUnion    : SortedMap UnionKey Nat
  srPoly     : SortedMap (List KeyNode) Nat
  srEntries  : IntMap SumInfo
  srPending  : IntMap ()
  srOpenPoly : IntMap ()

export
emptySumRegistry : SumRegistry w
emptySumRegistry = MkSumRegistry 0 SortedMap.empty SortedMap.empty SortedMap.empty IntMap.empty IntMap.empty IntMap.empty

export
registryNextSum : SumRegistry w -> Nat
registryNextSum = (.srNext)

export
lookupSumInfoReg : Nat -> SumRegistry w -> Maybe SumInfo
lookupSumInfoReg sid reg = IntMap.lookup (cast sid) reg.srEntries

export
sumInfosMap : SumRegistry w -> IntMap SumInfo
sumInfosMap reg = reg.srEntries

export
lookupSumCtors : Nat -> SumRegistry w -> Maybe (List CtorInfo)
lookupSumCtors sid reg = (.ctors) <$> IntMap.lookup (cast sid) reg.srEntries

public export total
hasCtorLeaf : Name -> String -> Bool
hasCtorLeaf n leaf = maybe False (\p => (snd p).text == leaf) (splitLeaf n)

export
requireNamedCtorReg : Loc -> SumRegistry w -> (sid : Nat) -> (expectedLeaf : String) -> (cid : Nat) -> Either FrontErr CtorInfo
requireNamedCtorReg loc reg sid expectedLeaf cid =
  case lookupSumCtors sid reg >>= Data.List.find (\ci => ci.ctorId == cid && not ci.isImpossible && hasCtorLeaf ci.ctorName expectedLeaf) of
    Just ci => Right ci
    Nothing => Left (refuseAt RefType loc ("missing constructor " ++ expectedLeaf ++ " (#" ++ show cid ++ ") of sum#" ++ show sid)
                       "check the generated constructor layout")

-- A reservation belongs to one declaration and instantiation of this world.
isPendingAt : SumRegistry w -> Nat -> DeclHandle w -> List ClosedTerm -> Bool
isPendingAt reg sid owner keyArgs =
  isJust (IntMap.lookup (cast sid) reg.srPending) &&
  SortedMap.lookup (owner, map termKey keyArgs) reg.srNominal == Just sid

export
isPolySumIn : SumRegistry w -> Nat -> Bool
isPolySumIn reg sid = case IntMap.lookup (cast sid) reg.srEntries of
  Just (MkSumInfo _ _ _ (Functions _)) => True
  _ => False

-- An open argument must expose *every* case of the function, never a
-- default case chosen from an application containing an unknown variable.
public export
closedPatArg : Term vs -> ClosedTerm
closedPatArg tm = if NatSet.isEmpty (freeIndicesSet 0 tm) then close tm else Erased EmptyFC Placeholder
  where
    close : Term xs -> ClosedTerm
    close (Ref fc nt n) = Ref fc nt n
    close (PrimVal fc c) = PrimVal fc c
    close (TType fc u) = TType fc u
    close (App fc f a) = App fc (close f) (close a)
    close (As _ _ _ p) = close p
    close _ = Erased EmptyFC Placeholder

||| Reserve (or reuse) a nominal sum ID in `SumRegistry w`. Caller NEVER picks `sid`.
export
reserveNominalSum : {0 w : CheckedWorld} -> {0 gd : GlobalDef} ->
                    (reg : SumRegistry w) -> (decl : Declaration w gd) ->
                    (keyArgs : List ClosedTerm) ->
                    Maybe (Either Nat (Nat, SumRegistry w))
reserveNominalSum reg decl keyArgs = case (declarationDef decl).definition of
  TCon ar _ _ fl _ (Just dcons) _ =>
    if fl.external || length keyArgs /= ar then Nothing
    else
      let tyName = declarationName decl
          key = (declarationHandle decl, map termKey keyArgs) in
      case SortedMap.lookup key reg.srNominal of
        Just existing => Just (Left existing)
        Nothing => do
          guard (distinctNames NameMap.empty dcons)
          let sid = reg.srNext
              entry = MkSumInfo sid tyName [] (Nominal keyArgs)
              reg' = { srNext    := S sid
                     , srNominal $= SortedMap.insert key sid
                     , srEntries $= IntMap.insert (cast sid) entry
                     , srPending $= IntMap.insert (cast sid) () } reg
          pure (Right (sid, reg'))
  _ => Nothing

buildNominalCtors : (sid : Nat) -> (nextTag : Nat) -> (dcons : List Name) ->
                    All (\_ => (Nat, Maybe (List Bool, List Ty))) dcons -> List CtorInfo
buildNominalCtors _ _ [] [] = []
buildNominalCtors sid nextTag (dc :: dcs) ((car, Just (erasedPos, fts)) :: rest) =
  MkCtorInfo sid dc nextTag car erasedPos fts False :: buildNominalCtors sid (S nextTag) dcs rest
buildNominalCtors sid nextTag (dc :: dcs) ((car, Nothing) :: rest) =
  MkCtorInfo sid dc nextTag car [] [] True :: buildNominalCtors sid (S nextTag) dcs rest

||| Finalize a reserved nominal sum by deriving sequential tags `0, 1, ...`
||| inside `Builder` and sealing the layout into `SumRegistry w`.
export
finalizeNominalSum : {0 w : CheckedWorld} -> {0 gd : GlobalDef} ->
                     (reg : SumRegistry w) -> (sid : Nat) ->
                     (decl : Declaration w gd) -> (keyArgs : List ClosedTerm) ->
                     (dconList : List Name) ->
                     (specs : All (\_ => (Nat, Maybe (List Bool, List Ty))) dconList) ->
                     Maybe (SumRegistry w, List CtorInfo)
finalizeNominalSum reg sid decl keyArgs dconList specs =
  let tyName = declarationName decl in
  case (declarationDef decl).definition of
    TCon _ _ _ _ _ (Just dcons) _ =>
      if isPendingAt reg sid (declarationHandle decl) keyArgs && dconList == dcons then
        let cInfos = buildNominalCtors sid 0 dconList specs
            entry = MkSumInfo sid tyName cInfos (Nominal keyArgs)
            reg' = { srEntries $= IntMap.insert (cast sid) entry
                   , srPending $= IntMap.delete (cast sid) } reg
        in Just (reg', cInfos)
      else Nothing
    _ => Nothing

||| Allocate (or reuse) a closed union sum in `SumRegistry w`, constructing all
||| union arm `CtorInfo`s strictly inside `Front.Builder.Sums`.
export
registerUnionSum : SumRegistry w -> (tyName : Name) -> (uniq : List Ty) -> (numeric : List Ty) ->
                   (Nat, List CtorInfo, List CtorInfo, SumRegistry w)
registerUnionSum reg tyName uniq numeric =
  let key = MkUnionKey tyName uniq numeric in
  case SortedMap.lookup key reg.srUnion of
    Just sid =>
      let ctors = fromMaybe [] (lookupSumCtors sid reg)
          arms = maybe [] numbers (IntMap.lookup (cast sid) reg.srEntries)
      in (sid, ctors, arms, reg)
    Nothing =>
      let sid = reg.srNext
          mkC : Nat -> Ty -> CtorInfo
          mkC cid t = if t == TUnit then MkCtorInfo sid tyName cid 0 [] [] False
                      else MkCtorInfo sid tyName cid 1 [False] [t] False
          cInfos = zipWith mkC [0 .. length uniq] uniq
          arms = mapMaybe (\(t, ci) => toMaybe (elem t numeric) ci) (zip uniq cInfos)
          entry = MkSumInfo sid tyName cInfos (Union arms)
          reg' = { srNext    := S sid
                 , srUnion   $= SortedMap.insert key sid
                 , srEntries $= IntMap.insert (cast sid) entry } reg
      in (sid, cInfos, arms, reg')

||| Allocate (or reuse) a polymorphic function sum in `SumRegistry w`.
export
registerPolySum : SumRegistry w -> (masked : ClosedTerm) -> (mkName : Nat -> Name) ->
                  (Either Nat (Nat, Name, SumRegistry w))
registerPolySum reg masked mkName =
  let key = map layoutNode (termKey masked) in
  case SortedMap.lookup key reg.srPoly of
    Just sid => Left sid
    Nothing =>
      let sid = reg.srNext
          nm = mkName sid
          entry = MkSumInfo sid nm [] (Functions masked)
          reg' = { srNext     := S sid
                 , srPoly     $= SortedMap.insert key sid
                 , srEntries  $= IntMap.insert (cast sid) entry
                 , srOpenPoly $= IntMap.insert (cast sid) () } reg
      in Right (sid, nm, reg')
  where
    -- The field declaration and its generated projection receive fresh
    -- universe names. Keep the checked telescope in Functions, but index
    -- their shared runtime family by the sort at each position.
    layoutNode : KeyNode -> KeyNode
    layoutNode (Level _) = Form "Type"
    layoutNode k = k

||| Append one sequential closure-capture constructor to an open polymorphic
||| sum inside `SumRegistry w` (no external `MkCtorInfo` construction).
export
addPolyMemberCtor : SumRegistry w -> (sid : Nat) -> (ctorName : Name) -> (capTys : List Ty) ->
                    Maybe (CtorInfo, List CtorInfo, SumRegistry w)
addPolyMemberCtor reg sid ctorName capTys =
  if not (isJust (IntMap.lookup (cast sid) reg.srOpenPoly)) then Nothing
  else case IntMap.lookup (cast sid) reg.srEntries of
    Just (MkSumInfo esid nm ctors (Functions masked)) =>
      let cid = length ctors
          newCtor = MkCtorInfo esid ctorName cid (length capTys) (replicate (length capTys) False) capTys False
          ctors' = ctors ++ [newCtor]
          entry' = MkSumInfo esid nm ctors' (Functions masked)
          reg' = { srEntries $= IntMap.insert (cast esid) entry' } reg
      in Just (newCtor, ctors', reg')
    _ => Nothing

||| Seal an open polymorphic sum once all polymorphic dispatch sites are built.
export
sealPolySum : SumRegistry w -> (sid : Nat) -> Maybe (SumRegistry w)
sealPolySum reg sid =
  if isJust (IntMap.lookup (cast sid) reg.srOpenPoly) then
    Just ({ srOpenPoly $= IntMap.delete (cast sid) } reg)
  else if isPolySumIn reg sid then Just reg
  else Nothing
