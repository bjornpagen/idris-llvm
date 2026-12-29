-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Library wire tags are independent of constructor indices, specialization
||| order and the target's private representation of Idris values.
module UOp.Contract

import Data.List
import Data.SortedMap as SM
import Data.SortedSet as Set
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Types
import UOp.Wire

%default total

public export
libraryMagic : List Bits8
libraryMagic = [85, 73, 82, 76, 1]

public export
contractMagic : List Bits8
contractMagic = [73, 68, 82, 67, 1]

public export
releaseHeader : List Bits8
releaseHeader = contractMagic ++ [0]

public export
data WireTag = WUnit | WBool | WInt | WInt8 | WInt16 | WInt32 | WInt64
             | WBits8 | WBits16 | WBits32 | WBits64 | WDouble | WString
             | WList | WMaybe | WNamed | WBytes

public export
wireTag : WireTag -> Bits8
wireTag WUnit = 0
wireTag WBool = 1
wireTag WInt = 2
wireTag WInt8 = 3
wireTag WInt16 = 4
wireTag WInt32 = 5
wireTag WInt64 = 6
wireTag WBits8 = 7
wireTag WBits16 = 8
wireTag WBits32 = 9
wireTag WBits64 = 10
wireTag WDouble = 11
wireTag WString = 12
wireTag WList = 13
wireTag WMaybe = 14
wireTag WNamed = 15
wireTag WBytes = 16

allWireTags : List WireTag
allWireTags = [WUnit, WBool, WInt, WInt8, WInt16, WInt32, WInt64,
               WBits8, WBits16, WBits32, WBits64, WDouble, WString,
               WList, WMaybe, WNamed, WBytes]

export
readTag : Bits8 -> Maybe WireTag
readTag = decodeCodeTable wireTag allWireTags

public export
data WireShape = Primitive WireTag | Named String | Sequence WireShape | Optional WireShape

public export
record WireOp where
  constructor MkWireOp
  name : String
  id : Nat
  args : List WireShape
  result : WireShape
  failure : Maybe WireShape

public export
record WireDef where
  constructor MkWireDef
  name : String
  constructors : List (List WireShape)

||| Closed binary IDRC contract decoding error sum.
public export
data ContractError
  = ErrInvalidExtent
  | ErrInvalidUtf8
  | ErrEmptyOrTruncatedName
  | ErrMissingShape
  | ErrInvalidShapeTag Bits8
  | ErrDuplicateName String
  | ErrInvalidResultTag
  | ErrEmptyDataType
  | ErrExpectedRelease
  | ErrTrailingContractBytes
  | ErrInvalidOperationTable
  | ErrUnknownDataType
  | ErrUnproductiveDataType String

public export
Eq ContractError where
  ErrInvalidExtent         == ErrInvalidExtent         = True
  ErrInvalidUtf8           == ErrInvalidUtf8           = True
  ErrEmptyOrTruncatedName  == ErrEmptyOrTruncatedName  = True
  ErrMissingShape          == ErrMissingShape          = True
  ErrInvalidShapeTag a     == ErrInvalidShapeTag b     = a == b
  ErrDuplicateName a       == ErrDuplicateName b       = a == b
  ErrInvalidResultTag      == ErrInvalidResultTag      = True
  ErrEmptyDataType         == ErrEmptyDataType         = True
  ErrExpectedRelease       == ErrExpectedRelease       = True
  ErrTrailingContractBytes == ErrTrailingContractBytes = True
  ErrInvalidOperationTable == ErrInvalidOperationTable = True
  ErrUnknownDataType       == ErrUnknownDataType       = True
  ErrUnproductiveDataType a == ErrUnproductiveDataType b = a == b
  _                        == _                        = False

public export
Show ContractError where
  show ErrInvalidExtent         = "invalid IDRC extent"
  show ErrInvalidUtf8           = "invalid UTF-8 in IDRC name"
  show ErrEmptyOrTruncatedName  = "empty or truncated IDRC name"
  show ErrMissingShape          = "missing IDRC shape"
  show (ErrInvalidShapeTag b)   = "invalid IDRC shape tag " ++ show b
  show (ErrDuplicateName name)  = "duplicate IDRC name " ++ name
  show ErrInvalidResultTag      = "invalid IDRC result"
  show ErrEmptyDataType         = "empty IDRC data type"
  show ErrExpectedRelease       = "expected IDRC release contract"
  show ErrTrailingContractBytes = "trailing IDRC bytes"
  show ErrInvalidOperationTable = "invalid IDRC operation table"
  show ErrUnknownDataType       = "unknown IDRC data type"
  show (ErrUnproductiveDataType name) = "unproductive recursive IDRC data type " ++ name

Reader : Type -> Type
Reader a = List Bits8 -> Either ContractError (a, List Bits8)

-- IDRC counts are canonical ULEB32 even on 64-bit machines.
export
extent : List Bits8 -> Either ContractError (Nat, List Bits8)
extent bs = case decodeNat bs of
  Left _ => Left ErrInvalidExtent
  Right (n, rest) => if n <= 4294967295 then Right (n, rest) else Left ErrInvalidExtent

-- Validate before making a host String. Replacing a malformed scalar would
-- give distinct wire identifiers the same name.
characters : List Bits8 -> Either ContractError (List Char)
characters [] = Right []
characters (b :: bs) =
  if b < 128 then (chr (cast b) ::) <$> characters bs else
  case bs of
    x :: rest =>
      if b >= 194 && b < 224 && cont x
        then consCode ((cast b - 192) * 64 + digit x) (characters rest)
        else case rest of
          y :: tail =>
            if b >= 224 && b < 240 && cont x && cont y &&
               (b /= 224 || x >= 160) && (b /= 237 || x < 160)
              then consCode (((cast b - 224) * 64 + digit x) * 64 + digit y) (characters tail)
              else case tail of
                z :: more =>
                  if b >= 240 && b <= 244 && cont x && cont y && cont z &&
                     (b /= 240 || x >= 144) && (b /= 244 || x < 144)
                    then consCode ((((cast b - 240) * 64 + digit x) * 64 + digit y) * 64 + digit z) (characters more)
                    else invalid
                [] => invalid
          [] => invalid
    [] => invalid
  where
    invalid : Either ContractError (List Char)
    invalid = Left ErrInvalidUtf8
    digit : Bits8 -> Int
    digit c = cast c - 128
    cont : Bits8 -> Bool
    cont c = c >= 128 && c < 192
    consCode : Int -> Either ContractError (List Char) -> Either ContractError (List Char)
    consCode c = map (chr c ::)

label : Reader String
label bs = do
  (n, rest) <- extent bs
  let (bytes, after) = splitAt n rest
  True <- pure (n > 0 && length bytes == n) | _ => Left ErrEmptyOrTruncatedName
  cs <- characters bytes
  pure (pack cs, after)

shape : Reader WireShape
shape [] = Left ErrMissingShape
shape (b :: rest) = case readTag b of
  Nothing => Left (ErrInvalidShapeTag b)
  Just WNamed => map (mapFst Named) (label rest)
  Just WList => map (mapFst Sequence) (shape rest)
  Just WMaybe => map (mapFst Optional) (shape rest)
  Just tag => Right (Primitive tag, rest)

members : Reader a -> Reader (List (String, a))
members read bs = do
  (n, rest) <- extent bs
  go n Set.empty [] rest
  where
    go : Nat -> SortedSet String -> List (String, a) -> Reader (List (String, a))
    go Z _ acc tail = Right (reverse acc, tail)
    go (S n) seen acc bytes = do
      (name, body) <- label bytes
      False <- pure (Set.contains name seen) | _ => Left (ErrDuplicateName name)
      (item, tail) <- read body
      go n (Set.insert name seen) ((name, item) :: acc) tail

fields : Reader (List WireShape)
fields = map (mapFst (map snd)) . members shape

operation : Reader (Nat, List WireShape, WireShape, Maybe WireShape)
operation bs = do
  (id, params) <- extent bs
  (args, output) <- fields params
  (result, status) <- shape output
  case status of
    0 :: tail => Right ((id, args, result, Nothing), tail)
    1 :: body => do
      (failure, tail) <- shape body
      Right ((id, args, result, Just failure), tail)
    _ => Left ErrInvalidResultTag

constructors : Reader (List (List WireShape))
constructors bs = do
  (ctors, tail) <- members fields bs
  False <- pure (null ctors) | _ => Left ErrEmptyDataType
  pure (map snd ctors, tail)

productiveDefs : List WireDef -> Either ContractError ()
productiveDefs defs =
  let inhabited = fix (length defs) Set.empty
  in case find (\d => not (Set.contains d.name inhabited)) defs of
       Nothing => Right ()
       Just bad => Left (ErrUnproductiveDataType bad.name)
  where
    inhabitedShape : SortedSet String -> WireShape -> Bool
    inhabitedShape _    (Primitive _) = True
    inhabitedShape _    (Sequence _)  = True
    inhabitedShape _    (Optional _)  = True
    inhabitedShape seen (Named n)     = Set.contains n seen

    fix : Nat -> SortedSet String -> SortedSet String
    fix Z seen = seen
    fix (S k) seen =
      let next = foldl (\acc, d =>
                   if not (Set.contains d.name acc) && any (all (inhabitedShape acc)) d.constructors
                     then Set.insert d.name acc else acc) seen defs
      in if length (Prelude.toList next) == length (Prelude.toList seen) then seen else fix k next

||| Single semantic mapping from primitive IDRC `WireTag`s to `UOp.Types.Ty`.
||| Shared with `@A7` (`UOp.Emit.Wasm`), which retains only physical ABI mapping.
public export
wirePrimTy : WireTag -> Maybe Ty
wirePrimTy WUnit   = Just TUnit
wirePrimTy WBool   = Just TBool
wirePrimTy WInt    = Just (TInt W64 Signed)
wirePrimTy WInt8   = Just (TInt W8 Signed)
wirePrimTy WInt16  = Just (TInt W16 Signed)
wirePrimTy WInt32  = Just (TInt W32 Signed)
wirePrimTy WInt64  = Just (TInt W64 Signed)
wirePrimTy WBits8  = Just (TInt W8 Unsigned)
wirePrimTy WBits16 = Just (TInt W16 Unsigned)
wirePrimTy WBits32 = Just (TInt W32 Unsigned)
wirePrimTy WBits64 = Just (TInt W64 Unsigned)
wirePrimTy WDouble = Just TF64
wirePrimTy WString = Just TStr
wirePrimTy WBytes  = Just TBuffer
wirePrimTy _       = Nothing

export
decodeReleaseNamed : List Bits8 -> Either ContractError (String, List WireOp, List WireDef)
decodeReleaseNamed bytes = do
  True <- pure (isPrefixOf releaseHeader bytes) | _ => Left ErrExpectedRelease
  (iface, body) <- label (drop (length releaseHeader) bytes)
  (exports, types) <- members operation body
  (defs, []) <- members constructors types | _ => Left ErrTrailingContractBytes
  let ops = map (\(nm, (id, args, res, fail)) => MkWireOp nm id args res fail) exports
      wireDefs = map (uncurry MkWireDef) defs
  True <- pure (not (null ops) && sequential 0 ops) | _ => Left ErrInvalidOperationTable
  let names = Set.fromList (map fst defs)
  True <- pure (all (validOp names) ops && all (all (all (valid names)) . snd) defs)
    | _ => Left ErrUnknownDataType
  productiveDefs wireDefs
  pure (iface, ops, wireDefs)
  where
    sequential : Nat -> List WireOp -> Bool
    sequential _ [] = True
    sequential i (op :: ops) = i == op.id && sequential (S i) ops
    valid : SortedSet String -> WireShape -> Bool
    valid names (Named n) = Set.contains n names
    valid names (Sequence s) = valid names s
    valid names (Optional s) = valid names s
    valid _ (Primitive _) = True
    validOp : SortedSet String -> WireOp -> Bool
    validOp names op = all (valid names) op.args && valid names op.result &&
                       maybe True (valid names) op.failure

export
decodeRelease : List Bits8 -> Either ContractError (List WireOp, List WireDef)
decodeRelease bytes = map (\(_, ops, defs) => (ops, defs)) (decodeReleaseNamed bytes)

public export
eqWireShape : WireShape -> WireShape -> Bool
eqWireShape (Primitive a) (Primitive b) = wireTag a == wireTag b
eqWireShape (Named a)     (Named b)     = a == b
eqWireShape (Sequence a)  (Sequence b)  = eqWireShape a b
eqWireShape (Optional a)  (Optional b)  = eqWireShape a b
eqWireShape _             _             = False

data WireName = TypeName String

Eq WireName where
  TypeName x == TypeName y = x == y

Ord WireName where
  compare (TypeName x) (TypeName y) = compare x y

||| Only duplicate-free definitions can supply the checker and Wasm codec.
export
data WireIndex = Indexed (SM.SortedMap WireName (List (List WireShape)))

export
shapeVariants : WireIndex -> WireShape -> Maybe (List (List WireShape))
shapeVariants (Indexed defs) (Named n) = SM.lookup (TypeName n) defs
shapeVariants _      (Optional s) = Just [[], [s]]
shapeVariants _      (Sequence s) = Just [[], [s, Sequence s]]
shapeVariants _      (Primitive _) = Nothing

export
indexWireDefs : List WireDef -> Either ContractError WireIndex
indexWireDefs = go (Indexed SM.empty)
  where
    go : WireIndex -> List WireDef -> Either ContractError WireIndex
    go acc [] = Right acc
    go (Indexed defs) (MkWireDef name cs :: rest) = case SM.lookup (TypeName name) defs of
      Just _  => Left (ErrDuplicateName name)
      Nothing => go (Indexed (SM.insert (TypeName name) cs defs)) rest

||| Separates nominal sum types from fallible `(err, ok)` export wrappers so
||| the same `TSum` ID cannot alias both roles in `verifyExportShapesTree`.
public export
data SumRole = RoleNominal WireShape | RoleFallible WireShape WireShape

public export
eqSumRole : SumRole -> SumRole -> Bool
eqSumRole (RoleNominal a)       (RoleNominal b)       = eqWireShape a b
eqSumRole (RoleFallible e1 o1)  (RoleFallible e2 o2)  = eqWireShape e1 e2 && eqWireShape o1 o2
eqSumRole _                     _                     = False

mutual
  checkShapeRec : (sumTree : SumTree (List (List Ty))) -> (defMap : WireIndex) ->
                  Nat -> SM.SortedMap Nat SumRole -> WireShape -> Ty ->
                  Either ContractError (SM.SortedMap Nat SumRole)
  checkShapeRec _ _ _ seen (Primitive tag) ty =
    if wirePrimTy tag == Just ty then Right seen else Left ErrInvalidOperationTable
  checkShapeRec sumTree defMap fuel seen sh (TSum sid) =
    case SM.lookup sid seen of
      Just (RoleNominal prev) =>
        if eqWireShape prev sh then Right seen else Left ErrInvalidOperationTable
      Just (RoleFallible _ _) => Left ErrInvalidOperationTable
      Nothing => case fuel of
        Z => Left ErrInvalidOperationTable
        S k => case stLookup sid sumTree of
          Nothing => Left ErrInvalidOperationTable
          Just cs => case shapeVariants defMap sh of
            Nothing => Left ErrUnknownDataType
            Just expected =>
              if length cs /= length expected
                then Left ErrInvalidOperationTable
                else checkCtorsRec sumTree defMap k (SM.insert sid (RoleNominal sh) seen) expected cs
  checkShapeRec _ _ _ _ _ _ = Left ErrInvalidOperationTable

  checkFieldsRec : (sumTree : SumTree (List (List Ty))) -> (defMap : WireIndex) ->
                   Nat -> SM.SortedMap Nat SumRole -> List WireShape -> List Ty ->
                   Either ContractError (SM.SortedMap Nat SumRole)
  checkFieldsRec _ _ _ seen [] [] = Right seen
  checkFieldsRec sumTree defMap k seen (s :: ss) (t :: ts) = do
    seen' <- checkShapeRec sumTree defMap k seen s t
    checkFieldsRec sumTree defMap k seen' ss ts
  checkFieldsRec _ _ _ _ _ _ = Left ErrInvalidOperationTable

  checkCtorsRec : (sumTree : SumTree (List (List Ty))) -> (defMap : WireIndex) ->
                  Nat -> SM.SortedMap Nat SumRole -> List (List WireShape) -> List (List Ty) ->
                  Either ContractError (SM.SortedMap Nat SumRole)
  checkCtorsRec _ _ _ seen [] [] = Right seen
  checkCtorsRec sumTree defMap k seen (ss :: moreS) (ts :: moreT) = do
    seen' <- checkFieldsRec sumTree defMap k seen ss ts
    checkCtorsRec sumTree defMap k seen' moreS moreT
  checkCtorsRec _ _ _ _ _ _ = Left ErrInvalidOperationTable

public export
verifyExportShapesTreeWith : SumTree (List (List Ty)) -> List WireDef -> List WireOp -> List FnGraph ->
                             Either ContractError (WireIndex, List (Nat, SumRole))
verifyExportShapesTreeWith sumTree defs ops fns = do
  defMap <- indexWireDefs defs
  seen <- go (stSize sumTree) sumTree defMap 0 Set.empty SM.empty ops fns
  Right (defMap, SM.toList seen)
  where
    go : Nat -> SumTree (List (List Ty)) -> WireIndex ->
         Nat -> SortedSet String -> SM.SortedMap Nat SumRole ->
         List WireOp -> List FnGraph -> Either ContractError (SM.SortedMap Nat SumRole)
    go _ _ _ _ _ seen [] [] = Right seen
    go budget sumTree defMap i seenNames seen (op :: moreOps) (fn :: moreFns) = do
      True <- pure (op.id == i) | _ => Left ErrInvalidOperationTable
      False <- pure (Set.contains op.name seenNames) | _ => Left (ErrDuplicateName op.name)
      seen1 <- checkFieldsRec sumTree defMap budget seen op.args (map fst fn.params)
      seen2 <- case op.failure of
        Nothing => checkShapeRec sumTree defMap budget seen1 op.result fn.retTy
        Just errSh => case fn.retTy of
          TSum sid => case SM.lookup sid seen1 of
            Just prev =>
              if eqSumRole prev (RoleFallible errSh op.result)
                then Right seen1
                else Left ErrInvalidOperationTable
            Nothing => case stLookup sid sumTree of
              Just [[errTy], [okTy]] => do
                let seen0 = SM.insert sid (RoleFallible errSh op.result) seen1
                seenErr <- checkShapeRec sumTree defMap budget seen0 errSh errTy
                checkShapeRec sumTree defMap budget seenErr op.result okTy
              _ => Left ErrInvalidOperationTable
          _ => Left ErrInvalidOperationTable
      go budget sumTree defMap (S i) (Set.insert op.name seenNames) seen2 moreOps moreFns
    go _ _ _ _ _ _ _ _ = Left ErrInvalidOperationTable

||| Verify ordered IDRC export operations against an already-built `SumTree`
||| of declared sums (reused directly from `UOp.Arena.declaredSumTree` without
||| re-sorting or rebuilding).
public export
verifyExportShapesTree : SumTree (List (List Ty)) -> List WireDef -> List WireOp -> List FnGraph ->
                         Either ContractError ()
verifyExportShapesTree sumTree defs ops fns =
  map (const ()) (verifyExportShapesTreeWith sumTree defs ops fns)

public export
verifyExportShapesAfterAsc : List (Nat, List (List Ty)) -> List WireDef -> List WireOp -> List FnGraph ->
                             Either Nat () -> Either ContractError ()
verifyExportShapesAfterAsc _      _    _   _   (Left _)   = Left ErrInvalidOperationTable
verifyExportShapesAfterAsc sorted defs ops fns (Right ()) = verifyExportShapesTree (fromSorted sorted) defs ops fns

public export
verifyExportShapesSorted : List (Nat, List (List Ty)) -> List WireDef -> List WireOp -> List FnGraph ->
                           Either ContractError ()
verifyExportShapesSorted sorted defs ops fns =
  verifyExportShapesAfterAsc sorted defs ops fns (checkStrictAsc sorted)

||| Structurally verify ordered IDRC export operations against actual module
||| `sums`, decoded `WireDef`s, and ordered root `FnGraph` signatures.
||| Reuses `UOp.Arena.SumTree` and checks back-edges before fuel exhaustion so
||| shared and mutually recursive sums verify consistently and fail closed on
||| mismatched payloads, swapped `Either` arms, or missing nested sums.
public export
verifyExportShapes : List (Nat, List (List Ty)) -> List WireDef -> List WireOp -> List FnGraph ->
                     Either ContractError ()
verifyExportShapes ss defs ops fns = verifyExportShapesSorted (sortByKey ss) defs ops fns

export
0 verifyExportShapesFromDecls : (ds : Declarations) -> (defs : List WireDef) ->
                                (ops : List WireOp) -> (fns : List FnGraph) ->
                                verifyExportShapesTree (declaredSumTree ds) defs ops fns = Right () ->
                                verifyExportShapes (declaredSums ds) defs ops fns = Right ()
verifyExportShapesFromDecls ds defs ops fns ok =
  trans (cong (verifyExportShapesAfterAsc (sortByKey (declaredSums ds)) defs ops fns) (declaredSumTreeAsc ds))
        (trans (cong (\t => verifyExportShapesTree t defs ops fns) (sym (declaredSumTreeEq ds))) ok)

||| Sealed IDRC release contract verified once against the module's declared
||| sums and ordered exported root functions. Retains the interface name,
||| indexed wire definitions, and ordered reachable sum roles.
export
record AdmittedContract (0 contract : List Bits8) (0 rawSums : List (Nat, List (List Ty))) (0 rootFns : List FnGraph) where
  constructor CheckedContract
  iface     : String
  ops       : List WireOp
  defs      : List WireDef
  index     : WireIndex
  reachable : List (Nat, SumRole)
  0 released : decodeRelease contract = Right (ops, defs)
  0 checked  : verifyExportShapes rawSums defs ops rootFns = Right ()

export
contractInterface : AdmittedContract contract ss rootFns -> String
contractInterface (CheckedContract nm _ _ _ _ _ _) = nm

export
contractOps : AdmittedContract contract ss rootFns -> List WireOp
contractOps (CheckedContract _ ops _ _ _ _ _) = ops

export
contractDefs : AdmittedContract contract ss rootFns -> List WireDef
contractDefs (CheckedContract _ _ defs _ _ _ _) = defs

export
contractIndex : AdmittedContract contract ss rootFns -> WireIndex
contractIndex (CheckedContract _ _ _ ix _ _ _) = ix

export
contractReachable : AdmittedContract contract ss rootFns -> List (Nat, SumRole)
contractReachable (CheckedContract _ _ _ _ rs _ _) = rs

export
0 contractReleased : (c : AdmittedContract contract ss rootFns) ->
                     decodeRelease contract = Right (contractOps c, contractDefs c)
contractReleased (CheckedContract _ _ _ _ _ rel _) = rel

export
0 contractChecked : (c : AdmittedContract contract ss rootFns) ->
                    verifyExportShapes ss (contractDefs c) (contractOps c) rootFns = Right ()
contractChecked (CheckedContract _ _ _ _ _ _ chk) = chk

0 releaseNamedEq : (bs : List Bits8) -> {0 nm : String} -> {0 ops : List WireOp} -> {0 defs : List WireDef} ->
                   decodeReleaseNamed bs = Right (nm, ops, defs) ->
                   decodeRelease bs = Right (ops, defs)
releaseNamedEq bs ok = rewrite ok in Refl

0 shapesWithEq : (st : SumTree (List (List Ty))) -> (defs : List WireDef) ->
                 (ops : List WireOp) -> (fns : List FnGraph) ->
                 {0 ix : WireIndex} -> {0 rs : List (Nat, SumRole)} ->
                 verifyExportShapesTreeWith st defs ops fns = Right (ix, rs) ->
                 verifyExportShapesTree st defs ops fns = Right ()
shapesWithEq st defs ops fns ok = rewrite ok in Refl

export
admitLibraryContract : (contract : List Bits8) -> (rawSums : List (Nat, List (List Ty))) -> (rootFns : List FnGraph) ->
                       Either ContractError (AdmittedContract contract rawSums rootFns)
admitLibraryContract contract rawSums rootFns with (decodeReleaseNamed contract) proof rel
  _ | Left err = Left err
  _ | Right (nm, ops, defs) with (checkStrictAsc (sortByKey rawSums)) proof asc
    _ | Left _ = Left ErrInvalidOperationTable
    _ | Right () with (verifyExportShapesTreeWith (fromSorted (sortByKey rawSums)) defs ops rootFns) proof chk
      _ | Left err = Left err
      _ | Right (ix, rs) = Right (CheckedContract nm ops defs ix rs (releaseNamedEq contract rel)
          (trans (cong (verifyExportShapesAfterAsc (sortByKey rawSums) defs ops rootFns) asc)
                 (shapesWithEq (fromSorted (sortByKey rawSums)) defs ops rootFns chk)))

||| Admit a library contract by reusing the already-checked `SumTree` carried
||| on `UOp.Arena.Declarations` (zero re-sorting or rebuilding).
export
admitLibraryContractForDecls : (contract : List Bits8) -> (ds : Declarations) -> (rootFns : List FnGraph) ->
                               Either ContractError (AdmittedContract contract (declaredSums ds) rootFns)
admitLibraryContractForDecls contract ds rootFns with (decodeReleaseNamed contract) proof rel
  _ | Left err = Left err
  _ | Right (nm, ops, defs) with (verifyExportShapesTreeWith (declaredSumTree ds) defs ops rootFns) proof chk
    _ | Left err = Left err
    _ | Right (ix, rs) = Right (CheckedContract nm ops defs ix rs (releaseNamedEq contract rel)
        (verifyExportShapesFromDecls ds defs ops rootFns
          (shapesWithEq (declaredSumTree ds) defs ops rootFns chk)))
