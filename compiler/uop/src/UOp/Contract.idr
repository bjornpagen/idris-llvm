-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Library wire tags are independent of constructor indices, specialization
||| order and the target's private representation of Idris values.
module UOp.Contract

import Data.List
import Data.String
import Data.SortedSet as Set
import UOp.HashName
import UOp.Wire

%default total

-- Separate from source names and from the names of specialized functions.
export
libraryRoot : Nat -> String
libraryRoot n = "idris_export_" ++ show n

export
isLibraryRoot : String -> Bool
isLibraryRoot = fastHasPrefix "idris_export_"

-- These symbols are minted only for the installed scheduling API.
export
batchRoot : Nat -> String
batchRoot n = "idris_batch_" ++ show n

export
isBatchRoot : String -> Bool
isBatchRoot = fastHasPrefix "idris_batch_"

export
atRoot : Nat -> String
atRoot n = "idris_at_home_" ++ show n

export
isAtRoot : String -> Bool
isAtRoot = fastHasPrefix "idris_at_home_"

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

export
readTag : Bits8 -> Maybe WireTag
readTag b = find (\tag => wireTag tag == b)
  [ WUnit, WBool, WInt, WInt8, WInt16, WInt32, WInt64
  , WBits8, WBits16, WBits32, WBits64, WDouble, WString, WList, WMaybe, WNamed, WBytes ]

public export
data WireShape = Primitive WireTag | Named String | Sequence WireShape | Optional WireShape

public export
record WireOp where
  constructor MkWireOp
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
  | ErrTruncatedContract Nat Nat
  | ErrTrailingContractBytes
  | ErrInvalidOperationTable
  | ErrUnknownDataType

public export
Eq ContractError where
  ErrInvalidExtent           == ErrInvalidExtent           = True
  ErrInvalidUtf8             == ErrInvalidUtf8             = True
  ErrEmptyOrTruncatedName    == ErrEmptyOrTruncatedName    = True
  ErrMissingShape            == ErrMissingShape            = True
  ErrInvalidShapeTag a       == ErrInvalidShapeTag b       = a == b
  ErrDuplicateName a         == ErrDuplicateName b         = a == b
  ErrInvalidResultTag        == ErrInvalidResultTag        = True
  ErrEmptyDataType           == ErrEmptyDataType           = True
  ErrExpectedRelease         == ErrExpectedRelease         = True
  ErrTruncatedContract a1 b1 == ErrTruncatedContract a2 b2 = a1 == a2 && b1 == b2
  ErrTrailingContractBytes   == ErrTrailingContractBytes   = True
  ErrInvalidOperationTable   == ErrInvalidOperationTable   = True
  ErrUnknownDataType         == ErrUnknownDataType         = True
  _                          == _                          = False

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
  show (ErrTruncatedContract expected actual) =
    "truncated IDRC release contract (expected " ++ show expected ++ " bytes, got " ++ show actual ++ ")"
  show ErrTrailingContractBytes = "trailing IDRC bytes"
  show ErrInvalidOperationTable = "invalid IDRC operation table"
  show ErrUnknownDataType       = "unknown IDRC data type"

Reader : Type -> Type
Reader a = List Bits8 -> Either ContractError (a, List Bits8)

-- IDRC counts are canonical ULEB32 even on 64-bit machines.
export
extent : List Bits8 -> Either ContractError (Nat, List Bits8)
extent bs = case decodeNat (take 5 bs) of
  Left _ => Left ErrInvalidExtent
  Right (n, _) =>
    let encoded = encodeNat n
    in if n <= 4294967295 && isPrefixOf encoded bs
         then Right (n, drop (length encoded) bs)
         else Left ErrInvalidExtent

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

operation : Reader WireOp
operation bs = do
  (id, params) <- extent bs
  (args, output) <- fields params
  (result, status) <- shape output
  case status of
    0 :: tail => Right (MkWireOp id args result Nothing, tail)
    1 :: body => do
      (failure, tail) <- shape body
      Right (MkWireOp id args result (Just failure), tail)
    _ => Left ErrInvalidResultTag

constructors : Reader (List (List WireShape))
constructors bs = do
  (ctors, tail) <- members fields bs
  False <- pure (null ctors) | _ => Left ErrEmptyDataType
  pure (map snd ctors, tail)

export
decodeRelease : List Bits8 -> Either ContractError (List WireOp, List WireDef)
decodeRelease bytes = do
  True <- pure (isPrefixOf releaseHeader bytes) | _ => Left ErrExpectedRelease
  (_, body) <- label (drop (length releaseHeader) bytes)
  (exports, types) <- members operation body
  (defs, []) <- members constructors types | _ => Left ErrTrailingContractBytes
  let ops = map snd exports
  True <- pure (not (null ops) && sequential 0 ops) | _ => Left ErrInvalidOperationTable
  let names = Set.fromList (map fst defs)
  True <- pure (all (validOp names) ops && all (all (all (valid names)) . snd) defs)
    | _ => Left ErrUnknownDataType
  pure (ops, map (uncurry MkWireDef) defs)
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
