-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Library wire tags are independent of constructor indices, specialization
||| order and the target's private representation of Idris values.
module UOp.Contract

import Data.List
import Data.String
import Data.SortedSet as Set
import UOp.Wire

%default total

-- Separate from source names and from the names of specialized functions.
export
libraryRoot : Nat -> String
libraryRoot n = "idris_export_" ++ show n

export
isLibraryRoot : String -> Bool
isLibraryRoot = isPrefixOf "idris_export_"

-- This name finds candidates. Eligibility still depends on the closed
-- worker body, effects, ownership modes and exact list traversal.
export
mapRoot : Nat -> String
mapRoot n = "idris_map_ordered_" ++ show n

export
isMapRoot : String -> Bool
isMapRoot = isPrefixOf "idris_map_ordered_"

export
atRoot : Nat -> String
atRoot n = "idris_at_home_" ++ show n

export
isAtRoot : String -> Bool
isAtRoot = isPrefixOf "idris_at_home_"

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

Reader : Type -> Type
Reader a = List Bits8 -> Either String (a, List Bits8)

-- IDRC counts are canonical ULEB32 even on 64-bit machines.
export
extent : List Bits8 -> Either String (Nat, List Bits8)
extent bs = do
  (n, _) <- decodeNat (take 5 bs)
  let encoded = encodeNat n
  if n <= 4294967295 && isPrefixOf encoded bs
     then Right (n, drop (length encoded) bs)
     else Left "invalid IDRC extent"

-- Validate before making a host String. Replacing a malformed scalar would
-- give distinct wire identifiers the same name.
characters : List Bits8 -> Either String (List Char)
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
    invalid : Either String (List Char)
    invalid = Left "invalid UTF-8 in IDRC name"
    digit : Bits8 -> Int
    digit c = cast c - 128
    cont : Bits8 -> Bool
    cont c = c >= 128 && c < 192
    consCode : Int -> Either String (List Char) -> Either String (List Char)
    consCode c = map (chr c ::)

label : Reader String
label bs = do
  (n, rest) <- extent bs
  let (bytes, after) = splitAt n rest
  True <- pure (n > 0 && length bytes == n) | _ => Left "empty or truncated IDRC name"
  cs <- characters bytes
  pure (pack cs, after)

shape : Reader WireShape
shape [] = Left "missing IDRC shape"
shape (b :: rest) = case readTag b of
  Nothing => Left "invalid IDRC shape"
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
      False <- pure (Set.contains name seen) | _ => Left ("duplicate IDRC name " ++ name)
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
    _ => Left "invalid IDRC result"

constructors : Reader (List (List WireShape))
constructors bs = do
  (ctors, tail) <- members fields bs
  False <- pure (null ctors) | _ => Left "empty IDRC data type"
  pure (map snd ctors, tail)

export
decodeRelease : List Bits8 -> Either String (List WireOp, List WireDef)
decodeRelease bytes = do
  True <- pure (isPrefixOf releaseHeader bytes) | _ => Left "expected IDRC release contract"
  (_, body) <- label (drop (length releaseHeader) bytes)
  (exports, types) <- members operation body
  (defs, []) <- members constructors types | _ => Left "trailing IDRC bytes"
  let ops = map snd exports
  True <- pure (not (null ops) && sequential 0 ops) | _ => Left "invalid IDRC operation table"
  let names = Set.fromList (map fst defs)
  True <- pure (all (validOp names) ops && all (all (all (valid names)) . snd) defs)
    | _ => Left "unknown IDRC data type"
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
