-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.Stack

import Array.Core
import Data.Buffer
import Data.Fin
import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.Singleton
import Data.SortedMap
import Data.String
import Decidable.Equality
import Linear.ST
import Linear.String.Iterator as StrIter
import UOp.Arena
import UOp.Bits
import UOp.Contract
import UOp.Emit.Error
import UOp.Emit.LLVM.Shard
import public Front
import UOp.ExtSym
import UOp.Pass.FrameCycles
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Release
import UOp.Pass.Pipeline
import UOp.Op
import UOp.Pass.STTables
import UOp.Pass.Graph
import UOp.Pass.Layout
import UOp.Pass.Tail.Loop
import UOp.Rust
import UOp.TargetProofs
import UOp.Literal
import UOp.Types

%hide StrIter.unpack
%default total

public export
record LlvmEmitOptions where
  constructor MkLlvmEmitOptions
  target         : TargetProfile
  checkedRuntime : Bool
  optimize       : Bool
  debugInfo      : Bool
  tracy          : Bool
  programName    : String
  rustImports    : RustRegistry
  frameRoles     : FnFacts FrameRole

public export
data Managed : BackendKind -> ImageKind -> Type where
  NativeImage : Managed BackendCpu ProgramImage
  PortableImage : Managed BackendWasm64 (LibraryImage contract)

-- Retain only the admitted execution and library after lowering. The original
-- graph remains the erased index of every downstream receipt.
export
record OutputSpec (0 hw : HwTarget) (0 imports : RustRegistry) where
  constructor ForImage
  run : Execution hw imports
  kind : ImageKind
  library : ImageLibrary kind

export
outputSpec : SourceGraph hw imports -> OutputSpec hw imports
outputSpec src = ForImage src.intent src.product (sourceLibrary src)

export
emitInput : (src : SourceGraph hw imports) -> Singleton (outputSpec src)
emitInput src = Val (outputSpec src)

0 named : (s : Singleton x) -> s.unVal = x
named (Val _) = Refl

-- Only the checked result determines the callable and runtime conventions.
export
llvmOptions : {0 src : SourceGraph hw imports} -> Singleton (outputSpec src) -> TargetProfile -> RustRegistry ->
              PipelineResult imports hw (subjectOf src) -> LlvmEmitOptions
llvmOptions issued target imports result =
  let run = issued.unVal.run in MkLlvmEmitOptions target run.checked run.improve run.debug run.tracy
                                 run.programName imports (emissionRoles result)

||| Sealed emission image tying layout target, image kind, and Wasm release mode
||| to the exact `SourceGraph` and `PipelineResult` once at admission.
export
data Image : (0 src : SourceGraph hw imports) -> (0 opts : LlvmEmitOptions) -> Type where
  Rendering : {0 src : SourceGraph hw imports} -> {0 tp : TargetProfile} ->
              (0 issued : Singleton (outputSpec src)) -> (p : PipelineResult imports hw (subjectOf src)) ->
              (0 same : tp.hw = hw) ->
              (0 managed : Managed (hwBackend hw) src.product) ->
              (0 physical : machineOutput src.intent.artifact = True) ->
              (0 layoutTarget : hwTargetId (emissionLayouts p).target = hwTargetId hw) ->
              (0 layoutImage : (emissionLayouts p).image = src.product) ->
              (0 wasmRelease : hwBackend hw = BackendWasm64 -> src.intent.checked = False) ->
              Image src (llvmOptions {src} issued tp imports p)

export
sealImage : {0 hw : HwTarget} -> (imports : RustRegistry) ->
            {0 src : SourceGraph hw imports} -> (issued : Singleton (outputSpec src)) -> (tp : TargetProfile) ->
            (p : PipelineResult imports hw (subjectOf src)) ->
            (0 same : tp.hw = hw) ->
            (0 managed : Managed (hwBackend hw) src.product) ->
            (0 physical : machineOutput src.intent.artifact = True) ->
            Either CompileError (Image src (llvmOptions {src} issued tp imports p))
sealImage imports {src} issued tp p same managed physical =
  let 0 targetOk : (hwTargetId (emissionLayouts p).target = hwTargetId hw)
      targetOk = cong hwTargetId (emissionLayoutTarget p)
      0 imageOk : ((emissionLayouts p).image = src.product)
      imageOk = emissionLayoutImage p
      0 mode : issued.unVal.run.checked = src.intent.checked
      mode = cong (\x => x.run.checked) (named issued)
  in case (decEq (hwBackend tp.hw) BackendWasm64, decEq issued.unVal.run.checked False) of
       (Yes _, No _)      => Left CheckedWasm
       (Yes _, Yes isRel) => Right (Rendering issued p same managed physical targetOk imageOk (\_ => trans (sym mode) isRel))
       (No notW, _)       => Right (Rendering issued p same managed physical targetOk imageOk
                                      (\isW => absurd (notW (trans (cong hwBackend same) isW))))

export
(.result) : {0 src : SourceGraph hw imports} -> Image src opts -> PipelineResult imports hw (subjectOf src)
(.result) (Rendering _ result _ _ _ _ _ _) = result

export
(.redZoneBytes) : TargetProfile -> Nat
(.redZoneBytes) tp = case tp.targetId of
  TgtMac _ => 128
  TgtIos _ => 128
  TgtX86 _ => 128
  _        => 0

insertMaxStr : String -> Nat -> StrMap Nat -> StrMap Nat
insertMaxStr k v m =
  case smLookup k m of
    Just old => smInsert k (maxOf old v) m
    Nothing  => smInsert k v m

smEntries : StrMap v -> List (String, v)
smEntries m = go m []
  where
    go : StrMap v -> List (String, v) -> List (String, v)
    go SME acc = acc
    go (SMT _ l _ k v r) acc = go l ((k, v) :: go r acc)

public export
record StackReport where
  constructor MkStackReport
  maxFrameBytes, maxStackBytes : Nat

public export
Show StackReport where
  show r = "maxFrame=" ++ show r.maxFrameBytes ++ "B maxStack=" ++ show r.maxStackBytes ++ "B"

-- Both tail conventions move the argument area on a replacement, and take
-- the same arguments in registers on x86-64. The anchor is just
-- above the incoming arguments, including padding. The saved PC on x86
-- is charged by the ordinary caller and stays constant on a replacement.
export
returnSlot : TargetProfile -> Nat
returnSlot tp = if isX86Target tp.targetId then wordBytes else 0

-- Both scalar register banks cover this prefix. After the first aggregate
-- a bank may have been exhausted by a consecutive group. Allow every
-- remaining value on the stack. A builder is four machine words.
scalarArg : (Nat -> Either VerifyError (Bool, Nat)) -> Ty -> Either VerifyError Bool
scalarArg _ (TProd (_ :: _)) = Right False
scalarArg _ TBuilder = Right False
scalarArg _ (TVec _ _) = Right False
scalarArg sumArg (TSum sid) = Builtin.fst <$> sumArg sid
scalarArg _ _ = Right True

-- A fixed vector can be split, widened or scalarized. Allow each lane
-- one native vector slot and up to another slot of alignment padding.
mutual
  argumentBytes : (Nat -> Either VerifyError (Bool, Nat)) -> Nat -> Ty -> Either VerifyError Nat
  argumentBytes sumArg v (TProd (t :: ts)) = [| (+) (argumentBytes sumArg v t) (fieldBytes sumArg v ts) |]
  argumentBytes _      v (TVec n _) = Right (n * (v + v))
  argumentBytes _      _ TBuilder = Right builderBytes
  argumentBytes sumArg _ (TSum sid) = Builtin.snd <$> sumArg sid
  argumentBytes _      _ _ = Right wordBytes

  fieldBytes : (Nat -> Either VerifyError (Bool, Nat)) -> Nat -> List Ty -> Either VerifyError Nat
  fieldBytes _      _ [] = Right 0
  fieldBytes sumArg v (t :: ts) = [| (+) (argumentBytes sumArg v t) (fieldBytes sumArg v ts) |]

-- Reserve ordinary arguments too. A caller may adjust its stack at
-- the call site instead of reserving a fixed outgoing area at entry.
incomingAreaWith : (Nat -> Either VerifyError (Bool, Nat)) -> TargetProfile -> CallConv -> Ty -> List (Ty, a) -> Either VerifyError Nat
incomingAreaWith sumArg tp cc result args = do
  let registers : Nat = if isArm64Target tp.targetId then 8
                        else if isX86Target tp.targetId then 6
                        else 0
      slot = if cc == CCTail then returnSlot tp else 0
      simd = if isX86Target tp.targetId then divNatNZ (hwVectorBits tp.hw) 8 ItIsSucc else 16
  retScalar <- scalarArg sumArg result
  argBytes <- spilled simd (if retScalar then registers else 0) args
  let raw = if retScalar then argBytes else wordBytes + argBytes
  Right (if registers == 0 then 0 else minus (16 * divNatNZ (raw + slot + 15) 16 ItIsSucc) slot)
  where
    spilled : Nat -> Nat -> List (Ty, a) -> Either VerifyError Nat
    spilled _ _ [] = Right 0
    spilled v (S k) ((t, _) :: rest) = do
      sc <- scalarArg sumArg t
      if sc then spilled v k rest else [| (+) (argumentBytes sumArg v t) (spilled v 0 rest) |]
    spilled v Z ((t, _) :: rest) = [| (+) (argumentBytes sumArg v t) (spilled v 0 rest) |]

sumArgFor : LayoutTable -> Nat -> Either VerifyError (Bool, Nat)
sumArgFor lays = go (sumCount lays)
  where
    go : Nat -> Nat -> Either VerifyError (Bool, Nat)
    go Z sid = Left (ErrOpenType (TSum sid))
    go (S fuel) sid = case findSum sid lays of
      Nothing => Left (ErrOpenType (TSum sid))
      Just si => case si.repr of
        InlineUnion UTNone [(_, TSum inner)] _ => go fuel inner
        InlineUnion UTNone [(_, TProd (_ :: _))] sa => Right (False, max wordBytes (alignUp sa.byteSize A8))
        InlineUnion UTNone [(_, TBuilder)] sa => Right (False, max wordBytes (alignUp sa.byteSize A8))
        InlineUnion UTNone [(_, TVec _ _)] sa => Right (False, max wordBytes (alignUp sa.byteSize A8))
        InlineUnion UTNone [_] _ => Right (True, wordBytes)
        InlineUnion _ _ sa => Right (False, max wordBytes (alignUp sa.byteSize A8))
        _ => Right (True, wordBytes)

incomingArea : LayoutTable -> TargetProfile -> CallConv -> Ty -> List (Ty, a) -> Either VerifyError Nat
incomingArea lays = incomingAreaWith (sumArgFor lays)

||| Scalar-only incoming area for checked Rust leaves (rejects any `TSum` argument/result).
export
rustIncomingArea : TargetProfile -> Ty -> List (Ty, a) -> Either VerifyError Nat
rustIncomingArea tp = incomingAreaWith (\sid => Left (ErrOpenType (TSum sid))) tp CCC

record StackActivation where
  constructor Calls
  symbol : String
  incoming : Nat
  edges : List (FnId, Transfer)

-- A component shares one bound across all its entries.
Vertices : Type -> Type
Vertices s = STMap FnId s (List StackActivation)

record Component where
  constructor TogetherAt
  indices : List FnId
  frames : List StackActivation
  depthBound : Nat

export
data StackPlan = Components TargetProfile (Bound Functions) RustRegistry (List String) (List String) (StrMap ()) (List Component)

-- A clone needs a backend ownership record. Its spelling proves nothing.
ownsFrame : List RustPackage -> StackPlan -> String -> Bool
ownsFrame imports (Components _ _ registry _ _ names _) name =
  isJust (smLookup name names)
  || maybe False (\leaf => leaf.pkgKind /= SealedRuntime) (resolveImport registry name)
  || any (\p => p.pkgKind /= SealedRuntime && isJust (lookup name p.helpers)) imports

ownership : List RustPackage -> StackPlan -> StrMap Nat -> Either CompileError ()
ownership imports plan@(Components _ _ _ keys _ _ _) rows = do
  unless (map (.digest) imports == keys) (Left BadRustReceipt)
  for_ (smEntries rows) $ \(name,_) =>
    unless (ownsFrame imports plan name) (Left (UnownedFrame name))

mapShardError : ShardError -> CompileError
mapShardError ShardWrongUnits         = WrongUnits
mapShardError (ShardEmptyUnits n got) = EmptyUnits n got

-- Zero-allocation ASCII slice helpers used by backend frame-size and symbol parsers.
isAsciiStr : String -> Bool
isAsciiStr s = stringByteLength s == prim__strLength s

isAsciiSpace : Char -> Bool
isAsciiSpace c = c == ' ' || c == '\t' || c == '\f' || c == '\v'

isAsciiDigit : Char -> Bool
isAsciiDigit c = c >= '0' && c <= '9'

asciiDigitVal : Nat -> Char -> Maybe Nat
asciiDigitVal base c =
  if c >= '0' && c <= '9' then Just (cast (ord c - ord '0'))
  else if base == 16 && c >= 'a' && c <= 'f' then Just (10 + cast (ord c - ord 'a'))
  else if base == 16 && c >= 'A' && c <= 'F' then Just (10 + cast (ord c - ord 'A'))
  else Nothing

allAsciiDigitsFrom : String -> Int -> Int -> Nat -> Bool
allAsciiDigitsFrom _ _ _ Z = True
allAsciiDigitsFrom s end i (S k) =
  if i >= end then True
  else isAsciiDigit (StrIter.strCharAt s i) && allAsciiDigitsFrom s end (i + 1) k

fuelBetween : Int -> Int -> Nat
fuelBetween start end = if end <= start then Z else cast (end - start)

skipWs : String -> Int -> Int -> Nat -> Int
skipWs _ _ i Z = i
skipWs s end i (S k) =
  if i >= end then end
  else if isAsciiSpace (StrIter.strCharAt s i) then skipWs s end (i + 1) k
  else i

scanNonWs : String -> Int -> Int -> Nat -> Int
scanNonWs _ _ i Z = i
scanNonWs s end i (S k) =
  if i >= end then end
  else if isAsciiSpace (StrIter.strCharAt s i) then i
  else scanNonWs s end (i + 1) k

nextTok : String -> Int -> Int -> (Int, Int)
nextTok s pos end =
  let ts = skipWs s end pos (fuelBetween pos end)
      te = scanNonWs s end ts (fuelBetween ts end)
  in (ts, te)

sliceMatchAt : String -> Int -> String -> Int -> Nat -> Bool
sliceMatchAt _ _ _ _ Z = True
sliceMatchAt s si lit li (S k) =
  StrIter.strCharAt s si == StrIter.strCharAt lit li && sliceMatchAt s (si + 1) lit (li + 1) k

sliceEq : String -> Int -> Int -> String -> Bool
sliceEq s start end lit =
  let ln : Int = prim__strLength lit
  in end - start == ln && sliceMatchAt s start lit 0 (cast ln)

sliceStartsWith : String -> Int -> Int -> String -> Bool
sliceStartsWith s start end pfx =
  let ln : Int = prim__strLength pfx
  in end - start >= ln && sliceMatchAt s start pfx 0 (cast ln)

sliceEndsWith : String -> Int -> Int -> String -> Bool
sliceEndsWith s start end sfx =
  let ln : Int = prim__strLength sfx
  in end - start >= ln && sliceMatchAt s (end - ln) sfx 0 (cast ln)

trimRight : String -> Int -> Int -> Nat -> Int
trimRight _ start end Z = max start end
trimRight s start end (S k) =
  if end <= start then start
  else if isAsciiSpace (StrIter.strCharAt s (end - 1)) then trimRight s start (end - 1) k
  else end

trimSlice : String -> Int -> Int -> (Int, Int)
trimSlice s start end =
  let a = skipWs s end start (fuelBetween start end)
      b = trimRight s a end (fuelBetween a end)
  in (a, b)

parseRadixSlice : Nat -> String -> Int -> Int -> Maybe Nat
parseRadixSlice base s rawStart rawEnd =
  let (start, endPos) = trimSlice s rawStart rawEnd
      body = if base == 16 && endPos - start >= 2 && StrIter.strCharAt s start == '0' &&
                (StrIter.strCharAt s (start + 1) == 'x' || StrIter.strCharAt s (start + 1) == 'X')
               then start + 2 else start
  in if body >= endPos then Nothing else go endPos (fuelBetween body endPos) body 0
  where
    go : Int -> Nat -> Int -> Nat -> Maybe Nat
    go _ Z _ acc = Just acc
    go endPos (S k) i acc =
      if i >= endPos then Just acc
      else case asciiDigitVal base (StrIter.strCharAt s i) of
        Nothing => Nothing
        Just d  => go endPos k (i + 1) (acc * base + d)

nextLineEnd : String -> Int -> Int -> Nat -> Int
nextLineEnd _ _ i Z = i
nextLineEnd s end i (S k) =
  if i >= end then end
  else let c = StrIter.strCharAt s i
       in if c == '\n' || c == '\r' then i else nextLineEnd s end (i + 1) k

skipNewline : String -> Int -> Int -> Int
skipNewline s i end =
  if i >= end then end
  else case StrIter.strCharAt s i of
    '\r' => if i + 1 < end && StrIter.strCharAt s (i + 1) == '\n' then i + 2 else i + 1
    '\n' => i + 1
    _    => i

nextComma : String -> Int -> Int -> Nat -> Int
nextComma _ _ i Z = i
nextComma s end i (S k) =
  if i >= end then end
  else if StrIter.strCharAt s i == ',' then i else nextComma s end (i + 1) k

-- Sealed backend frame-size parsers (zero-alloc ASCII fast path; StrIter fallback for non-ASCII).
parseRadixNat : Nat -> String -> Maybe Nat
parseRadixNat base s =
  if isAsciiStr s
    then parseRadixSlice base s 0 (prim__strLength s)
    else
      let t = trim s
          body = if base == 16 && (isPrefixOf "0x" t || isPrefixOf "0X" t)
                   then substr 2 (length t) t else t
      in case unpack body of
           [] => Nothing
           cs => foldlM (\acc, c => map (\d => acc * base + d) (asciiDigitVal base c)) 0 cs

public export
parseDecNat : String -> Maybe Nat
parseDecNat = parseRadixNat 10

-- Constant character jump tables for LLVM's prolog-epilog warning format (zero heap alloc).
-- "stack frame size (" (18 chars, indices 0..17)
markerChar : Int -> Char
markerChar 0  = 's'; markerChar 1  = 't'; markerChar 2  = 'a'; markerChar 3  = 'c'
markerChar 4  = 'k'; markerChar 5  = ' '; markerChar 6  = 'f'; markerChar 7  = 'r'
markerChar 8  = 'a'; markerChar 9  = 'm'; markerChar 10 = 'e'; markerChar 11 = ' '
markerChar 12 = 's'; markerChar 13 = 'i'; markerChar 14 = 'z'; markerChar 15 = 'e'
markerChar 16 = ' '; markerChar 17 = '('; markerChar _  = '\0'

-- " exceeds limit (0) in function '" (32 chars, indices 0..31)
sepChar : Int -> Char
sepChar 0  = ' '; sepChar 1  = 'e'; sepChar 2  = 'x'; sepChar 3  = 'c'
sepChar 4  = 'e'; sepChar 5  = 'e'; sepChar 6  = 'd'; sepChar 7  = 's'
sepChar 8  = ' '; sepChar 9  = 'l'; sepChar 10 = 'i'; sepChar 11 = 'm'
sepChar 12 = 'i'; sepChar 13 = 't'; sepChar 14 = ' '; sepChar 15 = '('
sepChar 16 = '0'; sepChar 17 = ')'; sepChar 18 = ' '; sepChar 19 = 'i'
sepChar 20 = 'n'; sepChar 21 = ' '; sepChar 22 = 'f'; sepChar 23 = 'u'
sepChar 24 = 'n'; sepChar 25 = 'c'; sepChar 26 = 't'; sepChar 27 = 'i'
sepChar 28 = 'o'; sepChar 29 = 'n'; sepChar 30 = ' '; sepChar 31 = '\''
sepChar _  = '\0'

-- A warning can straddle any two steps. Before the marker we ignore ordinary
-- diagnostics. Once inside a report it must be complete.
data ReportCursor = Seeking Int Bool | SizeDigits (Maybe Nat)
                  | Separator Nat Int | Symbol Nat (List Char)

parseWarnStackSizes : String -> Either CompileError (StrMap Nat)
parseWarnStackSizes txt =
  if isAsciiStr txt
    then let len : Int = prim__strLength txt
         in seek len (cast len) 0 0 False smEmpty
    else do
      (Seeking _ _, rows) <- StrIter.foldl step (Right (Seeking 0 False, smEmpty)) txt
        | _ => Left (UnreadReport "incomplete stack frame size")
      pure rows
  where
    mutual
      seek : Int -> Nat -> Int -> Int -> Bool -> StrMap Nat -> Either CompileError (StrMap Nat)
      seek _ Z _ _ _ rows = Right rows
      seek len (S k) i matched priorS rows =
        if i >= len then Right rows
        else let c = StrIter.strCharAt txt i
                 m' = if c == markerChar matched then matched + 1
                      else if priorS && c == 't' then 2
                      else if c == 's' then 1
                      else 0
             in if m' == 18
                  then digits len k (i + 1) False 0 rows
                  else seek len k (i + 1) m' (c == 's') rows

      digits : Int -> Nat -> Int -> Bool -> Nat -> StrMap Nat -> Either CompileError (StrMap Nat)
      digits _ Z _ _ _ _ = Left (UnreadReport "incomplete stack frame size")
      digits len (S k) i hasDigit sz rows =
        if i >= len then Left (UnreadReport "incomplete stack frame size")
        else let c = StrIter.strCharAt txt i
             in if isAsciiDigit c
                  then digits len k (i + 1) True (sz * 10 + cast (ord c - ord '0')) rows
                  else if hasDigit && c == ')'
                         then sep len k (i + 1) sz 0 rows
                         else Left (UnreadReport "bad stack frame size")

      sep : Int -> Nat -> Int -> Nat -> Int -> StrMap Nat -> Either CompileError (StrMap Nat)
      sep _ Z _ _ _ _ = Left (UnreadReport "incomplete stack frame size")
      sep len (S k) i sz idx rows =
        if i >= len then Left (UnreadReport "incomplete stack frame size")
        else if StrIter.strCharAt txt i /= sepChar idx
               then Left (UnreadReport "bad stack frame warning")
               else if idx == 31
                      then sym len k (i + 1) sz (i + 1) rows
                      else sep len k (i + 1) sz (idx + 1) rows

      sym : Int -> Nat -> Int -> Nat -> Int -> StrMap Nat -> Either CompileError (StrMap Nat)
      sym _ Z _ _ _ _ = Left (UnreadReport "incomplete stack frame size")
      sym len (S k) i sz start rows =
        if i >= len then Left (UnreadReport "incomplete stack frame size")
        else case StrIter.strCharAt txt i of
          '\'' => if i == start
                    then Left (UnreadReport "empty function")
                    else seek len k (i + 1) 0 False (insertMaxStr (prim__strSubstr start (i - start) txt) sz rows)
          '\n' => Left (UnreadReport "unterminated function")
          _    => sym len k (i + 1) sz start rows

    -- Non-ASCII fallback: uses StrIter.foldl + jump tables (never unpacks marker/sep).
    advance : ReportCursor -> StrMap Nat -> Char -> Either CompileError (ReportCursor, StrMap Nat)
    advance (Seeking matched priorS) rows c =
      let m' = if c == markerChar matched then matched + 1
               else if priorS && c == 't' then 2
               else if c == 's' then 1
               else 0
      in Right (if m' == 18 then SizeDigits Nothing else Seeking m' (c == 's'), rows)
    advance (SizeDigits n) rows c =
      if isAsciiDigit c
        then Right (SizeDigits (Just (fromMaybe 0 n * 10 + cast (ord c - ord '0'))), rows)
        else case (n, c) of
          (Just sz, ')') => Right (Separator sz 0, rows)
          _ => Left (UnreadReport "bad stack frame size")
    advance (Separator sz idx) rows c =
      if c /= sepChar idx then Left (UnreadReport "bad stack frame warning")
      else Right (if idx == 31 then Symbol sz [] else Separator sz (idx + 1), rows)
    advance (Symbol sz cs) rows '\'' = case cs of
      [] => Left (UnreadReport "empty function")
      _ => Right (Seeking 0 False, insertMaxStr (pack (reverse cs)) sz rows)
    advance (Symbol _ _) _ '\n' = Left (UnreadReport "unterminated function")
    advance (Symbol sz cs) rows c = Right (Symbol sz (c :: cs), rows)

    step : Either CompileError (ReportCursor, StrMap Nat) -> Char -> Either CompileError (ReportCursor, StrMap Nat)
    step acc c = acc >>= \(cursor, rows) => advance cursor rows c

||| Parse ELF `llvm-readobj --stack-sizes` output.
objectFrames : String -> String -> Either CompileError (StrMap Nat)
objectFrames path txt =
  if isAsciiStr txt
    then let len : Int = prim__strLength txt
         in seekHeader len (cast len) 0
    else entries smEmpty (drop 1 (dropWhile (/= "StackSizes [") (map trim (lines txt))))
  where
    lineOf : Int -> Int -> (Int, Int, Int)
    lineOf len pos =
      let le = nextLineEnd txt len pos (fuelBetween pos len)
          (a, b) = trimSlice txt pos le
      in (a, b, skipNewline txt le len)

    addNames : Nat -> Int -> Int -> Nat -> StrMap Nat -> StrMap Nat
    addNames _ _ _ Z acc = acc
    addNames bytes start end (S k) acc =
      let ce = nextComma txt end start (fuelBetween start end)
          (ns, ne) = trimSlice txt start ce
          acc' = insertMaxStr (prim__strSubstr ns (ne - ns) txt) bytes acc
      in if ce >= end then acc' else addNames bytes (ce + 1) end k acc'

    entriesFast : Int -> Nat -> Int -> StrMap Nat -> Either CompileError (StrMap Nat)
    entriesFast _ Z _ _ = Left (CutFrames path)
    entriesFast len (S k) pos acc =
      if pos >= len then Left (CutFrames path)
      else let (ls, le, next1) = lineOf len pos
           in if sliceEq txt ls le "]" then Right acc
              else if sliceEq txt ls le "Entry {" then
                if next1 >= len then Left (CutFrames path)
                else let (ns, ne, next2) = lineOf len next1
                     in if next2 >= len then Left (CutFrames path)
                        else let (ss, se, next3) = lineOf len next2
                             in if next3 >= len then Left (CutFrames path)
                                else let (cs, ce, next4) = lineOf len next3
                                     in if not (sliceEq txt cs ce "}") then Left (UnreadFrames path (prim__strSubstr cs (ce - cs) txt))
                                        else if not (sliceStartsWith txt ns ne "Functions: [" && sliceEndsWith txt ns ne "]")
                                          then Left (UnreadFrames path (prim__strSubstr ns (ne - ns) txt))
                                        else case (if sliceStartsWith txt ss se "Size:" then parseRadixSlice 16 txt (ss + 5) se else Nothing) of
                                          Nothing => Left (UnreadFrames path (prim__strSubstr ss (se - ss) txt))
                                          Just bytes => entriesFast len k next4 (addNames bytes (ns + 12) (ne - 1) (S (fuelBetween (ns + 12) (ne - 1))) acc)
              else Left (UnreadFrames path (prim__strSubstr ls (le - ls) txt))

    seekHeader : Int -> Nat -> Int -> Either CompileError (StrMap Nat)
    seekHeader _ Z _ = Right smEmpty
    seekHeader len (S k) pos =
      if pos >= len then Right smEmpty
      else let (ls, le, next) = lineOf len pos
           in if sliceEq txt ls le "StackSizes [" then entriesFast len k next smEmpty else seekHeader len k next

    entries : StrMap Nat -> List String -> Either CompileError (StrMap Nat)
    entries acc ("]" :: _) = Right acc
    entries acc ("Entry {" :: names :: size :: "}" :: rest) =
      if not (isPrefixOf "Functions: [" names && isSuffixOf "]" names) then Left (UnreadFrames path names) else
      case (if isPrefixOf "Size:" size then parseRadixNat 16 (substr 5 (length size) size) else Nothing) of
        Nothing => Left (UnreadFrames path size)
        Just bytes => entries (Prelude.foldl (\m, fn => insertMaxStr (trim fn) bytes m) acc
                                     (forget (split (== ',') (substr 12 (minus (length names) 13) names)))) rest
    entries _ (line :: _) = Left (UnreadFrames path line)
    entries _ [] = Left (CutFrames path)

-- Prologue insertion reports every emitted machine function, including
-- zero-byte leaves. Warnings cover only positive sizes and never constitute
-- a census. Cross-check their sizes and retain unowned-clone diagnostics.
export
data MachineRows = Observed (StrMap Nat)

export
machineRows : String -> Either CompileError MachineRows
machineRows text = do
  warnings <- parseWarnStackSizes text
  allRows <- if isAsciiStr text
               then let len : Int = prim__strLength text
                    in scanLines len (cast len) 0 smEmpty
               else foldlM parseUnicode smEmpty (lines text)
  for_ (smEntries warnings) $ \(name, bytes) =>
    unless (smLookup name allRows == Just bytes) (Left (UnreadFrames name "inconsistent backend report"))
  pure (Observed allRows)
  where
    scanLine : Int -> Int -> Nat -> Int -> Bool -> Int -> Int -> StrMap Nat -> Either CompileError (StrMap Nat)
    scanLine _ _ Z _ _ _ _ rows = Right rows
    scanLine ls le (S k) pos hasPrev prevS prevE rows =
      let (ts, te) = nextTok text pos le
      in if ts >= te then Right rows
         else if hasPrev && sliceEq text ts te "stack" then
           let (t2s, t2e) = nextTok text te le
           in if sliceEq text t2s t2e "bytes" then
                let (t3s, t3e) = nextTok text t2e le
                in if sliceEq text t3s t3e "in" then
                     let (t4s, t4e) = nextTok text t3e le
                     in if sliceEq text t4s t4e "function" then
                          let (ss, se) = nextTok text t4e le
                          in if ss >= se then Left (UnreadReport (prim__strSubstr ls (le - ls) text))
                             else case parseRadixSlice 10 text prevS prevE of
                               Nothing => Left (UnreadReport (prim__strSubstr ls (le - ls) text))
                               Just size =>
                                 if se - ss > 2 && StrIter.strCharAt text ss == '\'' && StrIter.strCharAt text (se - 1) == '\''
                                   then Right (insertMaxStr (prim__strSubstr (ss + 1) (se - ss - 2) text) size rows)
                                   else Left (UnreadReport (prim__strSubstr ls (le - ls) text))
                        else scanLine ls le k te True ts te rows
                   else scanLine ls le k te True ts te rows
              else scanLine ls le k te True ts te rows
         else scanLine ls le k te True ts te rows

    scanLines : Int -> Nat -> Int -> StrMap Nat -> Either CompileError (StrMap Nat)
    scanLines _ Z _ rows = Right rows
    scanLines len (S k) pos rows =
      if pos >= len then Right rows
      else let le = nextLineEnd text len pos (fuelBetween pos len)
               next = skipNewline text le len
           in scanLine pos le (S (fuelBetween pos le)) pos False 0 0 rows >>= scanLines len k next

    parseUnicode : StrMap Nat -> String -> Either CompileError (StrMap Nat)
    parseUnicode rows line = scan (words line)
      where
        scan : List String -> Either CompileError (StrMap Nat)
        scan (n :: "stack" :: "bytes" :: "in" :: "function" :: rest) = do
          (sym :: _) <- pure rest | _ => Left (UnreadReport line)
          Just size <- pure (parseDecNat n) | _ => Left (UnreadReport line)
          let len = length sym
          unless (len > 2 && isPrefixOf "'" sym && isSuffixOf "'" sym) (Left (UnreadReport line))
          pure (insertMaxStr (substr 1 (minus len 2) sym) size rows)
        scan (_ :: more) = scan more
        scan [] = Right rows

-- A runtime definition can acquire a new name during promotion. Its
-- defining backend task stays attached to the selected bitcode digest.
public export
data ObjectOwner = ProgramTask | RuntimeTask String

public export
data SymbolCensus
  = AllOwned (List String)
  | UnownedSymbols (List String)

-- Reject both an unplanned program definition and a runtime definition
-- colliding with the plan. Mach-O's local section labels have no frame.
export
classifyObjectSymbols : ObjectOwner -> List RustPackage -> StackPlan -> String -> SymbolCensus
classifyObjectSymbols owner imports plan@(Components tp _ _ _ _ _ _) report =
  let (owned, bad) = if isAsciiStr report
                       then let len : Int = prim__strLength report
                            in scanLines len (cast len) 0 [] []
                       else foldl step ([], []) (lines report)
  in case bad of
       [] => AllOwned (reverse owned)
       _  => UnownedSymbols (reverse bad)
  where
    sectionLabelSlice : Int -> Int -> Bool
    sectionLabelSlice s e =
      tp.isDarwin && e - s > 4 &&
      StrIter.strCharAt report s == 'l' &&
      StrIter.strCharAt report (s + 1) == 't' &&
      StrIter.strCharAt report (s + 2) == 'm' &&
      StrIter.strCharAt report (s + 3) == 'p' &&
      allAsciiDigitsFrom report e (s + 4) (fuelBetween (s + 4) e)

    belongs : String -> Bool
    belongs sym = case owner of
      ProgramTask => ownsFrame imports plan sym
      RuntimeTask _ => not (ownsFrame imports plan sym)

    scanLines : Int -> Nat -> Int -> List String -> List String -> (List String, List String)
    scanLines _ Z _ os bs = (os, bs)
    scanLines len (S k) pos os bs =
      if pos >= len then (os, bs)
      else let le = nextLineEnd report len pos (fuelBetween pos len)
               next = skipNewline report le len
               (t0s, t0e) = nextTok report pos le
           in if t0s >= t0e then scanLines len k next os bs
              else let (t1s, t1e) = nextTok report t0e le
                       (t2s, t2e) = nextTok report t1e le
                       (t3s, t3e) = nextTok report t2e le
                       (t4s, t4e) = nextTok report t3e le
                   in if t3s < t3e && t4s >= t4e then
                        let isCode = t1e - t1s == 1 &&
                                     let c = StrIter.strCharAt report t1s
                                     in (c == 'T' || c == 'W' || (c == 't' && not (sectionLabelSlice t0s t0e)))
                        in if not isCode then scanLines len k next os bs
                           else let sStart = if tp.isDarwin && StrIter.strCharAt report t0s == '_' then t0s + 1 else t0s
                                    sym = prim__strSubstr sStart (t0e - sStart) report
                                in if belongs sym then scanLines len k next (sym :: os) bs
                                   else scanLines len k next os (sym :: bs)
                      else scanLines len k next os (prim__strSubstr pos (le - pos) report :: bs)

    stripSym : String -> String
    stripSym sym = if tp.isDarwin && isPrefixOf "_" sym then substr 1 (length sym) sym else sym

    sectionLabel : String -> Bool
    sectionLabel raw =
      tp.isDarwin &&
      let len : Int = prim__strLength raw
      in len > 4 && isAsciiStr raw &&
         StrIter.strCharAt raw 0 == 'l' &&
         StrIter.strCharAt raw 1 == 't' &&
         StrIter.strCharAt raw 2 == 'm' &&
         StrIter.strCharAt raw 3 == 'p' &&
         allAsciiDigitsFrom raw len 4 (fuelBetween 4 len)

    step : (List String, List String) -> String -> (List String, List String)
    step acc@(os, bs) row = case words row of
      [raw, kind, _, _] =>
        if (kind /= "T" && kind /= "t" && kind /= "W") || (kind == "t" && sectionLabel raw) then acc
        else let sym = stripSym raw
             in if belongs sym then (sym :: os, bs) else (os, sym :: bs)
      [] => acc
      _ => (os, row :: bs)

-- Mach-O text aliases share a single machine entry point. LLVM emits one
-- frame measurement for that code. Keep every owned name in the receipt.
export
textEntryFrames : String -> MachineRows -> List String -> Either CompileError MachineRows
textEntryFrames report measured@(Observed rows) names =
  if all (\n => isJust (smLookup n rows)) names then Right measured else do
    let entries = mapMaybe textEntry (lines report)
    byAddress <- foldlM witness smEmpty entries
    Right (Observed (foldl (fill byAddress) rows entries))
  where
    textEntry : String -> Maybe (String, String)
    textEntry line = case words line of
      [raw, kind, address, _] =>
        if (kind == "T" || kind == "t") && isPrefixOf "_" raw &&
           address /= "" && all isHexDigit (unpack address)
          then Just (substr 1 (length raw) raw, address)
          else Nothing
      _ => Nothing
    witness : StrMap Nat -> (String, String) -> Either CompileError (StrMap Nat)
    witness seen (name, address) = case smLookup name rows of
      Nothing => Right seen
      Just n => case smLookup address seen of
        Nothing => Right (smInsert address n seen)
        Just m => if n == m then Right seen else Left (UnreadFrames name "conflicting entry sizes")
    fill : StrMap Nat -> StrMap Nat -> (String, String) -> StrMap Nat
    fill sizes acc (name, address) = case smLookup address sizes of
      Just n => smInsert name n acc
      Nothing => acc

export
sizesFor : MachineRows -> List String -> Either CompileError String
sizesFor (Observed rows) ns = go [] ns
  where
    go : List String -> List String -> Either CompileError String
    go acc [] = Right (fastConcat (reverse acc))
    go acc (n :: rest) = case smLookup n rows of
      Just size => go ((show size ++ " stack bytes in function '" ++ n ++ "'\n") :: acc) rest
      Nothing => Left (MissingFrameReceipt n)

export
data FrameCapture : Type where
  MkFrameCapture : StrMap Nat -> FrameCapture

export
captureCodegen : String -> Either CompileError FrameCapture
captureCodegen txt = do
  Observed rows <- machineRows txt
  Right (MkFrameCapture rows)

export
captureElfReadObj : String -> String -> Either CompileError FrameCapture
captureElfReadObj path txt = MkFrameCapture <$> objectFrames path txt

export
captureFreshObject : ObjectOwner -> MachineRows -> List String -> Either CompileError FrameCapture
captureFreshObject owner (Observed rows) ns = go smEmpty ns
  where
    go : StrMap Nat -> List String -> Either CompileError FrameCapture
    go kept [] = Right (MkFrameCapture $ case owner of
      ProgramTask => kept
      RuntimeTask _ => smEmpty)
    go kept (n :: rest) = case smLookup n rows of
      Just sz => go (insertMaxStr n sz kept) rest
      Nothing => Left (MissingFrameReceipt n)

export
captureElfObject : ObjectOwner -> String -> String -> List String -> Either CompileError FrameCapture
captureElfObject owner path txt names = do
  rows <- objectFrames path txt
  captureFreshObject owner (Observed rows) names

export
captureLinkedObject : ObjectOwner -> List String -> String -> Either CompileError FrameCapture
captureLinkedObject owner ns txt = do
  measured@(Observed rows) <- machineRows txt
  exact <- sizesFor measured ns
  unless (exact == txt) (Left (UnreadReport "object frame inventory"))
  -- The runtime has a separate stack reserve. Its census must still
  -- match the machine object before we charge just the program rows.
  Right $ MkFrameCapture $ case owner of
    ProgramTask => rows
    RuntimeTask _ => smEmpty

export
data Measured : StackPlan -> Type where
  Claimed : {0 imports : List RustPackage} -> (rows : StrMap Nat) ->
            (0 exact : ownership imports plan rows = Right ()) -> Measured plan

-- The raw plan is an upper bound on calls. Inlined and removed bodies
-- retain their edges but need no separate local frame. Complete the map
-- only after checking the backend census and ownership.
claimFrames : List RustPackage -> (plan : StackPlan) -> StrMap Nat -> Either CompileError (Measured plan)
claimFrames imports plan rows with (ownership imports plan rows) proof exact
  _ | Left err = Left err
  _ | Right () = Right (Claimed {imports} rows exact)

completeFrames : StackPlan -> StrMap Nat -> StrMap Nat
completeFrames (Components _ _ _ _ _ names _) rows =
  foldl (\acc, (n, _) => insertMaxStr n 0 acc) rows (smEntries names)

export
claimBackendFrames : List RustPackage -> (plan : StackPlan) -> List FrameCapture ->
                     Either CompileError (Measured plan)
claimBackendFrames imports plan@(Components _ _ _ _ entries _ _) captures = do
  let observed = foldl merge smEmpty captures
  for_ entries $ \entry =>
    unless (isJust (smLookup entry observed)) (Left (MissingFrameReceipt entry))
  claimFrames imports plan (completeFrames plan observed)
  where
    merge : StrMap Nat -> FrameCapture -> StrMap Nat
    merge acc (MkFrameCapture fresh) =
      foldl (\m, (k, v) => insertMaxStr k v m) acc (smEntries fresh)

export
frameSizes : Measured plan -> StrMap Nat
frameSizes (Claimed rows _) = rows

lost : VerifyError -> CompileError
lost = BrokenGraph . ErrAdmitVerify

-- Only entry-reachable components can contribute to the bound. All
-- successors precede their callers in Tarjan order.
-- Bounded-cycle countdown proofs come directly from `FrameCycles.verifyBoundedCycleST`.
sealStackST : {lays : LayoutTable} -> (0 m : UIRModule) -> LlvmEmitOptions -> SumOrder lays ->
              List String -> List String -> (roots, end : Bound Functions) -> STMap FnId s FnGraph ->
              STSet FnId s -> Vertices s -> ST s (Either CompileError StackPlan)
sealStackST m opts order providers entries roots end fns tailCC rows = do
  adj <- newSTIdTable end (the (List FnId) [])
  callersOf <- newSTIdTable end (the (List FnId) [])
  -- An unreachable function can still be emitted, so it keeps its name.
  names <- newSTRef (the (StrMap ()) smEmpty)
  forIdsST end (\i => do
    Just members <- lookupST rows i | Nothing => pure ()
    modifySTRef names (\seen => foldr (\row => smInsert row.symbol ()) seen members)
    let es = foldr (\row, rest => foldr ((::) . fst) rest row.edges) [] members
    writeIdTable adj i es
    forEachST es (\v => modifyIdTable callersOf v (i ::)))
  parts <- idComponentsST adj
  inside <- newSTBitSet end
  reached <- newSTBitSet end
  err <- newSTRef (the (Maybe CompileError) Nothing)
  groups <- newSTRef (the (List Component) [])
  let isRetainEdge : FnGraph -> FnGraph -> UOpNode -> ST s Bool
      isRetainEdge fg callee nd = case nd.instr of
        InstCall _ _ => pure True
        InstTailCall _ _ => do
          callerTail <- testBitST tailCC fg.fnId
          calleeTail <- testBitST tailCC callee.fnId
          pure (tailTransfer opts.target.hw order (returnSite True) (if callerTail then CCTail else CCC)
                  (if calleeTail then CCTail else CCC) fg.retTy callee.retTy == RetainFrame)
        _ => pure True
  forEachST (reverse parts) (\part => do
    active <- anyListST (\i => if within roots i then containsST rows i else testBitST reached i) part
    whenST active $ do
      forEachST part (setBitST inside)
      cycle <- newSTRef (the (Maybe CompileError) Nothing)
      members <- foldListST (\acc, i => do
        Just frames <- lookupST rows i
          | Nothing => do writeSTRef err (Just (lost (ErrMissingFunction i)))
                          pure acc
        forEachST frames (\row => forEachST row.edges (\(v,t) => do
          unlessST (within roots v) (setBitST reached v)
          case t of
            ReplaceFrame => pure ()
            RetainFrame => do
              cyclic <- testBitST inside v
              whenST cyclic (modifySTRef cycle (<|> Just (StackCycle row.symbol)))))
        pure (frames ++ acc)) [] part
      bound <- case !(readSTRef cycle) of
        Nothing => pure (the Nat 0)
        found => do
          res <- Tail.Loop.verifyBoundedCycleST m isRetainEdge fns callersOf part inside
          case res of
            Right receipt => pure (receiptBudget receipt)
            Left _ => do
              writeSTRef err found
              pure 0
      forEachST part (clearBitST inside)
      modifySTRef groups (TogetherAt part members bound ::))
  Nothing <- readSTRef err | Just e => pure (Left e)
  Right <$> (Components opts.target end opts.rustImports providers entries <$> readSTRef names <*> readSTRef groups)

record Disposal where
  constructor Release
  full, children : FnId
  kind : ReleaseKind

record StackGraph (0 s : Type) where
  constructor Graph
  rows : Vertices s
  next : STRef s (Bound Functions)
  finalizer : Maybe FnId
  sums : SumTable s Disposal
  failed : STRef s (Maybe CompileError)

-- The functions of the runtime are numbered after those of the program.
addRow : Vertices s -> STRef s (Bound Functions) -> List StackActivation -> ST s FnId
addRow rows next row = do
  fn <- allotST next
  insertST rows fn row
  pure fn

connect : StackGraph s -> FnId -> FnId -> Transfer -> ST s ()
connect g i j how = do
  Just (caller :: rest) <- lookupST g.rows i
    | _ => writeSTRef g.failed (Just (lost (ErrMissingFunction i)))
  insertST g.rows i ({ edges := (j,how) :: caller.edges } caller :: rest)

-- A cell with scalar fields is owned, but freed inline. The same layout
-- decision that selects a helper in Drop determines whether a call exists.
withDisposal : StackGraph s -> SumLayoutInfo -> (Disposal -> ST s ()) -> ST s ()
withDisposal g si use = whenST si.releasesFields $ do
  Just dest <- lookupSumEntry g.sums si.sumId
    | Nothing => writeSTRef g.failed (Just (lost (ErrOpenType (TSum si.sumId))))
  use dest

dropValue : {lays : LayoutTable} -> SumOrder lays -> StackGraph s -> FnId -> Ty -> ST s ()
dropValue order g i ty = case releaseTargetSlotsOf order ty of
  Left err => writeSTRef g.failed (Just (lost err))
  Right slots => forEachST slots (\fi =>
    withDisposal g (index1 lays.bySlot fi) (\dest => connect g i dest.full RetainFrame))

-- Each full-release group is already maximal under musttail or an iterative
-- spine loop. A reset retains the child helper even when it calls back into
-- that group.
releaseGraph : {lays : LayoutTable} -> SumOrder lays -> Nat -> StackGraph s -> List (ReleaseGroup lays) -> ST s ()
releaseGraph order tailBase g groups = do
  let failOpen = \sid => writeSTRef g.failed (Just (lost (ErrOpenType (TSum sid))))
  forEachST groups (\group => do
    full <- addRow g.rows g.next (if needsSharedPop group then [Calls sccPopName tailBase []] else [])
    forEachST (forget group.members) (\fi => do
      let si = index1 lays.bySlot fi
      children <- addRow g.rows g.next [Calls (sumReleaseChildName si.sumId) 0 []]
      whenJustST !(putSumEntryChecked g.sums si.sumId (Release full children group.releaseKind))
        (\err => writeSTRef g.failed (Just (lost err)))))
  forEachST groups (\group => forEachST (forget group.members) (\fi => do
    let si = index1 lays.bySlot fi
    Just node <- lookupSumEntry g.sums si.sumId | Nothing => failOpen si.sumId
    Just peers <- lookupST g.rows node.full | Nothing => failOpen si.sumId
    insertST g.rows node.full (Calls (sumReleaseName si.sumId) (if isSteppedKind node.kind then tailBase else 0) [] :: peers)
    forEachST (index1 order.helperAdj fi) (\destFi =>
      withDisposal g (index1 lays.bySlot destFi) $ \dest => do
        connect g node.children dest.full RetainFrame
        unlessST (sameReleaseCycle node.kind dest.kind)
                 (connect g node.full dest.full RetainFrame))))

-- Only subtrees of a value-producing region return into a continuation.
export
physicalEntry : FnGraph -> UOpNode -> String
physicalEntry f n = "__idris_home_" ++ show f.fnId ++ "_" ++ show n.nodeId

-- The same parent walk classifies these sites during tail lowering.
callsST : {lays : LayoutTable} -> TargetProfile -> RustRegistry -> SumOrder lays -> StackGraph s -> STMap FnId s FnGraph -> STSet FnId s -> FnGraph -> ST s ()
callsST tp reg order g fns tailCC f = do
  leaves <- leavesFnST f
  caller <- testBitST tailCC f.fnId
  defs <- newSTRef (the (Maybe (STMap UOpId s Definition)) Nothing)
  forEachST f.nodes (\nd => do
    let call = \fn, isTail => case !(lookupST fns fn) of
          Nothing => writeSTRef g.failed (Just (lost (ErrTypeMismatch nd.nodeId (TCRUnknownCallee fn))))
          Just target => do
            transfer <- ifST isTail (do
              callee <- testBitST tailCC fn
              outer <- leaves nd.home
              pure (tailTransfer tp.hw order (returnSite outer)
                     (if caller then CCTail else CCC) (if callee then CCTail else CCC)
                     f.retTy target.retTy)) (pure RetainFrame)
            connect g f.fnId fn transfer
    let definition : UOpId -> ST s (Maybe Definition)
        definition x = do
          seen <- readSTRef defs
          table <- case seen of
            Just d => pure d
            Nothing => do
              d <- definitionTableST f
              writeSTRef defs (Just d)
              pure d
          lookupST table x
    let release = \x => do
          Just arg <- definition x | Nothing => writeSTRef g.failed (Just (lost (ErrMissingNode x)))
          case (nd.instr, defTy arg) of
            -- Fused unpack bypasses the helper, but its children fit the
            -- same entry bound (fusedDropBound).
            (InstReset ReleaseFields, TSum id) => do
              Just si <- pure (findSum id lays)
                | Nothing => writeSTRef g.failed (Just (lost (ErrOpenType (TSum id))))
              withDisposal g si (\route => connect g f.fnId route.children RetainFrame)
            (_, ty) => dropValue order g f.fnId ty
    case nd.instr of
      InstCall fn _ => call fn False
      InstTailCall fn _ => call fn True
      InstExtCall (RustCall key) =>
        whenST (maybe False (\l => l.symbol == "idris_rt_physical_reply") (resolveImport reg key)) $ do
          let [_, _, _, result, _] = nd.src | _ => pure ()
          source <- definition result
          let calls = case source of
                Just (Result application) => case application.instr of
                  InstCall fn _ => [(fn, RetainFrame)]
                  _ => []
                _ => []
          -- An independent stack starts at the worker, then calls this kernel.
          -- Charging both here also covers the primary's direct invocation.
          worker <- addRow g.rows g.next [Calls (physicalEntry f nd) 0 calls]
          connect g f.fnId worker RetainFrame
      InstAlloc AllocCaf => whenJustST g.finalizer (\j => dropValue order g j nd.ty)
      InstDrop DropFull => forEachST nd.src release
      InstDrop DropUniqueDeep => forEachST nd.src release
      InstReset ReleaseFields => whenJustST (head' nd.src) release
      InstStore => whenJustST (head' (reverse nd.src)) release
      _ => pure ())

export
invokeName : Nat -> String
invokeName i = "__idris_invoke_" ++ show i

||| Verified nominal Wasm wire shapes sealed to the exact `LayoutTable` and
||| paired with their deterministic ordered slot list. Fallible outer `Either`
||| wrappers are intentionally excluded so `Wasm.replyOf` always validates them
||| directly against `findSum sid lays`.
export
record WasmBoundary (0 lays : LayoutTable) where
  constructor MkWasmBoundary
  ordered : List (Fin lays.sumCount, WireShape)

export
boundaryOrdered : WasmBoundary lays -> List (Fin lays.sumCount, WireShape)
boundaryOrdered = (.ordered)

-- The decoder proves the operation ids are consecutive from zero. Their
-- positions select the same function ids for stack edges and wire adapters.
public export
data EntryPlan : (0 kind : ImageKind) -> (0 lays : LayoutTable) -> (0 roots : List1 FnId) -> Type where
  ProgramRoot : (entry : FnId) -> (0 single : roots = (entry ::: [])) ->
                EntryPlan ProgramImage lays roots
  WireRoots   : (contract : List Bits8) ->
                (bound : List (WireOp, FnId)) ->
                (defs : List WireDef) ->
                (wireIndex : WireIndex) ->
                (boundary : WasmBoundary lays) ->
                EntryPlan (LibraryImage contract) lays roots

lookupRootsST : STMap FnId s FnGraph -> List FnId -> ST s (Either CompileError (List FnGraph))
lookupRootsST _ [] = pure (Right [])
lookupRootsST fns (fid :: rest) = case !(lookupST fns fid) of
  Nothing => pure (Left (lost (ErrMissingFunction fid)))
  Just fg => if fg.fnId /= fid
               then pure (Left (lost (ErrMissingFunction fid)))
               else map (map (fg ::)) (lookupRootsST fns rest)

pairExactRoots : List WireOp -> List FnGraph -> Either ContractError (List (WireOp, FnId))
pairExactRoots [] [] = Right []
pairExactRoots (op :: ops) (fn :: fns) = ((op, fn.fnId) ::) <$> pairExactRoots ops fns
pairExactRoots _ _ = Left ErrInvalidOperationTable

||| Discharges the post-pass root signature obligation against the module's
||| declared `sums`, decoded `WireDef`s, and exact post-pass `FnGraph` sequence
||| via `UOp.Contract.verifyExportShapesTreeWith`, returning lockstep `(op, fnId)`
||| bindings plus the indexed wire definitions and reachable sum roles.
export
verifyPostPassWireRoots : (rawSums : List (Nat, List (List Ty))) -> (defs : List WireDef) ->
                          (ops : List WireOp) -> (rootFns : List FnGraph) ->
                          Either ContractError (List (WireOp, FnId), WireIndex, List (Nat, SumRole))
verifyPostPassWireRoots rawSums defs ops rootFns =
  case buildUniqueSums rawSums of
    Left _ => Left ErrInvalidOperationTable
    Right tree => do
      (wireIdx, reachable) <- verifyExportShapesTreeWith tree defs ops rootFns
      ps <- pairExactRoots ops rootFns
      Right (ps, wireIdx, reachable)

sealWasmBoundaryST : (lays : LayoutTable) -> List (Nat, SumRole) ->
                     ST s (Either CompileError (WasmBoundary lays))
sealWasmBoundaryST lays roles = do
  arr <- newSTArray {s} lays.sumCount (the (Maybe WireShape) Nothing)
  orderedRef <- newSTRef (the (List (Fin lays.sumCount, WireShape)) [])
  errRef <- newSTRef (the (Maybe CompileError) Nothing)
  forEachST roles $ \(sid, role) => case role of
    -- Outer fallible Either wrappers stay outside WasmBoundary so Wasm.replyOf
    -- validates them directly against `findSum sid lays`.
    RoleFallible _ _ => pure ()
    RoleNominal sh => case sumSlotFin sid lays of
      Nothing => modifySTRef errRef (<|> Just (WasmRefused ("@__idris_shape_" ++ show sid) RefMissingLayout))
      Just fi => do
        prev <- readSTArrayFin arr fi
        case prev of
          Nothing => do
            writeSTArrayFin arr fi (Just sh)
            modifySTRef orderedRef ((fi, sh) ::)
          Just old =>
            unlessST (eqWireShape old sh) $
              modifySTRef errRef (<|> Just (WasmRefused ("@__idris_shape_" ++ show sid) RefInconsistentShape))
  Nothing <- readSTRef errRef | Just err => pure (Left err)
  ord <- readSTRef orderedRef
  pure (Right (MkWasmBoundary (reverse ord)))

planStack : {0 src : SourceGraph hw imports} -> List String -> (kind : ImageKind) -> ImageLibrary kind ->
            (opts : LlvmEmitOptions) -> (image : Image src opts) ->
            (order : SumOrder (emissionLayouts image.result)) ->
            ShardPlan count (emissionModule image.result) (emissionLayouts image.result) ->
            Either CompileError (StackPlan, EntryPlan kind (emissionLayouts image.result) (emissionModule image.result).roots, FnFacts CallConv)
planStack providers kind library opts image order plan = runST (\s => do
  let tp = opts.target
      checked = opts.checkedRuntime
      m = emissionModule image.result
      lays = emissionLayouts image.result
  Right () <- pure (coversSumLayouts lays m) | Left err => pure (Left (lost err))
  fns <- indexFnsST {s} m
  tailCC <- tailConventionsST tp.hw order m fns
  callConvs <- fnCallConvsST m.nextFn tailCC
  next <- newSTRef m.nextFn
  rows <- newSTTable m.nextFn
  inErr <- newSTRef (the (Maybe CompileError) Nothing)
  forEachST m.fns (\f => do
    tail <- testBitST tailCC f.fnId
    case incomingArea lays tp (if tail then CCTail else CCC) f.retTy f.params of
      Left err => modifySTRef inErr (<|> Just (lost err))
      Right incoming => insertST rows f.fnId [Calls f.fnName incoming []])
  Nothing <- readSTRef inErr | Just e => pure (Left e)
  let groups = concatMap (.releases) (codeUnits plan)
      buildEntry : (img : ImageKind) -> ImageLibrary img ->
                   List (CguShard (emissionModule image.result) (emissionLayouts image.result)) ->
                   (rs : List1 FnId) ->
                   ST s (Either CompileError (Maybe (FnId, Ty), List String, EntryPlan img (emissionLayouts image.result) rs))
      buildEntry ProgramImage _ (_ :: _) (entry ::: []) = do
        Just f <- lookupST fns entry | Nothing => pure (Left (lost (ErrMissingFunction entry)))
        body <- addRow rows next [Calls bodyName 0 [(entry, RetainFrame)]]
        entries <- ifST (hwBackend tp.hw == BackendCpu)
          (do _ <- addRow rows next [Calls "main" 0 [(body, RetainFrame)]]; pure ["main", bodyName])
          (pure [bodyName])
        pure (Right (Just (body, f.retTy), entries, ProgramRoot entry Refl))
      buildEntry ProgramImage _ (_ :: _) _ = pure (Left WrongImage)
      buildEntry (LibraryImage contract) lib [_] rs = do
        let ops = libraryOps lib
            defs = libraryDefs lib
            ids = List1.forget rs
        Right rootFns <- lookupRootsST fns ids | Left e => pure (Left e)
        Right (bound, wireIdx, reachable) <- pure (verifyPostPassWireRoots m.sums defs ops rootFns)
          | Left e => pure (Left (WasmContract e))
        Right boundary <- sealWasmBoundaryST (emissionLayouts image.result) reachable
          | Left e => pure (Left e)
        edges <- mapReverseST (\(op,fn) => do
          adapter <- addRow rows next [Calls (invokeName op.id) 0 [(fn, RetainFrame)]]
          pure (adapter, RetainFrame)) bound
        _ <- addRow rows next [Calls "run" 0 edges]
        pure (Right (Nothing, ["run"], WireRoots contract bound defs wireIdx boundary))
      buildEntry _ _ _ _ = pure (Left WrongUnits)
  Right (root, baseEntries, boundary) <- buildEntry kind library (codeUnits plan) (emissionModule image.result).roots
    | Left e => pure (Left e)
  finalizer <- ifST checked
    (Just <$> addRow rows next [Calls "__idris_release_cells" 0 []]) (pure Nothing)
  let requiredEntries = baseEntries ++ ["__idris_release_cells" | isJust finalizer]
  roots <- readSTRef next
  g <- Graph rows next finalizer <$> newSumTable lays <*> newSTRef Nothing
  releaseGraph order (returnSlot tp) g groups
  whenJustST root (\(body,ty) => dropValue order g body ty)
  forEachST m.fns (callsST tp opts.rustImports order g fns tailCC)
  Nothing <- readSTRef g.failed | Just e => pure (Left e)
  end <- readSTRef next
  map (map (\sp => (sp, boundary, callConvs))) (sealStackST m opts order providers requiredEntries roots end fns tailCC rows))

-- Every destination consumes a checked stack computed on this very split
-- and the single A6 `LayoutPlan` carried through `PipelineResult`.
record Partition {0 src : SourceGraph hw imports} (0 opts : LlvmEmitOptions) (0 image : Image src opts)
                 (0 spec : OutputSpec hw imports) where
  constructor Split
  order : SumOrder (emissionLayouts image.result)
  0 samePlan : order.plan = emissionLayoutPlan image.result
  jobs : ShardPlan spec.run.units (emissionModule image.result) (emissionLayouts image.result)
  checked : (StackPlan, EntryPlan spec.kind (emissionLayouts image.result) (emissionModule image.result).roots, FnFacts CallConv)
  0 exact : partitionModule (emissionModule image.result) (emissionLayouts image.result) order
              spec.run.units = Right jobs
  0 kept : (emissionModule image.result).roots = src.input.mod.roots
  0 labelsOk : distinctLabels (emissionModule image.result).fns = Right ()
  0 safe : planStack spec.run.providers spec.kind spec.library opts image order jobs = Right checked

export
record Distribution (0 opts : LlvmEmitOptions) (0 image : Image src opts) where
  constructor Assigned
  partition : Partition opts image (outputSpec src)

export
distribute : {0 src : SourceGraph hw imports} -> Singleton (outputSpec src) ->
             (opts : LlvmEmitOptions) -> (image : Image src opts) ->
             Either CompileError (Distribution opts image)
distribute issued opts image = do
  plan <- build (buildSumOrder (emissionLayouts image.result) (emissionLayoutPlan image.result))
                (buildSumOrderPlan (emissionLayouts image.result) (emissionLayoutPlan image.result))
  Right (Assigned (replace {p = \spec => Partition opts image spec} (named issued) plan))
  where
    build : (order : SumOrder (emissionLayouts image.result)) ->
            (0 samePlan : order.plan = emissionLayoutPlan image.result) ->
            Either CompileError (Partition opts image issued.unVal)
    build order samePlan with (partitionModule (emissionModule image.result) (emissionLayouts image.result) order
        issued.unVal.run.units) proof cut
      _ | Left err = Left (mapShardError err)
      _ | Right jobs with (planStack issued.unVal.run.providers issued.unVal.kind issued.unVal.library opts image order jobs) proof safe
        _ | Left err = Left err
        _ | Right checked = Right (Split order samePlan jobs checked cut (emissionRoots image.result) (linkedDistinctLabels (emissionLinked image.result)) safe)

export
sumOrderOf : Distribution opts image -> SumOrder (emissionLayouts image.result)
sumOrderOf d = d.partition.order

export
partitionPlan : {0 src : SourceGraph hw imports} -> {0 image : Image src opts} -> Distribution opts image ->
                ShardPlan src.intent.units (emissionModule image.result) (emissionLayouts image.result)
partitionPlan d = d.partition.jobs

export
0 partitionExact : {0 src : SourceGraph hw imports} -> {0 image : Image src opts} ->
                   (d : Distribution opts image) ->
                   partitionModule (emissionModule image.result) (emissionLayouts image.result)
                     (sumOrderOf d) src.intent.units = Right (partitionPlan d)
partitionExact d = d.partition.exact

export
stackPlan : Distribution opts image -> StackPlan
stackPlan d = fst d.partition.checked

export
entryPlan : {0 src : SourceGraph hw imports} -> {0 image : Image src opts} -> Distribution opts image -> EntryPlan src.product (emissionLayouts image.result) (emissionModule image.result).roots
entryPlan d = fst (snd d.partition.checked)

export
tailConventionsOf : Distribution opts image -> FnFacts CallConv
tailConventionsOf d = snd (snd d.partition.checked)

-- One edge contributes its own retained bytes in addition to the depth
-- reached below it. A replacement contributes no bytes across the call.
public export
edgeDemand : Transfer -> Nat -> Nat -> Nat -> Nat
edgeDemand RetainFrame frame slot k = frame + slot + k
edgeDemand ReplaceFrame _ _ k = k

-- If LLVM inlines a tail destination, its non-tail descendants now
-- execute below the caller's frame. Preserve that suffix independently
-- of the height of the original destination. Pure tail chains still
-- contribute only their largest frame.
record StackSpan where
  constructor Span
  height, below : Nat

public export
edgeBelow : Transfer -> Nat -> Nat -> Nat -> Nat
edgeBelow RetainFrame slot height _ = slot + height
edgeBelow ReplaceFrame _ _ below = below

export
computeMaxStackBytes : (plan : StackPlan) -> Measured plan -> Either CompileError StackReport
computeMaxStackBytes (Components tp n _ _ _ _ parts) measured = runST (\s => do
  let frames = frameSizes measured
      maxFrame = Prelude.foldl (\mx, (_, sz) => maxOf mx sz) 0 (smEntries frames)
      slot = returnSlot tp
  depths <- newSTTable {s} n
  inside <- newSTBitSet n
  err <- newSTRef (the (Maybe CompileError) Nothing)
  peak <- newSTRef maxFrame
  forEachST parts (\group => do
    forEachST group.indices (setBitST inside)
    own <- newSTRef (the Nat 0)
    outer <- newSTRef (Span 0 0)
    forEachST group.frames (\row => do
      Just localBytes <- pure (smLookup row.symbol frames)
        | Nothing => writeSTRef err (Just (UnreadFrames row.symbol "missing measurement"))
      let size = row.incoming + localBytes
      modifySTRef own (maxOf (if group.depthBound == 0 then size else size + slot))
      forEachST row.edges (\(v, transfer) => unlessST !(testBitST inside v) $ do
        Just downstream <- lookupST depths v
          | Nothing => writeSTRef err (Just (lost (ErrMissingFunction v)))
        modifySTRef outer (\best =>
          Span (maxOf best.height (edgeDemand transfer size slot downstream.height))
               (maxOf best.below (edgeBelow transfer slot downstream.height downstream.below)))))
    self <- readSTRef own
    out <- readSTRef outer
    let extra = group.depthBound * self
        depth = extra + maxOf (self + out.below) out.height
        span = Span depth (extra + out.below)
    forEachST group.indices (\i => do clearBitST inside i; insertST depths i span)
    modifySTRef peak (maxOf depth))
  Nothing <- readSTRef err | Just e => pure (Left e)
  depth <- readSTRef peak
  pure (Right (MkStackReport maxFrame (depth + slot + tp.redZoneBytes))))
