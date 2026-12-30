-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Archive

import Data.Bits
import Data.Buffer
import Data.List
import Data.SortedSet as Set
import Data.String
import Platform
import System
import System.File
import System.File.Buffer

%default total

public export
data Build = Release | Checked

export
suffix : Build -> String
suffix Release = ""
suffix Checked = "_checked"

export
members : Build -> List String
members build =
  ["idris_rt" ++ suffix build ++ ".o", "idris_rt" ++ suffix build ++ "_entry.o", "idris_rt_shard.o",
   "idris_rt_reactor_native.o", "cpu.c.o", "Snmalloc.cc.o", "Simd.cc.o", "simdutf.cpp.o"]

-- What a program asks for. No member refers to these, so only this list
-- shows that the entry, the shard pool and the reactor are the right objects.
requested : Build -> List String
requested build = ["idris_rt_start" ++ suffix build, "idris_rt_shard_open", "idris_rt_reactor_start"]

-- Names the library must define itself. The C library has the two C++
-- registration functions, and each program brings its own built facts.
ours : String -> Bool
ours name =
  not (elem name ["__cxa_atexit", "__cxa_finalize", "idris_rt_program_built"]) &&
  (name == "__dynamic_cast" ||
   any (\start => isPrefixOf start name)
       ["idris_", "_Z", "__cxa_", "__cxxabi", "__gxx_", "__gcc_personality", "_Unwind_"])

-- The checked library alone keeps a live count. Shards return their allocator
-- leases explicitly, so a libc teardown hook would compete with that return.
banned : Build -> String -> Bool
banned Release name = name == "_malloc_thread_cleanup" || isInfixOf "cells_held" (toLower name)
banned Checked name = name == "_malloc_thread_cleanup"

record Symbol where
  constructor Named
  row, kind, name : String

symbols : Platform -> String -> List Symbol
symbols p = mapMaybe (\row => parse row (reverse (words row))) . lines
  where
    bare : Platform -> String -> String
    bare (Apple _) raw = if isPrefixOf "_" raw then substr 1 (length raw) raw else raw
    bare _ raw = raw

    parse : String -> List String -> Maybe Symbol
    parse row (raw :: kind :: _) = Just (Named row kind (bare p raw))
    parse _ _ = Nothing

names : (String -> Bool) -> List Symbol -> SortedSet String
names want = Set.fromList . map (.name) . filter (want . (.kind))

undefined, visible : String -> Bool
undefined kind = elem kind ["U", "w", "v"]
visible kind = kind /= "U" && toUpper kind == kind

elfSections : List String
elfSections = [".init_array", ".fini_array", ".ctors", ".dtors", ".preinit_array", ".tdata", ".tbss"]

-- The object format, and its sections for thread-local variables and for
-- code that runs before or after main.
format : Platform -> (String, List String)
format (Apple _) = ("mach-o arm64", ["__mod_init_func", "__mod_term_func", "__init_offsets",
                                     "__thread_vars", "__thread_data", "__thread_bss"])
format LinuxX64 = ("elf64-x86-64", elfSections)
format LinuxArm4 = ("elf64-littleaarch64", elfSections)
format LinuxArm16 = ("elf64-littleaarch64", elfSections)

sections : Platform -> String -> List String -> List String
sections _ _ [] = []
sections p member (row :: rest) =
  if isInfixOf "file format " row
    then (if isSuffixOf (fst (format p)) row then [] else [row]) ++ sections p row rest
    else map ((member ++ " ") ++) (filter bad (take 1 (drop 1 (words row)))) ++ sections p member rest
  where
    bad : String -> Bool
    bad name = any (\s => name == s || isPrefixOf (s ++ ".") name) (snd (format p))

-- The same two facts in a module's text, where they have no section yet.
globals : String -> Maybe String
globals row = case words row of
  name :: rest => if isPrefixOf "@llvm.global_" name || isPrefixOf "@" name &&
      any (isPrefixOf "thread_local") (takeWhile (\w => w /= "global" && w /= "constant") rest)
    then Just name else Nothing
  [] => Nothing

export
covering
toolWith : Maybe String -> String -> String -> List String -> IO String
toolWith mTimeout llvmBin name args = do
  let prefixArgs = maybe [] (\t => [t, "60"]) mTimeout
  (out, 0) <- System.Escaped.run (prefixArgs ++ ["env", "LC_ALL=C", llvmBin ++ "/" ++ name] ++ args)
    | (text, status) => die (name ++ " exited " ++ show status ++ ": " ++ unwords args ++ "\n" ++ text)
  pure out

export
covering
tool : String -> List String -> IO String
tool name args = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
  Just timeout <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "missing IDRIS_LLVM_TIMEOUT"
  toolWith (Just timeout) (root ++ "/.toolchain/llvm/bin") name args

-- Sealed R2I v6 descriptor verification (magic, kind, framing, and `idris_rt_*` symbols).
data R2iFault
  = BadMagic
  | BadKind Bits8
  | Truncated
  | Overflow
  | BadField String
  | EmptyOps
  | BadSymbolPrefix String
  | TrailingBytes

Show R2iFault where
  show BadMagic = "bad R2I v6 magic"
  show (BadKind k) = "expected SealedRuntime kind 1, got " ++ show k
  show Truncated = "truncated R2I v6 descriptor"
  show Overflow = "uleb128 overflow in R2I v6 descriptor"
  show (BadField what) = "invalid R2I v6 " ++ what
  show EmptyOps = "R2I v6 descriptor contains zero operations"
  show (BadSymbolPrefix s) = "sealed runtime symbol lacks idris_rt_ prefix: " ++ s
  show TrailingBytes = "trailing bytes after R2I v6 descriptor"

readUlebGo : Nat -> Integer -> Integer -> List Bits8 -> Either R2iFault (Integer, List Bits8)
readUlebGo _ _ _ [] = Left Truncated
readUlebGo shift mult acc (b :: bs) =
  let chunk : Integer
      chunk = cast (b .&. 0x7F)
  in if shift >= 64 || (shift == 63 && chunk > 1)
       then Left Overflow
       else let next = acc + chunk * mult
            in if (b .&. 0x80) == 0
                 then Right (next, bs)
                 else readUlebGo (shift + 7) (mult * 128) next bs

readUleb : List Bits8 -> Either R2iFault (Integer, List Bits8)
readUleb = readUlebGo 0 1 0

readByte : List Bits8 -> Either R2iFault (Bits8, List Bits8)
readByte [] = Left Truncated
readByte (b :: bs) = Right (b, bs)

takeBytes : Nat -> List Bits8 -> Either R2iFault (List Bits8, List Bits8)
takeBytes Z bs = Right ([], bs)
takeBytes (S _) [] = Left Truncated
takeBytes (S k) (b :: bs) = do
  (xs, rest) <- takeBytes k bs
  Right (b :: xs, rest)

readAscii : String -> List Bits8 -> Either R2iFault (String, List Bits8)
readAscii what bs = do
  (n, rest) <- readUleb bs
  if n == 0 || n > 65536
    then Left (BadField what)
    else do
      (raw, tail) <- takeBytes (fromInteger n) rest
      if all (< 128) raw
        then Right (pack (map (chr . cast) raw), tail)
        else Left (BadField what)

isHexLower : Char -> Bool
isHexLower c = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')

readFrame : List Bits8 -> Either R2iFault (List Bits8)
readFrame bs = do
  (_, r1) <- readUleb bs
  (flags, r2) <- readByte r1
  if elem flags [0, 2, 4, 6] then Right r2 else Left (BadField "frame_flags")

readOps : Nat -> List Bits8 -> Either R2iFault (List String, List Bits8)
readOps Z bs = Right ([], bs)
readOps (S k) bs = do
  (_, r1) <- readAscii "idris_name" bs
  (sym, r2) <- readAscii "symbol" r1
  if not (isPrefixOf "idris_rt_" sym) then Left (BadSymbolPrefix sym) else do
    (entry, r3) <- readByte r2
    if entry < 1 || entry > 8 then Left (BadField "entry") else do
      (_, r4) <- readByte r3
      (opCount, r5) <- readUleb r4
      if opCount > 65536 then Left (BadField "operand_count") else do
        (_, r6) <- takeBytes (fromInteger (opCount * 2)) r5
        (eff, r7) <- readByte r6
        (mem, r8) <- readByte r7
        (alloc, r9) <- readByte r8
        if eff > 0x1F || mem > 3 || alloc > 1 then Left (BadField "op_attrs") else do
          r10 <- readFrame r9
          (restSyms, r11) <- readOps k r10
          Right (sym :: restSyms, r11)

skipHelpers : Nat -> List Bits8 -> Either R2iFault (List Bits8)
skipHelpers Z bs = Right bs
skipHelpers (S k) bs = do
  (_, r1) <- readAscii "helper_symbol" bs
  r2 <- readFrame r1
  skipHelpers k r2

readR2iSymbols : List Bits8 -> Either R2iFault (List String)
readR2iSymbols (0x52 :: 0x32 :: 0x49 :: 0x06 :: rest) = do
  (kind, r1) <- readByte rest
  if kind /= 1 then Left (BadKind kind) else do
    (_, r2) <- readAscii "target" r1
    (digest, r3) <- readAscii "digest" r2
    if length digest /= 64 || not (all isHexLower (unpack digest))
      then Left (BadField "digest")
      else do
        (_, r4) <- readAscii "artifact" r3
        (_, r5) <- readAscii "module" r4
        (opCount, r6) <- readUleb r5
        if opCount == 0 then Left EmptyOps
          else if opCount > 65536 then Left (BadField "op_count")
          else do
            (syms, r7) <- readOps (fromInteger opCount) r6
            (reactor, r8) <- readByte r7
            if reactor > 1 then Left (BadField "reactor") else do
              (hCount, r9) <- readUleb r8
              if hCount > 65536 then Left (BadField "helper_count") else do
                r10 <- skipHelpers (fromInteger hCount) r9
                case r10 of
                  [] => Right syms
                  _ => Left TrailingBytes
readR2iSymbols _ = Left BadMagic

covering
checkR2i : String -> String -> SortedSet String -> IO (List String)
checkR2i label path defined = do
  Right buf <- createBufferFromFile path
    | Left _ => pure [label ++ ": missing or unreadable"]
  bytes <- bufferData' buf
  case readR2iSymbols bytes of
    Left err => pure [label ++ ": " ++ show err]
    Right syms =>
      let missing = filter (\s => not (contains s defined)) syms
      in pure (map ((label ++ ": missing symbol ") ++) missing)

wasmDefinedSymbols : String -> SortedSet String
wasmDefinedSymbols out =
  Set.fromList . filter (\s => s /= "" && not (isSuffixOf ":" s)) . map trim . lines $ out

-- What is wrong with the files in one runtime directory. Programs link the
-- machine code of a library's members, and release programs also link the
-- module idris_rt.thin.o in place of the member compiled from it.
export
covering
faultsWith : Maybe String -> String -> Platform -> String -> IO (List String)
faultsWith mTimeout llvmBin p dir = do
  let runTool = toolWith mTimeout llvmBin
      thin = dir ++ "/idris_rt.thin.o"
  inline <- symbols p <$> runTool "llvm-nm" ["--print-file-name", thin]
  early <- mapMaybe globals . lines <$> runTool "opt" ["-S", thin, "-o", "-"]
  (own, release) <- library runTool Release inline
  (_, checked) <- library runTool Checked []
  let inlineDefined = names visible inline
      core = names visible (filter (isInfixOf ":idris_rt.o: " . (.row)) own)
      stale = Set.toList (difference core inlineDefined)
      wasm = dir ++ "/wasm64-unknown-unknown/libidris_rt.a"
  r2iFaults <- checkR2i "idris_rt.r2i" (dir ++ "/idris_rt.r2i") (union inlineDefined (names visible own))
  wasmFaults <- if !(exists wasm)
                  then do
                    wListed <- lines <$> runTool "llvm-ar" ["t", wasm]
                    wHeaders <- lines <$> runTool "llvm-objdump" ["--section-headers", wasm]
                    wDefined <- wasmDefinedSymbols <$> runTool "llvm-nm" ["--defined-only", "--extern-only", "-j", wasm]
                    wR2i <- checkR2i "wasm64-unknown-unknown/idris_rt.r2i" (dir ++ "/wasm64-unknown-unknown/idris_rt.r2i") wDefined
                    let badHdr = filter (\r => isInfixOf "file format " r && not (isInfixOf "wasm" (toLower r))) wHeaders
                    pure (map ((wasm ++ ": ") ++)
                      ((if null wListed then ["empty archive"] else []) ++ badHdr) ++ wR2i)
                  else pure []
  pure (release ++ checked ++ r2iFaults ++ wasmFaults ++ map ("idris_rt.thin.o: " ++) (early ++ map ("no " ++) stale))
  where
    covering
    library : (String -> List String -> IO String) -> Build -> List Symbol -> IO (List Symbol, List String)
    library runTool build inline = do
      let path = dir ++ "/libidris_rt" ++ suffix build ++ ".a"
      listed <- lines <$> runTool "llvm-ar" ["t", path]
      own <- symbols p <$> runTool "llvm-nm" ["--no-llvm-bc", "--print-file-name", path]
      headers <- lines <$> runTool "llvm-objdump" ["--section-headers", path]
      let linked = own ++ inline
          asked = union (Set.fromList (requested build)) (names undefined linked)
          missing = filter ours (Set.toList (difference asked (names visible own)))
          extra = filter (banned build) (Set.toList (names (not . undefined) linked))
      pure (own, map ((path ++ ": ") ++)
        (map ("no member " ++) (members build \\ listed) ++ map ("extra member " ++) (listed \\ members build) ++
         map ("no " ++) missing ++ extra ++ sections p "" headers))

export
covering
faults : Platform -> String -> IO (List String)
faults p dir = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
  Just timeout <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "missing IDRIS_LLVM_TIMEOUT"
  faultsWith (Just timeout) (root ++ "/.toolchain/llvm/bin") p dir

reportFaults : String -> List String -> IO Bool
reportFaults dir found = do
  when (null found) (putStrLn (dir ++ ": runtime libraries checked"))
  traverse_ (putStrLn . ("invalid runtime: " ++)) found
  pure (null found)

dirOfArchive : String -> String
dirOfArchive path = pack (reverse (drop 1 (dropWhile (/= '/') (reverse (unpack path)))))

export
covering
check : List String -> IO Bool
check ["wrapper", path] = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
  let dir = dirOfArchive path
  found <- faults !((.platform) <$> target (root ++ "/.toolchain")) dir
  reportFaults dir found
check ["--explicit", llvmBin, triple, page, path] = do
  t <- mkTarget triple page
  let dir = dirOfArchive path
  found <- faultsWith Nothing llvmBin t.platform dir
  reportFaults dir found
check _ = do
  putStrLn "archive-check wrapper RUNTIME_DIR/libidris_rt.a | --explicit LLVM_BIN TRIPLE PAGE ARCHIVE"
  pure False

covering
main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  True <- check args | False => exitFailure
  pure ()
