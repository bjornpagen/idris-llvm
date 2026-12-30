-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed core runtime intrinsics (`<= 15` symbols). All OS/POSIX/File/Dir/
||| Env/Term/Clock/Pipe/Handle/Info/KT128/Buffer/Big/Str* runtime functions are
||| imported through sealed `idris_rt.r2i` (`UOp.RustAbi` / `UOp.Rust`).
module UOp.ExtSym

import Data.List
import UOp.Bits
import UOp.Effects
import public UOp.RustAbi
import UOp.Types

%default total

||| Parameter schema for a closed runtime builtin: either a fixed parameter list
||| or a homogeneous variadic operand list (used by `SymStrConcat`).
public export
data BuiltinParams
  = FixedParams (List (Ty, OwnershipMode))
  | VariadicParam Ty OwnershipMode

public export
Eq BuiltinParams where
  FixedParams xs    == FixedParams ys    = xs == ys
  VariadicParam t m == VariadicParam u n = t == u && m == n
  _                 == _                 = False

||| Closed core compiler intrinsics (14 symbols).
public export
data BuiltinSym
  = SymExit
  | SymStrLength | SymStrBytesLength | SymStrScalarBytes | SymStrScalarAt | SymStrFreeze
  | SymBigCmp
  | SymStrConcat
  | SymStrPutS | SymStrPutC | SymStrPutI | SymStrPutU | SymStrPutD | SymStrPutB

||| Sealed builtin ABI descriptor. Constructible only inside `UOp.ExtSym`.
export
record ExtSym where
  constructor MkExtSym
  esCode      : Bits8
  esName      : String
  esParamSpec : BuiltinParams
  esRet       : Ty
  esEffects   : Effects
  esMem       : MemEffect
  esAllocates : Bool

public export (.code) : ExtSym -> Bits8
(.code) (MkExtSym c _ _ _ _ _ _) = c
public export (.name) : ExtSym -> String
(.name) (MkExtSym _ n _ _ _ _ _) = n
public export (.paramSpec) : ExtSym -> BuiltinParams
(.paramSpec) (MkExtSym _ _ ps _ _ _ _) = ps
public export (.params) : ExtSym -> List (Ty, OwnershipMode)
(.params) (MkExtSym _ _ (FixedParams ps) _ _ _ _) = ps
(.params) (MkExtSym _ _ (VariadicParam _ _) _ _ _ _) = []
public export (.ret) : ExtSym -> Ty
(.ret) (MkExtSym _ _ _ r _ _ _) = r
public export (.effects) : ExtSym -> Effects
(.effects) (MkExtSym _ _ _ _ e _ _) = e
public export (.mem) : ExtSym -> MemEffect
(.mem) (MkExtSym _ _ _ _ _ m _) = m
public export (.allocates) : ExtSym -> Bool
(.allocates) (MkExtSym _ _ _ _ _ _ a) = a

public export
extCanHashCons : ExtSym -> Bool
extCanHashCons s = canEliminate s.effects && s.mem == MemNone && not s.allocates

public export
extSymInvalidatesHeapReads : ExtSym -> Bool
extSymInvalidatesHeapReads s = s.mem == MemWrite

public export br : Ty -> (Ty, OwnershipMode); br t = (t, Borrow)
public export ow : Ty -> (Ty, OwnershipMode); ow t = (t, Owned)

public export
builtinExtSym : BuiltinSym -> ExtSym
builtinExtSym SymExit           = MkExtSym 3   "idris_rt_exit"             (FixedParams [br tu8])                 TUnit    effExit MemWrite      False
builtinExtSym SymStrLength      = MkExtSym 4   "idris_rt_str_length"       (FixedParams [br TStr])                ti64     pureEff MemArgMemRead False
builtinExtSym SymStrBytesLength = MkExtSym 5   "idris_rt_str_bytes_length" (FixedParams [br TStr])                ti64     pureEff MemArgMemRead False
builtinExtSym SymStrScalarBytes = MkExtSym 6   "idris_rt_str_scalar_bytes" (FixedParams [br TChar])               ti64     pureEff MemNone       False
builtinExtSym SymStrFreeze      = MkExtSym 7   "idris_rt_str_freeze"       (FixedParams [ow TBuilder])            TStr     pureEff MemWrite      False
builtinExtSym SymBigCmp         = MkExtSym 9   "idris_rt_big_cmp"          (FixedParams [br TBig, br TBig])       ti32     pureEff MemRead       False
builtinExtSym SymStrScalarAt    = MkExtSym 49  "idris_rt_str_scalar_at"    (FixedParams [br TStr, br ti64])       TChar    pureEff MemArgMemRead False
builtinExtSym SymStrConcat      = MkExtSym 109 "idris_rt_str_concat"       (VariadicParam TStr Borrow)            TStr     pureEff MemNone       True
builtinExtSym SymStrPutS        = MkExtSym 110 "idris_rt_str_put_s_bld"    (FixedParams [ow TBuilder, br TStr])   TBuilder pureEff MemWrite      True
builtinExtSym SymStrPutC        = MkExtSym 111 "idris_rt_str_put_c_bld"    (FixedParams [ow TBuilder, br TChar])  TBuilder pureEff MemWrite      True
builtinExtSym SymStrPutI        = MkExtSym 112 "idris_rt_str_put_i_bld"    (FixedParams [ow TBuilder, br ti64])   TBuilder pureEff MemWrite      True
builtinExtSym SymStrPutU        = MkExtSym 113 "idris_rt_str_put_u_bld"    (FixedParams [ow TBuilder, br tu64])   TBuilder pureEff MemWrite      True
builtinExtSym SymStrPutD        = MkExtSym 114 "idris_rt_str_put_d_bld"    (FixedParams [ow TBuilder, br TF64])   TBuilder pureEff MemWrite      True
builtinExtSym SymStrPutB        = MkExtSym 115 "idris_rt_str_put_b_bld"    (FixedParams [ow TBuilder, br TBig])   TBuilder pureEff MemWrite      True

public export
symCode : BuiltinSym -> Bits8
symCode s = (builtinExtSym s).code

public export
allBuiltinSyms : List BuiltinSym
allBuiltinSyms =
  [ SymExit, SymStrLength, SymStrBytesLength, SymStrScalarBytes, SymStrFreeze
  , SymBigCmp, SymStrScalarAt, SymStrConcat
  , SymStrPutS, SymStrPutC, SymStrPutI, SymStrPutU, SymStrPutD, SymStrPutB ]

public export
symFromCode : Bits8 -> Maybe BuiltinSym
symFromCode 3   = Just SymExit
symFromCode 4   = Just SymStrLength
symFromCode 5   = Just SymStrBytesLength
symFromCode 6   = Just SymStrScalarBytes
symFromCode 7   = Just SymStrFreeze
symFromCode 9   = Just SymBigCmp
symFromCode 49  = Just SymStrScalarAt
symFromCode 109 = Just SymStrConcat
symFromCode 110 = Just SymStrPutS
symFromCode 111 = Just SymStrPutC
symFromCode 112 = Just SymStrPutI
symFromCode 113 = Just SymStrPutU
symFromCode 114 = Just SymStrPutD
symFromCode 115 = Just SymStrPutB
symFromCode _   = Nothing

public export
0 symCodeRoundtrip : (s : BuiltinSym) -> symFromCode (symCode s) = Just s
symCodeRoundtrip SymExit           = Refl
symCodeRoundtrip SymStrLength      = Refl
symCodeRoundtrip SymStrBytesLength = Refl
symCodeRoundtrip SymStrScalarBytes = Refl
symCodeRoundtrip SymStrFreeze      = Refl
symCodeRoundtrip SymBigCmp         = Refl
symCodeRoundtrip SymStrScalarAt    = Refl
symCodeRoundtrip SymStrConcat      = Refl
symCodeRoundtrip SymStrPutS        = Refl
symCodeRoundtrip SymStrPutC        = Refl
symCodeRoundtrip SymStrPutI        = Refl
symCodeRoundtrip SymStrPutU        = Refl
symCodeRoundtrip SymStrPutD        = Refl
symCodeRoundtrip SymStrPutB        = Refl

public export Eq BuiltinSym where a == b = symCode a == symCode b
public export symName : BuiltinSym -> String; symName s = (builtinExtSym s).name
public export Show BuiltinSym where show = symName

public export
extCallParamSpecs : BuiltinSym -> (arity : Nat) -> List (Ty, OwnershipMode)
extCallParamSpecs s arity = case (builtinExtSym s).paramSpec of
  FixedParams ps    => ps
  VariadicParam t m => replicate arity (t, m)

public export
data ExtSymError
  = ErrRustName RustNameIssue String
  | ErrRustSigMismatch RustLeaf (List Ty) Ty
  | ErrBuiltinSigMismatch BuiltinSym (List Ty) Ty

public export
Eq ExtSymError where
  ErrRustName k1 s1              == ErrRustName k2 s2              = k1 == k2 && s1 == s2
  ErrRustSigMismatch l1 a1 r1    == ErrRustSigMismatch l2 a2 r2    = l1 == l2 && a1 == a2 && r1 == r2
  ErrBuiltinSigMismatch s1 a1 r1 == ErrBuiltinSigMismatch s2 a2 r2 = s1 == s2 && a1 == a2 && r1 == r2
  _                              == _                              = False

public export
Show ExtSymError where
  show (ErrRustName InvalidRustModule s)     = "invalid Rust module name " ++ s
  show (ErrRustName InvalidRustBinding s)    = "invalid Rust leaf " ++ s
  show (ErrRustName InvalidRustDigest s)     = "invalid Rust contract digest " ++ s
  show (ErrRustName InvalidRustSymbol s)     = "invalid Rust link symbol " ++ s
  show (ErrRustName AmbiguousRustPrim s)     = "ambiguous Rust primitive " ++ s
  show (ErrRustName AmbiguousRustSymbol s)   = "ambiguous Rust symbol " ++ s
  show (ErrRustName MissingRustDescriptor s) = "missing Rust descriptor for " ++ s
  show (ErrRustSigMismatch leaf _ _)         = "Rust signature mismatch for " ++ leaf.primitive
  show (ErrBuiltinSigMismatch sym _ _)       = "ext_call @" ++ symName sym ++ " signature mismatch"

export
mkRustLeaf : RustPkgKind -> (modName, bindName, digest : String) -> RustSymbol ->
             RustSignature -> Effects -> MemEffect -> Bool -> Bits64 ->
             Either ExtSymError RustLeaf
mkRustLeaf k m b d e s ef mm a f = mapFst (uncurry ErrRustName) (mkRustLeafRaw k m b d e s ef mm a f)

export noImports : RustRegistry; noImports = emptyRegistry

export
indexImports : List RustLeaf -> Either ExtSymError RustRegistry
indexImports = mapFst (uncurry ErrRustName) . indexImportsRaw

public export
data External = BuiltinCall BuiltinSym | RustCall String

public export
Eq External where
  BuiltinCall x == BuiltinCall y = x == y
  RustCall x    == RustCall y    = x == y
  _             == _             = False

public export
externalName : External -> String
externalName (BuiltinCall s) = symName s
externalName (RustCall name) = name

public export
data CheckedExtCall = CheckedBuiltin BuiltinSym | CheckedRust RustLeaf

export
parseRustCall : RustRegistry -> String -> List Ty -> Ty -> Either ExtSymError RustLeaf
parseRustCall reg name args res = do
  Just leaf <- pure (resolveImport reg name)
    | Nothing => Left (ErrRustName MissingRustDescriptor name)
  unless (args == leaf.operands && res == leaf.result) $
    Left (ErrRustSigMismatch leaf args res)
  Right leaf

export
parseExternalCall : (reg : RustRegistry) -> External -> (args : List Ty) -> (res : Ty) ->
                    Either ExtSymError CheckedExtCall
parseExternalCall reg (RustCall name) args res = CheckedRust <$> parseRustCall reg name args res
parseExternalCall _ (BuiltinCall s) args res =
  if res == (builtinExtSym s).ret && matches args (extCallParamSpecs s (length args))
    then Right (CheckedBuiltin s)
    else Left (ErrBuiltinSigMismatch s args res)
  where
    matches : List Ty -> List (Ty, OwnershipMode) -> Bool
    matches []        []             = True
    matches (x :: xs) ((y, _) :: ys) = x == y && matches xs ys
    matches _         _              = False

export
checkExternal : RustRegistry -> External -> List Ty -> Ty -> Either ExtSymError ()
checkExternal reg target args res = () <$ parseExternalCall reg target args res
