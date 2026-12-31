-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Reflect

import Data.List1

import Core.Context
import Core.Normalise
import Core.Value

import Libraries.Data.WithDefault

%default covering


||| How base's reflection spells a value: the constructors it is built of,
||| their type arguments erased. `quoted` alone makes a term of it, so what a
||| value's spelling is needs no context and cannot fail.
public export
data Spelled
  = Con Name (List Spelled)
  | Lit Constant
  | ||| An argument the spelling erases.
    Gone
  | ||| What a pattern leaves open: a location, or an implicit's own mark.
    OpenInPattern Spelled
  | ||| The variable an escaped term was bound to.
    Escaped FC Name
  | ||| A name by its number in this checker's context.
    Numbered Int
  | ||| What base has no spelling for, at the quotation.
    Unspelled String
  | Refused Error

public export
interface Reflect a where
  reflect : a -> Spelled

export
getCon : {vars : _} ->
         FC -> Defs -> Name -> Core (Term vars)
getCon fc defs n
    = case !(lookupDefExact n (gamma defs)) of
           Just (DCon t a _) => resolved (gamma defs) (Ref fc (DataCon t a) n)
           Just (TCon a _ _ _ _ _ _) => resolved (gamma defs) (Ref fc (TyCon a) n)
           Just _ => resolved (gamma defs) (Ref fc Func n)
           _ => throw (UndefinedName fc n)

export
appCon : {vars : _} ->
         FC -> Defs -> Name -> List (Term vars) -> Core (Term vars)
appCon fc defs n args
    = pure (apply fc !(getCon fc defs n) args)

export
preludetypes : Known -> Name
preludetypes k = NS typesNS (knownUN k)

export
basics : Known -> Name
basics k = NS basicsNS (knownUN k)

export
builtin : Known -> Name
builtin k = NS builtinNS (knownUN k)

export
reflectiontt : Known -> Name
reflectiontt k = NS reflectionTTNS (knownUN k)

export
reflectionttimp : Known -> Name
reflectionttimp k = NS reflectionTTImpNS (knownUN k)

||| A macro's Check action supplies base's reflected data. Read its syntax
||| before handing it to the ordinary elaborator.
public export
interface Reify a where
  reify : {auto c : Ref Ctxt Defs} -> {vars : _} ->
          Defs -> NF vars -> Core a

export
cantReify : {vars : _} -> NF vars -> String -> Core a
cantReify val ty = throw (GenericMsg (getLoc val) ("Can't reify as " ++ ty))

||| Resolve a constructor once. Its fields stay suspended until the consumer
||| knows their types. In particular we never evaluate erased type arguments.
export
reifyCon : {auto c : Ref Ctxt Defs} -> {vars : _} ->
           Defs -> Namespace -> String -> NF vars ->
           Core (Known, List (FC, Closure vars))
reifyCon defs ns ty val@(NDCon fc n _ arity args) = do
  con@(NS actual root) <- full (gamma defs) n | _ => cantReify val ty
  -- A partial application or a constructor from a different namespace
  -- is malformed. A new constructor of the expected family may be valid
  -- syntax outside the supported fragment.
  True <- pure (actual == ns && length args == arity) | _ => cantReify val ty
  Just k <- pure (knownRoot root) | _ => throw (Unsupported fc (RefusedElab con))
  pure (k, args)
reifyCon defs ns ty val = cantReify val ty

export
reifyArg : {auto c : Ref Ctxt Defs} -> {vars : _} ->
           Reify a => Defs -> (FC, Closure vars) -> Core a
reifyArg defs (_, arg) = reify defs !(evalClosure defs arg)

export
Reify String where
  reify defs (NPrimVal _ (Str s)) = pure s
  reify defs val = cantReify val "String"

export
Reify Ident where
  reify defs val = intern !(reify defs val)

export
Reify Int where
  reify defs (NPrimVal _ (I i)) = pure i
  reify defs val = cantReify val "Int"

export
Reify Bool where
  reify defs val = case !(reifyCon defs basicsNS "Bool" val) of
    (KTrue, []) => pure True
    (KFalse, []) => pure False
    _ => cantReify val "Bool"

export
Reify a => Reify (List a) where
  reify defs val = case !(reifyCon defs basicsNS "List" val) of
    (KNil, [_]) => pure []
    (KCons, [_, x, xs]) => pure (!(reifyArg defs x) :: !(reifyArg defs xs))
    _ => cantReify val "List"

export
(Reify a, Reify b) => Reify (a, b) where
  reify defs val = case !(reifyCon defs builtinNS "Pair" val) of
    (KMkPair, [_, _, x, y]) => pure (!(reifyArg defs x), !(reifyArg defs y))
    _ => cantReify val "Pair"

export
Reify Namespace where
  reify defs val = case !(reifyCon defs reflectionTTNS "Namespace" val) of
    (KMkNS, [ids]) => pure (unsafeFoldNamespace !(reifyArg defs ids))
    _ => cantReify val "Namespace"

export
Reify ModuleIdent where
  reify defs val = case !(reifyCon defs reflectionTTNS "ModuleIdent" val) of
    (KMkMI, [ids]) => pure (unsafeFoldModuleIdent !(reifyArg defs ids))
    _ => cantReify val "ModuleIdent"

export
Reify UserName where
  reify defs val = case !(reifyCon defs reflectionTTNS "UserName" val) of
    (KBasic, [s]) => pure (Basic !(reifyArg defs s))
    (KField, [s]) => pure (Field !(reifyArg defs s))
    (KUnderscore, []) => pure Underscore
    _ => cantReify val "UserName"

-- A block's printed owner is not enough to reconstruct its full name.
-- Never invent an identity for compiler-internal names.
export
Reify Name where
  reify defs val = case !(reifyCon defs reflectionTTNS "Name" val) of
    (KUN, [n]) => pure (UN !(reifyArg defs n))
    (KMN, [s, i]) => pure (MN !(reifyArg defs s) !(reifyArg defs i))
    (KNS, [ns, n]) => pure (NS !(reifyArg defs ns) !(reifyArg defs n))
    (KDN, [s, n]) => pure (DN !(reifyArg defs s) !(reifyArg defs n))
    (KNested, [i, n]) => pure (Nested !(reifyArg defs i) !(reifyArg defs n))
    (KCaseBlock, [_, _]) => throw (Unsupported (getLoc val) (RefusedElab (reflectiontt KCaseBlock)))
    (KWithBlock, [_, _]) => throw (Unsupported (getLoc val) (RefusedElab (reflectiontt KWithBlock)))
    _ => cantReify val "Name"

export
Reify VirtualIdent where
  reify defs val = case !(reifyCon defs reflectionTTNS "VirtualIdent" val) of
    (KInteractive, []) => pure Interactive
    _ => cantReify val "VirtualIdent"

export
Reify OriginDesc where
  reify defs val = case !(reifyCon defs reflectionTTNS "OriginDesc" val) of
    (KPhysicalIdrSrc, [m]) => pure (PhysicalIdrSrc !(reifyArg defs m))
    (KPhysicalPkgSrc, [f]) => pure (PhysicalPkgSrc !(reifyArg defs f))
    (KVirtual, [id]) => pure (Virtual !(reifyArg defs id))
    _ => cantReify val "OriginDesc"

export
Reify FC where
  reify defs val = case !(reifyCon defs reflectionTTNS "FC" val) of
    (KEmptyFC, []) => pure EmptyFC
    (KMkFC, [src, start, end]) =>
      pure (MkFC !(reifyArg defs src) !(reifyArg defs start) !(reifyArg defs end))
    _ => cantReify val "FC"

export
Reflect String where
  reflect x = Lit (Str x)

||| Base spells every identifier of a reflected name as a `String`: the text
||| enters the session's table of identifiers where a script hands it to the
||| compiler, and an identifier goes back to a script as its text.
export
Reflect Ident where
  reflect i = reflect i.text

export
Reflect Int where
  reflect x = Lit (I x)

export
Reflect Bool where
  reflect True = Con (basics KTrue) []
  reflect False = Con (basics KFalse) []

export
Reflect Nat where
  reflect Z = Con (preludetypes KZ) []
  reflect (S k) = Con (preludetypes KS) [reflect k]

export
Reflect a => Reflect (List a) where
  reflect [] = Con (basics KNil) [Gone]
  reflect (x :: xs) = Con (basics KCons) [Gone, reflect x, reflect xs]

export
Reflect a => Reflect (List1 a) where
  reflect xxs = Con (NS list1NS (knownUN KCons1)) [Gone, reflect (head xxs), reflect (tail xxs)]

export
Reflect a => Reflect (Maybe a) where
  reflect Nothing = Con (preludetypes KNothing) [Gone]
  reflect (Just x) = Con (preludetypes KJust) [Gone, reflect x]

export
Reflect a => Reflect (WithDefault a def) where
  reflect def
    = onWithDefault
        (Con (reflectionttimp KDefaultedValue) [Gone, Gone])
        (\x => Con (reflectionttimp KSpecifiedValue) [Gone, Gone, reflect x])
        def

export
(Reflect a, Reflect b) => Reflect (a, b) where
  reflect (x, y) = Con (builtin KMkPair) [Gone, Gone, reflect x, reflect y]

export
Reflect Namespace where
  reflect ns = Con (reflectiontt KMkNS) [reflect (unsafeUnfoldNamespace ns)]

export
Reflect ModuleIdent where
  reflect ns = Con (reflectiontt KMkMI) [reflect (unsafeUnfoldModuleIdent ns)]

export
Reflect UserName where
  reflect (Basic x) = Con (reflectiontt KBasic) [reflect x]
  reflect (Field x) = Con (reflectiontt KField) [reflect x]
  reflect Underscore = Con (reflectiontt KUnderscore) []

export
Reflect Name where
  reflect (UN x) = Con (reflectiontt KUN) [reflect x]
  reflect (MN x i) = Con (reflectiontt KMN) [reflect x, reflect i]
  reflect (NS ns n) = Con (reflectiontt KNS) [reflect ns, reflect n]
  reflect (DN str n) = Con (reflectiontt KDN) [reflect str, reflect n]
  reflect (Nested ix n) = Con (reflectiontt KNested) [reflect ix, reflect n]
  -- Reflected as base's form: the parent printed (without its namespace,
  -- as a block's message prints it), the ordinal an `Int`.
  reflect (CaseBlock outer i)
      = Con (reflectiontt KCaseBlock) [reflect (show (snd (splitNS outer))), reflect (the Int (cast i))]
  reflect (WithBlock outer i)
      = Con (reflectiontt KWithBlock) [reflect (show (snd (splitNS outer))), reflect (the Int (cast i))]
  reflect (Resolved i) = Numbered i
  reflect _ = Unspelled "as Name, reflecting it is unimplemented or intentionally internal"

primTypeCon : PrimType -> Known
primTypeCon IntType     = KIntType
primTypeCon Int8Type    = KInt8Type
primTypeCon Int16Type   = KInt16Type
primTypeCon Int32Type   = KInt32Type
primTypeCon Int64Type   = KInt64Type
primTypeCon IntegerType = KIntegerType
primTypeCon Bits8Type   = KBits8Type
primTypeCon Bits16Type  = KBits16Type
primTypeCon Bits32Type  = KBits32Type
primTypeCon Bits64Type  = KBits64Type
primTypeCon StringType  = KStringType
primTypeCon CharType    = KCharType
primTypeCon DoubleType  = KDoubleType
primTypeCon WorldType   = KWorldType

export
Reflect PrimType where
  reflect t = Con (reflectiontt (primTypeCon t)) []

export
Reify PrimType where
  reify defs val = case !(reifyCon defs reflectionTTNS "PrimType" val) of
    (k, []) => maybe (cantReify val "PrimType") pure (find ((ordinal k ==) . ordinal . primTypeCon) primTypes)
    _ => cantReify val "PrimType"

-- A literal keeps its exact width and signedness in both directions.
-- Only a reflected type has a constructor in place of a primitive payload.
constantCon : Constant -> Known
constantCon (I _) = KI
constantCon (I8 _) = KI8
constantCon (I16 _) = KI16
constantCon (I32 _) = KI32
constantCon (I64 _) = KI64
constantCon (BI _) = KBI
constantCon (B8 _) = KB8
constantCon (B16 _) = KB16
constantCon (B32 _) = KB32
constantCon (B64 _) = KB64
constantCon (Str _) = KStr
constantCon (Ch _) = KCh
constantCon (Db _) = KDb
constantCon (PrT _) = KPrT
constantCon WorldVal = KWorldVal

export
Reify Constant where
  reify defs val = case !(reifyCon defs reflectionTTNS "Constant" val) of
    (KWorldVal, []) => pure WorldVal
    (KPrT, [ty]) => pure (PrT !(reifyArg defs ty))
    (k, [(_, x)]) => do
      NPrimVal _ lit <- evalClosure defs x | _ => cantReify val "literal"
      if ordinal k == ordinal (constantCon lit) then pure lit else cantReify val "literal"
    _ => cantReify val "Constant"

export
Reflect Constant where
  reflect lit = Con (reflectiontt (constantCon lit)) $ case lit of
    WorldVal => []
    PrT ty => [reflect ty]
    _ => [Lit lit]

export
Reflect Visibility where
  reflect Private = Con (reflectiontt KPrivate) []
  reflect Export = Con (reflectiontt KExport) []
  reflect Public = Con (reflectiontt KPublic) []

export
Reflect TotalReq where
  reflect Total = Con (reflectiontt KTotal) []
  reflect CoveringOnly = Con (reflectiontt KCoveringOnly) []
  reflect PartialOK = Con (reflectiontt KPartialOK) []

export
Reflect RigCount where
  reflect r = Con (reflectiontt (elimSemi KM0 KM1 (const KMW) r)) []

export
Reflect t => Reflect (PiInfo t) where
  reflect Implicit = Con (reflectiontt KImplicitArg) [Gone]
  reflect Explicit = Con (reflectiontt KExplicitArg) [Gone]
  reflect AutoImplicit = Con (reflectiontt KAutoImplicit) [Gone]
  reflect (DefImplicit t) = Con (reflectiontt KDefImplicit) [Gone, reflect t]

export
Reflect LazyReason where
  reflect LInf = Con (reflectiontt KLInf) []
  reflect LLazy = Con (reflectiontt KLLazy) []
  reflect LUnknown = Con (reflectiontt KLUnknown) []

export
Reflect VirtualIdent where
  reflect Interactive = Con (reflectiontt KInteractive) []

export
Reflect OriginDesc where
  reflect (PhysicalIdrSrc ident) = Con (reflectiontt KPhysicalIdrSrc) [reflect ident]
  reflect (PhysicalPkgSrc fname) = Con (reflectiontt KPhysicalPkgSrc) [reflect fname]
  reflect (Virtual ident) = Con (reflectiontt KVirtual) [reflect ident]

export
Reflect FC where
  reflect EmptyFC = OpenInPattern (Con (reflectiontt KEmptyFC) [])
  reflect (MkFC fn start end)
      = OpenInPattern (Con (reflectiontt KMkFC) [reflect fn, reflect start, reflect end])
  reflect (MkVirtualFC fn start end) = reflect (MkFC fn start end)

export
Reflect a => Reflect (WithFC a) where
  reflect value = Con (reflectiontt KMkFCVal) [Gone, reflect value.fc, reflect value.val]

||| The term a spelling stands for, at the quotation's location.
export
quoted : {vars : _} -> FC -> Defs -> (onLHS : Bool) -> Spelled -> Core (Term vars)
quoted fc defs lhs (Con n args) = appCon fc defs n !(traverse (quoted fc defs lhs) args)
quoted fc _ _ (Lit c) = pure (PrimVal fc c)
quoted fc _ _ Gone = pure (Erased fc Placeholder)
quoted fc defs lhs (OpenInPattern x) = if lhs then pure (Erased fc Placeholder) else quoted fc defs lhs x
quoted _ _ _ (Escaped fc n) = pure (Ref fc Bound n)
quoted fc defs lhs (Numbered i) = case !(full (gamma defs) (Resolved i)) of
  Resolved _ => quoted fc defs lhs (Unspelled "as Name directly, Resolved is intentionally internal")
  n => quoted fc defs lhs (reflect n)
quoted fc _ _ (Unspelled what) = throw (GenericMsg fc ("Can't reflect " ++ what))
quoted _ _ _ (Refused err) = throw err
