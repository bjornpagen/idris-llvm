-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Reflect

import Data.List1

import Core.Context
import Core.Env
import Core.Normalise
import Core.Value

import Libraries.Data.WithDefault

%default covering


public export
interface Reflect a where
  reflect : {vars : _} ->
            FC -> Defs -> (onLHS : Bool) ->
            Env Term vars -> a -> Core (Term vars)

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
    = do fn <- getCon fc defs n
         resolved (gamma defs) (apply fc fn args)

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

export
cantReflect : FC -> String -> Core a
cantReflect fc ty
    = throw (GenericMsg fc ("Can't reflect as " ++ ty))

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
Reflect () where
  reflect fc defs lhs env _ = getCon fc defs (builtin KMkUnit)

export
Reflect String where
  reflect fc defs lhs env x = pure (PrimVal fc (Str x))

||| Base spells every identifier of a reflected name as a `String`: the text
||| enters the session's table of identifiers where a script hands it to the
||| compiler, and an identifier goes back to a script as its text.
export
Reflect Ident where
  reflect fc defs lhs env i = reflect fc defs lhs env i.text

export
Reflect Int where
  reflect fc defs lhs env x = pure (PrimVal fc (I x))

export
Reflect Int8 where
  reflect fc defs lhs env x = pure (PrimVal fc (I8 x))

export
Reflect Int16 where
  reflect fc defs lhs env x = pure (PrimVal fc (I16 x))

export
Reflect Int32 where
  reflect fc defs lhs env x = pure (PrimVal fc (I32 x))

export
Reflect Int64 where
  reflect fc defs lhs env x = pure (PrimVal fc (I64 x))

export
Reflect Bits8 where
  reflect fc defs lhs env x = pure (PrimVal fc (B8 x))

export
Reflect Bits16 where
  reflect fc defs lhs env x = pure (PrimVal fc (B16 x))

export
Reflect Bits32 where
  reflect fc defs lhs env x = pure (PrimVal fc (B32 x))

export
Reflect Bits64 where
  reflect fc defs lhs env x = pure (PrimVal fc (B64 x))

export
Reflect Integer where
  reflect fc defs lhs env x = pure (PrimVal fc (BI x))

export
Reflect Char where
  reflect fc defs lhs env x = pure (PrimVal fc (Ch x))

export
Reflect Double where
  reflect fc defs lhs env x = pure (PrimVal fc (Db x))

export
Reflect Bool where
  reflect fc defs lhs env True = getCon fc defs (basics KTrue)
  reflect fc defs lhs env False = getCon fc defs (basics KFalse)

export
Reflect Nat where
  reflect fc defs lhs env Z = getCon fc defs (preludetypes KZ)
  reflect fc defs lhs env (S k)
      = do k' <- reflect fc defs lhs env k
           appCon fc defs (preludetypes KS) [k']

export
Reflect a => Reflect (List a) where
  reflect fc defs lhs env [] = appCon fc defs (basics KNil) [Erased fc Placeholder]
  reflect fc defs lhs env (x :: xs)
      = do x' <- reflect fc defs lhs env x
           xs' <- reflect fc defs lhs env xs
           appCon fc defs (basics KCons) [Erased fc Placeholder, x', xs']

export
Reflect a => Reflect (List1 a) where
  reflect fc defs lhs env xxs
      = do x' <- reflect fc defs lhs env (head xxs)
           xs' <- reflect fc defs lhs env (tail xxs)
           appCon fc defs (NS list1NS (knownUN KCons1)) [Erased fc Placeholder, x', xs']

export
Reflect a => Reflect (SnocList a) where
  reflect fc defs lhs env [<] = appCon fc defs (basics KLin) [Erased fc Placeholder]
  reflect fc defs lhs env (sx :< x)
      = do sx' <- reflect fc defs lhs env sx
           x' <- reflect fc defs lhs env x
           appCon fc defs (basics KSnoc) [Erased fc Placeholder, sx', x']

export
Reflect a => Reflect (Maybe a) where
  reflect fc defs lhs env Nothing = appCon fc defs (preludetypes KNothing) [Erased fc Placeholder]
  reflect fc defs lhs env (Just x)
      = do x' <- reflect fc defs lhs env x
           appCon fc defs (preludetypes KJust) [Erased fc Placeholder, x']


export
Reflect a => Reflect (WithDefault a def) where
  reflect fc defs lhs env def
    = onWithDefault
        (appCon fc defs (reflectionttimp KDefaultedValue) [Erased fc Placeholder, Erased fc Placeholder])
        (\x => do x' <- reflect fc defs lhs env x
                  appCon fc defs (reflectionttimp KSpecifiedValue) [Erased fc Placeholder, Erased fc Placeholder, x'])
        def

export
(Reflect a, Reflect b) => Reflect (a, b) where
  reflect fc defs lhs env (x, y)
      = do x' <- reflect fc defs lhs env x
           y' <- reflect fc defs lhs env y
           appCon fc defs (builtin KMkPair) [Erased fc Placeholder, Erased fc Placeholder, x', y']

export
Reflect Namespace where
  reflect fc defs lhs env ns
    = do ns' <- reflect fc defs lhs env (unsafeUnfoldNamespace ns)
         appCon fc defs (reflectiontt KMkNS) [ns']

export
Reflect ModuleIdent where
  reflect fc defs lhs env ns
    = do ns' <- reflect fc defs lhs env (unsafeUnfoldModuleIdent ns)
         appCon fc defs (reflectiontt KMkMI) [ns']

export
Reflect UserName where
  reflect fc defs lhs env (Basic x)
      = do x' <- reflect fc defs lhs env x
           appCon fc defs (reflectiontt KBasic) [x']
  reflect fc defs lhs env (Field x)
      = do x' <- reflect fc defs lhs env x
           appCon fc defs (reflectiontt KField) [x']
  reflect fc defs lhs env Underscore
      = do appCon fc defs (reflectiontt KUnderscore) []

export
Reflect Name where
  reflect fc defs lhs env (UN x)
      = do x' <- reflect fc defs lhs env x
           appCon fc defs (reflectiontt KUN) [x']
  reflect fc defs lhs env (MN x i)
      = do x' <- reflect fc defs lhs env x
           i' <- reflect fc defs lhs env i
           appCon fc defs (reflectiontt KMN) [x', i']
  reflect fc defs lhs env (NS ns n)
      = do ns' <- reflect fc defs lhs env ns
           n' <- reflect fc defs lhs env n
           appCon fc defs (reflectiontt KNS) [ns', n']
  reflect fc defs lhs env (DN str n)
      = do str' <- reflect fc defs lhs env str
           n' <- reflect fc defs lhs env n
           appCon fc defs (reflectiontt KDN) [str', n']
  reflect fc defs lhs env (Nested ix n)
      = do ix' <- reflect fc defs lhs env ix
           n'  <- reflect fc defs lhs env n
           appCon fc defs (reflectiontt KNested) [ix',n']
  -- Reflected as base's form: the parent printed (without its namespace,
  -- as a block's message prints it), the ordinal an `Int`.
  reflect fc defs lhs env (CaseBlock outer i)
      = do outer' <- reflect fc defs lhs env (show (snd (splitNS outer)))
           i' <- reflect fc defs lhs env (the Int (cast i))
           appCon fc defs (reflectiontt KCaseBlock) [outer',i']
  reflect fc defs lhs env (WithBlock outer i)
      = do outer' <- reflect fc defs lhs env (show (snd (splitNS outer)))
           i' <- reflect fc defs lhs env (the Int (cast i))
           appCon fc defs (reflectiontt KWithBlock) [outer',i']
  reflect fc defs lhs env (Resolved i)
      = case !(full (gamma defs) (Resolved i)) of
             Resolved _ => cantReflect fc
                      "Name directly, Resolved is intentionally internal"
             n => reflect fc defs lhs env n
  reflect fc defs lhs env n = cantReflect fc
    "Name, reflecting it is unimplemented or intentionally internal"

export
Reflect NameType where
  reflect fc defs lhs env Bound = getCon fc defs (reflectiontt KBound)
  reflect fc defs lhs env Func = getCon fc defs (reflectiontt KFunc)
  reflect fc defs lhs env (DataCon t i)
      = do t' <- reflect fc defs lhs env t
           i' <- reflect fc defs lhs env i
           appCon fc defs (reflectiontt KDataCon) [t', i']
  reflect fc defs lhs env (TyCon i)
      = do i' <- reflect fc defs lhs env i
           appCon fc defs (reflectiontt KTyCon) [PrimVal fc (I 0), i']

export
Reflect PrimType where
  reflect fc defs lhs env IntType
      = getCon fc defs (reflectiontt KIntType)
  reflect fc defs lhs env Int8Type
      = getCon fc defs (reflectiontt KInt8Type)
  reflect fc defs lhs env Int16Type
      = getCon fc defs (reflectiontt KInt16Type)
  reflect fc defs lhs env Int32Type
      = getCon fc defs (reflectiontt KInt32Type)
  reflect fc defs lhs env Int64Type
      = getCon fc defs (reflectiontt KInt64Type)
  reflect fc defs lhs env IntegerType
      = getCon fc defs (reflectiontt KIntegerType)
  reflect fc defs lhs env Bits8Type
      = getCon fc defs (reflectiontt KBits8Type)
  reflect fc defs lhs env Bits16Type
      = getCon fc defs (reflectiontt KBits16Type)
  reflect fc defs lhs env Bits32Type
      = getCon fc defs (reflectiontt KBits32Type)
  reflect fc defs lhs env Bits64Type
      = getCon fc defs (reflectiontt KBits64Type)
  reflect fc defs lhs env StringType
      = getCon fc defs (reflectiontt KStringType)
  reflect fc defs lhs env CharType
      = getCon fc defs (reflectiontt KCharType)
  reflect fc defs lhs env DoubleType
      = getCon fc defs (reflectiontt KDoubleType)
  reflect fc defs lhs env WorldType
      = getCon fc defs (reflectiontt KWorldType)

export
Reify PrimType where
  reify defs val = case !(reifyCon defs reflectionTTNS "PrimType" val) of
    (KIntType, []) => pure IntType
    (KInt8Type, []) => pure Int8Type
    (KInt16Type, []) => pure Int16Type
    (KInt32Type, []) => pure Int32Type
    (KInt64Type, []) => pure Int64Type
    (KIntegerType, []) => pure IntegerType
    (KBits8Type, []) => pure Bits8Type
    (KBits16Type, []) => pure Bits16Type
    (KBits32Type, []) => pure Bits32Type
    (KBits64Type, []) => pure Bits64Type
    (KStringType, []) => pure StringType
    (KCharType, []) => pure CharType
    (KDoubleType, []) => pure DoubleType
    (KWorldType, []) => pure WorldType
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
  reflect fc defs lhs env lit =
    let con = reflectiontt (constantCon lit) in
    case lit of
      WorldVal => getCon fc defs con
      PrT ty => appCon fc defs con [!(reflect fc defs lhs env ty)]
      _ => appCon fc defs con [PrimVal fc lit]

export
Reflect Visibility where
  reflect fc defs lhs env Private = getCon fc defs (reflectiontt KPrivate)
  reflect fc defs lhs env Export = getCon fc defs (reflectiontt KExport)
  reflect fc defs lhs env Public = getCon fc defs (reflectiontt KPublic)

export
Reflect TotalReq where
  reflect fc defs lhs env Total = getCon fc defs (reflectiontt KTotal)
  reflect fc defs lhs env CoveringOnly = getCon fc defs (reflectiontt KCoveringOnly)
  reflect fc defs lhs env PartialOK = getCon fc defs (reflectiontt KPartialOK)

export
Reflect RigCount where
  reflect fc defs lhs env r
      = elimSemi (getCon fc defs (reflectiontt KM0))
                 (getCon fc defs (reflectiontt KM1))
                 (const (getCon fc defs (reflectiontt KMW)))
                 r

export
Reflect t => Reflect (PiInfo t) where
  reflect fc defs lhs env Implicit
      = appCon fc defs (reflectiontt KImplicitArg) [Erased fc Placeholder]
  reflect fc defs lhs env Explicit
      = appCon fc defs (reflectiontt KExplicitArg) [Erased fc Placeholder]
  reflect fc defs lhs env AutoImplicit
      = appCon fc defs (reflectiontt KAutoImplicit) [Erased fc Placeholder]
  reflect fc defs lhs env (DefImplicit t)
      = do t' <- reflect fc defs lhs env t
           appCon fc defs (reflectiontt KDefImplicit) [Erased fc Placeholder, t']

export
Reflect LazyReason where
  reflect fc defs lhs env LInf = getCon fc defs (reflectiontt KLInf)
  reflect fc defs lhs env LLazy = getCon fc defs (reflectiontt KLLazy)
  reflect fc defs lhs env LUnknown = getCon fc defs (reflectiontt KLUnknown)

export
Reflect BuiltinType where
  reflect fc defs lhs env BuiltinNatural
      = getCon fc defs (reflectiontt KBuiltinNatural)
  reflect fc defs lhs env NaturalToInteger
      = getCon fc defs (reflectiontt KNaturalToInteger)
  reflect fc defs lhs env IntegerToNatural
      = getCon fc defs (reflectiontt KIntegerToNatural)

export
Reflect VirtualIdent where
  reflect fc defs lhs env Interactive
      = getCon fc defs (reflectiontt KInteractive)

export
Reflect OriginDesc where
  reflect fc defs lhs env (PhysicalIdrSrc ident)
      = do ident' <- reflect fc defs lhs env ident
           appCon fc defs (reflectiontt KPhysicalIdrSrc) [ident']
  reflect fc defs lhs env (PhysicalPkgSrc fname)
      = do fname' <- reflect fc defs lhs env fname
           appCon fc defs (reflectiontt KPhysicalPkgSrc) [fname']
  reflect fc defs lhs env (Virtual ident)
      = do ident' <- reflect fc defs lhs env ident
           appCon fc defs (reflectiontt KVirtual) [ident']

export
Reflect FC where
  reflect fc defs True env _ = pure $ Erased fc Placeholder
  reflect fc defs lhs env (MkFC fn start end)
      = do fn' <- reflect fc defs lhs env fn
           start' <- reflect fc defs lhs env start
           end' <- reflect fc defs lhs env end
           appCon fc defs (reflectiontt KMkFC) [fn', start', end']
  reflect fc defs lhs env (MkVirtualFC fn start end)
      = do fn' <- reflect fc defs lhs env fn
           start' <- reflect fc defs lhs env start
           end' <- reflect fc defs lhs env end
           appCon fc defs (reflectiontt KMkFC) [fn', start', end']
  reflect fc defs lhs env EmptyFC = getCon fc defs (reflectiontt KEmptyFC)

export
Reflect a => Reflect (WithFC a) where
  reflect fc defs lhs env value
      = do loc' <- reflect fc defs lhs env value.fc
           val' <- reflect fc defs lhs env value.val
           appCon fc defs (reflectiontt KMkFCVal) [Erased fc Placeholder, loc', val']
