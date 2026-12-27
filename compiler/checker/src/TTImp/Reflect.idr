-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Reflect

import Core.Context
import Core.Env
import Core.Normalise
import Core.Reflect
import Core.Value

import TTImp.TTImp
import Libraries.Data.WithDefault

%default covering

||| The depth base's reflected syntax holds for a search written `%search`,
||| as the language's parser writes that syntax.
writtenSearchDepth : Nat
writtenSearchDepth = 50

export
Reflect BindMode where
  reflect fc defs lhs env (PI c)
      = appCon fc defs (reflectionttimp KPI) [!(reflect fc defs lhs env c)]
  reflect fc defs lhs env PATTERN
      = getCon fc defs (reflectionttimp KPATTERN)
  reflect fc defs lhs env COVERAGE
      = getCon fc defs (reflectionttimp KCOVERAGE)
  reflect fc defs lhs env NONE
      = getCon fc defs (reflectionttimp KNONE)

export
Reflect UseSide where
  reflect fc defs lhs env UseLeft
      = getCon fc defs (reflectionttimp KUseLeft)
  reflect fc defs lhs env UseRight
      = getCon fc defs (reflectionttimp KUseRight)

export
Reflect DotReason where
  reflect fc defs lhs env NonLinearVar
      = getCon fc defs (reflectionttimp KNonLinearVar)
  reflect fc defs lhs env VarApplied
      = getCon fc defs (reflectionttimp KVarApplied)
  reflect fc defs lhs env NotConstructor
      = getCon fc defs (reflectionttimp KNotConstructor)
  reflect fc defs lhs env ErasedArg
      = getCon fc defs (reflectionttimp KErasedArg)
  reflect fc defs lhs env UserDotted
      = getCon fc defs (reflectionttimp KUserDotted)
  reflect fc defs lhs env UnderAppliedCon
      = getCon fc defs (reflectionttimp KUnderAppliedCon)

-- Check consumes the expression fragment of TTImp. Declarations, nested
-- elaborator calls and other unsupported forms must not enter the checker
-- through a quotation.
export
Reify RawImp where
  reify defs val = case !(reifyCon defs reflectionTTImpNS "TTImp" val) of
    (KIVar, [fc, n]) => pure (IVar !(reifyArg defs fc) !(reifyArg defs n))
    (KIApp, [fc, f, a]) =>
      pure (IApp !(reifyArg defs fc) !(reifyArg defs f) !(reifyArg defs a))
    (KINamedApp, [fc, f, n, a]) =>
      pure (INamedApp !(reifyArg defs fc) !(reifyArg defs f) !(reifyArg defs n) !(reifyArg defs a))
    (KIAutoApp, [fc, f, a]) =>
      pure (IAutoApp !(reifyArg defs fc) !(reifyArg defs f) !(reifyArg defs a))
    (KIPrimVal, [fc, c]) => pure (IPrimVal !(reifyArg defs fc) !(reifyArg defs c))
    (KIType, [fc]) => pure (IType !(reifyArg defs fc))
    (KImplicit, [fc, bind]) => pure (Implicit !(reifyArg defs fc) !(reifyArg defs bind))
    (k, _) => throw (Unsupported (getLoc val) (RefusedElab (reflectionttimp k)))

mutual
  export
  Reflect RawImp where
    reflect fc defs lhs env (IVar tfc n)
        = appCon fc defs (reflectionttimp KIVar) [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env n)]
    reflect fc defs lhs env (IPi tfc c p mn aty rty)
        = appCon fc defs (reflectionttimp KIPi)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env c), !(reflect fc defs lhs env p),
             !(reflect fc defs lhs env mn), !(reflect fc defs lhs env aty), !(reflect fc defs lhs env rty)]
    reflect fc defs lhs env (ILam tfc c p mn aty rty)
        = appCon fc defs (reflectionttimp KILam)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env c), !(reflect fc defs lhs env p),
             !(reflect fc defs lhs env mn), !(reflect fc defs lhs env aty), !(reflect fc defs lhs env rty)]
    reflect fc defs lhs env (ILet tfc lhsFC c n aty aval sc)
        = appCon fc defs (reflectionttimp KILet)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env lhsFC), !(reflect fc defs lhs env c),
             !(reflect fc defs lhs env n), !(reflect fc defs lhs env aty), !(reflect fc defs lhs env aval),
             !(reflect fc defs lhs env sc)]
    reflect fc defs lhs env (ICase tfc opts sc ty cs)
        = appCon fc defs (reflectionttimp KICase)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env opts), !(reflect fc defs lhs env sc),
             !(reflect fc defs lhs env ty), !(reflect fc defs lhs env cs)]
    reflect fc defs lhs env (ILocal tfc ds sc)
        = appCon fc defs (reflectionttimp KILocal)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env ds), !(reflect fc defs lhs env sc)]
    reflect fc defs lhs env (ICaseLocal tfc u i args t)
        = reflect fc defs lhs env t -- shouldn't see this anyway...
    reflect fc defs lhs env (IUpdate tfc ds sc)
        = appCon fc defs (reflectionttimp KIUpdate)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env ds), !(reflect fc defs lhs env sc)]
    reflect fc defs lhs env (IApp tfc f a)
        = appCon fc defs (reflectionttimp KIApp)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env f), !(reflect fc defs lhs env a)]
    reflect fc defs lhs env (IAutoApp tfc f a)
        = appCon fc defs (reflectionttimp KIAutoApp)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env f), !(reflect fc defs lhs env a)]
    reflect fc defs lhs env (INamedApp tfc f m a)
        = appCon fc defs (reflectionttimp KINamedApp)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env f), !(reflect fc defs lhs env m),
             !(reflect fc defs lhs env a)]
    reflect fc defs lhs env (IWithApp tfc f a)
        = appCon fc defs (reflectionttimp KIWithApp)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env f), !(reflect fc defs lhs env a)]
    -- A quoted search is the term its syntax writes in the language, with
    -- the depth the language gives `%search`. This checker's search has no
    -- depth, so it is only what a script sees of the term it quoted.
    reflect fc defs lhs env (ISearch tfc)
        = appCon fc defs (reflectionttimp KISearch)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env writtenSearchDepth)]
    reflect fc defs lhs env (IAlternative tfc t as)
        = appCon fc defs (reflectionttimp KIAlternative)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env t), !(reflect fc defs lhs env as)]
    -- Base's reflected syntax has no such node, so a script sees the
    -- alternative upstream builds for the same syntax: its two readings,
    -- the value the default.
    reflect fc defs lhs env (ITypeOrValue tfc ovl)
        = reflect fc defs lhs env
            (IAlternative tfc (UniqueDefault (valueReading tfc ovl))
                          [typeReading tfc ovl, valueReading tfc ovl])
    reflect fc defs lhs env (IRewrite tfc t sc)
        = appCon fc defs (reflectionttimp KIRewrite)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env t), !(reflect fc defs lhs env sc)]
    reflect fc defs lhs env (ICoerced tfc d) = reflect fc defs lhs env d
    reflect fc defs lhs env (IBindHere tfc n sc)
        = appCon fc defs (reflectionttimp KIBindHere)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env n), !(reflect fc defs lhs env sc)]
    reflect fc defs lhs env (IBindVar tfc n)
        = appCon fc defs (reflectionttimp KIBindVar) [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env n)]
    reflect fc defs lhs env (IAs tfc nameFC s n t)
        = appCon fc defs (reflectionttimp KIAs)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env nameFC), !(reflect fc defs lhs env s),
             !(reflect fc defs lhs env n), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IMustUnify tfc r t)
        = appCon fc defs (reflectionttimp KIMustUnify)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env r), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IDelayed tfc r t)
        = appCon fc defs (reflectionttimp KIDelayed)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env r), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IDelay tfc t)
        = appCon fc defs (reflectionttimp KIDelay) [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IForce tfc t)
        = appCon fc defs (reflectionttimp KIForce) [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IQuote tfc t)
        = appCon fc defs (reflectionttimp KIQuote) [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IQuoteName tfc t)
        = appCon fc defs (reflectionttimp KIQuoteName) [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IQuoteDecl tfc t)
        = appCon fc defs (reflectionttimp KIQuoteDecl) [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IUnquote tfc (IVar _ t@(MN _ _)))
        = pure (Ref tfc Bound t)
    reflect fc defs lhs env (IUnquote tfc _)
        = throw (GenericMsg tfc "Can't escape in this part of a quoted term")
    reflect fc defs lhs env (IRunElab tfc _)
        = throw (Unsupported tfc (RefusedElab (knownUN KMacro)))
    reflect fc defs lhs env (IPrimVal tfc t)
        = appCon fc defs (reflectionttimp KIPrimVal) [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IType tfc)
        = appCon fc defs (reflectionttimp KIType) [!(reflect fc defs lhs env tfc)]
    reflect fc defs lhs env (IHole tfc t)
        = appCon fc defs (reflectionttimp KIHole) [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IUnifyLog tfc _ t)
        = reflect fc defs lhs env t
    reflect fc defs True env (Implicit tfc t)
        = pure (Erased fc Placeholder)
    reflect fc defs lhs env (Implicit tfc t)
        = appCon fc defs (reflectionttimp KImplicit) [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (IWithUnambigNames tfc ns t)
        = appCon fc defs (reflectionttimp KIWithUnambigNames)
            [!(reflect fc defs lhs env tfc), !(reflect fc defs lhs env ns), !(reflect fc defs lhs env t)]

  export
  Reflect IFieldUpdate where
    reflect fc defs lhs env (ISetField p t)
        = appCon fc defs (reflectionttimp KISetField) [!(reflect fc defs lhs env p), !(reflect fc defs lhs env t)]
    reflect fc defs lhs env (ISetFieldApp p t)
        = appCon fc defs (reflectionttimp KISetFieldApp) [!(reflect fc defs lhs env p), !(reflect fc defs lhs env t)]

  export
  Reflect AltType where
    reflect fc defs lhs env FirstSuccess = getCon fc defs (reflectionttimp KFirstSuccess)
    reflect fc defs lhs env Unique = getCon fc defs (reflectionttimp KUnique)
    reflect fc defs lhs env (UniqueDefault x)
        = appCon fc defs (reflectionttimp KUniqueDefault) [!(reflect fc defs lhs env x)]

  export
  Reflect FnOpt where
    reflect fc defs lhs env Unsafe = getCon fc defs (reflectionttimp KUnsafe)
    reflect fc defs lhs env Inline = getCon fc defs (reflectionttimp KInline)
    reflect fc defs lhs env NoInline = getCon fc defs (reflectionttimp KNoInline)
    reflect fc defs lhs env Deprecate = getCon fc defs (reflectionttimp KDeprecate)
    reflect fc defs lhs env TCInline = getCon fc defs (reflectionttimp KTCInline)
    reflect fc defs lhs env (Hint x)
        = appCon fc defs (reflectionttimp KHint) [!(reflect fc defs lhs env x)]
    reflect fc defs lhs env (GlobalHint x)
        = appCon fc defs (reflectionttimp KGlobalHint) [!(reflect fc defs lhs env x)]
    reflect fc defs lhs env ExternFn = getCon fc defs (reflectionttimp KExternFn)
    reflect fc defs lhs env (ForeignFn x)
        = appCon fc defs (reflectionttimp KForeignFn) [!(reflect fc defs lhs env x)]
    reflect fc defs lhs env Macro = getCon fc defs (reflectionttimp KMacro)
    reflect fc defs lhs env Invertible = getCon fc defs (reflectionttimp KInvertible)
    reflect fc defs lhs env (Totality r)
        = appCon fc defs (reflectionttimp KTotality) [!(reflect fc defs lhs env r)]
    reflect fc defs lhs env (SpecArgs r)
        = appCon fc defs (reflectionttimp KSpecArgs) [!(reflect fc defs lhs env r)]

  export
  Reflect ImpTy where
    reflect fc defs lhs env ty
        = appCon fc defs (reflectionttimp KMkTy)
            [!(reflect fc defs lhs env ty.fc), !(reflect fc defs lhs env ty.tyName), !(reflect fc defs lhs env ty.val)]

  export
  Reflect DataOpt where
    reflect fc defs lhs env (SearchBy x)
        = appCon fc defs (reflectionttimp KSearchBy) [!(reflect fc defs lhs env x)]
    reflect fc defs lhs env NoHints = getCon fc defs (reflectionttimp KNoHints)
    reflect fc defs lhs env UniqueSearch = getCon fc defs (reflectionttimp KUniqueSearch)
    reflect fc defs lhs env External = getCon fc defs (reflectionttimp KExternal)
    reflect fc defs lhs env NoNewtype = getCon fc defs (reflectionttimp KNoNewtype)

  export
  Reflect ImpData where
    reflect fc defs lhs env (MkImpData v w x y z)
        = appCon fc defs (reflectionttimp KMkData)
            [!(reflect fc defs lhs env v), !(reflect fc defs lhs env w), !(reflect fc defs lhs env x),
             !(reflect fc defs lhs env y), !(reflect fc defs lhs env z)]
    reflect fc defs lhs env (MkImpLater x y z)
        = appCon fc defs (reflectionttimp KMkLater)
            [!(reflect fc defs lhs env x), !(reflect fc defs lhs env y), !(reflect fc defs lhs env z)]

  export
  Reflect IField where
    reflect fc defs lhs env field -- Order matters to maintain compatibility with elab reflection
        = appCon fc defs (reflectionttimp KMkIField)
            [!(reflect fc defs lhs env field.fc), !(reflect fc defs lhs env field.rig),
             !(reflect fc defs lhs env field.val.info), !(reflect fc defs lhs env field.name.val),
             !(reflect fc defs lhs env field.val.boundType)]
  export
  Reflect ImpRecord where
    reflect fc defs lhs env r@(MkFCVal _ $ MkImpRecord header body)
        = appCon fc defs (reflectionttimp KMkRecord)
            [!(reflect fc defs lhs env r.fc), !(reflect fc defs lhs env header.name.val),
             !(reflect fc defs lhs env (map toOldParams header.val)), !(reflect fc defs lhs env body.opts),
             !(reflect fc defs lhs env body.name.val), !(reflect fc defs lhs env body.val)]

  export
  Reflect WithFlag where
    reflect fc defs lhs env Syntactic
        = getCon fc defs (reflectionttimp KSyntactic)

  export
  Reflect ImpClause where
    reflect fc defs lhs env (PatClause x y z)
        = appCon fc defs (reflectionttimp KPatClause)
            [!(reflect fc defs lhs env x), !(reflect fc defs lhs env y), !(reflect fc defs lhs env z)]
    reflect fc defs lhs env (WithClause u v w x y z a)
        = appCon fc defs (reflectionttimp KWithClause)
            [!(reflect fc defs lhs env u), !(reflect fc defs lhs env v), !(reflect fc defs lhs env w),
             !(reflect fc defs lhs env x), !(reflect fc defs lhs env y), !(reflect fc defs lhs env z),
             !(reflect fc defs lhs env a)]
    reflect fc defs lhs env (ImpossibleClause x y)
        = appCon fc defs (reflectionttimp KImpossibleClause)
            [!(reflect fc defs lhs env x), !(reflect fc defs lhs env y)]

  export
  Reflect (IClaimData Name) where
    reflect fc defs lhs env (MkIClaimData w x y z)
        = appCon fc defs (reflectionttimp KMkIClaimData)
            [!(reflect fc defs lhs env w), !(reflect fc defs lhs env x),
             !(reflect fc defs lhs env y), !(reflect fc defs lhs env z)]

  export
  Reflect ImpDecl where
    reflect fc defs lhs env (IClaim v)
        = appCon fc defs (reflectionttimp KIClaim) [!(reflect fc defs lhs env v)]
    reflect fc defs lhs env (IData x y z w)
        = appCon fc defs (reflectionttimp KIData)
            [!(reflect fc defs lhs env x), !(reflect fc defs lhs env y),
             !(reflect fc defs lhs env z), !(reflect fc defs lhs env w)]
    reflect fc defs lhs env (IDef x y z)
        = appCon fc defs (reflectionttimp KIDef)
            [!(reflect fc defs lhs env x), !(reflect fc defs lhs env y), !(reflect fc defs lhs env z)]
    reflect fc defs lhs env (IParameters x y z)
        = appCon fc defs (reflectionttimp KIParameters)
            [!(reflect fc defs lhs env x), !(reflect fc defs lhs env (map toOldParams (forget y))),
             !(reflect fc defs lhs env z)]
    reflect fc defs lhs env (IRecord w x y z u)
        = appCon fc defs (reflectionttimp KIRecord)
            [!(reflect fc defs lhs env w), !(reflect fc defs lhs env (map show x)), -- Base holds nested ns as text.
             !(reflect fc defs lhs env y), !(reflect fc defs lhs env z), !(reflect fc defs lhs env u)]
    reflect fc defs lhs env (IFail {})
        = throw (GenericMsg fc "Can't reflect a failing block")
    reflect fc defs lhs env (INamespace x y z)
        = appCon fc defs (reflectionttimp KINamespace)
            [!(reflect fc defs lhs env x), !(reflect fc defs lhs env y), !(reflect fc defs lhs env z)]
    reflect fc defs lhs env (ITransform w x y z)
        = appCon fc defs (reflectionttimp KITransform)
            [!(reflect fc defs lhs env w), !(reflect fc defs lhs env x),
             !(reflect fc defs lhs env y), !(reflect fc defs lhs env z)]
    reflect fc defs lhs env (IPragma _ _ x)
        = throw (GenericMsg fc "Can't reflect a pragma")
    reflect fc defs lhs env (ILog x)
        = appCon fc defs (reflectionttimp KILog) [!(reflect fc defs lhs env x)]
    reflect fc defs lhs env (IBuiltin {})
        = throw (GenericMsg fc "Can't reflect a %builtin")
