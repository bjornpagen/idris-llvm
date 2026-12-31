-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Reflect

import Core.Context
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
  reflect (PI c) = Con (reflectionttimp KPI) [reflect c]
  reflect PATTERN = Con (reflectionttimp KPATTERN) []
  reflect COVERAGE = Con (reflectionttimp KCOVERAGE) []
  reflect NONE = Con (reflectionttimp KNONE) []

export
Reflect UseSide where
  reflect UseLeft = Con (reflectionttimp KUseLeft) []
  reflect UseRight = Con (reflectionttimp KUseRight) []

export
Reflect DotReason where
  reflect NonLinearVar = Con (reflectionttimp KNonLinearVar) []
  reflect VarApplied = Con (reflectionttimp KVarApplied) []
  reflect NotConstructor = Con (reflectionttimp KNotConstructor) []
  reflect ErasedArg = Con (reflectionttimp KErasedArg) []
  reflect UserDotted = Con (reflectionttimp KUserDotted) []
  reflect UnderAppliedCon = Con (reflectionttimp KUnderAppliedCon) []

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
    reflect (IVar tfc n) = Con (reflectionttimp KIVar) [reflect tfc, reflect n]
    reflect (IPi tfc c p mn aty rty) = Con (reflectionttimp KIPi)
        [reflect tfc, reflect c, reflect p, reflect mn, reflect aty, reflect rty]
    reflect (ILam tfc c p mn aty rty) = Con (reflectionttimp KILam)
        [reflect tfc, reflect c, reflect p, reflect mn, reflect aty, reflect rty]
    reflect (ILet tfc lhsFC c n aty aval sc) = Con (reflectionttimp KILet)
        [reflect tfc, reflect lhsFC, reflect c, reflect n, reflect aty, reflect aval, reflect sc]
    reflect (ICase tfc opts sc ty cs)
        = Con (reflectionttimp KICase) [reflect tfc, reflect opts, reflect sc, reflect ty, reflect cs]
    reflect (ILocal tfc ds sc) = Con (reflectionttimp KILocal) [reflect tfc, reflect ds, reflect sc]
    reflect (ICaseLocal tfc u i args t)
        = reflect t -- shouldn't see this anyway...
    reflect (IUpdate tfc ds sc) = Con (reflectionttimp KIUpdate) [reflect tfc, reflect ds, reflect sc]
    reflect (IApp tfc f a) = Con (reflectionttimp KIApp) [reflect tfc, reflect f, reflect a]
    reflect (IAutoApp tfc f a) = Con (reflectionttimp KIAutoApp) [reflect tfc, reflect f, reflect a]
    reflect (INamedApp tfc f m a)
        = Con (reflectionttimp KINamedApp) [reflect tfc, reflect f, reflect m, reflect a]
    reflect (IWithApp tfc f a) = Con (reflectionttimp KIWithApp) [reflect tfc, reflect f, reflect a]
    -- A quoted search is the term its syntax writes in the language, with
    -- the depth the language gives `%search`. This checker's search has no
    -- depth, so it is only what a script sees of the term it quoted.
    reflect (ISearch tfc) = Con (reflectionttimp KISearch) [reflect tfc, reflect writtenSearchDepth]
    reflect (IAlternative tfc t as)
        = Con (reflectionttimp KIAlternative) [reflect tfc, reflect t, reflect as]
    -- Base's reflected syntax has no such node, so a script sees the
    -- alternative upstream builds for the same syntax: its two readings,
    -- the value the default.
    reflect (ITypeOrValue tfc ovl) = reflect (IAlternative tfc (UniqueDefault (valueReading tfc ovl))
        [typeReading tfc ovl, valueReading tfc ovl])
    reflect (IRewrite tfc t sc) = Con (reflectionttimp KIRewrite) [reflect tfc, reflect t, reflect sc]
    reflect (ICoerced tfc d) = reflect d
    reflect (IBindHere tfc n sc) = Con (reflectionttimp KIBindHere) [reflect tfc, reflect n, reflect sc]
    reflect (IBindVar tfc n) = Con (reflectionttimp KIBindVar) [reflect tfc, reflect n]
    reflect (IAs tfc nameFC s n t)
        = Con (reflectionttimp KIAs) [reflect tfc, reflect nameFC, reflect s, reflect n, reflect t]
    reflect (IMustUnify tfc r t) = Con (reflectionttimp KIMustUnify) [reflect tfc, reflect r, reflect t]
    reflect (IDelayed tfc r t) = Con (reflectionttimp KIDelayed) [reflect tfc, reflect r, reflect t]
    reflect (IDelay tfc t) = Con (reflectionttimp KIDelay) [reflect tfc, reflect t]
    reflect (IForce tfc t) = Con (reflectionttimp KIForce) [reflect tfc, reflect t]
    reflect (IQuote tfc t) = Con (reflectionttimp KIQuote) [reflect tfc, reflect t]
    reflect (IQuoteName tfc t) = Con (reflectionttimp KIQuoteName) [reflect tfc, reflect t]
    reflect (IQuoteDecl tfc t) = Con (reflectionttimp KIQuoteDecl) [reflect tfc, reflect t]
    reflect (IUnquote tfc (IVar _ t@(MN _ _))) = Escaped tfc t
    reflect (IUnquote tfc _) = Refused (GenericMsg tfc "Can't escape in this part of a quoted term")
    reflect (IRunElab tfc _) = Refused (Unsupported tfc (RefusedElab (knownUN KMacro)))
    reflect (IPrimVal tfc t) = Con (reflectionttimp KIPrimVal) [reflect tfc, reflect t]
    reflect (IType tfc) = Con (reflectionttimp KIType) [reflect tfc]
    reflect (IHole tfc t) = Con (reflectionttimp KIHole) [reflect tfc, reflect t]
    reflect (IUnifyLog tfc _ t) = reflect t
    reflect (Implicit tfc t) = OpenInPattern (Con (reflectionttimp KImplicit) [reflect tfc, reflect t])
    reflect (IWithUnambigNames tfc ns t)
        = Con (reflectionttimp KIWithUnambigNames) [reflect tfc, reflect ns, reflect t]

  export
  Reflect IFieldUpdate where
    reflect (ISetField p t) = Con (reflectionttimp KISetField) [reflect p, reflect t]
    reflect (ISetFieldApp p t) = Con (reflectionttimp KISetFieldApp) [reflect p, reflect t]

  export
  Reflect AltType where
    reflect FirstSuccess = Con (reflectionttimp KFirstSuccess) []
    reflect Unique = Con (reflectionttimp KUnique) []
    reflect (UniqueDefault x) = Con (reflectionttimp KUniqueDefault) [reflect x]

  export
  Reflect FnOpt where
    reflect Unsafe = Con (reflectionttimp KUnsafe) []
    reflect Inline = Con (reflectionttimp KInline) []
    reflect NoInline = Con (reflectionttimp KNoInline) []
    reflect Deprecate = Con (reflectionttimp KDeprecate) []
    reflect TCInline = Con (reflectionttimp KTCInline) []
    reflect (Hint x) = Con (reflectionttimp KHint) [reflect x]
    reflect (GlobalHint x) = Con (reflectionttimp KGlobalHint) [reflect x]
    reflect ExternFn = Con (reflectionttimp KExternFn) []
    reflect (ForeignFn x) = Con (reflectionttimp KForeignFn) [reflect x]
    reflect Macro = Con (reflectionttimp KMacro) []
    reflect Invertible = Con (reflectionttimp KInvertible) []
    reflect (Totality r) = Con (reflectionttimp KTotality) [reflect r]
    reflect (SpecArgs r) = Con (reflectionttimp KSpecArgs) [reflect r]

  export
  Reflect ImpTy where
    reflect ty = Con (reflectionttimp KMkTy) [reflect ty.fc, reflect ty.tyName, reflect ty.val]

  export
  Reflect DataOpt where
    reflect (SearchBy x) = Con (reflectionttimp KSearchBy) [reflect x]
    reflect NoHints = Con (reflectionttimp KNoHints) []
    reflect UniqueSearch = Con (reflectionttimp KUniqueSearch) []
    reflect External = Con (reflectionttimp KExternal) []
    reflect NoNewtype = Con (reflectionttimp KNoNewtype) []

  export
  Reflect ImpData where
    reflect (MkImpData v w x y z)
        = Con (reflectionttimp KMkData) [reflect v, reflect w, reflect x, reflect y, reflect z]
    reflect (MkImpLater x y z) = Con (reflectionttimp KMkLater) [reflect x, reflect y, reflect z]

  export
  Reflect IField where
    reflect field -- Order matters to maintain compatibility with elab reflection
        = Con (reflectionttimp KMkIField)
            [reflect field.fc, reflect field.rig,
             reflect field.val.info, reflect field.name.val,
             reflect field.val.boundType]
  export
  Reflect ImpRecord where
    reflect r@(MkFCVal _ $ MkImpRecord header body) = Con (reflectionttimp KMkRecord)
        [reflect r.fc, reflect header.name.val, reflect (map toOldParams header.val),
         reflect body.opts, reflect body.name.val, reflect body.val]

  export
  Reflect WithFlag where
    reflect Syntactic = Con (reflectionttimp KSyntactic) []

  export
  Reflect ImpClause where
    reflect (PatClause x y z) = Con (reflectionttimp KPatClause) [reflect x, reflect y, reflect z]
    reflect (WithClause u v w x y z a) = Con (reflectionttimp KWithClause)
        [reflect u, reflect v, reflect w, reflect x, reflect y, reflect z, reflect a]
    reflect (ImpossibleClause x y) = Con (reflectionttimp KImpossibleClause) [reflect x, reflect y]

  export
  Reflect (IClaimData Name) where
    reflect (MkIClaimData w x y z)
        = Con (reflectionttimp KMkIClaimData) [reflect w, reflect x, reflect y, reflect z]

  export
  Reflect ImpDecl where
    reflect (IClaim v) = Con (reflectionttimp KIClaim) [reflect v]
    reflect (IData x y z w) = Con (reflectionttimp KIData) [reflect x, reflect y, reflect z, reflect w]
    reflect (IDef x y z) = Con (reflectionttimp KIDef) [reflect x, reflect y, reflect z]
    reflect (IParameters x y z) = Con (reflectionttimp KIParameters)
        [reflect x, reflect (map toOldParams (forget y)), reflect z]
    reflect (IRecord w x y z u)
        = Con (reflectionttimp KIRecord)
            [reflect w, reflect (map show x), -- Base holds nested ns as text.
             reflect y, reflect z, reflect u]
    reflect (IFail {}) = Unspelled "a failing block"
    reflect (INamespace x y z) = Con (reflectionttimp KINamespace) [reflect x, reflect y, reflect z]
    reflect (ITransform w x y z)
        = Con (reflectionttimp KITransform) [reflect w, reflect x, reflect y, reflect z]
    reflect (IPragma _ _ x) = Unspelled "a pragma"
    reflect (ILog x) = Con (reflectionttimp KILog) [reflect x]
    reflect (IBuiltin {}) = Unspelled "a %builtin"
