-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.TTImp.TTC

import Core.Binary
import Core.TTC

import Core.Context

import TTImp.TTImp

import Idris.Syntax.Pragmas

import Libraries.Data.WithDefault

%default covering

TTC BuiltinType where
    toBuf BuiltinNatural = tag 0
    toBuf NaturalToInteger = tag 1
    toBuf IntegerToNatural = tag 2
    fromBuf = case !getTag of
        0 => pure BuiltinNatural
        1 => pure NaturalToInteger
        2 => pure IntegerToNatural
        _ => corrupt "BuiltinType"

mutual
  export
  TTC RawImp where
    toBuf (IVar fc n) = do tag 0; toBuf fc; toBuf n
    toBuf (IPi fc r p n argTy retTy)
        = do tag 1; toBuf fc; toBuf r; toBuf p; toBuf n
             toBuf argTy; toBuf retTy
    toBuf (ILam fc r p n argTy scope)
        = do tag 2; toBuf fc; toBuf r; toBuf p; toBuf n;
             toBuf argTy; toBuf scope
    toBuf (ILet fc lhsFC r n nTy nVal scope)
        = do tag 3; toBuf fc; toBuf lhsFC; toBuf r; toBuf n;
             toBuf nTy; toBuf nVal; toBuf scope
    toBuf (ICase fc opts y ty xs)
        = do tag 4; toBuf fc; toBuf opts; toBuf y; toBuf ty; toBuf xs
    toBuf (ILocal fc xs sc)
        = do tag 5; toBuf fc; toBuf xs; toBuf sc
    toBuf (ICaseLocal fc _ _ _ sc)
        = toBuf sc
    toBuf (IUpdate fc fs rec)
        = do tag 6; toBuf fc; toBuf fs; toBuf rec
    toBuf (IApp fc fn arg)
        = do tag 7; toBuf fc; toBuf fn; toBuf arg
    toBuf (INamedApp fc fn y arg)
        = do tag 8; toBuf fc; toBuf fn; toBuf y; toBuf arg
    toBuf (IWithApp fc fn arg)
        = do tag 9; toBuf fc; toBuf fn; toBuf arg
    toBuf (ISearch fc)
        = do tag 10; toBuf fc
    toBuf (IAlternative fc y xs)
        = do tag 11; toBuf fc; toBuf y; toBuf xs
    toBuf (IRewrite fc x y)
        = do tag 12; toBuf fc; toBuf x; toBuf y
    toBuf (ICoerced fc y)
        = do tag 13; toBuf fc; toBuf y

    toBuf (IBindHere fc m y)
        = do tag 14; toBuf fc; toBuf m; toBuf y
    toBuf (IBindVar fc y)
        = do tag 15; toBuf fc; toBuf y
    toBuf (IAs fc nameFC s y pattern)
        = do tag 16; toBuf fc; toBuf nameFC; toBuf s; toBuf y;
             toBuf pattern
    toBuf (IMustUnify fc r pattern)
        -- Elaboration makes the other reasons; a term is written as desugared
        = do tag 17; toBuf fc; toBuf pattern

    toBuf (IDelayed fc r y)
        = do tag 18; toBuf fc; toBuf r; toBuf y
    toBuf (IDelay fc t)
        = do tag 19; toBuf fc; toBuf t
    toBuf (IForce fc t)
        = do tag 20; toBuf fc; toBuf t

    toBuf (IQuote fc t)
        = do tag 21; toBuf fc; toBuf t
    toBuf (IQuoteName fc t)
        = do tag 22; toBuf fc; toBuf t
    toBuf (IQuoteDecl fc t)
        = do tag 23; toBuf fc; toBuf t
    toBuf (IUnquote fc t)
        = do tag 24; toBuf fc; toBuf t
    toBuf (IRunElab fc t)
        = do tag 25; toBuf fc; toBuf t

    toBuf (IPrimVal fc y)
        = do tag 26; toBuf fc; toBuf y
    toBuf (IType fc)
        = do tag 27; toBuf fc
    toBuf (IHole fc y)
        = do tag 28; toBuf fc; toBuf y
    toBuf (IUnifyLog fc lvl x) = toBuf x

    toBuf (Implicit fc i)
        = do tag 29; toBuf fc; toBuf i
    toBuf (IWithUnambigNames fc ns rhs)
        = do tag 30; toBuf fc; toBuf ns; toBuf rhs
    toBuf (IAutoApp fc fn arg)
        = do tag 31; toBuf fc; toBuf fn; toBuf arg
    toBuf (ITypeOrValue fc ovl)
        = do tag 32; toBuf fc; toBuf ovl

    fromBuf
        = case !getTag of
               0 => [| IVar fromBuf fromBuf |]
               1 => [| IPi fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf |]
               2 => [| ILam fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf |]
               3 => [| ILet fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf |]
               4 => [| ICase fromBuf fromBuf fromBuf fromBuf fromBuf |]
               5 => [| ILocal fromBuf fromBuf fromBuf |]
               6 => [| IUpdate fromBuf fromBuf fromBuf |]
               7 => [| IApp fromBuf fromBuf fromBuf |]
               8 => [| INamedApp fromBuf fromBuf fromBuf fromBuf |]
               9 => [| IWithApp fromBuf fromBuf fromBuf |]
               10 => ISearch <$> fromBuf
               11 => [| IAlternative fromBuf fromBuf fromBuf |]
               12 => [| IRewrite fromBuf fromBuf fromBuf |]
               13 => [| ICoerced fromBuf fromBuf |]
               14 => [| IBindHere fromBuf fromBuf fromBuf |]
               15 => [| IBindVar fromBuf fromBuf |]
               16 => [| IAs fromBuf fromBuf fromBuf fromBuf fromBuf |]
               17 => [| (\fc => IMustUnify fc UserDotted) fromBuf fromBuf |]
               18 => [| IDelayed fromBuf fromBuf fromBuf |]
               19 => [| IDelay fromBuf fromBuf |]
               20 => [| IForce fromBuf fromBuf |]
               21 => [| IQuote fromBuf fromBuf |]
               22 => [| IQuoteName fromBuf fromBuf |]
               23 => [| IQuoteDecl fromBuf fromBuf |]
               24 => [| IUnquote fromBuf fromBuf |]
               25 => [| IRunElab fromBuf fromBuf |]
               26 => [| IPrimVal fromBuf fromBuf |]
               27 => IType <$> fromBuf
               28 => [| IHole fromBuf fromBuf |]
               29 => [| Implicit fromBuf fromBuf |]
               30 => [| IWithUnambigNames fromBuf fromBuf fromBuf |]
               31 => [| IAutoApp fromBuf fromBuf fromBuf |]
               32 => [| ITypeOrValue fromBuf fromBuf |]
               _ => corrupt "RawImp"

  export
  TTC IFieldUpdate where
    toBuf (ISetField p val)
        = do tag 0; toBuf p; toBuf val
    toBuf (ISetFieldApp p val)
        = do tag 1; toBuf p; toBuf val

    fromBuf
        = case !getTag of
               0 => [| ISetField fromBuf fromBuf |]
               1 => [| ISetFieldApp fromBuf fromBuf |]
               _ => corrupt "IFieldUpdate"

  export
  TTC BindMode where
    toBuf (PI r) = do tag 0; toBuf r
    toBuf PATTERN = tag 1
    toBuf NONE = tag 2
    toBuf COVERAGE = tag 3

    fromBuf
        = case !getTag of
               0 => PI <$> fromBuf
               1 => pure PATTERN
               2 => pure NONE
               3 => pure COVERAGE
               _ => corrupt "BindMode"

  export
  TTC AltType where
    toBuf FirstSuccess = tag 0
    toBuf Unique = tag 1
    toBuf (UniqueDefault x) = do tag 2; toBuf x

    fromBuf
        = case !getTag of
               0 => pure FirstSuccess
               1 => pure Unique
               2 => UniqueDefault <$> fromBuf
               _ => corrupt "AltType"

  export
  TTC Overlaid where
    toBuf (PairOf l r) = do tag 0; toBuf l; toBuf r
    toBuf UnitOf = tag 1
    toBuf (DPairOf opFC nameFC n r)
        = do tag 2; toBuf opFC; toBuf nameFC; toBuf n; toBuf r

    fromBuf
        = case !getTag of
               0 => [| PairOf fromBuf fromBuf |]
               1 => pure UnitOf
               2 => [| DPairOf fromBuf fromBuf fromBuf fromBuf |]
               _ => corrupt "Overlaid"

  export
  TTC ImpClause where
    toBuf (PatClause fc lhs rhs)
        = do tag 0; toBuf fc; toBuf lhs; toBuf rhs
    toBuf (ImpossibleClause fc lhs)
        = do tag 1; toBuf fc; toBuf lhs
    toBuf (WithClause fc lhs rig wval prf flags cs)
        = do tag 2
             toBuf fc
             toBuf lhs
             toBuf rig
             toBuf wval
             toBuf prf
             toBuf cs

    fromBuf
        = case !getTag of
               0 => [| PatClause fromBuf fromBuf fromBuf |]
               1 => [| ImpossibleClause fromBuf fromBuf |]
               2 => [| (\fc, lhs, rig, wval, prf, cs => WithClause fc lhs rig wval prf [] cs)
                       fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf |]
               _ => corrupt "ImpClause"

  export
  TTC DataOpt where
    toBuf (SearchBy ns)
        = do tag 0; toBuf ns
    toBuf NoHints = tag 1
    toBuf UniqueSearch = tag 2
    toBuf External = tag 3
    toBuf NoNewtype = tag 4

    fromBuf
        = case !getTag of
               0 => SearchBy <$> fromBuf
               1 => pure NoHints
               2 => pure UniqueSearch
               3 => pure External
               4 => pure NoNewtype
               _ => corrupt "DataOpt"

  -- Written as Core.TTC writes every payload with metadata.
  export
  TTC a => TTC (WithNameOpts a) where
    toBuf (MkWithNameOpts n opts x) = do metaField n; lastMetaField opts; toBuf x
    fromBuf
      = do n <- readMetaField
           opts <- readLastMetaField
           x <- fromBuf
           pure (MkWithNameOpts n opts x)

  export
  TTC ImpData where
    toBuf (MkImpData fc n tycon opts cons)
        = do tag 0; toBuf fc; toBuf n; toBuf tycon; toBuf opts
             toBuf cons
    toBuf (MkImpLater fc n tycon)
        = do tag 1; toBuf fc; toBuf n; toBuf tycon

    fromBuf
        = case !getTag of
               0 => [| MkImpData fromBuf fromBuf fromBuf fromBuf fromBuf |]
               1 => [| MkImpLater fromBuf fromBuf fromBuf |]
               _ => corrupt "ImpData"

  export
  TTC (ImpRecordData Name) where
    toBuf (MkImpRecord header body)
        = do toBuf header; toBuf body;

    fromBuf = [| MkImpRecord fromBuf fromBuf |]

  export
  TTC FnOpt where
    toBuf Inline = tag 0
    toBuf (Hint t) = do tag 1; toBuf t
    toBuf (GlobalHint t) = do tag 2; toBuf t
    toBuf ExternFn = tag 3
    toBuf (ForeignFn cs) = do tag 4; toBuf cs
    toBuf Invertible = tag 5
    toBuf (Totality Total) = tag 6
    toBuf (Totality CoveringOnly) = tag 7
    toBuf (Totality PartialOK) = tag 8
    toBuf Macro = tag 9
    toBuf (SpecArgs ns) = do tag 10; toBuf ns
    toBuf TCInline = tag 11
    toBuf NoInline = tag 12
    toBuf Unsafe = tag 13
    toBuf Deprecate = tag 14

    fromBuf
        = case !getTag of
               0 => pure Inline
               1 => Hint <$> fromBuf
               2 => GlobalHint <$> fromBuf
               3 => pure ExternFn
               4 => ForeignFn <$> fromBuf
               5 => pure Invertible
               6 => pure (Totality Total)
               7 => pure (Totality CoveringOnly)
               8 => pure (Totality PartialOK)
               9 => pure Macro
               10 => SpecArgs <$> fromBuf
               11 => pure TCInline
               12 => pure NoInline
               13 => pure Unsafe
               14 => pure Deprecate
               _ => corrupt "FnOpt"

  export
  TTC (IClaimData Name) where
    toBuf (MkIClaimData rig vis opts type)
        = do toBuf rig; toBuf vis; toBuf opts; toBuf type
    fromBuf = [| MkIClaimData fromBuf fromBuf fromBuf fromBuf |]

  export
  TTC ImpDecl where
    toBuf (IClaim claim)
        = do tag 0; toBuf claim
    toBuf (IData fc vis mbtot d)
        = do tag 1; toBuf fc; toBuf vis; toBuf mbtot; toBuf d
    toBuf (IDef fc n xs)
        = do tag 2; toBuf fc; toBuf n; toBuf xs
    toBuf (IParameters fc vis d)
        = do tag 3; toBuf fc; toBuf vis; toBuf d
    toBuf (IRecord fc ns vis mbtot r)
        = do tag 4; toBuf fc; toBuf ns; toBuf vis; toBuf mbtot; toBuf r
    toBuf (INamespace fc xs ds)
        = do tag 5; toBuf fc; toBuf xs; toBuf ds
    toBuf (ITransform fc n lhs rhs)
        = do tag 6; toBuf fc; toBuf n; toBuf lhs; toBuf rhs
    toBuf (IPragma fc ns p)
        = do tag 10; toBuf fc; toBuf ns; toBuf p
    toBuf (ILog n)
        = do tag 8; toBuf n
    toBuf (IBuiltin fc type name)
        = do tag 9; toBuf fc; toBuf type; toBuf name
    toBuf (IFail fc msg ds)
        = do tag 7; toBuf fc; toBuf msg; toBuf ds

    fromBuf
        = case !getTag of
               0 => IClaim <$> fromBuf
               1 => [| IData fromBuf fromBuf fromBuf fromBuf |]
               2 => [| IDef fromBuf fromBuf fromBuf |]
               3 => [| IParameters fromBuf fromBuf fromBuf |]
               4 => [| IRecord fromBuf fromBuf fromBuf fromBuf fromBuf |]
               5 => [| INamespace fromBuf fromBuf fromBuf |]
               6 => [| ITransform fromBuf fromBuf fromBuf fromBuf |]
               7 => [| IFail fromBuf fromBuf fromBuf |]
               8 => ILog <$> fromBuf
               9 => [| IBuiltin fromBuf fromBuf fromBuf |]
               10 => [| IPragma fromBuf fromBuf fromBuf |]
               _ => corrupt "ImpDecl"

  -- What a pragma does is data, so a pragma a definition holds (one in a
  -- local block of an interface's default method) is written with it.
  export
  TTC Pragma where
    toBuf (InterfacePragma vis cons n params dets con body)
        = do tag 0; toBuf vis; toBuf cons; toBuf n; toBuf params
             toBuf dets; toBuf con; toBuf body
    toBuf (ImplementationPragma vis opts pass impls cons n ps named impName nusing body)
        = do tag 1; toBuf vis; toBuf opts; toBuf pass; toBuf impls
             toBuf cons; toBuf n; toBuf ps; toBuf named; toBuf impName
             toBuf nusing; toBuf body
    toBuf (HideNamePragma n) = do tag 2; toBuf n
    toBuf (HideFixityPragma fx n) = do tag 3; toBuf fx; toBuf n
    toBuf (UnhidePragma n) = do tag 4; toBuf n
    toBuf (LazyPragma b) = do tag 5; toBuf b
    toBuf (UnboundImplicitsPragma b) = do tag 6; toBuf b
    toBuf (PrefixRecordProjectionsPragma b) = do tag 7; toBuf b
    toBuf (NFMetavarThresholdPragma k) = do tag 8; toBuf k
    toBuf (PairNamesPragma ty f s) = do tag 9; toBuf ty; toBuf f; toBuf s
    toBuf (RewriteNamePragma eq rw) = do tag 10; toBuf eq; toBuf rw
    toBuf (PrimIntegerPragma n) = do tag 11; toBuf n
    toBuf (PrimStringPragma n) = do tag 12; toBuf n
    toBuf (PrimCharPragma n) = do tag 13; toBuf n
    toBuf (PrimDoublePragma n) = do tag 14; toBuf n
    toBuf (PrimTTImpPragma n) = do tag 15; toBuf n
    toBuf (PrimNamePragma n) = do tag 16; toBuf n
    toBuf (PrimDeclsPragma n) = do tag 17; toBuf n
    toBuf (OverloadablePragma n) = do tag 20; toBuf n
    toBuf (ExtensionPragma e) = do tag 21; toBuf e
    toBuf (DefaultTotalityPragma tot) = do tag 22; toBuf tot

    fromBuf
        = case !getTag of
               0 => [| InterfacePragma fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf |]
               1 => [| ImplementationPragma fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf |]
               2 => HideNamePragma <$> fromBuf
               3 => [| HideFixityPragma fromBuf fromBuf |]
               4 => UnhidePragma <$> fromBuf
               5 => LazyPragma <$> fromBuf
               6 => UnboundImplicitsPragma <$> fromBuf
               7 => PrefixRecordProjectionsPragma <$> fromBuf
               8 => NFMetavarThresholdPragma <$> fromBuf
               9 => [| PairNamesPragma fromBuf fromBuf fromBuf |]
               10 => [| RewriteNamePragma fromBuf fromBuf |]
               11 => PrimIntegerPragma <$> fromBuf
               12 => PrimStringPragma <$> fromBuf
               13 => PrimCharPragma <$> fromBuf
               14 => PrimDoublePragma <$> fromBuf
               15 => PrimTTImpPragma <$> fromBuf
               16 => PrimNamePragma <$> fromBuf
               17 => PrimDeclsPragma <$> fromBuf
               20 => OverloadablePragma <$> fromBuf
               21 => ExtensionPragma <$> fromBuf
               22 => DefaultTotalityPragma <$> fromBuf
               _ => corrupt "Pragma"

  export
  TTC Pass where
    toBuf Single = tag 0
    toBuf AsType = tag 1
    toBuf AsDef = tag 2

    fromBuf
        = case !getTag of
               0 => pure Single
               1 => pure AsType
               2 => pure AsDef
               _ => corrupt "Pass"
