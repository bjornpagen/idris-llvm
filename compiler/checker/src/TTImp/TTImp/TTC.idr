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
    fromBuf = getEnum "BuiltinType" [BuiltinNatural, NaturalToInteger, IntegerToNatural]

mutual
  export
  TTC RawImp where
    toBuf (IVar fc n) = do tag 0; toBuf fc; toBuf n
    toBuf (IPi fc r p n argTy retTy) = tag 1 +> fc +> r +> p +> n +> argTy +> retTy
    toBuf (ILam fc r p n argTy scope) = tag 2 +> fc +> r +> p +> n +> argTy +> scope
    toBuf (ILet fc lhsFC r n nTy nVal scope) = tag 3 +> fc +> lhsFC +> r +> n +> nTy +> nVal +> scope
    toBuf (ICase fc opts y ty xs) = tag 4 +> fc +> opts +> y +> ty +> xs
    toBuf (ILocal fc xs sc) = tag 5 +> fc +> xs +> sc
    toBuf (ICaseLocal fc _ _ _ sc)
        = toBuf sc
    toBuf (IUpdate fc fs rec) = tag 6 +> fc +> fs +> rec
    toBuf (IApp fc fn arg) = tag 7 +> fc +> fn +> arg
    toBuf (INamedApp fc fn y arg) = tag 8 +> fc +> fn +> y +> arg
    toBuf (IWithApp fc fn arg) = tag 9 +> fc +> fn +> arg
    toBuf (ISearch fc) = tag 10 +> fc
    toBuf (IAlternative fc y xs) = tag 11 +> fc +> y +> xs
    toBuf (IRewrite fc x y) = tag 12 +> fc +> x +> y
    toBuf (ICoerced fc y) = tag 13 +> fc +> y

    toBuf (IBindHere fc m y) = tag 14 +> fc +> m +> y
    toBuf (IBindVar fc y) = tag 15 +> fc +> y
    toBuf (IAs fc nameFC s y pattern) = tag 16 +> fc +> nameFC +> s +> y +> pattern
    -- Elaboration makes the other reasons; a term is written as desugared
    toBuf (IMustUnify fc r pattern) = tag 17 +> fc +> pattern

    toBuf (IDelayed fc r y) = tag 18 +> fc +> r +> y
    toBuf (IDelay fc t) = tag 19 +> fc +> t
    toBuf (IForce fc t) = tag 20 +> fc +> t

    toBuf (IQuote fc t) = tag 21 +> fc +> t
    toBuf (IQuoteName fc t) = tag 22 +> fc +> t
    toBuf (IQuoteDecl fc t) = tag 23 +> fc +> t
    toBuf (IUnquote fc t) = tag 24 +> fc +> t
    toBuf (IRunElab fc t) = tag 25 +> fc +> t

    toBuf (IPrimVal fc y) = tag 26 +> fc +> y
    toBuf (IType fc) = tag 27 +> fc
    toBuf (IHole fc y) = tag 28 +> fc +> y
    toBuf (IUnifyLog fc lvl x) = toBuf x

    toBuf (Implicit fc i) = tag 29 +> fc +> i
    toBuf (IWithUnambigNames fc ns rhs) = tag 30 +> fc +> ns +> rhs
    toBuf (IAutoApp fc fn arg) = tag 31 +> fc +> fn +> arg
    toBuf (ITypeOrValue fc ovl) = tag 32 +> fc +> ovl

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
    toBuf (ISetField p val) = tag 0 +> p +> val
    toBuf (ISetFieldApp p val) = tag 1 +> p +> val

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
    toBuf (DPairOf opFC nameFC n r) = tag 2 +> opFC +> nameFC +> n +> r

    fromBuf
        = case !getTag of
               0 => [| PairOf fromBuf fromBuf |]
               1 => pure UnitOf
               2 => [| DPairOf fromBuf fromBuf fromBuf fromBuf |]
               _ => corrupt "Overlaid"

  export
  TTC ImpClause where
    toBuf (PatClause fc lhs rhs) = tag 0 +> fc +> lhs +> rhs
    toBuf (ImpossibleClause fc lhs) = tag 1 +> fc +> lhs
    toBuf (WithClause fc lhs rig wval prf flags cs) = tag 2 +> fc +> lhs +> rig +> wval +> prf +> cs

    fromBuf
        = case !getTag of
               0 => [| PatClause fromBuf fromBuf fromBuf |]
               1 => [| ImpossibleClause fromBuf fromBuf |]
               2 => [| (\fc, lhs, rig, wval, prf, cs => WithClause fc lhs rig wval prf [] cs)
                       fromBuf fromBuf fromBuf fromBuf fromBuf fromBuf |]
               _ => corrupt "ImpClause"

  export
  TTC DataOpt where
    toBuf (SearchBy ns) = tag 0 +> ns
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
    toBuf (MkWithNameOpts n opts x) = toBuf n +> opts +> x
    fromBuf = [| MkWithNameOpts fromBuf fromBuf fromBuf |]

  export
  TTC ImpData where
    toBuf (MkImpData fc n tycon opts cons) = tag 0 +> fc +> n +> tycon +> opts +> cons
    toBuf (MkImpLater fc n tycon) = tag 1 +> fc +> n +> tycon

    fromBuf
        = case !getTag of
               0 => [| MkImpData fromBuf fromBuf fromBuf fromBuf fromBuf |]
               1 => [| MkImpLater fromBuf fromBuf fromBuf |]
               _ => corrupt "ImpData"

  export
  TTC (ImpRecordData Name) where
    toBuf (MkImpRecord header body) = toBuf header +> body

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
    toBuf (MkIClaimData rig vis opts type) = toBuf rig +> vis +> opts +> type
    fromBuf = [| MkIClaimData fromBuf fromBuf fromBuf fromBuf |]

  export
  TTC ImpDecl where
    toBuf (IClaim claim) = tag 0 +> claim
    toBuf (IData fc vis mbtot d) = tag 1 +> fc +> vis +> mbtot +> d
    toBuf (IDef fc n xs) = tag 2 +> fc +> n +> xs
    toBuf (IParameters fc vis d) = tag 3 +> fc +> vis +> d
    toBuf (IRecord fc ns vis mbtot r) = tag 4 +> fc +> ns +> vis +> mbtot +> r
    toBuf (INamespace fc xs ds) = tag 5 +> fc +> xs +> ds
    toBuf (ITransform fc n lhs rhs) = tag 6 +> fc +> n +> lhs +> rhs
    toBuf (IPragma fc ns p) = tag 10 +> fc +> ns +> p
    toBuf (ILog n) = tag 8 +> n
    toBuf (IBuiltin fc type name) = tag 9 +> fc +> type +> name
    toBuf (IFail fc msg ds) = tag 7 +> fc +> msg +> ds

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

  passTable : List Pass
  passTable = [Single, AsType, AsDef]

  export
  TTC Pass where
    toBuf = putEnum "Pass" passTable
    fromBuf = getEnum "Pass" passTable
