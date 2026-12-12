-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A library boundary is a graph of closed, first-order types. Keep the
||| names and the elaborated roots together until executable specialization.
module Front.Contract

import Algebra
import Array
import Linear.Bytes
import UOp.Contract
import UOp.Wire
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Namespace
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Front.Lower.State
import Front.Lower.Unify
import Front.Prims.Types
import Libraries.Data.NameMap
import Libraries.Data.WithDefault

%hide Array.Core.Shape

%default covering

data Shape = Scalar WireTag | Sequence Shape
           | Optional Shape | Named Name

record Field where
  constructor MkField
  label : String
  loc : FC
  shape : Shape

record Variant where
  constructor MkVariant
  label : String
  loc : FC
  fields : List Field

record Definition where
  constructor MkDefinition
  name : Name
  loc : FC
  variants : List1 Variant

data Return = Value Shape | Fallible Shape Shape

export
record Operation where
  constructor MkOperation
  name : Name
  label : String
  loc : FC
  def : GlobalDef
  args : List Field
  result : Return

export
record Contract where
  constructor MkContract
  origin : ModuleIdent
  operations : List1 Operation
  types : List Definition

export
roots : Contract -> List1 (Name, GlobalDef)
roots contract = map (\op => (op.name, op.def)) contract.operations

unsupported : FC -> String -> String -> Core a
unsupported fc path why = throw (GenericMsg fc (path ++ ": " ++ why ++
  ". Expose a concrete operation with closed data and explicit codecs"))

lookupDef : {auto c : Ref Ctxt Defs} -> Name -> Core GlobalDef
lookupDef name = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact name defs.gamma
    | Nothing => unsupported EmptyFC (show name) "missing definition"
  pure gd

shapeOf : {auto c : Ref Ctxt Defs} -> FC -> String -> ClosedTerm -> Core Shape
shapeOf fc path tm = do
  ty <- normaliseHead tm
  let bad = unsupported fc path ("unsupported boundary type " ++ show ty)
  case unwindApp ty of
    (PrimVal _ (PrT pt), []) => case pt of
      WorldType => bad
      IntegerType => bad
      CharType => bad
      IntType => pure (Scalar WInt)
      Int8Type => pure (Scalar WInt8)
      Int16Type => pure (Scalar WInt16)
      Int32Type => pure (Scalar WInt32)
      Int64Type => pure (Scalar WInt64)
      Bits8Type => pure (Scalar WBits8)
      Bits16Type => pure (Scalar WBits16)
      Bits32Type => pure (Scalar WBits32)
      Bits64Type => pure (Scalar WBits64)
      DoubleType => pure (Scalar WDouble)
      StringType => pure (Scalar WString)
    (Ref _ (TyCon _) name, args) => case (show name, args) of
      ("Prelude.Basics.Bool", []) => pure (Scalar WBool)
      ("Builtin.Unit", []) => pure (Scalar WUnit)
      ("Data.Buffer.Buffer", []) => pure (Scalar WBytes)
      ("Prelude.Basics.List", [elem]) => Sequence <$> shapeOf fc (path ++ "[]") elem
      ("Prelude.Types.Maybe", [elem]) => Optional <$> shapeOf fc (path ++ "?") elem
      (_, []) => pure (Named name)
      _ => bad
    _ => bad

-- No imported value may discharge an implicit constraint or erased premise.
-- Substitution leaves an unknown in a dependent codomain, which cannot
-- describe a closed transport type.
signature : {auto c : Ref Ctxt Defs} ->
            FC -> String -> ClosedTerm -> Core (List Field, ClosedTerm)
signature loc path = go 0 []
  where
    go : Nat -> List Field -> ClosedTerm -> Core (List Field, ClosedTerm)
    go i fields raw = do
      ty <- normaliseHead raw
      case ty of
        Bind fc n (Pi _ rig Explicit dom) body => do
          let label = maybe ("arg" ++ show i) (\p => (snd p).text) (splitLeaf n)
              member = path ++ "." ++ label
          when (rig /= top) $ unsupported fc member "linear or erased argument"
          shape <- shapeOf fc member dom
          go (S i) (MkField label fc shape :: fields) (subst (Erased loc Placeholder) body)
        Bind fc _ (Pi {}) _ => unsupported fc path "implicit argument or unresolved generic"
        _ => pure (reverse fields, ty)

operation : {auto c : Ref Ctxt Defs} ->
            ModuleIdent -> (Name, FC) -> Core (Maybe Operation)
operation origin (raw, fc) = do
  let name = mbApplyNS (Just (miAsNamespace origin)) raw
  NS ns (UN (Basic id)) <- pure name
    | _ => unsupported fc (show name) "unsupported operation name"
  if ns /= miAsNamespace origin then pure Nothing else do
    gd <- lookupDef name
    case gd.definition of
      PMDef {} => do
        if collapseDefault gd.visibility == Private || isErased gd.multiplicity then pure Nothing else do
          let path = show name
          (args, ty) <- signature gd.location path gd.type
          result <- case unwindApp ty of
            (Ref _ (TyCon _) n, [l, r]) =>
              if show n == "Prelude.Types.Either"
                then [| Fallible (shapeOf gd.location (path ++ ".failure") l)
                                (shapeOf gd.location (path ++ ".result") r) |]
                else unsupported gd.location path "unregistered result family"
            _ => Value <$> shapeOf gd.location (path ++ ".result") ty
          pure (Just (MkOperation name id.text fc gd args result))
      _ => pure Nothing

references : Shape -> List Name
references (Named n) = [n]
references (Sequence a) = references a
references (Optional a) = references a
references _ = []

uses : Operation -> List Name
uses op = concatMap (references . (.shape)) op.args ++ case op.result of
  Value a => references a
  Fallible e a => references e ++ references a

definition : {auto c : Ref Ctxt Defs} -> Name -> Core Definition
definition n = do
  gd <- lookupDef n
  let path = show n
  when (collapseDefault gd.visibility /= Public) $
    unsupported gd.location path "opaque data requires a checked boundary constructor"
  TCon 0 _ _ _ _ (Just (first :: more)) _ <- pure gd.definition
    | _ => unsupported gd.location path "expected a closed nonempty data type"
  ctor <- variant first
  rest <- traverse variant more
  pure (MkDefinition n gd.location (ctor ::: rest))
  where
    variant : Name -> Core Variant
    variant raw = do
      full <- toFullNames raw
      gd <- lookupDef full
      Just (_, label) <- pure (splitLeaf full)
        | Nothing => unsupported gd.location (show n) "unnamed constructor"
      (fields, _) <- signature gd.location (show full) gd.type
      pure (MkVariant label.text gd.location fields)

-- Recursive types are references, so each distinct declaration is visited once.
definitions : {auto c : Ref Ctxt Defs} ->
              NameMap Definition -> List Name -> Core (List Definition)
definitions seen [] = pure (values seen)
definitions seen (n :: ns) = case lookup n seen of
  Just _ => definitions seen ns
  Nothing => do
    d <- definition n
    let deps = concatMap (\v => concatMap (references . (.shape)) v.fields) (forget d.variants)
    definitions (insert n d seen) (deps ++ ns)

export
describe : {auto c : Ref Ctxt Defs} -> ModuleIdent -> List (Name, FC) -> Core Contract
describe origin names = do
  ops <- traverse (operation origin) (sortBy (\a,b => contentOrder (fst a) (fst b)) names)
  (first :: rest) <- pure (catMaybes ops)
    | [] => unsupported EmptyFC (show origin) "no exported operations"
  let operations = first ::: rest
  types <- definitions empty (concatMap uses (forget operations))
  pure (MkContract origin operations (sortBy (\a,b => compare (show a.name) (show b.name)) types))

%default total

textBytes : String -> List Bits8
textBytes value =
  let source = Linear.Bytes.utf8Bytes value in
    encodeNat source.len ++ toList source.bytes

shapeBytes : Shape -> List Bits8
shapeBytes (Scalar t) = [wireTag t]
shapeBytes (Named n) = wireTag WNamed :: textBytes (show n)
shapeBytes (Sequence a) = wireTag WList :: shapeBytes a
shapeBytes (Optional a) = wireTag WMaybe :: shapeBytes a

-- Only the editor sees coordinates. A span from an imported source would
-- point into a different buffer, so the location is absent in that case.
spanBytes : ModuleIdent -> FC -> List Bits8
spanBytes here (MkFC (PhysicalIdrSrc origin) (l,c) (el,ec)) =
  if here == origin then 1 :: concatMap (encodeNat . cast) [l,c,el,ec] else [0]
spanBytes _ _ = [0]

export
diagnostic : ModuleIdent -> FC -> String -> List Bits8
diagnostic here fc msg = contractMagic ++ [2] ++ textBytes msg ++ spanBytes here fc

public export
data ProductInfo = Release | Editor (List String)

export
renderContract : ProductInfo -> Contract -> List Bits8
renderContract product contract =
  header ++ textBytes (show contract.origin) ++
  encodeList operationBytes (zip [0 .. length ops] ops) ++
  encodeList typeBytes contract.types ++ dependencies
  where
    header : List Bits8
    header = case product of
      Release => releaseHeader
      Editor _ => contractMagic ++ [1]

    dependencies : List Bits8
    dependencies = case product of
      Release => []
      Editor files => encodeList textBytes files

    ops : List Operation
    ops = forget contract.operations

    named : String -> FC -> List Bits8
    named label fc = textBytes label ++ case product of
      Release => []
      Editor _ => spanBytes contract.origin fc

    fieldBytes : Field -> List Bits8
    fieldBytes f = named f.label f.loc ++ shapeBytes f.shape

    ctorBytes : Variant -> List Bits8
    ctorBytes v = named v.label v.loc ++ encodeList fieldBytes v.fields

    typeBytes : Definition -> List Bits8
    typeBytes d = named (show d.name) d.loc ++ encodeList ctorBytes (forget d.variants)

    operationBytes : (Nat, Operation) -> List Bits8
    operationBytes (id, op) =
      named op.label op.loc ++ encodeNat id ++ encodeList fieldBytes op.args ++
      (case op.result of
        Value a => shapeBytes a ++ [0]
        Fallible e a => shapeBytes a ++ [1] ++ shapeBytes e)
