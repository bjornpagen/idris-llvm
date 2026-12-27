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
import Data.SortedSet as SS
import Decidable.Equality
import Front.Lower.State
import Front.Lower.Unify
import Front.Prims.Types
import Idris.Snapshot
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
record Operation (0 world : CheckedWorld) where
  constructor MkOperation
  label : String
  loc : FC
  def : GlobalDef
  owner : Declaration world def
  0 localRoot : (producerModule owner == worldRoot world) = True
  args : List Field
  result : Return

export
record Contract (0 world : CheckedWorld) where
  constructor MkContract
  origin : ModuleIdent
  0 isRoot : origin = worldRoot world
  operations : List1 (Operation world)
  types : List Definition

public export
opDef : {0 w : CheckedWorld} -> Operation w -> GlobalDef
opDef o = o.def

mkRootDecl : {0 w : CheckedWorld} -> (o : Operation w) -> (x : Operation w ** Declaration w (opDef x))
mkRootDecl o = (o ** o.owner)

export
rootDecls : {0 w : CheckedWorld} -> Contract w -> List1 (o : Operation w ** Declaration w (opDef o))
rootDecls contract = map mkRootDecl contract.operations

unsupported : FC -> String -> String -> Core a
unsupported fc path why = throw (GenericMsg fc (path ++ ": " ++ why ++
  ". Expose a concrete operation with closed data and explicit codecs"))

lookupDef : {auto c : Ref Ctxt Defs} -> (world : CheckedWorld) -> Name -> Core (gd : GlobalDef ** Declaration world gd)
lookupDef world name = do
  Just decl <- resolveDeclaration world name
    | Nothing => unsupported EmptyFC (show name) "missing declaration in checked world"
  pure decl

checkDistinctLabels : FC -> String -> String -> List String -> Core ()
checkDistinctLabels fc scope kind = go SS.empty
  where
    go : SortedSet String -> List String -> Core ()
    go _ [] = pure ()
    go seen (l :: ls) =
      if SS.contains l seen
        then unsupported fc scope ("duplicate " ++ kind ++ " label `" ++ l ++ "`")
        else go (SS.insert l seen) ls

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
    (Ref _ (TyCon _) name, args) => case (classifyTyConName name, args) of
      (Just STBool, []) => pure (Scalar WBool)
      (Just STUnit, []) => pure (Scalar WUnit)
      (Just STBuffer, []) => pure (Scalar WBytes)
      (Nothing, [elem]) => case splitLeaf name of
        Just ([ns2, ns1], leaf) =>
          if ns1.text == "Prelude" && ns2.text == "Basics" && leaf.text == "List"
            then Sequence <$> shapeOf fc (path ++ "[]") elem
            else if ns1.text == "Prelude" && ns2.text == "Types" && leaf.text == "Maybe"
              then Optional <$> shapeOf fc (path ++ "?") elem
              else bad
        _ => bad
      (Nothing, []) => pure (Named name)
      _ => bad
    _ => bad

-- No imported value may discharge an implicit constraint or erased premise.
-- Substitution leaves an unknown in a dependent codomain, which cannot
-- describe a closed transport type.
signature : {auto c : Ref Ctxt Defs} ->
            FC -> String -> ClosedTerm -> Core (List Field, ClosedTerm)
signature loc path raw = do
  (fields, ret) <- go 0 [] raw
  checkDistinctLabels loc path "parameter" (map (.label) fields)
  pure (fields, ret)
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

isEitherTy : Name -> Bool
isEitherTy n = case splitLeaf n of
  Just ([ns2, ns1], leaf) => ns1.text == "Prelude" && ns2.text == "Types" && leaf.text == "Either"
  _ => False

operation : {auto c : Ref Ctxt Defs} ->
            (world : CheckedWorld) -> (Name, FC) -> Core (Maybe (Operation world))
operation world (raw, fc) = do
  let origin = worldRoot world
      name = NS (miAsNamespace origin) raw
      path = show name
  UN (Basic id) <- pure raw
    | _ => unsupported fc path "unsupported operation name"
  (gd ** owner) <- lookupDef world name
  if collapseDefault gd.visibility == Private || isErased gd.multiplicity then pure Nothing else do
    Yes localRoot <- pure (decEq (producerModule owner == worldRoot world) True)
      | No _ => unsupported gd.location path "exported operation does not belong to the root module"
    PMDef {} <- pure gd.definition
      | _ => unsupported gd.location path "an exported operation needs a body"
    (args, ty) <- signature gd.location path gd.type
    result <- case unwindApp ty of
      (Ref _ (TyCon _) n, [l, r]) =>
        if isEitherTy n
          then [| Fallible (shapeOf gd.location (path ++ ".failure") l)
                          (shapeOf gd.location (path ++ ".result") r) |]
          else unsupported gd.location path "unregistered result family"
      _ => Value <$> shapeOf gd.location (path ++ ".result") ty
    pure (Just (MkOperation id.text fc gd owner localRoot args result))

references : Shape -> List Name
references (Named n) = [n]
references (Sequence a) = references a
references (Optional a) = references a
references _ = []

uses : {0 w : CheckedWorld} -> Operation w -> List Name
uses op = concatMap (references . (.shape)) op.args ++ case op.result of
  Value a => references a
  Fallible e a => references e ++ references a

definition : {auto c : Ref Ctxt Defs} -> (world : CheckedWorld) -> Name -> Core Definition
definition world n = do
  (gd ** _) <- lookupDef world n
  let path = show n
  when (collapseDefault gd.visibility /= Public) $
    unsupported gd.location path "opaque data requires a checked boundary constructor"
  TCon 0 _ _ _ _ (Just (first :: more)) _ <- pure gd.definition
    | _ => unsupported gd.location path "expected a closed nonempty data type"
  ctor <- variant first
  rest <- traverse variant more
  let variants = ctor ::: rest
  checkDistinctLabels gd.location path "constructor" (map (.label) (forget variants))
  pure (MkDefinition n gd.location variants)
  where
    variant : Name -> Core Variant
    variant raw = do
      full <- toFullNames raw
      (gd ** _) <- lookupDef world full
      Just (_, label) <- pure (splitLeaf full)
        | Nothing => unsupported gd.location (show n) "unnamed constructor"
      (fields, _) <- signature gd.location (show full) gd.type
      pure (MkVariant label.text gd.location fields)

-- Recursive types are references, so each distinct declaration is visited once.
definitions : {auto c : Ref Ctxt Defs} -> (world : CheckedWorld) ->
              NameMap Definition -> List Name -> Core (List Definition)
definitions _ seen [] = pure (values seen)
definitions world seen (n :: ns) = case lookup n seen of
  Just _ => definitions world seen ns
  Nothing => do
    d <- definition world n
    let deps = concatMap (\v => concatMap (references . (.shape)) v.fields) (forget d.variants)
    definitions world (insert n d seen) (deps ++ ns)

export
describe : {auto c : Ref Ctxt Defs} -> (world : CheckedWorld) -> List (Name, FC) -> Core (Contract world)
describe world names = do
  ops <- traverse (operation world) (sortBy (\a,b => contentOrder (fst a) (fst b)) names)
  (first :: rest) <- pure (catMaybes ops)
    | [] => unsupported EmptyFC (show (worldRoot world)) "no exported operations"
  let operations = first ::: rest
  checkDistinctLabels EmptyFC (show (worldRoot world)) "operation" (map (.label) (forget operations))
  types <- sortBy (\a,b => contentOrder a.name b.name) <$> definitions world empty (concatMap uses (forget operations))
  checkDistinctLabels EmptyFC (show (worldRoot world)) "type" (map (show . (.name)) types)
  pure (MkContract (worldRoot world) Refl operations types)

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
renderContract : {0 w : CheckedWorld} -> ProductInfo -> Contract w -> List Bits8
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

    ops : List (Operation w)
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

    operationBytes : (Nat, Operation w) -> List Bits8
    operationBytes (id, op) =
      named op.label op.loc ++ encodeNat id ++ encodeList fieldBytes op.args ++
      (case op.result of
        Value a => shapeBytes a ++ [0]
        Fallible e a => shapeBytes a ++ [1] ++ shapeBytes e)
