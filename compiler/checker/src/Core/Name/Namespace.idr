-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Name.Namespace

import public Core.Name.Ident

import Data.List
import Decidable.Equality
import Data.String
import Libraries.Data.String.Extra
import Libraries.Text.PrettyPrint.Prettyprinter
import Libraries.Utils.Path

%default total

-------------------------------------------------------------------------------------
-- TYPES
-------------------------------------------------------------------------------------

||| Nested namespaces are stored in reverse order.
||| i.e. `X.Y.Z.foo` will be represented as `NS [Z,Y,X] foo`
||| As a consequence we hide the representation behind an opaque type alias
||| and force users to manufacture and manipulate namespaces via the safe
||| functions we provide.
||| A namespace holds its depth (how many identifiers it has) and a precomputed
||| 64-bit structural hash of its identifiers, fixed where it is made by a
||| function of this module that knows them (the constructor is not exported).
||| Both fields are unboxed machine words so equality, parent/approximation
||| queries, and `NameMap` hashing reject mismatches in O(1) without walking
||| `List Ident` or touching arbitrary-precision arithmetic. Innermost first
||| stays: two namespaces of one program differ first in their innermost
||| identifiers, and the order namespaces compare in, so every map's, stays as
||| it was.
export
data Namespace : Type where
  MkNS : (depth : Int) -> (hash : Bits64) -> List Ident -> Namespace

-- Invertible 64-bit rolling hash over innermost-first `List Ident` (folded
-- outermost-to-innermost). Odd multiplier `nsHashMul` has exact inverse
-- `nsHashInv` mod 2^64, so both nesting (`mkNestedNamespace`) and peeling
-- (`allParents`, `parentsOf`) update the cached hash in O(1) with zero
-- intermediate allocations.
nsHashMul : Bits64
nsHashMul = 0xBF58476D1CE4E5B9

nsHashInv : Bits64
nsHashInv = 0x96DE1B173F119089

%inline
mixIdentId : Bits64 -> Bits64
mixIdentId x =
  let z = (x + 0x9E3779B97F4A7C15) * 0x94D049BB133111EB
  in prim__xor_Bits64 z (prim__shr_Bits64 z 31)

%inline
stepNsHash : Bits64 -> Bits64 -> Bits64
stepNsHash h x = prim__xor_Bits64 (h * nsHashMul) (mixIdentId x)

%inline
unstepNsHash : Bits64 -> Bits64 -> Bits64
unstepNsHash h x = prim__xor_Bits64 h (mixIdentId x) * nsHashInv

lenIdents : Int -> List Ident -> Int
lenIdents acc [] = acc
lenIdents acc (_ :: is) = lenIdents (acc + 1) is

hashIdents : List Ident -> Bits64
hashIdents [] = 0
hashIdents (i :: is) = stepNsHash (hashIdents is) (cast (identId i))

eqIdents : List Ident -> List Ident -> Bool
eqIdents [] [] = True
eqIdents (x :: xs) (y :: ys) = identId x == identId y && eqIdents xs ys
eqIdents _ _ = False

isPrefixIdents : List Ident -> List Ident -> Bool
isPrefixIdents [] _ = True
isPrefixIdents (_ :: _) [] = False
isPrefixIdents (x :: xs) (y :: ys) = identId x == identId y && isPrefixIdents xs ys

dropN : Int -> List Ident -> List Ident
dropN _ [] = []
dropN n (x :: xs) = if n <= 0 then x :: xs else dropN (n - 1) xs

||| This is used when evaluating things in the REPL
export
emptyNS : Namespace
emptyNS = MkNS 0 0 []

-- A namespace of identifiers whose count and hash nothing gave: computed once,
-- here. A checked file holds the identifiers alone, read through this: cached
-- depth and hash beside them would hold derived facts twice in the file.
measured : List Ident -> Namespace
measured [] = emptyNS
measured [a] = MkNS 1 (stepNsHash 0 (cast (identId a))) [a]
measured ids = MkNS (lenIdents 0 ids) (hashIdents ids) ids

||| How many identifiers a namespace has.
export %inline
nsDepth : Namespace -> Nat
nsDepth (MkNS d _ _) = cast d

||| Precomputed 64-bit hash of the namespace's identifiers.
export %inline
nsHash : Namespace -> Bits64
nsHash (MkNS _ h _) = h

%name Namespace ns

||| A Module Identifier is, similarly to a namespace, stored inside out.
export
data ModuleIdent : Type where
  MkMI : List Ident -> ModuleIdent

%name Namespace mi

||| Sometimes we need to convert a module identifier to the corresponding
||| namespace. It is still useful to have them as distinct types as it
||| clarifies the distinct roles of X.Y.Z as a module name vs. S.T.U as a
||| namespace in `import X.Y.Z as S.T.U`.
export
miAsNamespace : ModuleIdent -> Namespace
miAsNamespace (MkMI mi) = measured mi

||| Sometimes we need to convert a namespace to the corresponding
||| module identifier. It is still useful to have them as distinct types as
||| it clarifies the distinct roles of X.Y.Z as a module name vs. S.T.U as a
||| namespace in `import X.Y.Z as S.T.U`.
export
nsAsModuleIdent : Namespace -> ModuleIdent
nsAsModuleIdent (MkNS _ _ ns) = MkMI ns

-------------------------------------------------------------------------------------
-- SMART CONSTRUCTORS
-------------------------------------------------------------------------------------

||| The namespace of these parts, outermost first, as it is written:
||| `nsOf [a, b]` is `a.b`. A namespace spelled as text is made by the
||| session's table of identifiers (`Core.Context.internNamespace`).
export
nsOf : List Ident -> Namespace
nsOf [] = emptyNS
nsOf parts = go 0 0 [] parts
  where
    go : Int -> Bits64 -> List Ident -> List Ident -> Namespace
    go d h acc [] = MkNS d h acc
    go d h acc (i :: is) = go (d + 1) (stepNsHash h (cast (identId i))) (i :: acc) is

export
mkNestedNamespace : Maybe Namespace -> Ident -> Namespace
mkNestedNamespace Nothing n = MkNS 1 (stepNsHash 0 (cast (identId n))) [n]
mkNestedNamespace (Just (MkNS d h ns)) n = MkNS (d + 1) (stepNsHash h (cast (identId n))) (n :: ns)

-------------------------------------------------------------------------------------
-- MANIPULATING NAMESPACES
-------------------------------------------------------------------------------------

||| Extend an existing namespace with additional name parts to form a more local one.
||| e.g. `X.Y.Z <.> S.T.U` to get `X.Y.Z.S.T.U`.
export
(<.>) : (existing, local : Namespace) -> Namespace
existing <.> (MkNS _ _ []) = existing
(MkNS _ _ []) <.> local = local
(MkNS d h existing) <.> (MkNS d' _ local)
   -- The namespaces are stored in reverse order so the local should end up at
   -- the front of the existing one
   = MkNS (d' + d) (extendHash h local) (local ++ existing)
  where
    extendHash : Bits64 -> List Ident -> Bits64
    extendHash base [] = base
    extendHash base (i :: is) = stepNsHash (extendHash base is) (cast (identId i))

export
replace : (old : ModuleIdent) -> (new, ns : Namespace) -> Namespace
replace (MkMI old) (MkNS _ _ new) (MkNS _ _ ns) = measured (go ns) where

  go : List Ident -> List Ident
  go [] = []
  go (m :: ms)
        = if eqIdents old (m :: ms)
             then new
             else m :: go ms

||| Use at your own risks!
export
unsafeUnfoldNamespace : Namespace -> List Ident
unsafeUnfoldNamespace (MkNS _ _ ns) = ns

export
unsafeFoldNamespace : List Ident -> Namespace
unsafeFoldNamespace = measured

export
unsafeUnfoldModuleIdent : ModuleIdent -> List Ident
unsafeUnfoldModuleIdent (MkMI ns) = ns

export
unsafeFoldModuleIdent : List Ident -> ModuleIdent
unsafeFoldModuleIdent = MkMI

namespace ModuleIdent
  ||| A.B.C -> "A/B/C"
  export
  toPath : ModuleIdent -> String
  toPath = joinPath . reverse . map (.text) . unsafeUnfoldModuleIdent

  export
  parent : ModuleIdent -> Maybe ModuleIdent
  parent (MkMI (_::rest)) = Just $ MkMI rest
  parent _ = Nothing

-------------------------------------------------------------------------------------
-- HIERARCHICAL STRUCTURE
-------------------------------------------------------------------------------------

-- We don't use the prefix/suffix terminology as it is confusing: are we talking
-- about the namespaces or their representation? Instead our library is structured
-- around the parent/child relation induced by nested namespaces.

||| A namespace and each namespace it is nested in, the innermost first:
||| `Data.List.Elem`, then `Data.List`, then `Data`.
export
allParents : Namespace -> List Namespace
allParents (MkNS d h ns) = go d h ns
  where
    go : Int -> Bits64 -> List Ident -> List Namespace
    go _ _ [] = []
    go d h (i :: is) = MkNS d h (i :: is) :: go (d - 1) (unstepNsHash h (cast (identId i))) is

||| We can check whether a given namespace is a parent (aka englobing) namespace
||| of a candidate namespace.
export
isParentOf : (given, candidate : Namespace) -> Bool
isParentOf (MkNS lm hm ms) (MkNS ln hn ns)
  -- This is not a typo: namespaces are stored in reverse order so a namespace is
  -- a prefix of another if its reversed list of identifiers is a suffix of that
  -- other's list of identifiers: what is left of it once its extra identifiers
  -- are dropped, as many as its depth exceeds the given one's. (`isSuffixOf`
  -- would reverse both lists, on every call.)
  = if lm == 0 then True
    else if lm == ln then hm == hn && eqIdents ms ns
    else lm < ln && eqIdents (dropN (ln - lm) ns) ms

||| The outermost namespace a namespace is nested in, itself if it is
||| outermost; the empty namespace has none.
export
outermost : Namespace -> Maybe Namespace
outermost (MkNS _ _ ns) = (\i => MkNS 1 (stepNsHash 0 (cast (identId i))) [i]) <$> last' ns

||| Every namespace a namespace is nested in, itself first and the empty one
||| last: the namespaces of which it is a child (`isParentOf`), each its
||| identifiers past as many innermost ones as it is shallower.
export
parentsOf : Namespace -> List Namespace
parentsOf (MkNS d h ns) = go d h ns
  where
    go : Int -> Bits64 -> List Ident -> List Namespace
    go _ _ [] = [emptyNS]
    go d h (i :: is) = MkNS d h (i :: is) :: go (d - 1) (unstepNsHash h (cast (identId i))) is

||| When writing qualified names users often do not want to spell out the full
||| namespace, rightly considering that an unambiguous segment should be enough.
||| This function checks whether a candidate is an approximation of a given
||| namespace.
||| We expect `isApproximationOf List.Properties Data.List.Properties` to hold true
||| while `isApproximationOf Data.List Data.List.Properties` should not.
export
isApproximationOf : (given, candidate : Namespace) -> Bool
isApproximationOf (MkNS lm hm ms) (MkNS ln hn ns)
  -- This is not a typo: namespaces are stored in reverse order so a namespace matches
  -- the end of another if its representation as a list of identifiers is a prefix of
  -- the other's.
  = if lm == 0 then True
    else if lm == ln then hm == hn && eqIdents ms ns
    else lm < ln && isPrefixIdents ms ns

-------------------------------------------------------------------------------------
-- INSTANCES
-------------------------------------------------------------------------------------

export
Eq Namespace where
  -- Cached 64-bit hash rejects unequal namespaces in one unboxed comparison.
  (MkNS _ h ms) == (MkNS _ k ns) = h == k && eqIdents ms ns

export
Eq ModuleIdent where
  (MkMI ms) == (MkMI ns) = eqIdents ms ns

||| Two namespaces in an order of their identifiers, innermost first.
export
compareNamespacesBy : IdentOrder -> Namespace -> Namespace -> Ordering
compareNamespacesBy o (MkNS _ _ ms) (MkNS _ _ ns) = compareIdentListsBy o ms ns

export
Ord Namespace where
    compare x y = compareNamespacesBy ById x y

export
ContentOrder Namespace where
  contentOrder x y = compareNamespacesBy ByText x y

export
Ord ModuleIdent where
    compare (MkMI ms) (MkMI ns) = compare ms ns

||| Two namespaces are one exactly when their hashes, depths and identifiers are,
||| with the evidence (`DecEq Ident`).
export
DecEq Namespace where
  decEq (MkNS d h ms) (MkNS e k ns) = case decEq h k of
    No differ => No (\Refl => differ Refl)
    Yes Refl => case decEq d e of
      No differ => No (\Refl => differ Refl)
      Yes Refl => case decEq ms ns of
        Yes Refl => Yes Refl
        No differ => No (\Refl => differ Refl)

||| Two module identifiers are one exactly when their identifiers are, with
||| the evidence.
export
DecEq ModuleIdent where
  decEq (MkMI ms) (MkMI ns) = case decEq ms ns of
    Yes Refl => Yes Refl
    No differ => No (\Refl => differ Refl)

export
showSep : String -> List String -> String
showSep sep = Libraries.Data.String.Extra.join sep

export
showNSWithSep : String -> Namespace -> String
showNSWithSep sep (MkNS _ _ ns) = showSep sep (reverse (map (.text) ns))

export
Show Namespace where
  show = showNSWithSep "."

export
Show ModuleIdent where
  show = showNSWithSep "." . miAsNamespace

export
Pretty Void Namespace where
  pretty (MkNS _ _ ns) = concatWith (surround dot) (pretty <$> reverse ns)

export
Pretty Void ModuleIdent where
  pretty = pretty . miAsNamespace


-------------------------------------------------------------------------------------
-- CONSTANTS
-------------------------------------------------------------------------------------

export
mainNS : Namespace
mainNS = nsOf [known KMain]

export
builtinNS : Namespace
builtinNS = nsOf [known KBuiltin]

export
preludeNS : Namespace
preludeNS = nsOf [known KPrelude]

export
typesNS : Namespace
typesNS = nsOf [known KPrelude, known KTypes]

export
basicsNS : Namespace
basicsNS = nsOf [known KPrelude, known KBasics]

export
primIONS : Namespace
primIONS = nsOf [known KPrimIO]

export
reflectionTTNS : Namespace
reflectionTTNS = nsOf [known KLanguage, known KReflection, known KTT]

export
reflectionTTImpNS : Namespace
reflectionTTImpNS = nsOf [known KLanguage, known KReflection, known KTTImp]

export
dpairNS : Namespace
dpairNS = nsOf [known KBuiltin, known KDPair]

export
list1NS : Namespace
list1NS = nsOf [known KData, known KList1]
