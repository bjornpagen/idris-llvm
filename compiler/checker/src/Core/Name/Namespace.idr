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
||| A namespace holds its depth, how many identifiers it has, fixed where it
||| is made by a function of this module that knows it (the constructor is
||| not exported), so that no namespace has a wrong depth and no query
||| measures one: the elaborator and the evaluator ask whether a namespace is
||| a parent of another for each name they resolve or unfold. Innermost first
||| stays: namespaces are compared (as keys, for equality) far more often
||| than they are made, and two of one program differ first in their
||| innermost identifiers, where an outermost-first comparison would walk the
||| prefix they share; and the order namespaces compare in, so every map's,
||| stays as it was.
export
data Namespace : Type where
  MkNS : (depth : Nat) -> List Ident -> Namespace

-- A namespace of identifiers whose count nothing gave: counted once, here.
-- A checked file holds the identifiers alone, read through this: the depth
-- beside them would be one fact held twice in the file.
measured : List Ident -> Namespace
measured ids = MkNS (length ids) ids

||| How many identifiers a namespace has.
export
nsDepth : Namespace -> Nat
nsDepth (MkNS d _) = d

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
nsAsModuleIdent (MkNS _ ns) = MkMI ns

-------------------------------------------------------------------------------------
-- SMART CONSTRUCTORS
-------------------------------------------------------------------------------------

||| The namespace of these parts, outermost first, as it is written:
||| `nsOf [a, b]` is `a.b`. A namespace spelled as text is made by the
||| session's table of identifiers (`Core.Context.internNamespace`).
export
nsOf : List Ident -> Namespace
nsOf parts = measured (reverse parts)

export
mkNestedNamespace : Maybe Namespace -> Ident -> Namespace
mkNestedNamespace Nothing n = MkNS 1 [n]
mkNestedNamespace (Just (MkNS d ns)) n = MkNS (S d) (n :: ns)

-------------------------------------------------------------------------------------
-- MANIPULATING NAMESPACES
-------------------------------------------------------------------------------------

||| Extend an existing namespace with additional name parts to form a more local one.
||| e.g. `X.Y.Z <.> S.T.U` to get `X.Y.Z.S.T.U`.
export
(<.>) : (existing, local : Namespace) -> Namespace
(MkNS d existing) <.> (MkNS d' local)
   -- The namespaces are stored in reverse order so the local should end up at
   -- the front of the existing one
   = MkNS (d' + d) (local ++ existing)

export
replace : (old : ModuleIdent) -> (new, ns : Namespace) -> Namespace
replace (MkMI old) (MkNS _ new) (MkNS _ ns) = measured (go ns) where

  go : List Ident -> List Ident
  go [] = []
  go (m :: ms)
        = if old == (m :: ms)
             then new
             else m :: go ms

||| Use at your own risks!
export
unsafeUnfoldNamespace : Namespace -> List Ident
unsafeUnfoldNamespace (MkNS _ ns) = ns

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
allParents (MkNS d ns) = go d ns
  where
    go : Nat -> List Ident -> List Namespace
    go _ [] = []
    go d (i :: is) = MkNS d (i :: is) :: go (d `minus` 1) is

||| We can check whether a given namespace is a parent (aka englobing) namespace
||| of a candidate namespace.
export
isParentOf : (given, candidate : Namespace) -> Bool
isParentOf (MkNS lm ms) (MkNS ln ns)
  -- This is not a typo: namespaces are stored in reverse order so a namespace is
  -- a prefix of another if its reversed list of identifiers is a suffix of that
  -- other's list of identifiers: what is left of it once its extra identifiers
  -- are dropped, as many as its depth exceeds the given one's. (`isSuffixOf`
  -- would reverse both lists, on every call.)
  = lm <= ln && drop (ln `minus` lm) ns == ms

||| The outermost namespace a namespace is nested in, itself if it is
||| outermost; the empty namespace has none.
export
outermost : Namespace -> Maybe Namespace
outermost (MkNS _ ns) = (\i => MkNS 1 [i]) <$> last' ns

||| Every namespace a namespace is nested in, itself first and the empty one
||| last: the namespaces of which it is a child (`isParentOf`), each its
||| identifiers past as many innermost ones as it is shallower.
export
parentsOf : Namespace -> List Namespace
parentsOf (MkNS d ns) = go d ns
  where
    go : Nat -> List Ident -> List Namespace
    go d [] = [MkNS d []]
    go d (i :: is) = MkNS d (i :: is) :: go (minus d 1) is

||| When writing qualified names users often do not want to spell out the full
||| namespace, rightly considering that an unambiguous segment should be enough.
||| This function checks whether a candidate is an approximation of a given
||| namespace.
||| We expect `isApproximationOf List.Properties Data.List.Properties` to hold true
||| while `isApproximationOf Data.List Data.List.Properties` should not.
export
isApproximationOf : (given, candidate : Namespace) -> Bool
isApproximationOf (MkNS _ ms) (MkNS _ ns)
  -- This is not a typo: namespaces are stored in reverse order so a namespace matches
  -- the end of another if its representation as a list of identifiers is a prefix of
  -- the other's.
  = isPrefixOf ms ns

-------------------------------------------------------------------------------------
-- INSTANCES
-------------------------------------------------------------------------------------

export
Eq Namespace where
  -- Namespaces of different depths differ, told without a walk.
  (MkNS d ms) == (MkNS e ns) = d == e && ms == ns

export
Eq ModuleIdent where
  (MkMI ms) == (MkMI ns) = ms == ns

||| Two namespaces in an order of their identifiers, innermost first.
export
compareNamespacesBy : IdentOrder -> Namespace -> Namespace -> Ordering
compareNamespacesBy o (MkNS _ ms) (MkNS _ ns) = compareIdentListsBy o ms ns

export
Ord Namespace where
    compare x y = compareNamespacesBy ById x y

export
ContentOrder Namespace where
  contentOrder x y = compareNamespacesBy ByText x y

export
Ord ModuleIdent where
    compare (MkMI ms) (MkMI ns) = compare ms ns

||| Two namespaces are one exactly when their depths and identifiers are,
||| with the evidence (`DecEq Ident`).
export
DecEq Namespace where
  decEq (MkNS d ms) (MkNS e ns) = case decEq d e of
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
showNSWithSep sep (MkNS _ ns) = showSep sep (reverse (map (.text) ns))

export
Show Namespace where
  show = showNSWithSep "."

export
Show ModuleIdent where
  show = showNSWithSep "." . miAsNamespace

export
Pretty Void Namespace where
  pretty (MkNS _ ns) = concatWith (surround dot) (pretty <$> reverse ns)

export
Pretty Void ModuleIdent where
  pretty = pretty . miAsNamespace


-------------------------------------------------------------------------------------
-- CONSTANTS
-------------------------------------------------------------------------------------

||| This is used when evaluating things in the REPL
export
emptyNS : Namespace
emptyNS = MkNS 0 []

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
