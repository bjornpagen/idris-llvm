-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Name.Namespace

import public Core.Name.Ident

import Data.List
import Data.String
import Libraries.Text.PrettyPrint.Prettyprinter
import Libraries.Utils.Path

%default total

-------------------------------------------------------------------------------------
-- TYPES
-------------------------------------------------------------------------------------

||| Nested namespaces are stored innermost first (`X.Y.Z.foo` is `NS [Z,Y,X] foo`)
||| behind an opaque type carrying cached unboxed `depth` and invertible 64-bit
||| `hash`, fixed once at construction so equality, parent/approximation queries,
||| `replace`, and `NameMap` hashing reject mismatches in O(1).
export
data Namespace : Type where
  MkNS : (depth : Int) -> (hash : Bits64) -> List Ident -> Namespace

-- Invertible 64-bit rolling hash folded outermost-to-innermost over `List Ident`.
-- Odd `nsHashMul` has exact inverse `nsHashInv` mod 2^64, so nesting and peeling
-- both update the cached hash in O(1) without re-walking the list.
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

extendHashK : Int -> Bits64 -> List Ident -> Bits64
extendHashK _ base [] = base
extendHashK k base (i :: is) =
  if k <= 0 then base else stepNsHash (extendHashK (k - 1) base is) (cast (identId i))

takeAppendK : Int -> List Ident -> List Ident -> List Ident
takeAppendK _ [] base = base
takeAppendK k (i :: is) base =
  if k <= 0 then base else i :: takeAppendK (k - 1) is base

eqIdents : List Ident -> List Ident -> Bool
eqIdents [] [] = True
eqIdents (x :: xs) (y :: ys) = identId x == identId y && eqIdents xs ys
eqIdents _ _ = False

isPrefixIdents : List Ident -> List Ident -> Bool
isPrefixIdents [] _ = True
isPrefixIdents (_ :: _) [] = False
isPrefixIdents (x :: xs) (y :: ys) = identId x == identId y && isPrefixIdents xs ys

-- Peel `k` innermost identifiers from `xs`, updating its cached hash in O(k)
-- with zero allocation, then check cached hash equality before exact `eqIdents`.
matchesAtDepth : Int -> Bits64 -> List Ident -> Bits64 -> List Ident -> Bool
matchesAtDepth _ hm ms hn [] = hm == hn && eqIdents ms []
matchesAtDepth k hm ms hn xs@(i :: is) =
  if k <= 0 then hm == hn && eqIdents ms xs
  else matchesAtDepth (k - 1) hm ms (unstepNsHash hn (cast (identId i))) is

||| This is used when evaluating things in the REPL
export
emptyNS : Namespace
emptyNS = MkNS 0 0 []

%inline
singleNS : Ident -> Namespace
singleNS i = MkNS 1 (stepNsHash 0 (cast (identId i))) [i]

-- Compute depth and hash once for raw innermost-first identifier lists (e.g.
-- read from TTC or reflection, which store identifiers alone without derived metadata).
measured : List Ident -> Namespace
measured [] = emptyNS
measured [a] = singleNS a
measured ids = let d = lenIdents 0 ids in MkNS d (extendHashK d 0 ids) ids

||| Precomputed 64-bit hash of the namespace's identifiers.
export %inline
nsHash : Namespace -> Bits64
nsHash (MkNS _ h _) = h

%name Namespace ns

export
Eq Namespace where
  -- Cached depth and 64-bit hash reject unequal namespaces in unboxed comparisons.
  (MkNS lm h ms) == (MkNS ln k ns) = lm == ln && h == k && eqIdents ms ns

||| Nominal wrapper around `Namespace` (unboxed single-field newtype) separating
||| module names (`import X.Y.Z`) from namespace aliases (`as S.T.U`) while
||| reusing cached depth and hash at zero cost.
export
data ModuleIdent : Type where
  MkMI : Namespace -> ModuleIdent

%name ModuleIdent mi

export
miAsNamespace : ModuleIdent -> Namespace
miAsNamespace (MkMI ns) = ns

export
nsAsModuleIdent : Namespace -> ModuleIdent
nsAsModuleIdent = MkMI

-------------------------------------------------------------------------------------
-- SMART CONSTRUCTORS & MANIPULATION
-------------------------------------------------------------------------------------

||| The namespace of these parts, outermost first, as it is written:
||| `nsOf [a, b]` is `a.b`.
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
mkNestedNamespace Nothing n = singleNS n
mkNestedNamespace (Just (MkNS d h ns)) n = MkNS (d + 1) (stepNsHash h (cast (identId n))) (n :: ns)

||| Extend an existing namespace with additional name parts to form a more local one.
||| e.g. `X.Y.Z <.> S.T.U` to get `X.Y.Z.S.T.U`.
export
(<.>) : (existing, local : Namespace) -> Namespace
existing <.> (MkNS _ _ []) = existing
(MkNS _ _ []) <.> local = local
(MkNS d h existing) <.> (MkNS d' _ local) =
  MkNS (d' + d) (extendHashK d' h local) (takeAppendK d' local existing)

||| Replace outermost module prefix `old` with `new` inside `ns` (for `import as`),
||| rejecting empty, deeper, or mismatched prefixes without allocation and reusing
||| `new`'s tail, depth, and cached hash on a match.
export
replace : (old : ModuleIdent) -> (new, ns : Namespace) -> Namespace
replace (MkMI old@(MkNS dOld hOld oldIds)) new@(MkNS dNew hNew newIds) orig@(MkNS dNs hNs nsIds) =
  if dOld == 0 || dOld > dNs || old == new then orig
  else let k = dNs - dOld in
    if matchesAtDepth k hOld oldIds hNs nsIds
      then if k == 0 then new
           else MkNS (k + dNew) (extendHashK k hNew nsIds) (takeAppendK k nsIds newIds)
      else orig

||| Use at your own risks!
export
unsafeUnfoldNamespace : Namespace -> List Ident
unsafeUnfoldNamespace (MkNS _ _ ns) = ns

export
unsafeFoldNamespace : List Ident -> Namespace
unsafeFoldNamespace = measured

export
unsafeUnfoldModuleIdent : ModuleIdent -> List Ident
unsafeUnfoldModuleIdent (MkMI ns) = unsafeUnfoldNamespace ns

export
unsafeFoldModuleIdent : List Ident -> ModuleIdent
unsafeFoldModuleIdent = MkMI . measured

export
showSep : String -> List String -> String
showSep = joinBy

revTexts : List String -> List Ident -> List String
revTexts acc [] = acc
revTexts acc (i :: is) = revTexts (i.text :: acc) is

export
showNSWithSep : String -> Namespace -> String
showNSWithSep sep (MkNS _ _ ns) = showSep sep (revTexts [] ns)

namespace ModuleIdent
  ||| A.B.C -> "A/B/C"
  export
  toPath : ModuleIdent -> String
  toPath (MkMI ns) = showNSWithSep "/" ns

  export
  parent : ModuleIdent -> Maybe ModuleIdent
  parent (MkMI (MkNS d h (i :: rest))) = Just (MkMI (MkNS (d - 1) (unstepNsHash h (cast (identId i))) rest))
  parent _ = Nothing

-------------------------------------------------------------------------------------
-- HIERARCHICAL STRUCTURE
-------------------------------------------------------------------------------------

peelParents : List Namespace -> Int -> Bits64 -> List Ident -> List Namespace
peelParents end _ _ [] = end
peelParents end d h xs@(i :: is) =
  MkNS d h xs :: peelParents end (d - 1) (unstepNsHash h (cast (identId i))) is

||| A namespace and each namespace it is nested in, innermost first:
||| `Data.List.Elem`, then `Data.List`, then `Data`.
export
allParents : Namespace -> List Namespace
allParents (MkNS d h ns) = peelParents [] d h ns

||| Every namespace a namespace is nested in, itself first and the empty one last.
export
parentsOf : Namespace -> List Namespace
parentsOf (MkNS d h ns) = peelParents [emptyNS] d h ns

||| Check whether `given` is a parent (outermost prefix) of `candidate`.
export
isParentOf : (given, candidate : Namespace) -> Bool
isParentOf (MkNS lm hm ms) (MkNS ln hn ns) =
  lm == 0 || (lm <= ln && matchesAtDepth (ln - lm) hm ms hn ns)

||| The outermost namespace a namespace is nested in, itself if it is
||| outermost; the empty namespace has none.
export
outermost : Namespace -> Maybe Namespace
outermost (MkNS _ _ ns) = case last' ns of { Nothing => Nothing; Just i => Just (singleNS i) }

||| Check whether `given` approximates `candidate` (matches its innermost suffix:
||| `isApproximationOf List.Properties Data.List.Properties` is True;
||| `isApproximationOf Data.List Data.List.Properties` is False).
export
isApproximationOf : (given, candidate : Namespace) -> Bool
isApproximationOf (MkNS lm hm ms) (MkNS ln hn ns) =
  lm == 0 || (if lm == ln then hm == hn && eqIdents ms ns else lm < ln && isPrefixIdents ms ns)

-------------------------------------------------------------------------------------
-- INSTANCES
-------------------------------------------------------------------------------------

export
Eq ModuleIdent where
  (MkMI ms) == (MkMI ns) = ms == ns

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

export
Show Namespace where
  show = showNSWithSep "."

export
Show ModuleIdent where
  show (MkMI ns) = show ns

export
Pretty Void Namespace where
  pretty (MkNS _ _ ns) = concatWith (surround dot) (map pretty (revTexts [] ns))

export
Pretty Void ModuleIdent where
  pretty (MkMI ns) = pretty ns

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
