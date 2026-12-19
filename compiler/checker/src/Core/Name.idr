-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Name

import Data.Maybe
import Data.String
import Libraries.Text.PrettyPrint.Prettyprinter
import Libraries.Text.PrettyPrint.Prettyprinter.Util
import Libraries.Utils.String

import Libraries.Text.Distance.Levenshtein as Distance

import public Core.Name.Namespace

%default total

||| A username has some structure
public export
data UserName : Type where
  Basic : Ident -> UserName -- default name constructor       e.g. map
  Field : Ident -> UserName -- field accessor                 e.g. .fst
  Underscore : UserName     -- no name                        e.g. _

%name UserName un

||| The user name an identifier spells as a name: `_` is no name. A text
||| that spells a field (`.fst`) is a field's identifier only once the
||| table has the text after its dot (`Core.Context.internUserName`).
export
userNameOf : Ident -> UserName
userNameOf i = if i == known K_ then Underscore else Basic i


||| Name helps us track a name's structure as well as its origin:
||| was it user-provided or machine-manufactured? For what reason?
public export
data Name : Type where
     NS : Namespace -> Name -> Name -- in a namespace
     UN : UserName -> Name -- user defined name
     MN : Ident -> Int -> Name -- machine generated name
     PV : Name -> Int -> Name -- pattern variable name; int is the resolved function id
     DN : Ident -> Name -> Name -- a name and how to display it
     Nested : (Int, Int) -> Name -> Name -- nested function name
     -- A case or with block: the full name of the definition that owns
     -- it, the outermost, never the block it is written in, and its
     -- ordinal among that definition's blocks. So a block's name is as
     -- small at every depth of a nest, where a name holding its parent's
     -- would hold the whole nest, and every comparison, map, TTC and
     -- message would walk it. Upstream kept the parent as the text its
     -- message prints, and the session's machine-name counter, so a
     -- reader had to parse a name back from the text and search the
     -- context for it.
     CaseBlock : (owner : Name) -> (ordinal : Nat) -> Name
     WithBlock : (owner : Name) -> (ordinal : Nat) -> Name
     Resolved : Int -> Name -- resolved, index into context

%name Name n

||| The name a known identifier spells, in no namespace. Public, so that a
||| proof reads off the name it is.
public export
knownUN : Known -> Name
knownUN k = UN (Basic (known k))

||| Which known identifier a name in no namespace is, if it is one.
export
knownRoot : Name -> Maybe Known
knownRoot (UN (Basic i)) = knownOf i
knownRoot _ = Nothing

export
mkNamespacedName : Maybe Namespace -> UserName -> Name
mkNamespacedName Nothing nm = UN nm
mkNamespacedName (Just ns) nm = NS ns (UN nm)

||| `matches a b` checks that the name `a` matches `b` assuming
||| the name roots are already known to be matching.
||| For instance, both `reverse` and `List.reverse` match the fully
||| qualified name `Data.List.reverse`.
export
matches : Name -> Name -> Bool
matches (NS ns _) (NS cns _) = isApproximationOf ns cns
matches (NS {}) _
  -- gallais: I don't understand this case but that's what was there.
  = True -- no in library name, so root doesn't match
matches _ _ = True -- no prefix, so root must match, so good

-- Update a name imported with 'import as', for creating an alias
export
asName : ModuleIdent -> -- Initial module name
         Namespace -> -- 'as' module name
         Name -> -- identifier
         Name
asName old new (DN s n) = DN s (asName old new n)
asName old new (NS ns n)
    = NS (replace old new ns) n
asName _ _ n = n

export
userNameRoot : Name -> Maybe UserName
userNameRoot (NS _ n) = userNameRoot n
userNameRoot (UN n) = Just n
userNameRoot (DN _ n) = userNameRoot n
userNameRoot _ = Nothing

export
||| Test whether a user name begins with an operator symbol.
isOpUserName : UserName -> Bool
isOpUserName (Basic n) = identClass n == Operator
isOpUserName (Field _) = False
isOpUserName Underscore = False

export
||| Test whether a name begins with an operator symbol.
isOpName : Name -> Bool
isOpName = maybe False isOpUserName . userNameRoot

export
isUnderscoreName : Name -> Bool
isUnderscoreName (UN Underscore) = True
isUnderscoreName (MN i _) = i == known K_
isUnderscoreName _ = False

export
isPatternVariable : UserName -> Bool
isPatternVariable (Basic nm) = identClass nm == Lower
isPatternVariable (Field _) = False
isPatternVariable Underscore = True

export
isUserName : Name -> Bool
isUserName (PV {}) = False
isUserName (MN {}) = False
isUserName (NS _ n) = isUserName n
isUserName (DN _ n) = isUserName n
isUserName _ = True

export
isRF : Name -> Maybe (Namespace, Ident)
isRF (NS ns n) = go ns n
  where
    go : Namespace -> Name -> Maybe (Namespace, Ident)
    go acc (NS ns' inner) = go (acc <.> ns') inner
    go acc (UN (Field f)) = Just (acc, f)
    go _ _ = Nothing
isRF (UN (Field n)) = Just (emptyNS, n)
isRF _ = Nothing

isUN : Name -> Maybe (Namespace, UserName)
isUN (UN un) = Just (emptyNS, un)
isUN (NS ns n) = go ns n
  where
    go : Namespace -> Name -> Maybe (Namespace, UserName)
    go acc (NS ns' inner) = go (acc <.> ns') inner
    go acc (UN un) = Just (acc, un)
    go _ _ = Nothing
isUN _ = Nothing

isBasic : UserName -> Maybe Ident
isBasic (Basic str) = Just str
isBasic _ = Nothing

export
caseFn : Name -> Bool
caseFn (CaseBlock {}) = True
caseFn (DN _ n) = caseFn n
caseFn (NS _ n) = caseFn n
caseFn _ = False


export
displayUserName : UserName -> String
displayUserName (Basic n) = n.text
displayUserName (Field n) = n.text
displayUserName Underscore = "_"

export
nameRoot : Name -> String
nameRoot (NS _ n) = nameRoot n
nameRoot (UN n) = displayUserName n
nameRoot (MN n _) = n.text
nameRoot (PV n _) = nameRoot n
nameRoot (DN _ n) = nameRoot n
nameRoot (Nested _ inner) = nameRoot inner
nameRoot (CaseBlock n _) = "$" ++ show (nameRoot n)
nameRoot (WithBlock n _) = "$" ++ show (nameRoot n)
nameRoot (Resolved i) = "$" ++ show i

export
splitNS : Name -> (Namespace, Name)
splitNS (NS ns nm) = go ns nm
  where
    go : Namespace -> Name -> (Namespace, Name)
    go acc (NS ns' inner) = go (acc <.> ns') inner
    go acc inner = (acc, inner)
splitNS nm = (emptyNS, nm)

--- Drop a namespace from a name
export
dropNS : Name -> Name
dropNS (NS _ n) = n
dropNS n = n

-- Drop all of the namespaces from a name
export
dropAllNS : Name -> Name
dropAllNS (NS _ n) = dropAllNS n
dropAllNS n = n

export
mbApplyNS : Maybe Namespace -> Name -> Name
mbApplyNS Nothing n = n
mbApplyNS (Just ns) n = NS ns n

export
Show UserName where
  show (Basic n) = n.text
  show (Field n) = "." ++ n.text
  show Underscore = "_"

mutual
  showName : Name -> String
  showName (NS ns n@(UN (Field _))) = show ns ++ ".(" ++ showName n ++ ")"
  showName (NS ns (UN (Basic n))) = if identClass n == Operator
                       then "\{show ns}.(\{n.text})"
                       else "\{show ns}.\{n.text}"
  showName (NS ns n) = "\{show ns}.\{showName n}"
  showName (UN x) = show x
  showName (MN x y) = "{" ++ x.text ++ ":" ++ show y ++ "}"
  showName (PV n d) = "{P:" ++ showName n ++ ":" ++ show d ++ "}"
  showName (DN str n) = str.text
  showName (Nested (outer, idx) inner)
      = show outer ++ ":" ++ show idx ++ ":" ++ showName inner
  showName (CaseBlock outer i) = "case block in " ++ showUnqualified outer
  showName (WithBlock outer i) = "with block in " ++ showUnqualified outer
  showName (Resolved x) = "$resolved" ++ show x

  -- A name printed without its namespaces, which a block's message leaves
  -- out of the definition it is in. It walks the name itself, so each
  -- call is on a part of the name it was given.
  showUnqualified : Name -> String
  showUnqualified (NS _ n) = showUnqualified n
  showUnqualified n = showName n

export
Show Name where
  show = showName

export
[RawUN] Show UserName where
  showPrec d (Basic n) = showCon d "Basic " n.text
  showPrec d (Field n) = showCon d "Field " n.text
  showPrec d Underscore = "Underscore"

export
[Raw] Show Name where
  showPrec d (NS ns n) = showCon d "NS" $ showArg ns ++ showArg n
  showPrec d (UN x) = showCon d "UN" $ showArg @{RawUN} x
  showPrec d (MN x y) = showCon d "MN" $ showArg x ++ showArg y
  showPrec d (PV n i) = showCon d "PV" $ showArg n ++ showArg i
  showPrec d (DN str n) = showCon d "DN" $ showArg str ++ showArg n
  showPrec d (Nested ij n) = showCon d "Nested" $ showArg ij ++ showArg n
  showPrec d (CaseBlock outer i) = showCon d "CaseBlock" $ showArg outer ++ showArg i
  showPrec d (WithBlock outer i) = showCon d "WithBlock" $ showArg outer ++ showArg i
  showPrec d (Resolved i) = showCon d "Resolved" $ showArg i

export
Pretty Void UserName where
  pretty (Basic n) = pretty n
  pretty (Field n) = "." <+> pretty n
  pretty Underscore = "_"

||| Will it be an operation once prettily displayed?
||| The first boolean states whether the operator is prefixed.
isPrettyOp : Bool -> Name -> Bool
isPrettyOp b (UN nm@(Field _)) = b -- prefixed fields need to be parenthesised
isPrettyOp b (UN nm@(Basic _)) = isOpUserName nm
isPrettyOp b (DN str _) = isOpUserName (Basic str)
isPrettyOp b nm = False

mutual
  prettyName : Name -> Doc Void
  prettyName (NS ns n) = pretty ns <+> dot <+> parenthesise (isPrettyOp True n) (prettyName n)
  prettyName (UN x) = pretty x
  prettyName (MN x y) = braces (pretty x <+> colon <+> byShow y)
  prettyName (PV n d) = braces (pretty 'P' <+> colon <+> prettyName n <+> colon <+> byShow d)
  prettyName (DN str _) = pretty str
  prettyName (Nested (outer, idx) inner)
    = byShow outer <+> colon <+> byShow idx <+> colon <+> prettyName inner
  prettyName (CaseBlock outer _) = reflow "case block in" <++> prettyUnqualified outer
  prettyName (WithBlock outer _) = reflow "with block in" <++> prettyUnqualified outer
  prettyName (Resolved x) = pretty "$resolved" <+> pretty (show x)

  -- A name printed without its namespaces, as `showUnqualified` shows it.
  prettyUnqualified : Name -> Doc Void
  prettyUnqualified (NS _ n) = prettyUnqualified n
  prettyUnqualified n = prettyName n

export
Pretty Void Name where
  pretty = prettyName

export
prettyOp : Bool -> Name -> Doc Void
prettyOp b nm = parenthesise (isPrettyOp b nm) (prettyName nm)

-- Public, so that a proof reads off what comparing two names compares.
public export %inline
eqUserName : UserName -> UserName -> Bool
eqUserName (Basic x) (Basic y) = identId x == identId y
eqUserName (Field x) (Field y) = identId x == identId y
eqUserName Underscore Underscore = True
eqUserName _ _ = False

public export
Eq UserName where
  (==) = eqUserName

-- Every recursive arm is a self-tail-call so `TailLoop` lowers `Eq Name` to
-- a flat register loop without frame stacks; the overwhelmingly common
-- `NS ns (UN x)` shape compares its leaf inline with zero recursion.
public export
Eq Name where
    (==) (NS ns n) (NS ns' n') = case n of
      UN (Basic x) => case n' of
        UN (Basic y) => identId x == identId y && ns == ns'
        _ => False
      _ => ns == ns' && n == n'
    (==) (UN x) (UN y) = eqUserName x y
    (==) (MN x y) (MN x' y') = y == y' && identId x == identId x'
    (==) (PV x y) (PV x' y') = y == y' && x == x'
    (==) (DN _ n) (DN _ n') = n == n'
    (==) (Nested (a, b) y) (Nested (a', b') y') = a == a' && b == b' && y == y'
    (==) (CaseBlock x y) (CaseBlock x' y') = y == y' && x == x'
    (==) (WithBlock x y) (WithBlock x' y') = y == y' && x == x'
    (==) (Resolved x) (Resolved x') = x == x'
    (==) _ _ = False

usernameTag : UserName -> Int
usernameTag (Basic _) = 0
usernameTag (Field _) = 2
usernameTag Underscore = 3

-- User names in their structure's order over an order of identifiers:
-- `Ord`'s over their ids, `contentOrder`'s over their texts.
userNamesBy : IdentOrder -> UserName -> UserName -> Ordering
userNamesBy order (Basic x) (Basic y) = compareIdentsBy order x y
userNamesBy order (Field x) (Field y) = compareIdentsBy order x y
userNamesBy order Underscore Underscore = EQ
userNamesBy order x y = compare (usernameTag x) (usernameTag y)

export
Ord UserName where
  compare x y = userNamesBy ById x y

export
ContentOrder UserName where
  contentOrder x y = userNamesBy ByText x y

nameTag : Name -> Int
nameTag (NS {}) = 0
nameTag (UN {}) = 1
nameTag (MN {}) = 2
nameTag (PV {}) = 3
nameTag (DN {}) = 4
nameTag (Nested {}) = 6
nameTag (CaseBlock {}) = 7
nameTag (WithBlock {}) = 8
nameTag (Resolved {}) = 9

-- Names in their structure's order over an order of identifiers (and of
-- namespaces over it): `Ord`'s over their ids, `contentOrder`'s over their
-- texts. A qualified name's root comes first, as it differs
-- more often than its namespace.
namesBy : IdentOrder -> Name -> Name -> Ordering
namesBy order (NS x (UN y)) (NS x' (UN y'))
    = case userNamesBy order y y' of
           EQ => compareNamespacesBy order x x'
           o => o
namesBy order (NS x y) (NS x' y')
    = case namesBy order y y' of
           EQ => compareNamespacesBy order x x'
           o => o
namesBy order (UN x) (UN y) = userNamesBy order x y
namesBy order (MN x y) (MN x' y')
    = case compare y y' of
           EQ => compareIdentsBy order x x'
           o => o
namesBy order (PV x y) (PV x' y')
    = case compare y y' of
           EQ => namesBy order x x'
           o => o
namesBy order (DN _ n) (DN _ n') = namesBy order n n'
namesBy order (Nested (a, b) y) (Nested (a', b') y')
    = case namesBy order y y' of
           EQ => case compare a a' of
                      EQ => compare b b'
                      o => o
           o => o
namesBy order (CaseBlock x y) (CaseBlock x' y')
    = case compare y y' of
           EQ => namesBy order x x'
           o => o
namesBy order (WithBlock x y) (WithBlock x' y')
    = case compare y y' of
           EQ => namesBy order x x'
           o => o
namesBy order (Resolved x) (Resolved y) = compare x y
namesBy order x y = compare (nameTag x) (nameTag y)

export
Ord Name where
    compare x y = namesBy ById x y

export
ContentOrder Name where
    contentOrder x y = namesBy ByText x y


||| levenshtein distance that needs to be reached in order for a
||| namespace path to closely match another one.
closeNamespaceDistance : Nat
closeNamespaceDistance = 3

||| Check if two strings are close enough to be similar, using the namespace
||| distance criteria.
closeDistance : String -> String -> IO Bool
closeDistance s1 s2 = pure (!(Distance.compute s1 s2) < closeNamespaceDistance)

||| Check if the test closely match the reference.
||| We only check for namespaces and user-defined names.
export
closeMatch : (test, reference : Name) -> IO Bool
closeMatch (NS pathTest nameTest) (NS pathRef nameRef)
  = let extractNameString = toList . (map snd . isUN >=> map (.text) . isBasic)
        unfoldedTest = map (.text) (unsafeUnfoldNamespace pathTest) ++ extractNameString nameTest
        unfoldedRef = map (.text) (unsafeUnfoldNamespace pathRef) ++ extractNameString nameRef
        tests : IO (List Nat) = traverse (uncurry Distance.compute) (zip unfoldedTest unfoldedRef)
    in map ((<= closeNamespaceDistance) . sum) tests
closeMatch (UN (Basic test)) (UN (Basic ref)) = closeDistance test.text ref.text
closeMatch _ _ = pure False

