-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Context.Context

import        Core.Case.CaseTree
import        Core.CompileExpr
import        Core.Env
import        Core.Binary.Tables
import        Core.TT.Stored
import public Core.Name
import public Core.Name.Naturals
import public Core.Options.Log
import public Core.TT
import public Core.WithData

import public Algebra.SizeChange

import Data.Bits
import Data.IOArray
import Data.IORef
import Data.List1
import Data.SortedMap
import Data.String

import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.UserNameMap
import Libraries.Data.WithDefault
import Libraries.Data.SparseMatrix
import Array.World
import Libraries.Data.VarSet
import Libraries.Utils.Binary

%default total

public export
data Ref : (l : label) -> Type -> Type where
     [search l]
     MkRef : IORef a -> Ref x a

public export
data HoleInfo
        = NotHole
        | SolvedHole Nat

public export
record PMDefInfo where
  constructor MkPMDefInfo
  holeInfo : HoleInfo -- data if it comes from a solved hole
  alwaysReduce : Bool -- always reduce, even when quoting etc
                 -- typically for inlinable metavariable solutions
%name PMDefInfo pminfo

export
defaultPI : PMDefInfo
defaultPI = MkPMDefInfo NotHole False

public export
record TypeFlags where
  constructor MkTypeFlags
  uniqueAuto : Bool  -- should 'auto' implicits check for uniqueness
  external : Bool -- defined externally (e.g. in a C or Scheme library)

export
defaultFlags : TypeFlags
defaultFlags = MkTypeFlags False False

public export
record HoleFlags where
  constructor MkHoleFlags
  implbind : Bool -- stands for an implicitly bound name
  precisetype : Bool -- don't generalise multiplicities when instantiating

export
holeInit : Bool -> HoleFlags
holeInit b = MkHoleFlags b False

||| A stored case tree's term: its root in the definition's arena, and the
||| term it decodes to, kept from the first time an evaluation reaches it,
||| so that a leaf is decoded once however often its definition unfolds.
public export
record StoredLeaf (vs : Scope) where
  constructor MkStoredLeaf
  root : Root vs
  decoded : IORef (Maybe (Term vs))

||| A stored definition's case tree: its roots, and the tree of its leaves'
||| slots, made the first time the definition unfolds, so that a definition
||| no evaluation unfolds holds one empty reference and no slot.
public export
record StoredTree (args : Scope) where
  constructor MkStoredTree
  roots : CaseTree' Root args
  slots : IORef (Maybe (CaseTree' StoredLeaf args))

||| What of a pattern the clause left to unification, which found it from
||| the patterns the clause writes: the whole of it, or what of its parts,
||| each part by its place among its constructor's arguments (a delay's type
||| and value, an arrow's domain and codomain). A part no place names, and
||| every part of `noneUnified`, the clause wrote. An argument the clause
||| leaves out (an implicit, of the definition or of a constructor in a
||| pattern) and a wildcard are left to unification, at every quantity; what
||| they hold is no pattern the clause writes. The term keeps no trace of it:
||| the left-hand side is the term unification made, and this is read beside
||| it, by the case tree alone.
public export
data Unified = Entirely | InParts (List (Nat, Unified))

||| Nothing unified: the clause wrote the whole pattern.
public export
noneUnified : Unified
noneUnified = InParts []

public export
data Clause : Type where
     MkClause : {vars : _} ->
                (env : Env Term vars) ->
                (lhs : Term vars) -> (rhs : Term vars) ->
                -- What of the left-hand side the clause leaves to
                -- unification, by place among the function's arguments.
                (unified : Unified) -> Clause
%name Clause cl

export
Show Clause where
  show (MkClause {vars} env lhs rhs _)
      = show vars ++ ": " ++ show lhs ++ " = " ++ show rhs

||| A pattern-matching definition's terms, held by their lifetime: its case
||| tree; each clause's arguments as the case builder read them, in the
||| order of the clauses, whose index a leaf of the tree (`STerm`) names
||| (none for a definition with no clauses); and the clauses as checked,
||| each left- and right-hand side with the names in its environment, in
||| full (not erased), for display, for the size changes the termination
||| check finds and for specialised definitions. Live while the current
||| module elaborates the definition, each clause whole, with what its
||| left-hand side leaves to unification, so the tree can be built from
||| the clauses again once the linearity check has decided their lets (a
||| case block's are decided after its tree is built); stored once it is
||| read from a TTC, every term a root of the definition's one arena.
||| Never a mix: a stored definition holds no live tree, a live one no root.
public export
data Body : Scoped where
    LiveBody : CaseTree args -> List (List Pat) -> List Clause -> Body args
    StoredBody : StoredTree args -> List (List (Pat' (Root []))) ->
                 List (vs : Scope ** (Env Root vs, Root vs, Root vs)) -> Body args

public export
data Def : Type where
    None : Def -- Not yet defined
    PMDef : (pminfo : PMDefInfo) ->
            (args : Scope) ->
            Body args ->
            Def -- Ordinary function definition
    ExternDef : (arity : Nat) -> Def
    ForeignDef : (arity : Nat) ->
                 List String -> -- supported calling conventions,
                                -- e.g "C:printf,libc,stdlib.h", "scheme:display", ...
                 Def
    Builtin : {arity : Nat} -> PrimFn arity -> Def
    DCon : (tag : Int) -> (arity : Nat) ->
           (newtypeArg : Maybe (Bool, Nat)) ->
               -- if only constructor, and only one argument is non-Rig0,
               -- flag it here. The Nat is the unerased argument position.
               -- The Bool is 'True' if there is no %World token in the
               -- structure, which means it is safe to completely erase
               -- when pattern matching (otherwise we still have to ensure
               -- that the value is inspected, to make sure external effects
               -- happen)
           Def -- data constructor
    TCon : (arity : Nat) ->
           (parampos : NatSet) -> -- parameters
           (detpos : NatSet) -> -- determining arguments
           (flags : TypeFlags) -> -- should 'auto' implicits check
           (mutwith : List Name) ->
           (datacons : Maybe (List Name)) ->
           (detagabbleBy : Maybe NatSet) ->
                    -- argument positions which can be used for
                    -- detagging, if it's possible (to check if it's
                    -- safe to erase)
           Def
    Hole : (numlocs : Nat) -> -- Number of locals in scope at binding point
                              -- (mostly to help display)
           HoleFlags ->
           Def
    BySearch : RigCount -> (defining : Name) -> Def
    -- Constraints are integer references into the current map of
    -- constraints in the UnifyState (see Core.UnifyState)
    Guess : (guess : ClosedTerm) ->
            (envbind : Nat) -> -- Number of things in the environment when
                               -- we guessed the term
            (constraints : List Int) -> Def
    ImpBind : Def -- global name temporarily standing for an implicitly bound name
    -- a name standing for a universe level in a Type
    UniverseLevel : Integer -> Def
    -- A delayed elaboration. The elaborators themselves are stored in the
    -- unification state
    Delayed : Def

defNameType : Def -> Maybe NameType
defNameType None = Nothing
defNameType (PMDef {}) = Just Func
defNameType (ExternDef {}) = Just Func
defNameType (ForeignDef {}) = Just Func
defNameType (Builtin {}) = Just Func
defNameType (DCon tag ar _) = Just (DataCon tag ar)
defNameType (TCon ar _ _ _ _ _ _) = Just (TyCon ar)
defNameType (Hole {}) = Just Func
defNameType (BySearch {}) = Nothing
defNameType (Guess {}) = Nothing
defNameType ImpBind = Just Bound
defNameType (UniverseLevel {}) = Nothing
defNameType Delayed = Nothing

showRoot : {vs : Scope} -> Root vs -> String
showRoot = show

export
Show Def where
  show None = "undefined"
  show (PMDef _ args body)
      = unlines [ show args ++ ";"
                , "Compile time tree: " ++ showBody body
                ]
    where
      showBody : Body args -> String
      showBody (LiveBody ct _ _) = show ct
      showBody (StoredBody ct _ _) = showTree showRoot ct.roots
  show (DCon t a nt)
      = "DataCon " ++ show t ++ " " ++ show a
           ++ maybe "" (\n => " (newtype by " ++ show n ++ ")") nt
  show (TCon a ps ds u ms cons det)
      = "TyCon " ++ show a ++ " params: " ++ show ps ++
        " constructors: " ++ show cons ++
        " mutual with: " ++ show ms ++
        " detaggable by: " ++ show det
  show (ExternDef arity) = "<external def with arity " ++ show arity ++ ">"
  show (ForeignDef a cs) = "<foreign def with arity " ++ show a ++
                           " " ++ show cs ++">"
  show (Builtin {arity} _) = "<builtin with arith " ++ show arity ++ ">"
  show (Hole _ p) = "Hole" ++ if implbind p then " [impl]" else ""
  show (BySearch c def) = "Search in " ++ show def
  show (Guess tm _ cs) = "Guess " ++ show tm ++ " when " ++ show cs
  show (UniverseLevel i) = "Universe level #" ++ show i
  show ImpBind = "Bound name"
  show Delayed = "Delayed"

public export
Constructor' : Type -> Type
Constructor' = WithFCNameArity

public export
Constructor : Type
Constructor = Constructor' ClosedTerm

public export
data DataDef : Type where
     MkData : (tycon : Constructor) -> (datacons : List Constructor) ->
              DataDef

public export
data DefFlag
    = Inline
    | NoInline
    | ||| A definition has been marked as deprecated
      Deprecate
    | Invertible -- assume safe to cancel arguments in unification
    | Overloadable -- allow ad-hoc overloads
    | TCInline -- always inline before totality checking
         -- (in practice, this means it's reduced in 'normaliseHoles')
         -- This means the function gets inlined when calculating the size
         -- change graph, but otherwise not. It's only safe if the function
         -- being inlined is terminating no matter what, and is really a bit
         -- of a hack to make sure interface dictionaries are properly inlined
         -- (otherwise they look potentially non terminating) so use with
         -- care!
    | SetTotal TotalReq
    | BlockedHint -- a hint, but blocked for the moment (so don't use)
    | Macro
    | AllGuarded -- safe to treat as a constructor for the purposes of
         -- productivity checking. All clauses are guarded by constructors,
         -- and there are no other function applications
    | ConType ConInfo
         -- Is it a special type of constructor, e.g. a nil or cons shaped
         -- thing, that can be compiled specially?
    | ||| A function on the Prelude's `Nat` the evaluator computes on the
      ||| counts of closed naturals (`Core.Name.Naturals`), flagged where
      ||| its type is declared, with the constructors its value is built
      ||| of, named as the context names them.
      NaturalPrimitive Operating
%name DefFlag dflag

export
Eq DefFlag where
    (==) Inline Inline = True
    (==) NoInline NoInline = True
    (==) Deprecate Deprecate = True
    (==) Invertible Invertible = True
    (==) Overloadable Overloadable = True
    (==) TCInline TCInline = True
    (==) (SetTotal x) (SetTotal y) = x == y
    (==) BlockedHint BlockedHint = True
    (==) Macro Macro = True
    (==) AllGuarded AllGuarded = True
    (==) (ConType x) (ConType y) = x == y
    (==) (NaturalPrimitive (x ** c)) (NaturalPrimitive (y ** c')) = x == y && sameConstructors c c'
    (==) _ _ = False

export
Show DefFlag where
  show Inline = "inline"
  show NoInline = "noinline"
  show Deprecate = "deprecate"
  show Invertible = "invertible"
  show Overloadable = "overloadable"
  show TCInline = "tcinline"
  show (SetTotal x) = show x
  show BlockedHint = "blockedhint"
  show Macro = "macro"
  show AllGuarded = "allguarded"
  show (ConType ci) = "contype " ++ show ci
  show (NaturalPrimitive (x ** _)) = "natural " ++ show x

public export
record SCCall where
     constructor MkSCCall
     fnCall : Name -- Function called
     fnArgs : Matrix SizeChange
        -- relationship to arguments of calling function; argument position
        -- (in the calling function), and how its size changed in the call.
        -- 'Nothing' if it's not related to any of the calling function's
        -- arguments
     fnLoc : FC

export
Show SCCall where
  show c = show (fnCall c) ++ ": " ++ show (fnArgs c)

export
Eq SCCall where
  x == y = fnCall x == fnCall y && fnArgs x == fnArgs y

||| Whether a definition's type computes a type: past its arguments, a
||| universe, or a name whose definition computes one.
public export
data TypeComputing = ComputesAType | ComputesNoType

||| Whether a definition is an implementation: its type, past its
||| arguments, an interface's, the record type declared with a unique
||| search.
public export
data Implementing = Implementation | NoImplementation

||| What a definition belongs to: itself; or, for a case, with or nested
||| block, the position of what it was made in elaborating, through every
||| block between: a definition's, or the position of their own a
||| parameters block's types are checked at, where nothing is defined, so
||| a block made there is part of no other definition. Decided where the
||| block is made (`Context.blockOwner`), when the position it is made at is
||| known by its entry, and written with the block as a reference, so no
||| reader climbs a block's parents by name. Idris checks a block as part
||| of the definition it belongs to.
public export
data Belonging = OwnDefinition | BlockOf Name

||| Whether Idris proved that every call of a definition ends: its
||| termination check's verdict, which follows everything the definition
||| calls, so unfolding only such definitions ends.
public export
data Ending = ProvedToEnd | NotProvedToEnd

public export
record GlobalDef where
  constructor MkGlobalDef
  location : FC
  fullname : Name -- original unresolved name
  ||| Decoded where the definition is, read from a TTC or not: nearly every
  ||| lookup of a definition reads its type, most many times over.
  type : ClosedTerm
  eraseArgs : NatSet -- which argument positions to erase at runtime
  safeErase : NatSet -- which argument positions are safe to assume
                       -- erasable without 'dotting', because their types
                       -- are collapsible relative to non-erased arguments
  specArgs : NatSet -- arguments to specialise by
  inferrable : NatSet -- arguments which can be inferred from elsewhere in the type
  multiplicity : RigCount
  localVars : Scope -- environment name is defined in
  visibility : WithDefault Visibility Private
  totality : Totality
  isEscapeHatch : Bool
  flags : List DefFlag
  refersToM : Maybe (NameMap Bool)
  invertible : Bool -- for an ordinary definition, is it invertible in unification
  noCycles : Bool -- for metavariables, whether they can be cyclic (this
                  -- would only be allowed when using a metavariable as a
                  -- placeholder for a yet to be elaborated arguments, but
                  -- not for implicits because that'd indicate failing the
                  -- occurs check)
  linearChecked : Bool -- Flag whether we've already checked its linearity
  definition : Def
  sizeChange : List SCCall
  belongsTo : Belonging

export
getDefNameType : GlobalDef -> NameType
getDefNameType = fromMaybe Func . defNameType . definition

export
refersTo : GlobalDef -> NameMap Bool
refersTo def = maybe empty id (refersToM def)


export
findSetTotal : List DefFlag -> Maybe TotalReq
findSetTotal [] = Nothing
findSetTotal (SetTotal t :: _) = Just t
findSetTotal (_ :: xs) = findSetTotal xs

%prefix_record_projections off

||| A module as the session numbers it the first time it finds it (its file
||| searched for, its build begun): every table the session keeps of the
||| modules' files, and every context's names of a module's file, address
||| the module by this number, so no reader after that compares the
||| module's name.
public export
record ModuleNumber where
  constructor MkModuleNumber
  number : Int

%prefix_record_projections on

-- A context entry. If it's never been looked up, we haven't decoded the
-- binary blob yet, so decode it first time. A coded entry carries the full
-- name its TTC keys it by, its definition's `fullname`, so naming it decodes
-- nothing.
public export
data ContextEntry : Type where
     Coded : ModuleNumber -> -- the module whose file holds it
             Name -> -- the full name its TTC keys it by
             FileTables -> -- the tables of that file
             Binary -> -- its bytes there
             ContextEntry
     Decoded : GlobalDef -> ContextEntry

||| What a context holds at a position it made: the name the position was
||| claimed for, while nothing is defined there (a declaration whose type is
||| being checked, which the blocks in that type are named by), or its
||| entry. Claiming writes the name, so a position a restored context hands
||| out again holds nothing of what was defined there before.
||| Label for the session's tally of the work elaboration does.
export
data Tally : Type where

||| The work elaboration has done in a session, each count kept where the
||| work is done (`Context.countWork`), which the frontend's timing reports
||| for the scaling fixtures to hold to a law: the searches the solver ran
||| (each a goal tried against its hints, Core.Unify's search), the case
||| trees built to find a definition's missing cases, the types decoded
||| from TTCs (each where its definition is, `TTC.readGlobal`), the walks
||| of a definition's case tree the evaluator began (`Eval.defRun`,
||| `Eval.entryRun`), and the work of joining sets of postponed constraints,
||| the constraints a join compares or copies (`Unify.union`: one per join,
||| since two sets never share a constraint).
public export
record WorkDone where
  constructor MkWorkDone
  searches : Nat
  coverageTrees : Nat
  typeDecodes : Nat
  definitionRuns : Nat
  constraintJoinWork : Nat

public export
data ContextSlot : Type where
     ClaimedFor : Name -> ContextSlot
     HoldsEntry : ContextEntry -> ContextSlot

public export
data PossibleName : Type where
     Direct : Name -> Int -> PossibleName -- full name and resolved name id
     Alias : Name -> -- aliased name (from "import as")
             Name -> Int -> -- real full name and resolved name, as above
             PossibleName

public export
data UConstraint : Type where
     ULE : Name -> Name -> UConstraint
     ULT : Name -> Name -> UConstraint

export
Eq UConstraint where
  ULE x y == ULE x' y' = x == x' && y == y'
  ULT x y == ULT x' y' = x == x' && y == y'
  _ == _ = False

export
Ord UConstraint where
  compare (ULE {}) (ULT {}) = LT
  compare (ULT {}) (ULE {}) = GT
  compare (ULE x y) (ULE x' y')
      = case compare x x' of
             EQ => compare y y'
             t => t
  compare (ULT x y) (ULT x' y')
      = case compare x x' of
             EQ => compare y y'
             t => t

||| Which definitions a context's lookups return: every one, or only those
||| that always reduce, as a context cleared for comparing terms shows them
||| (`clearDefs`).
public export
data LookupScope = ReturnsEvery | ReturnsReducing

||| What walking an unimported module yields: its definitions and the walks of
||| any further unimported modules it reaches. Returning this value instead of
||| closing over the context's `IORef Unimported` keeps `Unimported` acyclic.
public export
data WalkedModule : Type where
  MkWalkedModule : (definitions : List (Name, ContextEntry)) ->
                   (reached : List (Namespace, IO WalkedModule)) ->
                   WalkedModule

-- A module that a module the context imports imports, and that no import of
-- the context reads: the walk that reads its definitions, until it is walked.
data UnimportedModule = Unwalked (IO WalkedModule) | Walked

||| What a context reaches without importing it: each such module, by its
||| namespace, and the definitions of those walked, by full name, as their
||| files hold them until a lookup decodes one, then decoded in this context
||| with what the termination check found of it. A public export definition
||| of an import may reduce through the definitions of the modules that
||| import imports privately, and may call into any of them; the elaborator
||| and the termination check meet those here. None is in the indexed
||| context: no branch that backtracks forgets one, and no name of a file is
||| resolved to an index a restored context hands out again (`resolvedIn`).
export
record Unimported where
  constructor MkUnimported
  modules : SortedMap Namespace UnimportedModule
  definitions : NameMap ContextEntry

export
noneUnimported : Unimported
noneUnimported = MkUnimported empty empty

||| Reaches a module, with the walk that reads it, unless it is reached
||| already.
export
reachUnimported : Namespace -> (walk : IO WalkedModule) -> Unimported -> Unimported
reachUnimported ns walk u
    = case lookup ns u.modules of
           Nothing => { modules $= insert ns (Unwalked walk) } u
           Just _ => u

||| The context imports the module, so its definitions are the context's own.
export
importedHere : Namespace -> Unimported -> Unimported
importedHere ns = { modules $= delete ns }

||| The walk of the nearest module reached and not walked whose namespace
||| holds the given one (the namespace itself first, then each that encloses
||| it), with that module counted walked.
export
takeUnwalked : Namespace -> Unimported -> Maybe (IO WalkedModule, Unimported)
takeUnwalked ns u = go (allParents ns)
  where
    go : List Namespace -> Maybe (IO WalkedModule, Unimported)
    go [] = Nothing
    go (p :: ps)
        = case lookup p u.modules of
               Just (Unwalked walk) => Just (walk, { modules $= insert p Walked } u)
               _ => go ps

||| The walks of every module reached and not walked, with each counted
||| walked, in the order of the modules' content: of two that define one
||| name, the one walked first keeps it, the same in every session.
export
takeAllUnwalked : Unimported -> (List (IO WalkedModule), Unimported)
takeAllUnwalked u
    = let unwalked = sortBy (\x, y => contentOrder (fst x) (fst y))
                       (mapMaybe walkOf (SortedMap.toList u.modules)) in
          (map snd unwalked, { modules $= \ms => foldl walked ms unwalked } u)
  where
    walkOf : (Namespace, UnimportedModule) -> Maybe (Namespace, IO WalkedModule)
    walkOf (ns, Unwalked walk) = Just (ns, walk)
    walkOf (ns, Walked) = Nothing

    walked : SortedMap Namespace UnimportedModule -> (Namespace, IO WalkedModule) ->
             SortedMap Namespace UnimportedModule
    walked ms (ns, _) = insert ns Walked ms

||| Adds the definitions of a module walked, each by its full name; a name
||| held already keeps what it holds.
export
addWalked : List (Name, ContextEntry) -> Unimported -> Unimported
addWalked defs = { definitions $= \ds => foldl add ds defs }
  where
    add : NameMap ContextEntry -> (Name, ContextEntry) -> NameMap ContextEntry
    add ds (n, entry) = maybe (insert n entry ds) (const ds) (lookup n ds)

||| Applies the result of walking an unimported module: installs its
||| definitions and registers any further unimported modules it reached.
export
applyWalked : WalkedModule -> Unimported -> Unimported
applyWalked (MkWalkedModule defs reached) u
    = foldl (\acc, (ns, w) => reachUnimported ns w acc) (addWalked defs u) reached

export
unimportedEntry : Name -> Unimported -> Maybe ContextEntry
unimportedEntry n u = lookup n u.definitions

||| A definition of a module walked, as this context decoded it, with what
||| the termination check found of it.
export
decodedUnimported : Name -> GlobalDef -> Unimported -> Unimported
decodedUnimported n def = { definitions $= insert n (Decoded def) }

fnvOffset : Bits64
fnvOffset = 14695981039346656037

fnvPrime : Bits64
fnvPrime = 1099511628211

mixWord : Bits64 -> Bits64 -> Bits64
mixWord h x = (xor h x) * fnvPrime

mixInt : Bits64 -> Int -> Bits64
mixInt h x = mixWord h (cast x)

avalanche64 : Bits64 -> Bits64
avalanche64 h0 =
  let h1 = (xor h0 (shiftR h0 33)) * 0xff51afd7ed558ccd
      h2 = (xor h1 (shiftR h1 33)) * 0xc4ceb9fe1a85ec53
  in xor h2 (shiftR h2 33)

hashIdents : Bits64 -> List Ident -> Bits64
hashIdents h [] = h
hashIdents h (i :: is) = hashIdents (mixInt h (identId i)) is

hashUserName : Bits64 -> UserName -> Bits64
hashUserName h (Basic i) = mixInt (mixWord h 0) (identId i)
hashUserName h (Field i) = mixInt (mixWord h 2) (identId i)
hashUserName h Underscore = mixWord h 3

-- Matches `Eq Name` structurally: `DN _ n` ignores its display identifier.
hashNameAcc : Bits64 -> Name -> Bits64
hashNameAcc h (NS ns n) = hashIdents (hashNameAcc (mixWord h 0) n) (unsafeUnfoldNamespace ns)
hashNameAcc h (UN un) = hashUserName (mixWord h 1) un
hashNameAcc h (MN i y) = mixInt (mixInt (mixWord h 2) y) (identId i)
hashNameAcc h (PV n y) = mixInt (hashNameAcc (mixWord h 3) n) y
hashNameAcc h (DN _ n) = hashNameAcc (mixWord h 4) n
hashNameAcc h (Nested (a, b) n) = mixInt (mixInt (hashNameAcc (mixWord h 6) n) a) b
hashNameAcc h (CaseBlock owner ord) = mixWord (hashNameAcc (mixWord h 7) owner) (cast ord)
hashNameAcc h (WithBlock owner ord) = mixWord (hashNameAcc (mixWord h 8) owner) (cast ord)
hashNameAcc h (Resolved i) = mixInt (mixWord h 9) i

||| Hash of a `Name` over its interned integer identifier ids and structure,
||| consistent with `Eq Name`.
export
hashName : Name -> Bits64
hashName n = avalanche64 (hashNameAcc fnvOffset n)

baseBucket : Bits64 -> Int -> Int
baseBucket h mask = cast {from = Bits64, to = Int} (h .&. cast {from = Int, to = Bits64} mask)

%prefix_record_projections off

record ResolvedEntry where
  constructor MkResolvedEntry
  entryHash : Bits64
  entryName : Name
  entryIdx : Int

record ResolvedTable where
  constructor MkResolvedTable
  tblCap : Int
  tblMask : Int
  tblLimit : Int
  tblUsed : Int
  tblHwm : Int
  tblSlots : IOArray ResolvedEntry

%prefix_record_projections on

||| Monotonic open-addressed flat hash table of top-level `(Name -> Int)`
||| bindings. Entries are append-only while `Context.baseWatermark == tblHwm`:
||| older snapshots see only entries with `entryIdx < snapshot.baseWatermark`
||| and never observe later writes; branched or post-rollback writes stay in
||| `Context.overlayResolved`.
export
record BaseResolved where
  constructor MkBaseResolved
  state : IORef ResolvedTable

data BaseProbe = BaseHit Int | BaseEmpty Int | BaseFull

data ProbeStep = PSHit Int | PSEmpty Int | PSFull | PSMore Int Int

-- Static structural bound for `Int`-counted hash-table loops: keeps all table
-- probes and rehashes `%default total` with zero `TBig` (`Nat`) arithmetic and
-- zero runtime allocation on the probing hot path.
data ProbeFuel = PFZ | PFS ProbeFuel

mkPFuel : Nat -> ProbeFuel
mkPFuel Z = PFZ
mkPFuel (S k) = PFS (mkPFuel k)

pf256 : ProbeFuel
pf256 = mkPFuel 256

mkPRamp : Nat -> ProbeFuel -> List ProbeFuel
mkPRamp Z _ = []
mkPRamp (S k) f = f :: mkPRamp k (PFS f)

pfRamp22 : List ProbeFuel
pfRamp22 = mkPRamp 22 PFZ

probeLeaf : ProbeFuel -> IOArray ResolvedEntry -> Int -> Bits64 -> Name -> Int -> Int -> IO ProbeStep
probeLeaf PFZ _ _ _ _ idx rem = pure (PSMore idx rem)
probeLeaf (PFS k) slots mask h n idx rem =
  if rem <= 0
     then pure PSFull
     else do
       Nothing <- readArray slots idx
         | Just e =>
             if e.entryHash == h && e.entryName == n
                then pure (PSHit e.entryIdx)
                else probeLeaf k slots mask h n ((idx + 1) .&. mask) (rem - 1)
       pure (PSEmpty idx)

probeBin : ProbeFuel -> IOArray ResolvedEntry -> Int -> Bits64 -> Name -> Int -> Int -> IO ProbeStep
probeBin PFZ slots mask h n idx rem = probeLeaf pf256 slots mask h n idx rem
probeBin (PFS k) slots mask h n idx rem = do
  PSMore idx1 rem1 <- probeBin k slots mask h n idx rem
    | done => pure done
  probeBin k slots mask h n idx1 rem1

probeExp : List ProbeFuel -> IOArray ResolvedEntry -> Int -> Bits64 -> Name -> Int -> Int -> IO BaseProbe
probeExp [] _ _ _ _ _ _ = pure BaseFull
probeExp (f :: fs) slots mask h n idx rem =
  case !(probeBin f slots mask h n idx rem) of
    PSHit i => pure (BaseHit i)
    PSEmpty s => pure (BaseEmpty s)
    PSFull => pure BaseFull
    PSMore idx1 rem1 => probeExp fs slots mask h n idx1 rem1

probeBase : IOArray ResolvedEntry -> Int -> Bits64 -> Name -> Int -> Int -> IO BaseProbe
probeBase slots mask h n idx rem =
  case !(probeLeaf pf256 slots mask h n idx rem) of
    PSHit i => pure (BaseHit i)
    PSEmpty s => pure (BaseEmpty s)
    PSFull => pure BaseFull
    PSMore idx1 rem1 => probeExp pfRamp22 slots mask h n idx1 rem1

data PlaceStep = PlaceDone | PlaceMore Int Int

placeLeaf : ProbeFuel -> IOArray ResolvedEntry -> Int -> ResolvedEntry -> Int -> Int -> IO PlaceStep
placeLeaf PFZ _ _ _ idx rem = pure (PlaceMore idx rem)
placeLeaf (PFS k) dst mask e idx rem =
  if rem <= 0
     then pure PlaceDone
     else do
       Nothing <- readArray dst idx
         | Just _ => placeLeaf k dst mask e ((idx + 1) .&. mask) (rem - 1)
       ignore (writeArray dst idx e)
       pure PlaceDone

placeBin : ProbeFuel -> IOArray ResolvedEntry -> Int -> ResolvedEntry -> Int -> Int -> IO PlaceStep
placeBin PFZ dst mask e idx rem = placeLeaf pf256 dst mask e idx rem
placeBin (PFS k) dst mask e idx rem = do
  PlaceMore idx1 rem1 <- placeBin k dst mask e idx rem
    | PlaceDone => pure PlaceDone
  placeBin k dst mask e idx1 rem1

placeExp : List ProbeFuel -> IOArray ResolvedEntry -> Int -> ResolvedEntry -> Int -> Int -> IO ()
placeExp [] _ _ _ _ _ = pure ()
placeExp (f :: fs) dst mask e idx rem =
  case !(placeBin f dst mask e idx rem) of
    PlaceDone => pure ()
    PlaceMore idx1 rem1 => placeExp fs dst mask e idx1 rem1

placeBaseFresh : IOArray ResolvedEntry -> Int -> ResolvedEntry -> Int -> Int -> IO ()
placeBaseFresh dst mask e idx rem =
  case !(placeLeaf pf256 dst mask e idx rem) of
    PlaceDone => pure ()
    PlaceMore idx1 rem1 => placeExp pfRamp22 dst mask e idx1 rem1

rehashBase : ResolvedTable -> IO ResolvedTable
rehashBase tbl = do
  let newCap = tbl.tblCap * 2
  let newMask = newCap - 1
  let newLimit = tbl.tblLimit * 2
  newSlots <- newArray newCap
  copyExp pfRamp22 tbl.tblSlots newSlots newMask newCap 0 tbl.tblCap
  pure (MkResolvedTable newCap newMask newLimit tbl.tblUsed tbl.tblHwm newSlots)
  where
    copyLeaf : ProbeFuel -> IOArray ResolvedEntry -> IOArray ResolvedEntry -> Int -> Int -> Int -> Int -> IO PlaceStep
    copyLeaf PFZ _ _ _ _ i rem = pure (PlaceMore i rem)
    copyLeaf (PFS k) src dst mask capInt i rem =
      if rem <= 0
         then pure PlaceDone
         else do
           Just e <- readArray src i
             | Nothing => copyLeaf k src dst mask capInt (i + 1) (rem - 1)
           placeBaseFresh dst mask e (baseBucket e.entryHash mask) capInt
           copyLeaf k src dst mask capInt (i + 1) (rem - 1)

    copyBin : ProbeFuel -> IOArray ResolvedEntry -> IOArray ResolvedEntry -> Int -> Int -> Int -> Int -> IO PlaceStep
    copyBin PFZ src dst mask capInt i rem = copyLeaf pf256 src dst mask capInt i rem
    copyBin (PFS k) src dst mask capInt i rem = do
      PlaceMore i1 rem1 <- copyBin k src dst mask capInt i rem
        | PlaceDone => pure PlaceDone
      copyBin k src dst mask capInt i1 rem1

    copyExp : List ProbeFuel -> IOArray ResolvedEntry -> IOArray ResolvedEntry -> Int -> Int -> Int -> Int -> IO ()
    copyExp [] _ _ _ _ _ _ = pure ()
    copyExp (f :: fs) src dst mask capInt i rem =
      case !(copyBin f src dst mask capInt i rem) of
        PlaceDone => pure ()
        PlaceMore i1 rem1 => copyExp fs src dst mask capInt i1 rem1

initResolvedCap : Int
initResolvedCap = 2048

initResolvedLimit : Int
initResolvedLimit = 1280

export
newBaseResolved : IO BaseResolved
newBaseResolved = do
  slots <- newArray initResolvedCap
  ref <- newIORef (MkResolvedTable initResolvedCap (initResolvedCap - 1) initResolvedLimit 0 0 slots)
  pure (MkBaseResolved ref)

export
baseLookupHashed : BaseResolved -> Bits64 -> Name -> Int -> IO (Maybe Int)
baseLookupHashed (MkBaseResolved ref) h n watermark =
  if watermark <= 0
     then pure Nothing
     else do
       tbl <- readIORef ref
       case !(probeBase tbl.tblSlots tbl.tblMask h n (baseBucket h tbl.tblMask) tbl.tblCap) of
         BaseHit idx => pure (if idx < watermark then Just idx else Nothing)
         _ => pure Nothing

export
baseLookup : BaseResolved -> Name -> Int -> IO (Maybe Int)
baseLookup br n watermark =
  if watermark <= 0
     then pure Nothing
     else baseLookupHashed br (hashName n) n watermark

-- Monotonically insert `(h, n, idx)` into `BaseResolved` when `watermark`
-- equals the table's high-water mark, `idx >= tblHwm`, and `n` is absent.
-- Returns `True` iff inserted (caller advances `baseWatermark := idx + 1`);
-- otherwise leaves `BaseResolved` untouched (caller inserts into overlay).
export
baseTryInsert : BaseResolved -> Bits64 -> Name -> Int -> Int -> IO Bool
baseTryInsert (MkBaseResolved ref) h n idx watermark = do
  tbl <- readIORef ref
  if watermark /= tbl.tblHwm || idx < tbl.tblHwm
     then pure False
     else do
       case !(probeBase tbl.tblSlots tbl.tblMask h n (baseBucket h tbl.tblMask) tbl.tblCap) of
         BaseHit _ => pure False
         BaseEmpty slot => do
           if tbl.tblUsed < tbl.tblLimit
              then do
                ignore (writeArray tbl.tblSlots slot (MkResolvedEntry h n idx))
                writeIORef ref ({ tblUsed := tbl.tblUsed + 1, tblHwm := idx + 1 } tbl)
              else do
                grown <- rehashBase tbl
                placeBaseFresh grown.tblSlots grown.tblMask (MkResolvedEntry h n idx)
                               (baseBucket h grown.tblMask) grown.tblCap
                writeIORef ref ({ tblUsed := grown.tblUsed + 1, tblHwm := idx + 1 } grown)
           pure True
         BaseFull => do
           grown <- rehashBase tbl
           placeBaseFresh grown.tblSlots grown.tblMask (MkResolvedEntry h n idx)
                          (baseBucket h grown.tblMask) grown.tblCap
           writeIORef ref ({ tblUsed := grown.tblUsed + 1, tblHwm := idx + 1 } grown)
           pure True

-- Promote non-shadowed entries from a committing top-level branch overlay
-- into `BaseResolved` when `watermark == tblHwm`, keeping `overlayResolved`
-- empty on the common path after `commit`.
export
baseCommitOverlay : BaseResolved -> Int -> Int -> NameMap Int -> IO (Int, NameMap Int)
baseCommitOverlay (MkBaseResolved ref) watermark nextIdx overlay = do
  tbl <- readIORef ref
  if watermark /= tbl.tblHwm || nextIdx < tbl.tblHwm
     then pure (watermark, overlay)
     else do
       let oldHwm = tbl.tblHwm
       (tbl', remOverlay) <- promoteAll oldHwm tbl NameMap.empty (NameMap.toList overlay)
       writeIORef ref ({ tblHwm := nextIdx } tbl')
       pure (nextIdx, remOverlay)
  where
    promoteAll : Int -> ResolvedTable -> NameMap Int -> List (Name, Int) -> IO (ResolvedTable, NameMap Int)
    promoteAll _ cur rem [] = pure (cur, rem)
    promoteAll oldHwm cur rem ((k, i) :: rest) =
      if i < oldHwm
         then promoteAll oldHwm cur (insert k i rem) rest
         else do
           let h = hashName k
           case !(probeBase cur.tblSlots cur.tblMask h k (baseBucket h cur.tblMask) cur.tblCap) of
             BaseHit _ => promoteAll oldHwm cur (insert k i rem) rest
             BaseEmpty slot =>
               if cur.tblUsed < cur.tblLimit
                  then do
                    ignore (writeArray cur.tblSlots slot (MkResolvedEntry h k i))
                    promoteAll oldHwm ({ tblUsed := cur.tblUsed + 1 } cur) rem rest
                  else do
                    grown <- rehashBase cur
                    placeBaseFresh grown.tblSlots grown.tblMask (MkResolvedEntry h k i)
                                   (baseBucket h grown.tblMask) grown.tblCap
                    promoteAll oldHwm ({ tblUsed := grown.tblUsed + 1 } grown) rem rest
             BaseFull => do
               grown <- rehashBase cur
               placeBaseFresh grown.tblSlots grown.tblMask (MkResolvedEntry h k i)
                              (baseBucket h grown.tblMask) grown.tblCap
               promoteAll oldHwm ({ tblUsed := grown.tblUsed + 1 } grown) rem rest

-- All the GlobalDefs. We can only have one context, because name references
-- point at locations in here, and if we have more than one the indices won't
-- match up. So, this isn't polymorphic.
public export
record Context where
    constructor MkContext
    firstEntry : Int -- First entry in the current source file
    nextEntry : Int
    -- Map from full name to its position in the context
    resolvedAs : NameMap Int
    -- Two-tier O(1) index for `Core` name resolution: monotonic flat hash
    -- table up to `baseWatermark`, shadowed by `overlayResolved` for branched
    -- or post-rollback entries.
    baseResolved : BaseResolved
    baseWatermark : Int
    overlayResolved : NameMap Int
    -- Map from usernames to all the possible names in all namespaces
    possibles : UserNameMap (List PossibleName)
    -- Each position's slot (`ContextSlot`), indexed by Int. Its size is the
    -- high-water mark of nextEntry: restoring a saved Defs rolls nextEntry
    -- back while the table keeps its slots, and the indices from there on
    -- are handed out again.
    content : WorldArray ContextSlot
    -- Branching depth, in a backtracking elaborator. 0 is top level; at lower
    -- levels we need to stage updates rather than add directly to the
    -- 'content' store
    branchDepth : Int
    -- Things which we're going to add, if this branch succeeds
    staging : IntMap ContextEntry

    -- Namespaces which are visible (i.e. have been imported), each once
    -- however often it is imported, so that a namespace is asked of them
    -- once for each namespace it is nested in (`isVisible`), never by a
    -- walk of them.
    -- This only matters during evaluation and type checking, to control
    -- access in a program - in all other cases, we'll assume everything is
    -- visible
    visibleNS : SortedMap Namespace ()
    lookupReturns : LookupScope
    hidden : NameMap () -- Never return these
    uconstraints : List UConstraint
    -- The session's identifiers. One table holds every identifier a
    -- process meets, so it is shared by every context the process makes
    -- (a reload, a branch that backtracks) and never rebuilt.
    idents : Ref Interned Idents
    -- The work the session's elaboration has done, shared by every context
    -- the session makes, as `idents` is: work done stays done, so no
    -- restore of a saved context rolls it back.
    workDone : Ref Tally WorkDone
    -- The names of each module's file as this context resolves them, by the
    -- module's dense sequential number: at a name's number in the file's
    -- table, its entry here once the context holds the name. A context made
    -- from this one (a branch, a saved one restored) shares it: a name a file
    -- holds is given its entry where the module that defines it is read,
    -- before any branch, so the entry stays that name's.
    resolvedIn : WorldArray (IOArray Name)
    -- What the context reaches without importing it (`Unimported`), shared
    -- by every context made from this one, as `resolvedIn` is: what one of
    -- them reads of a module it reaches is a fact of the module, which no
    -- restore of a context undoes.
    unimported : IORef Unimported

%name Context gam
