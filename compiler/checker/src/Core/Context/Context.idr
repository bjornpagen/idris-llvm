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
import public Core.Trace
import public Core.WithData

import public Algebra.SizeChange

import Data.IOArray
import Data.IORef
import Data.List1
import Data.SortedMap
import Data.String
import public Hash.KT128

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
        | SolvedSearch

-- Both kinds substitute their solution. Only a unification hole can be
-- assigned again. Search has already committed to a dictionary.
public export
isSolution : HoleInfo -> Bool
isSolution NotHole = False
isSolution _ = True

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
data HoleOrigin = Inference | ImplicitBinder | WrittenGoal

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
||| tree, and its clauses as checked, in their order, whose index a leaf of
||| the tree (`STerm`) names (none for a definition with no clauses): each
||| left- and right-hand side with the names in its environment, in full (not
||| erased). Live while the current
||| module elaborates the definition, each clause whole, with what its
||| left-hand side leaves to unification, so the tree can be built from
||| the clauses again once the linearity check has decided their lets (a
||| case block's are decided after its tree is built); stored once it is
||| read from a TTC, every term a root of the definition's one arena. A
||| file holds the clauses of a case block alone: they show the block, and
||| the size changes of the definition it stands in are found in them; no
||| other stored definition has any to give (`clausesOf`).
||| Never a mix: a stored definition holds no live tree, a live one no root.
public export
data Body : Scoped where
    -- The enclosing expression determines the quantities of a case block.
    -- Until it is used computationally, keep the original clauses to check.
    PendingCase : CaseTree args -> List Clause -> Body args
    LiveBody : CaseTree args -> List Clause -> Body args
    StoredBody : StoredTree args -> Maybe (List (vs : Scope ** (Env Root vs, Root vs, Root vs))) ->
                 Body args
    -- Pure, IORef-free frozen case tree for CheckedWorld (zero session slots, zero lazy caches).
    FrozenBody : CaseTree' Root args -> Maybe (List (vs : Scope ** (Env Root vs, Root vs, Root vs))) ->
                 Body args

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
           HoleOrigin ->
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
      showBody (PendingCase ct _) = show ct
      showBody (LiveBody ct _) = show ct
      showBody (StoredBody ct _) = showTree showRoot ct.roots
      showBody (FrozenBody ct _) = showTree showRoot ct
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
  show (Hole _ ImplicitBinder) = "Hole [impl]"
  show (Hole _ WrittenGoal) = "Goal"
  show (Hole _ Inference) = "Hole"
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
Eq SCCall where
  x == y = fnCall x == fnCall y && fnArgs x == fnArgs y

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

public export
record GlobalDef where
  constructor MkGlobalDef
  location : FC
  fullname : Name -- original unresolved name
  ||| Decoded where the definition is, read from a TTC or not: nearly every
  ||| lookup of a definition reads its type, most many times over.
  type : ClosedTerm
  eraseArgs : NatSet -- which argument positions to erase at runtime
  specArgs : NatSet -- arguments to specialise by
  multiplicity : RigCount
  localVars : Scope -- environment name is defined in
  visibility : WithDefault Visibility Private
  totality : Totality
  isEscapeHatch : Bool
  flags : List DefFlag
  ||| One entry per dependency, including names used only by patterns.
  refersToM : Maybe (List (Name, RefUse))
  invertible : Bool -- for an ordinary definition, is it invertible in unification
  noCycles : Bool -- for metavariables, whether they can be cyclic (this
                  -- would only be allowed when using a metavariable as a
                  -- placeholder for a yet to be elaborated arguments, but
                  -- not for implicits because that'd indicate failing the
                  -- occurs check)
  definition : Def
  sizeChange : List SCCall
  belongsTo : Belonging

export
getDefNameType : GlobalDef -> NameType
getDefNameType = fromMaybe Func . defNameType . definition

export
refersTo : GlobalDef -> List (Name, RefUse)
refersTo def = fromMaybe [] (refersToM def)

||| Only right-hand sides outside `assert_total` create call obligations.
export
unasserted : GlobalDef -> List Name
unasserted def = mapMaybe (\(n, use) => if use == LeafUse || use == BothUses then Just n else Nothing) (refersTo def)

export
findSetTotal : List DefFlag -> Maybe TotalReq
findSetTotal [] = Nothing
findSetTotal (SetTotal t :: _) = Just t
findSetTotal (_ :: xs) = findSetTotal xs

%prefix_record_projections off

||| The number addresses session tables. Only the name travels with a definition.
public export
record ModuleNumber where
  constructor MkModuleNumber
  number : Int
  moduleName : ModuleIdent

%prefix_record_projections on

-- Only local definitions have no producer. Both caches store the same read.
public export
LoadedDef : Type
LoadedDef = ((ModuleIdent, Digest), GlobalDef)

||| One origin per checked file body, shared by all its imports. Only the
||| immediate full names read from a function may outlive the reading
||| context. Within this image each length-prefixed row has its own start.
public export
record FileOrigin where
  constructor MkFileOrigin
  codedModule : ModuleNumber
  codedDigest : Digest
  codedTables : FileTables
  codedRefs : IORef (IntMap (List Name))

public export
data ContextEntry = Coded FileOrigin Name Binary
                  | Decoded (Either GlobalDef LoadedDef)

||| What a context holds at a position it made: the name the position was
||| claimed for, while nothing is defined there (a declaration whose type is
||| being checked, which the blocks in that type are named by), or its
||| entry.
public export
data ContextSlot : Type where
     ClaimedFor : Name -> ContextSlot
     HoldsEntry : ContextEntry -> ContextSlot

||| A name a source may write for an entry: the name as spelled (the entry's
||| own full name, or an alias of it, from "import as"), the entry's full
||| name, and its position.
public export
record PossibleName where
  constructor MkPossibleName
  spelled : Name
  named : Name
  position : Int

||| Which definitions a context's lookups return: every one, or only those
||| that always reduce, as a cleared comparison shows them.
public export
data LookupScope = ReturnsEvery | ReturnsReducing

public export
Eq LookupScope where
  ReturnsEvery == ReturnsEvery = True
  ReturnsReducing == ReturnsReducing = True
  _ == _ = False

public export
data LookupVisibility = SkipHidden | IncludeHidden

public export
Eq LookupVisibility where
  SkipHidden == SkipHidden = True
  IncludeHidden == IncludeHidden = True
  _ == _ = False

||| Portable hint observation (full name, mode flag, hidden state, and revision).
||| Process-local `Resolved Int` handles are never stored here.
public export
record ObservedHint where
  constructor MkObservedHint
  hintName   : Name
  hintFlag   : Bool
  hintHidden : Bool
  hintRev    : Int

public export
Eq ObservedHint where
  a == b = a.hintName == b.hintName && a.hintFlag == b.hintFlag
           && a.hintHidden == b.hintHidden && a.hintRev == b.hintRev

public export
Ord ObservedHint where
  compare a b = compare (a.hintName, a.hintFlag, a.hintHidden, a.hintRev)
                        (b.hintName, b.hintFlag, b.hintHidden, b.hintRev)

||| Distinct outcome of checking visibility in the active namespace search context,
||| keeping unavailable/invisible distinct from absent.
public export
data VisibilityOutcome = VisAllowed | VisInvisible (Maybe Namespace)

public export
Eq VisibilityOutcome where
  VisAllowed == VisAllowed = True
  VisInvisible a == VisInvisible b = a == b
  _ == _ = False

||| What walking an unimported module yields: its definitions and the walks of
||| any further unimported modules it reaches. Returning this value instead of
||| closing over the context's `IORef Unimported` keeps `Unimported` acyclic.
public export
data WalkedModule : Type where
  MkWalkedModule : (definitions : List (Name, ContextEntry)) ->
                   (reached : List (Namespace, IO WalkedModule)) ->
                   WalkedModule

-- A module that a module the context imports imports, and that no import of
-- the context reads: the walk that reads its definitions, until none is
-- needed, since it is walked or the context imports it after all.
data UnimportedModule = Unwalked (IO WalkedModule) | Walked

||| What a context reaches without importing it: each such module, by its
||| namespace, beside each the context imports, with nothing left to walk,
||| and the definitions of those walked, by full name, as their
||| files hold them until a lookup decodes one, then decoded in this context
||| with what the termination check found of it. A public export definition
||| of an import may reduce through the definitions of the modules that
||| import imports privately, and may call into any of them; the elaborator
||| and the termination check meet those here. None is in the indexed
||| context: no branch that backtracks forgets one.
public export
record Unimported where
  constructor MkUnimported
  modules : SortedMap Namespace UnimportedModule
  definitions : NameMap ContextEntry
  ||| Other modules' definitions, imported or not, found to refer, however
  ||| far, only to given definitions of other modules, so to no type of the
  ||| checked one. None is known once that gives what another declared.
  apart : Maybe (NameMap ())

export
noneUnimported : Unimported
noneUnimported = MkUnimported empty empty (Just empty)

||| Reaches a module, with the walk that reads it, unless it is reached
||| already.
export
reachUnimported : Namespace -> (walk : IO WalkedModule) -> Unimported -> Unimported
reachUnimported ns walk u
    = case lookup ns u.modules of
           Nothing => { modules $= insert ns (Unwalked walk) } u
           Just _ => u

||| The context imports the module, so its definitions are the context's own,
||| and no import of another module reaches it again.
export
importedHere : Namespace -> Unimported -> Unimported
importedHere ns = { modules $= insert ns Walked }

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

||| Applies the result of walking an unimported module: installs its
||| definitions without replacing an existing one, and registers any
||| further unimported modules it reached.
export
applyWalked : WalkedModule -> Unimported -> Unimported
applyWalked (MkWalkedModule defs reached) u
    = let held = foldl (\ds, (n, entry) => NameMap.insertWith (\_, old => old) n entry ds) u.definitions defs in
      foldl (\acc, (ns, w) => reachUnimported ns w acc) ({ definitions := held } u) reached

export
unimportedEntry : Name -> Unimported -> Maybe ContextEntry
unimportedEntry n u = lookup n u.definitions

||| Opaque single-owner runtime identity of one initialized `Context` world
||| (`initCtxtS`), preserved across `branch`/`commit`/rollback inside one
||| world and strictly distinct across any two worlds (including forked
||| `ModuleFiles` reloads).
|||
||| Single-owner invariant: `Core` threads the linear `%World` token
||| sequentially with zero concurrency, so identity is tested in one
||| non-yielding `%World`-threaded `PrimIO` toggle on a freshly allocated cell.
export
data ContextWorld : Type where
  MkContextWorld : (cell : IORef Bool) -> ContextWorld

export
freshContextWorld : IO ContextWorld
freshContextWorld = MkContextWorld <$> newIORef False

export
sameContextWorldPrim : ContextWorld -> ContextWorld -> PrimIO Bool
sameContextWorldPrim (MkContextWorld r₁) (MkContextWorld r₂) w =
  let MkIORes prev w1 = toPrim (readIORef r₁) w
      MkIORes ()   w2 = toPrim (writeIORef r₁ (not prev)) w1
      MkIORes seen w3 = toPrim (readIORef r₂) w2
      MkIORes ()   w4 = toPrim (writeIORef r₁ prev) w3
  in MkIORes (seen == not prev) w4

||| Exact positive or negative query observation recorded during checking of a
||| declaration group against one immutable base context.
public export
data QueryRead : Type where
  ReadDefHit      : Name -> (owner : Maybe ModuleIdent) -> (digest : Maybe Digest) -> Visibility -> (slotRev : Int) -> QueryRead
  ReadDefMiss     : Name -> QueryRead
  ReadDefExcluded : LookupScope -> Name -> (owner : Maybe ModuleIdent) -> (digest : Maybe Digest) -> Visibility -> (slotRev : Int) -> QueryRead
  ReadNameSet     : LookupVisibility -> LookupScope -> Name -> List (Name, Visibility, Int) -> QueryRead
  ReadVisibleNS   : Namespace -> Bool -> QueryRead
  ReadVisibility  : (currentNS : Namespace) -> (nestedNS : List Namespace) -> (ownNS : Namespace) ->
                    Name -> VisibilityOutcome -> QueryRead
  ReadTypeHints   : Name -> List ObservedHint -> QueryRead
  ReadAutoHints   : List ObservedHint -> QueryRead
  ReadOpenHints   : List ObservedHint -> QueryRead
  ReadLocalHints  : List ObservedHint -> QueryRead

public export
record ReadLedger where
  constructor MkReadLedger
  reads : SnocList QueryRead

-- All the GlobalDefs. We can only have one context, because name references
-- point at locations in here, and if we have more than one the indices won't
-- match up. So, this isn't polymorphic.
public export
record Context where
    constructor MkContext
    firstEntry : Int -- First entry in the current source file
    -- The next position to claim, one count for every context made from this
    -- one: a position names one claim for as long as `content` lives, so what
    -- still holds a position of a trial taken back reaches no other claim.
    nextEntry : IORef Int
    -- Restoring a context restores exactly the names bound at that point.
    resolvedAs : NameMap Int
    -- Map from usernames to all the possible names in all namespaces
    possibles : UserNameMap (List PossibleName)
    -- Each position's slot (`ContextSlot`), below `nextEntry`.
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
    -- The session's identifiers. One table holds every identifier a
    -- process meets, so it is shared by every context the process makes
    -- (a reload, a branch that backtracks) and never rebuilt.
    idents : Ref Interned Idents
    -- The work the session's elaboration has done, shared by every context
    -- the session makes, as `idents` is: work done stays done, so no
    -- restore of a saved context rolls it back.
    sessionTrace : TimeTracer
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
    -- What the termination check found of the definitions `unimported` holds.
    -- It follows from what this context binds, so restoring a context
    -- restores it, where what was read of their files stays read.
    reachedVerdicts : NameMap Terminating
    -- Rollback-safe overrides for semantic updates to unimported definitions
    -- (never mutates the shared `IORef Unimported` across speculative branches).
    unimportedOverrides : NameMap (Either GlobalDef LoadedDef)
    -- Per-name non-recycled revision for unimported semantic updates and
    -- `reachedVerdicts` updates (rolls back with `Context`, like `slotRevs`).
    unimportedRevs : NameMap Int
    -- The modules the checked one imports or reaches, by their files, and
    -- the modules of the session whose files hold each name a user wrote.
    program : SortedMap ModuleIdent ()
    holders : NameMap (List ModuleIdent)
    -- Optional task-local ledger capturing exact positive and negative reads
    -- (Nothing in untracked runs so zero allocation occurs).
    readLog : Maybe (IORef ReadLedger)
    -- Opaque heap identity of this context world (preserved across branches of one world).
    world : ContextWorld
    -- Monotonic non-recycled write revision generator shared across branches and
    -- rollbacks (like `nextEntry`), so sibling trials writing the same slot
    -- never reuse a revision.
    nextWriteRev : IORef Int
    -- Per-slot revision of the last semantic write to each entry (rolls back
    -- with `Context`, so untouched slots remain reusable across branches).
    slotRevs : IntMap Int

%name Context gam
