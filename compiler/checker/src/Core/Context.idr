-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Context

import        Core.Case.CaseTree
import public Core.Context.Context
import public Core.Core
import        Core.Env
import public Core.Name
import        Core.Options
import public Core.Options.Log
import public Core.TT
import        Core.Binary.Checked
import        Core.Binary.Tables
import        Core.TT.Stored

import Hash.KT128
import Libraries.Utils.Binary
import System.Path

import Idris.Package.Types
import Idris.Syntax.Pragmas

import Control.Monad.Identity
import Data.DPair
import Data.Either
import Data.Fin
import Data.IOArray
import Data.List
import Data.List1
import Data.List.HasLength
import Data.SortedMap
import Data.String
import Data.Nat
import Libraries.Data.IntMap
import Libraries.Data.List.Extra
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Array.World
import Libraries.Data.UserNameMap
import Libraries.Data.VarSet
import Libraries.Data.WithDefault
import Libraries.Text.PrettyPrint.Prettyprinter

import System.Directory
import System.File.Error

%default total

||| Cache a read only at its original position, or by full name on a private walk.
public export
data KeptEntry = KeepsDecodedAt Int | KeepsPrivate | KeepsCoded

-- Defined in Core.TTC after name resolution.
export total
readBinding : Context -> KeptEntry -> ContextEntry -> Core (Either GlobalDef LoadedDef)

export total
decode : Context -> KeptEntry -> ContextEntry -> Core GlobalDef
decode gam kept entry = either id snd <$> readBinding gam kept entry

initSize : Int
initSize = 10000

initCtxtS : Ref Interned Idents -> TimeTracer -> Int -> ContextWorld -> Core Context
initCtxtS ids work s w
    = do aref <- coreLift (Array.World.new s)
         resolving <- coreLift (Array.World.new 64)
         unimporting <- coreLift (newIORef noneUnimported)
         next <- coreLift (newIORef 0)
         nextRev <- coreLift (newIORef 0)
         pure $ MkContext
            { firstEntry = 0
            , nextEntry = next
            , resolvedAs = empty
            , possibles = empty
            , content = aref
            , branchDepth = 0
            , staging = empty
            , visibleNS = SortedMap.empty
            , lookupReturns = ReturnsEvery
            , hidden = empty
            , idents = ids
            , sessionTrace = work
            , resolvedIn = resolving
            , unimported = unimporting
            , reachedVerdicts = empty
            , unimportedOverrides = empty
            , unimportedRevs = empty
            , program = empty
            , holders = empty
            , readLog = Nothing
            , world = w
            , nextWriteRev = nextRev
            , slotRevs = empty
            }

initCtxt : Ref Interned Idents -> TimeTracer -> ContextWorld -> Core Context
initCtxt ids work w = initCtxtS ids work initSize w

addPossible : PossibleName ->
              UserNameMap (List PossibleName) -> UserNameMap (List PossibleName)
addPossible p ps
    = case userNameRoot p.spelled of
           Nothing => ps
           Just nr => UserNameMap.insertWith (\new, old => new ++ old) nr [p] ps

||| `slot` written at `idx`. The context numbers its entries from 0 up, so
||| every index it writes has a slot; an index with none is a broken
||| numbering, answered as the internal error it is.
written : Context -> Int -> ContextSlot -> Core ()
written ctxt idx slot = do
  Wrote <- coreLift (Array.World.write (content ctxt) idx slot)
    | NoSlot => throw (InternalError ("the context's table has no slot for the index " ++ show idx))
  pure ()

newEntry : Name -> Context -> Core (Int, Context)
newEntry n ctxt
    = do idx <- coreLift (readIORef ctxt.nextEntry)
         coreLift (writeIORef ctxt.nextEntry (idx + 1))
         written ctxt idx (ClaimedFor n)
         pure (idx, { resolvedAs $= insert n idx,
                      possibles $= addPossible (MkPossibleName n n idx) } ctxt)

||| The slot at `idx`: none for an index the context never made. Its type is
||| written here, since the table's type, abstract, fixes no element type a
||| read could infer.
slotAt : Context -> Int -> Core (Maybe ContextSlot)
slotAt ctxt idx = coreLift (Array.World.read (content ctxt) idx)

||| The entry at `idx`: none for an index the context never made, nor for
||| one made and not yet written.
export
entryAt : Context -> Int -> Core (Maybe ContextEntry)
entryAt ctxt idx
    = do Just (HoldsEntry entry) <- slotAt ctxt idx
           | _ => pure Nothing
         pure (Just entry)

||| `entry` at `idx`, an index the context has made.
export
setEntry : Context -> Int -> ContextEntry -> Core ()
setEntry ctxt idx entry
    = written ctxt idx (HoldsEntry entry)

public export
getNameID : Name -> Context -> Maybe Int
getNameID (Resolved idx) _ = Just idx
getNameID n ctxt = lookup n (resolvedAs ctxt)

export
getPosition : Name -> Context -> Core (Int, Context)
getPosition n ctxt = case getNameID n ctxt of
    Just idx => pure (idx, ctxt)
    Nothing => newEntry n ctxt

-- Add the name to the context, or update the existing entry if it's already
-- there.
-- If we're not at the top level, add it to the staging area.
-- Either way the position is defined from here on: its name is its
-- definition's.
||| Revision of the last semantic write to slot `idx` in `ctxt` (`0` if untouched).
export
slotRevision : Int -> Context -> Int
slotRevision idx ctxt = fromMaybe 0 (IntMap.lookup idx ctxt.slotRevs)

export
unimportedRevision : Name -> Context -> Int
unimportedRevision n ctxt = fromMaybe 0 (NameMap.lookup n ctxt.unimportedRevs)

defRevision : Name -> Context -> Int
defRevision n ctxt = case getNameID n ctxt of
  Just idx => slotRevision idx ctxt
  Nothing => unimportedRevision n ctxt

freshWriteRev : Context -> Core Int
freshWriteRev ctxt = do
  rev <- coreLift (readIORef ctxt.nextWriteRev)
  let rev' = rev + 1
  coreLift (writeIORef ctxt.nextWriteRev rev')
  pure rev'

addEntry : Name -> ContextEntry -> Context -> Core (Int, Context)
addEntry n entry ctxt_in
    = do (idx, ctxt) <- getPosition n ctxt_in
         rev <- freshWriteRev ctxt
         let revs' = IntMap.insert idx rev ctxt.slotRevs
         if branchDepth ctxt == 0
            then do setEntry ctxt idx entry
                    pure (idx, { slotRevs := revs' } ctxt)
            else pure (idx, { staging $= insert idx entry, slotRevs := revs' } ctxt)

returnDef : LookupScope -> GlobalDef -> Maybe GlobalDef
returnDef ReturnsEvery def = Just def
returnDef ReturnsReducing def
    = case definition def of
           PMDef pi _ _ =>
                 if alwaysReduce pi
                    then Just def
                    else Nothing
           _ => Nothing

-- The entry at a position: the one staged, if there is one (none is at the
-- top level), else the one held.
entryById : Int -> Context -> Core (Maybe ContextEntry)
entryById idx ctxt
    = case lookup idx (staging ctxt) of
           Just entry => pure (Just entry)
           Nothing => entryAt ctxt idx

||| Whether a name so defined is defined, not only declared: another module
||| may define a name one declares.
export
isDefined : Def -> Bool
isDefined None = False
isDefined (TCon _ _ _ _ _ Nothing _) = False
isDefined (Hole {}) = False
isDefined _ = True

-- Every definition the checked module makes is written here. Where files of
-- the program already hold a name a user wrote, it is refused if this context
-- has not read it from one of them, and so is a definition of a name that two
-- of them hold and this context has only declared.
export
addCtxt : Name -> GlobalDef -> Context -> Core (Int, Context)
addCtxt n val ctxt
    = do unless (null others) $
           do was <- maybe (pure Nothing) (\idx => entryById idx ctxt) (getNameID n ctxt)
              old <- traverseOpt (decode ctxt KeepsCoded) was
              when (maybe True completedTwice old) $
                throw (AlreadyDefined (location val) (fullname val))
              coreLift (modifyIORef ctxt.unimported { apart := Nothing })
         addEntry n (Decoded (Left val)) ctxt
  where
    others : List ModuleIdent
    others = case userNameRoot (fullname val) of
      Nothing => []
      Just _ => filter (\m => isJust (lookup m (program ctxt)))
                       (fromMaybe [] (lookup (fullname val) (holders ctxt)))

    completedTwice : GlobalDef -> Bool
    completedTwice old = not (isDefined (definition old)) && isDefined (definition val)
                           && length others > 1

-- The definition an entry at a position holds, where the scope shows it.
shownAt : LookupScope -> Int -> Context -> ContextEntry -> Core (Maybe GlobalDef)
shownAt scope idx ctxt entry = returnDef scope <$> decode ctxt (KeepsDecodedAt idx) entry

recordQuery : Context -> QueryRead -> Core ()
recordQuery ctxt q = case ctxt.readLog of
  Nothing  => pure ()
  Just ref => coreLift (modifyIORef ref { reads $= (:< q) })

recordMiss : Context -> Name -> Core (Maybe a)
recordMiss ctxt n = do
  recordQuery ctxt (ReadDefMiss n)
  pure Nothing

bindingOrigin : Either GlobalDef LoadedDef -> (Maybe ModuleIdent, Maybe Digest, GlobalDef)
bindingOrigin (Left gd) = (Nothing, Nothing, gd)
bindingOrigin (Right ((m, k), gd)) = (Just m, Just k, gd)

recordDefRead : LookupScope -> Context -> Either GlobalDef LoadedDef -> Int -> Core (Maybe GlobalDef)
recordDefRead scope ctxt b rev = do
  let (owner, dig, gd) = bindingOrigin b
  case returnDef scope gd of
    Just shown => do
      recordQuery ctxt (ReadDefHit shown.fullname owner dig (collapseDefault shown.visibility) rev)
      pure (Just shown)
    Nothing => do
      recordQuery ctxt (ReadDefExcluded scope gd.fullname owner dig (collapseDefault gd.visibility) rev)
      pure Nothing

rawDefById : LookupScope -> Int -> Context -> Core (Maybe GlobalDef)
rawDefById scope idx ctxt
    = do Just entry <- entryById idx ctxt | Nothing => pure Nothing
         shownAt scope idx ctxt entry

-- The definition at a position, of those `scope` shows, so that a caller
-- overrides `lookupReturns` without copying the context.
lookupCtxtExactByIdWith : LookupScope -> Int -> Context -> Core (Maybe GlobalDef)
lookupCtxtExactByIdWith scope idx ctxt
    = do Just entry <- entryById idx ctxt
           | Nothing => do
               nm <- maybe (Resolved idx) (\case ClaimedFor n => n; HoldsEntry _ => Resolved idx) <$> slotAt ctxt idx
               recordMiss ctxt nm
         b <- readBinding ctxt (KeepsDecodedAt idx) entry
         recordDefRead scope ctxt b (slotRevision idx ctxt)

export
lookupCtxtExactById : Int -> Context -> Core (Maybe GlobalDef)
lookupCtxtExactById idx ctxt = lookupCtxtExactByIdWith (lookupReturns ctxt) idx ctxt

-- A name's entry: the name is turned into its index once,
-- and the entry at the index is a staged one if there is one.
export
lookupContextEntry : Name -> Context -> Core (Maybe (Int, ContextEntry))
lookupContextEntry n ctxt
    = do Just idx <- pure (getNameID n ctxt) | Nothing => pure Nothing
         map (idx,) <$> entryById idx ctxt

export
lookupCtxtExactI : Name -> Context -> Core (Maybe (Int, GlobalDef))
lookupCtxtExactI n ctxt
    = do Just idx <- pure (getNameID n ctxt) | Nothing => recordMiss ctxt n
         map (idx,) <$> lookupCtxtExactById idx ctxt

-- A full name the context does not resolve may be a definition of a module
-- the context reaches without importing it (`Unimported`): the first lookup
-- that misses a name in such a module's namespace walks the module, the
-- nearest first, and finds what it read there from then on. Walking a module
-- reaches its imports, which may hold the name in turn; each namespace that
-- encloses the name is walked at most once, so there are as many rounds as
-- such namespaces, the first of them the name's own.
lookupUnimported : Name -> Context -> Core (Maybe ContextEntry)
lookupUnimported n@(NS ns _) ctxt = rounds (allParents ns)
  where
    rounds : List Namespace -> Core (Maybe ContextEntry)
    rounds [] = unimportedEntry n <$> coreLift (readIORef ctxt.unimported)
    rounds (_ :: more)
        = do u <- coreLift (readIORef ctxt.unimported)
             let Nothing = unimportedEntry n u | Just entry => pure (Just entry)
             let Just (walk, u') = takeUnwalked ns u
                   | Nothing => pure Nothing
             coreLift (writeIORef ctxt.unimported u')
             walked <- coreLift walk
             coreLift (modifyIORef ctxt.unimported (applyWalked walked))
             rounds more
lookupUnimported _ _ = pure Nothing

-- Only an unchanged, visible file row answers a projection. Do not start
-- a private walk here or consult a hidden or speculative binding.
export
codedRow : Name -> Context -> Core (Maybe (FileOrigin, Int))
codedRow n gam = do
  ReturnsEvery <- pure gam.lookupReturns | _ => pure Nothing
  0 <- pure gam.branchDepth | _ => pure Nothing
  Just (Coded origin actual bytes) <- current | _ => pure Nothing
  pure (if n == actual then Just (origin, bytes.loc) else Nothing)
  where
    current : Core (Maybe ContextEntry)
    current = case getNameID n gam of
      Just i => entryById i gam
      Nothing => case n of
        NS _ _ => unimportedEntry n <$> coreLift (readIORef gam.unimported)
        _ => pure Nothing

-- Only a lookup in this context can issue a binding for it.
export
data FileBinding : (0 ctx : Context) -> Type where
  HeldHere : LoadedDef -> FileBinding ctx

export
fileEntry : FileBinding ctx -> LoadedDef
fileEntry (HeldHere entry) = entry

lookupUnimportedBinding : Name -> Context -> Core (Maybe (Either GlobalDef LoadedDef))
lookupUnimportedBinding n ctxt
    = case NameMap.lookup n ctxt.unimportedOverrides of
           Just b => pure (Just b)
           Nothing => do Just entry <- lookupUnimported n ctxt | Nothing => pure Nothing
                         Just <$> readBinding ctxt KeepsPrivate entry

lookupBindingOf : Context -> Name -> Core (Maybe (Either GlobalDef LoadedDef, Bool))
lookupBindingOf ctxt n
    = case getNameID n ctxt of
           Just i => do Just entry <- entryById i ctxt | Nothing => pure Nothing
                        b <- readBinding ctxt (KeepsDecodedAt i) entry
                        pure (Just (b, True))
           Nothing => map (, False) <$> lookupUnimportedBinding n ctxt

mapBinding : (GlobalDef -> GlobalDef) -> Either GlobalDef LoadedDef -> Either GlobalDef LoadedDef
mapBinding f = either (Left . f) (\(owner, gd) => Right (owner, f gd))

applyVerdict : Maybe Terminating -> Either GlobalDef LoadedDef -> Either GlobalDef LoadedDef
applyVerdict Nothing = id
applyVerdict (Just tot) = mapBinding { totality->isTerminating := tot }

export
lookupBinding : Name -> (ctx : Context) -> Core (Maybe (Either GlobalDef (FileBinding ctx)))
lookupBinding n ctx = do
  let verdict = case n of
                     Resolved _ => Nothing
                     _ => lookup n ctx.reachedVerdicts
  Just (entry, _) <- lookupBindingOf ctx n
    | Nothing => recordMiss ctx n
  let entry' = applyVerdict verdict entry
      (owner, dig, gd') = bindingOrigin entry'
      actual = gd'.fullname
      matches = case n of
        Resolved i => NameMap.lookup actual ctx.resolvedAs == Just i
        _ => actual == n
  if matches
    then do
      let rev = defRevision actual ctx
      recordQuery ctx (ReadDefHit actual owner dig (collapseDefault gd'.visibility) rev)
      pure (Just (map HeldHere entry'))
    else recordMiss ctx n

export
lookupCtxtExactWith : LookupScope -> Name -> Context -> Core (Maybe GlobalDef)
lookupCtxtExactWith scope n ctxt
    = case getNameID n ctxt of
           Just idx => lookupCtxtExactByIdWith scope idx ctxt
           Nothing => do
             Just b <- lookupUnimportedBinding n ctxt | Nothing => recordMiss ctxt n
             let b' = applyVerdict (lookup n ctxt.reachedVerdicts) b
             recordDefRead scope ctxt b' (unimportedRevision n ctxt)

export
lookupCtxtExact : Name -> Context -> Core (Maybe GlobalDef)
lookupCtxtExact n ctxt = lookupCtxtExactWith (lookupReturns ctxt) n ctxt

||| Check if the given name has been hidden by the `%hide` directive.
export
isHidden : Name -> Context -> Bool
isHidden fulln ctxt = isJust $ lookup fulln (hidden ctxt)

resolveNameSet : LookupVisibility -> LookupScope -> Name -> Context -> Core (List (Name, Int, GlobalDef))
resolveNameSet which scope n ctxt
    = case userNameRoot n of
           Nothing => pure []
           Just r => lookupPossibles IntMap.empty [] (fromMaybe [] (lookup r (possibles ctxt)))
  where
    hlookup : Name -> NameMap () -> Maybe ()
    hlookup fulln hiddens = case which of
      IncludeHidden => Nothing
      SkipHidden => lookup fulln hiddens

    -- Filter by name match, duplicate ID, and %hide before looking up the
    -- resolved entry so non-matching TTC entries are never decoded.
    lookupPossibles : IntMap () ->
                      List (Name, Int, GlobalDef) -> -- accumulator
                      List PossibleName ->
                      Core (List (Name, Int, GlobalDef))
    lookupPossibles seen acc [] = pure (reverse acc)
    lookupPossibles seen acc (p :: ps)
       = let MkPossibleName spelled fulln i = p in
         if matches n spelled
            then case IntMap.lookup i seen of
                      Just () => lookupPossibles seen acc ps
                      Nothing =>
                        case hlookup fulln (hidden ctxt) of
                             Nothing =>
                               do let seen' = IntMap.insert i () seen
                                  Just res <- rawDefById scope i ctxt
                                       | Nothing => lookupPossibles seen' acc ps
                                  lookupPossibles seen' ((fulln, i, res) :: acc) ps
                             Just () => lookupPossibles seen acc ps
            else lookupPossibles seen acc ps

||| Look up a possibly hidden name in the context.
lookupCtxtName' : LookupVisibility -> Name -> Context -> Core (List (Name, Int, GlobalDef))
lookupCtxtName' which n ctxt
    = case userNameRoot n of
           Nothing => do Just (i, res) <- lookupCtxtExactI n ctxt
                              | Nothing => pure []
                         pure [(n, i, res)]
           Just _ =>
              do res <- resolveNameSet which ctxt.lookupReturns n ctxt
                 recordQuery ctxt (ReadNameSet which ctxt.lookupReturns n
                                     (map (\(fn, i, gd) => (fn, collapseDefault gd.visibility, slotRevision i ctxt)) res))
                 pure res

||| Look up a name in the context, ignoring names hidden by `%hide`.
export
lookupCtxtName : Name -> Context -> Core (List (Name, Int, GlobalDef))
lookupCtxtName = lookupCtxtName' SkipHidden

||| Look up a (possible hidden) name in the context.
lookupHiddenCtxtName : Name -> Context -> Core (List (Name, Int, GlobalDef))
lookupHiddenCtxtName = lookupCtxtName' IncludeHidden

hideName : Name -> Context -> Context
hideName n ctxt = { hidden $= insert n () } ctxt

unhideName : Name -> Context -> Context
unhideName n ctxt = { hidden $= delete n } ctxt

branchCtxt : Context -> Core Context
branchCtxt ctxt = pure ({ branchDepth $= (+ 1) } ctxt)

commitCtxt : Context -> Core Context
commitCtxt ctxt
    = let d = branchDepth ctxt in
      if d <= 0
         then pure ctxt
         else if d == 1
                 then -- add all the things from 'staging' to the real array,
                      -- which has every staged index: each was made in the
                      -- branch
                      do traverse_ (\(idx, val) => setEntry ctxt idx val)
                                   (toList (staging ctxt))
                         pure ({ staging := empty, branchDepth := 0 } ctxt)
                 else pure ({ branchDepth := d - 1 } ctxt)

||| Produce a new global definition with a lot of default values
||| @fc   definition site
||| @n    name
||| @rig  quantity annotation
||| @vars local variables
||| @ty   (closed) type
||| @vis  Visibility, defaulting to private
||| @def  actual definition
export
newDef : (fc : FC) -> (n : Name) -> (rig : RigCount) -> (vars : Scope) ->
         (ty : ClosedTerm) -> (vis : WithDefault Visibility Private) -> (def : Def) -> GlobalDef
newDef fc n rig vars ty vis def
    = MkGlobalDef
        { location = fc
        , fullname = n
        , type = ty
        , eraseArgs = NatSet.empty
        , specArgs = NatSet.empty
        , multiplicity = rig
        , localVars = vars
        , visibility = vis
        , totality = unchecked
        , isEscapeHatch = False
        , flags = []
        , refersToM = Nothing
        , invertible = False
        , noCycles = False
        , definition = def
        , sizeChange = []
        , belongsTo = OwnDefinition
        }

-- Rewrite rules, applied after type checking, for runtime code only
||| Types that are transformed into a faster representation
||| during codegen.
public export
data BuiltinType : Type where
    BuiltinNatural : BuiltinType
    NaturalToInteger : BuiltinType
    IntegerToNatural : BuiltinType

export
Show BuiltinType where
    show BuiltinNatural = "Natural"
    show NaturalToInteger = "NaturalToInteger"
    show IntegerToNatural = "IntegerToNatural"

-- What is made of a name: the full one, or the entry it resolves to.
public export
data Naming = ToFull | ToResolved

public export
interface HasNames a where
  onNames : Naming -> Context -> a -> Core a

export
full : HasNames a => Context -> a -> Core a
full = onNames ToFull

export
resolved : HasNames a => Context -> a -> Core a
resolved = onNames ToResolved

-- Resolving a name is a lookup of its index, and looks up no definition.
indexedNameM : Context -> Name -> Core Name
indexedNameM _ n@(Resolved _) = pure n
indexedNameM gam n = pure (maybe n Resolved (getNameID n gam))

||| The context's names of a module's file (`resolvedIn`), each slot the
||| entry a name of the file's table resolves to: made empty the first time
||| the context reads a definition of the file.
export
namesOfFile : Context -> ModuleNumber -> FileTables -> Core (IOArray Name)
namesOfFile gam m tables
    = do Nothing <- coreLift (Array.World.read gam.resolvedIn m.number)
           | Just names => pure names
         names <- coreLift (newArray (cast tables.nameCount))
         Wrote <- coreLift (Array.World.write gam.resolvedIn m.number names)
           | NoSlot => throw (InternalError ("the context's file-name table has no slot for module " ++ show m.number))
         pure names

||| A name of a file's table, as the context resolves it (`indexedNameM`):
||| its entry, kept in the context's names of the file (`namesOfFile`) the
||| first time the context holds the name, and read from there after, so a
||| name is looked up once in a context however many definitions of the
||| file hold it. A name the context does not hold is looked up again
||| where it is next read: whether the context holds it is not known until
||| the module that defines it is read, which may be after this read (a
||| definition of a module read before its imports are), so that is not
||| kept. Essential: a name is resolved or it is not yet.
export
resolvedName : Context -> IOArray Name -> (tables : FileTables) -> Fin tables.nameCount -> Core Name
resolvedName gam names tables k
    = do let at = cast {to = Int} (finToNat k)
         Nothing <- coreLift (readArray names at)
           | Just r => pure r
         let n = tableName tables k
         -- Only a loaded module's entry: a file names no other, and an entry
         -- of the module being checked may be taken back.
         case getNameID n gam of
              Just i => if i >= firstEntry gam then pure n else
                        do let r = Resolved i
                           ignore (coreLift (writeArray names at r))
                           pure r
              Nothing => pure n

||| The full name of the definition at a position, when the context shows
||| one there. A coded entry carries its full name, so naming it decodes
||| nothing; a context that shows only what always reduces (`ReturnsReducing`)
||| names only a definition it shows, and which it shows takes the
||| definition.
definedName : Context -> Int -> Core (Maybe Name)
definedName gam i
    = do Just entry <- entryById i gam
              | Nothing => pure Nothing
         case (entry, lookupReturns gam) of
              (Coded _ n _, ReturnsEvery) => pure (Just n)
              (_, scope) => map fullname <$> shownAt scope i gam entry

export
HasNames Name where
  -- A position's full name is its definition's, staged or held, and else
  -- the name it was claimed for while nothing is defined there (a
  -- declaration whose type is being checked). A position the context never
  -- gave, as metadata may hold, stays as it is.
  onNames ToFull gam (Resolved i)
      = do Nothing <- definedName gam i
             | Just n => pure n
           Just (ClaimedFor n) <- slotAt gam i
             | _ => pure (Resolved i)
           pure n
  onNames ToFull _ n = pure n
  onNames ToResolved gam n = indexedNameM gam n

-- Making a term's names full and resolving them are one traversal, given
-- what becomes of a name (`full` or `resolved` of the name) and of a
-- metavariable's name and index: making it full names it after its index,
-- resolving it indexes it by its name. Each kind of node that holds terms
-- is traversed by a function of its own, so that every recursive call is
-- on a part of its argument.
record OnNames where
  constructor MkOnNames
  onName : Name -> Core Name
  onMeta : Name -> Int -> Core (Name, Int)

mutual
  onNamesPi : OnNames -> PiInfo (Term vars) -> Core (PiInfo (Term vars))
  onNamesPi f (DefImplicit t) = DefImplicit <$> onNamesTerm f t
  onNamesPi f p = pure p

  onNamesBinder : OnNames -> Binder (Term vars) -> Core (Binder (Term vars))
  onNamesBinder f (Lam fc c p ty) = pure (Lam fc c !(onNamesPi f p) !(onNamesTerm f ty))
  onNamesBinder f (Let fc c val ty) = pure (Let fc c !(onNamesTerm f val) !(onNamesTerm f ty))
  onNamesBinder f (Pi fc c p ty) = pure (Pi fc c !(onNamesPi f p) !(onNamesTerm f ty))
  onNamesBinder f (PVar fc c p ty) = pure (PVar fc c !(onNamesPi f p) !(onNamesTerm f ty))
  onNamesBinder f (PLet fc c val ty) = pure (PLet fc c !(onNamesTerm f val) !(onNamesTerm f ty))
  onNamesBinder f (PVTy fc c ty) = PVTy fc c <$> onNamesTerm f ty

  onNamesTerms : OnNames -> List (Term vars) -> Core (List (Term vars))
  onNamesTerms f [] = pure []
  onNamesTerms f (t :: ts) = pure (!(onNamesTerm f t) :: !(onNamesTerms f ts))

  onNamesTerm : OnNames -> Term vars -> Core (Term vars)
  onNamesTerm f (Ref fc x n) = Ref fc x <$> f.onName n
  onNamesTerm f (Meta fc x i xs)
      = do xs' <- onNamesTerms f xs
           (x', i') <- f.onMeta x i
           pure (Meta fc x' i' xs')
  onNamesTerm f (Bind fc x b scope)
      = pure (Bind fc x !(onNamesBinder f b) !(onNamesTerm f scope))
  onNamesTerm f (App fc fn arg)
      = pure (App fc !(onNamesTerm f fn) !(onNamesTerm f arg))
  onNamesTerm f (As fc s p tm)
      = pure (As fc s !(onNamesTerm f p) !(onNamesTerm f tm))
  onNamesTerm f (TDelayed fc x y)
      = pure (TDelayed fc x !(onNamesTerm f y))
  onNamesTerm f (TDelay fc x t y)
      = pure (TDelay fc x !(onNamesTerm f t) !(onNamesTerm f y))
  onNamesTerm f (TForce fc r y)
      = pure (TForce fc r !(onNamesTerm f y))
  onNamesTerm f (TType fc u) = TType fc <$> f.onName u
  onNamesTerm f (Erased fc (Dotted t))
      = pure (Erased fc (Dotted !(onNamesTerm f t)))
  onNamesTerm f tm = pure tm

-- A case tree's names: those of the terms it holds, and each alternative's
-- constructor.
onNamesTree : OnNames -> CaseTree vars -> Core (CaseTree vars)
onNamesTree f = traverseTerms @{Applicative.CORE} f.onName (onNamesTerm f)

mutual
  onNamesPat : OnNames -> Pat -> Core Pat
  onNamesPat f (PAs fc n p) = PAs fc <$> f.onName n <*> onNamesPat f p
  onNamesPat f (PCon fc n i ar ps) = PCon fc <$> f.onName n <*> pure i <*> pure ar <*> onNamesPats f ps
  onNamesPat f (PTyCon fc n ar ps) = PTyCon fc <$> f.onName n <*> pure ar <*> onNamesPats f ps
  onNamesPat f p@(PConst {}) = pure p
  onNamesPat f (PArrow fc x p q) = PArrow fc <$> f.onName x <*> onNamesPat f p <*> onNamesPat f q
  onNamesPat f (PDelay fc laz p q) = PDelay fc laz <$> onNamesPat f p <*> onNamesPat f q
  onNamesPat f (PLoc fc n) = PLoc fc <$> f.onName n
  onNamesPat f (PUnmatchable fc t) = PUnmatchable fc <$> onNamesTerm f t
  onNamesPat f (PCount fc m i)
      = (\mk, z, s => PCount fc (MkNaturalMaker mk z s) i) <$> f.onName m.maker <*> f.onName m.zero <*> f.onName m.succ

  onNamesPats : OnNames -> List Pat -> Core (List Pat)
  onNamesPats f [] = pure []
  onNamesPats f (p :: ps) = pure (!(onNamesPat f p) :: !(onNamesPats f ps))

fullNames : Context -> OnNames
fullNames gam = MkOnNames (full gam) fullMeta
  where
    fullMeta : Name -> Int -> Core (Name, Int)
    fullMeta x i = pure (fromMaybe x !(definedName gam i), i)

resolvedNames : Context -> OnNames
resolvedNames gam = MkOnNames (indexedNameM gam) resolveMeta
  where
    resolveMeta : Name -> Int -> Core (Name, Int)
    resolveMeta x i = pure (maybe (x, i) (MkPair x) (getNameID x gam))

namesFor : Naming -> Context -> OnNames
namesFor ToFull = fullNames
namesFor ToResolved = resolvedNames

export
HasNames (Term vars) where
  onNames to gam = onNamesTerm (namesFor to gam)

export
HasNames (CaseTree vars) where
  onNames to gam = onNamesTree (namesFor to gam)

export
HasNames Pat where
  onNames to gam = onNamesPat (namesFor to gam)

------------------------------------------------------------------------------
-- A definition's terms, by their lifetime
------------------------------------------------------------------------------

-- Every reader of a definition's case tree or stored clauses
-- asks one of the functions below, and none tells a live term from a
-- stored one: a live term is read as it is, and a stored one is decoded
-- where it is read, a case tree's leaf once (`storedLeaf`). Its type is
-- no such term: it is decoded once, where the definition is (`readGlobal`).

-- A stored case tree decoded, each term in the scope of the variables its
-- alternatives bind.
decodedRoots : {0 args : Scope} -> CaseTree' Root args -> CaseTree args
decodedRoots roots = runIdentity (traverseTerms Id decodeRoot roots)
  where
    decodeRoot : {0 vs : Scope} -> Root vs -> Identity (Term vs)
    decodeRoot {vs} r = Id (Stored.decode (mkSizeOf vs) r)

decodedTree : {0 args : Scope} -> StoredTree args -> CaseTree args
decodedTree tree = decodedRoots tree.roots

||| A pattern-matching definition's case tree, as `readTreeOf` reads it
||| from the definition's body: the live tree it holds, or the tree its
||| stored one decodes to.
export
data TreeOf : Body args -> CaseTree args -> Type where
  PendingTreeOf : TreeOf (PendingCase tree clauses) tree
  LiveTreeOf : TreeOf (LiveBody tree clauses) tree
  StoredTreeOf : TreeOf (StoredBody ts clauses) (decodedTree ts)
  FrozenTreeOf : TreeOf (FrozenBody ts clauses) (decodedRoots ts)

export total
0 treeOfUnique : {0 body : Body args} -> {0 t1, t2 : CaseTree args} ->
                 TreeOf body t1 -> TreeOf body t2 -> t1 = t2
treeOfUnique PendingTreeOf PendingTreeOf = Refl
treeOfUnique LiveTreeOf LiveTreeOf = Refl
treeOfUnique StoredTreeOf StoredTreeOf = Refl
treeOfUnique FrozenTreeOf FrozenTreeOf = Refl

||| A pattern-matching definition's case tree, with what it was read from:
||| every reader of a definition's case tree reads it here. Total, so that
||| a total program reads it directly.
export total
readTreeOf : {args : Scope} -> (body : Body args) -> Core (Subset (CaseTree args) (TreeOf body))
readTreeOf (PendingCase tree _) = pure (Element tree PendingTreeOf)
readTreeOf (LiveBody tree _) = pure (Element tree LiveTreeOf)
readTreeOf (StoredBody roots _) = pure (Element (decodedTree roots) StoredTreeOf)
readTreeOf (FrozenBody roots _) = pure (Element (decodedRoots roots) FrozenTreeOf)

||| A pattern-matching definition's case tree.
export
treeOf : {args : _} -> Body args -> Core (CaseTree args)
treeOf body = (.fst) <$> readTreeOf body

-- The size of a scope a variable is bound beyond.
tailSize : SizeOf (x :: vs) -> SizeOf vs
tailSize (MkSizeOf (S n) (S p)) = MkSizeOf n p

-- An environment with `g` applied to each term of each binder, given the
-- size of the scope the binder is in.
traverseEnv : {0 Γ : Scope} -> Applicative f =>
              ({0 Δ : Scope} -> SizeOf Δ -> t Δ -> f (u Δ)) ->
              SizeOf Γ -> Env t Γ -> f (Env u Γ)
traverseEnv g s [] = pure []
traverseEnv g s (b :: envΓ)
    = let s' = tailSize s in (::) <$> traverse (g s') b <*> traverseEnv g s' envΓ

||| A clause's left- and right-hand side, with the environment that names
||| their variables.
export
clauseSides : Clause -> (vs : Scope ** (Env Term vs, Term vs, Term vs))
clauseSides (MkClause env lhs rhs _) = (_ ** (env, lhs, rhs))

decodeStoredClause : (vs : Scope ** (Env Root vs, Root vs, Root vs)) ->
                     (vs : Scope ** (Env Term vs, Term vs, Term vs))
decodeStoredClause (vs ** (env, lhs, rhs))
    = let s = mkSizeOf vs in
          (vs ** (runIdentity (traverseEnv (\s', r => Id (Stored.decode s' r)) s env),
                  Stored.decode s lhs, Stored.decode s rhs))

||| The clauses as checked, where the definition holds them: `Nothing` is a
||| stored definition whose file has none, never one without clauses.
export
clausesOf : Body args -> Maybe (List (vs : Scope ** (Env Term vs, Term vs, Term vs)))
clausesOf (PendingCase _ cs) = Just (map clauseSides cs)
clausesOf (LiveBody _ cs) = Just (map clauseSides cs)
clausesOf (StoredBody _ cs) = map decodeStoredClause <$> cs
clausesOf (FrozenBody _ cs) = map decodeStoredClause <$> cs

||| What a walk of a definition's case tree makes of a leaf it reaches: its
||| right-hand side as a term in its own scope, the variables the walk
||| binds, which is where the evaluator runs it (`Outer`'s `Leaf`); and
||| what that right-hand side computes once its arguments are given.
public export
record Leaves (t : Scoped) where
  constructor MkLeaves
  leafTerm : {0 vs : Scope} -> t vs -> Core (Term (vs ++ Scope.empty))
  leafHead : {0 vs : Scope} -> t vs -> Core ResultHead

||| A leaf's term in its own scope, which is the scope the leaf already has.
public export
ownScope : {0 vs : Scope} -> Term vs -> Term (vs ++ Scope.empty)
ownScope tm = replace {p = Term} (sym (appendNilRightNeutral vs)) tm

liveLeaf : {0 vs : Scope} -> Term vs -> Core (Term (vs ++ Scope.empty))
liveLeaf tm = pure (ownScope tm)

liveHead : {0 vs : Scope} -> Term vs -> Core ResultHead
liveHead tm = pure (resultHead tm)

storedLeaf : {0 vs : Scope} -> StoredLeaf vs -> Core (Term (vs ++ Scope.empty))
storedLeaf l
    = do Nothing <- coreLift (readIORef l.decoded)
           | Just tm => pure (ownScope tm)
         let tm = Stored.decode (mkSizeOf vs) l.root
         coreLift (writeIORef l.decoded (Just tm))
         pure (ownScope tm)

storedLeafHead : {0 vs : Scope} -> StoredLeaf vs -> Core ResultHead
storedLeafHead l = pure (storedHead l.root)

frozenLeaf : {0 vs : Scope} -> Root vs -> Core (Term (vs ++ Scope.empty))
frozenLeaf {vs} r = pure (ownScope (Stored.decode (mkSizeOf vs) r))

frozenLeafHead : {0 vs : Scope} -> Root vs -> Core ResultHead
frozenLeafHead r = pure (storedHead r)

||| A pattern-matching definition's case tree, given to a walk that reads
||| it: a live tree's leaf is its term as it is held; a stored tree's leaf
||| is decoded where a walk first reaches it, and kept, so only the leaves
||| a walk reaches are decoded, each once. A stored tree's slots are made
||| the first time it is walked. A frozen tree decodes purely with no `IORef`.
export
walkTree : Body args -> ({0 t : Scoped} -> Leaves t -> CaseTree' t args -> Core r) -> Core r
walkTree (PendingCase ct _) k = k (MkLeaves liveLeaf liveHead) ct
walkTree (LiveBody ct _) k = k (MkLeaves liveLeaf liveHead) ct
walkTree (FrozenBody ct _) k = k (MkLeaves frozenLeaf frozenLeafHead) ct
walkTree (StoredBody ct _) k
    = do leaves <- slotted ct
         k (MkLeaves storedLeaf storedLeafHead) leaves
  where
    slotOf : Root vs -> Core (StoredLeaf vs)
    slotOf r = MkStoredLeaf r <$> coreLift (newIORef Nothing)

    -- The tree of the leaves' slots, made the first time the definition
    -- unfolds and kept.
    slotted : StoredTree args -> Core (CaseTree' StoredLeaf args)
    slotted tree
        = do Nothing <- coreLift (readIORef tree.slots)
               | Just leaves => pure leaves
             leaves <- traverseTerms @{Applicative.CORE} pure slotOf tree.roots
             coreLift (writeIORef tree.slots (Just leaves))
             pure leaves

export
HasNames (Env Term vars) where
  onNames _ _ [] = pure Env.empty
  onNames to gam (b :: bs)
      = pure $ !(onNamesBinder (namesFor to gam) b) :: !(onNames to gam bs)

export
HasNames Clause where
  onNames to gam (MkClause env lhs rhs unified)
    = [| MkClause (onNames to gam env) (onNames to gam lhs) (onNames to gam rhs) (pure unified) |]

export
HasNames PartialReason where
  onNames _ _ NotStrictlyPositive = pure NotStrictlyPositive
  onNames to gam (BadCall ns) = BadCall <$> traverse (onNames to gam) ns
  onNames to gam (BadPath init n)
      = [| BadPath (traverse (traversePair (onNames to gam)) init) (onNames to gam n) |]
  onNames to gam (RecPath loop)
      = RecPath <$> traverse (traversePair (onNames to gam)) loop

export
HasNames Terminating where
  onNames to gam (NotTerminating p) = NotTerminating <$> onNames to gam p
  onNames _ _ t = pure t

export
HasNames Covering where
  onNames _ _ IsCovering = pure IsCovering
  onNames to gam (MissingCases ts)
      = MissingCases <$> traverse (onNamesTerm (namesFor to gam)) ts
  onNames to gam (NonCoveringCall ns)
      = NonCoveringCall <$> traverse (onNames to gam) ns

export
HasNames Warning where
  onNames to gam (UnreachableClause fc rho s)
    = UnreachableClause fc <$> onNames to gam rho <*> onNames to gam s
  onNames to gam (ShadowingGlobalDefs fc xs)
    = ShadowingGlobalDefs fc <$> traverseList1 (traversePair (traverseList1 (onNames to gam))) xs
  onNames to gam (IncompatibleVisibility fc x y n)
    = IncompatibleVisibility fc x y <$> onNames to gam n
  onNames to gam (Deprecated fc x y)
    = Deprecated fc x <$> traverseOpt (traversePair (onNames to gam)) y
  onNames _ _ w = pure w

onNamesError : Naming -> Context -> Error -> Core Error
onNamesError to gam (Fatal err) = Fatal <$> onNamesError to gam err
onNamesError to _ (CantConvert fc gam rho s t)
  = CantConvert fc gam <$> onNames to gam rho <*> onNames to gam s <*> onNames to gam t
onNamesError to _ (CantSolveEq fc gam rho s t)
  = CantSolveEq fc gam <$> onNames to gam rho <*> onNames to gam s <*> onNames to gam t
onNamesError to gam (PatternVariableUnifies fc fct rho n s)
  = PatternVariableUnifies fc fct <$> onNames to gam rho <*> onNames to gam n <*> onNames to gam s
onNamesError to gam (CyclicMeta fc rho n s)
  = CyclicMeta fc <$> onNames to gam rho <*> onNames to gam n <*> onNames to gam s
onNamesError to _ (WhenUnifying fc gam rho s t err)
  = WhenUnifying fc gam <$> onNames to gam rho <*> onNames to gam s <*> onNames to gam t <*> onNamesError to gam err
onNamesError to gam (ValidCase fc rho (Left tm))
  = ValidCase fc <$> onNames to gam rho <*> (Left <$> onNames to gam tm)
onNamesError to gam (ValidCase fc rho (Right err))
  = ValidCase fc <$> onNames to gam rho <*> (Right <$> onNamesError to gam err)
onNamesError to gam (UndefinedName fc n) = UndefinedName fc <$> onNames to gam n
onNamesError to gam (InvisibleName fc n mns) = InvisibleName fc <$> onNames to gam n <*> pure mns
onNamesError to gam (BadTypeConType fc n) = BadTypeConType fc <$> onNames to gam n
onNamesError to gam (BadDataConType fc n n') = BadDataConType fc <$> onNames to gam n <*> onNames to gam n'
onNamesError to gam (NotCovering fc n cov) = NotCovering fc <$> onNames to gam n <*> onNames to gam cov
onNamesError to gam (NotTotal fc n pr) = NotTotal fc <$> onNames to gam n <*> onNames to gam pr
onNamesError to gam (LinearUsed fc k n) = LinearUsed fc k <$> onNames to gam n
onNamesError to gam (LinearMisuse fc n x y) = LinearMisuse fc <$> onNames to gam n <*> pure x <*> pure y
onNamesError to gam (BorrowPartial fc rho s t) = BorrowPartial fc <$> onNames to gam rho <*> onNames to gam s <*> onNames to gam t
onNamesError to gam (BorrowPartialType fc rho s) = BorrowPartialType fc <$> onNames to gam rho <*> onNames to gam s
onNamesError to gam (AmbiguousName fc xs) = AmbiguousName fc <$> traverse (onNames to gam) xs
onNamesError to gam (AmbiguousElab fc rho xs)
  = AmbiguousElab fc <$> onNames to gam rho <*> traverse (\ (gam, t) => (gam,) <$> onNames to gam t) xs
onNamesError to gam (AmbiguousSearch fc rho s xs)
  = AmbiguousSearch fc <$> onNames to gam rho <*> onNames to gam s <*> traverse (onNames to gam) xs
onNamesError to gam (AllFailed xs) = AllFailed <$> failed xs
  where
    failed : List (Maybe Name, Error) -> Core (List (Maybe Name, Error))
    failed [] = pure []
    failed ((mn, err) :: es)
        = do mn' <- traverseOpt (onNames to gam) mn
             err' <- onNamesError to gam err
             pure ((mn', err') :: !(failed es))
onNamesError to gam (RecordTypeNeeded fc rho) = RecordTypeNeeded fc <$> onNames to gam rho
onNamesError to gam (NotRecordField fc x mn) = NotRecordField fc x <$> traverseOpt (onNames to gam) mn
onNamesError to gam (NotRecordType fc n) = NotRecordType fc <$> onNames to gam n
onNamesError to gam (InvalidArgs fc rho xs s) = InvalidArgs fc <$> onNames to gam rho <*> traverse (onNames to gam) xs <*> onNames to gam s
onNamesError to gam (TryWithImplicits fc rho xs)
  = TryWithImplicits fc <$> onNames to gam rho
     <*> for xs (\ (n, t) => (,) <$> onNames to gam n <*> onNames to gam t)
onNamesError to gam (BadUnboundImplicit fc rho n s) = BadUnboundImplicit fc <$> onNames to gam rho <*> onNames to gam n <*> onNames to gam s
onNamesError to _ (CantSolveGoal fc gam rho s Nothing)
  = CantSolveGoal fc gam <$> onNames to gam rho <*> onNames to gam s <*> pure Nothing
onNamesError to _ (CantSolveGoal fc gam rho s (Just err))
  = CantSolveGoal fc gam <$> onNames to gam rho <*> onNames to gam s <*> (Just <$> onNamesError to gam err)
onNamesError to gam (DeterminingArg fc n x rho s)
  = DeterminingArg fc <$> onNames to gam n <*> pure x <*> onNames to gam rho <*> onNames to gam s
onNamesError to _ (GrowingSearch fc gam e l hs)
  = GrowingSearch fc gam <$> onNames to gam e <*> onNames to gam l <*> traverse (onNames to gam) hs
onNamesError to gam (UnsolvedHoles xs) = UnsolvedHoles <$> traverse (traversePair (onNames to gam)) xs
onNamesError to gam (CantInferArgType fc rho n n1 s)
  = CantInferArgType fc <$> onNames to gam rho <*> onNames to gam n <*> onNames to gam n1 <*> onNames to gam s
onNamesError to gam (SolvedNamedHole fc rho n s) = SolvedNamedHole fc <$> onNames to gam rho <*> onNames to gam n <*> onNames to gam s
onNamesError to gam (VisibilityError fc x n y n1) = VisibilityError fc x <$> onNames to gam n <*> pure y <*> onNames to gam n1
onNamesError to gam (NonLinearPattern fc n) = NonLinearPattern fc <$> onNames to gam  n
onNamesError to gam (BadPattern fc n) = BadPattern fc <$> onNames to gam n
onNamesError to gam (NoDeclaration fc n) = NoDeclaration fc <$> onNames to gam n
onNamesError to gam (AlreadyDefined fc n) = AlreadyDefined fc <$> onNames to gam n
onNamesError to gam (NotFunctionType fc rho s) = NotFunctionType fc <$> onNames to gam rho <*> onNames to gam s
onNamesError to gam (RewriteNoChange fc rho s t) = RewriteNoChange fc <$> onNames to gam rho <*> onNames to gam s <*> onNames to gam t
onNamesError to gam (NotRewriteRule fc rho s) = NotRewriteRule fc <$> onNames to gam rho <*> onNames to gam s
onNamesError to gam (CaseCompile fc n x) = CaseCompile fc <$> onNames to gam n <*> pure x
onNamesError to gam (MatchTooSpecific fc rho s) = MatchTooSpecific fc <$> onNames to gam rho <*> onNames to gam s
onNamesError to gam (BadDotPattern fc rho x s t)
  = BadDotPattern fc <$> onNames to gam rho <*> pure x <*> onNames to gam s <*> onNames to gam t
onNamesError to gam (FailingWrongError fc x (e ::: es))
    = do e' <- onNamesError to gam e
         pure (FailingWrongError fc x (e' ::: !(errors es)))
  where
    errors : List Error -> Core (List Error)
    errors [] = pure []
    errors (err :: errs) = pure (!(onNamesError to gam err) :: !(errors errs))
onNamesError to gam (InType fc n err) = InType fc <$> onNames to gam n <*> onNamesError to gam err
onNamesError to gam (InCon n err) = InCon <$> traverse (onNames to gam) n <*> onNamesError to gam err
onNamesError to gam (InLHS fc n err) = InLHS fc <$> onNames to gam n <*> onNamesError to gam err
onNamesError to gam (InRHS fc n err) = InRHS fc <$> onNames to gam n <*> onNamesError to gam err
onNamesError to gam (WarningAsError wrn) = WarningAsError <$> onNames to gam wrn
onNamesError to gam (OperatorBindingMismatch fc expected actual op rhs candidates)
    = OperatorBindingMismatch fc expected actual
        <$> either (map Left . onNames to gam) (map Right . onNames to gam) op
        <*> pure rhs <*> pure candidates
onNamesError _ _ err = pure err

export
HasNames Error where
  onNames = onNamesError

export
HasNames Totality where
  onNames to gam (MkTotality t c) = [| MkTotality (onNames to gam t) (onNames to gam c) |]

export
HasNames SCCall where
  onNames to gam sc = (\n => { fnCall := n } sc) <$> onNames to gam (fnCall sc)

export
HasNames a => HasNames (Maybe a) where
  onNames to gam = traverseOpt (onNames to gam)

||| An `import` of a module: where it is written, whether it re-exports,
||| the module, and the namespace it is imported as. The parser makes it and
||| the TTC keeps it, so a reader of a module's imports reads this fact.
public export
record Import where
  constructor MkImport
  loc : FC
  reexport : Bool
  path : ModuleIdent
  nameAs : Namespace

%prefix_record_projections off

||| Live dependencies keep their source path for diagnostics and a private
||| interface image. Checked definitions never escape into a disk build.
public export
data TTCSource = OnDisk String | InSession String Binary

export
sourcePath : TTCSource -> String
sourcePath (OnDisk path) = path
sourcePath (InSession path _) = path

||| The module, visibility and namespace of an import. Only modules in
||| this build keep the source facts needed by the frontend audit.
public export
record Loaded where
  constructor MkLoaded
  ident : ModuleIdent
  reexported : Bool
  readAs : Namespace
  localSource : Maybe (List PragmaUse, SourceSpelling)

||| Whether two `Found` origins denote the same build dir, package install, or extra dir.
export
sameFound : Found -> Found -> Bool
sameFound InBuild InBuild = True
sameFound (InPackage p) (InPackage q) =
  p.name == q.name && p.version == q.version && p.dir == q.dir
sameFound (InExtraDir a) (InExtraDir b) = a == b
sameFound _ _ = False

||| A module's verified TTC as settled in this session: its source, where it
||| was found, and the module number. Constructor is private so only
||| `recordCheckedFile` can mint one after TTC verification succeeds.
export
data CheckedFile : Type where
  MkCheckedFile : (file : TTCSource) -> (foundIn : Found) -> (numbered : ModuleNumber) -> CheckedFile

export
checkedSource : CheckedFile -> TTCSource
checkedSource (MkCheckedFile src _ _) = src

export
checkedOrigin : CheckedFile -> Found
checkedOrigin (MkCheckedFile _ origin _) = origin

export
checkedNumber : CheckedFile -> ModuleNumber
checkedNumber (MkCheckedFile _ _ num) = num

||| What the head of a module's TTC file says: its build key, totality
||| requirement, whether the module was checked with warnings, and the key of
||| each module it imports.
public export
record TTCHead where
  constructor MkTTCHead
  headKey : Digest
  headTotalReq : TotalReq
  headHadWarnings : Bool
  headDepDigests : List (ModuleIdent, Digest)

||| What a module's TTC file holds, in the file's order, for every reader:
||| its names and definitions are entries any context takes as they are, and
||| its syntax, whose type is above this module, stays the file's bytes.
public export
record ModuleFile where
  constructor MkModuleFile
  tables : FileTables
  imports : List Import
  uses : List PragmaUse
  spelling : SourceSpelling
  syntax : Binary
  definitions : List (Name, ContextEntry)
  autos : List (Name, Bool)
  hints : List (Name, Name, Bool)
  nextVar : Int
  inside : Namespace
  nested : List Namespace
  pairs : Maybe PairNames
  rewrites : Maybe RewriteNames
  prims : PrimNames

||| Label for the session's table of what it found of the modules' files.
export
data Files : Type where

-- A general Error can close over the same mutable module table. Only the
-- inputs of an installed-interface failure belong in a replayable read.
public export
data InterfaceFailure
  = MissingInterface FC ModuleIdent
  | InterfaceConflict FC String
  | InterfaceFile String FileError
  | InterfaceTTC TTCErrorMsg
  | InterfaceInternal String

public export
data SnapshotRead
  = SawLocal ModuleIdent String Digest
  | UnreadableLocal String FileError
  | ShadowedLocal ModuleIdent String Digest
  | AbsentLocal ModuleIdent
  | AmbiguousLocal ModuleIdent (List String)
  | SawPackage ModuleIdent Found Digest
  | RejectedPackage ModuleIdent (Maybe InterfaceFailure)

||| What the session found of the modules' TTC files, each found once and
||| kept by every context the session makes (a module's, a reload's, a
||| branch's): each module's number, given where the session first finds
||| the module, the one table its name keys; and by that number, where the
||| module's file is, and the file itself once read, which every reader
||| takes from here. A file the session writes is found where it was written,
||| as a settled module has a file, and what was read goes when a snapshot begins.
public export
record ModuleFiles where
  constructor MkModuleFiles
  numbers : SortedMap ModuleIdent ModuleNumber
  next : Int
  found : IntMap CheckedFile
  images : IntMap (CheckedTTC TTCHead ModuleFile)
  -- Of each module whose names `holders` has, by its number, the transitive
  -- closure of modules it imports (computed once bottom-up in `holdNames`).
  reachable : IntMap (SortedMap ModuleIdent ())
  -- The modules whose files hold each name a user wrote.
  holders : NameMap (List ModuleIdent)
  -- Two modules that each define a name, neither reading the other.
  clashes : List (Name, ModuleIdent, ModuleIdent)
  -- The key of each module this snapshot verified or made, or `Nothing`
  -- until it has. All it imports have the keys its file records.
  settled : IntMap (Maybe Digest)
  snapshotReads : Maybe (List SnapshotRead)

export
sawInput : Ref Files ModuleFiles -> SnapshotRead -> Core ()
sawInput files read = update Files @{files} { snapshotReads $= map (read ::) }

||| Register a verified `CheckedTTC` image under `files` and mint its sealed
||| `CheckedFile`. Sole constructor of `CheckedFile` in the compiler.
export
recordCheckedFile : Ref Files ModuleFiles -> ModuleNumber -> TTCSource -> Found ->
                    CheckedTTC TTCHead ModuleFile -> Core CheckedFile
recordCheckedFile files num src origin img = do
  let cf = MkCheckedFile src origin num
  update Files @{files} { found $= IntMap.insert num.number cf, images $= IntMap.insert num.number img }
  pure cf

%prefix_record_projections on

public export
record Defs where
  constructor MkDefs
  gamma : Context
  mutData : List Name -- Currently declared but undefined data types
  currentNS : Namespace -- namespace for current definitions
  ownNS : Namespace -- the checked file's own, which no other file has
  nestedNS : List Namespace -- other nested namespaces we can look in
  options : Options
  toSave : NameMap ()
  typeHints : NameMap (List (Name, Bool))
     -- ^ a mapping from type names to hints (and a flag setting whether it's
     -- a "direct" hint). Direct hints are searched first (as part of a group)
     -- the indirect hints. Indirect hints, in practice, are used to find
     -- instances of parent interfaces, and we don't search these until we've
     -- tried to find a direct result via a constructor or a top level hint.
  autoHints : NameMap Bool
     -- ^ global search hints. A mapping from the hint name, to whether it is
     -- a "default hint". A default hint is used only if all other attempts
     -- to search fail (this flag is really only intended as a mechanism
     -- for defaulting of literals)
  openHints : NameMap ()
     -- ^ currently open global hints; just for the rest of this module (not exported)
     -- and prioritised
  localHints : NameMap ()
     -- ^ Hints defined in the current environment
  saveTypeHints : List (Name, Name, Bool)
     -- We don't look up anything in here, it's merely for saving out to TTC.
     -- We save the hints in the 'GlobalDef' itself for faster lookup.
  saveAutoHints : List (Name, Bool)
  imported : List Import
     -- ^ the modules this module imports, each where its `import` is
  pragmaUses : List PragmaUse
     -- ^ the pragmas this module writes, each where it is written
  sourceSpelling : SourceSpelling
     -- ^ what this module's source spells
  externalHoleSites : List (Ident, FC)
     -- ^ explicit holes written in imported packages and extra directories
  allImported : List Loaded
     -- ^ imports already loaded in this context, most recent first
  warnings : List Warning
     -- ^ as yet unreported warnings
  files : Ref Files ModuleFiles
     -- ^ the session's, shared by every context it makes
  frontiers : IntMap (List Int)
     -- ^ per solved unknown, the unsolved unknowns its solution reaches,
     -- as read from the solutions this context holds: kept beside them, so
     -- that every restore of a context restores what was read from it

-- Label for context references
export
data Ctxt : Type where


||| A context holding nothing, over the session's table of identifiers and
||| what the session found of the modules' files, and of the work it did.
initDefsWith : Ref Interned Idents -> Ref Files ModuleFiles -> TimeTracer -> Core Defs
initDefsWith ids files work
    = do w <- coreLift freshContextWorld
         gam <- initCtxt ids work w
         opts <- defaults
         pure $ MkDefs
           { gamma = gam
           , mutData = []
           , currentNS = mainNS
           , ownNS = mainNS
           , nestedNS = []
           , options = opts
           , toSave = empty
           , typeHints = empty
           , autoHints = empty
           , openHints = empty
           , localHints = empty
           , saveTypeHints = []
           , saveAutoHints = []
           , imported = []
           , pragmaUses = []
           , sourceSpelling = MkSourceSpelling [] []
           , externalHoleSites = []
           , allImported = []
           , warnings = []
           , files = files
           , frontiers = empty
           }

||| Every session owns its identifiers, files and world sequence.
export
initDefs : {default TracerOff tracer : TimeTracer} -> Core Defs
initDefs {tracer} = do
  ids <- newRef Interned !(coreLift seededSession)
  files <- newRef Files (MkModuleFiles empty 0 empty empty empty empty [] empty Nothing)
  initDefsWith ids files tracer

||| A module's number in the session: the one it was given when the session
||| first found it, or the next, given now, where it is first found.
export
moduleNumber : Ref Files ModuleFiles -> ModuleIdent -> Core ModuleNumber
moduleNumber files m
    = do t <- get Files @{files}
         case lookup m t.numbers of
              Just n => pure n
              Nothing => do let n = MkModuleNumber t.next m
                            put Files @{files} ({ numbers $= insert m n, next $= (+ 1) } t)
                            pure n

||| Where a module's file is, once the module is settled.
export
foundFile : ModuleFiles -> ModuleIdent -> Maybe CheckedFile
foundFile files m = lookup m files.numbers >>= \n => lookup n.number files.found

export
settledKey : ModuleFiles -> ModuleIdent -> Maybe Digest
settledKey files m = lookup m files.numbers >>= \n => join (lookup n.number files.settled)

||| The identifier spelled so, from the session's table: the one met before,
||| or a new one. Text becomes an identifier only here, where it enters the
||| compiler (a source's tokens, a TTC's names, a name the elaborator makes
||| from text); everything after compares identifiers by id.
internWith : (ids : Ref Interned Idents) -> String -> Core Ident
internWith ids s
    = do t <- get Interned @{ids}
         (i, mt') <- coreLift (internSession s t)
         whenJust mt' (put Interned @{ids})
         pure i

export
intern : {auto c : Ref Ctxt Defs} -> String -> Core Ident
intern s = internWith (!(get Ctxt)).gamma.idents s

||| Import the spelling of each component. Identifier ordinals and namespace
||| hashes belong to the context that first encountered the name.
export
localModuleName : {auto c : Ref Ctxt Defs} -> ModuleIdent -> Core ModuleIdent
localModuleName m = unsafeFoldModuleIdent <$> traverse (intern . (.text)) (unsafeUnfoldModuleIdent m)

||| A user name spelled as text: `_` is no name, `.x` the field `x`.
export
internUserName : {auto c : Ref Ctxt Defs} -> String -> Core UserName
internUserName "_" = pure Underscore
internUserName str
    = case strUncons str of
           Just ('.', n) => Field <$> intern n
           _ => Basic <$> intern str

||| The identifier a name's root (`nameRoot`) is spelled by: the name's own,
||| reused, and interned only for the text a block's or a resolved name's
||| root is printed as, which no identifier holds.
export
rootIdent : {auto c : Ref Ctxt Defs} -> Name -> Core Ident
rootIdent (NS _ n) = rootIdent n
rootIdent (UN (Basic i)) = pure i
rootIdent (UN (Field i)) = pure i
rootIdent (UN Underscore) = pure (known K_)
rootIdent (MN i _) = pure i
rootIdent (PV n _) = rootIdent n
rootIdent (DN _ n) = rootIdent n
rootIdent (Nested _ n) = rootIdent n
rootIdent n = intern (nameRoot n)

-- No counter exists outside a recorded invocation. Readers which already
-- own the context can charge it without fetching the current definitions.
%inline
export
chargeWork : TimeTracer -> (WorkDone -> WorkDone) -> Core ()
chargeWork TracerOff _ = pure ()
chargeWork (TracerOn session) f = coreLift (modifyIORef session.counters f)

export
countWork : {auto c : Ref Ctxt Defs} -> (WorkDone -> WorkDone) -> Core ()
countWork f = chargeWork (gamma !(get Ctxt)).sessionTrace f

-- Reset the context, except for the options the session chose. Of what an
-- earlier module set, only `%logging`, a session option, reaches the next.
export
clearCtxt : {auto c : Ref Ctxt Defs} ->
            Core ()
clearCtxt
    = do defs <- get Ctxt
         let opts = defs.options
         put Ctxt ({ options := sessionOptions opts.dirs opts.printing opts.session }
                   !(initDefsWith defs.gamma.idents defs.files defs.gamma.sessionTrace))

getVisibility : {auto c : Ref Ctxt Defs} ->
                FC -> Name -> Core (WithDefault Visibility Private)
getVisibility fc n
    = do defs <- get Ctxt
         Just def <- lookupCtxtExact n (gamma defs)
              | Nothing => throw (UndefinedName fc n)
         pure $ visibility def

export
ambiguousName : {auto c : Ref Ctxt Defs} -> FC
             -> Name -> List Name
             -> Core a
ambiguousName fc n ns = do
  ns <- filterM (\x => pure $ !(collapseDefault <$> getVisibility fc x) /= Private) ns
  case ns of
    [] =>         throw (UndefinedName fc n)
    ns => throw $ AmbiguousName fc ns

-- If the name is aliased, get the alias
export
aliasName : {auto c : Ref Ctxt Defs} ->
            Name -> Core Name
aliasName fulln
    = do defs <- get Ctxt
         let Just r = userNameRoot fulln
                | Nothing => pure fulln
         let Just ps = lookup r (possibles (gamma defs))
                | Nothing => pure fulln
         -- An entry's own name is spelled as it is named: no alias.
         pure (maybe fulln spelled (find (\p => p.named == fulln && p.spelled /= fulln) ps))

export
addDef : {auto c : Ref Ctxt Defs} ->
         Name -> GlobalDef -> Core Int
addDef n def
    = do defs <- get Ctxt
         (idx, gam') <- addCtxt n def (gamma defs)
         put Ctxt ({ gamma := gam' } defs)
         pure idx

export
writeEntry : {auto c : Ref Ctxt Defs} -> Name -> ContextEntry -> Core Int
writeEntry n entry
    = do defs <- get Ctxt
         (idx, gam') <- addEntry n entry (gamma defs)
         put Ctxt ({ gamma := gam' } defs)
         pure idx

export
addContextAlias : {auto c : Ref Ctxt Defs} ->
                  Name -> Name -> Core ()
addContextAlias alias full
    = do defs <- get Ctxt
         (idx, gam) <- getPosition full (gamma defs)
         let already = case userNameRoot alias of
                            Nothing => True
                            Just nr => case UserNameMap.lookup nr (possibles gam) of
                                            Nothing => False
                                            Just ps => any (\p => p.spelled == alias && p.named == full && p.position == idx) ps
         unless already $
           put Ctxt ({ gamma := { possibles $= addPossible (MkPossibleName alias full idx) } gam } defs)

export
addBuiltin : {arity : _} ->
             {auto x : Ref Ctxt Defs} ->
             Name -> ClosedTerm -> Totality ->
             PrimFn arity -> Core ()
addBuiltin n ty tot op
   = do ignore $
       addDef n $ MkGlobalDef
         { location = emptyFC
         , fullname = n
         , type = ty
         , eraseArgs = NatSet.empty
         , specArgs = NatSet.empty
         , multiplicity = top
         , localVars = Scope.empty
         , visibility = specified Public
         , totality = tot
         , isEscapeHatch = False
         , flags = [Inline]
         , refersToM = Nothing
          , invertible = False
         , noCycles = False
         , definition = Builtin op
         , sizeChange = []
         , belongsTo = OwnDefinition
         }

||| The definition a block made in elaborating the definition at entry
||| `parent` belongs to (`BlockOf`): what the parent belongs to where the
||| parent is a block itself, else the parent, so a block nested in blocks
||| belongs to the outermost, read off the parent once, where the block is
||| made. A parent the context holds no definition at is no block.
export
blockOwner : {auto c : Ref Ctxt Defs} -> (parent : Int) -> Core Name
blockOwner parent
    = do defs <- get Ctxt
         pure $ case !(lookupCtxtExactById parent (gamma defs)) of
                     Just p => case belongsTo p of
                                    BlockOf owner => owner
                                    OwnDefinition => Resolved parent
                     Nothing => Resolved parent

-- Read a binding preserving its LoadedDef owner if it was loaded from a TTC.
bindingOf : Context -> FC -> Name -> Core (Either GlobalDef LoadedDef, Bool)
bindingOf ctxt fc n
    = maybe (throw (UndefinedName fc n)) pure !(lookupBindingOf ctxt n)

writeUpdatedBinding : {auto c : Ref Ctxt Defs} -> Name -> Either GlobalDef LoadedDef -> Bool -> Core ()
writeUpdatedBinding n binding True = ignore $ writeEntry n (Decoded binding)
writeUpdatedBinding n binding False
    = do defs <- get Ctxt
         rev <- freshWriteRev defs.gamma
         put Ctxt ({ gamma $= { unimportedOverrides $= NameMap.insert n binding
                              , unimportedRevs $= NameMap.insert n rev } } defs)

||| Record a termination verdict for an unimported definition rollback-safely,
||| minting a fresh non-recycled revision so cached reads invalidate cleanly.
export
recordReachedVerdict : {auto c : Ref Ctxt Defs} -> Name -> Terminating -> Core ()
recordReachedVerdict n tot
    = do defs <- get Ctxt
         rev <- freshWriteRev defs.gamma
         put Ctxt ({ gamma $= { reachedVerdicts $= NameMap.insert n tot
                              , unimportedRevs $= NameMap.insert n rev } } defs)

export
updateDef : {auto c : Ref Ctxt Defs} ->
            Name -> (Def -> Maybe Def) -> Core ()
updateDef n fdef
    = do defs <- get Ctxt
         Just (binding, inMain) <- lookupBindingOf (gamma defs) n | Nothing => pure ()
         whenJust (fdef (definition (either id snd binding))) $ \def' =>
           writeUpdatedBinding n (mapBinding { definition := def' } binding) inMain

-- The definition `n` names, which there must be.
export
definitionOf : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core GlobalDef
definitionOf fc n
    = do defs <- get Ctxt
         Just def <- lookupCtxtExact n (gamma defs)
              | Nothing => throw (UndefinedName fc n)
         pure def

-- What is recorded of a definition there is: it defines nothing, so it is
-- written past the check of a new one (`addCtxt`), preserving LoadedDef owner.
export
changeDef : {auto c : Ref Ctxt Defs} -> FC -> Name -> (GlobalDef -> GlobalDef) -> Core ()
changeDef fc n change
    = do defs <- get Ctxt
         (binding, inMain) <- bindingOf (gamma defs) fc n
         writeUpdatedBinding n (mapBinding change binding) inMain

export
updateTy : {auto c : Ref Ctxt Defs} ->
           Int -> ClosedTerm -> Core ()
updateTy i ty = changeDef emptyFC (Resolved i) { type := ty }

export
setCtxt : {auto c : Ref Ctxt Defs} -> Context -> Core ()
setCtxt gam = update Ctxt { gamma := gam }

export
resolveName : {auto c : Ref Ctxt Defs} ->
            Name -> Core Int
resolveName (Resolved idx) = pure idx
resolveName n
  = do defs <- get Ctxt
       (i, gam') <- getPosition n (gamma defs)
       setCtxt gam'
       pure i

export
addName : {auto c : Ref Ctxt Defs} ->
          Name -> Core Int
addName (Resolved idx) = pure idx
addName n
  = do defs <- get Ctxt
       (i, gam') <- newEntry n (gamma defs)
       setCtxt gam'
       pure i

-- Call this before trying alternative elaborations, so that updates to the
-- context are put in the staging area rather than writing over the mutable
-- array of definitions.
-- Returns the old context (the one we'll go back to if the branch fails)
export
branch : {auto c : Ref Ctxt Defs} ->
       Core Defs
branch
  = do ctxt <- get Ctxt
       gam' <- branchCtxt (gamma ctxt)
       setCtxt gam'
       pure ctxt

-- Call this after trying an elaboration to commit any changes to the mutable
-- array of definitions once we know they're correct. Only actually commits
-- when we're right back at the top level
export
commit : {auto c : Ref Ctxt Defs} ->
       Core ()
commit
  = do defs <- get Ctxt
       gam' <- commitCtxt (gamma defs)
       setCtxt gam'

export
depth : {auto c : Ref Ctxt Defs} ->
      Core Nat
depth = cast . branchDepth . gamma <$> get Ctxt

-- Explicitly note that the name should be saved when writing out a .ttc
export
addToSave : {auto c : Ref Ctxt Defs} ->
          Name -> Core ()
addToSave n_in
  = do defs <- get Ctxt
       n <- full (gamma defs) n_in
       put Ctxt ({ toSave $= insert n () } defs)

||| The names the module saves, in the order of their content: the order
||| its file holds their definitions in and its totality check meets them
||| in, the same in every session, whichever name the session met first.
export
savedNames : Defs -> List Name
savedNames defs = sortBy contentOrder (keys (toSave defs))

-- Specific lookup functions
lookupExactBy : (GlobalDef -> a) -> Name -> Context ->
              Core (Maybe a)
lookupExactBy fn n gam
  = do Just gdef <- lookupCtxtExact n gam
            | Nothing => pure Nothing
       pure (Just (fn gdef))

export
lookupNameBy : (GlobalDef -> a) -> Name -> Context ->
             Core (List (Name, Int, a))
lookupNameBy fn n gam
  = do gdef <- lookupCtxtName n gam
       pure (map (\ (n, i, gd) => (n, i, fn gd)) gdef)

export
lookupDefExact : Name -> Context -> Core (Maybe Def)
lookupDefExact = lookupExactBy definition

lookupDefName : Name -> Context -> Core (List (Name, Int, Def))
lookupDefName = lookupNameBy definition

export
lookupTyExact : Name -> Context -> Core (Maybe ClosedTerm)
lookupTyExact = lookupExactBy (.type)

export
lookupTyName : Name -> Context -> Core (List (Name, Int, ClosedTerm))
lookupTyName = lookupNameBy (.type)

-- private names are only visible in this namespace if their namespace
-- is the current namespace (or an outer one)
-- that is: the namespace of 'n' is a parent of nspace
export
visibleIn : Namespace -> Name -> Visibility -> Bool
visibleIn nspace (NS ns n) Private = isParentOf ns nspace
-- Public and Export names are always visible
visibleIn nspace n _ = True

export
visibleInAny : List Namespace -> Name -> Visibility -> Bool
visibleInAny nss n vis = holdsForSome (\ns => visibleIn ns n vis) nss

reducibleIn : Namespace -> Name -> Visibility -> Bool
reducibleIn nspace (NS ns (UN n)) Export = isParentOf ns nspace
reducibleIn nspace (NS ns (UN n)) Private = isParentOf ns nspace
reducibleIn nspace n _ = True

export
reducibleInAny : List Namespace -> Name -> Visibility -> Bool
reducibleInAny nss n vis = holdsForSome (\ns => reducibleIn ns n vis) nss

export
toFullNames : {auto c : Ref Ctxt Defs} ->
              HasNames a => a -> Core a
toFullNames t
    = do defs <- get Ctxt
         full (gamma defs) t

export
toResolvedNames : {auto c : Ref Ctxt Defs} ->
                  HasNames a => a -> Core a
toResolvedNames t
    = do defs <- get Ctxt
         resolved (gamma defs) t

export
setIsEscapeHatch : {auto c : Ref Ctxt Defs} ->
  FC -> Name -> Core ()
setIsEscapeHatch fc n = changeDef fc n { isEscapeHatch := True }

export
isTrustedTotal : GlobalDef -> Bool
isTrustedTotal gd = case (gd.totality.isTerminating, gd.totality.isCovering) of
  (IsTerminating, IsCovering) =>
    not gd.isEscapeHatch &&
    not (any (usesAssertion . snd) (refersTo gd)) &&
    case gd.definition of
      PMDef {} => True
      DCon {} => True
      TCon {} => True
      Builtin {} => True
      _ => False
  _ => False

export
setFlag : {auto c : Ref Ctxt Defs} ->
        FC -> Name -> DefFlag -> Core ()
setFlag fc n fl = changeDef fc n { flags $= \fs => fl :: filter (/= fl) fs }

export
hasFlag : {auto c : Ref Ctxt Defs} ->
          FC -> Name -> DefFlag -> Core Bool
hasFlag fc n fl = pure (fl `elem` flags !(definitionOf fc n))

export
setSizeChange : {auto c : Ref Ctxt Defs} ->
                FC -> Name -> List SCCall -> Core ()
setSizeChange loc n sc = changeDef loc n { sizeChange := sc }

export
setCovering : {auto c : Ref Ctxt Defs} ->
              FC -> Name -> Covering -> Core ()
setCovering loc n tot = changeDef loc n { totality->isCovering := tot }

export
setTerminating : {auto c : Ref Ctxt Defs} ->
                 FC -> Name -> Terminating -> Core ()
setTerminating loc n tot = changeDef loc n { totality->isTerminating := tot }

export
getTotality : {auto c : Ref Ctxt Defs} ->
              FC -> Name -> Core Totality
getTotality loc n = totality <$> definitionOf loc n

-- What is recorded of a type constructor there is, which is read once.
-- Preserves LoadedDef owner when modifying a loaded definition.
changeTyCon : {auto c : Ref Ctxt Defs} -> FC -> Name ->
              (GlobalDef -> (arity : Nat) -> (params, dets : NatSet) -> TypeFlags -> List Name ->
               Maybe (List Name) -> Maybe NatSet -> Core Def) -> Core ()
changeTyCon fc n change
    = do g <- definitionOf fc n
         let TCon a ps dets fl ms cons det = definition g
              | _ => throw (GenericMsg fc (show (fullname g) ++ " is not a type constructor"))
         def' <- change g a ps dets fl ms cons det
         changeDef fc n { definition := def' }

export
setMutWith : {auto c : Ref Ctxt Defs} ->
             FC -> Name -> List Name -> Core ()
setMutWith fc tn tns
    = changeTyCon fc tn $ \_, a, ps, dets, fl, _, cons, det => pure (TCon a ps dets fl tns cons det)

export
addMutData : {auto c : Ref Ctxt Defs} ->
             Name -> Core ()
addMutData n = update Ctxt { mutData $= (n ::) }

export
dropMutData : {auto c : Ref Ctxt Defs} ->
              Name -> Core ()
dropMutData n = update Ctxt { mutData $= filter (/= n) }

export
setDetermining : {auto c : Ref Ctxt Defs} ->
                 FC -> Name -> List1 Name -> Core ()
setDetermining fc tyn args
    = changeTyCon fc tyn $ \g, a, ps, _, fl, ms, cons, det =>
        do apos <- getPos 0 (forget args) g.type
           pure (TCon a ps apos fl ms cons det)
  where
    -- Type isn't normalised, but the argument names refer to those given
    -- explicitly in the type, so there's no need.
    getPos : Nat -> List Name -> Term vs -> Core NatSet
    getPos i ns (Bind _ x (Pi {}) sc)
        = if x `elem` ns
             then do rest <- getPos (1 + i) (filter (/=x) ns) sc
                     pure $ insert i rest
             else getPos (1 + i) ns sc
    getPos _ [] _ = pure NatSet.empty
    getPos _ ns ty = throw (GenericMsg fc ("Unknown determining arguments: "
                           ++ showSep ", " (map show ns)))

export
setUniqueSearch : {auto c : Ref Ctxt Defs} ->
                  FC -> Name -> Bool -> Core ()
setUniqueSearch fc tyn u
    = changeTyCon fc tyn $ \_, a, ps, dets, fl, ms, cons, det =>
        pure (TCon a ps dets ({ uniqueAuto := u } fl) ms cons det)

export
setExternal : {auto c : Ref Ctxt Defs} ->
              FC -> Name -> Bool -> Core ()
setExternal fc tyn u
    = changeTyCon fc tyn $ \_, a, ps, dets, fl, ms, cons, det =>
        pure (TCon a ps dets ({ external := u } fl) ms cons det)

export
addHintFor : {auto c : Ref Ctxt Defs} ->
             FC -> Name -> Name -> Bool -> Bool -> Core ()
addHintFor fc tyn_in hintn_in direct loading
    = do defs <- get Ctxt
         tyn <- toFullNames tyn_in
          -- ^ We have to index by full name because of the order we load -
          -- the name may not be resolved yet when we load the hints.
          -- Revisit if this turns out to be a bottleneck (it seems unlikely)
         hintn <- toResolvedNames hintn_in

         let hs = case lookup tyn (typeHints defs) of
                       Just hs => hs
                       Nothing => []
         if loading
            then put Ctxt
                     ({ typeHints $= insert tyn ((hintn, direct) :: hs) } defs)
            else put Ctxt
                     ({ typeHints $= insert tyn ((hintn, direct) :: hs),
                        saveTypeHints $= ((tyn, hintn, direct) :: ) } defs)

export
addGlobalHint : {auto c : Ref Ctxt Defs} ->
                Name -> Bool -> Core ()
addGlobalHint hintn_in isdef
    = do hintn <- toResolvedNames hintn_in
         update Ctxt { autoHints $= insert hintn isdef,
                       saveAutoHints $= ((hintn, isdef) ::) }

export
addLocalHint : {auto c : Ref Ctxt Defs} ->
               Name -> Core ()
addLocalHint hintn_in
    = do hintn <- toResolvedNames hintn_in
         update Ctxt { localHints $= insert hintn () }

||| Run an action with a fresh read ledger, restoring any previous ledger on
||| both success and failure, and replaying captured reads into any enclosing
||| ledger so nested/memoized hits contribute every read they skipped.
withReadLog : {auto c : Ref Ctxt Defs} -> (Defs -> Core a) -> Core (a, List QueryRead)
withReadLog act = do
  defs0 <- get Ctxt
  let prev = defs0.gamma.readLog
  ref <- coreLift (newIORef (MkReadLedger [<]))
  let defsActive = { gamma->readLog := Just ref } defs0
  put Ctxt defsActive
  res <- catch (Right <$> act defsActive) (\e => pure (Left e))
  update Ctxt { gamma->readLog := prev }
  captured <- (<>> []) . (.reads) <$> coreLift (readIORef ref)
  whenJust prev $ \outer =>
    coreLift (modifyIORef outer { reads $= (<>< captured) })
  case res of
    Left err => throw err
    Right x  => pure (x, captured)

observeHints : Context -> List (Name, Bool) -> Core (List ObservedHint)
observeHints gam [] = pure []
observeHints gam ((nm, fl) :: rest) = do
  fn <- full gam nm
  let rev = defRevision fn gam
  (MkObservedHint fn fl (isHidden fn gam) rev ::) <$> observeHints gam rest

recordHints : Defs -> List (Name, Bool) -> (List ObservedHint -> QueryRead) -> Core ()
recordHints defs hs mk = when (isJust defs.gamma.readLog) $ do
  obs <- observeHints ({ readLog := Nothing } defs.gamma) hs
  recordQuery defs.gamma (mk obs)

||| Query namespace visibility while recording the positive or negative read.
export
queryVisibleNS : Context -> Namespace -> Core Bool
queryVisibleNS ctxt ns = do
  let vis = isJust (SortedMap.lookup ns ctxt.visibleNS)
  recordQuery ctxt (ReadVisibleNS ns vis)
  pure vis

||| Query type hints for a resolved target name while recording portable hint observations.
export
queryTypeHints : Defs -> Name -> Core (List (Name, Bool))
queryTypeHints defs target = do
  let hs = fromMaybe [] (NameMap.lookup target (typeHints defs))
  recordHints defs hs (ReadTypeHints target)
  pure hs

||| Query auto hints while recording portable hint observations.
export
queryAutoHints : Defs -> Core (List (Name, Bool))
queryAutoHints defs = do
  let hs = NameMap.toList (autoHints defs)
  recordHints defs hs ReadAutoHints
  pure hs

||| Query open hints while recording portable hint observations.
export
queryOpenHints : Defs -> Core (List (Name, ()))
queryOpenHints defs = do
  let hs = NameMap.toList (openHints defs)
  recordHints defs (map (\(n, ()) => (n, True)) hs) ReadOpenHints
  pure hs

||| Query local hints while recording portable hint observations.
export
queryLocalHints : Defs -> Core (List (Name, ()))
queryLocalHints defs = do
  let hs = NameMap.toList (localHints defs)
  recordHints defs (map (\(n, ()) => (n, True)) hs) ReadLocalHints
  pure hs

visOutcomeOf : Defs -> FC -> GlobalDef -> (Maybe Error, VisibilityOutcome)
visOutcomeOf defs fc def = case def.fullname of
  n@(NS ns x) =>
    let encloses = \p => isParentOf p ns
        imported = \p => isJust (SortedMap.lookup p defs.gamma.visibleNS)
        here = case (def.belongsTo, x) of
          (BlockOf _, CaseBlock {}) => ns == defs.ownNS
          (BlockOf _, WithBlock {}) => ns == defs.ownNS
          _ => False
    in if here then (Nothing, VisAllowed)
       else if maybe False encloses (outermost defs.currentNS)
            || holdsForSome encloses defs.nestedNS || holdsForSome imported (parentsOf ns)
         then if visibleInAny (defs.currentNS :: defs.nestedNS) n (collapseDefault def.visibility)
                then (Nothing, VisAllowed)
                else (Just (InvisibleName fc n Nothing), VisInvisible Nothing)
         else (Just (InvisibleName fc n (Just ns)), VisInvisible (Just ns))
  _ => (Nothing, VisAllowed)

||| Check visibility in the active namespace search context and record the
||| exact outcome (`VisAllowed` vs `VisInvisible`) when read logging is active.
export
checkVisibility : Defs -> FC -> GlobalDef -> Core (Maybe Error)
checkVisibility defs fc def = do
  let (err, out) = visOutcomeOf defs fc def
  recordQuery defs.gamma (ReadVisibility defs.currentNS defs.nestedNS defs.ownNS def.fullname out)
  pure err

||| Validate a list of recorded positive/negative reads against a candidate `Defs`
||| snapshot (never mutating any active read log). Order is preserved because
||| `possibles` and hint lists affect ambiguity blame and `AllowAmbig` resolution.
export
validateGroupReads : Defs -> List QueryRead -> Core (Either String ())
validateGroupReads defs qs = checkAll ({ gamma->readLog := Nothing } defs) qs
  where
    checkBinding : Defs -> String -> Maybe LookupScope -> Name ->
                   Maybe ModuleIdent -> Maybe Digest -> Visibility -> Int -> Core (Either String ())
    checkBinding d kind mScope n owner dig vis rev = do
      Just entry <- lookupBinding n d.gamma
        | Nothing => pure (Left (kind ++ " read invalidated: " ++ show n ++ " is missing"))
      let (curOwner, curDig, curGd) = bindingOrigin (either Left (Right . fileEntry) entry)
          scopeOk = maybe True (\sc => isNothing (returnDef sc curGd)) mScope
      if scopeOk && curOwner == owner && curDig == dig && collapseDefault curGd.visibility == vis && defRevision n d.gamma == rev
        then pure (Right ())
        else pure (Left (kind ++ " read invalidated: " ++ show n ++ " changed origin/digest/visibility/revision"))

    checkHints : Defs -> String -> List (Name, Bool) -> List ObservedHint -> Core (Either String ())
    checkHints d label hs expected = do
      cur <- observeHints d.gamma hs
      pure (if cur == expected then Right () else Left (label ++ " hint read invalidated"))

    checkOne : Defs -> QueryRead -> Core (Either String ())
    checkOne d (ReadDefMiss n) = do
      Nothing <- lookupCtxtExactWith ReturnsEvery n d.gamma
        | Just _ => pure (Left ("negative read invalidated: " ++ show n ++ " is now defined"))
      pure (Right ())
    checkOne d (ReadDefHit n owner dig vis rev) =
      checkBinding d "positive" Nothing n owner dig vis rev
    checkOne d (ReadDefExcluded scope n owner dig vis rev) =
      checkBinding d "excluded" (Just scope) n owner dig vis rev
    checkOne d (ReadNameSet which scope qn expected) = do
      cur <- resolveNameSet which scope qn d.gamma
      let cur' = map (\(fn, i, gd) => (fn, collapseDefault gd.visibility, slotRevision i d.gamma)) cur
      pure (if cur' == expected then Right () else Left ("overload set read invalidated for " ++ show qn))
    checkOne d (ReadVisibleNS ns expected) =
      pure (if isJust (SortedMap.lookup ns d.gamma.visibleNS) == expected then Right () else Left ("visibility read invalidated for namespace " ++ show ns))
    checkOne d (ReadVisibility cns nns ons nm expected) =
      if d.currentNS /= cns || d.nestedNS /= nns || d.ownNS /= ons
        then pure (Left ("namespace search context changed for visibility read of " ++ show nm))
        else do
          Just gd <- lookupCtxtExactWith ReturnsEvery nm d.gamma
            | Nothing => pure (Left ("visibility read invalidated: " ++ show nm ++ " is missing"))
          pure (if snd (visOutcomeOf d EmptyFC gd) == expected then Right () else Left ("visibility read invalidated for " ++ show nm))
    checkOne d (ReadTypeHints ty expected) = checkHints d ("type " ++ show ty) (fromMaybe [] (NameMap.lookup ty d.typeHints)) expected
    checkOne d (ReadAutoHints expected) = checkHints d "auto" (NameMap.toList d.autoHints) expected
    checkOne d (ReadOpenHints expected) = checkHints d "open" (map (\(n, ()) => (n, True)) (NameMap.toList d.openHints)) expected
    checkOne d (ReadLocalHints expected) = checkHints d "local" (map (\(n, ()) => (n, True)) (NameMap.toList d.localHints)) expected

    checkAll : Defs -> List QueryRead -> Core (Either String ())
    checkAll _ [] = pure (Right ())
    checkAll d (q :: rest) = do
      Right () <- checkOne d q | Left err => pure (Left err)
      checkAll d rest

||| Test whether two `ContextWorld` handles denote the exact same initialized context.
export
sameContextWorld : ContextWorld -> ContextWorld -> Core Bool
sameContextWorld w₁ w₂ = coreLift (fromPrim (sameContextWorldPrim w₁ w₂))

||| Sealed witness binding a target metavariable ID to its owning `ContextWorld`
||| and the exact slot revision observed at capture time.
export
data TargetWitness : Type where
  MkTargetWitness : (world : ContextWorld) -> (targetId : Int) -> (slotRev : Int) -> TargetWitness

export
witnessTargetId : TargetWitness -> Int
witnessTargetId (MkTargetWitness _ tid _) = tid

||| Capture a world- and revision-bound witness for `tid` alongside its current `GlobalDef`.
export
captureTarget : Int -> Context -> Core (Maybe (TargetWitness, GlobalDef))
captureTarget tid ctxt = do
  Just gd <- rawDefById (lookupReturns ctxt) tid ctxt | Nothing => pure Nothing
  pure (Just (MkTargetWitness ctxt.world tid (slotRevision tid ctxt), gd))

||| Re-verify that `TargetWitness` still names the same slot revision in the same
||| `ContextWorld` before returning its live `GlobalDef`.
export
verifyTarget : TargetWitness -> Context -> Core (Either String GlobalDef)
verifyTarget (MkTargetWitness w tid rev) ctxt = do
  True <- sameContextWorld w ctxt.world
    | False => pure (Left ("Cross-world target witness rejected for meta " ++ show tid))
  if slotRevision tid ctxt /= rev
    then pure (Left ("Stale target revision for meta " ++ show tid))
    else do
      Just gd <- rawDefById (lookupReturns ctxt) tid ctxt
        | Nothing => pure (Left ("Target metavariable not found: " ++ show tid))
      pure (Right gd)

||| Sealed capability pairing an exact `QueryRead` ledger with the `ContextWorld`
||| against which those positive and negative reads were recorded.
export
data ReadCertificate : Type where
  MkReadCert : (world : ContextWorld) -> (reads : List QueryRead) -> ReadCertificate

export
certWorld : ReadCertificate -> ContextWorld
certWorld (MkReadCert w _) = w

export
certReads : ReadCertificate -> List QueryRead
certReads (MkReadCert _ qs) = qs

||| Execute `act` under a fresh read ledger and seal the observed reads against
||| the active `ContextWorld`.
export
withReadCert : {auto c : Ref Ctxt Defs} -> (Defs -> Core a) -> Core (a, ReadCertificate)
withReadCert act = do
  w <- (.gamma.world) <$> get Ctxt
  (res, qs) <- withReadLog act
  pure (res, MkReadCert w qs)

||| Combine certificates only when every certificate belongs to the same `ContextWorld`.
export
mergeReadCerts : List ReadCertificate -> Core (Either String ReadCertificate)
mergeReadCerts [] = pure (Left "Cannot merge empty read certificate list")
mergeReadCerts (MkReadCert w₀ rs₀ :: rest) = go w₀ ([<] <>< rs₀) rest
  where
    go : ContextWorld -> SnocList QueryRead -> List ReadCertificate -> Core (Either String ReadCertificate)
    go w acc [] = pure (Right (MkReadCert w (acc <>> [])))
    go w acc (MkReadCert w' rs :: more) = do
      True <- sameContextWorld w w'
        | False => pure (Left "Cannot merge read certificates from different context worlds")
      go w (acc <>< rs) more

||| Validate that a `ReadCertificate` belongs to `defs.gamma.world` and that
||| every recorded positive and negative read (including slot revisions) still holds.
export
validateReadCert : Defs -> ReadCertificate -> Core (Either String ())
validateReadCert defs (MkReadCert w qs) = do
  True <- sameContextWorld w defs.gamma.world
    | False => pure (Left "Cross-world read certificate rejected")
  validateGroupReads defs qs

-- Set the default namespace for new definitions
export
setNS : {auto c : Ref Ctxt Defs} -> Namespace -> Core ()
setNS ns = update Ctxt { currentNS := ns }

-- Set the nested namespaces we're allowed to look inside
export
setNestedNS : {auto c : Ref Ctxt Defs} ->
              List Namespace -> Core ()
setNestedNS ns = update Ctxt { nestedNS := ns }

-- Get the default namespace for new definitions
export
getNS : {auto c : Ref Ctxt Defs} ->
        Core Namespace
getNS = currentNS <$> get Ctxt

-- Resolve after loading all definitions. A later import can fill a hole,
-- and an unrelated namespace can use the same spelling.
export
externalHole : Defs -> Core (Maybe (Ident, FC))
externalHole defs = firstOpen defs.externalHoleSites
  where
    openAt : FC -> (Name, Int, GlobalDef) -> Bool
    openAt fc (_, _, gd) = case gd.definition of
      Hole {} => gd.location == fc
      _ => False

    firstOpen : List (Ident, FC) -> Core (Maybe (Ident, FC))
    firstOpen [] = pure Nothing
    firstOpen (site@(h, fc) :: rest) = do
      entries <- lookupHiddenCtxtName (UN (Basic h)) defs.gamma
      if any (openAt fc) entries then pure (Just site) else firstOpen rest

-- Add a new nested namespace to the current namespace for new definitions
-- e.g. extendNS ["Data"] when namespace is "Prelude.List" leads to
-- current namespace of "Prelude.List.Data"
-- Inner namespaces go first, for ease of name lookup
export
extendNS : {auto c : Ref Ctxt Defs} -> Namespace -> Core ()
extendNS ns = update Ctxt { currentNS $= (<.> ns) }

export
withExtendedNS : {auto c : Ref Ctxt Defs} ->
                 Namespace -> Core a -> Core a
withExtendedNS ns act
    = do defs <- get Ctxt
         let cns = currentNS defs
         put Ctxt ({ currentNS := cns <.> ns } defs)
         ma <- catch (Right <$> act) (pure . Left)
         defs <- get Ctxt
         put Ctxt ({ currentNS := cns } defs)
         case ma of
           Left err => throw err
           Right a  => pure a

-- Get the name as it would be defined in the current namespace
-- i.e. if it doesn't have an explicit namespace already, add it,
-- otherwise leave it alone
export
inCurrentNS : {auto c : Ref Ctxt Defs} ->
              Name -> Core Name
inCurrentNS n
    = do defs <- get Ctxt
         pure $ case n of
              NS {} => n
              PV {} => n
              Resolved _ => n
              -- Two files may share a namespace, a header and an owner and
              -- number alike, so what is generated names the file it is from.
              CaseBlock {} => NS (ownNS defs) n
              WithBlock {} => NS (ownNS defs) n
              Nested at inner => NS (currentNS defs) (Nested at (NS (ownNS defs) inner))
              _ => NS (currentNS defs) n

-- Get the next entry id in the context (this is for recording where to go
-- back to when backtracking in the elaborator)
export
getNextEntry : {auto c : Ref Ctxt Defs} ->
               Core Int
getNextEntry
    = do defs <- get Ctxt
         coreLift (readIORef defs.gamma.nextEntry)

export
getFullName : {auto c : Ref Ctxt Defs} ->
              Name -> Core Name
getFullName (Resolved i)
    = do defs <- get Ctxt
         fromMaybe (Resolved i) <$> definedName (gamma defs) i
getFullName n = pure n

-- Getting and setting various options

export
getPPrint : {auto c : Ref Ctxt Defs} ->
            Core PPrinter
getPPrint = printing . options <$> get Ctxt

export
getDirs : {auto c : Ref Ctxt Defs} -> Core Dirs
getDirs = dirs . options <$> get Ctxt

export
addPackageSearchPath: {auto c : Ref Ctxt Defs} -> String -> Core ()
addPackageSearchPath dir =
  let newPath = parse dir
   in update Ctxt { options->dirs->package_search_paths $= ((::) newPath) . filter (/= newPath) }

export
setBuildDir : {auto c : Ref Ctxt Defs} -> String -> Core ()
setBuildDir dir = update Ctxt { options->dirs->build_dir := dir }

export
setOutputDir : {auto c : Ref Ctxt Defs} -> Maybe String -> Core ()
setOutputDir dir = update Ctxt { options->dirs->output_dir := dir }

export
setSourceDir : {auto c : Ref Ctxt Defs} -> Maybe String -> Core ()
setSourceDir mdir = update Ctxt { options->dirs->source_dir := mdir }

export
setWorkingDir : String -> Core ()
setWorkingDir dir
    = do True <- coreLift (changeDir dir)
              | False => coreLift returnError >>= either (throw . FileErr dir) pure
         pure ()

export
getWorkingDir : Core String
getWorkingDir
    = do Just d <- coreLift $ currentDir
              | Nothing => throw (InternalError "Can't get current directory")
         pure d

export
withCtxt : {auto c : Ref Ctxt Defs} -> Core a -> Core a
withCtxt op = do
  -- A relative path would name a different directory after entering a package.
  here <- getWorkingDir
  wrapRef Ctxt (\_ => setWorkingDir here) op

export
setPrefix : {auto c : Ref Ctxt Defs} -> String -> Core ()
setPrefix dir = update Ctxt { options->dirs->prefix_dir := dir }

export
setExtension : {auto c : Ref Ctxt Defs} -> LangExt -> Core ()
setExtension e = update Ctxt { options $= setExtension e }

export
lazyActive : {auto c : Ref Ctxt Defs} -> Bool -> Core ()
lazyActive a = update Ctxt { options->elabDirectives->lazyActive := a }

export
setUnboundImplicits : {auto c : Ref Ctxt Defs} -> Bool -> Core ()
setUnboundImplicits a = update Ctxt { options->elabDirectives->unboundImplicits := a }

export
setDefaultTotalityOption : {auto c : Ref Ctxt Defs} ->
                           TotalReq -> Core ()
setDefaultTotalityOption tot = update Ctxt { options->elabDirectives->totality := tot }

export
isLazyActive : {auto c : Ref Ctxt Defs} ->
               Core Bool
isLazyActive = lazyActive . elabDirectives . options <$> get Ctxt

export
isUnboundImplicits : {auto c : Ref Ctxt Defs} ->
                  Core Bool
isUnboundImplicits = unboundImplicits . elabDirectives . options <$> get Ctxt

export
isPrefixRecordProjections : {auto c : Ref Ctxt Defs} -> Core Bool
isPrefixRecordProjections =
  prefixRecordProjections . elabDirectives . options <$> get Ctxt

export
getDefaultTotalityOption : {auto c : Ref Ctxt Defs} ->
                           Core TotalReq
getDefaultTotalityOption = totality . elabDirectives . options <$> get Ctxt

checkUnambig : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core Name
checkUnambig fc n = do
  defs <- get Ctxt
  case !(lookupDefName n (gamma defs)) of
    [(_, i, _)] => pure (Resolved i)
    ns => ambiguousName fc n (map fst ns)

export
setPair : {auto c : Ref Ctxt Defs} ->
          FC -> (pairType : Name) -> (fstn : Name) -> (sndn : Name) ->
          Core ()
setPair fc ty f s
    = do ty' <- checkUnambig fc ty
         f' <- checkUnambig fc f
         s' <- checkUnambig fc s
         update Ctxt { options $= setPair ty' f' s' }

export
setRewrite : {auto c : Ref Ctxt Defs} ->
             FC -> (eq : Name) -> (rwlemma : Name) -> Core ()
setRewrite fc eq rw
    = do rw' <- checkUnambig fc rw
         eq' <- checkUnambig fc eq
         update Ctxt { options $= setRewrite eq' rw' }

-- Don't check for ambiguity here; they're all meant to be overloadable
-- Checking special names from Options

export
isPairType : {auto c : Ref Ctxt Defs} ->
             Name -> Core Bool
isPairType n
    = do defs <- get Ctxt
         case pairnames (options defs) of
              Nothing => pure False
              Just l => pure $ !(getFullName n) == !(getFullName (pairType l))

export
fstName : {auto c : Ref Ctxt Defs} ->
          Core (Maybe Name)
fstName = map fstName . pairnames . options <$> get Ctxt

export
sndName : {auto c : Ref Ctxt Defs} ->
          Core (Maybe Name)
sndName = map sndName . pairnames . options <$> get Ctxt

export
getRewrite :{auto c : Ref Ctxt Defs} ->
            Core (Maybe Name)
getRewrite = map rewriteName . rewritenames . options <$> get Ctxt

export
isEqualTy : {auto c : Ref Ctxt Defs} ->
            Name -> Core Bool
isEqualTy n
    = do defs <- get Ctxt
         case rewritenames (options defs) of
              Nothing => pure False
              Just r => pure $ !(getFullName n) == !(getFullName (equalType r))

export
getPrimNames : {auto c : Ref Ctxt Defs} -> Core PrimNames
getPrimNames = primnames . options <$> get Ctxt

export
getPrimitiveNames : {auto c : Ref Ctxt Defs} -> Core (List Name)
getPrimitiveNames = primNamesToList <$> getPrimNames

export
isPrimName : List Name -> Name -> Bool
isPrimName [] _ = False
isPrimName (p :: ps) given
  = (dropAllNS p == dropAllNS given
      && (fst (splitNS p) `isApproximationOf` fst (splitNS given)))
    || isPrimName ps given

export
addLogLevel : {auto c : Ref Ctxt Defs} ->
              Maybe LogLevel -> Core ()
addLogLevel Nothing  = update Ctxt { options->session->logEnabled := False, options->session->logLevel := defaultLogLevel }
addLogLevel (Just l) = update Ctxt { options->session->logEnabled := True, options->session->logLevel $= insertLogLevel l }

export
withLogLevel : {auto c : Ref Ctxt Defs} ->
               LogLevel -> Core a -> Core a
withLogLevel l comp = do
  defs <- get Ctxt
  let logs = logLevel (session (options defs))
  put Ctxt ({ options->session->logLevel := insertLogLevel l logs } defs)
  r <- comp
  defs <- get Ctxt
  put Ctxt ({ options->session->logLevel := logs } defs)
  pure r

export
getSession : {auto c : Ref Ctxt Defs} ->
             Core Session
getSession = session . options <$> get Ctxt

%inline
export
updateSession : {auto c : Ref Ctxt Defs} ->
                (Session -> Session) -> Core ()
updateSession f = update Ctxt { options->session $= f }

export
recordWarning : {auto c : Ref Ctxt Defs} -> Warning -> Core ()
recordWarning w = update Ctxt { warnings $= (w ::) }

-- Set a name as Private that was previously visible (and, if 'everywhere' is
-- set, hide in any modules imported by this one)
export
hide : {auto c : Ref Ctxt Defs} ->
       FC -> Name -> Core ()
hide fc n
    = do defs <- get Ctxt
         [(nsn, _)] <- lookupCtxtName n (gamma defs)
              | res => ambiguousName fc n (map fst res)
         put Ctxt ({ gamma $= hideName nsn } defs)

-- Set a name as Public that was previously hidden
-- Note: this is here at the bottom only becuase `recordWarning` is defined just above.
export
unhide : {auto c : Ref Ctxt Defs} ->
       FC -> Name -> Core ()
unhide fc n
    = do defs <- get Ctxt
         [(nsn, _)] <- lookupHiddenCtxtName n (gamma defs)
              | res => ambiguousName fc n (map fst res)
         put Ctxt ({ gamma $= unhideName nsn } defs)
         unless (isHidden nsn (gamma defs)) $ do
           recordWarning $ GenericWarn fc $
             "Trying to %unhide `" ++ show nsn ++ "`, which was not hidden in the first place"
