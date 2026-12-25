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
import Libraries.Utils.Path
import Libraries.Text.PrettyPrint.Prettyprinter

import Idris.Syntax.Pragmas

import Control.Monad.Identity
import Data.DPair
import Data.Either
import Data.Fin
import Data.IOArray
import Data.List
import Data.List1
import Data.SortedMap
import Data.String
import Data.Nat
import Libraries.Data.IntMap
import Libraries.Data.List.Extra
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Array.World
import Libraries.Data.UserNameMap
import Libraries.Data.VarSet
import Libraries.Data.WithDefault
import Libraries.Text.Distance.Levenshtein

import System.Clock
import System.Directory
import System.File.Error

%default total

||| What decoding an entry leaves behind: the definition decoded, at the
||| entry of the table it was read from, so it is decoded once; or nothing,
||| for an entry some of whose names are not yet resolved, or one no entry
||| of the table holds.
public export
data KeptEntry = KeepsDecodedAt Int | KeepsCoded

-- Implemented later, once we can convert to and from full names
-- Defined in Core.TTC
export total
decode : Context -> KeptEntry -> ContextEntry -> Core GlobalDef

initSize : Int
initSize = 10000

initCtxtS : Ref Interned Idents -> Ref Tally WorkDone -> Int -> Core Context
initCtxtS ids work s
    = do aref <- coreLift (Array.World.new s)
         resolving <- coreLift (Array.World.new 64)
         unimporting <- coreLift (newIORef noneUnimported)
         pure $ MkContext
            { firstEntry = 0
            , nextEntry = 0
            , resolvedAs = empty
            , possibles = empty
            , content = aref
            , branchDepth = 0
            , staging = empty
            , visibleNS = SortedMap.empty
            , lookupReturns = ReturnsEvery
            , hidden = empty
            , uconstraints = []
            , idents = ids
            , workDone = work
            , resolvedIn = resolving
            , unimported = unimporting
            , reachedVerdicts = empty
            , program = empty
            , holders = empty
            }

initCtxt : Ref Interned Idents -> Ref Tally WorkDone -> Core Context
initCtxt ids work = initCtxtS ids work initSize

addPossible : Name -> Int ->
              UserNameMap (List PossibleName) -> UserNameMap (List PossibleName)
addPossible n i ps
    = case userNameRoot n of
           Nothing => ps
           Just nr => UserNameMap.insertWith (++) nr [Direct n i] ps

addAlias : Name -> Name -> Int ->
           UserNameMap (List PossibleName) -> UserNameMap (List PossibleName)
addAlias alias full i ps
    = case userNameRoot alias of
           Nothing => ps
           Just nr => UserNameMap.insertWith (++) nr [Alias alias full i] ps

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
    = do let idx = nextEntry ctxt
         -- An index a restored Defs hands out again is claimed afresh; a
         -- fresh one is one past the last.
         written ctxt idx (ClaimedFor n)
         pure (idx, { nextEntry := idx + 1, resolvedAs $= insert n idx,
                      possibles $= addPossible n idx } ctxt)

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
addEntry : Name -> ContextEntry -> Context -> Core (Int, Context)
addEntry n entry ctxt_in
    = if branchDepth ctxt_in == 0
         then do (idx, ctxt) <- getPosition n ctxt_in
                 setEntry ctxt idx entry
                 pure (idx, ctxt)
         else do (idx, ctxt) <- getPosition n ctxt_in
                 pure (idx, { staging $= insert idx entry } ctxt)

returnDef : LookupScope -> GlobalDef -> Maybe GlobalDef
returnDef ReturnsEvery def = Just def
returnDef ReturnsReducing def
    = case definition def of
           PMDef pi _ _ =>
                 if alwaysReduce pi
                    then Just def
                    else Nothing
           _ => Nothing

-- Entry at a resolved index: when at top level (`branchDepth == 0`), staging
-- is empty by construction so read `content` directly.
entryById : Int -> Context -> Core (Maybe ContextEntry)
entryById idx ctxt
    = if branchDepth ctxt == 0
         then entryAt ctxt idx
         else case lookup idx (staging ctxt) of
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
         addEntry n (Decoded val) ctxt
  where
    others : List ModuleIdent
    others = case userNameRoot (fullname val) of
      Nothing => []
      Just _ => filter (\m => isJust (lookup m (program ctxt)))
                       (fromMaybe [] (lookup (fullname val) (holders ctxt)))

    completedTwice : GlobalDef -> Bool
    completedTwice old = not (isDefined (definition old)) && isDefined (definition val)
                           && length others > 1

-- Fast-path lookup by resolved index with explicit `LookupScope`: skips
-- `staging` when `branchDepth == 0`, avoids `(idx, entry)` tuple allocation,
-- avoids calling `decode` when the slot is already `Decoded`, and lets
-- callers override `lookupReturns` without copying `Context`/`Defs`.
export
lookupCtxtExactByIdWith : LookupScope -> Int -> Context -> Core (Maybe GlobalDef)
lookupCtxtExactByIdWith scope idx ctxt
    = if branchDepth ctxt == 0
         then do Just (HoldsEntry entry) <- coreLift (Array.World.read (content ctxt) idx)
                   | _ => pure Nothing
                 finish entry
         else case lookup idx (staging ctxt) of
                   Just entry => finish entry
                   Nothing => do Just (HoldsEntry entry) <- coreLift (Array.World.read (content ctxt) idx)
                                   | _ => pure Nothing
                                 finish entry
  where
    finish : ContextEntry -> Core (Maybe GlobalDef)
    finish (Decoded def) = pure (returnDef scope def)
    finish entry = pure (returnDef scope !(decode ctxt (KeepsDecodedAt idx) entry))

export
lookupCtxtExactById : Int -> Context -> Core (Maybe GlobalDef)
lookupCtxtExactById idx ctxt = lookupCtxtExactByIdWith (lookupReturns ctxt) idx ctxt

-- A name's entry: the name is turned into its index once,
-- and the entry at the index is a staged one if there is one.
export
lookupContextEntry : Name -> Context -> Core (Maybe (Int, ContextEntry))
lookupContextEntry n ctxt
    = do Just idx <- pure (getNameID n ctxt)
              | Nothing => pure Nothing
         Just entry <- entryById idx ctxt
              | Nothing => pure Nothing
         pure (Just (idx, entry))

export
lookupCtxtExactI : Name -> Context -> Core (Maybe (Int, GlobalDef))
lookupCtxtExactI n ctxt
    = do Just idx <- pure (getNameID n ctxt)
              | Nothing => pure Nothing
         Just def <- lookupCtxtExactById idx ctxt
              | Nothing => pure Nothing
         pure (Just (idx, def))

-- A full name the context does not resolve may be a definition of a module
-- the context reaches without importing it (`Unimported`): the first lookup
-- that misses a name in such a module's namespace walks the module, the
-- nearest first, and finds what it read there from then on. Walking a module
-- reaches its imports, which may hold the name in turn; each namespace that
-- encloses the name is walked at most once, so there are as many rounds as
-- such namespaces, the first of them the name's own.
lookupUnimportedWith : LookupScope -> Name -> Context -> Core (Maybe GlobalDef)
lookupUnimportedWith scope n@(NS ns _) ctxt = rounds (allParents ns)
  where
    judged : GlobalDef -> GlobalDef
    judged def = maybe def (\tot => { totality->isTerminating := tot } def)
                       (lookup n (reachedVerdicts ctxt))

    found : Unimported -> Core (Maybe GlobalDef)
    found u = case unimportedEntry n u of
      Nothing => pure Nothing
      Just (Decoded def) => pure (returnDef scope (judged def))
      Just entry =>
        do def <- decode ctxt KeepsCoded entry
           coreLift (modifyIORef ctxt.unimported (decodedUnimported n def))
           pure (returnDef scope (judged def))

    rounds : List Namespace -> Core (Maybe GlobalDef)
    rounds [] = found !(coreLift (readIORef ctxt.unimported))
    rounds (_ :: more)
        = do u <- coreLift (readIORef ctxt.unimported)
             Nothing <- found u
               | Just def => pure (Just def)
             let Just (walk, u') = takeUnwalked ns u
                   | Nothing => pure Nothing
             coreLift (writeIORef ctxt.unimported u')
             walked <- coreLift walk
             coreLift (modifyIORef ctxt.unimported (applyWalked walked))
             rounds more
lookupUnimportedWith _ _ _ = pure Nothing

export
lookupCtxtExactWith : LookupScope -> Name -> Context -> Core (Maybe GlobalDef)
lookupCtxtExactWith scope n ctxt
    = case getNameID n ctxt of
           Just idx => lookupCtxtExactByIdWith scope idx ctxt
           Nothing => lookupUnimportedWith scope n ctxt

export
lookupCtxtExact : Name -> Context -> Core (Maybe GlobalDef)
lookupCtxtExact n ctxt = lookupCtxtExactWith (lookupReturns ctxt) n ctxt

||| Check if the given name has been hidden by the `%hide` directive.
export
isHidden : Name -> Context -> Bool
isHidden fulln ctxt = isJust $ lookup fulln (hidden ctxt)

||| Whether a lookup finds the names `%hide` hid too, or skips them.
data Hidden = FindsHidden | SkipsHidden

||| Look up a possibly hidden name in the context.
lookupCtxtName' : Hidden -> Name -> Context -> Core (List (Name, Int, GlobalDef))
lookupCtxtName' which n ctxt
    = case userNameRoot n of
           Nothing => do Just (i, res) <- lookupCtxtExactI n ctxt
                              | Nothing => pure []
                         pure [(n, i, res)]
           Just r =>
              do let Just ps = lookup r (possibles ctxt)
                      | Nothing => pure []
                 lookupPossibles IntMap.empty [] ps
  where

    possibleParts : PossibleName -> (Name, Name, Int)
    possibleParts (Direct fulln i) = (fulln, fulln, i)
    possibleParts (Alias asn fulln i) = (asn, fulln, i)

    hlookup : Name -> NameMap () -> Maybe ()
    hlookup fulln hiddens = case which of
      FindsHidden => Nothing
      SkipsHidden => lookup fulln hiddens

    -- Filter by name match, duplicate ID, and %hide before looking up the
    -- resolved entry so non-matching TTC entries are never decoded.
    lookupPossibles : IntMap () ->
                      List (Name, Int, GlobalDef) -> -- accumulator
                      List PossibleName ->
                      Core (List (Name, Int, GlobalDef))
    lookupPossibles seen acc [] = pure (reverse acc)
    lookupPossibles seen acc (p :: ps)
       = let (matchName, fulln, i) = possibleParts p in
         if matches n matchName
            then case IntMap.lookup i seen of
                      Just () => lookupPossibles seen acc ps
                      Nothing =>
                        case hlookup fulln (hidden ctxt) of
                             Nothing =>
                               do let seen' = IntMap.insert i () seen
                                  Just res <- lookupCtxtExactById i ctxt
                                       | Nothing => lookupPossibles seen' acc ps
                                  lookupPossibles seen' ((fulln, i, res) :: acc) ps
                             Just () => lookupPossibles seen acc ps
            else lookupPossibles seen acc ps

||| Look up a name in the context, ignoring names hidden by `%hide`.
export
lookupCtxtName : Name -> Context -> Core (List (Name, Int, GlobalDef))
lookupCtxtName = lookupCtxtName' SkipsHidden

||| Look up a (possible hidden) name in the context.
lookupHiddenCtxtName : Name -> Context -> Core (List (Name, Int, GlobalDef))
lookupHiddenCtxtName = lookupCtxtName' FindsHidden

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
        , linearChecked = False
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

public export
interface HasNames a where
  full : Context -> a -> Core a
  resolved : Context -> a -> Core a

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
         -- of the module being checked may be taken back and numbered again.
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
         case entry of
              Coded _ n _ _ => case lookupReturns gam of
                                    ReturnsEvery => pure (Just n)
                                    ReturnsReducing => decodedName i entry
              Decoded def => pure (map fullname (returnDef (lookupReturns gam) def))
  where
    decodedName : Int -> ContextEntry -> Core (Maybe Name)
    decodedName idx entry
        = pure $ map fullname
                     (returnDef (lookupReturns gam) !(decode gam (KeepsDecodedAt idx) entry))

export
HasNames Name where
  -- A position's full name is its definition's, staged or held, and else
  -- the name it was claimed for while nothing is defined there (a
  -- declaration whose type is being checked). A position the context never
  -- gave, as metadata may hold, stays as it is.
  full gam (Resolved i)
      = do Nothing <- definedName gam i
             | Just n => pure n
           Just (ClaimedFor n) <- slotAt gam i
             | _ => pure (Resolved i)
           pure n
  full gam n = pure n

  resolved gam n = indexedNameM gam n

export
HasNames UConstraint where
  full gam (ULT x y)
      = do x' <- full gam x; y' <- full gam y
           pure (ULT x' y')
  full gam (ULE x y)
      = do x' <- full gam x; y' <- full gam y
           pure (ULE x' y')

  resolved gam (ULT x y)
      = do x' <- resolved gam x; y' <- resolved gam y
           pure (ULT x' y')
  resolved gam (ULE x y)
      = do x' <- resolved gam x; y' <- resolved gam y
           pure (ULE x' y')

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

-- A case tree's names: each case's scrutinee type and each leaf's term,
-- and each alternative's constructor; its alternatives are in a list of
-- their own.
mutual
  onNamesTree : OnNames -> CaseTree vars -> Core (CaseTree vars)
  onNamesTree f (Case i v ty alts)
      = pure $ Case i v !(onNamesTerm f ty) !(onNamesAlts f alts)
  onNamesTree f (STerm i tm) = STerm i <$> onNamesTerm f tm
  onNamesTree f t = pure t

  onNamesAlts : OnNames -> List (CaseAlt vars) -> Core (List (CaseAlt vars))
  onNamesAlts f [] = pure []
  onNamesAlts f (alt :: alts) = pure (!(onNamesAlt f alt) :: !(onNamesAlts f alts))

  onNamesAlt : OnNames -> CaseAlt vars -> Core (CaseAlt vars)
  onNamesAlt f (ConCase n t args sc)
      = do sc' <- onNamesTree f sc
           pure $ ConCase !(f.onName n) t args sc'
  onNamesAlt f (DelayCase ty arg sc) = DelayCase ty arg <$> onNamesTree f sc
  onNamesAlt f (ConstCase c sc) = ConstCase c <$> onNamesTree f sc
  onNamesAlt f (DefaultCase sc) = DefaultCase <$> onNamesTree f sc

fullNames : Context -> OnNames
fullNames gam = MkOnNames (full gam) fullMeta
  where
    fullMeta : Name -> Int -> Core (Name, Int)
    fullMeta x i = pure $ case !(lookupCtxtExactById i gam) of
                               Nothing => (x, i)
                               Just gdef => (fullname gdef, i)

resolvedNames : Context -> OnNames
resolvedNames gam = MkOnNames (indexedNameM gam) resolveMeta
  where
    resolveMeta : Name -> Int -> Core (Name, Int)
    resolveMeta x i = pure (maybe (x, i) (MkPair x) (getNameID x gam))

export
HasNames (Term vars) where
  full gam = onNamesTerm (fullNames gam)
  resolved gam = onNamesTerm (resolvedNames gam)

export
HasNames (CaseTree vars) where
  full gam = onNamesTree (fullNames gam)
  resolved gam = onNamesTree (resolvedNames gam)

export
HasNames (CaseAlt vars) where
  full gam = onNamesAlt (fullNames gam)
  resolved gam = onNamesAlt (resolvedNames gam)

export
HasNames Pat where
  full gam (PAs fc n p)
     = [| PAs (pure fc) (full gam n) (full gam p) |]
  full gam (PCon fc n i ar ps)
     = [| PCon (pure fc) (full gam n) (pure i) (pure ar) (pats ps) |]
    where
      pats : List Pat -> Core (List Pat)
      pats [] = pure []
      pats (p :: ps) = pure (!(full gam p) :: !(pats ps))
  full gam (PTyCon fc n ar ps)
     = [| PTyCon (pure fc) (full gam n) (pure ar) (pats ps) |]
    where
      pats : List Pat -> Core (List Pat)
      pats [] = pure []
      pats (p :: ps) = pure (!(full gam p) :: !(pats ps))
  full gam p@(PConst {}) = pure p
  full gam (PArrow fc x p q)
     = [| PArrow (pure fc) (full gam x) (full gam p) (full gam q) |]
  full gam (PDelay fc laz p q)
     = [| PDelay (pure fc) (pure laz) (full gam p) (full gam q) |]
  full gam (PLoc fc n) = PLoc fc <$> full gam n
  full gam (PUnmatchable fc t) = PUnmatchable fc <$> full gam t
  full gam (PCount fc m i)
     = (\mk, z, s => PCount fc (MkNaturalMaker mk z s) i) <$> full gam m.maker <*> full gam m.zero <*> full gam m.succ

  resolved gam (PAs fc n p)
     = [| PAs (pure fc) (resolved gam n) (resolved gam p) |]
  resolved gam (PCon fc n i ar ps)
     = [| PCon (pure fc) (resolved gam n) (pure i) (pure ar) (pats ps) |]
    where
      pats : List Pat -> Core (List Pat)
      pats [] = pure []
      pats (p :: ps) = pure (!(resolved gam p) :: !(pats ps))
  resolved gam (PTyCon fc n ar ps)
     = [| PTyCon (pure fc) (resolved gam n) (pure ar) (pats ps) |]
    where
      pats : List Pat -> Core (List Pat)
      pats [] = pure []
      pats (p :: ps) = pure (!(resolved gam p) :: !(pats ps))
  resolved gam p@(PConst {}) = pure p
  resolved gam (PArrow fc x p q)
     = [| PArrow (pure fc) (resolved gam x) (resolved gam p) (resolved gam q) |]
  resolved gam (PDelay fc laz p q)
     = [| PDelay (pure fc) (pure laz) (resolved gam p) (resolved gam q) |]
  resolved gam (PLoc fc n) = PLoc fc <$> resolved gam n
  resolved gam (PUnmatchable fc t) = PUnmatchable fc <$> resolved gam t
  resolved gam (PCount fc m i)
     = (\mk, z, s => PCount fc (MkNaturalMaker mk z s) i) <$> resolved gam m.maker <*> resolved gam m.zero <*> resolved gam m.succ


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
decodedTree : {args : Scope} -> StoredTree args -> CaseTree args
decodedTree tree = runIdentity (traverseTree (\s, r => Id (Stored.decode s r)) (mkSizeOf args) tree.roots)

||| A pattern-matching definition's case tree, as `readTreeOf` reads it
||| from the definition's body: the live tree it holds, or the tree its
||| stored one decodes to.
export
data TreeOf : Body args -> CaseTree args -> Type where
  LiveTreeOf : TreeOf (LiveBody tree clauses) tree
  StoredTreeOf : TreeOf (StoredBody roots clauses) (decodedTree roots)

||| A pattern-matching definition's case tree, with what it was read from:
||| every reader of a definition's case tree reads it here. Total, so that
||| a total program reads it directly.
export total
readTreeOf : {args : Scope} -> (body : Body args) -> Core (Subset (CaseTree args) (TreeOf body))
readTreeOf (LiveBody tree _) = pure (Element tree LiveTreeOf)
readTreeOf (StoredBody roots _) = pure (Element (decodedTree roots) StoredTreeOf)

||| A pattern-matching definition's case tree.
export
treeOf : {args : _} -> Body args -> Core (CaseTree args)
treeOf body = (.fst) <$> readTreeOf body

-- The size of a scope a variable is bound beyond.
tailSize : SizeOf (x :: vs) -> SizeOf vs
tailSize s = case sizedView s of
                  S s' => s'

-- An environment with `g` applied to each term of each binder, given the
-- size of the scope the binder is in.
traverseEnv : Applicative f => (forall vs . SizeOf vs -> t vs -> f (u vs)) ->
              SizeOf vars -> Env t vars -> f (Env u vars)
traverseEnv g s [] = pure []
traverseEnv g s (b :: env)
    = let s' = tailSize s in (::) <$> traverse (g s') b <*> traverseEnv g s' env

||| A clause's left- and right-hand side, with the environment that names
||| their variables.
export
clauseSides : Clause -> (vs : Scope ** (Env Term vs, Term vs, Term vs))
clauseSides (MkClause env lhs rhs _) = (_ ** (env, lhs, rhs))

||| The clauses as checked, where the definition holds them: `Nothing` is a
||| stored definition whose file has none, never one without clauses.
export
clausesOf : Body args -> Maybe (List (vs : Scope ** (Env Term vs, Term vs, Term vs)))
clausesOf (LiveBody _ cs) = Just (map clauseSides cs)
clausesOf (StoredBody _ cs) = map decodeClause <$> cs
  where
    decodeClause : (vs : Scope ** (Env Root vs, Root vs, Root vs)) ->
                   (vs : Scope ** (Env Term vs, Term vs, Term vs))
    decodeClause (vs ** (env, lhs, rhs))
        = let s = mkSizeOf vs in
              (vs ** (runIdentity (traverseEnv (\s', r => Id (Stored.decode s' r)) s env),
                      Stored.decode s lhs, Stored.decode s rhs))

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

||| A pattern-matching definition's case tree, given to a walk that reads
||| it: a live tree's leaf is its term as it is held; a stored tree's leaf
||| is decoded where a walk first reaches it, and kept, so only the leaves
||| a walk reaches are decoded, each once. A stored tree's slots are made
||| the first time it is walked.
export
walkTree : Body args -> ({0 t : Scoped} -> Leaves t -> CaseTree' t args -> Core r) -> Core r
walkTree (LiveBody ct _) k = k (MkLeaves liveLeaf liveHead) ct
walkTree (StoredBody ct _) k
    = do leaves <- slotted ct
         k (MkLeaves storedLeaf storedLeafHead) leaves
  where
    slotOf : Root vs -> Core (StoredLeaf vs)
    slotOf r = MkStoredLeaf r <$> coreLift (newIORef Nothing)

    mutual
      slotsOf : CaseTree' Root vs -> Core (CaseTree' StoredLeaf vs)
      slotsOf (Case {name} idx p scTy alts)
          = do ty <- slotOf scTy
               Case {name} idx p ty <$> slotsOfAlts alts
      slotsOf (STerm i r) = STerm i <$> slotOf r
      slotsOf Unmatched = pure Unmatched
      slotsOf Impossible = pure Impossible

      slotsOfAlts : List (CaseAlt' Root vs) -> Core (List (CaseAlt' StoredLeaf vs))
      slotsOfAlts [] = pure []
      slotsOfAlts (alt :: alts)
          = do alt' <- slotsOfAlt alt
               (alt' ::) <$> slotsOfAlts alts

      slotsOfAlt : CaseAlt' Root vs -> Core (CaseAlt' StoredLeaf vs)
      slotsOfAlt (ConCase n tag args sc) = ConCase n tag args <$> slotsOf sc
      slotsOfAlt (DelayCase ty arg sc) = DelayCase ty arg <$> slotsOf sc
      slotsOfAlt (ConstCase c sc) = ConstCase c <$> slotsOf sc
      slotsOfAlt (DefaultCase sc) = DefaultCase <$> slotsOf sc

    -- The tree of the leaves' slots, made the first time the definition
    -- unfolds and kept.
    slotted : StoredTree args -> Core (CaseTree' StoredLeaf args)
    slotted tree
        = do Nothing <- coreLift (readIORef tree.slots)
               | Just leaves => pure leaves
             leaves <- slotsOf tree.roots
             coreLift (writeIORef tree.slots (Just leaves))
             pure leaves

export
HasNames (Env Term vars) where
  full gam [] = pure Env.empty
  full gam (b :: bs)
      = pure $ !(traverse (full gam) b) :: !(full gam bs)

  resolved gam [] = pure Env.empty
  resolved gam (b :: bs)
      = pure $ !(onNamesBinder (resolvedNames gam) b) :: !(resolved gam bs)

export
HasNames Clause where
  full gam (MkClause env lhs rhs unified)
     = pure $ MkClause !(full gam env) !(full gam lhs) !(full gam rhs) unified

  resolved gam (MkClause env lhs rhs unified)
    = [| MkClause (resolved gam env) (resolved gam lhs) (resolved gam rhs) (pure unified) |]


HasNames (NameMap a) where
  full gam nmap
      = insertAll empty (toList nmap)
    where
      insertAll : NameMap a -> List (Name, a) -> Core (NameMap a)
      insertAll ms [] = pure ms
      insertAll ms ((k, v) :: ns)
          = insertAll (insert !(full gam k) v ms) ns

  -- Later keys overwrite earlier ones that resolve to the same name, as
  -- inserting them in order does.
  resolved gam nmap
      = resolveAll empty (NameMap.toList nmap)
    where
      resolveAll : NameMap a -> List (Name, a) -> Core (NameMap a)
      resolveAll ms [] = pure ms
      resolveAll ms ((k, v) :: ns)
          = resolveAll (insert !(indexedNameM gam k) v ms) ns

export
HasNames PartialReason where
  full gam NotStrictlyPositive = pure NotStrictlyPositive
  full gam (BadCall ns) = pure $ BadCall !(traverse (full gam) ns)
  full gam (BadPath init n) = pure $ BadPath !(traverse (traversePair (full gam)) init) !(full gam n)
  full gam (RecPath loop) = pure $ RecPath !(traverse (traversePair (full gam)) loop)

  resolved gam NotStrictlyPositive = pure NotStrictlyPositive
  resolved gam (BadCall ns) = BadCall <$> traverse (indexedNameM gam) ns
  resolved gam (BadPath init n)
      = BadPath <$> traverse (traversePair (indexedNameM gam)) init <*> indexedNameM gam n
  resolved gam (RecPath loop)
      = RecPath <$> traverse (traversePair (indexedNameM gam)) loop

export
HasNames Terminating where
  full gam (NotTerminating p) = pure $ NotTerminating !(full gam p)
  full gam t = pure t

  resolved gam (NotTerminating p) = NotTerminating <$> resolved gam p
  resolved gam t = pure t

export
HasNames Covering where
  full gam IsCovering = pure IsCovering
  full gam (MissingCases ts)
      = pure $ MissingCases !(traverse (full gam) ts)
  full gam (NonCoveringCall ns)
      = pure $ NonCoveringCall !(traverse (full gam) ns)

  resolved gam IsCovering = pure IsCovering
  resolved gam (MissingCases ts)
      = MissingCases <$> traverse (onNamesTerm (resolvedNames gam)) ts
  resolved gam (NonCoveringCall ns)
      = NonCoveringCall <$> traverse (indexedNameM gam) ns

export
HasNames CaseError where
  full gam DifferingArgNumbers = pure DifferingArgNumbers
  full gam DifferingTypes = pure DifferingTypes
  full gam (MatchErased (vs ** (rho, t))) = do
    rho <- full gam rho
    t <- full gam t
    pure (MatchErased (vs ** (rho, t)))
  full gam (NotFullyApplied n) = NotFullyApplied <$> full gam n
  full gam UnknownType = pure UnknownType

  resolved gam DifferingArgNumbers = pure DifferingArgNumbers
  resolved gam DifferingTypes = pure DifferingTypes
  resolved gam (MatchErased (vs ** (rho, t))) = do
    rho <- resolved gam rho
    t <- resolved gam t
    pure (MatchErased (vs ** (rho, t)))
  resolved gam (NotFullyApplied n) = NotFullyApplied <$> resolved gam n
  resolved gam UnknownType = pure UnknownType


export
HasNames Warning where
  full gam (ParserWarning fc x) = pure (ParserWarning fc x)
  full gam (UnreachableClause fc rho s) = UnreachableClause fc <$> full gam rho <*> full gam s
  full gam (ShadowingGlobalDefs fc xs)
    = ShadowingGlobalDefs fc <$> traverseList1 (traversePair (traverseList1 (full gam))) xs
  full gam (IncompatibleVisibility fc x y n) = IncompatibleVisibility fc x y <$> full gam n
  full gam w@(ShadowingLocalBindings {}) = pure w
  full gam (Deprecated fc x y) = Deprecated fc x <$> traverseOpt (traversePair (full gam)) y
  full gam (GenericWarn fc x) = pure (GenericWarn fc x)

  resolved gam (ParserWarning fc x) = pure (ParserWarning fc x)
  resolved gam (UnreachableClause fc rho s) = UnreachableClause fc <$> resolved gam rho <*> resolved gam s
  resolved gam (ShadowingGlobalDefs fc xs)
    = ShadowingGlobalDefs fc <$> traverseList1 (traversePair (traverseList1 (resolved gam))) xs
  resolved gam (IncompatibleVisibility fc x y n) = IncompatibleVisibility fc x y <$> resolved gam n
  resolved gam w@(ShadowingLocalBindings {}) = pure w
  resolved gam (Deprecated fc x y) = Deprecated fc x <$> traverseOpt (traversePair (resolved gam)) y
  resolved gam (GenericWarn fc x) = pure (GenericWarn fc x)

-- What is made of a name: the full one, or the entry it resolves to.
data Naming = ToFull | ToResolved

naming : HasNames a => Naming -> Context -> a -> Core a
naming ToFull = full
naming ToResolved = resolved

onNamesError : Naming -> Context -> Error -> Core Error
onNamesError to gam (Fatal err) = Fatal <$> onNamesError to gam err
onNamesError to _ (CantConvert fc gam rho s t)
  = CantConvert fc gam <$> naming to gam rho <*> naming to gam s <*> naming to gam t
onNamesError to _ (CantSolveEq fc gam rho s t)
  = CantSolveEq fc gam <$> naming to gam rho <*> naming to gam s <*> naming to gam t
onNamesError to gam (PatternVariableUnifies fc fct rho n s)
  = PatternVariableUnifies fc fct <$> naming to gam rho <*> naming to gam n <*> naming to gam s
onNamesError to gam (CyclicMeta fc rho n s)
  = CyclicMeta fc <$> naming to gam rho <*> naming to gam n <*> naming to gam s
onNamesError to _ (WhenUnifying fc gam rho s t err)
  = WhenUnifying fc gam <$> naming to gam rho <*> naming to gam s <*> naming to gam t <*> onNamesError to gam err
onNamesError to gam (ValidCase fc rho (Left tm))
  = ValidCase fc <$> naming to gam rho <*> (Left <$> naming to gam tm)
onNamesError to gam (ValidCase fc rho (Right err))
  = ValidCase fc <$> naming to gam rho <*> (Right <$> onNamesError to gam err)
onNamesError to gam (UndefinedName fc n) = UndefinedName fc <$> naming to gam n
onNamesError to gam (InvisibleName fc n mns) = InvisibleName fc <$> naming to gam n <*> pure mns
onNamesError to gam (BadTypeConType fc n) = BadTypeConType fc <$> naming to gam n
onNamesError to gam (BadDataConType fc n n') = BadDataConType fc <$> naming to gam n <*> naming to gam n'
onNamesError to gam (NotCovering fc n cov) = NotCovering fc <$> naming to gam n <*> naming to gam cov
onNamesError to gam (NotTotal fc n pr) = NotTotal fc <$> naming to gam n <*> naming to gam pr
onNamesError to gam ImpossibleCase = pure ImpossibleCase
onNamesError to gam (LinearUsed fc k n) = LinearUsed fc k <$> naming to gam n
onNamesError to gam (LinearMisuse fc n x y) = LinearMisuse fc <$> naming to gam n <*> pure x <*> pure y
onNamesError to gam (BorrowPartial fc rho s t) = BorrowPartial fc <$> naming to gam rho <*> naming to gam s <*> naming to gam t
onNamesError to gam (BorrowPartialType fc rho s) = BorrowPartialType fc <$> naming to gam rho <*> naming to gam s
onNamesError to gam (AmbiguousName fc xs) = AmbiguousName fc <$> traverse (naming to gam) xs
onNamesError to gam (AmbiguousElab fc rho xs)
  = AmbiguousElab fc <$> naming to gam rho <*> traverse (\ (gam, t) => (gam,) <$> naming to gam t) xs
onNamesError to gam (AmbiguousSearch fc rho s xs)
  = AmbiguousSearch fc <$> naming to gam rho <*> naming to gam s <*> traverse (naming to gam) xs
onNamesError to gam (AllFailed xs) = AllFailed <$> failed xs
  where
    failed : List (Maybe Name, Error) -> Core (List (Maybe Name, Error))
    failed [] = pure []
    failed ((mn, err) :: es)
        = do mn' <- traverseOpt (naming to gam) mn
             err' <- onNamesError to gam err
             pure ((mn', err') :: !(failed es))
onNamesError to gam (RecordTypeNeeded fc rho) = RecordTypeNeeded fc <$> naming to gam rho
onNamesError to gam (DuplicatedRecordUpdatePath fc xs) = pure (DuplicatedRecordUpdatePath fc xs)
onNamesError to gam (NotRecordField fc x mn) = NotRecordField fc x <$> traverseOpt (naming to gam) mn
onNamesError to gam (NotRecordType fc n) = NotRecordType fc <$> naming to gam n
onNamesError to gam (IncompatibleFieldUpdate fc xs) = pure (IncompatibleFieldUpdate fc xs)
onNamesError to gam (InvalidArgs fc rho xs s) = InvalidArgs fc <$> naming to gam rho <*> traverse (naming to gam) xs <*> naming to gam s
onNamesError to gam (TryWithImplicits fc rho xs)
  = TryWithImplicits fc <$> naming to gam rho
     <*> for xs (\ (n, t) => (,) <$> naming to gam n <*> naming to gam t)
onNamesError to gam (BadUnboundImplicit fc rho n s) = BadUnboundImplicit fc <$> naming to gam rho <*> naming to gam n <*> naming to gam s
onNamesError to _ (CantSolveGoal fc gam rho s Nothing)
  = CantSolveGoal fc gam <$> naming to gam rho <*> naming to gam s <*> pure Nothing
onNamesError to _ (CantSolveGoal fc gam rho s (Just err))
  = CantSolveGoal fc gam <$> naming to gam rho <*> naming to gam s <*> (Just <$> onNamesError to gam err)
onNamesError to gam (DeterminingArg fc n x rho s)
  = DeterminingArg fc <$> naming to gam n <*> pure x <*> naming to gam rho <*> naming to gam s
onNamesError to _ (GrowingSearch fc gam e l hs)
  = GrowingSearch fc gam <$> naming to gam e <*> naming to gam l <*> traverse (naming to gam) hs
onNamesError to gam (UnsolvedHoles xs) = UnsolvedHoles <$> traverse (traversePair (naming to gam)) xs
onNamesError to gam (CantInferArgType fc rho n n1 s)
  = CantInferArgType fc <$> naming to gam rho <*> naming to gam n <*> naming to gam n1 <*> naming to gam s
onNamesError to gam (SolvedNamedHole fc rho n s) = SolvedNamedHole fc <$> naming to gam rho <*> naming to gam n <*> naming to gam s
onNamesError to gam (VisibilityError fc x n y n1) = VisibilityError fc x <$> naming to gam n <*> pure y <*> naming to gam n1
onNamesError to gam (NonLinearPattern fc n) = NonLinearPattern fc <$> naming to gam  n
onNamesError to gam (BadPattern fc n) = BadPattern fc <$> naming to gam n
onNamesError to gam (NoDeclaration fc n) = NoDeclaration fc <$> naming to gam n
onNamesError to gam (AlreadyDefined fc n) = AlreadyDefined fc <$> naming to gam n
onNamesError to gam (NotFunctionType fc rho s) = NotFunctionType fc <$> naming to gam rho <*> naming to gam s
onNamesError to gam (RewriteNoChange fc rho s t) = RewriteNoChange fc <$> naming to gam rho <*> naming to gam s <*> naming to gam t
onNamesError to gam (NotRewriteRule fc rho s) = NotRewriteRule fc <$> naming to gam rho <*> naming to gam s
onNamesError to gam (CaseCompile fc n x) = CaseCompile fc <$> naming to gam n <*> naming to gam x
onNamesError to gam (MatchTooSpecific fc rho s) = MatchTooSpecific fc <$> naming to gam rho <*> naming to gam s
onNamesError to gam (BadDotPattern fc rho x s t)
  = BadDotPattern fc <$> naming to gam rho <*> pure x <*> naming to gam s <*> naming to gam t
onNamesError to gam (BadImplicit fc x) = pure (BadImplicit fc x)
onNamesError to gam (GenericMsg fc x) = pure (GenericMsg fc x)
onNamesError to gam (GenericMsgSol fc x y z) = pure (GenericMsgSol fc x y z)
onNamesError to gam (TTCError x) = pure (TTCError x)
onNamesError to gam (FileErr x y) = pure (FileErr x y)
onNamesError to gam (CantFindPackage x) = pure (CantFindPackage x)
onNamesError to gam (LazyImplicitFunction fc) = pure (LazyImplicitFunction fc)
onNamesError to gam (LazyPatternVar fc) = pure (LazyPatternVar fc)
onNamesError to gam (LitFail fc) = pure (LitFail fc)
onNamesError to gam (LexFail fc x) = pure (LexFail fc x)
onNamesError to gam (ParseFail xs) = pure (ParseFail xs)
onNamesError to gam (ModuleNotFound fc x) = pure (ModuleNotFound fc x)
onNamesError to gam (CyclicImports xs) = pure (CyclicImports xs)
onNamesError to gam ForceNeeded = pure ForceNeeded
onNamesError to gam (InternalError x) = pure (InternalError x)
onNamesError to gam ProgramRefused = pure ProgramRefused
onNamesError to gam (Unsupported fc r) = pure (Unsupported fc r)
onNamesError to gam (UserError x) = pure (UserError x)
onNamesError to gam (BadMultiline fc x) = pure (BadMultiline fc x)
onNamesError to gam (FailingDidNotFail fc) = pure (FailingDidNotFail fc)
onNamesError to gam (FailingWrongError fc x (e ::: es))
    = do e' <- onNamesError to gam e
         pure (FailingWrongError fc x (e' ::: !(errors es)))
  where
    errors : List Error -> Core (List Error)
    errors [] = pure []
    errors (err :: errs) = pure (!(onNamesError to gam err) :: !(errors errs))
onNamesError to gam (InType fc n err) = InType fc <$> naming to gam n <*> onNamesError to gam err
onNamesError to gam (InCon n err) = InCon <$> traverse (naming to gam) n <*> onNamesError to gam err
onNamesError to gam (InLHS fc n err) = InLHS fc <$> naming to gam n <*> onNamesError to gam err
onNamesError to gam (InRHS fc n err) = InRHS fc <$> naming to gam n <*> onNamesError to gam err
onNamesError to gam (WarningAsError wrn) = WarningAsError <$> naming to gam wrn
onNamesError to gam (OperatorBindingMismatch fc expected actual (Left opName) rhs candidates)
    = OperatorBindingMismatch fc expected actual
        <$> (Left <$> naming to gam opName) <*> pure rhs <*> pure candidates
onNamesError to gam (OperatorBindingMismatch fc expected actual (Right opName) rhs candidates)
    = OperatorBindingMismatch fc expected actual
        <$> (Right <$> naming to gam opName) <*> pure rhs <*> pure candidates

export
HasNames Error where
  full = onNamesError ToFull
  resolved = onNamesError ToResolved

export
HasNames Totality where
  full gam (MkTotality t c) = pure $ MkTotality !(full gam t) !(full gam c)
  resolved gam (MkTotality t c) = MkTotality <$> resolved gam t <*> resolved gam c

export
HasNames SCCall where
  full gam sc = pure $ { fnCall := !(full gam (fnCall sc)) } sc
  resolved gam sc = pure ({ fnCall := !(indexedNameM gam (fnCall sc)) } sc)

export
HasNames a => HasNames (Maybe a) where
  full gam Nothing = pure Nothing
  full gam (Just x) = pure $ Just !(full gam x)
  resolved gam Nothing = pure Nothing
  resolved gam (Just x) = pure $ Just !(resolved gam x)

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

||| A module's TTC as the search found it: its path, where it was, and the
||| module as the session numbers it.
public export
record CheckedFile where
  constructor MkCheckedFile
  file : TTCSource
  foundIn : Found
  numbered : ModuleNumber

||| What the head of a module's TTC file says: its build key, whether the
||| module was checked with warnings, and the key of each module it imports.
public export
record TTCHead where
  constructor MkTTCHead
  headKey : Digest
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
  -- Of each module whose names `holders` has, by its number, its imports.
  importsOf : IntMap (List ModuleIdent)
  -- The modules whose files hold each name a user wrote.
  holders : NameMap (List ModuleIdent)
  -- Two modules that each define a name, neither reading the other.
  clashes : List (Name, ModuleIdent, ModuleIdent)
  -- The key of each module this snapshot verified or made, or `Nothing`
  -- until it has. All it imports have the keys its file records.
  settled : IntMap (Maybe Digest)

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


export
clearDefs : Defs -> Defs
clearDefs defs = { gamma->lookupReturns := ReturnsReducing } defs

||| A context holding nothing, over the session's table of identifiers and
||| what the session found of the modules' files, and of the work it did.
export
initDefsWith : Ref Interned Idents -> Ref Files ModuleFiles -> Ref Tally WorkDone -> Core Defs
initDefsWith ids files work
    = do gam <- initCtxt ids work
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

||| The first context of a process, with the process's table of identifiers
||| and of what it finds of the modules' files.
export
initDefs : Core Defs
initDefs
    = do ids <- newRef Interned !(coreLift seededSession)
         files <- newRef Files (MkModuleFiles empty 0 empty empty empty empty [] empty)
         work <- newRef Tally (MkWorkDone 0 0 0 0 0)
         initDefsWith ids files work

||| A module's number in the session: the one it was given when the session
||| first found it, or the next, given now, where it is first found.
export
moduleNumber : Ref Files ModuleFiles -> ModuleIdent -> Core ModuleNumber
moduleNumber files m
    = do t <- get Files @{files}
         case lookup m t.numbers of
              Just n => pure n
              Nothing => do let n = MkModuleNumber t.next
                            put Files @{files} ({ numbers $= insert m n, next $= (+ 1) } t)
                            pure n

export
settledKey : ModuleFiles -> ModuleIdent -> Maybe Digest
settledKey files m = lookup m files.numbers >>= \n => join (lookup n.number files.settled)

||| The identifier spelled so, from the session's table: the one met before,
||| or a new one. Text becomes an identifier only here, where it enters the
||| compiler (a source's tokens, a TTC's names, a name the elaborator makes
||| from text); everything after compares identifiers by id.
export
internWith : (ids : Ref Interned Idents) -> String -> Core Ident
internWith ids s
    = do t <- get Interned @{ids}
         (i, mt') <- coreLift (internSession s t)
         whenJust mt' (put Interned @{ids})
         pure i

export
intern : {auto c : Ref Ctxt Defs} -> String -> Core Ident
intern s = internWith (!(get Ctxt)).gamma.idents s

||| A user name spelled as text: `_` is no name, `.x` the field `x`.
export
internUserName : {auto c : Ref Ctxt Defs} -> String -> Core UserName
internUserName "_" = pure Underscore
internUserName str
    = case strUncons str of
           Just ('.', n) => Field <$> intern n
           _ => Basic <$> intern str

||| A namespace spelled as text, its parts separated by dots.
export
internNamespace : {auto c : Ref Ctxt Defs} -> String -> Core Namespace
internNamespace "" = pure emptyNS
internNamespace str = nsOf <$> traverse intern (forget (split (== '.') str))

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

||| Counts work done, in the session's cell (`workDone`).
export
countWork : {auto c : Ref Ctxt Defs} -> (WorkDone -> WorkDone) -> Core ()
countWork f
    = do defs <- get Ctxt
         update Tally @{defs.gamma.workDone} f

-- Reset the context, except for the options
export
clearCtxt : {auto c : Ref Ctxt Defs} ->
            Core ()
clearCtxt
    = do defs <- get Ctxt
         put Ctxt ({ options := resetElab (options defs) }
                   !(initDefsWith defs.gamma.idents defs.files defs.gamma.workDone))
  where
    resetElab : Options -> Options
    resetElab opts =
      let tot = totalReq (session opts) in
      { elabDirectives := { totality := tot } defaultElab } opts

-- Find similar looking names in the context
export
getSimilarNames : {auto c : Ref Ctxt Defs} ->
                  -- Predicate run to customise the behavior of looking for similar names
                  -- Sometime we might want to hide names that we know make no sense.
                  {default Nothing keepPredicate : Maybe ((Name, GlobalDef) -> Core Bool)} ->
                  Name -> Core (List (Name, Visibility, Nat))
getSimilarNames nm = case show <$> userNameRoot nm of
  Nothing => pure []
  Just str => if length str <= 1 then pure [] else
    do defs <- get Ctxt
       let threshold : Nat := max 1 (divNatNZ (length str) 3 ItIsSucc)
       let test : Name -> Core (Maybe (Visibility, Nat)) := \ nm => do
               let (Just str') = show <$> userNameRoot nm
                   | _ => pure Nothing
               dist <- coreLift $ Levenshtein.compute str str'
               let True = dist <= threshold
                   | False => pure Nothing
               Just def <- lookupCtxtExact nm (gamma defs)
                   | Nothing => pure Nothing -- should be impossible
               let predicate = fromMaybe (\_ => pure True) keepPredicate
               True <- predicate (nm, def)
                   | False => pure Nothing
               pure (Just (collapseDefault $ visibility def, dist))
       kept <- NameMap.mapMaybeM @{CORE} test (resolvedAs (gamma defs))
       pure (toList kept)

export
showSimilarNames : Namespace -> Name -> List (Name, Visibility, Nat) -> List String
showSimilarNames ns nm kept
  = let (loc, priv) := partitionEithers $ kept <&> \ (nm', vis, n) =>
                         let False = fst (splitNS nm') `isParentOf` ns
                               | _ => Left (nm', n)
                             Private = vis
                               | _ => Left (nm', n)
                         in Right (nm', n)
        -- Closest first, and of one distance in the order of the names'
        -- content, so the message is the same in every session.
        sorted      := sortBy (\(m, d), (m', d') => compare d d' <+> contentOrder m m')
        roots1      := mapMaybe (showNames nm False . fst) (sorted loc)
        roots2      := mapMaybe (showNames nm True  . fst) (sorted priv)
    in nub roots1 ++ nub roots2

  where

  -- The candidate's root is the identifier the name written has at its
  -- root, whatever their namespaces, a field's or a word's.
  sameRoot : Name -> Name -> Bool
  sameRoot target nm = case (userNameRoot target, userNameRoot nm) of
    (Just (Basic t), Just (Basic c)) => t == c
    (Just (Basic t), Just (Field c)) => t == c
    _ => False

  -- A candidate of another root is suggested by its root; one of the same
  -- root by its full name, unless it is the name written, qualified as
  -- written or unqualified, and exported.
  showNames : Name -> Bool -> Name -> Maybe String
  showNames target priv nm = do
    let adj  = if priv then " (not exported)" else ""
    let root = nameRoot nm
    let True = sameRoot target nm
      | _ => pure (root ++ adj)
    let full = show (pretty nm)
    let True = (nm == target || Just nm == map UN (userNameRoot target)) && not priv
      | _ => pure (full ++ adj)
    Nothing


getVisibility : {auto c : Ref Ctxt Defs} ->
                FC -> Name -> Core (WithDefault Visibility Private)
getVisibility fc n
    = do defs <- get Ctxt
         Just def <- lookupCtxtExact n (gamma defs)
              | Nothing => throw (UndefinedName fc n)
         pure $ visibility def

-- The names in scope that `nm` may have been meant as, closest first: what
-- an error naming a name with no definition suggests where it is shown.
-- It is computed for the message alone, so no elaboration that catches
-- the error depends on what other names happen to be spelled like it.
export
misspellings : {auto c : Ref Ctxt Defs} ->
               Name -> Core (List String)
misspellings nm = do
  ns <- currentNS <$> get Ctxt
  pure (showSimilarNames ns nm !(getSimilarNames nm))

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
         findAlias ps
  where
    findAlias : List PossibleName -> Core Name
    findAlias [] = pure fulln
    findAlias (Alias as full i :: ps)
        = if full == fulln
             then pure as
             else findAlias ps
    findAlias (_ :: ps) = findAlias ps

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
         -- Check presence without decoding an existing coded TTC entry.
         Nothing <- lookupContextEntry alias (gamma defs)
             | _ => pure () -- Don't add the alias if the name exists already
         (idx, gam) <- getPosition full (gamma defs)
         put Ctxt ({ gamma := { possibles $= addAlias alias full idx } gam } defs)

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
         , linearChecked = True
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

export
updateDef : {auto c : Ref Ctxt Defs} ->
            Name -> (Def -> Maybe Def) -> Core ()
updateDef n fdef
    = do defs <- get Ctxt
         Just gdef <- lookupCtxtExact n (gamma defs)
             | Nothing => pure ()
         case fdef (definition gdef) of
              Nothing => pure ()
              Just def' => ignore $ addDef n ({ definition := def' } gdef)

export
updateTy : {auto c : Ref Ctxt Defs} ->
           Int -> ClosedTerm -> Core ()
updateTy i ty
    = do defs <- get Ctxt
         Just gdef <- lookupCtxtExactById i (gamma defs)
              | Nothing => pure ()
         ignore $ addDef (Resolved i) ({ type := ty } gdef)

-- Record that the name has been linearity checked so we don't need to do
-- it again
export
setLinearCheck : {auto c : Ref Ctxt Defs} ->
                 Int -> Bool -> Core ()
setLinearCheck i chk
    = do defs <- get Ctxt
         Just gdef <- lookupCtxtExactById i (gamma defs)
              | Nothing => pure ()
         ignore $ addDef (Resolved i) ({ linearChecked := chk } gdef)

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
depth
  = do defs <- get Ctxt
       pure (cast (branchDepth (gamma defs)))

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
lookupDefExactWith : LookupScope -> Name -> Context -> Core (Maybe Def)
lookupDefExactWith scope n gam
  = do Just gdef <- lookupCtxtExactWith scope n gam
            | Nothing => pure Nothing
       pure (Just (definition gdef))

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

export
lookupDefTyExact : Name -> Context -> Core (Maybe (Def, ClosedTerm))
lookupDefTyExact n gam
  = do Just gdef <- lookupCtxtExact n gam
            | Nothing => pure Nothing
       pure (Just (definition gdef, gdef.type))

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

-- Make the name look nicer for user display. A nested name's parent is
-- named by its definition's full name, which the context gives, so the walk
-- is as deep as the context nests definitions: covering.
export covering
prettyName : {auto c : Ref Ctxt Defs} ->
             Name -> Core String
prettyName (Nested (i, _) n)
    = do i' <- toFullNames (Resolved i)
         pure (!(prettyName i') ++ "," ++
               !(prettyName n))
prettyName (CaseBlock outer idx)
    = pure ("case block in " ++ !(prettyName outer))
prettyName (WithBlock outer idx)
    = pure ("with block in " ++ !(prettyName outer))
prettyName (NS ns n) = prettyName n
prettyName n = pure (show n)

-- The definition `n` names, which there must be.
definitionOf : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core GlobalDef
definitionOf fc n
    = do defs <- get Ctxt
         Just def <- lookupCtxtExact n (gamma defs)
              | Nothing => throw (UndefinedName fc n)
         pure def

-- What is recorded of a definition there is: it defines nothing, so it is
-- written past the check of a new one (`addCtxt`).
changeDef : {auto c : Ref Ctxt Defs} -> FC -> Name -> (GlobalDef -> GlobalDef) -> Core ()
changeDef fc n change = ignore $ writeEntry n (Decoded (change !(definitionOf fc n)))

export
setIsEscapeHatch : {auto c : Ref Ctxt Defs} ->
  FC -> Name -> Core ()
setIsEscapeHatch fc n = changeDef fc n { isEscapeHatch := True }

export
setFlag : {auto c : Ref Ctxt Defs} ->
        FC -> Name -> DefFlag -> Core ()
setFlag fc n fl = changeDef fc n { flags $= \fs => fl :: filter (/= fl) fs }

export
setNameFlag : {auto c : Ref Ctxt Defs} ->
              FC -> Name -> DefFlag -> Core ()
setNameFlag fc n fl
    = do defs <- get Ctxt
         [(n', i, def)] <- lookupCtxtName n (gamma defs)
              | res => ambiguousName fc n (map fst res)
         let flags' = fl :: filter (/= fl) (flags def)
         ignore $ addDef (Resolved i) ({ flags := flags' } def)

export
unsetFlag : {auto c : Ref Ctxt Defs} ->
            FC -> Name -> DefFlag -> Core ()
unsetFlag fc n fl = changeDef fc n { flags $= filter (/= fl) }

export
hasFlag : {auto c : Ref Ctxt Defs} ->
          FC -> Name -> DefFlag -> Core Bool
hasFlag fc n fl = pure (fl `elem` flags !(definitionOf fc n))

export
hasSetTotal : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core Bool
hasSetTotal fc n = pure $ isJust $ findSetTotal (flags !(definitionOf fc n))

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

export
setVisibility : {auto c : Ref Ctxt Defs} ->
                FC -> Name -> Visibility -> Core ()
setVisibility fc n vis = changeDef fc n { visibility := specified vis }

public export
record SearchData where
  constructor MkSearchData
  ||| determining argument positions
  detArgs : NatSet
  ||| Name of functions to use as hints, and whether ambiguity is allowed
  |||
  ||| In proof search, for every group of names
  |||  * If exactly one succeeds, use it
  |||  * If more than one succeeds, report an ambiguity error
  |||  * If none succeed, move on to the next group
  |||
  ||| This allows us to prioritise some names (e.g. to declare 'open' hints,
  ||| which we might us to open an implementation working as a module, or to
  ||| declare a named implementation to be used globally), and to have names
  ||| which are only used if all else fails (e.g. as a defaulting mechanism),
  ||| while the proof search mechanism doesn't need to know about any of the
  ||| details.
  hintGroups : List (Bool, List Name)

export
setMutWith : {auto c : Ref Ctxt Defs} ->
             FC -> Name -> List Name -> Core ()
setMutWith fc tn tns
    = do defs <- get Ctxt
         Just g <- lookupCtxtExact tn (gamma defs)
              | _ => throw (UndefinedName fc tn)
         let TCon a ps dets u _ cons det = definition g
              | _ => throw (GenericMsg fc (show (fullname g) ++ " is not a type constructor [setMutWith]"))
         updateDef tn (const (Just (TCon a ps dets u tns cons det)))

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
    = do defs <- get Ctxt
         Just g <- lookupCtxtExact tyn (gamma defs)
              | _ => throw (UndefinedName fc tyn)
         let TCon a ps _ u cons ms det = definition g
              | _ => throw (GenericMsg fc (show (fullname g) ++ " is not a type constructor [setDetermining]"))
         apos <- getPos 0 (forget args) g.type
         updateDef tyn (const (Just (TCon a ps apos u cons ms det)))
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
setDetags : {auto c : Ref Ctxt Defs} ->
            FC -> Name -> Maybe NatSet -> Core ()
setDetags fc tyn args
    = do defs <- get Ctxt
         Just g <- lookupCtxtExact tyn (gamma defs)
              | _ => throw (UndefinedName fc tyn)
         let TCon a ps det u cons ms _ = definition g
              | _ => throw (GenericMsg fc (show (fullname g) ++ " is not a type constructor [setDetermining]"))
         updateDef tyn (const (Just (TCon a ps det u cons ms args)))

export
setUniqueSearch : {auto c : Ref Ctxt Defs} ->
                  FC -> Name -> Bool -> Core ()
setUniqueSearch fc tyn u
    = do defs <- get Ctxt
         Just g <- lookupCtxtExact tyn (gamma defs)
              | _ => throw (UndefinedName fc tyn)
         let TCon a ps ds fl cons ms det = definition g
              | _ => throw (GenericMsg fc (show (fullname g) ++ " is not a type constructor [setDetermining]"))
         let fl' = { uniqueAuto := u } fl
         updateDef tyn (const (Just (TCon a ps ds fl' cons ms det)))

export
setExternal : {auto c : Ref Ctxt Defs} ->
              FC -> Name -> Bool -> Core ()
setExternal fc tyn u
    = do defs <- get Ctxt
         Just g <- lookupCtxtExact tyn (gamma defs)
              | _ => throw (UndefinedName fc tyn)
         let TCon a ps ds fl cons ms det = definition g
              | _ => throw (GenericMsg fc (show (fullname g) ++ " is not a type constructor [setDetermining]"))
         let fl' = { external := u } fl
         updateDef tyn (const (Just (TCon a ps ds fl' cons ms det)))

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
                     ({ typeHints $= insert tyn ((hintn, direct) :: hs)
                      } defs)
            else put Ctxt
                     ({ typeHints $= insert tyn ((hintn, direct) :: hs),
                        saveTypeHints $= ((tyn, hintn, direct) :: )
                      } defs)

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

export
addOpenHint : {auto c : Ref Ctxt Defs} -> Name -> Core ()
addOpenHint hintn_in
    = do hintn <- toResolvedNames hintn_in
         update Ctxt { openHints $= insert hintn () }

export
setOpenHints : {auto c : Ref Ctxt Defs} -> NameMap () -> Core ()
setOpenHints hs = update Ctxt { openHints := hs }

export
clearSavedHints : {auto c : Ref Ctxt Defs} -> Core ()
clearSavedHints = update Ctxt { saveTypeHints := [], saveAutoHints := [] }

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
getNS
    = do defs <- get Ctxt
         pure (currentNS defs)

-- Get the nested namespaces we're allowed to look inside
export
getNestedNS : {auto c : Ref Ctxt Defs} ->
              Core (List Namespace)
getNestedNS
    = do defs <- get Ctxt
         pure (nestedNS defs)

-- Add an import of this module: the module, whether it is re-exported,
-- the namespace it is imported as ("import X as Y" is X as Y; "import
-- public X" is, when re-exported, the same as "import X as [current
-- namespace]"), and where it is written.
export
addImported : {auto c : Ref Ctxt Defs} ->
              Import -> Core ()
addImported imp = update Ctxt { imported $= (imp ::) }

||| The pragmas this module writes, as its parse kept them.
export
setPragmaUses : {auto c : Ref Ctxt Defs} ->
                List PragmaUse -> Core ()
setPragmaUses uses = update Ctxt { pragmaUses := uses }

||| What this module's source spells, as its parse kept it.
export
setSourceSpelling : {auto c : Ref Ctxt Defs} ->
                    SourceSpelling -> Core ()
setSourceSpelling s = update Ctxt { sourceSpelling := s }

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

export
setVisible : {auto c : Ref Ctxt Defs} ->
             Namespace -> Core ()
setVisible nspace = update Ctxt { gamma->visibleNS $= SortedMap.insert nspace () }

-- Return True if the given namespace is visible in the context (meaning
-- the namespace itself, and any namespace it's nested inside)
export
isVisible : {auto c : Ref Ctxt Defs} ->
            Namespace -> Core Bool
isVisible nspace
    = do defs <- get Ctxt
         -- Visible if a namespace in scope is a parent of the one asked
         -- about. Every namespace the current one is nested in is nested in
         -- its outermost one, so one of them is
         -- a parent exactly when that one is; then the nested namespaces,
         -- searched as held; then the imported ones, a set asked once for
         -- each namespace the one asked about is nested in.
         let visible = \v => isParentOf v nspace
         pure (maybe False visible (outermost (currentNS defs))
               || holdsForSome visible (nestedNS defs)
               || holdsForSome (\p => isJust (SortedMap.lookup p (visibleNS (gamma defs))))
                               (parentsOf nspace))

-- Get the next entry id in the context (this is for recording where to go
-- back to when backtracking in the elaborator)
export
getNextEntry : {auto c : Ref Ctxt Defs} ->
               Core Int
getNextEntry
    = do defs <- get Ctxt
         pure (nextEntry (gamma defs))

-- Set the 'first entry' index (i.e. the first entry in the current file)
-- to the place we currently are in the context
export
resetFirstEntry : {auto c : Ref Ctxt Defs} ->
                  Core ()
resetFirstEntry
    = do defs <- get Ctxt
         put Ctxt ({ gamma->firstEntry := nextEntry (gamma defs) } defs)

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
getPPrint
    = do defs <- get Ctxt
         pure (printing (options defs))

export
setPPrint : {auto c : Ref Ctxt Defs} -> PPrinter -> Core ()
setPPrint ppopts = update Ctxt { options->printing := ppopts }

export
getDirs : {auto c : Ref Ctxt Defs} -> Core Dirs
getDirs
    = do defs <- get Ctxt
         pure (dirs (options defs))

export
addPackageDir: {auto c : Ref Ctxt Defs} -> PackageDir -> Core ()
addPackageDir pkg
    = update Ctxt { options->dirs->package_dirs $= ((::) pkg) . filter (\p => p.dir /= pkg.dir) }

export
addPackageSearchPath: {auto c : Ref Ctxt Defs} -> String -> Core ()
addPackageSearchPath dir =
  let newPath = parse dir
   in update Ctxt { options->dirs->package_search_paths $= ((::) newPath) . filter (/= newPath) }

export
addDataDir : {auto c : Ref Ctxt Defs} -> String -> Core ()
addDataDir dir = update Ctxt { options->dirs->data_dirs $= (++ [dir]) }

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
checkUnambig : {auto c : Ref Ctxt Defs} ->
               FC -> Name -> Core Name
checkUnambig fc n
    = do defs <- get Ctxt
         case !(lookupDefName n (gamma defs)) of
              [(fulln, i, _)] => pure (Resolved i)
              ns => ambiguousName fc n (map fst ns)

export
lazyActive : {auto c : Ref Ctxt Defs} -> Bool -> Core ()
lazyActive a = update Ctxt { options->elabDirectives->lazyActive := a }

export
setUnboundImplicits : {auto c : Ref Ctxt Defs} -> Bool -> Core ()
setUnboundImplicits a = update Ctxt { options->elabDirectives->unboundImplicits := a }

export
setPrefixRecordProjections : {auto c : Ref Ctxt Defs} -> Bool -> Core ()
setPrefixRecordProjections b = update Ctxt { options->elabDirectives->prefixRecordProjections := b }

export
setDefaultTotalityOption : {auto c : Ref Ctxt Defs} ->
                           TotalReq -> Core ()
setDefaultTotalityOption tot = update Ctxt { options->elabDirectives->totality := tot }

export
setNFThreshold : {auto c : Ref Ctxt Defs} ->
                 Nat -> Core ()
setNFThreshold max = update Ctxt { options->elabDirectives->nfThreshold := max }

export
isLazyActive : {auto c : Ref Ctxt Defs} ->
               Core Bool
isLazyActive
    = do defs <- get Ctxt
         pure (lazyActive (elabDirectives (options defs)))

export
isUnboundImplicits : {auto c : Ref Ctxt Defs} ->
                  Core Bool
isUnboundImplicits
    = do defs <- get Ctxt
         pure (unboundImplicits (elabDirectives (options defs)))

export
isPrefixRecordProjections : {auto c : Ref Ctxt Defs} -> Core Bool
isPrefixRecordProjections =
  prefixRecordProjections . elabDirectives . options <$> get Ctxt

export
getDefaultTotalityOption : {auto c : Ref Ctxt Defs} ->
                           Core TotalReq
getDefaultTotalityOption
    = do defs <- get Ctxt
         pure (totality (elabDirectives (options defs)))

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
export
setFromInteger : {auto c : Ref Ctxt Defs} ->
                 Name -> Core ()
setFromInteger n = update Ctxt { options $= setFromInteger n }

export
setFromString : {auto c : Ref Ctxt Defs} ->
                Name -> Core ()
setFromString n = update Ctxt { options $= setFromString n }

export
setFromChar : {auto c : Ref Ctxt Defs} ->
              Name -> Core ()
setFromChar n = update Ctxt { options $= setFromChar n }

export
setFromDouble : {auto c : Ref Ctxt Defs} ->
              Name -> Core ()
setFromDouble n = update Ctxt { options $= setFromDouble n }

export
setFromTTImp : {auto c : Ref Ctxt Defs} ->
               Name -> Core ()
setFromTTImp n = update Ctxt { options $= setFromTTImp n }

export
setFromName : {auto c : Ref Ctxt Defs} ->
              Name -> Core ()
setFromName n = update Ctxt { options $= setFromName n }

export
setFromDecls : {auto c : Ref Ctxt Defs} ->
               Name -> Core ()
setFromDecls n = update Ctxt { options $= setFromDecls n }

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
fstName
    = do defs <- get Ctxt
         pure $ maybe Nothing (Just . fstName) (pairnames (options defs))

export
sndName : {auto c : Ref Ctxt Defs} ->
          Core (Maybe Name)
sndName
    = do defs <- get Ctxt
         pure $ maybe Nothing (Just . sndName) (pairnames (options defs))

export
getRewrite :{auto c : Ref Ctxt Defs} ->
            Core (Maybe Name)
getRewrite
    = do defs <- get Ctxt
         pure $ maybe Nothing (Just . rewriteName) (rewritenames (options defs))

export
isEqualTy : {auto c : Ref Ctxt Defs} ->
            Name -> Core Bool
isEqualTy n
    = do defs <- get Ctxt
         case rewritenames (options defs) of
              Nothing => pure False
              Just r => pure $ !(getFullName n) == !(getFullName (equalType r))

export
fromIntegerName : {auto c : Ref Ctxt Defs} ->
                  Core (Maybe Name)
fromIntegerName
    = do defs <- get Ctxt
         pure $ fromIntegerName (primnames (options defs))

export
fromStringName : {auto c : Ref Ctxt Defs} ->
                 Core (Maybe Name)
fromStringName
    = do defs <- get Ctxt
         pure $ fromStringName (primnames (options defs))

export
fromCharName : {auto c : Ref Ctxt Defs} ->
               Core (Maybe Name)
fromCharName
    = do defs <- get Ctxt
         pure $ fromCharName (primnames (options defs))

export
fromDoubleName : {auto c : Ref Ctxt Defs} ->
               Core (Maybe Name)
fromDoubleName
    = do defs <- get Ctxt
         pure $ fromDoubleName (primnames (options defs))

export
fromTTImpName : {auto c : Ref Ctxt Defs} ->
                Core (Maybe Name)
fromTTImpName
    = do defs <- get Ctxt
         pure $ fromTTImpName (primnames (options defs))

export
fromNameName : {auto c : Ref Ctxt Defs} ->
               Core (Maybe Name)
fromNameName
    = do defs <- get Ctxt
         pure $ fromNameName (primnames (options defs))

export
fromDeclsName : {auto c : Ref Ctxt Defs} ->
                Core (Maybe Name)
fromDeclsName
    = do defs <- get Ctxt
         pure $ fromDeclsName (primnames (options defs))

export
getPrimNames : {auto c : Ref Ctxt Defs} -> Core PrimNames
getPrimNames = [| MkPrimNs fromIntegerName
                           fromStringName
                           fromCharName
                           fromDoubleName
                           fromTTImpName
                           fromNameName
                           fromDeclsName |]

export
getPrimitiveNames : {auto c : Ref Ctxt Defs} -> Core (List Name)
getPrimitiveNames = primNamesToList <$> getPrimNames

export
isPrimName : List Name -> Name -> Bool
isPrimName prims given = let (ns, nm) = splitNS given in go ns nm prims where

  go : Namespace -> Name -> List Name -> Bool
  go ns nm [] = False
  go ns nm (p :: ps)
    = let (ns', nm') = splitNS p in
      (nm' == nm && (ns' `isApproximationOf` ns))
      || go ns nm ps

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
setLogTimings : {auto c : Ref Ctxt Defs} -> Nat -> Core ()
setLogTimings n = update Ctxt { options->session->logTimings := Just n }

export
getSession : {auto c : Ref Ctxt Defs} ->
             Core Session
getSession
    = do defs <- get Ctxt
         pure (session (options defs))

export
setSession : {auto c : Ref Ctxt Defs} -> Session -> Core ()
setSession sopts = update Ctxt { options->session := sopts }

%inline
export
updateSession : {auto c : Ref Ctxt Defs} ->
                (Session -> Session) -> Core ()
updateSession f = setSession (f !getSession)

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
