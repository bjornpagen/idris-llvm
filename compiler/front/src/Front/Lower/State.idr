-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared lowering state, monad, registries, and cross-module callbacks.
module Front.Lower.State

import Algebra
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Normalise
import Core.Normalise.Run
import Core.Primitives.Names
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Subst
import Core.TT.Term
import Core.TT.Term.Subst
import Core.TT.Var
import Core.Value
import Data.Buffer
import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet as SSet
import Data.String
import public Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Prims.Hooks
import Front.Prims.Types
import public Idris.Snapshot
import public Idris.Syntax
import Libraries.Data.ANameMap
import Libraries.Data.IntMap
import Libraries.Data.StringMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

||| Condition under which a parametric receipt or action wrapper lowers to a
||| zero-wrapper unit-state representation (`TokAlwaysUnit` for `IORes`/`IO`/`Core`;
||| `TokParamUnit tyParamIdx dconParamIdx` for `STRes () a`/`ST () a`).
public export
data UnitTokenCond
  = TokAlwaysUnit
  | TokParamUnit Nat Nat

||| Non-indexed single-constructor receipt (`wsTokIdx = Just tokIdx`, such as
||| `PrimIO.IORes` or `Linear.ST.STRes`) or unit-state action wrapper
||| (`wsTokIdx = Nothing`, such as `Core.Core.Core`, `Control.Monad.ST.ST`, or
||| `Linear.ST.ST`).
public export
record WrapperSpec where
  constructor MkWrapperSpec
  wsTyCon     : Name
  wsDCon      : Name
  wsNumParams : Nat
  wsDConArity : Nat
  wsValIdx    : Nat
  wsTokIdx    : Maybe Nat
  wsParams    : List (Nat, Nat)
  wsTokenCond : UnitTokenCond
  wsIsBuiltin : Bool

public export
wrapperMatches : WrapperSpec -> Name -> Bool
wrapperMatches ws n =
  if ws.wsIsBuiltin
    then classifyTyConName n == Just (if isJust ws.wsTokIdx then STIORes else STIO)
    else ws.wsTyCon == n

||| Pure unwrap (`runCore act`) or state-execution (`execST act st`) function
||| on a unit-state action newtype.
public export
data IOUnwrapKind
  = IOUnwrap Nat Nat (Maybe Nat)
  | IOExec   Nat Nat Nat (Maybe Nat)

||| Recognized unit-state monadic bind (`io_bind`, `Prelude.IO.(>>=)`, `Linear.ST.stBind`).
public export
record IOBindSpec where
  constructor MkIOBindSpec
  -- The two live arguments are always the action and its continuation, last.
  actArgIdx     : Nat
  mUnitParamIdx : Maybe Nat

||| An action can be inert to form and effectful to execute.
public export
record ActionFacts where
  constructor Observed
  firstRun : Maybe Nat
  inertFormation : Bool

||| Explicit lifecycle state of a specialized or synthetic function entry.
||| Pending entries let recursive calls bind to the registered signature without
||| rebuilding the body; rejected entries fail fast without retrying.
public export
data SpecStatus
  = SpecPending FnInfo
  | SpecResolved FnInfo
  | SpecRejected FrontErr

public export
data StaticArg
  = SAErased
  | SAUnbound
  | SARuntime (Maybe ClosedTerm)
  | SAStatic ClosedTerm
  | SACap ClosedTerm (List Ty)

-- A function name selects a bucket by interned identity. Every comparison
-- inside the bucket uses exact operands, capture layouts, origin and mode.
-- A pending reservation and its completed body use the same immutable key.
public export
data SpecOperandKind = OpErased | OpUnbound | OpRuntime | OpSingleton | OpStatic | OpClosure

specOperandKindCode : SpecOperandKind -> Bits8
specOperandKindCode OpErased    = 0
specOperandKindCode OpUnbound   = 1
specOperandKindCode OpRuntime   = 2
specOperandKindCode OpSingleton = 3
specOperandKindCode OpStatic    = 4
specOperandKindCode OpClosure   = 5

public export
Eq SpecOperandKind where
  a == b = specOperandKindCode a == specOperandKindCode b

public export
Ord SpecOperandKind where
  compare a b = compare (specOperandKindCode a) (specOperandKindCode b)

public export
Operand : Type
Operand = (SpecOperandKind, List Ty, List KeyNode)

public export
operand : StaticArg -> Operand
operand SAErased = (OpErased, [], [])
operand SAUnbound = (OpUnbound, [], [])
operand (SARuntime Nothing) = (OpRuntime, [], [])
operand (SARuntime (Just t)) = (OpSingleton, [], termKey t)
operand (SAStatic t) = (OpStatic, [], termKey t)
operand (SACap t fields) = (OpClosure, fields, termKey t)

public export
SpecInputs : Type
SpecInputs = (Bool, Maybe (String, Nat, Nat), List Operand)

public export
SpecKey : Type
SpecKey = (Name, SpecInputs)

public export
Specializations : Type
Specializations = NameMap (SortedMap SpecInputs SpecStatus)

export
Ord Ty where
  compare = cmpTy

export
distinct : Ord a => List a -> List a
distinct xs = reverse $ snd $ foldl (\acc@(seen, keep), x =>
  if isJust (SortedMap.lookup x seen) then acc else (SortedMap.insert x () seen, x :: keep)) (SortedMap.empty, []) xs

public export
RelevanceMode : Type
RelevanceMode = Either Bool (Bool, Bool)

public export
RelevanceKey : Type
RelevanceKey = (Name, RelevanceMode, List (Nat, List KeyNode))

public export
TypeArguments : Type
TypeArguments = List (List KeyNode)

public export
data LayoutVisit = Initial TypeArguments | Extended TypeArguments

export
Eq LayoutVisit where
  Initial x == Initial y = x == y
  Extended x == Extended y = x == y
  _ == _ = False

-- What a scan of one type does, in source order. Verdicts, visited marks
-- and cuts depend on the path to the type, so none of them is kept.
public export
data ScanStep : Type where
  Asks   : {0 x : Name} -> Term [x] -> ScanStep
  Visits : (Name, TypeArguments) -> List ClosedTerm -> List Name -> ScanStep
  Unsettled : ScanStep

-- One opened declaration per resolved constructor, before instantiation.
public export
record ConstructorDecl where
  constructor DeclaredCtor
  fullCtor : Name
  ctorTag : Int
  ctorArity : Nat
  erasedArgs : NatSet
  telescope : ClosedTerm
  resultFamily : Maybe Name

-- All that lowering keeps about one type constructor. A scan, a walk and a layout
-- write here, so read the record again after a step that may start one.
public export
record Family where
  constructor MkFamily
  kind           : Maybe SpecialTyCon
  isInterface    : Maybe Bool
  functions      : Maybe NatSet
  mayHide        : Maybe Bool
  hides          : SortedMap TypeArguments (Maybe Bool)
  relevant       : SortedMap (RelevanceMode, List (Nat, List KeyNode)) NatSet
  relevantNoHo   : Maybe NatSet
  declaredNoHo   : Maybe NatSet
  nullarySum     : Maybe Nat
  plainPrefix    : Maybe Nat
  scans          : SortedMap TypeArguments (List ClosedTerm, List ScanStep)
  written        : Maybe Nat

-- What a literal is compared by. A type of 256 values ends by itself, as do the primitive types.
export total
literalSize : Constant -> Nat
literalSize (I n)   = cast (abs n)
literalSize (I8 _)  = 0
literalSize (I16 n) = cast (abs n)
literalSize (I32 n) = cast (abs n)
literalSize (I64 n) = cast (abs n)
literalSize (BI n)  = cast (abs n)
literalSize (B8 _)  = 0
literalSize (B16 n) = cast n
literalSize (B32 n) = cast n
literalSize (B64 n) = cast n
literalSize (Ch c)  = cast (ord c)
literalSize c       = length (show c)

||| The largest literal of a key.
export
largest : Nat -> List KeyNode -> Nat
largest = foldl (\most => \case Literal c => max most (literalSize c); _ => most)

coversLit : Maybe Nat -> KeyNode -> KeyNode -> Bool
coversLit _ (Literal _) (Literal (PrT _)) = False
coversLit written (Literal x) (Literal y) = maybe False (\most => max most (literalSize x) < literalSize y) written
coversLit _ _ _ = False

embedsOne : Maybe Nat -> List KeyNode -> List KeyNode -> Maybe Bool
embedsOne written = go False
  where
    go : Bool -> List KeyNode -> List KeyNode -> Maybe Bool
    go diff [] [] = Just diff
    go _ [] (_ :: _) = Just True
    go _ (_ :: _) [] = Nothing
    go diff (x :: xs) (y :: ys) =
      if x == y then go diff xs ys
      else if coversLit written x y then go True xs ys
      else go True (x :: xs) ys

export total
growsKey : Maybe Nat -> List KeyNode -> List KeyNode -> Bool
growsKey written before after = embedsOne written before after == Just True

||| `before` is left when nodes are dropped from `after`. A literal past `written`, if given,
||| also stands for every smaller one. No path of types is endless without two such steps.
export total
grows : (written : Maybe Nat) -> TypeArguments -> TypeArguments -> Bool
grows written = go False
  where
    go : Bool -> TypeArguments -> TypeArguments -> Bool
    go diff [] [] = diff
    go diff (b :: bs) (a :: as) = case embedsOne written b a of
      Nothing => False
      Just changed => go (diff || changed) bs as
    go _ _ _ = False

-- An input container can hold a tree whose children use the same
-- container at a larger type. The first embedding records that change.
-- Only another extension of that very chain witnesses repeated growth.
-- Exact cycles have already closed through the reserved layout.
export
visitLayout : (written : Maybe Nat) -> TypeArguments -> List LayoutVisit -> Either TypeArguments LayoutVisit
visitLayout written args = foldlM step (Initial args)
  where
    step : LayoutVisit -> LayoutVisit -> Either TypeArguments LayoutVisit
    step visit (Initial old) = Right (if grows written old args then Extended args else visit)
    step visit (Extended old) = if grows written old args then Left old else Right visit

-- Keys that hold equal operands hold one: the first that was made.
export
sharedKey : SpecKey -> SortedMap Operand Operand -> (SpecKey, SortedMap Operand Operand)
sharedKey (n, io, site, operands) seen =
  let (kept, seen) = foldr {acc = (List Operand, SortedMap Operand Operand)} (\o, (kept, seen) => maybe (o :: kept, SortedMap.insert o o seen)
        (\same => (same :: kept, seen)) (SortedMap.lookup o seen)) ([], seen) operands
  in ((n, io, site, kept), seen)

public export
ApplyKey : Type
ApplyKey = (Nat, Either (List KeyNode) (Ty, Bits8), Ty)

export
lookupSpec : (Name, k) -> NameMap (SortedMap k v) -> Maybe v
lookupSpec (n, key) table = NameMap.lookup n table >>= SortedMap.lookup key

export
putSpec : Ord k => (Name, k) -> v -> NameMap (SortedMap k v) -> NameMap (SortedMap k v)
putSpec (n, key) status table =
  let bucket = fromMaybe SortedMap.empty (NameMap.lookup n table)
  in NameMap.insert n (SortedMap.insert key status bucket) table

-- One binder of a function's type as its call site classified it. The
-- specialization key and the callee's parameter both come from this value.
public export
data ParamStep : Type where
  Erase   : ParamStep
  Const   : ClosedTerm -> ParamStep
  Inert   : ClosedTerm -> ParamStep
  Capture : ClosedTerm -> List Ty -> ParamStep
  Absent  : ParamStep
  Pass    : (keyed : Bool) -> RigCount -> ClosedTerm -> ParamStep
  Unfixed : ClosedTerm -> ParamStep
  Depend  : {x : Name} -> RigCount -> ClosedTerm -> Term [x] -> Either ClosedTerm (Maybe ClosedTerm) -> ParamStep

public export
record Params where
  constructor MkParams
  steps  : List (Name, ParamStep)
  result : ClosedTerm

export total
before : (Name, ParamStep) -> Params -> Params
before step = { steps $= (step ::) }

export total
stepKey : ParamStep -> Maybe StaticArg
stepKey Erase                    = Just SAErased
stepKey (Const v)                = Just (SAStatic v)
stepKey (Inert v)                = Just (SACap v [])
stepKey (Capture tm caps)        = Just (SACap tm caps)
stepKey Absent                   = Just SAUnbound
stepKey (Pass keyed _ _)         = if keyed then Just (SARuntime Nothing) else Nothing
stepKey (Unfixed _)              = Just (SARuntime Nothing)
stepKey (Depend _ _ _ value)     = Just (either SAStatic SARuntime value)

public export
record PolyApplySite where
  constructor MkPolyApplySite
  function   : FnInfo
  paPolySid  : Nat
  paFc       : FC
  paArgument : Either ClosedTerm (Ty, OwnershipMode)
  paState    : PolySiteState

-- Only a static term or a captured function can extend a chain. A
-- runtime singleton still has a key but never contributes a parent.
public export
data ArgGrowth = FixedArg | Chain StaticArg (List KeyNode) Nat

export total
growthDepth : ArgGrowth -> Nat
growthDepth FixedArg = 0
growthDepth (Chain _ _ d) = d

public export
SpecStack : Type
SpecStack = NameMap (List (List ArgGrowth))

-- Pattern matching and primitive admission consult the same lexical
-- function, whether it is named or exposed inside a selector.
public export
record FnScope where
  constructor MkFnScope
  owner : Maybe Name
  inUserCode  : Bool
  inDecEqCore : Bool
  userCallFc  : Maybe FC
  diagCallFc  : Maybe FC
  partialName : Maybe Name -- crashes at a missing clause under this name
  curFnNames  : List Name
  curFnArity  : Nat
  selectors   : List (ps : Scope ** Term ps)

||| Call-site origin split into runtime crash attribution (only carried when the
||| specialization key fixes that site) and enclosing user site for diagnostics.
public export
record CallOrigin where
  constructor MkCallOrigin
  inUser  : Bool
  crashFc : Maybe FC
  diagFc  : Maybe FC

-- Derive forwarding only from a complete, sealed, single-entry body.
-- The only executable operands are the action and (in sequence) its
-- delayed successor. All other operations and all other uses reject.
public export
data ActionFlow = SameAction | RunAction | RunThen

export total
inspectAction : SortedMap FnId ActionFlow -> ClosTable -> FnGraph -> Maybe ActionFlow
inspectAction previous table g = do
  [r] <- pure g.regions | _ => Nothing
  [] <- pure r.decls | _ => Nothing
  case (r.args, g.nodes) of
    ([a], [exit]) => do
      TClosure _ <- pure a.argTy | _ => Nothing
      True <- pure (ends r [] exit a.argId) | _ => Nothing
      case exit.instr of
        InstReturn => Just SameAction
        InstTailCall name => lookup name previous
        _ => Nothing
    ([a], [copy, exit]) => do
      InstCall name <- pure copy.instr | _ => Nothing
      SameAction <- lookup name previous | _ => Nothing
      True <- pure (copy.src == [a.argId] && ends r [copy.nodeId] exit copy.nodeId) | _ => Nothing
      InstTailCall next <- pure exit.instr | _ => Nothing
      lookup next previous
    ([a], [world, app, exit]) => do
      True <- pure (runs world a.argId a.argTy app g.retTy &&
                    ends r [app.nodeId] exit app.nodeId && exit.instr == InstReturn) | _ => Nothing
      Just RunAction
    ([a, b], [world, app, force, next, exit]) => do
      True <- pure (a.argMode == Owned && b.argMode == Owned) | _ => Nothing
      InstMemoForce _ <- pure force.instr | _ => Nothing
      True <- pure (runs world a.argId a.argTy app TUnit &&
                    b.argTy == TMemo force.ty && force.src == [b.argId] &&
                    runs world force.nodeId force.ty next g.retTy &&
                    ends r [app.nodeId, force.nodeId, next.nodeId] exit next.nodeId &&
                    exit.instr == InstReturn) | _ => Nothing
      Just RunThen
    _ => Nothing
  where
    ends : RegionNode -> List UOpId -> UOpNode -> UOpId -> Bool
    ends r ops exit arg = r.stmts == ops && r.term == exit.nodeId && exit.src == [arg]

    runs : UOpNode -> UOpId -> Ty -> UOpNode -> Ty -> Bool
    runs world arg (TClosure cid) app ret =
      case lookupClosHandle cid table of
        Just h => h.closBinder == RuntimeBinder TUnit Owned && h.retTy == ret &&
                  world.instr == InstConst CUnit && isNil world.src && world.ty == TUnit &&
                  app.instr == InstApply &&
                  app.src == [arg, world.nodeId] && app.ty == ret
        Nothing => False
    runs _ _ _ _ _ = False

||| How one argument of a declaration's telescope reaches its callee.
public export
data ArgSlot = Runs | InType | Omitted

-- A transfer has one live argument. Bind both ends in the same scope
-- so later erased arguments can refine the result without moving it.
public export
data Passage : Type where
  Transfer : (bs : Scope) -> Var bs -> Term bs -> Term bs -> Passage
  UnverifiedTransfer : Passage

export total
substEnvFor : (ps : Scope) -> List (Term vars) -> Maybe (SubstEnv ps vars, List (Term vars))
substEnvFor [] rest = Just ([], rest)
substEnvFor (_ :: ps) (a :: as) = do
  (sub, extra) <- substEnvFor ps as
  Just (a :: sub, extra)
substEnvFor (_ :: _) [] = Nothing

-- All three terms live in the caller's scope. In particular, a dynamic
-- limit can refer to a real local instead of a closed placeholder.
export total
crossing : Passage -> List (Term vs) -> Maybe (Term vs, Term vs, Term vs)
crossing (Transfer bs v src dst) args = do
  (env, []) <- substEnvFor bs (reverse args) | _ => Nothing
  pure (instantiateAll env src, Core.TT.Subst.Var.index env v, instantiateAll env dst)
crossing UnverifiedTransfer _ = Nothing

public export
data SeqCacheEntry : (0 w : CheckedWorld) -> Type where
  NoSeqRep  : SeqCacheEntry w
  HasSeqRep : (h : DeclHandle w ** CertifiedSequence w h) -> SeqCacheEntry w

public export
record LowerState (0 world : CheckedWorld) where
  constructor MkLowerState
  checkedWorld : CheckedWorld
  0 worldEq    : checkedWorld = world
  scratchBuf  : Buffer
  sumReg      : SumRegistry world
  layoutPath  : (NameMap (List LayoutVisit), NameMap (List LayoutVisit))
  closTable   : ClosTable
  nextFn      : Bound Functions
  fnMap       : StringMap SpecStatus
  instances   : Specializations
  operandMap  : SortedMap Operand Operand
  actionFlows : SortedMap FnId ActionFlow
  installSupport : BuiltBody -> Core ()
  specStack   : SpecStack
  userMods    : List ModuleIdent
  userModSet  : SortedSet ModuleIdent
  activeFn    : FnScope
  families    : NameMap Family
  openings    : NameMap Opening
  fnRelParamMap : NameMap (Maybe (Nat, NatSet))
  argSlotMap  : NameMap (List ArgSlot)
  bodyReadMap : SortedMap (Name, Nat) Bool
  closureLedger : ProofClosureLedger world
  traceLower  : Bool
  polyMems         : IntMap (Nat, SnocList PolyMember)
  polySites        : SortedMap ApplyKey PolyApplySite
  polySitesBySid   : IntMap (List ApplyKey)
  pendingPolyQueue : List ApplyKey
  pendingPolySet   : SortedSet ApplyKey
  rustImports      : RustRegistry
  providers        : Providers KnownFn world rustImports
  wrapperTyMap     : NameMap (Maybe WrapperSpec)
  ioUnwrapFnMap    : NameMap (Maybe IOUnwrapKind)
  ioBindFnMap      : NameMap (Maybe IOBindSpec)
  inlineAcyclicMap : NameMap Bool
  inlineActions : NameMap ActionFacts
  constructors : NameMap (Maybe ConstructorDecl)
  passages : NameMap (Maybe Passage)
  carrierShapes : NameMap (Maybe (Name, BoundaryDirection))
  seqCache : SortedMap (DeclHandle world) (SeqCacheEntry world)
  castShapes : (Nat, SortedMap (Ty, List KeyNode) (Nat, ClosedTerm))

export
initialLowerState : (world : CheckedWorld) -> Buffer -> List ModuleIdent -> Bool ->
                    (imports : RustRegistry) -> Providers KnownFn world imports ->
                    (BuiltBody -> Core ()) -> LowerState world
initialLowerState world buf mods tracing imports providers installSupport =
  MkLowerState world Refl buf emptySumRegistry (NameMap.empty, NameMap.empty) emptyClosTable emptyBound StringMap.empty NameMap.empty
    empty empty installSupport NameMap.empty mods (SSet.fromList mods) (MkFnScope Nothing True False Nothing Nothing Nothing [] 0 [])
    NameMap.empty NameMap.empty NameMap.empty NameMap.empty empty emptyClosureLedger tracing
    empty empty empty [] SSet.empty
    imports providers NameMap.empty NameMap.empty NameMap.empty
    NameMap.empty NameMap.empty NameMap.empty NameMap.empty NameMap.empty SortedMap.empty (0, empty)

||| Pure O(1) incremental worklist helpers for polymorphic dispatch sites.
export total
enqueuePolyKey : ApplyKey -> (List ApplyKey, SortedSet ApplyKey) -> (List ApplyKey, SortedSet ApplyKey)
enqueuePolyKey key st@(q, seen) =
  if SSet.contains key seen then st else (key :: q, SSet.insert key seen)

export total
enqueuePolySid : Nat -> IntMap (List ApplyKey) ->
                 (List ApplyKey, SortedSet ApplyKey) -> (List ApplyKey, SortedSet ApplyKey)
enqueuePolySid sid bySid st =
  foldl (\acc, k => enqueuePolyKey k acc) st (fromMaybe [] (IntMap.lookup (cast sid) bySid))

export total
popPolyKey : (List ApplyKey, SortedSet ApplyKey) -> Maybe (ApplyKey, (List ApplyKey, SortedSet ApplyKey))
popPolyKey ([], _)      = Nothing
popPolyKey (k :: ks, s) = Just (k, (ks, SSet.delete k s))

export total
appendPolyMember : Nat -> PolyMember -> IntMap (Nat, SnocList PolyMember) -> (Nat, IntMap (Nat, SnocList PolyMember))
appendPolyMember sid mem tbl =
  let (cnt, snoc) = fromMaybe (0, Lin) (IntMap.lookup (cast sid) tbl)
  in (cnt, IntMap.insert (cast sid) (S cnt, snoc :< mem) tbl)

export total
polyMemberList : Nat -> IntMap (Nat, SnocList PolyMember) -> (Nat, List PolyMember)
polyMemberList sid tbl = case IntMap.lookup (cast sid) tbl of
  Nothing          => (0, [])
  Just (cnt, snoc) => (cnt, snoc <>> [])

export total
registerPolySite : {0 world : CheckedWorld} -> Nat -> ApplyKey -> PolyApplySite -> LowerState world -> LowerState world
registerPolySite sid key site st =
  let prev = fromMaybe [] (IntMap.lookup (cast sid) st.polySitesBySid)
      (q', s') = enqueuePolyKey key (st.pendingPolyQueue, st.pendingPolySet)
  in { polySites        $= SortedMap.insert key site
     , polySitesBySid   $= IntMap.insert (cast sid) (key :: prev)
     , pendingPolyQueue := q'
     , pendingPolySet   := s' } st

export total
recordPolyMember : {0 world : CheckedWorld} -> Nat -> PolyMember -> SumRegistry world -> LowerState world -> LowerState world
recordPolyMember sid mem reg' st =
  let (_, mems') = appendPolyMember sid mem st.polyMems
      (q', s')   = enqueuePolySid sid st.polySitesBySid (st.pendingPolyQueue, st.pendingPolySet)
  in { polyMems         := mems'
     , sumReg           := reg'
     , pendingPolyQueue := q'
     , pendingPolySet   := s' } st

public export
data LSt : Type where

public export
record SourceCall (0 scWorld : CheckedWorld) where
  constructor OnFile
  callee : GlobalDef
  origin : Declaration scWorld callee
  registry : RustRegistry
  0 catalog : Providers KnownFn scWorld registry
  selection : Maybe (Subset (Provider KnownFn) (Granted catalog origin))

public export
withWorldEq : {0 world : CheckedWorld} -> (st : LowerState world) ->
              {0 p : CheckedWorld -> Type} -> p st.checkedWorld -> p world
withWorldEq st x = replace {p} st.worldEq x

export
resolveDeclW : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
               {auto ls : Ref LSt (LowerState world)} ->
               Name -> Core (Maybe (gd : GlobalDef ** Declaration world gd))
resolveDeclW nm = do
  st <- get LSt
  res <- resolveDeclaration st.checkedWorld nm
  pure (withWorldEq st {p = \w => Maybe (gd : GlobalDef ** Declaration w gd)} res)

export
resolveCall : {0 world : CheckedWorld} -> LowerState world -> Name -> Core (Maybe (Either (n : Nat ** PrimFn n) (SourceCall world)))
resolveCall st name = do
  raw <- resolveBinding st.checkedWorld name
  Just (Right (gd ** d)) <- pure (withWorldEq st {p = \w => Maybe (Either (n : Nat ** PrimFn n) (gd : GlobalDef ** Declaration w gd))} raw)
    | Just (Left op) => pure (Just (Left op))
    | Nothing => pure Nothing
  pure (Just (Right (OnFile gd d st.rustImports st.providers (provider st.providers gd d))))

export
fileCall : {0 world : CheckedWorld} -> {auto ls : Ref LSt (LowerState world)} -> Name -> Core (Maybe (SourceCall world))
fileCall name = do
  Just (Right call) <- resolveCall !(get LSt) name | _ => pure Nothing
  pure (Just call)

export
knownCall : {0 world : CheckedWorld} -> SourceCall world -> Maybe KnownFn
knownCall call = do
  Element (LibraryHook meaning) _ <- call.selection | _ => Nothing
  Just meaning

newFamily : Name -> Family
newFamily fullN = MkFamily (classifyTyConName fullN) Nothing Nothing Nothing empty empty Nothing Nothing Nothing Nothing empty Nothing

export
family : {0 world : CheckedWorld} -> {auto ls : Ref LSt (LowerState world)} -> Name -> Core Family
family fullN = do
  st <- get LSt
  case NameMap.lookup fullN st.families of
    Just known => pure known
    Nothing => do
      let new = newFamily fullN
      put LSt ({ families $= NameMap.insert fullN new } st)
      pure new

export
note : {0 world : CheckedWorld} -> {auto ls : Ref LSt (LowerState world)} -> Name -> (Family -> Family) -> Core ()
note fullN f = do
  st <- get LSt
  let fam = fromMaybe (newFamily fullN) (NameMap.lookup fullN st.families)
  put LSt ({ families $= NameMap.insert fullN (f fam) } st)

||| An answer that is worked out when it is first asked for.
export
noted : {0 world : CheckedWorld} -> {auto ls : Ref LSt (LowerState world)} -> Maybe a -> (a -> Family -> Family) -> Name -> Core a -> Core a
noted (Just known) _ _ _ = pure known
noted Nothing keep fullN compute = do res <- compute; note fullN (keep res); pure res

||| A new function. Its name says which one it is only to a reader.
export
newFn : {0 world : CheckedWorld} -> {auto ls : Ref LSt (LowerState world)} -> String -> List (Ty, OwnershipMode) -> Ty -> Core FnInfo
newFn stem params retTy = do
  st <- get LSt
  let (self, end) = allot st.nextFn
  put LSt ({ nextFn := end } st)
  pure (MkFnInfo self (stem ++ "__f" ++ show self) params retTy)

||| Memoized synthetic helper registration sharing the `fnMap` lifecycle
||| (`SpecPending` -> `SpecResolved` / `SpecRejected`).
export
withMemoFn : {0 world : CheckedWorld} -> {auto ls : Ref LSt (LowerState world)} ->
             String -> String -> List (Ty, OwnershipMode) -> Ty ->
             (FnInfo -> Core (Either FrontErr ())) -> Core (Either FrontErr FnInfo)
withMemoFn key stem params retTy build = do
  st <- get LSt
  case StringMap.lookup key st.fnMap of
    Just (SpecResolved info) => pure (Right info)
    Just (SpecPending info)  => pure (Right info)
    Just (SpecRejected err)  => pure (Left err)
    Nothing => do
      info <- newFn stem params retTy
      update LSt { fnMap $= StringMap.insert key (SpecPending info) }
      case !(build info) of
        Left err => do
          update LSt { fnMap $= StringMap.insert key (SpecRejected err) }
          pure (Left err)
        Right () => do
          update LSt { fnMap $= StringMap.insert key (SpecResolved info) }
          pure (Right info)

||| Reserve a worker `FnInfo` via `Front.Builder.reserveWorker`.
export
reserveWorkerM : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
                 {auto ls : Ref LSt (LowerState world)} ->
                 (decl : Declaration world gd) -> (execIO : Bool) ->
                 (ps : List ParamClass) -> (retTy : Ty) -> Core FnInfo
reserveWorkerM decl execIO ps retTy = do
  st <- get LSt
  let (info, end) = reserveWorker decl execIO ps retTy st.nextFn
  put LSt ({ nextFn := end } st)
  pure info

public export
LowerM : {0 world : CheckedWorld} -> Type -> Type
LowerM {world} a = {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                   {auto ls : Ref LSt (LowerState world)} -> Core (Either FrontErr a)

public export
data BranchShape = BooleanChoice | TaggedChoice Nat (Maybe (CtorInfo, Ty)) CtorInfo Ty

public export
unwrapDelayedArg : Term vars -> Maybe (Term vars)
unwrapDelayedArg (TDelay _ _ _ inner)  = Just inner
unwrapDelayedArg (As _ _ _ p)          = unwrapDelayedArg p
unwrapDelayedArg tm                    = unwrapDelayedLet tm

public export
isTrivialLazy : Term vars -> Bool
isTrivialLazy (Local {})             = True
isTrivialLazy (Erased _ Placeholder) = True
isTrivialLazy (As _ _ _ p)           = isTrivialLazy p
isTrivialLazy _                      = False

public export
data RtArg : Type where
  RtExpr : LocalEnv vars -> Term vars -> RtArg
  RtVal  : UOpId -> RtArg

public export
data LazyBranch : Scope -> Type where
  LBDelayed : Term vars -> LazyBranch vars
  LBEager   : UOpId -> Maybe ClosHandle -> LazyBranch vars

||| Callback interface breaking circularity across `Hooks`, `Case`, `Expr`, and `Lower`.
public export
record LowerCallbacks (0 cbWorld : CheckedWorld) where
  constructor MkCallbacks
  cbEnsureFn      : {0 vs : Scope} -> FC -> SourceCall cbWorld -> Params -> LocalEnv vs -> List (Term vs) -> LowerM {world = cbWorld} FnInfo
  cbEnsureFnIO    : {0 vs : Scope} -> FC -> SourceCall cbWorld -> Params -> LocalEnv vs -> List (Term vs) -> LowerM {world = cbWorld} FnInfo
  lowerExpr       : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
                    LowerM {world = cbWorld} (UOpId, FnBuilder)
  lowerTail       : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> LowerTarget -> FnBuilder ->
                    LowerM {world = cbWorld} RegionEnd
  lowerExecIOU    : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
                    LowerM {world = cbWorld} (UOpId, FnBuilder)
  cbBranch        : {0 vars : Scope} -> FC -> LocalEnv vars -> UOpId -> BranchShape -> Ty ->
                    Term vars -> Term vars -> FnBuilder -> LowerM {world = cbWorld} (UOpId, FnBuilder)
  cbLowerInlineIO : {0 vars : Scope} -> FC -> LocalEnv vars -> SourceCall cbWorld -> List (Term vars) ->
                    Nat -> FnBuilder -> LowerM {world = cbWorld} (Maybe (UOpId, FnBuilder))

public export
lowerExprU : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
             LowerM {world} (UOpId, FnBuilder)
lowerExprU cb = cb.lowerExpr

public export
ok : a -> Core (Either FrontErr a)
ok = pure . Right

public export
failE : FrontErr -> Core (Either FrontErr a)
failE = pure . Left

public export
bindL : Core (Either FrontErr a) -> (a -> Core (Either FrontErr b)) -> Core (Either FrontErr b)
bindL m k = m >>= either (pure . Left) k

export total
finishRootE : RegionEnd -> Either FrontErr BuiltBody
finishRootE end@(_, b) = mapFst (ErrInternal (builderFnName b) . Misbuilt . show) (finishRoot end)

export total
finishSubE : RegionEnd -> Either FrontErr (RegionId, FnBuilder)
finishSubE end@(_, b) = mapFst (ErrInternal (builderFnName b) . Misbuilt . show) (finishSubRegion end)

public export
emitApplyHandleM : {0 world : CheckedWorld} -> FC -> ClosHandle -> UOpId -> List UOpId -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
emitApplyHandleM fc h clos args b =
  pure (mapFst (\err => refuse RefType fc (show err) "ensure closure application supplies the exact parameter arity")
               (emitApplyHandle h clos args b))

-- What a reading of a type meets below its head: whether a name to make full,
-- and the functions, which stay as they are unless every context reduces them.
Parts : Type
Parts = (Bool, List Name)

named : Name -> Parts -> Parts
named n = mapFst (|| case n of Resolved _ => True; _ => False)

-- Nothing if a part computes in every context.
partsOf : (applied : Bool) -> Term vars -> Parts -> Maybe Parts
partsOf False (Local {}) ps = Just ps
partsOf _ (App _ f x) ps = partsOf True f ps >>= partsOf False x
-- A bare primitive type can read back as a constant or universe.
partsOf False (Ref _ (TyCon Z) n) ps = maybe (Just (named n ps)) (const Nothing) (knownRoot n)
partsOf _ (Ref _ Func n) ps = Just (named n (mapSnd (n ::) ps))
partsOf _ (Ref _ _ n) ps = Just (named n ps)
partsOf False (TType _ n) ps = Just (named n ps)
partsOf False (TDelayed _ _ t) ps = partsOf False t ps
partsOf False (Bind _ _ (Pi _ _ (DefImplicit _) _) _) _ = Nothing
partsOf False (Bind _ _ (Pi _ _ _ dom) cod) ps = partsOf False dom ps >>= partsOf False cod
partsOf False (Erased _ (Dotted _)) _ = Nothing
partsOf False tm ps = case tm of PrimVal {} => Just ps; Erased {} => Just ps; _ => Nothing
partsOf _ _ _ = Nothing

-- Whether a part of a type computes, so that what it mentions is not settled.
export
computes : Term vars -> Bool
computes tm = isNothing (partsOf False tm (False, []))

-- Nothing if a reading evaluates the type, else whether it has a name to make full.
settled : {auto c : Ref Ctxt Defs} -> Term vars -> Core (Maybe Bool)
settled tm = do
  let False = opens tm | True => pure Nothing
      Just (toName, fns) = partsOf False tm (False, []) | Nothing => pure Nothing
  if isNil fns then pure (Just toName) else do
    gam <- (.gamma) <$> get Ctxt
    reduced <- anyM (\n => maybe False (\d => case d.definition of PMDef info _ _ => info.alwaysReduce; _ => False) <$> lookupCtxtExact n gam) fns
    pure (toMaybe (not reduced) toName)
  where
    opens : Term vs -> Bool
    opens (TDelayed _ _ t) = opens t
    opens t = case getFn t of Ref _ Func _ => True; Local {} => True; _ => False

-- A storage projection never authorizes evaluation of a stuck index.
export
indexDefinition : {auto c : Ref Ctxt Defs} -> Name -> Core (Maybe GlobalDef)
indexDefinition n = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact n defs.gamma | Nothing => pure Nothing
  pure (toMaybe (unfolds defs indexOpts gd) gd)

export
evaluateIn : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> LookupScope -> Env Term vs -> Term vs -> Core (NF vs)
evaluateIn red env tm = nfOpts indexOpts ({ gamma->lookupReturns := red } !(get Ctxt)) env tm

readBy : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> LookupScope -> Env Term vs -> Term vs -> Core (Term vs)
readBy red env tm = evaluateIn red env tm >>= quoteCleared !(get Ctxt) env >>= toFullNames

||| A closed type with its head opened. At `ReturnsReducing`, as read inside another type.
export
readTypeBy : {auto c : Ref Ctxt Defs} -> LookupScope -> ClosedTerm -> Core ClosedTerm
readTypeBy _ tm@(PrimVal _ (PrT _))    = pure tm
readTypeBy _ tm@(Erased _ Placeholder) = pure tm
readTypeBy _ tm@(TType _ (Resolved _)) = toFullNames tm
readTypeBy _ tm@(TType _ _)            = pure tm
readTypeBy red tm = settled tm >>= \case
  Just False => pure tm
  Just True  => toFullNames tm
  Nothing    => readBy red Env.empty tm

public export
unfoldPiSpine : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
unfoldPiSpine env tm = evaluateIn ReturnsEvery env tm >>= quoteSpine !(get Ctxt) env

public export
normaliseIn : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
normaliseIn = readBy ReturnsEvery

public export
normaliseHead : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core ClosedTerm
normaliseHead = readTypeBy ReturnsEvery

export
natBoundIn : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Env Term vs -> Term vs -> Core (Maybe Integer)
natBoundIn _ (Erased {}) = pure Nothing
natBoundIn env tm = maybe (evalClosedNat <$> normaliseIn env tm) (pure . Just) (evalClosedNat tm)

public export
closedNatBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Integer)
closedNatBound = natBoundIn Env.empty

-- Keep the actual index until the caller chooses static or live evidence.
export
finIndex : {auto c : Ref Ctxt Defs} -> Term vs -> Core (Maybe (Term vs))
finIndex t = case unwindApp t of
  (Ref _ (TyCon _) tn, [n]) => pure (toMaybe (classifyTyConName !(toFullNames tn) == Just STFin) n)
  _ => pure Nothing

public export
extractFinBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Integer)
extractFinBound rawTy = normaliseHead rawTy >>= finIndex >>= maybe (pure Nothing) closedNatBound

||| Mint or retrieve the family for one source binder and its result.
public export
ensureClosHandle : ClosBinder -> Ty -> LowerM ClosHandle
ensureClosHandle arg retTy = do
  st <- get LSt
  let (h, tbl') = mintClosHandle arg retTy st.closTable
  put LSt ({ closTable := tbl' } st)
  ok h

||| Resolve a registered closure family handle by ID, refusing unregistered IDs.
public export
requireClosHandle : FC -> Nat -> LowerM ClosHandle
requireClosHandle fc cid = do
  st <- get LSt
  case lookupClosHandle cid st.closTable of
    Just h  => ok h
    Nothing => failE (refuse RefType fc ("unregistered closure family clos#" ++ show cid)
                        "register closure signatures before constructing or applying closures")

public export
lookupSumInfo : {0 world : CheckedWorld} -> Nat -> LowerM {world} (Maybe SumInfo)
lookupSumInfo sid = get LSt >>= \st => ok (lookupSumInfoReg sid st.sumReg)

public export
mkNS : {auto c : Ref Ctxt Defs} -> List String -> Core Namespace
mkNS segs = unsafeFoldNamespace . reverse <$> traverse intern segs

public export
isInterfaceTyCon : {0 world : CheckedWorld} -> {auto s : Ref Syn SyntaxInfo} -> {auto ls : Ref LSt (LowerState world)} -> Name -> Family -> Core Bool
isInterfaceTyCon nm fam = noted fam.isInterface (\b => { isInterface := Just b }) nm ((\syn => not (isNil (lookupName nm syn.ifaces))) <$> get Syn)

export
fcModuleIdent : FC -> Maybe ModuleIdent
fcModuleIdent (MkFC (PhysicalIdrSrc mi) _ _)        = Just mi
fcModuleIdent (MkVirtualFC (PhysicalIdrSrc mi) _ _) = Just mi
fcModuleIdent _                                     = Nothing

public export total
isUserSite : List ModuleIdent -> Bool -> FC -> Bool
isUserSite umods inUser fc = maybe inUser (\mi => elem mi umods) (fcModuleIdent fc)

public export total
isUserFC : List ModuleIdent -> FC -> Bool
isUserFC umods = isUserSite umods False

public export total
isUserSiteSet : SortedSet ModuleIdent -> Bool -> FC -> Bool
isUserSiteSet umods inUser fc = maybe inUser (\mi => SSet.contains mi umods) (fcModuleIdent fc)

public export total
isUserFCSet : SortedSet ModuleIdent -> FC -> Bool
isUserFCSet umods = isUserSiteSet umods False

isDecEqCoreNS : Name -> Bool
isDecEqCoreNS n = case nameNS n of [c, b, a] => a.text == "Decidable" && b.text == "Equality" && c.text == "Core"; _ => False

export total
isFromEqEscape : Name -> Bool
isFromEqEscape fullN = case nameNS fullN of [b, a] => a.text == "Decidable" && b.text == "Equality" && go fullN; _ => False
  where
    go : Name -> Bool
    go (NS _ n) = go n; go (Nested _ n) = go n
    go (UN (Basic i)) = i.text == "primitiveEq" || i.text == "primitiveNotEq"; go _ = False

export
sourceAt : {0 world : CheckedWorld} -> LowerState world -> FC -> GlobalDef -> CallOrigin
sourceAt st fc def =
  let user = isUserFCSet st.userModSet def.location
      userCall = isUserFCSet st.userModSet fc
      crash = if user then Nothing else if userCall then Just fc else st.activeFn.userCallFc
      diag  = if user then Nothing else if userCall then Just fc else maybe st.activeFn.diagCallFc Just st.activeFn.userCallFc
  in MkCallOrigin user crash diag

export
functionScope : Name -> GlobalDef -> CallOrigin -> ClosedTerm -> Nat -> FnScope
functionScope n def origin ty arity =
  let partialFn = case def.totality.isCovering of IsCovering => Nothing; _ => Just n
      (ns, sels) = walk [] arity ty
  in MkFnScope (Just n) origin.inUser (isDecEqCoreNS n) origin.crashFc origin.diagFc partialFn ns arity sels
  where
    walk : (ps : Scope) -> Nat -> Term ps -> (List Name, List (xs : Scope ** Term xs))
    walk ps k (Bind _ x (Pi _ rig _ dom) sc) =
      let (ns, sels) = walk (x :: ps) (minus k 1) sc
          sels' = case k of
            Z => sels
            S _ => if isErased rig then case getFn dom of
                     Ref _ (TyCon _) _ => if NatSet.isEmpty (freeIndicesSet 0 dom) then sels else (ps ** dom) :: sels
                     _ => sels
                   else sels
      in (x :: ns, sels')
    walk _ _ _ = ([], [])

public export total
pickCallFc : {0 world : CheckedWorld} -> LowerState world -> FC -> FC -> FC
pickCallFc st fc rfc = if rfc == EmptyFC || (isUserFCSet st.userModSet fc && not (isUserFCSet st.userModSet rfc)) then fc else rfc

||| Index the active path by exact name. Within a name each slot keeps
||| the longest chain, even when a nearer embedding has a shorter one.
public export total
enterSpecialization : (written : Maybe Nat) -> Name -> List (StaticArg, Operand) -> SpecStack ->
                      Either (Nat, (StaticArg, Nat), (StaticArg, Nat)) SpecStack
enterSpecialization written nm sArgs stack =
  case NameMap.lookup nm stack of
    Just active@(_ :: _) => do
      row <- slots 0 sArgs active
      Right (NameMap.insert nm (row :: active) stack)
    _ => Right (NameMap.insert nm [map initSlot sArgs] stack)
  where
    initSlot : (StaticArg, Operand) -> ArgGrowth
    initSlot (SAErased, _)    = FixedArg
    initSlot (SAUnbound, _)   = FixedArg
    initSlot (SARuntime _, _) = FixedArg
    initSlot (a, _, _, key)   = Chain a key 0

    choose : List KeyNode -> ArgGrowth -> List ArgGrowth -> ArgGrowth
    choose key best (p@(Chain _ old d) :: _) =
      let deeper = case best of FixedArg => True; Chain _ _ depth => d > depth
       in if deeper && growsKey written old key then p else best
    choose _ best _ = best

    slots : Nat -> List (StaticArg, Operand) -> List (List ArgGrowth) ->
            Either (Nat, (StaticArg, Nat), (StaticArg, Nat)) (List ArgGrowth)
    slots _ [] _ = Right []
    slots i ((a, _, _, key) :: args) rows = do
      item <- case a of
        SAErased => Right FixedArg
        SAUnbound => Right FixedArg
        SARuntime _ => Right FixedArg
        _ => case foldl (choose key) FixedArg rows of
          FixedArg => Right (Chain a key 0)
          Chain prev old (S (S _)) => Left (i, (prev, length old), (a, length key))
          Chain _ _ d => Right (Chain a key (S d))
      (item ::) <$> slots (S i) args (map (drop 1) rows)

public export
crashLoc : {0 world : CheckedWorld} -> LowerState world -> FC -> Loc
crashLoc st fc =
  if not (isUserFCSet st.userModSet fc) then fcToLoc (fromMaybe fc st.activeFn.userCallFc) else fcToLoc fc
