-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Pure semantic helpers for `Core.Normalise.Eval` and `Core.Normalise.Quote`,
||| aligned with W3.1a `Core.Meta.Store`, W3.3a unboxed `Ix`/`Lvl`, and W3.4a `VGlue`.
module Core.Normalise.Run

import Core.Case.CaseTree
import Core.Context
import Core.Env
import public Core.Evaluation
import Core.Meta.Store
import Core.Primitives
import Core.Value

import Array
import Data.Nat
import Data.Vect
import Libraries.Data.List.SizeOf
import Libraries.Data.WithDefault

%default total

public export
Stack : Scoped
Stack vars = List (FC, Closure vars)

public export %inline
envDepthInt : Env tm vars -> Int
envDepthInt = lengthInt

public export
mkClosure : {0 free, vars, ext : Scope} ->
            (o : Outer free ext) -> Evaluation ->
            LocalEnv free vars -> Env Term free ->
            Term (vars ++ ext) -> Closure free
mkClosure o opts EmptyL env tm = MkClosure o opts EmptyL env tm
mkClosure o opts locs env tm@(Local _ _ ix) = lookupOrClose ix.unIx locs
  where
    lookupOrClose : {0 vs : Scope} -> Int -> LocalEnv free vs -> Closure free
    lookupOrClose _ EmptyL = MkClosure o opts locs env tm
    lookupOrClose i (ConsL x rest) = if i <= 0 then x else lookupOrClose (i - 1) rest
mkClosure o opts locs env tm = MkClosure o opts locs env tm

public export
etaExpanded : FC -> Name -> Binder (Closure free) -> Env Term free -> NF free -> NF free
etaExpanded fc x b env v =
  NBind fc x b (Evaluating {x} Leaf defaultOpts env (ConsL {x} (MkNFClosure defaultOpts env v) EmptyL)
                 (App fc (Local fc Nothing (MkIx 1)) (Local fc Nothing (MkIx 0))) [])

public export
closePi : {0 free, vars, ext : Scope} ->
          (o : Outer free ext) -> Evaluation ->
          LocalEnv free vars -> Env Term free ->
          PiInfo (Term (vars ++ ext)) -> PiInfo (Closure free)
closePi _ _ _ _ Implicit = Implicit
closePi _ _ _ _ Explicit = Explicit
closePi _ _ _ _ AutoImplicit = AutoImplicit
closePi o opts locs env (DefImplicit t) = DefImplicit (mkClosure o opts locs env t)

public export
closeBinder : {0 free, vars, ext : Scope} ->
              (o : Outer free ext) -> Evaluation ->
              LocalEnv free vars -> Env Term free ->
              Binder (Term (vars ++ ext)) -> Binder (Closure free)
closeBinder o opts locs env (Lam fc c p ty) = Lam fc c (closePi o opts locs env p) (mkClosure o opts locs env ty)
closeBinder o opts locs env (Let fc c val ty) = Let fc c (mkClosure o opts locs env val) (mkClosure o opts locs env ty)
closeBinder o opts locs env (Pi fc c p ty) = Pi fc c (closePi o opts locs env p) (mkClosure o opts locs env ty)
closeBinder o opts locs env (PVar fc c p ty) = PVar fc c (closePi o opts locs env p) (mkClosure o opts locs env ty)
closeBinder o opts locs env (PLet fc c val ty) = PLet fc c (mkClosure o opts locs env val) (mkClosure o opts locs env ty)
closeBinder o opts locs env (PVTy fc c ty) = PVTy fc c (mkClosure o opts locs env ty)

public export %inline
outerIdx : Outer free ext -> Ix -> Ix
outerIdx Whole ix = ix
outerIdx Leaf ix = ix
outerIdx (Tail shift _) (MkIx i) = MkIx (shift.sizeInt + i)

public export %inline
outerLvl : (freeDepth : Int) -> Outer free ext -> Ix -> Lvl
outerLvl f Whole (MkIx i) = MkLvl (f - 1 - i)
outerLvl _ Leaf _ = MkLvl 0
outerLvl f (Tail shift _) (MkIx i) = MkLvl (f - 1 - (shift.sizeInt + i))

public export %inline
quoteOuterLocal : {0 bound, free, ext : Scope} ->
                  (bdepth : Int) -> FC -> Maybe Bool ->
                  (o : Outer free ext) -> (ix : Ix) -> Term (bound ++ free)
quoteOuterLocal bdepth fc r o ix =
  let MkIx outIx = outerIdx o ix
  in Local fc r (MkIx (bdepth + outIx))

public export %inline
quoteLevelLocal : {0 bound, free : Scope} ->
                  (totalDepth : Int) -> FC -> Maybe Bool -> Lvl -> Term (bound ++ free)
quoteLevelLocal totalDepth fc mrig lvl = Local fc mrig (lvlToIx totalDepth lvl)

public export %inline
freshLevelClosure : {0 free : Scope} -> FC -> (lvl : Int) -> Env Term free -> Closure free
freshLevelClosure fc lvl env = freshLvlClosure (UN Basic "_") fc env (MkLvl lvl)

public export
letHandling : Running -> LetHandling
letHandling RunsAllPrimitives = PutsIn
letHandling RunsSharedPrimitives = PutsIn
letHandling RunsSharingLets = Shares
letHandling InlinesForTotalityEveryHole = Shares
letHandling InlinesForTotalityRelevantHoles = Shares
letHandling ReducesOnlyEveryHole = Keeps
letHandling ReducesOnlyRelevantHoles = Keeps

public export
keepsApplied : Running -> Bool
keepsApplied InlinesForTotalityEveryHole = True
keepsApplied InlinesForTotalityRelevantHoles = True
keepsApplied _ = False

solvesEveryHole : Asked -> Bool
solvesEveryHole (AnUnknown _) = True
solvesEveryHole _ = False

solvesRelevantHole : Asked -> RigCount -> Bool
solvesRelevantHole (AnUnknown _) rigd = not (isErased rigd)
solvesRelevantHole _ _ = False

public export
runsDefinition : Running -> (alwaysReduces : Bool) -> Asked ->
                 RigCount -> List DefFlag -> Bool
runsDefinition RunsAllPrimitives _ _ _ _ = True
runsDefinition RunsSharedPrimitives _ _ _ _ = True
runsDefinition RunsSharingLets _ _ _ _ = True
runsDefinition InlinesForTotalityEveryHole always a _ flags = always || solvesEveryHole a || elem TCInline flags
runsDefinition InlinesForTotalityRelevantHoles always a rigd flags = always || solvesRelevantHole a rigd || elem TCInline flags
runsDefinition ReducesOnlyEveryHole always a _ _ = always || solvesEveryHole a
runsDefinition ReducesOnlyRelevantHoles always a rigd _ = always || solvesRelevantHole a rigd

public export
visibleIn : Defs -> GlobalDef -> Bool
visibleIn defs d = reducibleInAny (currentNS defs :: nestedNS defs) (fullname d) (collapseDefault (visibility d))

public export
argumentAt : (idx : Nat) -> (0 _ : IsVar nm idx vars) -> LocalEnv free vars -> Closure free
argumentAt Z First (ConsL x _) = x
argumentAt (S idx) (Later p) (ConsL _ loc) = argumentAt idx p loc

public export
withArgument : (idx : Nat) -> (0 _ : IsVar nm idx vars) -> Closure free -> LocalEnv free vars -> LocalEnv free vars
withArgument Z First x (ConsL _ loc) = ConsL x loc
withArgument (S idx) (Later p) x (ConsL y loc) = ConsL y (withArgument idx p x loc)

public export
appliedOf : Closure free -> Closure free
appliedOf (MkReadClosure applied _ _ _) = appliedOf applied
appliedOf cl = cl

public export
slotAsked : Closure free -> AskedOf
slotAsked (MkClosure _ opts _ _ _) = OfEvaluation opts
slotAsked (MkNFClosure {}) = OfTheRun
slotAsked (MkNatClosure {}) = OfTheRun
slotAsked (MkReadClosure applied _ _ _) = slotAsked applied
slotAsked (MkSharedClosure _ val) = slotAsked val
slotAsked (MkMarkedClosure _ val) = slotAsked val

public export
closureAsked : Closure free -> AskedOf
closureAsked (MkClosure _ opts _ _ _) = OfEvaluation opts
closureAsked (MkNFClosure opts _ _) = OfEvaluation opts
closureAsked (MkNatClosure {}) = OfTheRun
closureAsked (MkReadClosure _ opts _ _) = OfEvaluation opts
closureAsked (MkSharedClosure _ val) = closureAsked val
closureAsked (MkMarkedClosure _ val) = closureAsked val

public export
askedEvaluation : Evaluation -> AskedOf -> Evaluation
askedEvaluation ev OfTheRun = ev
askedEvaluation _ (OfEvaluation e) = e

public export
rebase : AskedOf -> Blocker -> Blocker
rebase (OfEvaluation e) (Waiting OfTheRun w) = Waiting (OfEvaluation e) w
rebase _ b = b

public export
readClosure : Evaluation -> Env Term free -> Closure free -> NF free -> Closure free
readClosure ev env cl v = MkReadClosure (appliedOf cl) (askedEvaluation ev (closureAsked cl)) env v

public export
isSettledNF : NF free -> Bool
isSettledNF (NDCon {}) = True
isSettledNF (NTCon {}) = True
isSettledNF (NPrimVal {}) = True
isSettledNF (NType {}) = True
isSettledNF (NDelay {}) = True
isSettledNF (NErased _ Placeholder) = True
isSettledNF (NErased _ Impossible) = True
isSettledNF (NApp _ (NRef BoundName _) _) = True
isSettledNF _ = False

public export
isSettledClosure : Closure free -> Bool
isSettledClosure (MkNFClosure _ _ nf) = isSettledNF nf
isSettledClosure (MkReadClosure _ _ _ nf) = isSettledNF nf
isSettledClosure (MkNatClosure _ _) = True
isSettledClosure _ = False

public export
readArgument : Evaluation -> Env Term free -> (idx : Nat) -> (0 _ : IsVar nm idx vars) ->
               (x : Closure free) -> NF free -> LocalEnv free vars -> LocalEnv free vars
readArgument ev env idx p x nf loc =
  if isSettledClosure x then loc
     else withArgument idx p (MkReadClosure (appliedOf x) (askedEvaluation ev (slotAsked x)) env nf) loc

public export
data ArgsTaken : (free, args : Scope) -> Type where
  AllGiven : LocalEnv free args -> (rest : Stack free) -> ArgsTaken free args
  ShortBy  : (more : Nat) -> ArgsTaken free args

public export
argsFromStack : (args : List Name) -> Stack free -> ArgsTaken free args
argsFromStack [] stk = AllGiven EmptyL stk
argsFromStack (_ :: ns) [] = ShortBy (length ns)
argsFromStack (_ :: ns) ((_, cl) :: stk) = case argsFromStack ns stk of
  ShortBy more => ShortBy more
  AllGiven locs rest => AllGiven (ConsL cl locs) rest

public export
respine : Stack free -> LocalEnv free args -> Stack free
respine ((fc, _) :: stk) (ConsL cl cls) = (fc, cl) :: respine stk cls
respine rest _ = rest

public export
data Split : Nat -> Scoped where
  SplitAt : Vect n (FC, Closure free) -> (rest : Stack free) -> Split n free
  ShortOf : (more : Nat) -> Split n free

public export
takeLocated : (n : Nat) -> Stack free -> Split n free
takeLocated Z stk = SplitAt [] stk
takeLocated (S k) [] = ShortOf k
takeLocated (S k) (arg :: stk) = case takeLocated k stk of
  SplitAt args rest => SplitAt (arg :: args) rest
  ShortOf more => ShortOf more

public export
concrete : NF free -> Bool
concrete (NDCon {}) = True
concrete (NTCon {}) = True
concrete (NPrimVal {}) = True
concrete (NBind {}) = True
concrete (NType {}) = True
concrete (NDelay {}) = True
concrete _ = False

public export
data Walked : (t : Scoped) -> (free, args : Scope) -> Type where
  AtLeaf    : {0 leafVars : Scope} -> LocalEnv free leafVars -> t leafVars -> Walked t free args
  StuckWith : Blocker -> LocalEnv free args -> Walked t free args

public export
outerWalked : (inner : Scope) -> Walked t free (inner ++ more) -> Walked t free more
outerWalked _ (AtLeaf locs leaf) = AtLeaf locs leaf
outerWalked inner (StuckWith b locs) = StuckWith b (dropInner inner locs)
  where
    dropInner : (ns : Scope) -> LocalEnv free (ns ++ more) -> LocalEnv free more
    dropInner [] l = l
    dropInner (_ :: ns) (ConsL _ l) = dropInner ns l
    dropInner (_ :: _) EmptyL impossible

export
triedOnResult : ScopeClosure free -> List (CaseAlt' t args) -> List (CaseAlt' t args)
triedOnResult (Applied _ _ sc _) alts = triedOnResult sc alts
triedOnResult (Sharing _ sc) alts = triedOnResult sc alts
triedOnResult (Evaluating _ _ _ _ sc _) alts =
  if isJust (shrink sc (Drop Refl)) then alts else takeWhile bindsNothing alts
  where
    bindsNothing : CaseAlt' t args -> Bool
    bindsNothing (ConCase _ _ names _) = null names
    bindsNothing (DelayCase {}) = False
    bindsNothing _ = True

public export
metaArgs : {0 free, vars, ext : Scope} -> (o : Outer free ext) -> Evaluation ->
           LocalEnv free vars -> Env Term free -> List (Term (Scope.addInner ext vars)) -> List (Closure free)
metaArgs o opts locs env args = case nearest (reach 0 args) locs of
  [] => map (MkClosure o opts locs env) args
  near => closeArgs (length near) (fromList near) args
  where
    reach : Int -> List (Term (Scope.addInner ext vars)) -> Int
    reach deepest [] = deepest
    reach deepest (Local _ _ i :: ts) = reach (max (i.unIx + 1) deepest) ts
    reach deepest (_ :: ts) = reach deepest ts

    nearest : {0 vs : Scope} -> Int -> LocalEnv free vs -> List (Closure free)
    nearest _ EmptyL = []
    nearest k (ConsL c cs) = if k <= 0 then [] else c :: nearest (k - 1) cs

    closeArgs : (n : Nat) -> Vector n (Closure free) -> List (Term (Scope.addInner ext vars)) -> List (Closure free)
    closeArgs _ _ [] = []
    closeArgs n near (t@(Local _ _ i) :: ts) =
      (case (if i.unIx >= 0 then checkIndex n (cast i.unIx) else Nothing) of
         Just j => index1 near j
         Nothing => MkClosure o opts locs env t) :: closeArgs n near ts
    closeArgs n near (t :: ts) = MkClosure o opts locs env t :: closeArgs n near ts

public export
tableOf : Evaluation -> TableKind
tableOf ev = case ev.running of
  RunsAllPrimitives => EveryPrimitive
  RunsSharedPrimitives => SharedOnly
  RunsSharingLets => EveryPrimitive
  _ => CoercionsOnly

public export
sameTable : TableKind -> TableKind -> Bool
sameTable CoercionsOnly CoercionsOnly = True
sameTable SharedOnly SharedOnly = True
sameTable EveryPrimitive EveryPrimitive = True
sameTable _ _ = False

public export
primitiveTable : Evaluation -> {0 arity : Nat} -> PrimFn arity -> {0 free : Scope} -> Vect arity (NF free) -> Maybe (NF free)
primitiveTable ev op = case tableOf ev of
  CoercionsOnly => coercionOp op
  SharedOnly => sharedOp op
  EveryPrimitive => getOp op

public export
asserts : GlobalDef -> Bool
asserts d =
  let n = fullname d
  in n == NS builtinNS (knownUN Kassert_total) || n == NS builtinNS (knownUN Kassert_smaller)

public export
unfolds : Defs -> Evaluation -> GlobalDef -> Bool
unfolds defs opts res = case opts.unfolding of
  Unrestricted => True
  ByVisibility => visibleIn defs res
  KeepsAssertions => visibleIn defs res && not (asserts res)
  TotalDefinitions => case res.definition of
    Builtin BelieveMe => False
    Builtin Crash => False
    Builtin _ => not res.isEscapeHatch && case res.totality.isCovering of IsCovering => True; _ => False
    _ => isTrustedTotal res && not (asserts res)

public export
metaUnfolds : Evaluation -> LookupScope -> MetaEntry nf -> Bool
metaUnfolds opts scope entry =
  let scopeOk = case scope of { ReturnsEvery => True; ReturnsReducing => entry.transparent }
  in scopeOk && runsDefinition opts.running entry.transparent (AnUnknown 0) entry.rig []

public export
natValueOn : FC -> NaturalMaker -> Integer -> Stack free -> NF free
natValueOn fc m i stk =
  if i >= 1 then NDCon fc m.succ 1 1 ((fc, MkNatClosure m i) :: stk)
            else NDCon fc m.zero 0 0 stk

public export
natValue : FC -> NaturalMaker -> Integer -> NF free
natValue fc m i = natValueOn fc m i []

public export
fieldOf : Evaluation -> Env Term free -> Closure free -> Closure free
fieldOf opts env (MkNatClosure m i) = MkNFClosure opts env (natValue EmptyFC m (i - 1))
fieldOf _ _ cl = cl

public export
caseBound : Evaluation -> Env Term free -> Stack free -> (args : Scope) -> LocalEnv free more ->
            Maybe (LocalEnv free (Scope.addInner more args))
caseBound _ _ [] [] loc = Just loc
caseBound _ _ [] (_ :: _) _ = Nothing
caseBound _ _ (_ :: _) [] _ = Nothing
caseBound ev env ((_, arg) :: args) (_ :: ns) loc =
  ConsL (fieldOf ev env arg) <$> caseBound ev env args ns loc

public export
data OuterLetRes : Scope -> Type where
  NoOuterLet : OuterLetRes free
  IsOuterLet : {0 tail : Scope} -> (o : Outer free tail) -> (val : Term tail) -> OuterLetRes free

public export
outerLetTail : Running -> Maybe Bool -> Ix -> Env Term free -> OuterLetRes free
outerLetTail r mrig ix env =
  if runsAll r && fromMaybe True mrig
     then case getBinderTailAt ix env of
            Just (MkBinderTail same shift (Let _ _ val _) _) => IsOuterLet (Tail shift same) val
            _ => NoOuterLet
     else NoOuterLet

public export
toHolesOnly : Closure vs -> Closure vs
toHolesOnly (MkClosure o opts locs env tm) = MkClosure o ({ running $= delayedRunning } opts) locs env tm
toHolesOnly c = c

sharingLets : Evaluation -> Evaluation
sharingLets opts = case opts.running of
  RunsAllPrimitives => { running := RunsSharingLets } opts
  _ => opts

mutual
  localEnvShareLets : LocalEnv vs ws -> LocalEnv vs ws
  localEnvShareLets EmptyL = EmptyL
  localEnvShareLets (ConsL c cs) = ConsL (toSharedLets c) (localEnvShareLets cs)

  stackShareLets : List (FC, Closure vs) -> List (FC, Closure vs)
  stackShareLets [] = []
  stackShareLets ((fc, c) :: cs) = (fc, toSharedLets c) :: stackShareLets cs

  piShareLets : PiInfo (Closure vs) -> PiInfo (Closure vs)
  piShareLets (DefImplicit c) = DefImplicit (toSharedLets c)
  piShareLets p = p

  binderShareLets : Binder (Closure vs) -> Binder (Closure vs)
  binderShareLets (Lam fc c p ty) = Lam fc c (piShareLets p) (toSharedLets ty)
  binderShareLets (Let fc c val ty) = Let fc c (toSharedLets val) (toSharedLets ty)
  binderShareLets (Pi fc c p ty) = Pi fc c (piShareLets p) (toSharedLets ty)
  binderShareLets (PVar fc c p ty) = PVar fc c (piShareLets p) (toSharedLets ty)
  binderShareLets (PLet fc c val ty) = PLet fc c (toSharedLets val) (toSharedLets ty)
  binderShareLets (PVTy fc c ty) = PVTy fc c (toSharedLets ty)

  headShareLets : NHead vs -> NHead vs
  headShareLets (NMeta n i args) = NMeta n i (map toSharedLets args)
  headShareLets hd = hd

  unfoldHeadShareLets : UnfoldHead vs -> UnfoldHead vs
  unfoldHeadShareLets (UHSolved n mid margs) = UHSolved n mid (map toSharedLets margs)
  unfoldHeadShareLets hd = hd

  scopeShareLets : ScopeClosure vs -> ScopeClosure vs
  scopeShareLets (Evaluating o opts env locs sc stk) =
    Evaluating o (sharingLets opts) env (localEnvShareLets locs) sc (stackShareLets stk)
  scopeShareLets (Applied opts env sc stk) =
    Applied (sharingLets opts) env (scopeShareLets sc) (stackShareLets stk)
  scopeShareLets (Sharing val sc) =
    Sharing (toSharedLets val) (scopeShareLets sc)

  export
  toSharedLets : Closure vs -> Closure vs
  toSharedLets (MkClosure o opts locs env tm) = MkClosure o (sharingLets opts) (localEnvShareLets locs) env tm
  toSharedLets (MkNFClosure opts env nf) = MkNFClosure (sharingLets opts) env (partsShareLets nf)
  toSharedLets (MkNatClosure m i) = MkNatClosure m i
  toSharedLets (MkReadClosure applied opts env nf) = MkReadClosure (toSharedLets applied) (sharingLets opts) env (partsShareLets nf)
  toSharedLets (MkSharedClosure var val) = MkSharedClosure var (toSharedLets val)
  toSharedLets (MkMarkedClosure mark val) = MkMarkedClosure mark (toSharedLets val)

  export
  partsShareLets : NF vs -> NF vs
  partsShareLets (NBind fc x b sc) = NBind fc x (binderShareLets b) (scopeShareLets sc)
  partsShareLets (NApp fc f args) = NApp fc (headShareLets f) (stackShareLets args)
  partsShareLets (VGlue fc hd args cell) = VGlue fc (unfoldHeadShareLets hd) (stackShareLets args) cell
  partsShareLets (NDCon fc n t ar args) = NDCon fc n t ar (stackShareLets args)
  partsShareLets (NTCon fc n ar args) = NTCon fc n ar (stackShareLets args)
  partsShareLets (NAs fc s a p) = NAs fc s (partsShareLets a) (partsShareLets p)
  partsShareLets (NDelayed fc r v) = NDelayed fc r (partsShareLets v)
  partsShareLets (NDelay fc r ty tm) = NDelay fc r (toSharedLets ty) (toSharedLets tm)
  partsShareLets (NForce fc r tm args) = NForce fc r (partsShareLets tm) (stackShareLets args)
  partsShareLets (NErased fc (Dotted t)) = NErased fc (Dotted (partsShareLets t))
  partsShareLets v = v

------------------------------------------------------------------------------
-- Closed naturals, held by their counts
------------------------------------------------------------------------------

public export
makerNamed : List NaturalMaker -> Name -> Maybe NaturalMaker
makerNamed [] _ = Nothing
makerNamed (m :: ms) n = if m.maker == n then Just m else makerNamed ms n

public export
presentNatural : List NaturalMaker -> Term vars -> Term vars
presentNatural makers t@(App fc (Ref rfc Func n) (PrimVal pfc (BI i))) = case makerNamed makers n of
  Just m => if i >= 1
               then App fc (Ref rfc (DataCon succTag 1) m.succ)
                        (if i - 1 >= 1 then App fc (Ref rfc Func n) (PrimVal pfc (BI (i - 1)))
                                       else Ref rfc (DataCon zeroTag 0) m.zero)
               else t
  Nothing => t
presentNatural _ t = t

public export
literalCount : List NaturalMaker -> Term vars -> Maybe Integer
literalCount makers (App _ (Ref _ Func n) (PrimVal _ (BI i))) = const (max 0 i) <$> makerNamed makers n
literalCount _ _ = Nothing

public export
writtenCount : NaturalMaker -> Term vars -> Maybe Integer
writtenCount m (Ref _ (DataCon _ _) n) = if n == m.zero then Just 0 else Nothing
writtenCount m (App _ (Ref _ (DataCon _ _) n) a) = if n == m.succ then (+ 1) <$> writtenCount m a else Nothing
writtenCount m t = literalCount [m] t

public export
literalIn : Stack free -> Maybe (Name, Integer)
literalIn [(_, MkNatClosure m i)] = Just (m.maker, i)
literalIn _ = Nothing

public export
record Counted where
  constructor MkCounted
  made : Maybe NaturalMaker
  count : Integer

public export
countedOf : NF free -> Maybe Counted
countedOf (NDCon _ _ 0 0 []) = Just (MkCounted Nothing 0)
countedOf (NDCon _ _ 1 1 [(_, MkNatClosure m i)]) = Just (MkCounted (Just m) i)
countedOf (NDCon _ _ 1 1 [(_, MkNFClosure _ _ v)]) = (\c => { count $= (+ 1) } c) <$> countedOf v
countedOf (NDCon _ _ 1 1 [(_, MkReadClosure _ _ _ v)]) = (\c => { count $= (+ 1) } c) <$> countedOf v
countedOf _ = Nothing

boolValue : FC -> ValueConstructors ValuedTruth -> Bool -> NF free
boolValue fc (TruthOf false true) False = NDCon fc false 0 0 []
boolValue fc (TruthOf false true) True = NDCon fc true 1 0 []

orderingValue : FC -> ValueConstructors ValuedOrdering -> Ordering -> NF free
orderingValue fc (OrderingOf lt eq gt) LT = NDCon fc lt 0 0 []
orderingValue fc (OrderingOf lt eq gt) EQ = NDCon fc eq 1 0 []
orderingValue fc (OrderingOf lt eq gt) GT = NDCon fc gt 2 0 []

madeFrom : FC -> ValueConstructors ValuedNatural -> Counted -> Counted -> Integer -> Maybe (NF free)
madeFrom fc (NaturalOf zero succ) a b r =
  if r >= 1 then (\m => natValue fc m r) <$> (a.made <|> b.made) else Just (NDCon fc zero 0 0 [])

dividing : (Integer -> Integer -> Integer) -> FC -> ValueConstructors ValuedNatural -> Counted -> Counted -> Maybe (NF free)
dividing f fc c a b = if b.count >= 1 then madeFrom fc c a b (f a.count b.count) else Nothing

public export
data OperandValue : OperandKind -> Type where
  AnInteger : Integer -> OperandValue IntegerOperand
  ANatural  : Counted -> OperandValue NaturalOperand

public export
operandValue : (k : OperandKind) -> NF free -> Maybe (OperandValue k)
operandValue IntegerOperand (NPrimVal _ (BI i)) = Just (AnInteger i)
operandValue IntegerOperand _ = Nothing
operandValue NaturalOperand v = ANatural <$> countedOf v

public export
naturalResult : FC -> Name -> (op : NaturalOperation) -> ValueConstructors (operationValued op) ->
                Vect (operands op) (OperandValue (operandKind op)) -> Maybe (NF free)
naturalResult fc n OfInteger (NaturalOf zero succ) [AnInteger i] = Just (natValue fc (MkNaturalMaker n zero succ) i)
naturalResult fc _ ToInteger _ [ANatural a] = Just (NPrimVal fc (BI a.count))
naturalResult fc _ Plus c [ANatural a, ANatural b] = madeFrom fc c a b (a.count + b.count)
naturalResult fc _ Mult c [ANatural a, ANatural b] = madeFrom fc c a b (a.count * b.count)
naturalResult fc _ Minus c [ANatural a, ANatural b] = madeFrom fc c a b (a.count - b.count)
naturalResult fc _ Power c [ANatural a, ANatural b] =
  madeFrom fc c a b (natToInteger (power (integerToNat a.count) (integerToNat b.count)))
naturalResult fc _ Equal c [ANatural a, ANatural b] = Just (boolValue fc c (a.count == b.count))
naturalResult fc _ Compare c [ANatural a, ANatural b] = Just (orderingValue fc c (compare a.count b.count))
naturalResult fc _ AtMost c [ANatural a, ANatural b] = Just (boolValue fc c (a.count <= b.count))
naturalResult fc _ AtLeast c [ANatural a, ANatural b] = Just (boolValue fc c (a.count >= b.count))
naturalResult fc _ Below c [ANatural a, ANatural b] = Just (boolValue fc c (a.count < b.count))
naturalResult fc _ Above c [ANatural a, ANatural b] = Just (boolValue fc c (a.count > b.count))
naturalResult fc _ Quotient c [ANatural a, ANatural b] = dividing div fc c a b
naturalResult fc _ Remainder c [ANatural a, ANatural b] = dividing mod fc c a b

public export
naturalOf : List DefFlag -> Maybe Operating
naturalOf [] = Nothing
naturalOf (NaturalPrimitive o :: _) = Just o
naturalOf (_ :: fs) = naturalOf fs

public export
literalMaker : Name -> Maybe Operating -> Maybe NaturalMaker
literalMaker n (Just (OfInteger ** NaturalOf zero succ)) = Just (MkNaturalMaker n zero succ)
literalMaker _ _ = Nothing

public export
literalConstant : Stack free -> Maybe Integer
literalConstant [(_, MkClosure _ _ _ _ (PrimVal _ (BI i)))] = Just i
literalConstant [(_, MkNFClosure _ _ (NPrimVal _ (BI i)))] = Just i
literalConstant [(_, MkReadClosure _ _ _ (NPrimVal _ (BI i)))] = Just i
literalConstant _ = Nothing

public export
literalMade : Asked -> List DefFlag -> Def -> Maybe (NaturalMaker, Integer)
literalMade (ALiteral n i) flags (PMDef _ _ _) =
  if i >= 1 then (\m => (m, i)) <$> literalMaker n (naturalOf flags) else Nothing
literalMade _ _ _ = Nothing

public export
operandsOf : (op : NaturalOperation) -> Stack free -> Maybe (Vect (operands op) (FC, Closure free), Stack free)
operandsOf op stk = case takeLocated (operands op) stk of
  SplitAt ops rest => if length rest == minus (applied op) (operands op) then Just (ops, rest) else Nothing
  ShortOf _ => Nothing

------------------------------------------------------------------------------
-- Where a run stops, and why
------------------------------------------------------------------------------

public export
askedTop : Name -> Stack free -> Asked
askedTop n stk = maybe (AName n) (ALiteral n) (literalConstant stk)

public export
askedName : Asked -> Name
askedName (AName n) = n
askedName (ALiteral n _) = n
askedName (AnUnknown i) = Resolved i

public export
stuckTop : FC -> Name -> Blocker -> Stack free -> NF free
stuckTop fc n b spine = NApp fc (NRef (StuckOn b) n) spine

public export
demoteGlueHead : NF free -> NF free
demoteGlueHead (VGlue fc (UHTopVar n) sp _) =
  stuckTop fc n (Waiting OfTheRun (OnRef (askedTop n sp))) sp
demoteGlueHead (VGlue fc (UHSolved n mid margs) sp _) =
  NApp fc (NMeta n mid margs) sp
demoteGlueHead v = v

public export
data Decided : Type where
  Withheld : Blocker -> Decided
  Literal  : NaturalMaker -> Integer -> Decided
  Walks    : (alwaysRed : Bool) -> List DefFlag -> (args : Scope) -> Body args -> Decided
  Computes : {arity : Nat} -> PrimFn arity -> Decided

public export
waits : Asked -> Decided
waits a = Withheld (Waiting OfTheRun (OnRef a))

public export
defDecision : Evaluation -> Asked -> GlobalDef -> Decided
defDecision ev a res = case definition res of
  PMDef info args body =>
    let always = alwaysReduce info
    in if runsDefinition ev.running always a (multiplicity res) (flags res)
          then Walks always (flags res) args body
          else waits a
  Builtin op => Computes op
  DCon {} => Withheld Rigid
  TCon {} => Withheld Rigid
  ExternDef {} => Withheld Rigid
  ForeignDef {} => Withheld Rigid
  UniverseLevel {} => Withheld Rigid
  _ => waits a

public export
localBlocker : Maybe Bool -> Lvl -> Env Term free -> Blocker
localBlocker (Just False) _ _ = Rigid
localBlocker _ (MkLvl l) env = checkLet (lengthInt env - 1 - l) env
  where
    checkLet : {0 vs : Scope} -> Int -> Env Term vs -> Blocker
    checkLet _ [] = Rigid
    checkLet i (Let {} :: rest) = if i <= 0 then Waiting OfTheRun OnLocalLet else checkLet (i - 1) rest
    checkLet i (_ :: rest) = if i <= 0 then Rigid else checkLet (i - 1) rest

public export
blockerOf : Env Term free -> NF free -> Blocker
blockerOf _ (NApp _ (NRef (StuckOn (Waiting a w)) _) _) = Waiting a w
blockerOf _ (NApp _ (NMeta _ i _) _) = Waiting OfTheRun (OnRef (AnUnknown i))
blockerOf _ (VGlue _ (UHTopVar n) sp _) = Waiting OfTheRun (OnRef (askedTop n sp))
blockerOf _ (VGlue _ (UHSolved _ i _) _ _) = Waiting OfTheRun (OnRef (AnUnknown i))
blockerOf env (NApp _ (NLocal mrig lvl _) _) = localBlocker mrig lvl env
blockerOf env (NForce _ _ v _) = blockerOf env v
blockerOf _ (NAs {}) = Waiting OfTheRun OnAsPattern
blockerOf _ _ = Rigid

public export
operationBlocker : Evaluation -> Env Term free -> Asked -> Vect n (NF free) -> Blocker
operationBlocker ev _ _ [] = Waiting OfTheRun (OnPrimitives (tableOf ev))
operationBlocker ev env a (v :: vs) = case blockerOf env v of
  Waiting _ (OnPrimitives _) => operationBlocker ev env a vs
  Waiting _ _ => Waiting OfTheRun (OnRef a)
  _ => operationBlocker ev env a vs

public export
readOperands : Evaluation -> Env Term free -> Vect n (FC, Closure free) -> Vect n (NF free) -> Stack free
readOperands _ _ [] [] = []
readOperands ev env ((fc, cl) :: ops) (v :: vs) =
  (fc, readClosure ev env cl v) :: readOperands ev env ops vs
