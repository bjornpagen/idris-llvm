-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Case.CaseTree

import Core.Name.Naturals
import Core.TT

import Data.DPair
import Data.List
import Data.String
import Decidable.Equality

import Libraries.Data.NameMap
import Libraries.Data.List.SizeOf
import Libraries.Data.List.Thin

%default total

-- A case tree's terms (each case's scrutinee type and each leaf's
-- right-hand side) are held as the definition holds them: `CaseTree` is a
-- tree of live terms, as the current module's definitions are; a stored
-- definition's tree holds the roots of its arena (`Core.TT.Stored`). The
-- tree's shape, its scopes and its proofs are the same for both.
mutual
  ||| Case trees in A-normal forms
  ||| i.e. we may only dispatch on variables, not expressions
  public export
  data CaseTree' : Scoped -> Scoped where
       ||| case x return scTy of { p1 => e1 ; ... }
       ||| `scTy` is the type of `x` as the tree knows it here, a term of
       ||| the tree's variables at this node, each by its local: given their
       ||| values, it is the scrutinee's type.
       Case : {name : _} ->
              (idx : Nat) ->
              (0 p : IsVar name idx vars) ->
              (scTy : t vars) -> List (CaseAlt' t vars) ->
              CaseTree' t vars
       ||| RHS: no need for further inspection
       ||| The Int is a clause id that allows us to see which of the
       ||| initial clauses are reached in the tree
       STerm : Int -> t vars -> CaseTree' t vars
       ||| A case no clause covers: the match leaves it out, and reaching
       ||| it is a missing case.
       Unmatched : CaseTree' t vars
       ||| Absurd context
       Impossible : CaseTree' t vars

  ||| Case alternatives. Unlike arbitrary patterns, they can be at most
  ||| one constructor deep.
  public export
  data CaseAlt' : Scoped -> Scoped where
       ||| Constructor for a data type; bind the arguments and subterms.
       ConCase : Name -> (tag : Int) -> (args : List Name) ->
                 CaseTree' t (Scope.addInner vars args) -> CaseAlt' t vars
       ||| Lazy match for the Delay type use for codata types
       DelayCase : (ty : Name) -> (arg : Name) ->
                   CaseTree' t (Scope.addInner vars [ty, arg]) -> CaseAlt' t vars
       ||| Match against a literal
       ConstCase : Constant -> CaseTree' t vars -> CaseAlt' t vars
       ||| Catch-all case
       DefaultCase : CaseTree' t vars -> CaseAlt' t vars

||| A case tree of live terms.
public export
CaseTree : Scoped
CaseTree = CaseTree' Term

||| An alternative of a case tree of live terms.
public export
CaseAlt : Scoped
CaseAlt = CaseAlt' Term

||| Whether an arrow pattern matches a function type: it says nothing of the
||| argument's quantity or of who writes it, so it stands for the arrow of an
||| explicit, unrestricted argument, and leaves any other undecided.
public export
plainArrow : RigCount -> PiInfo ty -> Bool
plainArrow r Explicit = r == top
plainArrow _ _ = False

-- The term's index already includes the names bound by its alternatives.
-- Traverse the alternatives separately so every call is on a subtree.
mutual
  export
  traverseTerms : Applicative f => (con : Name -> f Name) -> (term : forall vs . t vs -> f (u vs)) ->
                  CaseTree' t vars -> f (CaseTree' u vars)
  traverseTerms con term (Case {name} idx p scTy alts)
      = Case {name} idx p <$> term scTy <*> traverseAlts con term alts
  traverseTerms con term (STerm i x) = STerm i <$> term x
  traverseTerms con term Unmatched = pure Unmatched
  traverseTerms con term Impossible = pure Impossible

  traverseAlts : Applicative f => (Name -> f Name) -> (forall vs . t vs -> f (u vs)) ->
                 List (CaseAlt' t vars) -> f (List (CaseAlt' u vars))
  traverseAlts con term [] = pure []
  traverseAlts con term (alt :: alts)
      = (::) <$> traverseAlt con term alt <*> traverseAlts con term alts

  traverseAlt : Applicative f => (Name -> f Name) -> (forall vs . t vs -> f (u vs)) ->
                CaseAlt' t vars -> f (CaseAlt' u vars)
  traverseAlt con term (ConCase n tag args sc)
      = (\sc', n' => ConCase n' tag args sc') <$> traverseTerms con term sc <*> con n
  traverseAlt con term (DelayCase ty arg sc) = DelayCase ty arg <$> traverseTerms con term sc
  traverseAlt con term (ConstCase c sc) = ConstCase c <$> traverseTerms con term sc
  traverseAlt con term (DefaultCase sc) = DefaultCase <$> traverseTerms con term sc

-- A case tree's leaves, each its clause's number and its term, folded in order.
mutual
  foldLeaves : (forall vs . acc -> Int -> t vs -> acc) -> acc -> CaseTree' t vars -> acc
  foldLeaves f acc (Case _ _ _ alts) = foldAlts f acc alts
  foldLeaves f acc (STerm i tm) = f acc i tm
  foldLeaves f acc Unmatched = acc
  foldLeaves f acc Impossible = acc

  foldAlts : (forall vs . acc -> Int -> t vs -> acc) -> acc -> List (CaseAlt' t vars) -> acc
  foldAlts f acc [] = acc
  foldAlts f acc (alt :: alts) = foldAlts f (foldAlt f acc alt) alts

  foldAlt : (forall vs . acc -> Int -> t vs -> acc) -> acc -> CaseAlt' t vars -> acc
  foldAlt f acc (ConCase _ _ _ sc) = foldLeaves f acc sc
  foldAlt f acc (DelayCase _ _ sc) = foldLeaves f acc sc
  foldAlt f acc (ConstCase _ sc) = foldLeaves f acc sc
  foldAlt f acc (DefaultCase sc) = foldLeaves f acc sc

||| The clauses a tree can select, once for each leaf.
export
clausesIn : CaseTree' t vars -> List Int
clausesIn = foldLeaves (\is, i, _ => i :: is) []

export
isDefault : CaseAlt' t vars -> Bool
isDefault (DefaultCase _) = True
isDefault _ = False

-- A clause's argument as the case builder read it.
public export
data Pat : Type where
     PAs : FC -> Name -> Pat -> Pat
     PCon : FC -> Name -> (tag : Int) -> (arity : Nat) ->
            List Pat -> Pat
     PTyCon : FC -> Name -> (arity : Nat) -> List Pat -> Pat
     PConst : FC -> (c : Constant) -> Pat
     PArrow : FC -> (x : Name) -> Pat -> Pat -> Pat
     PDelay : FC -> Delaying -> Pat -> Pat -> Pat
     PLoc : FC -> Name -> Pat
     PUnmatchable : FC -> ClosedTerm -> Pat
     ||| A closed natural of at least one, held by its count: its maker's
     ||| successor `count` times over its zero, so a pattern holds the
     ||| count's digits, never its value; read a successor at a time only
     ||| where a clause's constructor asks (`predecessorPat`).
     PCount : FC -> NaturalMaker -> (count : Integer) -> Pat

||| A closed natural held as its count i >= 1, read back as a term: the
||| function that made it applied to the count, which evaluates back to it.
||| The term's size is the count's digits.
public export
natTerm : FC -> Name -> Integer -> Term vars
natTerm fc n i = App fc (Ref fc Func n) (PrimVal fc (BI i))

||| The pattern under the outermost successor of a count pattern of
||| `count` (its maker's `succ`, at `succTag`): the count one less, or the
||| maker's zero for a count of one. A count pattern is read a constructor
||| at a time through this alone.
public export
predecessorPat : FC -> NaturalMaker -> (count : Integer) -> Pat
predecessorPat fc m i = if i - 1 >= 1 then PCount fc m (i - 1) else PCon fc m.zero zeroTag 0 []

-- A case tree shown with each term it holds shown by `sh`, in the scope
-- the term is in.
showCT : ({vs : Scope} -> t vs -> String) ->
         {vars : _} -> (indent : String) -> CaseTree' t vars -> String
showCA : ({vs : Scope} -> t vs -> String) ->
         {vars : _} -> (indent : String) -> CaseAlt' t vars  -> String
showCAs : ({vs : Scope} -> t vs -> String) ->
          {vars : _} -> (indent : String) -> List (CaseAlt' t vars) -> List String

showCT sh indent (Case {name} idx prf ty alts)
  = "case " ++ show name ++ "[" ++ show idx ++ "] : " ++ sh ty ++ " of"
  ++ "\n" ++ indent ++ " { "
  ++ showSep ("\n" ++ indent ++ " | ") (showCAs sh ("  " ++ indent) alts)
  ++ "\n" ++ indent ++ " }"
showCT sh indent (STerm i tm) = "[" ++ show i ++ "] " ++ sh tm
showCT sh indent Unmatched = "Unmatched"
showCT sh indent Impossible = "Impossible"

showCA sh indent (ConCase n tag args sc)
        = showSep " " (map show (n :: args)) ++ " => " ++
          showCT sh indent sc
showCA sh indent (DelayCase _ arg sc)
        = "Delay " ++ show arg ++ " => " ++ showCT sh indent sc
showCA sh indent (ConstCase c sc)
        = "Constant " ++ show c ++ " => " ++ showCT sh indent sc
showCA sh indent (DefaultCase sc)
        = "_ => " ++ showCT sh indent sc

showCAs sh indent [] = []
showCAs sh indent (alt :: alts) = showCA sh indent alt :: showCAs sh indent alts

||| A case tree shown with each term it holds shown by `sh`.
export
showTree : ({vs : Scope} -> t vs -> String) ->
           {vars : _} -> CaseTree' t vars -> String
showTree sh = showCT sh ""

export
{vars : _} -> Show (CaseTree vars) where
  show = showCT showTerm ""

-- The alternatives are walked by a function of their own. A constructor's
-- subtree is reached through the associativity of its scope, a rewrite the
-- totality checker does not follow, so the walk is covering.
mutual
  covering
  insertCaseNames : SizeOf outer ->
                    SizeOf ns ->
                    CaseTree (outer ++ inner) ->
                    CaseTree (outer ++ (ns ++ inner))
  insertCaseNames outer ns (Case idx prf scTy alts)
      = let MkNVar prf' = insertNVarNames outer ns (MkNVar prf) in
            Case _ prf' (insertNames outer ns scTy)
                (insertCaseAltsNames outer ns alts)
  insertCaseNames outer ns (STerm i x) = STerm i (insertNames outer ns x)
  insertCaseNames _ _ Unmatched = Unmatched
  insertCaseNames _ _ Impossible = Impossible

  covering
  insertCaseAltsNames : SizeOf outer ->
                        SizeOf ns ->
                        List (CaseAlt (outer ++ inner)) ->
                        List (CaseAlt (outer ++ (ns ++ inner)))
  insertCaseAltsNames outer ns [] = []
  insertCaseAltsNames outer ns (alt :: alts)
      = insertCaseAltNames outer ns alt :: insertCaseAltsNames outer ns alts

  covering
  insertCaseAltNames : SizeOf outer ->
                       SizeOf ns ->
                       CaseAlt (outer ++ inner) ->
                       CaseAlt (outer ++ (ns ++ inner))
  insertCaseAltNames p q (ConCase x tag args ct)
      = ConCase x tag args
           (rewrite appendAssociative args outer (ns ++ inner) in
                    insertCaseNames (mkSizeOf args + p) q {inner}
                        (rewrite sym (appendAssociative args outer inner) in
                                 ct))
  insertCaseAltNames outer ns (DelayCase tyn valn ct)
      = DelayCase tyn valn
                  (insertCaseNames (suc (suc outer)) ns ct)
  insertCaseAltNames outer ns (ConstCase x ct)
      = ConstCase x (insertCaseNames outer ns ct)
  insertCaseAltNames outer ns (DefaultCase ct)
      = DefaultCase (insertCaseNames outer ns ct)

export covering
Weaken CaseTree where
  weakenNs ns t = insertCaseNames zero ns t

mutual
  addTreeRefs : (aTotal : Name) -> NameMap RefUse -> CaseTree vars -> NameMap RefUse
  addTreeRefs at ns (Case _ _ scTy alts) = addAltsRefs at (addRefs PatternOnly at ns scTy) alts
  addTreeRefs at ns (STerm _ tm) = addRefs LeafUse at ns tm
  addTreeRefs _ ns Unmatched = ns
  addTreeRefs _ ns Impossible = ns

  addAltsRefs : (aTotal : Name) -> NameMap RefUse -> List (CaseAlt vars) -> NameMap RefUse
  addAltsRefs _ ns [] = ns
  addAltsRefs at ns (alt :: alts) = addAltsRefs at (addAltRefs at ns alt) alts

  addAltRefs : (aTotal : Name) -> NameMap RefUse -> CaseAlt vars -> NameMap RefUse
  addAltRefs at ns (ConCase cn _ _ sc) = addTreeRefs at (insertWith mergeUse cn PatternOnly ns) sc
  addAltRefs at ns (DelayCase _ _ sc) = addTreeRefs at ns sc
  addAltRefs at ns (ConstCase _ sc) = addTreeRefs at ns sc
  addAltRefs at ns (DefaultCase sc) = addTreeRefs at ns sc

export
addRefs : (aTotal : Name) -> NameMap RefUse -> CaseTree vars -> NameMap RefUse
addRefs = addTreeRefs

export
getMetas : CaseTree vars -> NameMap RefUse
getMetas = foldLeaves (\ns, _, tm => foldMetas (\n, _, acc => insert n LeafUse acc) ns tm) empty

-- The patterns a pattern holds are walked by a function of their own, so
-- that every recursive call is on a part of its argument. An arrow's codomain
-- says nothing of its argument: a name in it is no binder's, whatever it is.
mutual
  export
  mkTerm : (0 vars : Scope) -> Pat -> Term vars
  mkTerm vars (PAs fc x y) = mkTerm vars y
  mkTerm vars (PCon fc x tag arity xs)
      = apply fc (Ref fc (DataCon tag arity) x) (mkTerms vars xs)
  -- A type with a syntax of its own is a constructor only here.
  mkTerm vars (PTyCon fc x Z [])
      = case knownRoot x of
             Just KType => TType fc (MN (known Ktop) 0)
             _ => maybe (Ref fc (TyCon Z) x) (PrimVal fc . PrT) (isConstantType x)
  mkTerm vars (PTyCon fc x arity xs)
      = apply fc (Ref fc (TyCon arity) x) (mkTerms vars xs)
  mkTerm vars (PConst fc c) = PrimVal fc c
  mkTerm vars (PArrow fc x s t)
      = Bind fc x (Pi fc top Explicit (mkTerm vars s)) (weaken (mkTerm vars t))
  mkTerm vars (PDelay fc r ty p)
      = TDelay fc r (mkTerm vars ty) (mkTerm vars p)
  mkTerm vars (PLoc fc n) = Ref fc Bound n
  mkTerm vars (PUnmatchable fc tm) = embed tm
  mkTerm vars (PCount fc m i) = natTerm fc m.maker i

  mkTerms : (0 vars : Scope) -> List Pat -> List (Term vars)
  mkTerms vars [] = []
  mkTerms vars (p :: ps) = mkTerm vars p :: mkTerms vars ps

mutual
  ||| A pattern with the variables `to` names replaced by its patterns, and an
  ||| as-pattern's name by the variable it has there.
  export
  substPat : (to : List (Name, Pat)) -> Pat -> Pat
  substPat to (PAs fc n p)
      = PAs fc (case lookup n to of { Just (PLoc _ n') => n'; _ => n }) (substPat to p)
  substPat to (PCon fc n t a ps) = PCon fc n t a (substPats to ps)
  substPat to (PTyCon fc n a ps) = PTyCon fc n a (substPats to ps)
  substPat to (PArrow fc x s t) = PArrow fc x (substPat to s) (substPat to t)
  substPat to (PDelay fc r t p) = PDelay fc r (substPat to t) (substPat to p)
  substPat to (PLoc fc n)
      = case lookup n to of
             Just (PLoc _ n') => PLoc fc n'
             Just p => p
             Nothing => PLoc fc n
  substPat to p@(PConst {}) = p
  substPat to p@(PUnmatchable {}) = p
  substPat to p@(PCount {}) = p

  substPats : (to : List (Name, Pat)) -> List Pat -> List Pat
  substPats to [] = []
  substPats to (p :: ps) = substPat to p :: substPats to ps

------------------------------------------------------------------------------
-- Canonical CaseTree thinning (replaces downstream Front.Builder.smallerTree)
------------------------------------------------------------------------------

mutual
  export
  shrinkCaseTree : Thin xs ys -> CaseTree ys -> Maybe (CaseTree xs)
  shrinkCaseTree th (Case {name} _ p ty alts) = do
    MkNVar slot <- shrinkVar th p
    pure (Case {name} _ slot !(shrink ty th) !(shrinkCaseAlts th alts))
  shrinkCaseTree th (STerm i t) = STerm i <$> shrink t th
  shrinkCaseTree _ Impossible = Just Impossible
  shrinkCaseTree _ Unmatched = Just Unmatched

  shrinkCaseAlts : Thin xs ys -> List (CaseAlt ys) -> Maybe (List (CaseAlt xs))
  shrinkCaseAlts _ [] = Just []
  shrinkCaseAlts th (a :: rest) = [| shrinkCaseAlt th a :: shrinkCaseAlts th rest |]

  shrinkCaseAlt : Thin xs ys -> CaseAlt ys -> Maybe (CaseAlt xs)
  shrinkCaseAlt th (ConCase n k args sc) = ConCase n k args <$> shrinkCaseTree (keeps args th) sc
  shrinkCaseAlt th (ConstCase c sc) = ConstCase c <$> shrinkCaseTree th sc
  shrinkCaseAlt th (DelayCase t a sc) = DelayCase t a <$> shrinkCaseTree (Keep (Keep th)) sc
  shrinkCaseAlt th (DefaultCase sc) = DefaultCase <$> shrinkCaseTree th sc

------------------------------------------------------------------------------
-- R3 Checked Occurrence Identities (CaseTree & Term)
------------------------------------------------------------------------------

public export
elemAt : Nat -> List a -> Maybe a
elemAt _ [] = Nothing
elemAt Z (x :: _) = Just x
elemAt (S k) (_ :: xs) = elemAt k xs

0 justEq : {0 a, b : x} -> Prelude.Just a = Prelude.Just b -> a = b
justEq Refl = Refl

0 consHead : {0 x, y : a} -> {0 xs, ys : List a} -> x :: xs = y :: ys -> x = y
consHead Refl = Refl

0 consTail : {0 x, y : a} -> {0 xs, ys : List a} -> x :: xs = y :: ys -> xs = ys
consTail Refl = Refl

public export
data AltChild : {0 t : Scoped} -> {0 vs : Scope} -> CaseAlt' t vs -> (0 child : Scope) -> CaseTree' t child -> Type where
  ConChild     : AltChild (ConCase cn tag cargs sc) (Scope.addInner vs cargs) sc
  ConstChild   : AltChild (ConstCase c sc) vs sc
  DelayChild   : AltChild (DelayCase tyNm argNm sc) (Scope.addInner vs [tyNm, argNm]) sc
  DefaultChild : AltChild (DefaultCase sc) vs sc

0 altChildEq : {0 t : Scoped} -> {0 vs, c1, c2 : Scope} -> {0 alt : CaseAlt' t vs} ->
               {0 s1 : CaseTree' t c1} -> {0 s2 : CaseTree' t c2} ->
               AltChild alt c1 s1 -> AltChild alt c2 s2 -> (c1 = c2, s1 = s2)
altChildEq ConChild     ConChild     = (Refl, Refl)
altChildEq ConstChild   ConstChild   = (Refl, Refl)
altChildEq DelayChild   DelayChild   = (Refl, Refl)
altChildEq DefaultChild DefaultChild = (Refl, Refl)

public export
data TreeOccurrence : (0 root, leaf : Scope) -> (0 tree : CaseTree' t root) -> (0 sub : CaseTree' t leaf) -> Type where
  HereTree : TreeOccurrence vs vs tree tree
  InAlt    : {0 alt : CaseAlt' t vs} -> {0 next : Scope} -> {0 sc : CaseTree' t next} ->
             (altIdx : Nat) ->
             (0 atAlt : elemAt altIdx alts = Just alt) ->
             (0 child : AltChild alt next sc) ->
             TreeOccurrence next leaf sc sub ->
             TreeOccurrence vs leaf (Case idx p ty alts) sub

export
treeOccPath : TreeOccurrence root leaf tree sub -> List Nat
treeOccPath HereTree = []
treeOccPath (InAlt i _ _ rest) = i :: treeOccPath rest

public export
data SameTreeOcc : TreeOccurrence root l1 tree s1 -> TreeOccurrence root l2 tree s2 -> Type where
  IsSameTreeOcc : {0 leaf : Scope} -> {0 sub : CaseTree' t leaf} ->
                  {0 o1, o2 : TreeOccurrence root leaf tree sub} ->
                  SameTreeOcc o1 o2

export
0 treeOccDeterminesSub : (0 o1 : TreeOccurrence root l1 tree s1) ->
                         (0 o2 : TreeOccurrence root l2 tree s2) ->
                         (0 _ : treeOccPath o1 = treeOccPath o2) ->
                         SameTreeOcc o1 o2
treeOccDeterminesSub HereTree HereTree _ = IsSameTreeOcc
treeOccDeterminesSub (InAlt i1 a1 c1 r1) (InAlt i2 a2 c2 r2) eq =
  case consHead eq of
    Refl => case justEq (trans (sym a1) a2) of
      Refl => case altChildEq c1 c2 of
        (Refl, Refl) => case treeOccDeterminesSub r1 r2 (consTail eq) of
          IsSameTreeOcc => IsSameTreeOcc
treeOccDeterminesSub HereTree (InAlt {}) Refl impossible
treeOccDeterminesSub (InAlt {}) HereTree Refl impossible

public export
data TermStep
  = StepAppFn
  | StepAppArg
  | StepBindTy
  | StepBindVal
  | StepBindSc
  | StepDelayTy
  | StepDelayTm
  | StepForce
  | StepAsPat

termStepTag : TermStep -> Nat
termStepTag StepAppFn   = 0
termStepTag StepAppArg  = 1
termStepTag StepBindTy  = 2
termStepTag StepBindVal = 3
termStepTag StepBindSc  = 4
termStepTag StepDelayTy = 5
termStepTag StepDelayTm = 6
termStepTag StepForce   = 7
termStepTag StepAsPat   = 8

termStepInj : (x, y : TermStep) -> termStepTag x = termStepTag y -> x = y
termStepInj StepAppFn   StepAppFn   Refl = Refl
termStepInj StepAppArg  StepAppArg  Refl = Refl
termStepInj StepBindTy  StepBindTy  Refl = Refl
termStepInj StepBindVal StepBindVal Refl = Refl
termStepInj StepBindSc  StepBindSc  Refl = Refl
termStepInj StepDelayTy StepDelayTy Refl = Refl
termStepInj StepDelayTm StepDelayTm Refl = Refl
termStepInj StepForce   StepForce   Refl = Refl
termStepInj StepAsPat   StepAsPat   Refl = Refl

export
Eq TermStep where
  a == b = termStepTag a == termStepTag b

export
Ord TermStep where
  compare a b = compare (termStepTag a) (termStepTag b)

export
DecEq TermStep where
  decEq x y = case decEq (termStepTag x) (termStepTag y) of
    Yes prf => Yes (termStepInj x y prf)
    No contra => No (\eq => contra (cong termStepTag eq))

public export
data StepChild : TermStep -> {0 vs : Scope} -> Term vs -> (0 next : Scope) -> Term next -> Type where
  ChildAppFn    : StepChild StepAppFn (App loc f a) vs f
  ChildAppArg   : StepChild StepAppArg (App loc f a) vs a
  ChildBindTy   : StepChild StepBindTy (Bind loc x b sc) vs (binderType b)
  ChildBindVal  : StepChild StepBindVal (Bind loc x (Let bfc c v ty) sc) vs v
  ChildBindPVal : StepChild StepBindVal (Bind loc x (PLet bfc c v ty) sc) vs v
  ChildBindSc   : StepChild StepBindSc (Bind loc x b sc) (Scope.bind vs x) sc
  ChildDelayTy  : StepChild StepDelayTy (TDelay loc d ty tm) vs ty
  ChildDelayTm  : StepChild StepDelayTm (TDelay loc d ty tm) vs tm
  ChildForce    : StepChild StepForce (TForce loc r tm) vs tm
  ChildAsPat    : StepChild StepAsPat (As loc side as pat) vs pat

0 stepChildEq : {0 st : TermStep} -> {0 vs, n1, n2 : Scope} -> {0 tm : Term vs} ->
                {0 c1 : Term n1} -> {0 c2 : Term n2} ->
                StepChild st tm n1 c1 -> StepChild st tm n2 c2 -> (n1 = n2, c1 = c2)
stepChildEq ChildAppFn    ChildAppFn    = (Refl, Refl)
stepChildEq ChildAppArg   ChildAppArg   = (Refl, Refl)
stepChildEq ChildBindTy   ChildBindTy   = (Refl, Refl)
stepChildEq ChildBindVal  ChildBindVal  = (Refl, Refl)
stepChildEq ChildBindPVal ChildBindPVal = (Refl, Refl)
stepChildEq ChildBindSc   ChildBindSc   = (Refl, Refl)
stepChildEq ChildDelayTy  ChildDelayTy  = (Refl, Refl)
stepChildEq ChildDelayTm  ChildDelayTm  = (Refl, Refl)
stepChildEq ChildForce    ChildForce    = (Refl, Refl)
stepChildEq ChildAsPat    ChildAsPat    = (Refl, Refl)

public export
data TermOccurrence : (0 outer, inner : Scope) -> (0 root : Term outer) -> (0 sub : Term inner) -> Type where
  HereTerm : TermOccurrence vs vs tm tm
  InStep   : {0 next : Scope} -> {0 child : Term next} ->
             (step : TermStep) ->
             (0 edge : StepChild step tm next child) ->
             TermOccurrence next inner child sub ->
             TermOccurrence vs inner tm sub

export
termOccPath : TermOccurrence outer inner root sub -> List TermStep
termOccPath HereTerm = []
termOccPath (InStep s _ r) = s :: termOccPath r

public export
data SameTermOcc : TermOccurrence outer i1 root s1 -> TermOccurrence outer i2 root s2 -> Type where
  IsSameTermOcc : {0 inner : Scope} -> {0 sub : Term inner} ->
                  {0 o1, o2 : TermOccurrence outer inner root sub} ->
                  SameTermOcc o1 o2

export
0 termOccDeterminesSub : (0 o1 : TermOccurrence outer i1 root s1) ->
                         (0 o2 : TermOccurrence outer i2 root s2) ->
                         (0 _ : termOccPath o1 = termOccPath o2) ->
                         SameTermOcc o1 o2
termOccDeterminesSub HereTerm HereTerm _ = IsSameTermOcc
termOccDeterminesSub (InStep s1 e1 r1) (InStep s2 e2 r2) eq =
  case consHead eq of
    Refl => case stepChildEq e1 e2 of
      (Refl, Refl) => case termOccDeterminesSub r1 r2 (consTail eq) of
        IsSameTermOcc => IsSameTermOcc
termOccDeterminesSub HereTerm (InStep {}) Refl impossible
termOccDeterminesSub (InStep {}) HereTerm Refl impossible
