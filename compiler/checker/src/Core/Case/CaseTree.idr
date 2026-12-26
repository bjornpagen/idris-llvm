-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Case.CaseTree

import Core.Name.Naturals
import Core.TT

import Data.DPair
import Data.List
import Data.String
import Idris.Pretty.Annotations

import Libraries.Data.NameMap
import Libraries.Text.PrettyPrint.Prettyprinter
import Libraries.Data.List.SizeOf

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

-- A case tree with `con` applied to each constructor's name and `term` to each
-- term, given what is known of the scope the term is in: `at` of the tree's
-- own, taken `under` the variables an alternative binds. The tree's shape is
-- kept. The alternatives are in a list of their own, so that every recursive
-- call is on a part of its argument.
mutual
  export
  traverseTree : Applicative f => {0 at : Scoped} ->
                 (under : forall vs . (args : List Name) -> at vs -> at (args ++ vs)) ->
                 (con : Name -> f Name) -> (term : forall vs . at vs -> t vs -> f (u vs)) ->
                 at vars -> CaseTree' t vars -> f (CaseTree' u vars)
  traverseTree under con term s (Case {name} idx p scTy alts)
      = Case {name} idx p <$> term s scTy <*> traverseAlts under con term s alts
  traverseTree under con term s (STerm i x) = STerm i <$> term s x
  traverseTree under con term s Unmatched = pure Unmatched
  traverseTree under con term s Impossible = pure Impossible

  traverseAlts : Applicative f => {0 at : Scoped} ->
                 (under : forall vs . (args : List Name) -> at vs -> at (args ++ vs)) ->
                 (con : Name -> f Name) -> (term : forall vs . at vs -> t vs -> f (u vs)) ->
                 at vars -> List (CaseAlt' t vars) -> f (List (CaseAlt' u vars))
  traverseAlts under con term s [] = pure []
  traverseAlts under con term s (alt :: alts)
      = (::) <$> traverseAlt under con term s alt <*> traverseAlts under con term s alts

  traverseAlt : Applicative f => {0 at : Scoped} ->
                (under : forall vs . (args : List Name) -> at vs -> at (args ++ vs)) ->
                (con : Name -> f Name) -> (term : forall vs . at vs -> t vs -> f (u vs)) ->
                at vars -> CaseAlt' t vars -> f (CaseAlt' u vars)
  traverseAlt under con term s (ConCase n tag args sc)
      = (\sc', n' => ConCase n' tag args sc') <$> traverseTree under con term (under args s) sc <*> con n
  traverseAlt under con term s (DelayCase ty arg sc)
      = DelayCase ty arg <$> traverseTree under con term (under [ty, arg] s) sc
  traverseAlt under con term s (ConstCase c sc) = ConstCase c <$> traverseTree under con term s sc
  traverseAlt under con term s (DefaultCase sc) = DefaultCase <$> traverseTree under con term s sc

||| `traverseTree` where nothing of a term's scope is asked.
export
traverseTerms : Applicative f => (con : Name -> f Name) -> (term : forall vs . t vs -> f (u vs)) ->
                CaseTree' t vars -> f (CaseTree' u vars)
traverseTerms con term = traverseTree {at = \_ => ()} (\_, s => s) con (\_ => term) ()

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

-- A pattern shown with the patterns it holds shown by a function of its
-- own, so that every recursive call is on a part of its argument.
mutual
  showPat : Pat -> String
  showPat (PAs _ n p) = show n ++ "@(" ++ showPat p ++ ")"
  showPat (PCon _ n i _ args) = show n ++ " " ++ show i ++ " " ++ showPatList args
  showPat (PTyCon _ n _ args) = "<TyCon>" ++ show n ++ " " ++ showPatList args
  showPat (PConst _ c) = show c
  showPat (PArrow _ x s t) = "(" ++ showPat s ++ " -> " ++ showPat t ++ ")"
  showPat (PDelay _ _ _ p) = "(Delay " ++ showPat p ++ ")"
  showPat (PLoc _ n) = show n
  showPat (PUnmatchable _ tm) = ".(" ++ show tm ++ ")"
  showPat (PCount _ _ i) = show i

  -- The patterns as `show` shows a list: bracketed, separated by commas.
  showPatList : List Pat -> String
  showPatList ps = "[" ++ showSep ", " (showPats ps) ++ "]"
  showPats : List Pat -> List String
  showPats [] = []
  showPats (p :: ps) = showPat p :: showPats ps

export
Show Pat where
  show = showPat

-- A pattern laid out with the patterns it holds laid out by a function of
-- its own, so that every recursive call is on a part of its argument.
mutual
  prettyPat : Prec -> Pat -> Doc IdrisSyntax
  prettyPat d (PAs _ n p) = pretty0 n <++> keyword "@" <+> parens (prettyPat Open p)
  prettyPat d (PCon _ n _ _ args) =
    parenthesise (d > Open) $ hsep (pretty0 n :: prettyPats args)
  prettyPat d (PTyCon _ n _ args) =
    parenthesise (d > Open) $ hsep (pretty0 n :: prettyPats args)
  prettyPat d (PConst _ c) = pretty c
  prettyPat d (PArrow _ _ p q) =
    parenthesise (d > Open) $ prettyPat Open p <++> arrow <++> prettyPat Open q
  prettyPat d (PDelay _ _ _ p) = parens ("Delay" <++> prettyPat Open p)
  prettyPat d (PLoc _ n) = pretty0 n
  prettyPat d (PUnmatchable _ tm) = keyword "." <+> parens (byShow tm)
  prettyPat d (PCount _ _ i) = byShow i

  prettyPats : List Pat -> List (Doc IdrisSyntax)
  prettyPats [] = []
  prettyPats (p :: ps) = prettyPat App p :: prettyPats ps

export
Pretty IdrisSyntax Pat where
  prettyPrec = prettyPat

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

export
addRefs : (aTotal : Name) -> NameMap Bool -> CaseTree vars -> NameMap Bool
addRefs at = foldLeaves (\ns, _, tm => addRefs False at ns tm)

export
getMetas : CaseTree vars -> NameMap Bool
getMetas = foldLeaves (\ns, _, tm => addMetas ns tm) empty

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
