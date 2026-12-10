-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Case.CaseTree

import Core.Name.Naturals
import Core.TT

import Data.DPair
import Data.List
import Data.So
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
       ||| it is a missing case. Upstream kept a message here that only a
       ||| debug printer read; that the leaf is unmatched is the whole fact.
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

-- A case tree with `g` applied to each term it holds, given the size of
-- the scope the term is in, each alternative's subtree in the scope its
-- pattern extends; the alternatives in a list of their own, so that every
-- recursive call is on a part of its argument. The tree's shape is kept:
-- this is how a tree's terms change lifetime.
mutual
  export
  traverseTree : Applicative f => (forall vs . SizeOf vs -> t vs -> f (u vs)) ->
                 SizeOf vars -> CaseTree' t vars -> f (CaseTree' u vars)
  traverseTree g s (Case {name} idx p scTy alts)
      = Case {name} idx p <$> g s scTy <*> traverseAlts g s alts
  traverseTree g s (STerm i x) = STerm i <$> g s x
  traverseTree g s Unmatched = pure Unmatched
  traverseTree g s Impossible = pure Impossible

  traverseAlts : Applicative f => (forall vs . SizeOf vs -> t vs -> f (u vs)) ->
                 SizeOf vars -> List (CaseAlt' t vars) -> f (List (CaseAlt' u vars))
  traverseAlts g s [] = pure []
  traverseAlts g s (alt :: alts) = (::) <$> traverseAlt g s alt <*> traverseAlts g s alts

  traverseAlt : Applicative f => (forall vs . SizeOf vs -> t vs -> f (u vs)) ->
                SizeOf vars -> CaseAlt' t vars -> f (CaseAlt' u vars)
  traverseAlt g s (ConCase n tag args sc)
      = ConCase n tag args <$> traverseTree g (mkSizeOf args + s) sc
  traverseAlt g s (DelayCase ty arg sc)
      = DelayCase ty arg <$> traverseTree g (suc (suc s)) sc
  traverseAlt g s (ConstCase c sc) = ConstCase c <$> traverseTree g s sc
  traverseAlt g s (DefaultCase sc) = DefaultCase <$> traverseTree g s sc

export
isDefault : CaseAlt' t vars -> Bool
isDefault (DefaultCase _) = True
isDefault _ = False

-- A clause's argument as the case builder read it. A term it holds (one a
-- pattern cannot match) is held as the definition holds its terms: `Pat`
-- holds a live term, a stored definition's a root of its arena.
public export
data Pat' : Type -> Type where
     PAs : FC -> Name -> Pat' tm -> Pat' tm
     PCon : FC -> Name -> (tag : Int) -> (arity : Nat) ->
            List (Pat' tm) -> Pat' tm
     PTyCon : FC -> Name -> (arity : Nat) -> List (Pat' tm) -> Pat' tm
     PConst : FC -> (c : Constant) -> Pat' tm
     PArrow : FC -> (x : Name) -> Pat' tm -> Pat' tm -> Pat' tm
     PDelay : FC -> Delaying -> Pat' tm -> Pat' tm -> Pat' tm
     PLoc : FC -> Name -> Pat' tm
     PUnmatchable : FC -> tm -> Pat' tm
     ||| A closed natural of at least one, held by its count: its maker's
     ||| successor `count` times over its zero, so a pattern holds the
     ||| count's digits, never its value; read a successor at a time only
     ||| where a clause's constructor asks (`predecessorPat`).
     PCount : FC -> NaturalMaker -> (count : Integer) -> Pat' tm

||| A clause's argument holding live terms.
public export
Pat : Type
Pat = Pat' ClosedTerm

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
predecessorPat : FC -> NaturalMaker -> (count : Integer) -> Pat' tm
predecessorPat fc m i = if i - 1 >= 1 then PCount fc m (i - 1) else PCon fc m.zero zeroTag 0 []

-- A pattern with `g` applied to each term it holds; the patterns a pattern
-- holds are in a list of their own, so that every recursive call is on a
-- part of its argument. This is how a pattern's terms change lifetime.
mutual
  traversePat : Applicative f => (a -> f b) -> Pat' a -> f (Pat' b)
  traversePat g (PAs fc n p) = PAs fc n <$> traversePat g p
  traversePat g (PCon fc n tag ar ps) = PCon fc n tag ar <$> traversePats g ps
  traversePat g (PTyCon fc n ar ps) = PTyCon fc n ar <$> traversePats g ps
  traversePat g (PConst fc c) = pure (PConst fc c)
  traversePat g (PArrow fc x s t) = PArrow fc x <$> traversePat g s <*> traversePat g t
  traversePat g (PDelay fc r t p) = PDelay fc r <$> traversePat g t <*> traversePat g p
  traversePat g (PLoc fc n) = pure (PLoc fc n)
  traversePat g (PUnmatchable fc x) = PUnmatchable fc <$> g x
  traversePat g (PCount fc m i) = pure (PCount fc m i)

  export
  traversePats : Applicative f => (a -> f b) -> List (Pat' a) -> f (List (Pat' b))
  traversePats g [] = pure []
  traversePats g (p :: ps) = (::) <$> traversePat g p <*> traversePats g ps

export
isPConst : Pat -> Maybe Constant
isPConst (PConst _ c) = Just c
isPConst _ = Nothing

public export
0 isConPat : Pat -> Bool
isConPat (PAs _ _ p) = isConPat p
isConPat (PCon {}) = True
isConPat (PTyCon {}) = True
isConPat (PConst {}) = True
isConPat (PArrow {}) = True
isConPat (PDelay {}) = True
isConPat (PCount {}) = True
isConPat _ = False

public export
0 IsConPat : Pat -> Type
IsConPat = So . isConPat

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

export
{vars : _} -> Show (CaseAlt vars) where
  show = showCA showTerm ""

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
getNames : (forall vs . NameMap Bool -> Term vs -> NameMap Bool) ->
           NameMap Bool -> CaseTree vars -> NameMap Bool
getNames add ns sc = getSet ns sc
  where
    mutual
      getAltSet : NameMap Bool -> CaseAlt vs -> NameMap Bool
      getAltSet ns (ConCase n t args sc) = getSet ns sc
      getAltSet ns (DelayCase t a sc) = getSet ns sc
      getAltSet ns (ConstCase i sc) = getSet ns sc
      getAltSet ns (DefaultCase sc) = getSet ns sc

      getAltSets : NameMap Bool -> List (CaseAlt vs) -> NameMap Bool
      getAltSets ns [] = ns
      getAltSets ns (a :: as) = getAltSets (getAltSet ns a) as

      getSet : NameMap Bool -> CaseTree vs -> NameMap Bool
      getSet ns (Case _ x ty xs) = getAltSets ns xs
      getSet ns (STerm i tm) = add ns tm
      getSet ns Unmatched = ns
      getSet ns Impossible = ns

export
getRefs : (aTotal : Name) -> CaseTree vars -> NameMap Bool
getRefs at = getNames (addRefs False at) empty

export
addRefs : (aTotal : Name) -> NameMap Bool -> CaseTree vars -> NameMap Bool
addRefs at ns = getNames (addRefs False at) ns

export
getMetas : CaseTree vars -> NameMap Bool
getMetas = getNames addMetas empty

-- The patterns a pattern holds are walked by a function of their own, so
-- that every recursive call is on a part of its argument.
mutual
  export
  mkTerm : (vars : Scope) -> Pat -> Term vars
  mkTerm vars (PAs fc x y) = mkTerm vars y
  mkTerm vars (PCon fc x tag arity xs)
      = apply fc (Ref fc (DataCon tag arity) x) (mkTerms vars xs)
  mkTerm vars (PTyCon fc x arity xs)
      = apply fc (Ref fc (TyCon arity) x) (mkTerms vars xs)
  mkTerm vars (PConst fc c) = PrimVal fc c
  mkTerm vars (PArrow fc x s t)
      = Bind fc x (Pi fc top Explicit (mkTerm vars s)) (mkTerm (x :: vars) t)
  mkTerm vars (PDelay fc r ty p)
      = TDelay fc r (mkTerm vars ty) (mkTerm vars p)
  mkTerm vars (PLoc fc n)
      = case isVar n vars of
             Just (MkVar prf) => Local fc Nothing _ prf
             _ => Ref fc Bound n
  mkTerm vars (PUnmatchable fc tm) = embed tm
  mkTerm vars (PCount fc m i) = natTerm fc m.maker i

  mkTerms : (vars : Scope) -> List Pat -> List (Term vars)
  mkTerms vars [] = []
  mkTerms vars (p :: ps) = mkTerm vars p :: mkTerms vars ps
