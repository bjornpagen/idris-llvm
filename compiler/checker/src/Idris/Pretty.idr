-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Pretty

import Data.String

import public Idris.Pretty.Annotations

import public Libraries.Text.PrettyPrint.Prettyprinter
import public Libraries.Text.PrettyPrint.Prettyprinter.Util

import Idris.Syntax

%default covering

%hide Symbols.equals
%hide Symbols.semi

public export
interface PrettyName nm where
  prettyNameRaw : nm -> Name
  prettyNameAnn : nm -> Maybe IdrisSyntax

export
PrettyName KindedName where
  prettyNameRaw = rawName
  prettyNameAnn (MkKindedName mcat fn _) = do
    cat <- mcat
    pure $ case cat of
      Bound      => Bound
      Func       => Fun fn
      DataCon {} => DCon (Just fn)
      TyCon {}   => TCon (Just fn)

export
PrettyName Name where
  prettyNameRaw = id
  prettyNameAnn _ = Nothing

public export
data IdrisAnn
  = Warning
  | Error
  | ErrorDesc
  | FileCtxt
  | Code
  | Meta
  | Syntax IdrisSyntax

export
warning : Doc IdrisAnn -> Doc IdrisAnn
warning = annotate Warning

export
error : Doc IdrisAnn -> Doc IdrisAnn
error = annotate Error

export
errorDesc : Doc IdrisAnn -> Doc IdrisAnn
errorDesc = annotate ErrorDesc

export
fileCtxt : Doc IdrisAnn -> Doc IdrisAnn
fileCtxt = annotate FileCtxt

export
meta : Doc IdrisAnn -> Doc IdrisAnn
meta = annotate Meta

export
code : Doc IdrisAnn -> Doc IdrisAnn
code = annotate Code

Pretty i a => Pretty i (WithFC a) where
  pretty x = pretty x.val

mutual

  prettyAlt : PrettyName nameT => PClause' nameT -> Doc IdrisSyntax
  prettyAlt c@(MkWithClause {}) = prettyPClause c <+> semi
  prettyAlt c = space <+> pipe <++> prettyPClause c <+> semi

  prettyPClause : PrettyName nameT => PClause' nameT -> Doc IdrisSyntax
  prettyPClause (MkPatClause _ lhs rhs _) =
      pretty lhs <++> fatArrow <++> pretty rhs
  prettyPClause (MkWithClause _ lhs wps flags _) =
      space <+> pipe <++> angles (angles (reflow "with alts not possible"))
  prettyPClause (MkImpossible _ lhs) =
      pretty lhs <++> impossible_

  prettyPStr : PrettyName nameT => PStr' nameT -> Doc IdrisSyntax
  prettyPStr (StrLiteral _ str) = pretty0 str
  prettyPStr (StrInterp _ tm) = pretty tm

  prettyPDo : PrettyName nameT => PDo' nameT -> Doc IdrisSyntax
  prettyPDo (DoExp _ tm) = pretty tm
  prettyPDo (DoBind _ _ n rig ty tm) =
      prettyRig rig <+> pretty0 n <++> maybe neutral (\t => colon <++> pretty t <+> space) ty <+> keyword "<-" <++> pretty tm
  prettyPDo (DoBindPat _ l ty tm alts) =
      pretty l <++> maybe neutral (const (colon <+> space)) ty <+> keyword "<-" <++> pretty tm <+> hang 4 (hsep $ prettyAlt <$> alts)
  prettyPDo (DoLet _ _ l rig _ tm) =
      let_ <++> prettyRig rig <+> pretty0 l <++> equals <++> pretty tm
  prettyPDo (DoLetPat _ l _ tm alts) =
      let_ <++> pretty l <++> equals <++> pretty tm <+> hang 4 (hsep $ prettyAlt <$> alts)
  prettyPDo (DoLetLocal _ ds) =
      let_ <++> braces (angles (angles "definitions"))
  prettyPDo (DoRewrite _ rule) = rewrite_ <+> pretty rule

  export
  prettyFieldPath : List String -> Doc IdrisSyntax
  prettyFieldPath flds = concatWith (surround $ keyword "->") (pretty0 <$> flds)

  prettyPFieldUpdate : PrettyName nameT => PFieldUpdate' nameT -> Doc IdrisSyntax
  prettyPFieldUpdate (PSetField path v) =
      prettyFieldPath (map (.text) path) <++> equals <++> pretty v
  prettyPFieldUpdate (PSetFieldApp path v) =
      prettyFieldPath (map (.text) path) <++> keyword "$=" <++> pretty v

  prettyBinder : Name -> Doc IdrisSyntax
  prettyBinder = annotate Bound . pretty0

  prettyOp : PrettyName nameT => nameT -> Doc IdrisSyntax
  prettyOp op = let nm = prettyNameRaw op in
    if isOpName nm
      then annotateM (prettyNameAnn op) $ pretty0 nm
      else "`" <+> annotateM (prettyNameAnn op) (pretty0 nm) <+> "`"

  PrettyName nameT => Pretty IdrisSyntax (BasicMultiBinder' nameT) where
    pretty (MkBasicMultiBinder rig names type)
      = prettyRig rig <++> commaSep (forget $ map (prettyBinder . val) names)
      <++> colon <++> pretty type

  PrettyName nameT => Pretty IdrisSyntax (PBinder' nameT) where
    prettyPrec d (MkPBinder Implicit bind) =
      lcurly <+> pretty bind <+> rcurly
    prettyPrec d (MkPBinder Explicit bind) =
      lparen <+> pretty bind <+> rparen
    prettyPrec d (MkPBinder AutoImplicit bind)  =
      lcurly <+> auto_ <++> pretty bind <+> rcurly
    prettyPrec d (MkPBinder (DefImplicit x) bind)  =
      lcurly <+> default_ <++> prettyPrec App x <+> rcurly

  export
  PrettyName nameT => Pretty IdrisSyntax (PTerm' nameT) where
    prettyPrec d (PRef _ nm) = annotateM (prettyNameAnn nm) $ cast $ prettyOp False (prettyNameRaw nm)
    prettyPrec d (NewPi (MkFCVal fc (MkPBinderScope binder scope))) =
      prettyPrec d binder <++> arrow <++> prettyPrec d scope
    prettyPrec d (Forall (MkFCVal fc (names, scope))) =
      parenthesise (d > Open) $ group $
        forall_ <++> commaSep (map (prettyBinder . val) (forget names)) <++> dot <++> pretty scope
    prettyPrec d (PPi _ rig Explicit Nothing arg ret) =
      parenthesise (d > Open) $ group $
        branchVal
          (pretty arg <++> arrow <++> pretty ret)
          (parens (prettyRig rig <+> "_" <++> colon <++> pretty arg)
                  <++> arrow <+> space <+> pretty ret)
          rig
    prettyPrec d (PPi _ rig Explicit (Just n) arg ret) =
      parenthesise (d > Open) $ group $
        parens (prettyRig rig <+> prettyBinder n
             <++> colon <++> pretty arg)
             <++> arrow <+> space <+> pretty ret
    prettyPrec d (PPi _ rig Implicit Nothing arg ret) =
      parenthesise (d > Open) $ group $
        braces (prettyRig rig <+> pretty0 Underscore
             <++> colon <++> pretty arg)
             <++> arrow <+> space <+> pretty ret
    prettyPrec d (PPi _ rig Implicit (Just n) arg ret) =
      parenthesise (d > Open) $ group $
        braces (prettyRig rig <+> prettyBinder n
             <++> colon <++> pretty arg)
             <++> arrow <+> space <+> pretty ret
    prettyPrec d (PPi _ rig AutoImplicit Nothing arg ret) =
      parenthesise (d > Open) $ group $
        branchVal
          (pretty arg <++> fatArrow <+> space <+> pretty ret)
          (braces (auto_ <++> prettyRig rig <+> "_"
                <++> colon <++> pretty arg)
                <++> arrow <+> space <+> pretty ret)
          rig
    prettyPrec d (PPi _ rig AutoImplicit (Just n) arg ret) =
      parenthesise (d > Open) $ group $
        braces (auto_ <++> prettyRig rig <+> prettyBinder n
             <++> colon <++> pretty arg)
             <++> arrow <+> space <+> pretty ret
    prettyPrec d (PPi _ rig (DefImplicit t) Nothing arg ret) =
      parenthesise (d > Open) $ group $
        braces (default_ <++> prettyPrec App t <++> prettyRig rig <+> "_"
             <++> colon <++> pretty arg)
             <++> arrow <+> space <+> pretty ret
    prettyPrec d (PPi _ rig (DefImplicit t) (Just n) arg ret) =
      parenthesise (d > Open) $ group $
        braces (default_ <++> prettyPrec App t
             <++> prettyRig rig <+> prettyBinder n
             <++> colon <++> pretty arg)
             <++> arrow <+> space <+> pretty ret
    prettyPrec d (PLam _ rig _ n ty sc) =
      let (ns, sc) = getLamNames [(rig, n, ty)] sc in
          parenthesise (d > Open) $ group $
            backslash <+> prettyBindings ns <++> fatArrow <+> space <+> pretty sc
      where
      getLamNames : List (RigCount, PTerm' nameT, PTerm' nameT) ->
                    PTerm' nameT ->
                    (List (RigCount, PTerm' nameT, PTerm' nameT), PTerm' nameT)
      getLamNames acc (PLam _ rig _ n ty sc) = getLamNames ((rig, n, ty) :: acc) sc
      getLamNames acc sc = (reverse acc, sc)

      prettyBinding : (RigCount, PTerm' nameT, PTerm' nameT) -> Doc IdrisSyntax
      prettyBinding (rig, n, PImplicit _) = prettyRig rig <+> pretty n
      prettyBinding (rig, n, ty) = prettyRig rig <+> pretty n <++> colon <++> pretty ty

      prettyBindings : List (RigCount, PTerm' nameT, PTerm' nameT) -> Doc IdrisSyntax
      prettyBindings = concatWith (\a, b => a <+> comma <+> line <+> b) . map prettyBinding
    prettyPrec d (PLet _ rig n (PImplicit _) val sc alts) =
      -- Hide uninformative lets
      -- (Those that look like 'let x = x in ...')
      -- Makes printing the types of names bound in where clauses a lot
      -- more readable
      fromMaybe fullLet $ do
        nName   <- getPRefName n
        valName <- getPRefName val
        guard (nName == valName)
        pure continuation

     -- Hide lets that bind to underscore
     -- That is, 'let _ = x in ...'
     -- Those end up polluting the types of let bound variables in some
     -- occasions
      <|> do
        nName <- getPRefName n
        guard (isUnderscoreName nName)
        pure continuation

    where

      continuation : Doc IdrisSyntax
      continuation = pretty sc

      fullLet : Doc IdrisSyntax
      fullLet = parenthesise (d > Open) $ group $ align $
        let_ <++> (group $ align $ hang 2 $ prettyRig rig <+> pretty n <++> equals <+> line <+> pretty val) <+> line
          <+> in_ <++> (group $ align $ hang 2 $ continuation)

      getPRefName : PTerm' nameT -> Maybe Name
      getPRefName (PRef _ n) = Just (prettyNameRaw n)
      getPRefName _ = Nothing

    prettyPrec d (PLet _ rig n ty val sc alts) =
      parenthesise (d > Open) $ group $ align $
        let_ <++> (group $ align $ hang 2 $
                      prettyRig rig <+> pretty n <++> colon <++> pretty ty
                      <++> equals <+> line <+> pretty val)
        <+> case alts of
             { [] => in_ <+> space
             ; _ => hardline <+> indent 4 (vsep (prettyAlt <$> alts)) <+> hardline <+> in_
             }
        <+> group (align $ hang 2 $ pretty sc)
    prettyPrec d (PCase _ _ tm cs) =
      parenthesise (d > Open) $
        case_ <++> pretty tm <++> of_ <+> nest 2 (
        let punctuation = lcurly :: (semi <$ fromMaybe [] (tail' [1..length cs])) in
        line <+> (vsep $ zipWith (<++>) punctuation (prettyPClause <$> cs) ++ [rcurly]))
    prettyPrec d (PLocal _ ds sc) =
      parenthesise (d > Open) $ group $ align $
        let_ <++> braces (angles (angles "definitions")) <+> line <+> in_ <++> pretty sc
    prettyPrec d (PUpdate _ fs) =
      parenthesise (d > Open) $ group $
        record_ <++> braces (vsep $ punctuate comma (prettyPFieldUpdate <$> fs))
    prettyPrec d (PApp _ f a) =
      let catchall : Lazy (Doc IdrisSyntax)
           := prettyPrec Open f <++> prettyPrec App a

      in parenthesise (d >= App) $ group $ case f of
        (PRef _ n) =>
          if isField (prettyNameRaw n)
          then prettyPrec Open a <++> prettyPrec App f
          else catchall
        _ => catchall
    prettyPrec d (PWithApp _ f a) = prettyPrec d f <++> pipe <++> prettyPrec d a
    prettyPrec d (PDelayed _ LInf ty) = parenthesise (d > Open) $ "Inf" <++> prettyPrec App ty
    prettyPrec d (PDelayed _ _ ty) = parenthesise (d > Open) $ "Lazy" <++> prettyPrec App ty
    prettyPrec d (PDelay _ tm) = parenthesise (d > Open) $ "Delay" <++> prettyPrec App tm
    prettyPrec d (PForce _ tm) = parenthesise (d > Open) $ "Force" <++> prettyPrec App tm
    prettyPrec d (PAutoApp _ f a) =
      parenthesise (d > Open) $ group $ prettyPrec Open f <++> "@" <+> braces (pretty a)
    prettyPrec d (PNamedApp _ f n (PRef _ a)) =
      parenthesise (d > Open) $ group $
        let rn = prettyNameRaw a in
        if n == rn
           then prettyPrec Open f <++> braces (pretty0 n)
           else prettyPrec Open f <++> braces (pretty0 n <++> equals <++> pretty0 rn)
    prettyPrec d (PNamedApp _ f n a) =
      parenthesise (d > Open) $ group $
        prettyPrec Open f <++> braces (pretty0 n <++> equals <++> prettyPrec d a)
    prettyPrec d (PSearch {}) = pragma "%search"
    prettyPrec d (PQuote _ tm) = parenthesise (d > Open) $ "`" <+> parens (pretty tm)
    prettyPrec d (PQuoteName _ n) = parenthesise (d > Open) $ "`" <+> braces (pretty0 n)
    prettyPrec d (PQuoteDecl _ tm) =
      parenthesise (d > Open) $
         "`" <+> brackets (angles (angles "declaration"))
    prettyPrec d (PUnquote _ tm) = parenthesise (d > Open) $ "~" <+> parens (pretty tm)
    prettyPrec d (PPrimVal _ c) = pretty c
    prettyPrec d (PHole _ n) = hole (pretty0 (strCons '?' n.text))
    prettyPrec d (PType _) = annotate (TCon Nothing) "Type"
    prettyPrec d (PAs _ _ n p) = pretty0 n <+> "@" <+> prettyPrec d p
    prettyPrec d (PDotted _ p) = dot <+> prettyPrec d p
    prettyPrec d (PImplicit _) = "_"
    prettyPrec d (PInfer _) = annotate Hole $ "?"
    prettyPrec d (POp _ (MkFCVal _ $ BindType nm left) op right) =
        group $ parens (prettyPrec d nm <++> ":" <++> pretty left)
           <++> prettyOp op.val.toName
           <++> pretty right
    prettyPrec d (POp _ (MkFCVal _ $ BindExpr nm left) op right) =
        group $ parens (prettyPrec d nm <++> "<-" <++> pretty left)
           <++> prettyOp op.val.toName
           <++> pretty right
    prettyPrec d (POp _ (MkFCVal _ $ BindExplicitType nm ty left) op right) =
        group $ parens (prettyPrec d nm <++> ":" <++> pretty ty <++> "<-" <++> pretty left)
           <++> prettyOp op.val.toName
           <++> pretty right
    prettyPrec d (POp _ (MkFCVal _ $ NoBinder x) op y) =
      parenthesise (d >= App) $
        group $ pretty x
           <++> prettyOp op.val.toName
           <++> pretty y
    prettyPrec d (PPrefixOp _ op x) = parenthesise (d > Open) $ prettyOp op.val.toName <+> pretty x
    prettyPrec d (PSectionL _ op x) = parens (prettyOp op.val.toName <++> pretty x)
    prettyPrec d (PSectionR _ x op) = parens (pretty x <++> prettyOp op.val.toName)
    prettyPrec d (PEq fc l r) = parenthesise (d > Open) $ prettyPrec Equal l <++> equals <++> prettyPrec Equal r
    prettyPrec d (PBracketed _ tm) = parens (pretty tm)
    prettyPrec d (PString _ _ xs) = parenthesise (d > Open) $ hsep $ punctuate "++" (prettyPStr <$> xs)
    prettyPrec d (PMultiline _ _ indent xs) =
      "multiline" <++>
        (parenthesise (d > Open) $
           hsep $ punctuate "++" (prettyPStr <$> concat xs))
    prettyPrec d (PDoBlock _ ns ds) =
      parenthesise (d > Open) $ group $ align $ hang 2 $
        do_ <++> (vsep $ punctuate semi (prettyPDo <$> ds))
    prettyPrec d (PBang _ tm) = "!" <+> prettyPrec d tm
    prettyPrec d (PIdiom _ Nothing tm) = enclose (keyword "[|") (keyword "|]") (pretty tm)
    prettyPrec d (PIdiom _ (Just ns) tm) = enclose (pretty0 ns <+> keyword ".[|") (keyword "|]") (pretty tm)
    prettyPrec d (PList _ _ xs) = brackets (group $ align $ vsep $ punctuate comma (pretty . snd <$> xs))
    prettyPrec d (PSnocList _ _ xs)
      = brackets {ldelim = "[<"}
      $ group $ align $ vsep $ punctuate comma
      $ pretty . snd <$> (xs <>> [])
    prettyPrec d (PPair _ l r) = group $ parens (pretty l <+> comma <+> line <+> pretty r)
    prettyPrec d (PDPair _ _ l (PImplicit _) r) = group $ parens (pretty l <++> keyword "**" <+> line <+> pretty r)
    prettyPrec d (PDPair _ _ l ty r) =
      group $ parens (pretty l <++> colon <++> pretty ty <++> keyword "**" <+> line <+> pretty r)
    prettyPrec d (PUnit _) = "()"
    prettyPrec d (PIfThenElse _ x t e) =
      parenthesise (d > Open) $ group $ align $ hang 2 $ vsep
        [ keyword "if" <++> pretty x
        , keyword "then" <++> pretty t
        , keyword "else" <++> pretty e]
    prettyPrec d (PComprehension _ ret es) =
      group $ brackets (pretty (dePure ret) <++> pipe <++> vsep (punctuate comma (prettyPDo . deGuard <$> es)))
      where
      dePure : PTerm' nameT -> PTerm' nameT
      dePure tm@(PApp _ (PRef _ n) arg)
        = if dropNS (prettyNameRaw n) == knownUN Kpure then arg else tm
      dePure tm = tm

      deGuard : PDo' nameT -> PDo' nameT
      deGuard tm@(DoExp fc (PApp _ (PRef _ n) arg))
        = if dropNS (prettyNameRaw n) == knownUN Kguard then DoExp fc arg else tm
      deGuard tm = tm
    prettyPrec d (PRewrite _ rule tm) =
      parenthesise (d > Open) $ group $
        rewrite_ <++> pretty rule <+> line <+> in_ <++> pretty tm
    prettyPrec d (PRange _ start Nothing end) =
      brackets (pretty start <++> keyword ".." <++> pretty end)
    prettyPrec d (PRange _ start (Just next) end) =
      brackets (pretty start <+> comma <++> pretty next <++> keyword ".." <++> pretty end)
    prettyPrec d (PRangeStream _ start Nothing) = brackets (pretty start <++> keyword "..")
    prettyPrec d (PRangeStream _ start (Just next)) =
      brackets (pretty start <+> comma <++> pretty next <++> keyword "..")
    prettyPrec d (PUnifyLog _ lvl tm) = prettyPrec d tm
    prettyPrec d (PPostfixApp fc rec fields) =
      parenthesise (d > Open) $
        pretty rec <++> dot <+> concatWith (surround dot) (map (pretty0 . snd) fields)
    prettyPrec d (PPostfixAppPartial fc fields) =
      parens (dot <+> concatWith (surround dot) (map (pretty0 . snd) fields))
    prettyPrec d (PWithUnambigNames fc ns rhs) =
      parenthesise (d > Open) $ group $
        with_ <++> cast (prettyList $ map snd ns) <+> line <+> pretty rhs
    prettyPrec d (PRelocated _ tm) = prettyPrec d tm
