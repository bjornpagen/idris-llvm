-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Pretty

import Algebra
import Data.String
import Idris.Syntax
import public Libraries.Text.PrettyPrint.Prettyprinter

%default covering

public export
interface PrettyName nm where
  prettyNameRaw : nm -> Name

export
PrettyName KindedName where
  prettyNameRaw = rawName

export
PrettyName Name where
  prettyNameRaw = id

export
prettyRig : RigCount -> Doc
prettyRig = elimSemi (pretty '0' <+> space)
                     (pretty '1' <+> space)
                     (const emptyDoc)

||| Make an elaborated name nicer for user display (moved from Core.Context).
export
prettyName : {auto c : Ref Ctxt Defs} -> Name -> Core String
prettyName (Nested (i, _) n) = do
  i' <- toFullNames (Resolved i)
  pure (!(prettyName i') ++ "," ++ !(prettyName n))
prettyName (CaseBlock outer _) = pure ("case block in " ++ !(prettyName outer))
prettyName (WithBlock outer _) = pure ("with block in " ++ !(prettyName outer))
prettyName (NS _ n) = prettyName n
prettyName n = pure (show n)

export
prettyFieldPath : List String -> Doc
prettyFieldPath flds = concatWith (surround "->") (pretty <$> flds)

Pretty a => Pretty (WithFC a) where
  pretty x = pretty x.val

mutual
  prettyAlt : PrettyName nameT => PClause' nameT -> Doc
  prettyAlt c@(MkWithClause {}) = prettyPClause c <+> semi
  prettyAlt c = space <+> pipe <++> prettyPClause c <+> semi

  prettyPClause : PrettyName nameT => PClause' nameT -> Doc
  prettyPClause (MkPatClause _ lhs rhs _) = pretty lhs <++> "=>" <++> pretty rhs
  prettyPClause (MkWithClause {}) = space <+> pipe <++> angles (angles (reflow "with alts not possible"))
  prettyPClause (MkImpossible _ lhs) = pretty lhs <++> "impossible"

  prettyPStr : PrettyName nameT => PStr' nameT -> Doc
  prettyPStr (StrLiteral _ str) = pretty str
  prettyPStr (StrInterp _ tm) = pretty tm

  prettyPDo : PrettyName nameT => PDo' nameT -> Doc
  prettyPDo (DoExp _ tm) = pretty tm
  prettyPDo (DoBind _ _ n rig ty tm) =
    prettyRig rig <+> pretty n <++> maybe neutral (\t => colon <++> pretty t <+> space) ty <+> "<-" <++> pretty tm
  prettyPDo (DoBindPat _ l ty tm alts) =
    pretty l <++> maybe neutral (const (colon <+> space)) ty <+> "<-" <++> pretty tm <+> hang 4 (hsep $ prettyAlt <$> alts)
  prettyPDo (DoLet _ _ l rig _ tm) =
    "let" <++> prettyRig rig <+> pretty l <++> equals <++> pretty tm
  prettyPDo (DoLetPat _ l _ tm alts) =
    "let" <++> pretty l <++> equals <++> pretty tm <+> hang 4 (hsep $ prettyAlt <$> alts)
  prettyPDo (DoLetLocal _ _) = "let" <++> braces (angles (angles "definitions"))
  prettyPDo (DoRewrite _ rule) = "rewrite" <+> pretty rule

  prettyPFieldUpdate : PrettyName nameT => PFieldUpdate' nameT -> Doc
  prettyPFieldUpdate (PSetField path v) = prettyFieldPath (map (.text) path) <++> equals <++> pretty v
  prettyPFieldUpdate (PSetFieldApp path v) = prettyFieldPath (map (.text) path) <++> "$=" <++> pretty v

  prettyOp : PrettyName nameT => nameT -> Doc
  prettyOp op =
    let nm = prettyNameRaw op in
    if isOpName nm then pretty nm else "`" <+> pretty nm <+> "`"

  PrettyName nameT => Pretty (BasicMultiBinder' nameT) where
    pretty (MkBasicMultiBinder rig names type) =
      prettyRig rig <++> commaSep (forget $ map (pretty . val) names) <++> colon <++> pretty type

  PrettyName nameT => Pretty (PBinder' nameT) where
    prettyPrec _ (MkPBinder Implicit bind) = "{" <+> pretty bind <+> "}"
    prettyPrec _ (MkPBinder Explicit bind) = lparen <+> pretty bind <+> rparen
    prettyPrec _ (MkPBinder AutoImplicit bind) = "{" <+> "auto" <++> pretty bind <+> "}"
    prettyPrec _ (MkPBinder (DefImplicit x) bind) = "{" <+> "default" <++> prettyPrec App x <+> "}"

  export
  PrettyName nameT => Pretty (PTerm' nameT) where
    prettyPrec d (PRef _ nm) = Core.Name.prettyOp False (prettyNameRaw nm)
    prettyPrec d (NewPi (MkFCVal _ (MkPBinderScope binder scope))) =
      prettyPrec d binder <++> "->" <++> prettyPrec d scope
    prettyPrec d (Forall (MkFCVal _ (names, scope))) =
      parenthesise (d > Open) $ group $
        "forall" <++> commaSep (map (pretty . val) (forget names)) <++> dot <++> pretty scope
    prettyPrec d (PPi _ rig Explicit Nothing arg ret) =
      parenthesise (d > Open) $ group $
        branchVal (pretty arg <++> "->" <++> pretty ret)
                  (parens (prettyRig rig <+> "_" <++> colon <++> pretty arg) <++> "->" <+> space <+> pretty ret)
                  rig
    prettyPrec d (PPi _ rig Explicit (Just n) arg ret) =
      parenthesise (d > Open) $ group $
        parens (prettyRig rig <+> pretty n <++> colon <++> pretty arg) <++> "->" <+> space <+> pretty ret
    prettyPrec d (PPi _ rig Implicit Nothing arg ret) =
      parenthesise (d > Open) $ group $
        braces (prettyRig rig <+> pretty Underscore <++> colon <++> pretty arg) <++> "->" <+> space <+> pretty ret
    prettyPrec d (PPi _ rig Implicit (Just n) arg ret) =
      parenthesise (d > Open) $ group $
        braces (prettyRig rig <+> pretty n <++> colon <++> pretty arg) <++> "->" <+> space <+> pretty ret
    prettyPrec d (PPi _ rig AutoImplicit Nothing arg ret) =
      parenthesise (d > Open) $ group $
        branchVal (pretty arg <++> "=>" <+> space <+> pretty ret)
                  (braces ("auto" <++> prettyRig rig <+> "_" <++> colon <++> pretty arg) <++> "->" <+> space <+> pretty ret)
                  rig
    prettyPrec d (PPi _ rig AutoImplicit (Just n) arg ret) =
      parenthesise (d > Open) $ group $
        braces ("auto" <++> prettyRig rig <+> pretty n <++> colon <++> pretty arg) <++> "->" <+> space <+> pretty ret
    prettyPrec d (PPi _ rig (DefImplicit t) Nothing arg ret) =
      parenthesise (d > Open) $ group $
        braces ("default" <++> prettyPrec App t <++> prettyRig rig <+> "_" <++> colon <++> pretty arg) <++> "->" <+> space <+> pretty ret
    prettyPrec d (PPi _ rig (DefImplicit t) (Just n) arg ret) =
      parenthesise (d > Open) $ group $
        braces ("default" <++> prettyPrec App t <++> prettyRig rig <+> pretty n <++> colon <++> pretty arg) <++> "->" <+> space <+> pretty ret
    prettyPrec d (PLam _ rig _ n ty sc) =
      let (ns, sc) = getLamNames [(rig, n, ty)] sc in
      parenthesise (d > Open) $ group $ backslash <+> prettyBindings ns <++> "=>" <+> space <+> pretty sc
      where
        getLamNames : List (RigCount, PTerm' nameT, PTerm' nameT) -> PTerm' nameT ->
                      (List (RigCount, PTerm' nameT, PTerm' nameT), PTerm' nameT)
        getLamNames acc (PLam _ rig _ n ty sc) = getLamNames ((rig, n, ty) :: acc) sc
        getLamNames acc sc = (reverse acc, sc)

        prettyBinding : (RigCount, PTerm' nameT, PTerm' nameT) -> Doc
        prettyBinding (rig, n, PImplicit _) = prettyRig rig <+> pretty n
        prettyBinding (rig, n, ty) = prettyRig rig <+> pretty n <++> colon <++> pretty ty

        prettyBindings : List (RigCount, PTerm' nameT, PTerm' nameT) -> Doc
        prettyBindings = concatWith (\a, b => a <+> comma <+> line <+> b) . map prettyBinding
    prettyPrec d (PLet _ rig n (PImplicit _) val sc _) =
      fromMaybe fullLet $ do
        nName <- getPRefName n
        valName <- getPRefName val
        guard (nName == valName)
        pure continuation
      <|> do
        nName <- getPRefName n
        guard (isUnderscoreName nName)
        pure continuation
      where
        continuation : Doc
        continuation = pretty sc

        fullLet : Doc
        fullLet = parenthesise (d > Open) $ group $ align $
          "let" <++> (group $ align $ hang 2 $ prettyRig rig <+> pretty n <++> equals <+> line <+> pretty val) <+> line
            <+> "in" <++> (group $ align $ hang 2 $ continuation)

        getPRefName : PTerm' nameT -> Maybe Name
        getPRefName (PRef _ n) = Just (prettyNameRaw n)
        getPRefName _ = Nothing
    prettyPrec d (PLet _ rig n ty val sc alts) =
      parenthesise (d > Open) $ group $ align $
        "let" <++> (group $ align $ hang 2 $ prettyRig rig <+> pretty n <++> colon <++> pretty ty <++> equals <+> line <+> pretty val)
        <+> (case alts of
               [] => "in" <+> space
               _ => hardline <+> indent 4 (vsep (prettyAlt <$> alts)) <+> hardline <+> "in")
        <+> group (align $ hang 2 $ pretty sc)
    prettyPrec d (PCase _ _ tm cs) =
      parenthesise (d > Open) $
        "case" <++> pretty tm <++> "of" <+> nest 2 (
        let punctuation = "{" :: (semi <$ fromMaybe [] (tail' [1..length cs])) in
        line <+> (vsep $ zipWith (<++>) punctuation (prettyPClause <$> cs) ++ ["}"]))
    prettyPrec d (PLocal _ _ sc) =
      parenthesise (d > Open) $ group $ align $ "let" <++> braces (angles (angles "definitions")) <+> line <+> "in" <++> pretty sc
    prettyPrec d (PUpdate _ fs) =
      parenthesise (d > Open) $ group $ "record" <++> braces (vsep $ punctuate comma (prettyPFieldUpdate <$> fs))
    prettyPrec d (PApp _ f a) =
      let catchall : Lazy Doc := prettyPrec Open f <++> prettyPrec App a in
      parenthesise (d >= App) $ group $ case f of
        PRef _ n => if isField (prettyNameRaw n) then prettyPrec Open a <++> prettyPrec App f else catchall
        _ => catchall
    prettyPrec d (PWithApp _ f a) = prettyPrec d f <++> pipe <++> prettyPrec d a
    prettyPrec d (PDelayed _ LInf ty) = parenthesise (d > Open) $ "Inf" <++> prettyPrec App ty
    prettyPrec d (PDelayed _ _ ty) = parenthesise (d > Open) $ "Lazy" <++> prettyPrec App ty
    prettyPrec d (PDelay _ tm) = parenthesise (d > Open) $ "Delay" <++> prettyPrec App tm
    prettyPrec d (PForce _ tm) = parenthesise (d > Open) $ "Force" <++> prettyPrec App tm
    prettyPrec d (PAutoApp _ f a) = parenthesise (d > Open) $ group $ prettyPrec Open f <++> "@" <+> braces (pretty a)
    prettyPrec d (PNamedApp _ f n (PRef _ a)) =
      parenthesise (d > Open) $ group $
        let rn = prettyNameRaw a in
        if n == rn then prettyPrec Open f <++> braces (pretty n)
                   else prettyPrec Open f <++> braces (pretty n <++> equals <++> pretty rn)
    prettyPrec d (PNamedApp _ f n a) =
      parenthesise (d > Open) $ group $ prettyPrec Open f <++> braces (pretty n <++> equals <++> prettyPrec d a)
    prettyPrec _ (PSearch {}) = "%search"
    prettyPrec d (PQuote _ tm) = parenthesise (d > Open) $ "`" <+> parens (pretty tm)
    prettyPrec d (PQuoteName _ n) = parenthesise (d > Open) $ "`" <+> braces (pretty n)
    prettyPrec d (PQuoteDecl _ _) = parenthesise (d > Open) $ "`" <+> brackets (angles (angles "declaration"))
    prettyPrec d (PUnquote _ tm) = parenthesise (d > Open) $ "~" <+> parens (pretty tm)
    prettyPrec _ (PPrimVal _ c) = pretty c
    prettyPrec _ (PHole _ n) = pretty (strCons '?' n.text)
    prettyPrec _ (PType _) = "Type"
    prettyPrec d (PAs _ _ n p) = pretty n <+> "@" <+> prettyPrec d p
    prettyPrec d (PDotted _ p) = dot <+> prettyPrec d p
    prettyPrec _ (PImplicit _) = "_"
    prettyPrec _ (PInfer _) = "?"
    prettyPrec d (POp _ (MkFCVal _ $ BindType nm left) op right) =
      group $ parens (prettyPrec d nm <++> ":" <++> pretty left) <++> prettyOp op.val.toName <++> pretty right
    prettyPrec d (POp _ (MkFCVal _ $ BindExpr nm left) op right) =
      group $ parens (prettyPrec d nm <++> "<-" <++> pretty left) <++> prettyOp op.val.toName <++> pretty right
    prettyPrec d (POp _ (MkFCVal _ $ BindExplicitType nm ty left) op right) =
      group $ parens (prettyPrec d nm <++> ":" <++> pretty ty <++> "<-" <++> pretty left) <++> prettyOp op.val.toName <++> pretty right
    prettyPrec _ (POp _ (MkFCVal _ $ NoBinder x) op y) =
      parenthesise (d >= App) $ group $ pretty x <++> prettyOp op.val.toName <++> pretty y
    prettyPrec d (PPrefixOp _ op x) = parenthesise (d > Open) $ prettyOp op.val.toName <+> pretty x
    prettyPrec _ (PSectionL _ op x) = parens (prettyOp op.val.toName <++> pretty x)
    prettyPrec _ (PSectionR _ x op) = parens (pretty x <++> prettyOp op.val.toName)
    prettyPrec d (PEq _ l r) = parenthesise (d > Open) $ prettyPrec Equal l <++> equals <++> prettyPrec Equal r
    prettyPrec _ (PBracketed _ tm) = parens (pretty tm)
    prettyPrec d (PString _ _ xs) = parenthesise (d > Open) $ hsep $ punctuate "++" (prettyPStr <$> xs)
    prettyPrec d (PMultiline _ _ _ xs) = "multiline" <++> parenthesise (d > Open) (hsep $ punctuate "++" (prettyPStr <$> concat xs))
    prettyPrec d (PDoBlock _ _ ds) = parenthesise (d > Open) $ group $ align $ hang 2 $ "do" <++> (vsep $ punctuate semi (prettyPDo <$> ds))
    prettyPrec d (PBang _ tm) = "!" <+> prettyPrec d tm
    prettyPrec _ (PIdiom _ Nothing tm) = enclose "[|" "|]" (pretty tm)
    prettyPrec _ (PIdiom _ (Just ns) tm) = enclose (pretty ns <+> ".[|") "|]" (pretty tm)
    prettyPrec _ (PList _ _ xs) = brackets (group $ align $ vsep $ punctuate comma (pretty . snd <$> xs))
    prettyPrec _ (PSnocList _ _ xs) = brackets {ldelim = "[<"} $ group $ align $ vsep $ punctuate comma $ pretty . snd <$> (xs <>> [])
    prettyPrec _ (PPair _ l r) = group $ parens (pretty l <+> comma <+> line <+> pretty r)
    prettyPrec _ (PDPair _ _ l (PImplicit _) r) = group $ parens (pretty l <++> "**" <+> line <+> pretty r)
    prettyPrec _ (PDPair _ _ l ty r) = group $ parens (pretty l <++> colon <++> pretty ty <++> "**" <+> line <+> pretty r)
    prettyPrec _ (PUnit _) = "()"
    prettyPrec d (PIfThenElse _ x t e) =
      parenthesise (d > Open) $ group $ align $ hang 2 $ vsep
        ["if" <++> pretty x, "then" <++> pretty t, "else" <++> pretty e]
    prettyPrec _ (PComprehension _ ret es) =
      group $ brackets (pretty (dePure ret) <++> pipe <++> vsep (punctuate comma (prettyPDo . deGuard <$> es)))
      where
        dePure : PTerm' nameT -> PTerm' nameT
        dePure tm@(PApp _ (PRef _ n) arg) = if dropNS (prettyNameRaw n) == knownUN Kpure then arg else tm
        dePure tm = tm

        deGuard : PDo' nameT -> PDo' nameT
        deGuard tm@(DoExp fc (PApp _ (PRef _ n) arg)) = if dropNS (prettyNameRaw n) == knownUN Kguard then DoExp fc arg else tm
        deGuard tm = tm
    prettyPrec d (PRewrite _ rule tm) = parenthesise (d > Open) $ group $ "rewrite" <++> pretty rule <+> line <+> "in" <++> pretty tm
    prettyPrec _ (PRange _ start Nothing end) = brackets (pretty start <++> ".." <++> pretty end)
    prettyPrec _ (PRange _ start (Just next) end) = brackets (pretty start <+> comma <++> pretty next <++> ".." <++> pretty end)
    prettyPrec _ (PRangeStream _ start Nothing) = brackets (pretty start <++> "..")
    prettyPrec _ (PRangeStream _ start (Just next)) = brackets (pretty start <+> comma <++> pretty next <++> "..")
    prettyPrec d (PUnifyLog _ _ tm) = prettyPrec d tm
    prettyPrec d (PPostfixApp _ rec fields) = parenthesise (d > Open) $ pretty rec <++> dot <+> concatWith (surround dot) (map (pretty . snd) fields)
    prettyPrec _ (PPostfixAppPartial _ fields) = parens (dot <+> concatWith (surround dot) (map (pretty . snd) fields))
    prettyPrec d (PWithUnambigNames _ ns rhs) = parenthesise (d > Open) $ group $ "with" <++> prettyList (map snd ns) <+> line <+> pretty rhs
    prettyPrec d (PRelocated _ tm) = prettyPrec d tm
