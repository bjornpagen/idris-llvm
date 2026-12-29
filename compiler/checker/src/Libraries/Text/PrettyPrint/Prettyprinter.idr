-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
||| Unannotated unbounded-width document layout (single layout per document).
module Libraries.Text.PrettyPrint.Prettyprinter

import Data.List
import public Data.List1
import Data.String

%default total

||| A document printed at an unbounded width so its text has one canonical
||| layout on every terminal.
export
data Doc : Type where
  Empty : Doc
  Text : String -> Doc -- Invariant: not empty and no '\n'
  Line : Doc
  ||| The first where lines are kept, the second where a `group` joins them.
  FlatAlt : (kept, joined : Doc) -> Doc
  Cat : Doc -> Doc -> Doc
  Nest : (i : Int) -> Doc -> Doc
  ||| A document whose nesting level is the column it starts at.
  Align : Doc -> Doc
  ||| A document printed with its lines joined.
  Joined : Doc -> Doc

export
Semigroup Doc where
  (<+>) = Cat

export
Monoid Doc where
  neutral = Empty

export
nest : Int -> Doc -> Doc
nest 0 x = x
nest i x = Nest i x

export
align : Doc -> Doc
align = Align

export
hang : Int -> Doc -> Doc
hang i d = align (nest i d)

blanks : Int -> String
blanks n = String.replicate (integerToNat $ cast n) ' '

export
spaces : Int -> Doc
spaces n = if n <= 0 then Empty else Text (blanks n)

export
indent : Int -> Doc -> Doc
indent i d = hang i (spaces i <+> d)

export infixr 6 <++>
export
(<++>) : Doc -> Doc -> Doc
Empty <++> y = y
x <++> Empty = x
x <++> y = x <+> Text " " <+> y

export
emptyDoc : Doc
emptyDoc = Empty

export
hardline : Doc
hardline = Line

keepsLines : Doc -> Bool
keepsLines Line = True
keepsLines (Cat x y) = keepsLines x || keepsLines y
keepsLines (Nest _ x) = keepsLines x
keepsLines _ = False

export
group : Doc -> Doc
group Empty = Empty
group x = if keepsLines x then x else Joined x

export
line : Doc
line = FlatAlt Line (Text " ")

export
concatWith : (Doc -> Doc -> Doc) -> List Doc -> Doc
concatWith _ [] = neutral
concatWith f (x :: xs) = foldl f x xs

export
hsep : List Doc -> Doc
hsep = concatWith (<++>)

export
vsep : List Doc -> Doc
vsep = concatWith (\x, y => x <+> line <+> y)

export
hcat : List Doc -> Doc
hcat = concatWith (<+>)

export
vcat : List Doc -> Doc
vcat = concatWith (\x, y => x <+> FlatAlt Line Empty <+> y)

export
punctuate : Doc -> List Doc -> List Doc
punctuate _ [] = []
punctuate _ [d] = [d]
punctuate p (d :: ds) = (d <+> p) :: punctuate p ds

export
enclose : Doc -> Doc -> Doc -> Doc
enclose l r x = l <+> x <+> r

export
surround : Doc -> Doc -> Doc -> Doc
surround x l r = l <+> x <+> r

public export
interface Pretty a where
  pretty : a -> Doc
  pretty x = prettyPrec Open x

  prettyPrec : Prec -> a -> Doc
  prettyPrec _ x = pretty x

export
Pretty String where
  pretty str =
    let str' = if "\n" `isSuffixOf` str then substr 0 (length str `minus` 1) str else str in
    vsep $ map (\l => if l == "" then Empty else Text l) $ lines str'

export
Pretty Char where
  pretty '\n' = line
  pretty c = Text (singleton c)

export
byShow : Show a => a -> Doc
byShow = pretty . show

export
FromString Doc where
  fromString = pretty

export
reflow : String -> Doc
reflow = pretty . unwords . words

export
commaSep : List Doc -> Doc
commaSep = concatWith (\x, y => x <+> Text "," <++> y)

export
prettyList : Pretty a => List a -> Doc
prettyList [] = Text "[]"
prettyList (x :: xs) = align $ group $
  vcat (FlatAlt (Text "[ ") (Text "[") <+> pretty x :: map (\y => Text ", " <+> pretty y) xs)
    <+> FlatAlt (Text " ]") (Text "]")

------------------------------------------------------------------------
-- Symbols
------------------------------------------------------------------------

export dquote    : Doc; dquote    = Text "\""
export lparen    : Doc; lparen    = Text "("
export rparen    : Doc; rparen    = Text ")"
export semi      : Doc; semi      = Text ";"
export colon     : Doc; colon     = Text ":"
export comma     : Doc; comma     = Text ","
export space     : Doc; space     = Text " "
export dot       : Doc; dot       = Text "."
export slash     : Doc; slash     = Text "/"
export backslash : Doc; backslash = Text "\\"
export equals    : Doc; equals    = Text "="
export pipe      : Doc; pipe      = Text "|"

export
parens : Doc -> Doc
parens = enclose lparen rparen

export
parenthesise : Bool -> Doc -> Doc
parenthesise b = if b then parens else id

export
angles : Doc -> Doc
angles = enclose (Text "<") (Text ">")

export
brackets : {default (Text "[") ldelim : Doc} ->
           {default (Text "]") rdelim : Doc} ->
           Doc -> Doc
brackets {ldelim, rdelim} = enclose ldelim rdelim

export
braces : Doc -> Doc
braces = enclose (Text "{") (Text "}")

------------------------------------------------------------------------
-- Layout
------------------------------------------------------------------------

record Printed where
  constructor MkPrinted
  text : SnocList String
  column, owed : Int

print : (joined : Bool) -> (nesting : Int) -> Doc -> Printed -> Printed
print _ _ Empty out = out
print _ _ (Text t) (MkPrinted text column owed)
    = MkPrinted (text :< blanks owed :< t) (column + cast (length t)) 0
print True _ Line out = out
print False i Line out = MkPrinted (out.text :< "\n") i i
print True i (FlatAlt _ y) out = print True i y out
print False i (FlatAlt x _) out = print False i x out
print joined i (Cat x y) out = print joined i y (print joined i x out)
print joined i (Nest j x) out = print joined (i + j) x out
print joined _ (Align x) out = print joined out.column x out
print _ i (Joined x) out = print True i x out

export
Show Doc where
  show doc = fastConcat ((print False 0 doc (MkPrinted [<] 0 0)).text <>> [])
