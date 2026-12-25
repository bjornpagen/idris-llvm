-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Text.PrettyPrint.Prettyprinter.Doc

import Data.List
import public Data.List1
import Data.String
import Libraries.Data.String.Extra

%default total

||| A document annotated with values of `ann`. Every document is printed at
||| an unbounded width, so that its text is the same on any terminal: there
||| is one layout of it, and no choice left for the printer.
export
data Doc : Type -> Type where
  Empty : Doc ann
  Text : String -> Doc ann                    -- Invariant: not empty and no '\n'
  Line : Doc ann
  ||| The first where lines are kept, the second where a `group` joins them.
  FlatAlt : (kept, joined : Doc ann) -> Doc ann
  Cat : Doc ann -> Doc ann -> Doc ann
  Nest : (i : Int) -> Doc ann -> Doc ann
  ||| A document whose nesting level is the column it starts at.
  Align : Doc ann -> Doc ann
  ||| A document printed with its lines joined.
  Joined : Doc ann -> Doc ann
  Annotated : ann -> Doc ann -> Doc ann

export
Semigroup (Doc ann) where
  (<+>) = Cat

export
Monoid (Doc ann) where
  neutral = Empty

||| Lays out a document with the current nesting level increased by `i`.
export
nest : Int -> Doc ann -> Doc ann
nest 0 x = x
nest i x = Nest i x

||| Lays out a document with the nesting level set to the current column.
export
align : Doc ann -> Doc ann
align = Align

||| Lays out a document with a nesting level set to the current column plus `i`.
||| Negative values are allowed, and decrease the nesting level accordingly.
export
hang : Int -> Doc ann -> Doc ann
hang i d = align (nest i d)

blanks : Int -> String
blanks n = String.replicate (integerToNat $ cast n) ' '

||| Insert a number of spaces.
export
spaces : Int -> Doc ann
spaces n = if n <= 0 then Empty else Text (blanks n)

||| Indents a document with `i` spaces, starting from the current cursor position.
export
indent : Int -> Doc ann -> Doc ann
indent i d = hang i (spaces i <+> d)

export infixr 6 <++>
||| Concatenates two documents with a space in between.
export
(<++>) : Doc ann -> Doc ann -> Doc ann
Empty <++> y = y
x <++> Empty = x
x <++> y = x <+> Text " " <+> y

||| The empty document behaves like `pretty ""`, so it has a height of 1.
export
emptyDoc : Doc ann
emptyDoc = Empty

||| A line break, even when grouped.
export
hardline : Doc ann
hardline = Line

-- Whether a `hardline` keeps the document's lines from being joined. One
-- in an aligned document does not: it is dropped when the lines are joined.
keepsLines : Doc ann -> Bool
keepsLines Line = True
keepsLines (Cat x y) = keepsLines x || keepsLines y
keepsLines (Nest _ x) = keepsLines x
keepsLines (Annotated _ x) = keepsLines x
keepsLines _ = False

||| Lays out a document on a single line by joining the lines it contains;
||| if it has a `hardline`, the document is laid out without changes.
export
group : Doc ann -> Doc ann
group Empty = Empty
group x = if keepsLines x then x else Joined x

||| Advances to the next line and indents to the current nesting level.
export
line : Doc ann
line = FlatAlt Line (Text " ")

||| Concatenate all documents element-wise with a binary function.
export
concatWith : (Doc ann -> Doc ann -> Doc ann) -> List (Doc ann) -> Doc ann
concatWith f [] = neutral
concatWith f (x :: xs) = foldl f x xs

||| Concatenates all documents horizontally with `(<++>)`.
export
hsep : List (Doc ann) -> Doc ann
hsep = concatWith (<++>)

||| Concatenates all documents above each other. If a `group` undoes the line breaks,
||| the documents are separated with a space instead.
export
vsep : List (Doc ann) -> Doc ann
vsep = concatWith (\x, y => x <+> line <+> y)

||| Concatenates all documents horizontally with `(<+>)`.
export
hcat : List (Doc ann) -> Doc ann
hcat = concatWith (<+>)

||| Vertically concatenates the documents. If it is grouped, the line breaks are removed.
export
vcat : List (Doc ann) -> Doc ann
vcat = concatWith (\x, y => x <+> FlatAlt Line Empty <+> y)

||| Appends `p` to all but the last document.
export
punctuate : Doc ann -> List (Doc ann) -> List (Doc ann)
punctuate _ [] = []
punctuate _ [d] = [d]
punctuate p (d :: ds) = (d <+> p) :: punctuate p ds

||| Encloses the document between two other documents using `(<+>)`.
export
enclose : Doc ann -> Doc ann -> Doc ann -> Doc ann
enclose l r x = l <+> x <+> r

||| Reordering of `encloses`.
||| Example: concatWith (surround (pretty ".")) [pretty "Text", pretty "PrettyPrint", pretty "Doc"]
|||          Text.PrettyPrint.Doc
export
surround : Doc ann -> Doc ann -> Doc ann -> Doc ann
surround x l r = l <+> x <+> r

||| Adds an annotation to a document.
export
annotate : ann -> Doc ann -> Doc ann
annotate = Annotated

||| Changes the annotations of a document.
export
reAnnotate : (ann -> ann') -> Doc ann -> Doc ann'
reAnnotate re Empty = Empty
reAnnotate re (Text t) = Text t
reAnnotate re Line = Line
reAnnotate re (FlatAlt x y) = FlatAlt (reAnnotate re x) (reAnnotate re y)
reAnnotate re (Cat x y) = Cat (reAnnotate re x) (reAnnotate re y)
reAnnotate re (Nest i x) = Nest i (reAnnotate re x)
reAnnotate re (Align x) = Align (reAnnotate re x)
reAnnotate re (Joined x) = Joined (reAnnotate re x)
reAnnotate re (Annotated ann x) = Annotated (re ann) (reAnnotate re x)

||| Overloaded conversion to `Doc`.
||| @ ann is the type of annotations
||| @ a   is the type of things that can be prettified
||| We declare that only `a` is relevant when looking for an implementation
|||
||| Pro tips:
||| 1. use `prettyBy` if a subprinter uses a different type of annotations
||| 2. use a variable `ann` rather than `Void` if no annnotation is needed
|||    (to avoid needless calls to `prettyBy absurd`)
public export
interface Pretty ann a | a where
  pretty : a -> Doc ann
  pretty x = prettyPrec Open x

  prettyPrec : Prec -> a -> Doc ann
  prettyPrec _ x = pretty x

||| Sometimes we want to call a subprinter that uses a different annotation
||| type. That's fine as long as we know how to embed such annotations into
||| the target ones.
||| @ ann1 is the type of annotations used by the subprinter
||| @ ann2 is the type of annotations used in the current document
||| @ inj  explains how to inject the first into the second
export
prettyBy : Pretty ann1 a => (inj : ann1 -> ann2) -> a -> Doc ann2
prettyBy inj a = reAnnotate inj (pretty a)

||| Sometimes we want to use a document that uses no annotation whatsoever.
export
Cast (Doc Void) (Doc ann) where
  cast = reAnnotate absurd

||| Sometimes we want to call a subprinter that uses no annotation whatsoever.
export
pretty0 : Pretty Void a => a -> Doc ann
pretty0 = prettyBy absurd

export
Pretty Void String where
  pretty str = let str' = if "\n" `isSuffixOf` str then dropLast 1 str else str in
                   vsep $ map (\ l => if l == "" then Empty else Text l) $ lines str'

export
byShow : Show a => a -> Doc ann
byShow = pretty0 . show

export
FromString (Doc ann) where
  fromString = pretty0

export
commaSep : List (Doc ann) -> Doc ann
commaSep = concatWith (\x, y => x <+> pretty0 "," <++> y)

||| The documents in brackets, separated by commas: on one line, or each on
||| its own where one of them has a `hardline`.
export
prettyList : Pretty ann a => List a -> Doc ann
prettyList [] = Text "[]"
prettyList (x :: xs) = align $ group $
  vcat (FlatAlt (Text "[ ") (Text "[") <+> pretty x :: map (\y => Text ", " <+> pretty y) xs)
    <+> FlatAlt (Text " ]") (Text "]")

export
Pretty Void Char where
  pretty '\n' = line
  pretty c = Text (singleton c)

------------------------------------------------------------------------
-- Turn the document into a string
------------------------------------------------------------------------

-- What is printed so far, the column it ends at, and the indentation still
-- owed at the start of a line. The first text of a line pays it, so a line
-- without text has no trailing spaces.
record Printed where
  constructor MkPrinted
  text : SnocList String
  column, owed : Int

print : (joined : Bool) -> (nesting : Int) -> Doc ann -> Printed -> Printed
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
print joined i (Annotated _ x) out = print joined i x out

export
Show (Doc ann) where
  show doc = fastConcat ((print False 0 doc (MkPrinted [<] 0 0)).text <>> [])
