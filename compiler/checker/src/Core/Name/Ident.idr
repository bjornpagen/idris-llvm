-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| An identifier, interned: a session holds one table of every text it has
||| met as an identifier, each once, at its own id, so two identifiers are
||| equal exactly when their ids are, and ordered as their ids are, and
||| nothing compares their text to decide either. The text is the
||| identifier's own, kept with its id for printing: it is the one string
||| the table holds, not a copy of it. What must not depend on the session,
||| a file's order or a message's, is in the order of the text
||| (`contentOrder`), at the one place it is written.
|||
||| Only the table makes an identifier, so none holds an id the table gives
||| another text. Its first ids are the known vocabulary's
||| (`Core.Name.Known`), each at its ordinal: an identifier the compiler's
||| code spells is a constant, `known k`, and never needs the table.
module Core.Name.Ident

import public Core.Name.Known

import Libraries.Data.StringMap
import Libraries.Text.PrettyPrint.Prettyprinter

import Array
import Decidable.Equality

%default total

export
record Ident where
  constructor MkIdent
  index : Int
  spelled : String
  lexical : IdentClass

||| How the identifier is spelled, for a human.
export
(.text) : Ident -> String
(.text) i = i.spelled

||| The identifier's id in its session's table: what a writer of a file
||| numbers its identifiers by.
export
identId : Ident -> Int
identId i = i.index

||| The class the identifier's text gives it (an operator, a lowercase or
||| an uppercase word, or another), read once, where the text became an
||| identifier.
export
identClass : Ident -> IdentClass
identClass i = i.lexical

-- The class a text gives the identifier it spells, by its first character.
classOf : String -> IdentClass
classOf s = case unpack (substr 0 1 s) of
  c :: _ => initialClass c
  [] => Other

export
Eq Ident where
  a == b = a.index == b.index

||| Two identifiers are one exactly when their ids are, with the evidence: a
||| reader that keeps what it computed of a term, and whose result's type
||| names the term, needs the evidence that a term it meets again is that
||| term. The ids decide. The evidence is of the whole record, so two of one
||| id have their texts and classes read too, which by the table are one
||| text and its class: the table's invariant is no type, and evidence of it
||| would be asserted.
export
DecEq Ident where
  decEq (MkIdent i s c) (MkIdent i' s' c') = case decEq i i' of
    Yes Refl => case decEq s s' of
      Yes Refl => case decEq c c' of
        Yes Refl => Yes Refl
        No differ => No (\Refl => differ Refl)
      No differ => No (\Refl => differ Refl)
    No differ => No (\Refl => differ Refl)

||| An order of identifiers, and of what is made of them, by their texts:
||| the same in every session, whichever identifier the session met first.
||| A file is written in it, and a message lists in it, where what is
||| written must be of the content alone; everywhere else the order is the
||| ids' (`Ord`).
public export
interface ContentOrder a where
  contentOrder : a -> a -> Ordering

||| Which order of identifiers a structure of them is ordered over: the ids'
||| (`Ord`, the session's) or the texts' (`contentOrder`). One structure
||| serves both orders, given this; a comparison of identifiers it makes is
||| first-order, so no step allocates (a comparator passed as a function is
||| applied one argument at a time on the Chez host, a closure per step).
public export
data IdentOrder = ById | ByText

||| Two identifiers in an order. By the text, one id is one text, so two
||| identifiers of one id are one, their texts unread.
export
compareIdentsBy : IdentOrder -> Ident -> Ident -> Ordering
compareIdentsBy ById a b = compare a.index b.index
compareIdentsBy ByText a b = if a.index == b.index then EQ else compare a.spelled b.spelled

||| Two lists of identifiers in an order of identifiers: the first pair that
||| differ decides, and a list comes before a longer one it begins.
export
compareIdentListsBy : IdentOrder -> List Ident -> List Ident -> Ordering
compareIdentListsBy o [] [] = EQ
compareIdentListsBy o [] (_ :: _) = LT
compareIdentListsBy o (_ :: _) [] = GT
compareIdentListsBy o (x :: xs) (y :: ys) = case compareIdentsBy o x y of
  EQ => compareIdentListsBy o xs ys
  r => r

||| Two identifiers in the order of their ids: the order of every map and
||| sort keyed by identifiers in a session, each step a comparison of two
||| numbers.
export
Ord Ident where
  compare a b = compareIdentsBy ById a b

export
ContentOrder Ident where
  contentOrder a b = compareIdentsBy ByText a b

export
ContentOrder (List Ident) where
  contentOrder xs ys = compareIdentListsBy ByText xs ys

export
Show Ident where
  show = spelled

export
Pretty Void Ident where
  pretty = pretty . spelled

||| The known identifier: its ordinal is its id in every session's table.
export
known : Known -> Ident
known k = MkIdent (ordinal k) (spelling k) (knownClass k)

||| Which known identifier this is, if it is one.
export
knownOf : Ident -> Maybe Known
knownOf i = fromOrdinal i.index

||| Every identifier the session has met, by its text, and the id the next
||| new text gets.
export
record Idents where
  constructor MkIdents
  byText : StringMap Ident
  next : Int

||| The table of a new session: the known vocabulary, each identifier at its
||| ordinal, and every later text at an id after them. The ordinals and
||| their inverse are printed from one list, numbered from zero to under
||| `knownCount`, so walking the ids under it seeds every known identifier.
export
seeded : Idents
seeded = MkIdents (seed (cast knownCount) empty) knownCount
  where
    seed : Nat -> StringMap Ident -> StringMap Ident
    seed Z m = m
    seed (S n) m
        = seed n $ case fromOrdinal (cast n) of
                        Just k => insert (spelling k) (known k) m
                        Nothing => m

||| The identifier spelled so: the table's, or a new one at the next id,
||| with the table that holds it.
export
internIn : String -> Idents -> (Ident, Idents)
internIn s t
    = case lookup s t.byText of
           Just i => (i, t)
           Nothing => let i = MkIdent t.next s (classOf s) in
                          (i, MkIdents (insert s i t.byText) (t.next + 1))

||| The label of a session's table of identifiers.
export
data Interned : Type where

||| A TTC's identifiers as a reader holds them: each text the file holds,
||| interned once when the file is read, at its number in the file. Every
||| identifier the file's terms hold is read back as that number.
export
record Spellings where
  constructor MkSpellings
  count : Nat
  idents : Vector count Ident

||| The identifiers of a file read in order, numbered from zero.
export
spellingsOf : List Ident -> Spellings
spellingsOf xs = MkSpellings (length xs) (fromList xs)

||| No identifiers: what a reader holds before a file's table, where the
||| file holds no identifier.
export
noSpellings : Spellings
noSpellings = spellingsOf []

||| The identifier at a number of the file, when the file has one there.
export
identAt : Spellings -> Nat -> Maybe Ident
identAt sp i = (\f => sp.idents !! [<f]) <$> checkIndex sp.count i
