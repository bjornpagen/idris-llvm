-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Utils.Path

import Data.List
import Data.List1
import Data.SnocList

%default total

export infixl 5 </>
export infixr 7 <.>

-- Every target this compiler runs on and builds for reads a path with one
-- grammar: a name is any bytes but '/' and NUL, and '/' alone separates.
-- Upstream read every path with Windows's grammar too, on every platform,
-- asking the host's operating system at run time where it differed: a
-- backslash separated, a leading `x:` was a disk and a ':' or '?' ended the
-- path, so `/tmp/a:b` was read as `/tmp/a`. Here ':', '?' and '\\' are
-- ordinary characters of a name.

||| A single body in path.
public export
data Body
  =
  ||| Represents ".".
  CurDir |
  ||| Represents "..".
  ParentDir |
  ||| Directory or file.
  Normal String

||| A parsed file system path: an optional root and the names after it.
|||
||| Use the function `parse` to constructs a Path from String, and use the
||| function `show` to convert in reverse.
|||
||| Trailing separator is only used for display and is ignored when comparing
||| paths.
public export
record Path where
    constructor MkPath
    ||| Whether the path contains root.
    hasRoot : Bool
    ||| Path bodies, the last one at hand: a file name is changed, and a name
    ||| appended, without a walk over the directories before it.
    body : SnocList Body
    ||| Whether the path terminates with a separator.
    hasTrailSep : Bool

export
Eq Body where
  (==) CurDir CurDir = True
  (==) ParentDir ParentDir = True
  (==) (Normal l) (Normal r) = l == r
  (==) _ _ = False

export
Eq Path where
  (==) (MkPath l1 l2 _) (MkPath r1 r2 _) =
    l1 == r1 && l2 == r2

--------------------------------------------------------------------------------
-- Show
--------------------------------------------------------------------------------

export
Show Body where
  show CurDir = "."
  show ParentDir = ".."
  show (Normal normal) = normal

||| Displays the path, its names separated by '/'.
export
Show Path where
  show path = slash path.hasRoot ++ fastConcat (intersperse "/" (map show (path.body <>> [])))
                                ++ slash path.hasTrailSep
    where
      slash : Bool -> String
      slash present = if present then "/" else ""

--------------------------------------------------------------------------------
-- Parser
--------------------------------------------------------------------------------

-- Paths are parsed by hand, in one pass over their characters: every search
-- for a module's TTC parses some fifty, so a lexer and a grammar built from
-- combinators, which upstream used, were a tenth of elaboration.

||| Parses a String into Path.
|||
||| - Only '/' separates; every other character, ':', '?' and '\\' among
|||   them, is part of a name, and any characters in a name are allowed,
|||   e.g., glob like "/root/*";
||| - Repeated separators are ignored, therefore, "a/b" and "a//b" both have "a"
|||   and "b" as bodies.
||| - "." in the body are removed, unless they are at the beginning of the path.
|||   For example, "a/./b", "a/b/", "a/b/." and "a/b" will have "a" and "b" as
|||   bodies, and "./a/b" will starts with `CurDir`.
|||
||| ```idris example
||| parse "/usr/local/etc/*"
||| ```
export
parse : String -> Path
parse str = case unpack str of
    '/' :: cs => namesFrom True [<] [] cs
    cs => namesFrom False [<] [] cs
  where
    -- The names before a separator or the end, `run` the characters of the
    -- last of them, last first: none between two separators.
    ended : SnocList Body -> (run : List Char) -> SnocList Body
    ended names run = if all isSpace run then names else case pack (reverse run) of
      ".." => names :< ParentDir
      "." => if isLin names then [<CurDir] else names
      name => names :< Normal name

    namesFrom : (root : Bool) -> SnocList Body -> (run : List Char) -> List Char -> Path
    namesFrom root names run [] = MkPath root (ended names run) (null run && isSnoc names)
    namesFrom root names run (c :: cs)
        = if c == '/'
             then namesFrom root (ended names run) [] cs
             else namesFrom root names (c :: run) cs

--------------------------------------------------------------------------------
-- Utils
--------------------------------------------------------------------------------

-- The path with the name of its file changed, and one that names no file as
-- it is.
changeFileName : (String -> String) -> String -> String
changeFileName change path = case parse path of
  MkPath root (dir :< Normal name) _ => show (MkPath root (dir :< Normal (change name)) False)
  _ => path

-- A file name without its last extension.
stem : String -> String
stem name =
  case break (== '.') $ reverse $ unpack name of
    (_, []) => name
    (_, ['.']) => name
    (_, (dot :: revStem)) => pack $ reverse revStem

||| A file name without its extensions.
||| A leading dot is considered to be part of the basename.
||| ```
||| basename "Path.idr"           = "Path"
||| basename "file.latex.lidr"    = "file"
||| basename ".hidden.latex.lidr" = ".hidden"
||| ```
basename : String -> String
basename name = case map pack $ split (== '.') (unpack name) of
  ("" ::: base :: _) => "." ++ base
  (base ::: _) => base

--------------------------------------------------------------------------------
-- Methods
--------------------------------------------------------------------------------

||| Returns true if the path is absolute: it starts with the root.
export
isAbsolute : String -> Bool
isAbsolute = hasRoot . parse

||| Appends the right path to the left path.
|||
||| If the path on the right is absolute, it replaces the left path.
|||
||| ```idris example
||| "/usr" </> "local/etc" == "/usr/local/etc"
||| ```
export
(</>) : (left : String) -> (right : String) -> String
(</>) left right =
  let right = parse right
      left = parse left
  in show $ if right.hasRoot then right else { body $= (++ right.body), hasTrailSep := right.hasTrailSep } left

||| Joins path components, names or relative paths after the first, into one.
|||
||| ```idris example
||| joinPath ["/usr", "local/etc"] == "/usr/local/etc"
||| ```
export
joinPath : List String -> String
joinPath = fastConcat . intersperse "/"

||| The names of a path, without its root.
|||
||| ```idris example
||| splitPath "tmp/Foo.idr" == ["tmp", "Foo.idr"]
||| ```
export
splitPath : String -> List String
splitPath path = map show ((parse path).body <>> [])

||| Splits the path into parent and child.
|||
||| ```idris example
||| splitParent "/usr/local/etc" == Just ("/usr/local", "etc")
||| ```
export
splitParent : String -> Maybe (String, String)
splitParent path = case parse path of
  MkPath root (dir :< name) trailSep =>
    Just (show (MkPath root dir False), show (MkPath False [<name] trailSep))
  _ => Nothing

||| Returns a path that, when appended to base, yields target.
|||
||| Returns Nothing if the base is not a prefix of the target.
export
dropBase : (base : String) -> (target : String) -> Maybe String
dropBase base target =
  do
    let MkPath baseRoot baseBody _ = parse base
    let MkPath targetRoot targetBody targetTrialSep = parse target
    if baseRoot == targetRoot then Just () else Nothing
    body <- dropBody (baseBody <>> []) (targetBody <>> [])
    pure $ show $ MkPath False ([<] <>< body) targetTrialSep
  where
    dropBody : (base : List Body) -> (target : List Body) -> Maybe (List Body)
    dropBody [] ys = Just ys
    dropBody xs [] = Nothing
    dropBody (x::xs) (y::ys) = if x == y then dropBody xs ys else Nothing

||| Gives the path's file name the extension, which is written without its
||| dot, in place of its last one. If there is no file name, the path will not
||| change.
|||
||| ```idris example
||| "/tmp/Foo" <.> "idr" == "/tmp/Foo.idr"
||| ```
export
(<.>) : String -> (extension : String) -> String
(<.>) path ext = changeFileName (\name => stem name ++ "." ++ ext) path

||| Drops all of the extensions of a path.
||| ```idris example
||| "/tmp/Foo.lidr.md" == "/tmp/Foo"
export
dropExtensions : String -> String
dropExtensions = changeFileName basename
