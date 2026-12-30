-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady and Idris 2 contributors
-- Copyright (c) 2026 Bjorn Pagen
||| POSIX file names. Only `'/'` separates components; lexical paths reject NUL.
module System.Path

import Data.List
import Data.List1
import Data.Maybe
import Data.SnocList
import Data.String

%default total

export infixl 5 </>, />
export infixr 7 <.>

public export
data Body = CurDir | ParentDir | Normal String

public export
record Path where
  constructor MkPath
  hasRoot : Bool
  body : SnocList Body
  hasTrailSep : Bool

export
Eq Body where
  CurDir == CurDir = True
  ParentDir == ParentDir = True
  Normal l == Normal r = l == r
  _ == _ = False

export
Eq Path where
  MkPath l1 l2 _ == MkPath r1 r2 _ = l1 == r1 && l2 == r2

export
Show Body where
  show CurDir = "."
  show ParentDir = ".."
  show (Normal n) = n

export
Show Path where
  show p =
    (if p.hasRoot then "/" else "")
      ++ fastConcat (intersperse "/" (map show (p.body <>> [])))
      ++ (if p.hasTrailSep then "/" else "")

export
parse : String -> Path
parse str = case unpack str of
    '/' :: cs => namesFrom True [<] [] cs
    cs => namesFrom False [<] [] cs
  where
    ended : Bool -> SnocList Body -> List Char -> SnocList Body
    ended root names run =
      if null run then names
      else case pack (reverse run) of
        ".." => names :< ParentDir
        "." => if isLin names && not root then [<CurDir] else names
        name => names :< Normal name

    namesFrom : Bool -> SnocList Body -> List Char -> List Char -> Path
    namesFrom root names run [] =
      MkPath root (ended root names run) (null run && isSnoc names)
    namesFrom root names run ('/' :: cs) =
      namesFrom root (ended root names run) [] cs
    namesFrom root names run (c :: cs) =
      namesFrom root names (c :: run) cs

normalize : Path -> Path
normalize (MkPath root names _) = MkPath root (walk names) False
  where
    walk : SnocList Body -> SnocList Body
    walk [<] = [<]
    walk (xs :< CurDir) = walk xs
    walk (xs :< ParentDir) = case walk xs of
      ys :< Normal _ => ys
      [<] => if root then [<] else [<ParentDir]
      ys => ys :< ParentDir
    walk (xs :< Normal n) = walk xs :< Normal n

export
cleanPath : String -> String
cleanPath = show . normalize . parse

export
data LexicalPath = MkLexicalPath String

export
lexicalPath : String -> Maybe LexicalPath
lexicalPath str =
  if any (== '\0') (unpack str) then Nothing else Just (MkLexicalPath (cleanPath str))

export
Eq LexicalPath where
  MkLexicalPath a == MkLexicalPath b = a == b

export
Show LexicalPath where
  show (MkLexicalPath text) = text

export
isAbsolute : String -> Bool
isAbsolute str = case strUncons str of
  Just ('/', _) => True
  _ => False

export
(/>) : (left : Path) -> (right : String) -> Path
(/>) left right =
  let r = parse right
  in if r.hasRoot then r
     else let rhs = case r.body <>> [] of
                      CurDir :: rest => if isSnoc left.body || left.hasRoot then rest else CurDir :: rest
                      xs => xs
              trail = if null rhs && isLin left.body && not left.hasRoot then False
                      else if null rhs then left.hasTrailSep else r.hasTrailSep
          in { body := left.body <>< rhs, hasTrailSep := trail } left

export
(</>) : (left : String) -> (right : String) -> String
(</>) left right = show (parse left /> right)

export
joinPath : List String -> String
joinPath xs = show (foldl (/>) (MkPath False [<] False) xs)

export
splitPath : String -> List String
splitPath str =
  let p = parse str
      segs = case p.body of
        [<] => []
        dir :< b => map show (dir <>> []) ++ [show (MkPath False [<b] p.hasTrailSep)]
  in if p.hasRoot then "/" :: segs else segs

export
splitParent : String -> Maybe (String, String)
splitParent path = case parse path of
  MkPath root (dir :< lastBody) trail =>
    Just (show (MkPath root dir False), show (MkPath False [<lastBody] trail))
  _ => Nothing

export
dropBase : (base : String) -> (target : String) -> Maybe String
dropBase base target =
  let MkPath bRoot bBody _ = parse base
      MkPath tRoot tBody tTrail = parse target
  in if bRoot /= tRoot then Nothing
     else do
       rest <- dropBody (bBody <>> []) (tBody <>> [])
       pure (show (MkPath False ([<] <>< rest) (tTrail && not (null rest))))
  where
    dropBody : List Body -> List Body -> Maybe (List Body)
    dropBody [] ys = Just ys
    dropBody (_ :: _) [] = Nothing
    dropBody (x :: xs) (y :: ys) = if x == y then dropBody xs ys else Nothing

findNormal : SnocList Body -> Maybe (SnocList Body, String)
findNormal (dir :< Normal n) = Just (dir, n)
findNormal (xs :< CurDir) = findNormal xs
findNormal _ = Nothing

export
fileName : String -> Maybe String
fileName = map snd . findNormal . body . parse

splitFileName : String -> (String, String)
splitFileName name = case break (== '.') (reverse (unpack name)) of
  (_, []) => (name, "")
  (_, ['.']) => (name, "")
  ([], _) => (name, "")
  (revExt, _ :: revStem) => (pack (reverse revStem), pack (reverse revExt))

export
(<.>) : String -> (extension : String) -> String
(<.>) path ext =
  let p = parse path
      stripped = pack (dropWhile (\ch => ch == '.' || isSpace ch) (unpack ext))
  in if any (\c => c == '/' || c == '\0') (unpack stripped) then path
     else case findNormal p.body of
       Nothing => path
       Just (base, name) =>
         let suffix = if stripped == "" then "" else "." ++ stripped
             comp = case fst (splitFileName name) ++ suffix of
                      "" => [<]
                      "." => if isSnoc base || p.hasRoot then [<] else [<CurDir]
                      ".." => [<ParentDir]
                      n => [<Normal n]
         in show (MkPath p.hasRoot (base ++ comp) False)

export
dropExtensions : String -> String
dropExtensions path = case parse path of
  MkPath root (dir :< Normal name) _ =>
    let base = case map pack (split (== '.') (unpack name)) of
                 "" ::: b :: _ => "." ++ b
                 b ::: _ => b
    in show (MkPath root (dir :< Normal base) False)
  _ => path
