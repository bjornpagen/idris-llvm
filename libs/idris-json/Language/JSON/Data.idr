-- SPDX-License-Identifier: BSD-3-Clause
-- Adapted from Idris 2 contrib, Language.JSON.Data.
-- Copyright (c) 2020 Edwin Brady, School of Computer Science, University of St Andrews
-- Copyright (c) 2026 Bjorn Pagen
module Language.JSON.Data

import Control.Monad.Identity
import Data.Bits
import Data.String

%default total

||| Object members keep their source order, including repeated names.
public export
data JSON
   = JNull
   | JBoolean Bool
   | JNumber Double
   | JString String
   | JArray (List JSON)
   | JObject (List (String, JSON))

%name JSON json

public export
Cast () JSON where
  cast () = JNull

public export
Cast Bool JSON where
  cast = JBoolean

public export
Cast Double JSON where
  cast = JNumber

public export
Cast String JSON where
  cast = JString

public export
Cast a JSON => Cast (List a) JSON where
  cast xs = JArray $ map cast xs

||| Look up the first member with this name.
public export
lookup : String -> JSON -> Maybe JSON
lookup key (JObject xs) = lookup key xs
lookup _ _ = Nothing

||| Change or remove the first matching member, or append a new member.
||| Other values are returned unchanged.
public export
update : (Maybe JSON -> Maybe JSON) -> String -> JSON -> JSON
update f key (JObject xs) = JObject (go xs)
  where
    go : List (String, JSON) -> List (String, JSON)
    go [] = maybe [] (\y => [(key, y)]) (f Nothing)
    go ((name, x) :: rest) =
      if name == key
        then maybe rest (\y => (name, y) :: rest) (f (Just x))
        else (name, x) :: go rest
update _ _ x = x

||| Visit children from left to right, then visit the rebuilt parent.
public export
traverseJSON : Monad m => (JSON -> m JSON) -> JSON -> m JSON
traverseJSON f (JArray xs) = items xs >>= f . JArray
  where
    items : List JSON -> m (List JSON)
    items [] = pure []
    items (x :: xs) = [| traverseJSON f x :: items xs |]
traverseJSON f (JObject xs) = fields xs >>= f . JObject
  where
    fields : List (String, JSON) -> m (List (String, JSON))
    fields [] = pure []
    fields ((k, x) :: xs) = [| map (k,) (traverseJSON f x) :: fields xs |]
traverseJSON f x = f x

||| Visit every node in postorder, discarding the result.
public export
traverseJSON_ : Monad m => (JSON -> m ()) -> JSON -> m ()
traverseJSON_ f x = ignore $ traverseJSON (\y => f y *> pure y) x

-- Sort only for equality. A stable sort keeps the relative order of
-- repeated names. The traversal has already ordered all child objects.
ordered : JSON -> JSON
ordered = runIdentity . traverseJSON (Id . order)
  where
    order : JSON -> JSON
    order (JObject xs) = JObject (sortBy (compare `on` fst) xs)
    order x = x

same : JSON -> JSON -> Bool
same JNull JNull = True
same (JBoolean x) (JBoolean y) = x == y
same (JNumber x) (JNumber y) = x == y
same (JString x) (JString y) = x == y
same (JArray xs) (JArray ys) = items xs ys
  where
    items : List JSON -> List JSON -> Bool
    items [] [] = True
    items (x :: xs) (y :: ys) = same x y && items xs ys
    items _ _ = False
same (JObject xs) (JObject ys) = fields xs ys
  where
    fields : List (String, JSON) -> List (String, JSON) -> Bool
    fields [] [] = True
    fields ((k, x) :: xs) ((l, y) :: ys) = k == l && same x y && fields xs ys
    fields _ _ = False
same _ _ = False

public export
Eq JSON where
  x == y = same (ordered x) (ordered y)

-- Each JSON Unicode escape carries exactly one UTF-16 code unit.
hex : Int -> Char
hex x = let n = x .&. 15 in chr (n + if n < 10 then 48 else 55)

unit : Int -> List Char -> List Char
unit x rest = '\\' :: 'u' :: hex (x `shiftR` 12) :: hex (x `shiftR` 8) ::
              hex (x `shiftR` 4) :: hex x :: rest

escape : Char -> List Char -> List Char
escape '\b' rest = '\\' :: 'b' :: rest
escape '\f' rest = '\\' :: 'f' :: rest
escape '\n' rest = '\\' :: 'n' :: rest
escape '\r' rest = '\\' :: 'r' :: rest
escape '\t' rest = '\\' :: 't' :: rest
escape '\\' rest = '\\' :: '\\' :: rest
escape '"'  rest = '\\' :: '"' :: rest
escape c rest =
  if c >= ' ' && c < '\127' then c :: rest
  else if c <= '\xffff' then unit (ord c) rest
  else let x = ord c - 0x10000 in
       unit (0xd800 + (x `shiftR` 10)) $ unit (0xdc00 + (x .&. 0x3ff)) rest

-- The constructor display uses Idris string escapes. Ask Show only for a
-- single escaped character, keeping its named controls without copying the
-- entire suffix at each step. A following digit or H can extend an escape.
idrisEscape : Char -> List Char -> List Char
idrisEscape c rest =
  if c >= ' ' && c < '\127' then escape c rest
  else let token = show (String.singleton c)
           body = substr 1 (minus (length token) 2) token
        in unpack body ++ protect rest
  where
    protect : List Char -> List Char
    protect [] = []
    protect (x :: xs) =
      if (c > '\127' && isDigit x) || (c == '\SO' && x == 'H')
        then '\\' :: '&' :: x :: xs
        else x :: xs

quoteWith : (Char -> List Char -> List Char) -> String -> String
quoteWith emit s = pack ('"' :: foldr emit ['"'] (unpack s))

-- Chez can append a precision field such as |1 to a subnormal Double.
-- Only the decimal part belongs in a JSON number.
decimal : Double -> String
decimal = pack . takeWhile (/= '|') . unpack . show

-- A child owns its leading line break. A closing bracket needs a line
-- break only when there were children.
data Layout = Compact | Lines Nat Nat | Constructors

child : Layout -> Layout
child (Lines n curr) = Lines n (curr + n)
child mode = mode

line : Layout -> List String -> List String
line (Lines _ curr) rest = "\n" :: replicate curr ' ' :: rest
line _ rest = rest

comma : Layout -> List a -> List String -> List String
comma _ [] rest = rest
comma Constructors _ rest = ", " :: rest
comma _ _ rest = "," :: rest

close : Layout -> List a -> String -> List String -> List String
close Constructors _ _ rest = "]" :: rest
close _ [] ender rest = ender :: rest
close mode _ ender rest = line mode (ender :: rest)

-- Emit into the tail of one sequence of fragments. Nested containers
-- never concatenate a growing string or copy the text of their children.
render : Layout -> JSON -> List String -> List String
render Constructors JNull rest = "JNull" :: rest
render Constructors (JBoolean b) rest = "JBoolean " :: show b :: rest
render Constructors (JNumber x) rest = "JNumber" :: showArg x :: rest
render Constructors (JString s) rest = "JString " :: quoteWith idrisEscape s :: rest
render _ JNull rest = "null" :: rest
render _ (JBoolean b) rest = (if b then "true" else "false") :: rest
render _ (JNumber x) rest = decimal x :: rest
render _ (JString s) rest = quoteWith escape s :: rest
render mode (JArray xs) rest = opener :: items (child mode) xs (close mode xs "]" rest)
  where
    opener : String
    opener = case mode of Constructors => "JArray ["
                          _ => "["
    items : Layout -> List JSON -> List String -> List String
    items _ [] tail = tail
    items m (x :: xs) tail = line m $ render m x $ comma m xs $ items m xs tail
render mode (JObject xs) rest = opener :: fields (child mode) xs (close mode xs "}" rest)
  where
    opener : String
    opener = case mode of Constructors => "JObject ["
                          _ => "{"
    fields : Layout -> List (String, JSON) -> List String -> List String
    fields _ [] tail = tail
    fields m ((k, x) :: xs) tail =
      let more = comma m xs (fields m xs tail) in
      case m of
        Constructors => "(" :: quoteWith idrisEscape k :: ", " :: render m x (")" :: more)
        Compact => quoteWith escape k :: ":" :: render m x more
        Lines _ _ => line m (quoteWith escape k :: ": " :: render m x more)

export
Show JSON where
  show x = fastConcat (render Compact x [])

export
[Idris] Show JSON where
  showPrec _ JNull = "JNull"
  showPrec d x = showParens (d >= App) $ fastConcat (render Constructors x [])

||| Indent by `n` spaces per level, starting at `curr` spaces.
export
format : {default 0 curr : Nat} -> (n : Nat) -> JSON -> String
format {curr} n x = fastConcat (replicate curr ' ' :: render (Lines n curr) x [])
