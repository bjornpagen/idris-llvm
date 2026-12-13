-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Bench.Report

import Data.List
import Data.Maybe
import Data.String
import Language.JSON
import System.File

%default total

field : String -> JSON -> JSON
field key = fromMaybe JNull . Language.JSON.Data.lookup key

text : String -> JSON -> String
text key obj = case field key obj of
  JString s => s
  _ => ""

number : String -> JSON -> Maybe Double
number key obj = case field key obj of
  JNumber n => if n >= 0 then Just n else Nothing
  _ => Nothing

data Result = Missing | Failed String | Measured Double JSON

result : JSON -> Result
result obj = case text "status" obj of
  "ok" => case (field "exact_match" obj, number "median_ms" obj) of
            (JBoolean False, _) => Failed "Output mismatch"
            (_, Just ms) => Measured ms obj
            _ => Failed "Missing median"
  "" => Failed "Missing status"
  status => Failed (trim (status ++ " " ++ text "error" obj))

record Row where
  constructor Program
  name : String
  category : String
  official : Bool
  results : List (String, Result)

row : JSON -> Maybe Row
row obj = do
  JString name <- pure (field "name" obj) | _ => Nothing
  JObject entries <- pure (field "results" obj) | _ => Nothing
  guard (not (null name))
  let category = text "category" obj
  let official = case field "is_official" obj of
        JBoolean b => b
        _ => category == "official"
  pure (Program name category official (map (mapSnd result) entries))

get : String -> Row -> Result
get cid r = fromMaybe Missing (lookup cid r.results)

passed : Result -> Bool
passed (Measured _ _) = True
passed _ = False

-- When C is present, both units of a comparison must have matched its stdout.
paired : String -> Row -> Maybe JSON
paired cid r = do
  Measured _ cell <- pure (get cid r) | _ => Nothing
  case get "c" r of
    Missing => pure cell
    Failed _ => Nothing
    Measured _ _ => if cid == "c" || field "exact_match" cell == JBoolean True
                       then Just cell else Nothing

-- Work in log space. Zero and absent samples don't define a ratio.
geomean : String -> String -> List Row -> String
geomean key cid rows = case mapMaybe pair rows of
  [] => "—"
  values => let n = length values
                x = exp (sum values / cast n)
                rounded = floor (1000 * x + 0.5) / 1000
             in show (if rounded == 0 then x else rounded) ++ "× (" ++ show n ++ ")"
  where
    pair : Row -> Maybe Double
    pair r = do
      ours <- paired "idris-llvm" r >>= number key
      other <- paired cid r >>= number key
      guard (ours > 0 && other > 0)
      pure (log ours - log other)

record Table where
  constructor Grid
  headings : List String
  rows : List (List String)

summary : List String -> List Row -> Table
summary ids rows = Grid ["Group","Compiler","Completed","Time ratio (pairs)","Memory ratio (pairs)"]
  (group "All" rows ++ part "Official" (filter official rows) ++ part "Unofficial" (filter (not . official) rows))
  where
    group : String -> List Row -> List (List String)
    group label rs = map (\cid =>
      let count = length (filter (passed . get cid) rs)
          ratios = if cid == "idris-llvm" then ["—","—"]
                   else map (\key => geomean key cid rs) ["median_ms","peak_mem_kib"]
       in [label,cid,show count ++ "/" ++ show (length rs)] ++ ratios) ids
    part : String -> List Row -> List (List String)
    part label rs = if null rs || length rs == length rows then [] else group label rs

details : List String -> List Row -> Table
details ids rows = Grid ["Program","Category","Compiler","Status","Median ms","Peak KiB","Binary KiB","Build ms","Matches C"]
  [ [r.name,r.category,cid] ++ cells (get cid r) | r <- rows, cid <- ids ]
  where
    cells : Result -> List String
    cells Missing = "Missing" :: replicate 5 "—"
    cells (Failed reason) = reason :: replicate 5 "—"
    cells (Measured ms obj) =
      let exact = case field "exact_match" obj of
            JBoolean True => "Yes"
            _ => "—"
          metrics = map (\key => maybe "—" show (number key obj)) ["peak_mem_kib","binary_kib","compile_ms"]
       in ["ok",show ms] ++ metrics ++ [exact]

htmlChar : Char -> String
htmlChar '&' = "&amp;"
htmlChar '<' = "&lt;"
htmlChar '>' = "&gt;"
htmlChar '"' = "&quot;"
htmlChar '\'' = "&#39;"
htmlChar c = singleton c

html : String -> String
html = fastConcat . map htmlChar . unpack

md : String -> String
md = fastConcat . map esc . unpack
  where
    esc : Char -> String
    esc c = if isSpace c then " " else
            if elem c (unpack "\\|`*_[]~") then pack ['\\',c] else htmlChar c

markdown : Table -> String
markdown t = fastUnlines (line t.headings :: line (map (const "---") t.headings) :: map line t.rows)
  where
    line : List String -> String
    line xs = "| " ++ joinBy " | " (map md xs) ++ " |"

table : Table -> String
table t = "<table><thead>" ++ line "th" t.headings ++ "</thead><tbody>" ++
          fastUnlines (map (line "td") t.rows) ++ "</tbody></table>"
  where
    line : String -> List String -> String
    line tag xs = "<tr>" ++ fastConcat (map (\x => "<" ++ tag ++ ">" ++ html x ++ "</" ++ tag ++ ">") xs) ++ "</tr>"

document : JSON -> Maybe (String, String)
document obj = do
  JArray programs <- pure (field "benchmarks" obj) | _ => Nothing
  rs <- traverse row programs
  let prov = field "provenance" obj
  let declared = case field "compilers" prov of
        JArray cs => mapMaybe (\case JString c => Just c; _ => Nothing) cs
        _ => []
  let ids = nub (declared ++ concatMap (map fst . results) rs)
  guard (not (null rs || null ids))
  let meta = joinBy " · " (filter (/= "") (map (\key => text key prov)
             ["timestamp_utc","git_revision","os","cpu","memory_metric"]))
  let note = "Ratios are geometric means of idris-llvm divided by the listed compiler. Only successful pairs with positive samples count."
  let totals = summary ids rs
  let runs = details ids rs
  let stdout = fastUnlines ["# Benchmarks","",md meta,"",note,"",markdown totals,markdown runs]
  let page = fastUnlines
        ["<!doctype html><html lang=en><meta charset=utf-8><title>Benchmarks</title>",
         "<style>body{font:15px system-ui;margin:2em}table{border-collapse:collapse;margin:1em 0}th,td{padding:.4em .7em;border-bottom:1px solid #bbb;text-align:left}pre,td{white-space:pre-wrap;overflow-wrap:anywhere}</style>",
         "<h1>Benchmarks</h1><p>" ++ html meta ++ "</p><p>" ++ note ++ "</p>",table totals,table runs,
         "<details><summary>Provenance</summary><pre>" ++ html (format 2 prov) ++ "</pre></details></html>"]
  pure (stdout,page)

export covering
render : String -> String -> IO Bool
render src dst = do
  Right raw <- readFile src | Left e => fail (src ++ " " ++ show e)
  Just obj <- pure (Language.JSON.parse raw) | Nothing => fail ("Invalid JSON in " ++ src)
  Just (markdown,page) <- pure (document obj) | Nothing => fail ("Invalid or empty benchmark results in " ++ src)
  Right () <- writeFile dst page | Left e => fail (dst ++ " " ++ show e)
  putStr markdown
  pure True
  where
    fail : String -> IO Bool
    fail msg = do ignore (fPutStrLn stderr msg)
                  pure False
