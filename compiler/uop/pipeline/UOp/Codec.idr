-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Human-readable `.uir` printer using single-source names from `UOp.Op`.
module UOp.Codec

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Literal
import UOp.Types

%default total

export
hexDigits : Nat -> Bits64 -> List Char -> List Char
hexDigits Z _ acc = acc
hexDigits (S k) x acc =
  let d : Int = cast (x .&. 15)
      c = chr (if d < 10 then ord '0' + d else ord 'a' + d - 10)
  in hexDigits k (shiftR x 4) (c :: acc)

escapeChar : List Char -> Char -> List Char
escapeChar cs '\\' = '\\' :: '\\' :: cs
escapeChar cs '"'  = '\\' :: '"' :: cs
escapeChar cs '\n' = '\\' :: 'n' :: cs
escapeChar cs '\r' = '\\' :: 'r' :: cs
escapeChar cs '\t' = '\\' :: 't' :: cs
escapeChar cs '\a' = '\\' :: 'a' :: cs
escapeChar cs '\b' = '\\' :: 'b' :: cs
escapeChar cs '\f' = '\\' :: 'f' :: cs
escapeChar cs '\v' = '\\' :: 'v' :: cs
escapeChar cs '\0' = '\\' :: '0' :: cs
escapeChar cs c =
  let cp = ord c
  in if cp < 32 || (cp >= 127 && cp <= 159)
       then '\\' :: 'x' :: hexDigits 2 (cast cp) cs
       else if cp == 0x2028 || cp == 0x2029
         then '\\' :: 'u' :: hexDigits 4 (cast cp) cs
         else c :: cs

||| Keep Unicode text readable and each literal on a single line.
public export
escapeUirString : String -> String
escapeUirString s = pack (foldl escapeChar [] (reverse (unpack s)))

isBareIdentChar : Char -> Bool
isBareIdentChar c =
  let cp = ord c
  in (cp >= ord 'a' && cp <= ord 'z')
  || (cp >= ord 'A' && cp <= ord 'Z')
  || (cp >= ord '0' && cp <= ord '9')
  || c == '_' || c == '.' || c == '$' || c == '-'

||| Emit bare ASCII identifier tokens verbatim and quote/escape names containing
||| whitespace, quotes, newlines, control characters, or punctuation delimiters.
public export
escapeUirIdent : String -> String
escapeUirIdent s =
  let cs = unpack s
  in if not (null cs) && all isBareIdentChar cs
       then s
       else "\"" ++ escapeUirString s ++ "\""

showConst : ConstVal -> String
showConst CUnit          = "()"
showConst (CBool True)   = "true"
showConst (CBool False)  = "false"
showConst (CBits w s n)  = show s ++ show w ++ "#" ++ show (interpBits w s n)
showConst (CF64 bits)    = "f64@0x" ++ pack (hexDigits 16 bits [])
showConst (CChar c)      = "char#" ++ show (ord c)
showConst (CBig n)       = "big#" ++ show n
showConst (CStr s)       = "\"" ++ escapeUirString s ++ "\""
showConst (CAtom sid cid) = "atom#" ++ show sid ++ "." ++ show cid
showConst (CFin b v)     = "fin<" ++ show b ++ ">#" ++ show v

showOperands : Instruction -> String
showOperands ins =
  let formatLoc = \l => escapeUirIdent l.file ++ ":" ++ show l.line ++ ":" ++ show l.col
  in case ins of
    InstWhere => ""
    InstTag => ""
    InstApply => ""
    InstArrayIndex => ""
    InstDup => ""
    InstIsUnique => ""
    InstReset ReleaseFields => " .release"
    InstReset (TakeFields s c) => " .take sum#" ++ show s ++ ".c" ++ show c
    InstReturn => ""
    InstConst c => " " ++ showConst c
    InstAlu aop => "." ++ aluOpName aop
    InstCast cop => "." ++ castOpName cop
    InstGuard g c l => " " ++ guardKindName g ++ "!" ++ crashCauseName c ++ "@" ++ formatLoc l
    InstCrash c l => " " ++ crashCauseName c ++ "@" ++ formatLoc l
    InstCall fn l => " f" ++ show fn ++ maybe "" (("@" ++) . formatLoc) l
    InstTailCall fn l => " f" ++ show fn ++ maybe "" (("@" ++) . formatLoc) l
    InstExtCall (BuiltinCall s) => " @builtin:" ++ escapeUirIdent (symName s)
    InstExtCall (RustCall nm) => " @rust:" ++ escapeUirIdent nm
    InstJump r => " r" ++ show r
    InstSwitch arms defR =>
      " [" ++ joinBy ", " (map (\(k, r) => show k ++ "=>r" ++ show r) arms)
      ++ "] default=>r" ++ show defR
    InstCon sid cid kind =>
      " sum#" ++ show sid ++ ".c" ++ show cid
      ++ case kind of
           FreshCell => ""
           StaticCell => " static"
           OpenFields m _ => " holes=" ++ show m
    InstField sid cid idx => " sum#" ++ show sid ++ ".c" ++ show cid ++ "." ++ show idx
    InstLambda cid r => " clos#" ++ show cid ++ " r" ++ show r
    InstMemoDelay caf r => (if caf then " caf r" else " r") ++ show r
    InstMemoForce l => " @" ++ formatLoc l
    InstArrayBuild rk r => " rank=" ++ show rk ++ " r" ++ show r
    InstArrayView rk => " rank=" ++ show rk
    InstRange ax r => " ." ++ axisKindName ax ++ " r" ++ show r
    InstReduce step fp r => " ." ++ acOpName step.operation ++ " " ++ fpContractName fp ++ " r" ++ show r
    InstAlloc ak => " ." ++ allocKindName ak
    InstLoad => ""
    InstStore => ""
    InstArrayUpdate r => " r" ++ show r
    InstDrop dk => " ." ++ dropKindName dk
    InstReuse sid cid plan =>
      " sum#" ++ show sid ++ ".c" ++ show cid
      ++ case plan of
           TryReuse m => " try mask=" ++ show m
           RetagCell => " retag"
           SameCtor m => " same_ctor mask=" ++ show m
           OpenReuse True k h => " same_ctor mask=" ++ show k ++ " holes=" ++ show h
           OpenReuse False k h => " retag mask=" ++ show k ++ " holes=" ++ show h
    InstHole hk => " ." ++ holeKindName hk
    InstFrameOp fk n => " ." ++ frameKindName fk ++ "#" ++ show n
    InstSync sc => " ." ++ show sc
    InstExchange sc ch => " ." ++ memScopeName sc ++ "." ++ cacheHintName ch
    InstShuffle sm => " ." ++ shuffleModeName sm

printNode : UOpNode -> String
printNode nd =
  let showIds = \xs => joinBy ", " (map (\u => "v" ++ show u) xs)
  in "    v" ++ show nd.nodeId ++ " = " ++ opName nd.op ++ showOperands nd.instr
     ++ (if isNil nd.src then "" else " (" ++ showIds nd.src ++ ")")
     ++ " : " ++ show nd.ty

-- Build buckets in input order, even for sparse IDs after rewriting.
bucketBy : Ord k => (a -> k) -> List a -> SM.SortedMap k (List a)
bucketBy key xs =
  foldl (\m, x => let i = key x in SM.insert i (x :: fromMaybe [] (SM.lookup i m)) m)
        SM.empty (reverse xs)

||| Order regions parent-first (preorder from `rootId`, followed by any orphans)
||| in O(R log R) using parent buckets and structural fuel over `rgns`.
orderRegionsParentFirst : RegionId -> List RegionNode -> List RegionNode
orderRegionsParentFirst rootId rgns =
  let byId = SM.fromList (map (\r => (r.rgnId, r)) rgns)
      kids = map (map (.rgnId)) (bucketBy (.parent) rgns)
      (seen, ordRev) = dfs byId kids rgns SS.empty [] [rootId]
      orphans = filter (\r => not (SS.contains r.rgnId seen)) rgns
  in reverse ordRev ++ orphans
  where
    dfs : SM.SortedMap RegionId RegionNode ->
          SM.SortedMap (Maybe RegionId) (List RegionId) ->
          List RegionNode -> SS.SortedSet RegionId -> List RegionNode ->
          List RegionId -> (SS.SortedSet RegionId, List RegionNode)
    dfs _ _ [] seen acc _ = (seen, acc)
    dfs _ _ _  seen acc [] = (seen, acc)
    dfs byId kids fuel seen acc (rid :: rest) =
      if SS.contains rid seen then dfs byId kids fuel seen acc rest
      else case SM.lookup rid byId of
        Nothing => dfs byId kids fuel seen acc rest
        Just rn => case fuel of
          [] => (seen, acc)
          (_ :: remFuel) =>
            let childIds = fromMaybe [] (SM.lookup (Just rid) kids)
            in dfs byId kids remFuel (SS.insert rid seen) (rn :: acc) (childIds ++ rest)

||| The root block prints the complete function parameter signature.
public export
printFn : FnGraph -> String
printFn fg =
  let hdr  = "fn f" ++ show fg.fnId ++ " @" ++ escapeUirIdent fg.fnName ++ " -> " ++ show fg.retTy
             ++ " [root=r" ++ show fg.root ++ "] {"
      byHome = bucketBy (.home) fg.nodes
      orderedRgns = orderRegionsParentFirst fg.root fg.regions
      rgnIds = SS.fromList (map (.rgnId) fg.regions)
      orphans = filter (\nd => not (SS.contains nd.home rgnIds)) fg.nodes
      orphanSec = case orphans of
                    [] => ""
                    os => "  ; orphan nodes:\n"
                          ++ fastConcat (map (\nd => printNode nd ++ " ; home=r" ++ show nd.home ++ "\n") os)
      showIds = \xs => joinBy ", " (map (\u => "v" ++ show u) xs)
      showBlockArg = \a => "v" ++ show a.argId ++ " : " ++ show a.argMode ++ " " ++ show a.argTy
      printRegion = \rn =>
        let nodes = fromMaybe [] (SM.lookup rn.rgnId byHome)
            rhdr  = "  r" ++ show rn.rgnId ++ "[" ++ rgnKindName rn.kind ++ "]"
                    ++ (case rn.parent of Nothing => ""; Just p => "^r" ++ show p)
                    ++ "(" ++ joinBy ", " (map showBlockArg rn.args) ++ "):"
            -- The statement offset and list order position each declaration.
            (terms, defs) = partition (\n => n.nodeId == rn.term) nodes
            stmts = "    stmts [" ++ showIds rn.stmts ++ "]" ++ case rn.decls of
                      [] => ""
                      ds => " decls [" ++ joinBy ", " (map (\(i,r) => show i ++ "=>r" ++ show r) ds) ++ "]"
            termLines = case terms of
                          []         => ["    <missing term v" ++ show rn.term ++ ">"]
                          [tn]       => [printNode tn]
                          tn :: rest => printNode tn :: "    ; extra terminators:" :: map printNode rest
        in unlines (rhdr :: map printNode defs ++ stmts :: termLines)
  in hdr ++ "\n" ++ fastConcat (map printRegion orderedRgns) ++ orphanSec ++ "}\n"

||| Render a complete `.uir` module in canonical ASCII form, including entry point,
||| sum declarations, closure family signatures, and all function bodies.
public export
printModuleAscii : UIRModule -> String
printModuleAscii m =
  let showSum = \(sid, ctors) =>
        "sum #" ++ show sid ++ " = "
        ++ joinBy " | " (map (\fs => "(" ++ joinBy ", " (map show fs) ++ ")") ctors) ++ "\n"
      showParam = \(t, mode) => show mode ++ " " ++ show t
      showClos = \(cid, sig) =>
        "clos #" ++ show cid ++ " = ("
        ++ joinBy ", " (map showParam sig.argParams)
        ++ ") -> " ++ show sig.resTy ++ "\n"
  in fastConcat ("; roots " :: joinBy ", " (map (\fn => "f" ++ show fn) (forget m.roots)) :: "\n"
                 :: (map showSum m.sums
                     ++ map showClos (zip [0 .. length m.closures] m.closures)
                     ++ map printFn m.fns))

public export
Show FnGraph where
  show = printFn
