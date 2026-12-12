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
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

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
showConst CEmptyBuilder  = "empty_builder"
showConst CNullToken     = "null_tok"

showArg : ArgPayload -> String
showArg ArgNone = ""
showArg (ArgConst c) = " " ++ showConst c
showArg (ArgParamSlot idx m) = " #" ++ show idx ++ ":" ++ show m
showArg (ArgAlu aop) = "." ++ aluOpName aop
showArg (ArgCast cop) = "." ++ castOpName cop
showArg (ArgGuard g c l) = " " ++ guardKindName g ++ "!" ++ crashCauseName c ++ "@" ++ show l
showArg (ArgCrash c l) = " " ++ crashCauseName c ++ "@" ++ show l
showArg (ArgUnreachable True) = " trusted"
showArg (ArgUnreachable False) = " untrusted"
showArg (ArgCall idx fn) = " @" ++ fn ++ "#" ++ show idx
showArg (ArgExtSym sid nm) = " @" ++ nm ++ "#" ++ show sid
showArg (ArgRegion r) = " r" ++ show r
showArg (ArgJump r) = " r" ++ show r
showArg (ArgSwitch arms defR) =
  " [" ++ joinBy ", " (map (\(k, r) => show k ++ "=>r" ++ show r) arms)
  ++ "] default=>r" ++ show defR
showArg (ArgWait resR canR) = " resume=>r" ++ show resR ++ " cancel=>r" ++ show canR
showArg (ArgCon sid cid hmask) =
  " sum#" ++ show sid ++ ".c" ++ show cid
  ++ (if hmask == 0 then "" else " holes=" ++ show hmask)
showArg (ArgField sid cid idx) = " sum#" ++ show sid ++ ".c" ++ show cid ++ "." ++ show idx
showArg (ArgLambda cid r) = " clos#" ++ show cid ++ " r" ++ show r
showArg (ArgMemoDelay caf r) = (if caf then " caf r" else " r") ++ show r
showArg (ArgMemoForce m l) = " ." ++ memoModeName m ++ "@" ++ show l
showArg (ArgArrayBuild rk r) = " rank=" ++ show rk ++ " r" ++ show r
showArg (ArgArrayView rk) = " rank=" ++ show rk
showArg (ArgRange ax r) = " ." ++ axisKindName ax ++ " r" ++ show r
showArg (ArgReduce ac r) = " ." ++ acOpName ac ++ " r" ++ show r
showArg (ArgAlloc ak) = " ." ++ allocKindName ak
showArg (ArgLoad lm) = " ." ++ loadModeName lm
showArg (ArgStore sm) = " ." ++ storeModeName sm
showArg (ArgArrayUpdate r) = " r" ++ show r
showArg (ArgDrop dk) = " ." ++ dropKindName dk
showArg (ArgReuse sid cid mask) = " sum#" ++ show sid ++ ".c" ++ show cid ++ " mask=" ++ show mask
showArg (ArgHole hk) = " ." ++ holeKindName hk
showArg (ArgFrame fk n) = " ." ++ frameKindName fk ++ "#" ++ show n
showArg (ArgBarrier sc) = " ." ++ memScopeName sc
showArg (ArgAtomic sc ch) = " ." ++ memScopeName sc ++ "." ++ cacheHintName ch
showArg (ArgMma sh dt) = " ." ++ mmaShapeName sh ++ "." ++ mmaDTypeName dt
showArg (ArgShuffle sm) = " ." ++ shuffleModeName sm
showArg (ArgAsyncCopy ak) = " ." ++ asyncCopyKindName ak

showSrcs : List UOpId -> String
showSrcs [] = ""
showSrcs xs = "(" ++ joinBy ", " (map (\u => "v" ++ show u) xs) ++ ")"

showNodeFlags : Op -> Bits16 -> String
showNodeFlags OpCon      fl = if (fl .&. 1) /= 0 then " static" else ""
showNodeFlags OpTailCall fl = if (fl .&. 2) /= 0 then " musttail" else ""
showNodeFlags _          _  = ""

printNode : UOpNode -> String
printNode nd =
  "    v" ++ show nd.nodeId ++ " = " ++ opName nd.op ++ showNodeFlags nd.op nd.flags ++ showArg nd.arg
  ++ (if isNil nd.src then "" else " " ++ showSrcs nd.src)
  ++ " : " ++ show nd.ty

printRegion : List UOpNode -> RegionNode -> String
printRegion nodes rn =
  let pStr = joinBy ", " (map (\u => "v" ++ show u) rn.params)
      hdr  = "  r" ++ show rn.rgnId ++ "[" ++ rgnKindName rn.kind ++ "]"
             ++ (case rn.parent of Nothing => ""; Just p => "^r" ++ show p)
             ++ "(" ++ pStr ++ "):"
      bodyNodes = filter (\n => n.home == rn.rgnId
                             && n.nodeId /= rn.term
                             && not (elem n.nodeId rn.params)) nodes
      termLines = case lookupNode rn.term nodes of
                    Nothing => ["    <missing term v" ++ show rn.term ++ ">"]
                    Just tn => [printNode tn]
  in unlines (hdr :: map printNode bodyNodes ++ termLines)

||| Order regions parent-first (preorder from `rootId`, followed by any orphans)
||| so printed `.uir` functions define values before child regions use them.
orderRegionsParentFirst : RegionId -> List RegionNode -> List RegionNode
orderRegionsParentFirst rootId rgns =
  let (ordRev, vis) = go (S (length rgns)) [rootId] [] []
      orphans       = filter (\rn => not (elem rn.rgnId vis)) rgns
  in reverse ordRev ++ orphans
  where
    findRgn : RegionId -> List RegionNode -> Maybe RegionNode
    findRgn _   []        = Nothing
    findRgn rid (r :: rs) = if r.rgnId == rid then Just r else findRgn rid rs

    childrenOf : RegionId -> List RegionId
    childrenOf pid = map (.rgnId) (filter (\r => r.parent == Just pid) rgns)

    go : Nat -> List RegionId -> List RegionNode -> List RegionId -> (List RegionNode, List RegionId)
    go Z        _            acc vis = (acc, vis)
    go _        []           acc vis = (acc, vis)
    go (S fuel) (rid :: stk) acc vis =
      if elem rid vis then go fuel stk acc vis
      else case findRgn rid rgns of
        Nothing => go fuel stk acc vis
        Just rn => go fuel (childrenOf rid ++ stk) (rn :: acc) (rid :: vis)

||| Pretty-print a flat arena function graph in lossless human-readable `.uir` syntax.
public export
printFn : FnGraph -> String
printFn fg =
  let pStr = joinBy ", " (map (\(t, m) => show m ++ " " ++ show t) fg.params)
      hdr  = "fn @" ++ fg.fnName ++ "(" ++ pStr ++ ") -> " ++ show fg.retTy
             ++ " [root=r" ++ show fg.root ++ "] {"
      orderedRgns = orderRegionsParentFirst fg.root fg.regions
  in hdr ++ "\n" ++ concat (map (printRegion fg.nodes) orderedRgns) ++ "}\n"

public export
Show FnGraph where
  show = printFn
