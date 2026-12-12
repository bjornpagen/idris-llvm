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

showOperands : Instruction -> String
showOperands InstWhere = ""
showOperands InstTag = ""
showOperands InstApply = ""
showOperands InstArrayIndex = ""
showOperands InstDup = ""
showOperands InstIsUnique = ""
showOperands InstReset = ""
showOperands InstReturn = ""
showOperands (InstConst c) = " " ++ showConst c
showOperands (InstParam idx m) = " #" ++ show idx ++ ":" ++ show m
showOperands (InstAlu aop) = "." ++ aluOpName aop
showOperands (InstCast cop) = "." ++ castOpName cop
showOperands (InstGuard g c l) = " " ++ guardKindName g ++ "!" ++ crashCauseName c ++ "@" ++ show l
showOperands (InstCrash c l) = " " ++ crashCauseName c ++ "@" ++ show l
showOperands (InstUnreachable True) = " trusted"
showOperands (InstUnreachable False) = " untrusted"
showOperands (InstCall idx fn) = " @" ++ fn ++ "#" ++ show idx
showOperands (InstTailCall idx fn) = " @" ++ fn ++ "#" ++ show idx
showOperands (InstExtCall sid nm) = " @" ++ nm ++ "#" ++ show sid
showOperands (InstJoin r) = " r" ++ show r
showOperands (InstLoop r) = " r" ++ show r
showOperands (InstJump r) = " r" ++ show r
showOperands (InstSwitch arms defR) =
  " [" ++ joinBy ", " (map (\(k, r) => show k ++ "=>r" ++ show r) arms)
  ++ "] default=>r" ++ show defR
showOperands (InstWait resR canR) = " resume=>r" ++ show resR ++ " cancel=>r" ++ show canR
showOperands (InstCon sid cid hmask) =
  " sum#" ++ show sid ++ ".c" ++ show cid
  ++ (if hmask == 0 then "" else " holes=" ++ show hmask)
showOperands (InstField sid cid idx) = " sum#" ++ show sid ++ ".c" ++ show cid ++ "." ++ show idx
showOperands (InstLambda cid r) = " clos#" ++ show cid ++ " r" ++ show r
showOperands (InstMemoDelay caf r) = (if caf then " caf r" else " r") ++ show r
showOperands (InstMemoForce m l) = " ." ++ memoModeName m ++ "@" ++ show l
showOperands (InstArrayBuild rk r) = " rank=" ++ show rk ++ " r" ++ show r
showOperands (InstArrayView rk) = " rank=" ++ show rk
showOperands (InstRange ax r) = " ." ++ axisKindName ax ++ " r" ++ show r
showOperands (InstReduce ac r) = " ." ++ acOpName ac ++ " r" ++ show r
showOperands (InstAlloc ak) = " ." ++ allocKindName ak
showOperands (InstLoad lm) = " ." ++ loadModeName lm
showOperands (InstStore sm) = " ." ++ storeModeName sm
showOperands (InstArrayUpdate r) = " r" ++ show r
showOperands (InstDrop dk) = " ." ++ dropKindName dk
showOperands (InstReuse sid cid mask) = " sum#" ++ show sid ++ ".c" ++ show cid ++ " mask=" ++ show mask
showOperands (InstHole hk) = " ." ++ holeKindName hk
showOperands (InstFrameOp fk n) = " ." ++ frameKindName fk ++ "#" ++ show n
showOperands (InstBarrier sc) = " ." ++ memScopeName sc
showOperands (InstExchange sc ch) = " ." ++ memScopeName sc ++ "." ++ cacheHintName ch
showOperands (InstMma sh dt) = " ." ++ mmaShapeName sh ++ "." ++ mmaDTypeName dt
showOperands (InstShuffle sm) = " ." ++ shuffleModeName sm
showOperands (InstAsyncCopy ak) = " ." ++ asyncCopyKindName ak

showIds : List UOpId -> String
showIds xs = joinBy ", " (map (\u => "v" ++ show u) xs)

showFlagBits : Bits16 -> String
showFlagBits 0 = ""
showFlagBits fl = " flags=0x" ++ pack (hexDigits 4 (cast fl) [])

showInstruction : Instruction -> Bits16 -> String
showInstruction ins fl =
  let (attr, other) = case ins of
        InstCon _ _ _ => (if (fl .&. 1) /= 0 then " static" else "", fl .&. complement 1)
        InstTailCall _ _ => (if (fl .&. 2) /= 0 then " musttail" else "", fl .&. complement 2)
        _ => ("", fl)
  in opName (instructionOp ins) ++ attr ++ showOperands ins ++ showFlagBits other

printNode : UOpNode -> String
printNode nd =
  "    v" ++ show nd.nodeId ++ " = " ++ showInstruction nd.instr nd.flags
  ++ (if isNil nd.src then "" else " (" ++ showIds nd.src ++ ")")
  ++ " : " ++ show nd.ty

-- Build buckets in input order, even for sparse IDs after rewriting.
bucketBy : Ord k => (a -> k) -> List a -> SM.SortedMap k (List a)
bucketBy key xs =
  foldl (\m, x => let i = key x in SM.insert i (x :: fromMaybe [] (SM.lookup i m)) m)
        SM.empty (reverse xs)

printRegion : SM.SortedMap RegionId (List UOpNode) -> RegionNode -> String
printRegion byHome rn =
  let nodes = fromMaybe [] (SM.lookup rn.rgnId byHome)
      hdr  = "  r" ++ show rn.rgnId ++ "[" ++ rgnKindName rn.kind ++ "]"
             ++ (case rn.parent of Nothing => ""; Just p => "^r" ++ show p)
             ++ "(" ++ showIds rn.params ++ "):"
      -- Definitions include the parameter types and ownership modes. The
      -- ordered statements determine execution order independently of IDs.
      (terms, defs) = partition (\n => n.nodeId == rn.term) nodes
      stmts = "    stmts [" ++ showIds rn.stmts ++ "]"
      termLine = case terms of
                   [] => "    <missing term v" ++ show rn.term ++ ">"
                   tn :: _ => printNode tn
  in unlines (hdr :: map printNode defs ++ [stmts, termLine])

||| Order regions parent-first (preorder from `rootId`, followed by any orphans)
||| so printed `.uir` functions define values before child regions use them.
orderRegionsParentFirst : RegionId -> List RegionNode -> List RegionNode
orderRegionsParentFirst rootId rgns = case lookupRegion rootId rgns of
  Nothing => rgns
  Just root =>
    let children = bucketBy (.parent) rgns
        (ordRev, vis) = go children (S (length rgns)) [root] [] SS.empty
        orphans = filter (\rn => not (SS.contains rn.rgnId vis)) rgns
    in reverse ordRev ++ orphans
  where
    -- One initial root plus at most one parent edge per region.
    go : SM.SortedMap (Maybe RegionId) (List RegionNode) -> Nat ->
         List RegionNode -> List RegionNode -> SS.SortedSet RegionId ->
         (List RegionNode, SS.SortedSet RegionId)
    go _ Z _ acc vis = (acc, vis)
    go _ _ [] acc vis = (acc, vis)
    go children (S k) (rn :: stk) acc vis =
      if SS.contains rn.rgnId vis then go children k stk acc vis
      else let kids = fromMaybe [] (SM.lookup (Just rn.rgnId) children)
           in go children k (kids ++ stk) (rn :: acc) (SS.insert rn.rgnId vis)

||| Pretty-print a flat arena function graph in lossless human-readable `.uir` syntax.
public export
printFn : FnGraph -> String
printFn fg =
  let pStr = joinBy ", " (map (\(t, m) => show m ++ " " ++ show t) fg.params)
      hdr  = "fn @" ++ fg.fnName ++ "(" ++ pStr ++ ") -> " ++ show fg.retTy
             ++ " [root=r" ++ show fg.root ++ "] {"
      byHome = bucketBy (.home) fg.nodes
      orderedRgns = orderRegionsParentFirst fg.root fg.regions
  in hdr ++ "\n" ++ fastConcat (map (printRegion byHome) orderedRgns) ++ "}\n"

public export
Show FnGraph where
  show = printFn
