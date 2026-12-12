-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lossless human-readable `.uir` ASCII printer using single-source names from
||| `UOp.Op`, plus opcode-summary round-trip helper.
module UOp.Codec

import Data.List
import Data.List1
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

showConst : ConstVal -> String
showConst CUnit          = "()"
showConst (CBool True)   = "true"
showConst (CBool False)  = "false"
showConst (CBits w s n)  = show s ++ show w ++ "#" ++ show (interpBits w s n)
showConst (CF64 bits)    = "f64@0x" ++ show bits
showConst (CChar c)      = "char#" ++ show (ord c)
showConst (CBig n)       = "big#" ++ show n
showConst (CStr s)       = "\"" ++ s ++ "\""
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

printNode : UOpNode -> String
printNode nd =
  "    v" ++ show nd.nodeId ++ " = " ++ opName nd.op ++ showArg nd.arg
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

||| Pretty-print a flat arena function graph in lossless human-readable `.uir` syntax.
public export
printFn : FnGraph -> String
printFn fg =
  let pStr = joinBy ", " (map (\(t, m) => show m ++ " " ++ show t) fg.params)
      hdr  = "fn @" ++ fg.fnName ++ "(" ++ pStr ++ ") -> " ++ show fg.retTy
             ++ " [root=r" ++ show fg.root ++ "] {"
  in hdr ++ "\n" ++ concat (map (printRegion fg.nodes) fg.regions) ++ "}\n"

public export
Show FnGraph where
  show = printFn

public export
printOpSummary : FnGraph -> String
printOpSummary fg =
  fg.fnName ++ ":" ++ joinBy "," (map (\n => opName n.op) fg.nodes)

public export
parseOpSummary : String -> Either String (String, List Op)
parseOpSummary s =
  case break (== ':') s of
    (nm, rest) =>
      case strUncons rest of
        Nothing => Left "missing ':' in summary"
        Just (_, body) =>
          if body == "" then Right (nm, [])
          else map (\ops => (nm, ops)) (traverseOps (forget (split (== ',') body)) [])
  where
    traverseOps : List String -> List Op -> Either String (List Op)
    traverseOps [] acc = Right (reverse acc)
    traverseOps (tok :: ts) acc =
      case parseOpName (trim tok) of
        Nothing => Left ("unknown opcode: " ++ tok)
        Just o  => traverseOps ts (o :: acc)
