-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Independent checks over actual generated instructions, register widths
||| and declarations. Executability and spill counts require a real assembler.
module Contracts

import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.TargetProofs
import UOp.Emit.PTX.Types
import UOp.Types
import Workloads

%default total

-- 1. Closed Contract Result ADT

public export
record CheckItem where
  constructor MkCheckItem
  label  : String
  passed : Bool
  detail : String

public export
record ContractSummary where
  constructor MkContractSummary
  items : List CheckItem

public export
allPassed : ContractSummary -> Bool
allPassed s = all (.passed) s.items

public export
failedItems : ContractSummary -> List CheckItem
failedItems s = filter (not . (.passed)) s.items

okItem : String -> String -> CheckItem
okItem l d = MkCheckItem l True d

badItem : String -> String -> CheckItem
badItem l d = MkCheckItem l False d

chk : String -> Bool -> String -> CheckItem
chk l True  d = okItem l d
chk l False d = badItem l d

-- 2. Pure String & Delimiter Utilities

stripLineComment : String -> String
stripLineComment s = pack (go (unpack s) False)
  where
    go : List Char -> Bool -> List Char
    go [] _ = []
    go ('\\' :: c :: rs) True = '\\' :: c :: go rs True
    go ('"' :: rs) inStr = '"' :: go rs (not inStr)
    go ('/' :: '/' :: _) False = []
    go (c :: rs) inStr = c :: go rs inStr

public export
checkBalancedText : Bool -> String -> Bool
checkBalancedText checkAngles txt =
  let code = fastUnlines (map stripLineComment (lines txt))
  in go (unpack code) 0 0 0 0 False
  where
    go : List Char -> Int -> Int -> Int -> Int -> Bool -> Bool
    go [] cb cp ck ca inStr = cb == 0 && cp == 0 && ck == 0 && (not checkAngles || ca == 0) && not inStr
    go ('\\' :: _ :: rs) cb cp ck ca True = go rs cb cp ck ca True
    go ('"' :: rs) cb cp ck ca inStr = go rs cb cp ck ca (not inStr)
    go (_ :: rs) cb cp ck ca True = go rs cb cp ck ca True
    go ('{' :: rs) cb cp ck ca False = go rs (cb + 1) cp ck ca False
    go ('}' :: rs) cb cp ck ca False = if cb <= 0 then False else go rs (cb - 1) cp ck ca False
    go ('(' :: rs) cb cp ck ca False = go rs cb (cp + 1) ck ca False
    go (')' :: rs) cb cp ck ca False = if cp <= 0 then False else go rs cb (cp - 1) ck ca False
    go ('[' :: rs) cb cp ck ca False = go rs cb cp (ck + 1) ca False
    go (']' :: rs) cb cp ck ca False = if ck <= 0 then False else go rs cb cp (ck - 1) ca False
    go ('-' :: '>' :: rs) cb cp ck ca False = go rs cb cp ck ca False
    go ('<' :: rs) cb cp ck ca False =
      if checkAngles then go rs cb cp ck (ca + 1) False else go rs cb cp ck ca False
    go ('>' :: rs) cb cp ck ca False =
      if checkAngles then (if ca <= 0 then False else go rs cb cp ck (ca - 1) False)
      else go rs cb cp ck ca False
    go (_ :: rs) cb cp ck ca False = go rs cb cp ck ca False

parseNatChars : List Char -> Maybe Nat
parseNatChars [] = Nothing
parseNatChars cs = go cs 0
  where
    go : List Char -> Nat -> Maybe Nat
    go [] acc = Just acc
    go (c :: rs) acc =
      if isDigit c
        then go rs (acc * 10 + cast (ord c - ord '0'))
        else Nothing

splitCommas : String -> List String
splitCommas s = map trim (go (unpack s) [] [])
  where
    go : List Char -> List Char -> List String -> List String
    go [] cur acc = reverse (pack (reverse cur) :: acc)
    go (',' :: rs) cur acc = go rs [] (pack (reverse cur) :: acc)
    go (c :: rs) cur acc = go rs (c :: cur) acc

stripTrailingSemi : String -> String
stripTrailingSemi s =
  let t = trim s
  in case reverse (unpack t) of
       (';' :: rs) => trim (pack (reverse rs))
       _           => t

-- Register classes and memory layout

record RegDecl where
  constructor MkRegDecl
  ptxTy  : String   -- e.g. ".pred", ".s32", ".b32", ".s64", ".b64", ".f32", ".f64", ".b16"
  regPfx : String   -- e.g. "%p", "%r", "%rd", "%f", "%fd", "%b", "%h"
  count  : Nat

isSpecialPtxReg : String -> Bool
isSpecialPtxReg s =
  any (\p => isPrefixOf p s)
    [ "%tid", "%ntid", "%ctaid", "%nctaid", "%laneid", "%warpid"
    , "%nwarpid", "%smid", "%nsmid", "%gridid", "%lanemask"
    , "%clock", "%pm", "%envreg", "%dynamic_smem_size", "%total_smem_size"
    ]

parseRegDeclLine : String -> Maybe RegDecl
parseRegDeclLine line =
  let ws = words (stripTrailingSemi (stripLineComment line))
  in case ws of
       [".reg", tyStr, spec] =>
         let cs = unpack spec
             (pfxCs, rest1) = span (\c => c /= '<') cs
         in case rest1 of
              ('<' :: rest2) =>
                let (numCs, rest3) = span isDigit rest2
                in case (rest3, parseNatChars numCs) of
                     ('>' :: _, Just cnt) => Just (MkRegDecl tyStr (pack pfxCs) cnt)
                     _ => Nothing
              _ => Nothing
       _ => Nothing

registers : String -> List RegDecl
registers line = case parseRegDeclLine line of
  Just r => [r]
  Nothing => case words (stripTrailingSemi (stripLineComment line)) of
    ".reg" :: t :: names => map (\v => MkRegDecl t (trim v) 1) (splitCommas (unwords names))
    _ => []

parseSharedDeclBytes : String -> Maybe (String, Nat)
parseSharedDeclBytes line =
  let clean = stripTrailingSemi (stripLineComment line)
      ws    = words clean
  in case ws of
       (".shared" :: rest) =>
         case last' rest of
           Nothing => Nothing
           Just arrTok =>
             let cs = unpack arrTok
                 (nmCs, br) = span (\c => c /= '[') cs
             in case br of
                  ('[' :: r1) =>
                    let (nCs, r2) = span isDigit r1
                    in case (r2, parseNatChars nCs) of
                         (']' :: _, Just cnt) =>
                           let elemB : Nat =
                                 if elem ".b8" rest || elem ".u8" rest || elem ".s8" rest then 1
                                 else if elem ".b16" rest || elem ".u16" rest || elem ".s16" rest then 2
                                 else if elem ".b64" rest || elem ".u64" rest || elem ".s64" rest || elem ".f64" rest then 8
                                 else 4
                           in Just (pack nmCs, cnt * elemB)
                         _ => Nothing
                  _ => Nothing
       _ => Nothing

extractRegTokens : String -> List String
extractRegTokens s = scanOut (unpack s) []
  where
    isRegChar : Char -> Bool
    isRegChar c = isAlphaNum c || c == '_' || c == '.'

    mutual
      scanOut : List Char -> List String -> List String
      scanOut [] acc = reverse acc
      scanOut ('%' :: rs) acc = scanIn rs [] acc
      scanOut (_ :: rs) acc = scanOut rs acc

      scanIn : List Char -> List Char -> List String -> List String
      scanIn [] cur acc = reverse (("%" ++ pack (reverse cur)) :: acc)
      scanIn (c :: rs) cur acc =
        if isRegChar c then scanIn rs (c :: cur) acc
        else
          let tok = "%" ++ pack (reverse cur)
          in if c == '%' then scanIn rs [] (tok :: acc) else scanOut rs (tok :: acc)

splitRegName : String -> Maybe (String, Nat)
splitRegName tok =
  case unpack tok of
    ('%' :: rest) =>
      let (letters, digits) = span (\c => isAlpha c || c == '_') rest
      in case parseNatChars digits of
           Just idx => Just ("%" ++ pack letters, idx)
           Nothing  => if null digits then Just (tok, 0) else Nothing
    _ => Nothing

lookupRegTy : List RegDecl -> String -> Maybe String
lookupRegTy decls tok = do
  (pfx, _) <- splitRegName tok
  d <- find (\rd => rd.regPfx == pfx) decls
  pure d.ptxTy

isReg32Ty : String -> Bool
isReg32Ty t = t == ".b32" || t == ".u32" || t == ".s32"

isReg64Ty : String -> Bool
isReg64Ty t = t == ".b64" || t == ".u64" || t == ".s64"

splitDots : String -> List String
splitDots s = go (unpack s) [] []
  where
    go : List Char -> List Char -> List String -> List String
    go [] cur acc = reverse (pack (reverse cur) :: acc)
    go ('.' :: rs) cur acc = go rs [] (pack (reverse cur) :: acc)
    go (c :: rs) cur acc = go rs (c :: cur) acc

||| Check PTX ISA §5.2.3 compatibility between an instruction type token
||| (without leading dot, e.g. `"f32"`, `"s64"`, `"u32"`, `"bf16"`) and a
||| declared register type (with leading dot, e.g. `".f32"`, `".b32"`, `".s64"`).
ptxTyCompat : String -> String -> Bool
ptxTyCompat "f32"  rty = rty == ".f32" || rty == ".b32"
ptxTyCompat "f64"  rty = rty == ".f64" || rty == ".b64"
ptxTyCompat "f16"  rty = rty == ".b16" || rty == ".u16" || rty == ".s16" || rty == ".b32" || rty == ".u32" || rty == ".s32"
ptxTyCompat "bf16" rty = rty == ".b16" || rty == ".u16" || rty == ".s16" || rty == ".b32" || rty == ".u32" || rty == ".s32"
ptxTyCompat "s32"  rty = rty == ".s32" || rty == ".u32" || rty == ".b32"
ptxTyCompat "u32"  rty = rty == ".s32" || rty == ".u32" || rty == ".b32"
ptxTyCompat "b32"  rty = rty == ".b32" || rty == ".s32" || rty == ".u32" || rty == ".f32"
ptxTyCompat "s64"  rty = rty == ".s64" || rty == ".u64" || rty == ".b64"
ptxTyCompat "u64"  rty = rty == ".s64" || rty == ".u64" || rty == ".b64"
ptxTyCompat "b64"  rty = rty == ".b64" || rty == ".s64" || rty == ".u64" || rty == ".f64"
ptxTyCompat "s16"  rty = rty == ".s16" || rty == ".u16" || rty == ".b16" || rty == ".s32" || rty == ".u32" || rty == ".b32"
ptxTyCompat "u16"  rty = rty == ".s16" || rty == ".u16" || rty == ".b16" || rty == ".s32" || rty == ".u32" || rty == ".b32"
ptxTyCompat "b16"  rty = rty == ".b16" || rty == ".s16" || rty == ".u16" || rty == ".b32" || rty == ".s32" || rty == ".u32"
ptxTyCompat "s8"   rty = rty == ".s32" || rty == ".u32" || rty == ".b32" || rty == ".b16"
ptxTyCompat "u8"   rty = rty == ".s32" || rty == ".u32" || rty == ".b32" || rty == ".b16"
ptxTyCompat "b8"   rty = rty == ".s32" || rty == ".u32" || rty == ".b32" || rty == ".b16"
ptxTyCompat "pred" rty = rty == ".pred"
ptxTyCompat _      _   = True

isRegFloatOk : String -> String -> Bool
isRegFloatOk ".f32" rty = ptxTyCompat "f32" rty
isRegFloatOk ".f64" rty = ptxTyCompat "f64" rty
isRegFloatOk _      _   = True

isImmToken : String -> Bool
isImmToken t =
  case unpack (trim t) of
    [] => False
    ('-' :: c :: _) => isDigit c
    (c :: _) => isDigit c

stripBrackets : String -> String
stripBrackets s =
  let t = trim s
  in pack (filter (\c => c /= '[' && c /= ']' && c /= '{' && c /= '}') (unpack t))

splitInsn : String -> Maybe (String, List String)
splitInsn raw =
  let clean = stripTrailingSemi (stripLineComment raw)
      t     = trim clean
  in if t == "" || isPrefixOf "." t || isSuffixOf ":" t then Nothing
     else
       -- Skip optional predicate guard `@%pN` or `@!%pN`
       let body = if isPrefixOf "@" t
                    then let (_, r) = break isSpace t in trim r
                    else t
           (opc, rest) = break isSpace body
       in if opc == "" then Nothing
          else
            let ops = if trim rest == "" then [] else splitCommas (trim rest)
            in Just (opc, ops)

checkRegUses : List RegDecl -> List String -> List String
checkRegUses decls ls = concatMap checkLine ls
  where
    checkTok : String -> Maybe String
    checkTok tok =
      if isSpecialPtxReg tok then Nothing
      else case splitRegName tok of
        Nothing => Nothing
        Just (pfx, idx) =>
          case find (\d => d.regPfx == pfx) decls of
            Nothing => Just ("undeclared register prefix " ++ tok)
            Just d  => if idx < d.count then Nothing
                       else Just ("register " ++ tok ++ " out of declared range <" ++ show d.count ++ ">")

    checkLine : String -> List String
    checkLine l =
      let clean = trim (stripLineComment l)
      in if isPrefixOf ".reg " clean then []
         else mapMaybe checkTok (extractRegTokens clean)

auditPtxInstructions : List RegDecl -> List String -> List String -> List String
auditPtxInstructions decls sharedSyms ls = concatMap auditLine ls
  where
    regTyOf : String -> Maybe String
    regTyOf op = lookupRegTy decls (stripBrackets op)

    isMemOperand : String -> Bool
    isMemOperand o = isPrefixOf "[" (trim o)

    auditLine : String -> List String
    auditLine l =
      case splitInsn l of
        Nothing => []
        Just (opc, args) =>
          let (ops, preds) : (List String,List String) = case args of
                (p::a::b::ps) => if isPrefixOf "setp." opc then ([a,b],p::ps)
                                 else if isPrefixOf "selp." opc then ([p,a,b],ps) else (args,[])
                _ => (args,[])
              badPreds = filter (\r => regTyOf r /= Just ".pred") preds
              errsPopc : List String =
                if opc == "popc.b64" || opc == "clz.b64" || opc == "popc.b32" || opc == "clz.b32" then
                  case ops of
                    [dst, src] =>
                      let dstErr = case regTyOf dst of
                            Just rty => if isReg32Ty rty then []
                                        else [opc ++ " destination " ++ dst ++ " has type " ++ rty ++ " (PTX ISA requires .u32/.b32/.s32)"]
                            Nothing => []
                          wantSrc64 = isSuffixOf ".b64" opc
                          srcErr = case regTyOf src of
                            Just rty => if wantSrc64 && not (isReg64Ty rty)
                                          then [opc ++ " source " ++ src ++ " must be 64-bit, got " ++ rty]
                                        else if not wantSrc64 && not (isReg32Ty rty)
                                          then [opc ++ " source " ++ src ++ " must be 32-bit, got " ++ rty]
                                        else []
                            Nothing => []
                      in dstErr ++ srcErr
                    _ => [opc ++ " expects 2 operands (dst, src)"]
                else []
              errsShift : List String =
                if opc == "shl.b64" || opc == "shr.s64" || opc == "shr.u64" || opc == "shr.b64" then
                  case ops of
                    [_, _, amt] =>
                      if isImmToken amt then []
                      else case regTyOf amt of
                        Just rty => if isReg32Ty rty then []
                                    else [opc ++ " shift amount " ++ amt ++ " has type " ++ rty ++ " (PTX ISA requires 32-bit .u32/.b32/.s32)"]
                        Nothing => []
                    _ => [opc ++ " expects 3 operands"]
                else []
              errsCpAsync : List String =
                if isPrefixOf "cp.async.cg." opc then
                  case ops of
                    [dst, src, sz] =>
                      (if trim sz == "16" then [] else [opc ++ " requires cp-size 16, got " ++ sz])
                      ++ (case regTyOf src of
                            Just rty => if isReg64Ty rty then []
                                        else [opc ++ " global src " ++ src ++ " should be 64-bit in .address_size 64, got " ++ rty]
                            Nothing => [])
                    [dst, src, sz, opt] =>
                      (if trim sz == "16" then [] else [opc ++ " requires cp-size 16, got " ++ sz])
                      ++ (if isImmToken opt then []
                          else case regTyOf opt of
                            Just rty =>
                              if rty == ".pred" || isReg32Ty rty then []
                              else [opc ++ " 4th operand " ++ opt ++ " has illegal type " ++ rty ++ " (must be .pred ignore-src or 32-bit src-size)"]
                            Nothing => [])
                    _ => [opc ++ " unexpected operand count: " ++ show (length ops)]
                else []
              errsFloatOp : List String =
                if (isSuffixOf ".f32" opc || isSuffixOf ".f64" opc) && not (isPrefixOf "cvt." opc) then
                  let fTy = if isSuffixOf ".f64" opc then ".f64" else ".f32"
                      checkF : String -> Maybe String
                      checkF o =
                        if isMemOperand o then Nothing
                        else
                          let tok = stripBrackets o
                          in if isImmToken tok || isPrefixOf "0f" tok || isPrefixOf "0d" tok then Nothing
                             else case regTyOf tok of
                               Just rty => if isRegFloatOk fTy rty then Nothing
                                           else Just (opc ++ " operand " ++ o ++ " violates PTX §5.2.3 for " ++ fTy ++ " (reg type " ++ rty ++ ")")
                               Nothing => Nothing
                  in mapMaybe checkF ops
                else []
              errsInt32Op : List String =
                if (isSuffixOf ".s32" opc || isSuffixOf ".u32" opc)
                   && not (isPrefixOf "cvt." opc) && not (isPrefixOf "ld." opc) && not (isPrefixOf "st." opc)
                   && not (isPrefixOf "mul.wide." opc) && not (isPrefixOf "mad.wide." opc)
                   && not (isPrefixOf "popc." opc) && not (isPrefixOf "clz." opc) then
                  let check32 : String -> Maybe String
                      check32 o =
                        if isMemOperand o then Nothing
                        else
                          let tok = stripBrackets o
                          in if isImmToken tok || elem tok sharedSyms || isSpecialPtxReg tok then Nothing
                             else case regTyOf tok of
                               Just rty => if isReg32Ty rty then Nothing
                                           else Just (opc ++ " 32-bit int operand " ++ o ++ " violates PTX §5.2.3 (reg type " ++ rty ++ ")")
                               Nothing => Nothing
                  in mapMaybe check32 ops
                else []
              errsWideOp : List String =
                let chk32 : String -> String -> List String
                    chk32 role o =
                      if isImmToken o || isSpecialPtxReg (stripBrackets o) then []
                      else case regTyOf o of
                        Just rty => if isReg32Ty rty then []
                                    else [opc ++ " " ++ role ++ " " ++ o ++ " must be 32-bit, got " ++ rty]
                        Nothing => []
                    chk64 : String -> String -> List String
                    chk64 role o =
                      if isImmToken o then []
                      else case regTyOf o of
                        Just rty => if isReg64Ty rty then []
                                    else [opc ++ " " ++ role ++ " " ++ o ++ " must be 64-bit, got " ++ rty]
                        Nothing => []
                in if opc == "mul.wide.u32" || opc == "mul.wide.s32" then
                     case ops of
                       [d, a, b] => chk64 "dst" d ++ chk32 "lhs" a ++ chk32 "rhs" b
                       _         => [opc ++ " expects 3 operands (dst64, a32, b32)"]
                   else if opc == "mad.wide.u32" || opc == "mad.wide.s32" then
                     case ops of
                       [d, a, b, c] => chk64 "dst" d ++ chk32 "lhs" a ++ chk32 "rhs" b ++ chk64 "acc" c
                       _            => [opc ++ " expects 4 operands (dst64, a32, b32, c64)"]
                   else []
              errsInt64Op : List String =
                if (isSuffixOf ".s64" opc || isSuffixOf ".u64" opc || isSuffixOf ".b64" opc)
                   && not (isPrefixOf "cvt." opc) && not (isPrefixOf "ld." opc) && not (isPrefixOf "st." opc)
                   && not (isPrefixOf "mul.wide." opc) && opc /= "popc.b64" && opc /= "clz.b64" then
                  -- These instructions type the shared barrier object as b64.
                  -- Their phase and arrival counts are u32, and wait returns pred.
                  if isPrefixOf "mbarrier." opc then case ops of
                    [dst,a,n] => if isPrefixOf "mbarrier.try_wait.parity." opc && isMemOperand a &&
                                   regTyOf dst == Just ".pred" && regTyOf n == Just ".u32" then []
                                 else [opc ++ " expects pred, [barrier], u32"]
                    [a,n] => if isPrefixOf "mbarrier.init." opc && isMemOperand a && isImmToken n then []
                             else [opc ++ " expects [barrier], count"]
                    [a] => if isPrefixOf "mbarrier.inval." opc && isMemOperand a then []
                           else [opc ++ " expects [barrier]"]
                    _ => [opc ++ " invalid barrier operands"]
                  else
                  let isBit64 = isSuffixOf ".b64" opc
                      checkOps =
                        if isPrefixOf "shl." opc || isPrefixOf "shr." opc
                          then take 2 ops   -- shift count (3rd op) must be 32-bit, checked by errsShift
                          else if isPrefixOf "mov.b64" opc && any (\o => isPrefixOf "{" (trim o)) ops
                            then []         -- mov.b64 {lo, hi}, r64 vector unpack uses 32-bit pair
                            else ops
                      check64 : String -> Maybe String
                      check64 o =
                        if isMemOperand o then Nothing
                        else
                          let tok = stripBrackets o
                          in if isImmToken tok || elem tok sharedSyms then Nothing
                             else case regTyOf tok of
                               Just rty =>
                                 if isBit64 then
                                   if isReg64Ty rty || rty == ".f64" then Nothing
                                   else Just (opc ++ " 64-bit operand " ++ o ++ " has narrow reg type " ++ rty)
                                 else
                                   if isReg64Ty rty then Nothing
                                   else Just (opc ++ " 64-bit int operand " ++ o ++ " violates PTX §5.2.3 (reg type " ++ rty ++ ")")
                               Nothing => Nothing
                  in mapMaybe check64 checkOps
                else []
              errsCvtOp : List String =
                if isPrefixOf "cvt." opc then
                  case (reverse (splitDots opc), ops) of
                    (srcTy :: dstTy :: _, [dst, src]) =>
                      let dErr = case regTyOf dst of
                            Just rty => if ptxTyCompat dstTy rty then []
                                        else [opc ++ " dst " ++ dst ++ " (" ++ rty ++ ") incompatible with ." ++ dstTy]
                            Nothing => []
                          sErr = if isImmToken src then []
                                 else case regTyOf src of
                                   Just rty => if ptxTyCompat srcTy rty then []
                                               else [opc ++ " src " ++ src ++ " (" ++ rty ++ ") incompatible with ." ++ srcTy]
                                   Nothing => []
                      in dErr ++ sErr
                    _ => []
                else []
              errsGlobalAddr : List String =
                if isPrefixOf "ld.global." opc || isPrefixOf "st.global." opc then
                  mapMaybe (\o =>
                    if isMemOperand o then
                      case regTyOf o of
                        Just rty => if isReg64Ty rty then Nothing
                                    else Just (opc ++ " global address " ++ o ++ " must be 64-bit, got " ++ rty)
                        Nothing => Nothing
                    else Nothing) ops
                else []
              errsSharedMov : List String =
                if opc == "mov.u32" || opc == "mov.u64" || opc == "mov.b32" || opc == "mov.b64" then
                  case ops of
                    [dst, src] =>
                      if elem (trim src) sharedSyms then
                        case regTyOf dst of
                          Just rty =>
                            let want64 = isSuffixOf "64" opc
                            in if want64 && not (isReg64Ty rty) then [opc ++ " dst " ++ dst ++ " width mismatch (" ++ rty ++ ")"]
                               else if not want64 && not (isReg32Ty rty) then [opc ++ " dst " ++ dst ++ " width mismatch (" ++ rty ++ ")"]
                               else []
                          Nothing => []
                      else []
                    _ => []
                else []
          in map (\r => opc ++ " requires a predicate at " ++ r) badPreds ++
             errsPopc ++ errsShift ++ errsCpAsync ++ errsFloatOp ++ errsInt32Op ++ errsWideOp ++ errsInt64Op ++ errsCvtOp ++ errsGlobalAddr ++ errsSharedMov

formatErrPreview : List String -> String
formatErrPreview [] = "ok"
formatErrPreview xs = fastConcat (intersperse "; " (take 3 xs))
                      ++ (if length xs > 3 then " (+" ++ show (minus (length xs) 3) ++ " more)" else "")

public export
checkPtxContract : (tier : PtxTier) -> Expectation -> GpuKernelSpec (ProfPtx tier) -> String -> ContractSummary
checkPtxContract tier want spec ptx =
  let ls         = map stripLineComment (lines ptx)
      decls      = concatMap registers ls
      shDecls    = mapMaybe parseSharedDeclBytes ls
      shSyms     = map Builtin.fst shDecls
      totalShB   = sum (map snd shDecls)
      regErrs    = checkRegUses decls ls
      insnErrs   = auditPtxInstructions decls shSyms ls
      (x,y,z)    = launchBlockDims spec.launch
      block      = show x ++ ", " ++ show y ++ ", " ++ show z
      threads    = x*y*z
      has        = flip isInfixOf (fastUnlines ls)
      needs      = \s => chk s (has s) "missing"
      omit       = \s => chk s (not (has s)) "forbidden"
      tc         = case tier of PtxSm86 => False; PtxBlackwell _ => True
      matrix     = case want of DenseMma _ _ => True; _ => False
      common     = [ needs (".version " ++ ptxIsa tier ++ "\n")
                   , needs (".target " ++ ptxArch tier ++ "\n")
                   , chk "matrix" (matrix == spec.usesTensorMma) "wrong contraction plan"
                   , needs ".address_size 64", needs (".visible .entry " ++ spec.name ++ "(")
                   , needs (".reqntid " ++ block), omit ".local", omit ".ftz", omit "multimem."
                   , omit "st.release.sys", omit "st.global.wt", omit "ld.acquire.sys", omit "nanosleep"
                   , chk "balanced" (checkBalancedText False ptx) "unbalanced braces"
                   , chk "team" (threads >= 1 && threads <= 1024 &&
                         (not spec.staticBill.needsWarpAlign || natMod threads 32 == 0)) block
                   , chk "scratch" (totalShB <= 49152 && totalShB == spec.staticBill.staticSharedBytes)
                         ("declared " ++ show totalShB ++ " bytes")
                   , chk "registers" (null regErrs) (formatErrPreview regErrs)
                   , chk "operands" (null insnErrs) (formatErrPreview insnErrs) ]
      limited = if tc && matrix then [] else map omit ["tcgen05", "tmem", "mbarrier."]
      check = case want of
        DenseMma dt tr => if tc then
          map needs [".reqntid 128, 1, 1", "mbarrier.init.shared::cta.b64", "tcgen05.alloc.cta_group::1",
                     "tcgen05.relinquish_alloc_permit", "fence.proxy.async.shared::cta",
                     "tcgen05.mma.cta_group::1.kind::f16", "tcgen05.commit.cta_group::1",
                     "mbarrier.try_wait.parity", "tcgen05.fence::after_thread_sync", "tcgen05.ld.sync",
                     "tcgen05.wait::ld.sync", "mbarrier.inval", "tcgen05.dealloc.cta_group::1",
                     if dt == "bf16" then "0x08100490" else "0x08100010"] ++
          [ omit "mma.sync.aligned", chk "TMEM" (spec.staticBill.tmemCols == 64 && totalShB == 6176) "bad layout" ]
          else map needs [ "mma.sync.aligned.m16n8k16.row.col.f32." ++ dt ++ "." ++ dt ++ ".f32"
                          , ".reqntid 128, 1, 1", "ldmatrix.sync.aligned.m8n8.x4.shared.b16"
                          , "ldmatrix.sync.aligned.m8n8.x2" ++ (if tr then "" else ".trans") ++ ".shared.b16"
                          , "cp.async.cg.shared", "cp.async.commit_group;", "cp.async.wait_group "
                          , "setp.ge.u64", "setp.gt.u64", "selp.b64", "setp.lt.u64" ]
        Scalar => map omit ["mma.sync.aligned", "cp.async.cg", "tcgen05"]
        StrictReduction op => [omit "shfl.sync.bfly", needs "bra ", needs op]
        WarpReduction => [needs "shfl.sync.bfly.b32"]
        Unordered => [needs "setp.neu.f32", omit "setp.ne.f32"]
  in MkContractSummary (common ++ limited ++ check)
