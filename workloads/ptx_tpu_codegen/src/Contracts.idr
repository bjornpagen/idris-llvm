-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Independent `%default total` contract checkers for emitted NVIDIA PTX ISA 8.0
||| (`sm_86`) and OpenXLA StableHLO MLIR artifacts.
|||
||| Follows testing-by-search: checks ISA/MLIR semantic contracts (directives,
||| delimiter balance, register declaration & width/type soundness, sm_86 48 KiB
||| static shared-memory cap, cp.async/popc/clz/shift operand widths, MLIR hex
||| float literal widths, tensor shapes/dtypes, refusal boundaries) — NEVER
||| brittle SSA names or register numbers.
module Contracts

import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Schedule.Spec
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

startsWithChars : List Char -> List Char -> Bool
startsWithChars []        _         = True
startsWithChars (_ :: _)  []        = False
startsWithChars (p :: ps) (c :: cs) = p == c && startsWithChars ps cs

public export
hasSubstr : String -> String -> Bool
hasSubstr needle hay = go (unpack needle) (unpack hay)
  where
    go : List Char -> List Char -> Bool
    go [] _         = True
    go _  []        = False
    go ns (c :: cs) = startsWithChars ns (c :: cs) || go ns cs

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

parseHexChars : List Char -> Maybe Integer
parseHexChars [] = Nothing
parseHexChars cs = go cs 0
  where
    hexVal : Char -> Maybe Integer
    hexVal c =
      if c >= '0' && c <= '9' then Just (cast (ord c - ord '0'))
      else if c >= 'a' && c <= 'f' then Just (cast (10 + ord c - ord 'a'))
      else if c >= 'A' && c <= 'F' then Just (cast (10 + ord c - ord 'A'))
      else Nothing

    go : List Char -> Integer -> Maybe Integer
    go [] acc = Just acc
    go (c :: rs) acc = do
      d <- hexVal c
      go rs (acc * 16 + d)

activeBitsInt : Integer -> Nat
activeBitsInt n = if n <= 0 then 0 else go 65 n 0
  where
    go : Nat -> Integer -> Nat -> Nat
    go Z _ acc = acc
    go (S k) v acc = if v <= 0 then acc else go k (v `div` 2) (S acc)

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

-- 3. PTX ISA 8.0 (`sm_86`) Contract Checker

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
           Nothing  => Nothing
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
        Just (opc, ops) =>
          let errsPopc : List String =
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
                          in if isPrefixOf "%p" tok || isImmToken tok || isPrefixOf "0f" tok || isPrefixOf "0d" tok then Nothing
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
                          in if isPrefixOf "%p" tok || isImmToken tok || elem tok sharedSyms || isSpecialPtxReg tok then Nothing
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
                          in if isPrefixOf "%p" tok || isImmToken tok || elem tok sharedSyms then Nothing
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
          in errsPopc ++ errsShift ++ errsCpAsync ++ errsFloatOp ++ errsInt32Op ++ errsWideOp ++ errsInt64Op ++ errsCvtOp ++ errsGlobalAddr ++ errsSharedMov

formatErrPreview : List String -> String
formatErrPreview [] = "ok"
formatErrPreview xs = fastConcat (intersperse "; " (take 3 xs))
                      ++ (if length xs > 3 then " (+" ++ show (minus (length xs) 3) ++ " more)" else "")

public export
checkPtxContract : WorkloadCase -> GpuKernelSpec -> String -> ContractSummary
checkPtxContract wc spec ptx =
  let ls         = lines ptx
      decls      = mapMaybe parseRegDeclLine ls
      shDecls    = mapMaybe parseSharedDeclBytes ls
      shSyms     = map Builtin.fst shDecls
      totalShB   = foldl (\acc, (_, b) => acc + b) 0 shDecls
      regErrs    = checkRegUses decls ls
      insnErrs   = auditPtxInstructions decls shSyms ls
      wantLaunch = (if spec.usesTensorMma || spec.usesWarpReduce then ".reqntid " else ".maxntid ")
                   ++ show spec.blockX ++ ", " ++ show spec.blockY ++ ", " ++ show spec.blockZ
      ctaThreads = spec.blockX * spec.blockY * spec.blockZ
      hasFp8     = any (\n => n.ty == TF8E4M3 || n.ty == TF8E5M2) wc.graph.nodes
      fp8BadCvt  = hasFp8 && hasSubstr "cvt.f32.u32" ptx
      baseChecks : List CheckItem
      baseChecks =
        [ chk "PTX header (.version 8.0 / .target sm_86 / .address_size 64)"
              (hasSubstr ".version 8.0" ptx && hasSubstr ".target sm_86" ptx && hasSubstr ".address_size 64" ptx)
              "header directives present"
        , chk "PTX balanced delimiters"
              (checkBalancedText False ptx)
              "balanced {}, (), []"
        , chk "PTX zero .local spills"
              (not (hasSubstr ".local" ptx))
              "no .local declarations"
        , chk "PTX zero commented-out MMA placeholders"
              (not (hasSubstr "// mma.sync" ptx))
              "no commented-out // mma.sync"
        , chk ("PTX entry .visible .entry " ++ spec.name)
              (hasSubstr (".visible .entry " ++ spec.name ++ "(") ptx)
              ("entry " ++ spec.name)
        , chk ("PTX launch directive (" ++ wantLaunch ++ ", threads=" ++ show ctaThreads ++ " <= 1024)")
              (hasSubstr wantLaunch ptx && ctaThreads >= 1 && ctaThreads <= 1024
               && (not (spec.usesTensorMma || spec.usesWarpReduce) || natMod ctaThreads 32 == 0))
              wantLaunch
        , chk ("PTX sm_86 static .shared <= 48 KiB (used " ++ show totalShB ++ "B)")
              (totalShB <= 49152)
              (show totalShB ++ "B / 49152B")
        , chk "PTX all register references declared and in-bounds"
              (isNil regErrs)
              (formatErrPreview regErrs)
        , chk "PTX ISA operand-width & type rules (popc/clz/shift/cp.async/float)"
              (isNil insnErrs)
              (formatErrPreview insnErrs)
        , chk "PTX no silent FP8->F32 cvt.f32.u32 misinterpretation"
              (not fp8BadCvt)
              (if fp8BadCvt then "BUG: emitted cvt.f32.u32 on FP8 graph" else "ok")
        ]
      specChecks : List CheckItem
      specChecks = case wc.ptxExpect of
        PtxExpectAmpereMma dt =>
          let mmaSig = "mma.sync.aligned.m16n8k16.row.col.f32." ++ dt ++ "." ++ dt ++ ".f32"
          in [ chk ("PTX Ampere MMA instruction (" ++ mmaSig ++ ")")
                   (hasSubstr mmaSig ptx) mmaSig
             , chk "PTX ldmatrix x4 + x2.trans + cp.async.cg pipeline"
                   (hasSubstr "ldmatrix.sync.aligned.m8n8.x4.shared.b16" ptx
                    && hasSubstr "ldmatrix.sync.aligned.m8n8.x2.trans.shared.b16" ptx
                    && hasSubstr "cp.async.cg.shared" ptx
                    && hasSubstr "cp.async.commit_group;" ptx
                    && hasSubstr "cp.async.wait_group " ptx)
                   "ldmatrix + cp.async.cg pipeline"
             , chk "PTX Ampere MMA uses .reqntid 128, 1, 1"
                   (hasSubstr ".reqntid 128, 1, 1" ptx)
                   ".reqntid 128, 1, 1"
             ]
        PtxExpectAmpereMmaTail dt =>
          let mmaSig = "mma.sync.aligned.m16n8k16.row.col.f32." ++ dt ++ "." ++ dt ++ ".f32"
          in [ chk ("PTX permitted-tail Ampere MMA (" ++ mmaSig ++ ")")
                   (hasSubstr mmaSig ptx
                    && hasSubstr "ldmatrix.sync.aligned.m8n8.x4.shared.b16" ptx
                    && hasSubstr "cp.async.cg.shared" ptx)
                   mmaSig
             , chk "PTX permitted-tail bounds guards (copy zero-fill + epilogue predicate)"
                   (hasSubstr "setp.ge.u64" ptx && hasSubstr "setp.gt.u64" ptx
                    && hasSubstr "selp.b64" ptx && hasSubstr "setp.lt.u64" ptx)
                   "bounds guards present"
             ]
        PtxExpectScalarNoMma =>
          [ chk "PTX scalar fallback forbids Ampere dense MMA and cp.async.cg"
                (not (hasSubstr "mma.sync.aligned" ptx) && not (hasSubstr "cp.async.cg" ptx))
                "no mma.sync.aligned / cp.async.cg"
          ]
        PtxExpectStrictReduce =>
          [ chk "PTX strict FP32 reduction forbids shfl.sync.bfly reordering"
                (not (hasSubstr "shfl.sync.bfly" ptx))
                "zero warp-butterfly shuffles"
          , chk "PTX strict FP32 reduction emits sequential loop"
                (hasSubstr "bra " ptx && hasSubstr "add.rn.f32" ptx)
                "sequential loop + add.rn.f32"
          ]
        PtxExpectStrictReduceF64 =>
          [ chk "PTX strict FP64 reduction forbids shfl.sync.bfly reordering"
                (not (hasSubstr "shfl.sync.bfly" ptx))
                "zero warp-butterfly shuffles"
          , chk "PTX strict FP64 reduction emits sequential FP64 loop"
                (hasSubstr "bra " ptx && hasSubstr "add.rn.f64" ptx)
                "sequential loop + add.rn.f64"
          ]
        PtxExpectWarpReduce =>
          [ chk "PTX contracted reduction emits warp-butterfly shfl.sync.bfly.b32 + .reqntid"
                (hasSubstr "shfl.sync.bfly.b32" ptx && hasSubstr ".reqntid " ptx)
                "shfl.sync.bfly.b32 + .reqntid"
          ]
        PtxExpectFNeUnordered =>
          [ chk "PTX AluFNe emits unordered setp.neu.f32 (NaN != NaN is True)"
                (hasSubstr "setp.neu.f32" ptx && not (hasSubstr "setp.ne.f32" ptx))
                (if hasSubstr "setp.ne.f32" ptx then "BUG: emitted ordered setp.ne.f32 (returns False on NaN)" else "setp.neu.f32")
          ]
        PtxExpectScalarOrRefusalNoMma =>
          [ chk "PTX indexed packed4 forbids Ampere dense MMA"
                (not (hasSubstr "mma.sync.aligned" ptx))
                "no dense Ampere MMA"
          ]
  in MkContractSummary (baseChecks ++ specChecks)

-- 4. OpenXLA StableHLO MLIR Contract Checker

fmtTensor : List Nat -> String -> String
fmtTensor [] dt = "tensor<" ++ dt ++ ">"
fmtTensor ds dt = "tensor<" ++ fastConcat (intersperse "x" (map show ds)) ++ "x" ++ dt ++ ">"

dtypeBitsByName : String -> Maybe Nat
dtypeBitsByName "f32"      = Just 32
dtypeBitsByName "bf16"     = Just 16
dtypeBitsByName "f16"      = Just 16
dtypeBitsByName "f8E5M2"   = Just 8
dtypeBitsByName "f8E4M3FN" = Just 8
dtypeBitsByName "i32"      = Just 32
dtypeBitsByName "i64"      = Just 64
dtypeBitsByName _          = Nothing

||| Audit every `dense<...> : tensor<...xDTYPE>` line against LLVM 24 MLIR
||| `AsmParser::parseFloatFromIntegerLiteral` (`Parser.cpp:436-465`):
||| - Forbids leading minus on hexadecimal float literals (`-0x...`)
||| - Checks every `0xHEX` token inside `dense<...>` has `activeBits <= bitwidth(DTYPE)`
||| - For `f8E4M3FN` (no infinities), forbids NaN encodings `0x7F`/`0xFF`
auditMlirHexLiterals : List String -> List String
auditMlirHexLiterals = concatMap checkLine
  where
    findAfter : String -> String -> Maybe String
    findAfter pat s = go (unpack pat) (unpack s)
      where
        go : List Char -> List Char -> Maybe String
        go _ [] = Nothing
        go ps cs@(_ :: tl) =
          if startsWithChars ps cs
            then Just (pack (drop (length ps) cs))
            else go ps tl

    ||| Structurally total extractor of all `0x...` hex digit sequences inside a string.
    extractHexTokens : String -> List String
    extractHexTokens s = scanOut (unpack s) []
      where
        mutual
          scanOut : List Char -> List String -> List String
          scanOut [] acc = reverse acc
          scanOut ('0' :: 'x' :: rs) acc = scanHex rs [] acc
          scanOut (_ :: rs) acc = scanOut rs acc

          scanHex : List Char -> List Char -> List String -> List String
          scanHex [] cur acc =
            reverse (if isNil cur then acc else pack (reverse cur) :: acc)
          scanHex (c :: rs) cur acc =
            if isHexDigit c then scanHex rs (c :: cur) acc
            else scanOut rs (if isNil cur then acc else pack (reverse cur) :: acc)

    checkHexToken : String -> String -> Maybe String
    checkHexToken elemStr hexStr = do
      bits <- dtypeBitsByName elemStr
      val  <- parseHexChars (unpack hexStr)
      let act = activeBitsInt val
      if act > bits
        then Just ("hex literal 0x" ++ hexStr ++ " (" ++ show act ++ " active bits) overflows "
                   ++ elemStr ++ " (" ++ show bits ++ " bits)")
        else if elemStr == "f8E4M3FN" && (val == 0x7F || val == 0xFF)
          then Just ("hex literal 0x" ++ hexStr ++ " is NaN in f8E4M3FN (no infinities)")
          else Nothing

    checkLine : String -> List String
    checkLine l =
      case findAfter "dense<" l of
        Nothing => []
        Just afterDense =>
          let (litBodyCs, restAfterAngle) = span (\c => c /= '>') (unpack afterDense)
              litBody = pack litBodyCs
              negHexErr : List String =
                if hasSubstr "-0x" litBody
                  then ["illegal leading minus on hexadecimal float literal in dense<" ++ litBody ++ "> (MLIR Parser.cpp:447)"]
                  else []
              hexToks = extractHexTokens litBody
              restStr = pack restAfterAngle
              elemStrM : Maybe String = do
                afterTensor <- findAfter "tensor<" restStr
                let (tyBody, _) = span (\c => c /= '>') (unpack afterTensor)
                pure (pack (reverse (fst (span (\c => c /= 'x') (reverse tyBody)))))
              tokErrs : List String =
                case elemStrM of
                  Nothing => []
                  Just elemStr => mapMaybe (checkHexToken elemStr) hexToks
          in negHexErr ++ tokErrs

auditDotGeneralPrecision : List String -> List String
auditDotGeneralPrecision ls = concatMap checkLine ls
  where
    countStr : String -> String -> Nat
    countStr needle hay = go (unpack needle) (unpack hay)
      where
        go : List Char -> List Char -> Nat
        go [] _ = 0
        go _ [] = 0
        go ns cs@(_ :: tl) = (if startsWithChars ns cs then 1 else 0) + go ns tl

    checkLine : String -> List String
    checkLine l =
      if hasSubstr "stablehlo.dot_general" l then
        let algErr : List String =
              if hasSubstr "dot_algorithm<" l && (hasSubstr "precision HIGH" l || hasSubstr "precision HIGHEST" l)
                then ["dot_general with explicit algorithm forbids non-DEFAULT precision_config"]
                else []
            precErr : List String =
              if hasSubstr "precision_config" l then
                let cnt = countStr "#stablehlo<precision " l
                in if cnt == 2 then []
                   else ["dot_general precision_config must carry 2 #stablehlo<precision ...> entries, got " ++ show cnt]
              else []
        in algErr ++ precErr
      else []

checkReduceSyntaxValid : String -> Bool
checkReduceSyntaxValid mlir =
  let isGeneric = hasSubstr "\"stablehlo.reduce\"(" mlir && hasSubstr "^bb0(" mlir && hasSubstr "dimensions = " mlir
      isApplies = hasSubstr "stablehlo.reduce(" mlir && hasSubstr "init:" mlir && hasSubstr "applies " mlir && hasSubstr "across dimensions = [" mlir
      isReducer = hasSubstr "stablehlo.reduce(" mlir && hasSubstr "init:" mlir && hasSubstr "across dimensions = [" mlir && hasSubstr "reducer(" mlir
  in isGeneric || isApplies || isReducer

public export
checkShloContract : WorkloadCase -> String -> ContractSummary
checkShloContract wc mlir =
  let ls      = lines mlir
      hexErrs = auditMlirHexLiterals ls
      dotErrs = auditDotGeneralPrecision ls
      baseChecks : List CheckItem
      baseChecks =
        [ chk "StableHLO balanced delimiters ({}, (), [], <>)"
              (checkBalancedText True mlir)
              "balanced delimiters"
        , chk "StableHLO module & public func.func & return present"
              (hasSubstr "module @" mlir && hasSubstr "func.func public @" mlir && hasSubstr "return %" mlir)
              "module + func.func + return"
        , chk "StableHLO hex float literals fit target dtype bitwidth (LLVM 24 AsmParser rule)"
              (isNil hexErrs)
              (formatErrPreview hexErrs)
        , chk "StableHLO dot_general algorithm / precision_config compatibility"
              (isNil dotErrs)
              (formatErrPreview dotErrs)
        ]
      checkDot : List Nat -> String -> List Nat -> String -> List Nat -> String -> List CheckItem
      checkDot lSh lDt rSh rDt oSh oDt =
        let lT = fmtTensor lSh lDt
            rT = fmtTensor rSh rDt
            oT = fmtTensor oSh oDt
            sig = "(" ++ lT ++ ", " ++ rT ++ ") -> " ++ oT
            swappedOk =
              if wc.caseId == "w1e_aligned_dense_swapped_f32_64x64x32"
                then hasSubstr "(%arg1, %arg0)" mlir
                else hasSubstr "(%arg0, %arg1)" mlir
        in [ chk ("StableHLO dot_general exact tensor signature " ++ sig)
                 (hasSubstr "stablehlo.dot_general" mlir && hasSubstr sig mlir)
                 sig
           , chk "StableHLO dot_general contracting dimensions [1] x [0]"
                 (hasSubstr "lhs_contracting_dimensions = [1]" mlir
                  && hasSubstr "rhs_contracting_dimensions = [0]" mlir)
                 "lhs=[1], rhs=[0]"
           , chk "StableHLO dot_general operand slot order matches UOp graph"
                 swappedOk
                 (if wc.caseId == "w1e_aligned_dense_swapped_f32_64x64x32" then "(%arg1, %arg0)" else "(%arg0, %arg1)")
           ]
      checkRed : List Nat -> List Nat -> String -> String -> List CheckItem
      checkRed inSh outSh dt combOp =
        let inT  = fmtTensor inSh dt
            scT  = fmtTensor [] dt
            outT = fmtTensor outSh dt
            sig  = "(" ++ inT ++ ", " ++ scT ++ ") -> " ++ outT
        in [ chk ("StableHLO reduce exact tensor signature " ++ sig)
                 (hasSubstr "stablehlo.reduce" mlir && hasSubstr sig mlir)
                 sig
           , chk "StableHLO reduce valid MLIR syntax (generic / applies / reducer)"
                 (checkReduceSyntaxValid mlir)
                 "valid OpenXLA StableHLO reduce syntax"
           , chk ("StableHLO reduce combiner " ++ combOp ++ " and stablehlo.return")
                 (hasSubstr combOp mlir && (hasSubstr "stablehlo.return" mlir || hasSubstr "applies " mlir))
                 combOp
           ]
      specChecks : List CheckItem
      specChecks = case wc.tpuExpect of
        TpuExpectDotGeneral lSh lDt rSh rDt oSh oDt =>
          checkDot lSh lDt rSh rDt oSh oDt
        TpuExpectDotOrRefusal lSh lDt rSh rDt oSh oDt _ =>
          checkDot lSh lDt rSh rDt oSh oDt
        TpuExpectReduce inSh outSh dt combOp =>
          checkRed inSh outSh dt combOp
        TpuExpectReduceOrRefusal inSh outSh dt combOp _ =>
          checkRed inSh outSh dt combOp
        TpuExpectRefusal reason =>
          [ badItem ("StableHLO MUST REFUSE: " ++ reason) "unexpectedly emitted MLIR instead of refusing" ]
  in MkContractSummary (baseChecks ++ specChecks)
