-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Independent checks over actual generated instructions, register widths
||| and declarations. Executability and spill counts require a real assembler.
module Contracts

import Data.List
import Data.List1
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

public export
record CheckItem where
  constructor MkCheckItem
  label  : String
  passed : Bool
  detail : String

stripLineComment : String -> String
stripLineComment s = pack (go (unpack s) False)
  where
    go : List Char -> Bool -> List Char
    go [] _ = []
    go ('\\' :: c :: rs) True = '\\' :: c :: go rs True
    go ('"' :: rs) inStr = '"' :: go rs (not inStr)
    go ('/' :: '/' :: _) False = []
    go (c :: rs) inStr = c :: go rs inStr

checkBalancedText : String -> Bool
checkBalancedText txt =
  go (unpack (fastUnlines (map stripLineComment (lines txt)))) [] False
  where
    go : List Char -> List Char -> Bool -> Bool
    go [] stk inStr = null stk && not inStr
    go ('\\' :: _ :: rs) stk True = go rs stk True
    go ('"' :: rs) stk inStr = go rs stk (not inStr)
    go (_ :: rs) stk True = go rs stk True
    go (c :: rs) stk False = case c of
      '{' => go rs ('}' :: stk) False
      '(' => go rs (')' :: stk) False
      '[' => go rs (']' :: stk) False
      '}' => case stk of ('}' :: s) => go rs s False; _ => False
      ')' => case stk of (')' :: s) => go rs s False; _ => False
      ']' => case stk of (']' :: s) => go rs s False; _ => False
      _   => go rs stk False

parseNatStr : String -> Maybe Nat
parseNatStr s = if s /= "" && all isDigit (unpack s) then Just (cast s) else Nothing

cleanWords : String -> List String
cleanWords line =
  let t = trim (stripLineComment line)
      s = case reverse (unpack t) of (';' :: rs) => trim (pack (reverse rs)); _ => t
  in words s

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

registers : String -> List RegDecl
registers line = case cleanWords line of
  [".reg", tyStr, spec] => case break (== '<') (unpack spec) of
    (pfx, '<' :: rest) => case break (== '>') rest of
      (num, '>' :: _) => maybe [] (\cnt => [MkRegDecl tyStr (pack pfx) cnt]) (parseNatStr (pack num))
      _ => []
    _ => []
  ".reg" :: t :: names => map (\v => MkRegDecl t (trim v) 1) (map trim (forget (split (== ',') (unwords names))))
  _ => []

parseSharedDeclBytes : String -> Maybe (String, Nat)
parseSharedDeclBytes line = case cleanWords line of
  (".shared" :: rest) => do
    arrTok <- last' rest
    let (nm, br) = break (== '[') (unpack arrTok)
    ('[' :: r1) <- pure br | _ => Nothing
    (']' :: _) <- pure (snd (span isDigit r1)) | _ => Nothing
    cnt <- parseNatStr (pack (fst (span isDigit r1)))
    let elemB : Nat =
          if any (\t => elem t rest) [".b8",".u8",".s8"] then 1
          else if any (\t => elem t rest) [".b16",".u16",".s16"] then 2
          else if any (\t => elem t rest) [".b64",".u64",".s64",".f64"] then 8
          else 4
    pure (pack nm, cnt * elemB)
  _ => Nothing

extractRegTokens : String -> List String
extractRegTokens s = goOut (unpack s) []
  where
    isReg : Char -> Bool
    isReg c = isAlphaNum c || c == '_' || c == '.'
    goOut : List Char -> List String -> List String
    goOut [] acc = reverse acc
    goOut ('%' :: rs) acc =
      let (tok, rest) = span isReg rs
      in goOut rest (("%" ++ pack tok) :: acc)
    goOut (_ :: rs) acc = goOut rs acc

splitRegName : String -> Maybe (String, Nat)
splitRegName tok = case unpack tok of
  ('%' :: rest) =>
    let (letters, digits) = span (\c => isAlpha c || c == '_') rest
    in if null digits then Just (tok, 0)
       else map ("%" ++ pack letters,) (parseNatStr (pack digits))
  _ => Nothing

lookupRegTy : List RegDecl -> String -> Maybe String
lookupRegTy decls tok = do
  (pfx, _) <- splitRegName tok
  (.ptxTy) <$> find (\rd => rd.regPfx == pfx) decls

isReg32Ty : String -> Bool
isReg32Ty t = elem t [".b32", ".u32", ".s32"]

isReg64Ty : String -> Bool
isReg64Ty t = elem t [".b64", ".u64", ".s64"]

ptxTyCompat : String -> String -> Bool
ptxTyCompat ty rty = case lookup ty compat of
  Just ok => elem rty ok
  Nothing => True
  where
    r16 : List String
    r16 = [".b16", ".u16", ".s16", ".b32", ".u32", ".s32"]
    r32 : List String
    r32 = [".s32", ".u32", ".b32"]
    r64 : List String
    r64 = [".s64", ".u64", ".b64"]
    r8 : List String
    r8 = [".s32", ".u32", ".b32", ".b16"]
    compat : List (String, List String)
    compat = [ ("f32", [".f32", ".b32"]), ("f64", [".f64", ".b64"])
             , ("f16", r16), ("bf16", r16), ("s16", r16), ("u16", r16), ("b16", r16)
             , ("s32", r32), ("u32", r32), ("b32", ".f32" :: r32)
             , ("s64", r64), ("u64", r64), ("b64", ".f64" :: r64)
             , ("s8", r8), ("u8", r8), ("b8", r8), ("pred", [".pred"]) ]

isImmToken : String -> Bool
isImmToken t = case unpack (trim t) of
  ('-' :: c :: _) => isDigit c
  (c :: _)        => isDigit c
  []              => False

stripBrackets : String -> String
stripBrackets = pack . filter (\c => not (elem c ['[', ']', '{', '}'])) . unpack . trim

splitInsn : String -> Maybe (String, List String)
splitInsn raw =
  let t = trim (unwords (cleanWords raw))
  in if t == "" || isPrefixOf "." t || isSuffixOf ":" t then Nothing else
       let body = if isPrefixOf "@" t then trim (snd (break isSpace t)) else t
           (opc, rest) = break isSpace body
       in if opc == "" then Nothing
          else Just (opc, if trim rest == "" then [] else map trim (forget (split (== ',') (trim rest))))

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
auditPtxInstructions decls sharedSyms = concatMap auditLine
  where
    regTyOf : String -> Maybe String
    regTyOf op = lookupRegTy decls (stripBrackets op)

    isMemOperand : String -> Bool
    isMemOperand = isPrefixOf "[" . trim

    checkReg : (String -> Bool) -> String -> (String -> String) -> List String
    checkReg ok op msg = maybe [] (\r => if ok r then [] else [msg r]) (regTyOf op)

    chkRegOperands : (String -> Bool) -> (String -> String) -> List String -> List String
    chkRegOperands ok msg = concatMap $ \o =>
      let t = stripBrackets o
      in if isMemOperand o || isImmToken t || elem t sharedSyms || isSpecialPtxReg t || isPrefixOf "0f" t || isPrefixOf "0d" t
           then [] else checkReg ok t (\r => msg (o ++ " (" ++ r ++ ")"))

    auditLine : String -> List String
    auditLine l = case splitInsn l of
      Nothing => []
      Just (opc, args) =>
        let (ops, preds) : (List String, List String) = case args of
              (p :: a :: b :: ps) =>
                if isPrefixOf "setp." opc then ([a, b], p :: ps)
                else if isPrefixOf "selp." opc then ([p, a, b], ps)
                else (args, [])
              _ => (args, [])
            pfx = any (flip isPrefixOf opc)
            sfx = any (flip isSuffixOf opc)
            chkW = \is64, o => if isImmToken o || (not is64 && isSpecialPtxReg (stripBrackets o)) then []
              else checkReg (if is64 then isReg64Ty else isReg32Ty) o
                     (\r => opc ++ " width mismatch " ++ o ++ " (" ++ r ++ ")")
            opErrs : List String =
              if elem opc ["popc.b64", "clz.b64", "popc.b32", "clz.b32"] then case ops of
                [dst, src] => checkReg isReg32Ty dst (\r => opc ++ " dst " ++ dst ++ " (" ++ r ++ ")")
                  ++ checkReg (if isSuffixOf ".b64" opc then isReg64Ty else isReg32Ty) src (\r => opc ++ " src " ++ src ++ " (" ++ r ++ ")")
                _ => [opc ++ " expects 2 operands"]
              else if elem opc ["shl.b64", "shr.s64", "shr.u64", "shr.b64"] then case ops of
                [dst, src, amt] =>
                  chkRegOperands (\r => isReg64Ty r || (isSuffixOf ".b64" opc && r == ".f64")) ((opc ++ " 64-bit operand ") ++) [dst, src]
                  ++ (if isImmToken amt then [] else checkReg isReg32Ty amt (\r => opc ++ " shift amt " ++ amt ++ " (" ++ r ++ ")"))
                _ => [opc ++ " expects 3 operands"]
              else if isPrefixOf "cp.async.cg." opc then case ops of
                _ :: src :: sz :: rest =>
                  (if trim sz == "16" then [] else [opc ++ " requires cp-size 16, got " ++ sz])
                  ++ checkReg isReg64Ty src (\r => opc ++ " global src " ++ src ++ " (" ++ r ++ ")")
                  ++ (case rest of
                        [] => []
                        [opt] => if isImmToken opt then []
                          else checkReg (\r => r == ".pred" || isReg32Ty r) opt (\r => opc ++ " 4th op " ++ opt ++ " (" ++ r ++ ")")
                        _ => [opc ++ " unexpected operand count: " ++ show (length ops)])
                _ => [opc ++ " unexpected operand count: " ++ show (length ops)]
              else if isPrefixOf "cvt." opc then case (reverse (forget (split (== '.') opc)), ops) of
                (srcTy :: dstTy :: _, [dst, src]) =>
                  checkReg (ptxTyCompat dstTy) dst (\r => opc ++ " dst " ++ dst ++ " (" ++ r ++ ") /= ." ++ dstTy)
                  ++ (if isImmToken src then [] else checkReg (ptxTyCompat srcTy) src (\r => opc ++ " src " ++ src ++ " (" ++ r ++ ") /= ." ++ srcTy))
                _ => []
              else if sfx [".f32", ".f64"] then
                let fTy = if isSuffixOf ".f64" opc then "f64" else "f32"
                in chkRegOperands (ptxTyCompat fTy) ((opc ++ " ." ++ fTy ++ " operand ") ++) ops
              else if sfx [".s32", ".u32"] && not (pfx ["ld.", "st.", "mul.wide.", "mad.wide.", "popc.", "clz."]) then
                chkRegOperands isReg32Ty ((opc ++ " 32-bit operand ") ++) ops
              else if elem opc ["mul.wide.u32", "mul.wide.s32"] then case ops of
                [d, a, b] => chkW True d ++ chkW False a ++ chkW False b
                _ => [opc ++ " expects 3 operands"]
              else if elem opc ["mad.wide.u32", "mad.wide.s32"] then case ops of
                [d, a, b, c] => chkW True d ++ chkW False a ++ chkW False b ++ chkW True c
                _ => [opc ++ " expects 4 operands"]
              else if sfx [".s64", ".u64", ".b64"] && not (pfx ["ld.", "st.", "mul.wide.", "popc.", "clz."]) then
                if isPrefixOf "mbarrier." opc then case ops of
                  [dst, a, n] => if isPrefixOf "mbarrier.try_wait.parity." opc && isMemOperand a && regTyOf dst == Just ".pred" && regTyOf n == Just ".u32" then [] else [opc ++ " expects pred, [barrier], u32"]
                  [a, n] => if isPrefixOf "mbarrier.init." opc && isMemOperand a && isImmToken n then [] else [opc ++ " expects [barrier], count"]
                  [a] => if isPrefixOf "mbarrier.inval." opc && isMemOperand a then [] else [opc ++ " expects [barrier]"]
                  _ => [opc ++ " invalid barrier operands"]
                else if isPrefixOf "mov.b64" opc && any (isPrefixOf "{" . trim) ops then []
                else let ok64 = \r => isReg64Ty r || (isSuffixOf ".b64" opc && r == ".f64")
                     in chkRegOperands ok64 ((opc ++ " 64-bit operand ") ++) ops
              else []
            extraErrs : List String =
              (if pfx ["ld.global.", "st.global."] then
                concatMap (\o => if isMemOperand o then checkReg isReg64Ty o (\r => opc ++ " global addr " ++ o ++ " (" ++ r ++ ")") else []) ops
               else []) ++
              (if elem opc ["mov.u32", "mov.u64", "mov.b32", "mov.b64"] then case ops of
                [dst, src] => if elem (trim src) sharedSyms
                  then checkReg (if isSuffixOf "64" opc then isReg64Ty else isReg32Ty) dst (\r => opc ++ " dst " ++ dst ++ " (" ++ r ++ ")")
                  else []
                _ => [] else []) ++
              (if sfx [".s64", ".u64", ".b64"] && pfx ["shl.", "shr."] && length ops /= 3
                then [opc ++ " expects 3 operands"] else [])
        in map (\r => opc ++ " requires predicate at " ++ r) (filter (\r => regTyOf r /= Just ".pred") preds) ++ opErrs ++ extraErrs

formatErrPreview : List String -> String
formatErrPreview [] = "ok"
formatErrPreview xs = fastConcat (intersperse "; " (take 3 xs))
                      ++ (if length xs > 3 then " (+" ++ show (minus (length xs) 3) ++ " more)" else "")

public export
checkPtxContract : (tier : PtxTier) -> Expectation -> GpuKernelSpec (ProfPtx tier) -> String -> List CheckItem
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
      needs      = \s => MkCheckItem s (has s) "missing"
      omit       = \s => MkCheckItem s (not (has s)) "forbidden"
      chk        = MkCheckItem
      tc         = case tier of PtxSm86 => False; PtxBlackwell _ => True
      matrix     = case want of DenseMma _ _ => True; _ => False
      common     = [ needs (".version " ++ ptxIsa tier ++ "\n")
                   , needs (".target " ++ ptxArch tier ++ "\n")
                   , chk "matrix" (matrix == spec.usesTensorMma) "wrong contraction plan"
                   , needs ".address_size 64", needs (".visible .entry " ++ spec.name ++ "(")
                   , needs (".reqntid " ++ block), omit ".local", omit ".ftz", omit "multimem."
                   , omit "st.release.sys", omit "st.global.wt", omit "ld.acquire.sys", omit "nanosleep"
                   , chk "balanced" (checkBalancedText ptx) "unbalanced braces"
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
  in common ++ limited ++ check
