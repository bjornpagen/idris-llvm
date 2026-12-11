-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed canonical LLVM 24 text-IR builder, block/PHI arena, metadata & constant
||| pools, runtime ABI declaration table, and clean `OpsCallbacks` seam for
||| pure-Idris lowering of the closed 45-op Scoped-Region UOp IR.
module UOp.Emit.LLVM.EmitIR

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Emit.Analysis
import UOp.Emit.Driver
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- 1. Typed LLVM 24 Types & Values (malformed type/operand pairings unrepresentable)

public export
data LlvmTy : Type where
  LLVoid   : LlvmTy
  LLPtr    : LlvmTy
  LLI      : (bits : Nat) -> LlvmTy
  LLHalf   : LlvmTy
  LLBFloat : LlvmTy
  LLFloat  : LlvmTy
  LLDouble : LlvmTy
  LLArray  : (count : Nat) -> LlvmTy -> LlvmTy
  LLStruct : (packed : Bool) -> List LlvmTy -> LlvmTy

mutual
  public export
  eqLlvmTy : LlvmTy -> LlvmTy -> Bool
  eqLlvmTy LLVoid   LLVoid   = True
  eqLlvmTy LLPtr    LLPtr    = True
  eqLlvmTy (LLI a)  (LLI b)  = a == b
  eqLlvmTy LLHalf   LLHalf   = True
  eqLlvmTy LLBFloat LLBFloat = True
  eqLlvmTy LLFloat  LLFloat  = True
  eqLlvmTy LLDouble LLDouble = True
  eqLlvmTy (LLArray n1 t1) (LLArray n2 t2) = n1 == n2 && eqLlvmTy t1 t2
  eqLlvmTy (LLStruct p1 ts1) (LLStruct p2 ts2) = p1 == p2 && eqLlvmTyList ts1 ts2
  eqLlvmTy _ _ = False

  eqLlvmTyList : List LlvmTy -> List LlvmTy -> Bool
  eqLlvmTyList []        []        = True
  eqLlvmTyList (a :: as) (b :: bs) = eqLlvmTy a b && eqLlvmTyList as bs
  eqLlvmTyList _         _         = False

public export
Eq LlvmTy where
  (==) = eqLlvmTy

mutual
  public export
  showLlvmTy : LlvmTy -> String
  showLlvmTy LLVoid   = "void"
  showLlvmTy LLPtr    = "ptr"
  showLlvmTy (LLI n)  = "i" ++ show n
  showLlvmTy LLHalf   = "half"
  showLlvmTy LLBFloat = "bfloat"
  showLlvmTy LLFloat  = "float"
  showLlvmTy LLDouble = "double"
  showLlvmTy (LLArray n el) = "[" ++ show n ++ " x " ++ showLlvmTy el ++ "]"
  showLlvmTy (LLStruct packed fs) =
    let inner = "{ " ++ showLlvmTyList fs ++ " }"
    in if packed then "<" ++ inner ++ ">" else inner

  showLlvmTyList : List LlvmTy -> String
  showLlvmTyList []        = ""
  showLlvmTyList [t]       = showLlvmTy t
  showLlvmTyList (t :: ts) = showLlvmTy t ++ ", " ++ showLlvmTyList ts

public export
Show LlvmTy where
  show = showLlvmTy

public export
llI1 : LlvmTy
llI1 = LLI 1

public export
llI8 : LlvmTy
llI8 = LLI 8

public export
llI16 : LlvmTy
llI16 = LLI 16

public export
llI32 : LlvmTy
llI32 = LLI 32

public export
llI64 : LlvmTy
llI64 = LLI 64

public export
llHeaderTy : LlvmTy
llHeaderTy = LLStruct False [llI32, llI32]

public export
llBuilderTy : LlvmTy
llBuilderTy = LLStruct False [LLPtr, llI64, llI64, llI64]

public export
isIntLlvmTy : LlvmTy -> Bool
isIntLlvmTy (LLI _) = True
isIntLlvmTy _       = False

public export
intLlvmBits : LlvmTy -> Nat
intLlvmBits (LLI n) = n
intLlvmBits _       = 0

public export
record LlvmVal where
  constructor MkLlvmVal
  ty  : LlvmTy
  ref : String

public export
Eq LlvmVal where
  a == b = a.ty == b.ty && a.ref == b.ref

public export
showTypedVal : LlvmVal -> String
showTypedVal v = showLlvmTy v.ty ++ " " ++ v.ref

public export
valUnit : LlvmVal
valUnit = MkLlvmVal llI8 "0"

public export
valTrue : LlvmVal
valTrue = MkLlvmVal llI1 "true"

public export
valFalse : LlvmVal
valFalse = MkLlvmVal llI1 "false"

public export
valNullPtr : LlvmVal
valNullPtr = MkLlvmVal LLPtr "null"

public export
valI8 : Nat -> LlvmVal
valI8 n = MkLlvmVal llI8 (show n)

public export
valI32 : Nat -> LlvmVal
valI32 n = MkLlvmVal llI32 (show n)

public export
valI64 : Nat -> LlvmVal
valI64 n = MkLlvmVal llI64 (show n)

public export
valIntZero : LlvmTy -> LlvmVal
valIntZero t = MkLlvmVal t "0"

public export
valPoison : LlvmTy -> LlvmVal
valPoison t = MkLlvmVal t "poison"

public export
valGlobalPtr : String -> LlvmVal
valGlobalPtr sym = MkLlvmVal LLPtr sym

public export
maskIntConstVal : LlvmTy -> Integer -> LlvmVal
maskIntConstVal t@(LLI bw) raw =
  let m : Integer = pow2Int bw
      r = raw `mod` m
      u = if r < 0 then r + m else r
  in MkLlvmVal t (show u)
  where
    pow2Int : Nat -> Integer
    pow2Int Z     = 1
    pow2Int (S k) = 2 * pow2Int k
maskIntConstVal t raw = MkLlvmVal t (show raw)

-- 2. LLVM Identifier & Byte-String Escaping

isBareLlvmIdentChar : Char -> Bool
isBareLlvmIdentChar c =
     (c >= 'a' && c <= 'z')
  || (c >= 'A' && c <= 'Z')
  || (c >= '0' && c <= '9')
  || c == '_' || c == '.' || c == '$' || c == '-'

isBareStartChar : Char -> Bool
isBareStartChar c =
     (c >= 'a' && c <= 'z')
  || (c >= 'A' && c <= 'Z')
  || c == '_' || c == '.' || c == '$'

hexNib : Nat -> Char
hexNib n = if n < 10 then chr (ord '0' + cast n) else chr (ord 'A' + cast (minus n 10))

public export
escapeLlvmString : String -> String
escapeLlvmString s = concatMap esc (unpack s)
  where
    esc : Char -> String
    esc c =
      let code : Nat = cast (ord c)
      in if code >= 32 && code < 127 && c /= '"' && c /= '\\'
           then singleton c
           else "\\" ++ pack [hexNib ((code `div` 16) `mod` 16), hexNib (code `mod` 16)]

isBareIdent : String -> Bool
isBareIdent s =
  case unpack s of
    []        => False
    (c :: cs) => isBareStartChar c && all isBareLlvmIdentChar cs

public export
llvmGlobalName : String -> String
llvmGlobalName nm =
  if isBareIdent nm then "@" ++ nm else "@\"" ++ escapeLlvmString nm ++ "\""

public export
llvmLocalName : String -> String
llvmLocalName nm =
  if isBareIdent nm then "%" ++ nm else "%\"" ++ escapeLlvmString nm ++ "\""

public export
llvmLabelDef : String -> String
llvmLabelDef nm =
  if isBareIdent nm then nm ++ ":" else "\"" ++ escapeLlvmString nm ++ "\":"

public export
llvmLabelRef : String -> String
llvmLabelRef nm = "label " ++ llvmLocalName nm

-- 3. Type Lowering & Pointer/Range Facts (mirroring core/Emit/LLVM/Constants.cpp)

mutual
  public export
  lowerTy : LayoutTable -> Ty -> LlvmTy
  lowerTy _   TUnit         = llI8
  lowerTy _   TBool         = llI1
  lowerTy _   (TInt w _)    = LLI (widthBits w)
  lowerTy _   TF64          = LLDouble
  lowerTy _   TF32          = LLFloat
  lowerTy _   TF16          = LLHalf
  lowerTy _   TBF16         = LLBFloat
  lowerTy _   TChar         = llI32
  lowerTy _   TBig          = llI64
  lowerTy _   THandle       = llI64
  lowerTy _   TBuilder      = llBuilderTy
  lowerTy tbl (TSum sid) =
    case findSum sid tbl of
      Just si =>
        if si.maxCellBytes == 0 then
          case si.repr of
            SLPureEnum n => if n <= 256 then llI8 else llI16
            _            => llI8
        else LLPtr
      Nothing => LLPtr
  lowerTy tbl (TProd elems) =
    case elems of
      [] => llI8
      xs => LLStruct False (lowerTyList tbl xs)
  lowerTy _ _ = LLPtr

  lowerTyList : LayoutTable -> List Ty -> List LlvmTy
  lowerTyList _   []        = []
  lowerTyList tbl (t :: ts) = lowerTy tbl t :: lowerTyList tbl ts

public export
isObjectArrayTy : Ty -> Bool
isObjectArrayTy (TIOArray el)  = isManagedTy el
isObjectArrayTy (TArray _ el)  = isManagedTy el
isObjectArrayTy (TLArray _ el) = isManagedTy el
isObjectArrayTy _              = False

public export
arrayHeaderBytes : Ty -> Nat
arrayHeaderBytes ty@(TIOArray _) = 16
arrayHeaderBytes ty              = if isObjectArrayTy ty then 16 else 8

public export
record PtrFacts where
  constructor MkPtrFacts
  nonNull    : Bool
  align      : Nat
  derefBytes : Nat

public export
noPtrFacts : PtrFacts
noPtrFacts = MkPtrFacts False 0 0

public export
ptrFactsFor : LayoutTable -> Ty -> PtrFacts
ptrFactsFor _   TStr          = MkPtrFacts True 8 24
ptrFactsFor _   (TMemo _)     = MkPtrFacts True 8 24
ptrFactsFor _   TBuffer       = MkPtrFacts True 8 8
ptrFactsFor _   (TIOArray _)  = MkPtrFacts True 8 16
ptrFactsFor tbl (TIORef el)   = MkPtrFacts True 8 (8 + layoutTySize tbl el)
ptrFactsFor tbl (TArray _ el)  = MkPtrFacts True (maxOf (alignBytes (layoutTyAlign tbl el)) 1) 0
ptrFactsFor tbl (TLArray _ el) = MkPtrFacts True (maxOf (alignBytes (layoutTyAlign tbl el)) 1) 0
ptrFactsFor _   TReuseTok     = MkPtrFacts False 8 0
ptrFactsFor tbl (TSum sid) =
  case findSum sid tbl of
    Nothing => noPtrFacts
    Just si =>
      case (si.repr, si.ctors) of
        (SLSingle, (c0 :: _)) =>
          MkPtrFacts True (maxOf (alignBytes (ctorAlign c0)) 8) (ctorTotalBytes c0)
        (SLTagged _, cs@(_ :: _)) =>
          let minB = foldl (\acc, cl => if ctorTotalBytes cl < acc then ctorTotalBytes cl else acc)
                           (ctorTotalBytes (head cs)) cs
          in MkPtrFacts True 8 (maxOf minB 8)
        _ => noPtrFacts
ptrFactsFor _ _ = noPtrFacts

public export
record IntRange where
  constructor MkIntRange
  bits : Nat
  hi   : Nat

public export
intRangeFor : LayoutTable -> Ty -> Maybe IntRange
intRangeFor _   TChar      = Just (MkIntRange 32 0x110000)
intRangeFor tbl (TSum sid) =
  case findSum sid tbl of
    Just si =>
      if si.maxCellBytes == 0 then
        case si.repr of
          SLPureEnum n =>
            let bw : Nat = if n <= 256 then 8 else 16
                lim : Nat = if n <= 256 then 256 else 65536
            in if n > 0 && n < lim then Just (MkIntRange bw n) else Nothing
          _ => Nothing
      else Nothing
    Nothing => Nothing
intRangeFor _ _ = Nothing

public export
tyAttrSuffix : LayoutTable -> LlvmTy -> Ty -> Bool -> List String
tyAttrSuffix tbl LLPtr ty addNoAlias =
  let pf = ptrFactsFor tbl ty
  in (if addNoAlias && pf.nonNull then ["noalias"] else [])
  ++ (if pf.nonNull then ["nonnull"] else [])
  ++ (if pf.align > 1 then ["align " ++ show pf.align] else [])
  ++ (if pf.derefBytes > 0 then ["dereferenceable(" ++ show pf.derefBytes ++ ")"] else [])
tyAttrSuffix tbl (LLI bw) ty _ =
  case intRangeFor tbl ty of
    Just rg =>
      if rg.bits == bw
        then ["range(i" ++ show bw ++ " 0, " ++ show rg.hi ++ ")"]
        else []
    Nothing => []
tyAttrSuffix _ _ _ _ = []

-- 4. Structured Basic Blocks, PHI Nodes, and Canonical Function Rendering

public export
record PhiNode where
  constructor MkPhiNode
  resName  : String
  ty       : LlvmTy
  incoming : List (String, String) -- (valueRef, predBlockLabel)

public export
record LlvmBlock where
  constructor MkLlvmBlock
  label : String
  phis  : List PhiNode
  insts : List String      -- stored in reverse order during emission
  term  : Maybe String

public export
emptyBlock : String -> LlvmBlock
emptyBlock lbl = MkLlvmBlock lbl [] [] Nothing

public export
data ReturnMode = RetFn | RetInline

public export
Eq ReturnMode where
  RetFn     == RetFn     = True
  RetInline == RetInline = True
  _         == _         = False

public export
record LlvmEmitOptions where
  constructor MkLlvmEmitOptions
  target         : TargetProfile
  checkedRuntime : Bool
  optimize       : Bool
  emitNvptxIr    : Bool
  programName    : String

public export
defaultEmitOptions : TargetProfile -> LlvmEmitOptions
defaultEmitOptions tp = MkLlvmEmitOptions tp False True (tp.hw.backend == BackendPTX) "a.out"

public export
record FnHeader where
  constructor MkFnHeader
  linkage    : String       -- "internal" or ""
  dsoLocal   : Bool
  callConv   : String       -- "tailcc" or ""
  retAttrs   : List String
  retTy      : LlvmTy
  name       : String       -- raw unescaped function name
  params     : List (LlvmTy, List String, String) -- (ty, attrs, paramLocalName)
  fnAttrs    : List String

public export
record FnBuild where
  constructor MkFnBuild
  header     : FnHeader
  blocks     : StrMap LlvmBlock
  blockOrder : List String   -- stored in reverse order
  curBlock   : String
  regNext    : Nat
  lblNext    : Nat

public export
record ModuleState where
  constructor MkModuleState
  uir             : UIRModule
  layouts         : LayoutTable
  opts            : LlvmEmitOptions
  usesTailCC      : NatMap Bool
  fnTailCCByName  : StrMap Bool
  fnRetTyByName   : StrMap LlvmTy
  fnNameByIdx     : NatMap String
  decls           : StrMap String       -- symbolName -> full `declare ...` line
  declOrder       : List String         -- reverse insertion order
  globals         : List String         -- reverse emission order
  strPool         : StrMap String       -- string content -> `@__idris_str.N`
  textPool        : StrMap String       -- text content -> `@__idris_txt.N`
  atomPool        : StrMap String       -- "sid:cid" -> `@__idris_atom_...`
  helperFns       : List String         -- reverse order of rendered helper defs
  definedFns      : List String         -- reverse order of rendered module fn defs
  cafGlobals      : List (String, String) -- reverse list of (`@__idris_caf_N`, `@__idris_memo_drop_M`)
  liveMemoHead    : Maybe String
  memoTrackFn     : Maybe String
  memoUntrackFn   : Maybe String
  nvvmKernels     : List String         -- reverse list of kernel fn names for !nvvm.annotations
  metaNodes       : List (Nat, String)  -- reverse list of (id, rhs)
  metaNext        : Nat                 -- !0 is reserved for `!{}` (invariant.group / nonnull)
  uniqueCounter   : Nat
  activeFn        : Maybe FnBuild

public export
initModuleState : UIRModule -> LayoutTable -> LlvmEmitOptions -> ModuleState
initModuleState mod tbl opts =
  MkModuleState mod tbl opts nmEmpty smEmpty smEmpty nmEmpty
    smEmpty [] [] smEmpty smEmpty smEmpty [] [] [] Nothing Nothing Nothing []
    [(0, "!{}")] 1 0 Nothing

public export
record EmitM (a : Type) where
  constructor MkEmitM
  runEmit : ModuleState -> Either String (a, ModuleState)

public export
Functor EmitM where
  map f (MkEmitM g) = MkEmitM $ \st =>
    case g st of
      Left e        => Left e
      Right (x, s1) => Right (f x, s1)

public export
Applicative EmitM where
  pure x = MkEmitM (\st => Right (x, st))
  (MkEmitM ff) <*> (MkEmitM fx) = MkEmitM $ \st =>
    case ff st of
      Left e        => Left e
      Right (f, s1) =>
        case fx s1 of
          Left e        => Left e
          Right (x, s2) => Right (f x, s2)

public export
Monad EmitM where
  (MkEmitM fx) >>= k = MkEmitM $ \st =>
    case fx st of
      Left e        => Left e
      Right (x, s1) => (k x).runEmit s1

public export
emitFail : String -> EmitM a
emitFail msg = MkEmitM (\_ => Left msg)

public export
getState : EmitM ModuleState
getState = MkEmitM (\st => Right (st, st))

public export
putState : ModuleState -> EmitM ()
putState st = MkEmitM (\_ => Right ((), st))

public export
modifyState : (ModuleState -> ModuleState) -> EmitM ()
modifyState f = MkEmitM (\st => Right ((), f st))

public export
freshUnique : EmitM Nat
freshUnique = do
  st <- getState
  putState ({ uniqueCounter := S st.uniqueCounter } st)
  pure st.uniqueCounter

public export
allocMeta : String -> EmitM Nat
allocMeta rhs = do
  st <- getState
  let mid = st.metaNext
  putState ({ metaNext := S mid, metaNodes := (mid, rhs) :: st.metaNodes } st)
  pure mid

public export
invGroupMdId : Nat
invGroupMdId = 0

public export
memoPayloadOffset : EmitM Nat
memoPayloadOffset = do
  st <- getState
  pure (if st.opts.checkedRuntime then 40 else 24)

-- 5. Active Function Builder Primitives

requireActiveFn : EmitM FnBuild
requireActiveFn = do
  st <- getState
  case st.activeFn of
    Just fb => pure fb
    Nothing => emitFail "internal: no active LLVM function builder"

updateActiveFn : (FnBuild -> FnBuild) -> EmitM ()
updateActiveFn f = do
  st <- getState
  case st.activeFn of
    Just fb => putState ({ activeFn := Just (f fb) } st)
    Nothing => emitFail "internal: no active LLVM function builder"

public export
freshReg : String -> EmitM String
freshReg pfx = do
  fb <- requireActiveFn
  let n = fb.regNext
  updateActiveFn ({ regNext := S n })
  pure (llvmLocalName (pfx ++ "." ++ show n))

public export
freshLabel : String -> EmitM String
freshLabel pfx = do
  fb <- requireActiveFn
  let n = fb.lblNext
      lbl = pfx ++ "." ++ show n
  updateActiveFn (\b => { lblNext := S n
                        , blocks := smInsert lbl (emptyBlock lbl) b.blocks
                        , blockOrder := lbl :: b.blockOrder } b)
  pure lbl

public export
createNamedBlock : String -> EmitM String
createNamedBlock lbl = do
  fb <- requireActiveFn
  case smLookup lbl fb.blocks of
    Just _  => pure lbl
    Nothing => do
      updateActiveFn (\b => { blocks := smInsert lbl (emptyBlock lbl) b.blocks
                            , blockOrder := lbl :: b.blockOrder } b)
      pure lbl

public export
getCurBlock : EmitM String
getCurBlock = do
  fb <- requireActiveFn
  pure fb.curBlock

public export
setCurBlock : String -> EmitM ()
setCurBlock lbl = updateActiveFn ({ curBlock := lbl })

public export
curBlockHasTerm : EmitM Bool
curBlockHasTerm = do
  fb <- requireActiveFn
  case smLookup fb.curBlock fb.blocks of
    Just blk => pure (isJust blk.term)
    Nothing  => pure False

public export
emitRawInst : String -> EmitM ()
emitRawInst line = do
  fb <- requireActiveFn
  case smLookup fb.curBlock fb.blocks of
    Nothing  => emitFail ("missing active basic block " ++ fb.curBlock)
    Just blk =>
      let blk' = { insts := ("  " ++ line) :: blk.insts } blk
      in updateActiveFn ({ blocks := smInsert fb.curBlock blk' fb.blocks })

public export
emitTerm : String -> EmitM ()
emitTerm line = do
  fb <- requireActiveFn
  case smLookup fb.curBlock fb.blocks of
    Nothing  => emitFail ("missing active basic block " ++ fb.curBlock)
    Just blk =>
      case blk.term of
        Just _  => pure ()
        Nothing =>
          let blk' = { term := Just ("  " ++ line) } blk
          in updateActiveFn ({ blocks := smInsert fb.curBlock blk' fb.blocks })

public export
emitBr : String -> EmitM ()
emitBr dst = emitTerm ("br " ++ llvmLabelRef dst)

public export
emitBrLoopMd : String -> Nat -> EmitM ()
emitBrLoopMd dst mdId = emitTerm ("br " ++ llvmLabelRef dst ++ ", !llvm.loop !" ++ show mdId)

public export
emitCondBr : LlvmVal -> String -> String -> EmitM ()
emitCondBr cond tLbl fLbl =
  emitTerm ("br i1 " ++ cond.ref ++ ", " ++ llvmLabelRef tLbl ++ ", " ++ llvmLabelRef fLbl)

public export
emitRet : LlvmVal -> EmitM ()
emitRet v = emitTerm ("ret " ++ showTypedVal v)

public export
emitRetVoid : EmitM ()
emitRetVoid = emitTerm "ret void"

public export
emitUnreachable : EmitM ()
emitUnreachable = emitTerm "unreachable"

public export
emitSwitch : LlvmVal -> String -> List (LlvmVal, String) -> EmitM ()
emitSwitch scrut defLbl arms =
  let armStrs = map (\(k, t) => "    " ++ showTypedVal k ++ ", " ++ llvmLabelRef t) arms
      body    = if isNil armStrs then "[]" else "[\n" ++ unlines armStrs ++ "  ]"
  in emitTerm ("switch " ++ showTypedVal scrut ++ ", " ++ llvmLabelRef defLbl ++ " " ++ body)

||| Allocate a PHI node in `blkLabel` (defaults to current block if `Nothing`).
public export
createPhiIn : String -> LlvmTy -> String -> EmitM LlvmVal
createPhiIn blkLabel ty hint = do
  r <- freshReg hint
  fb <- requireActiveFn
  case smLookup blkLabel fb.blocks of
    Nothing  => emitFail ("createPhiIn: missing block " ++ blkLabel)
    Just blk =>
      let blk' = { phis := blk.phis ++ [MkPhiNode r ty []] } blk
      in updateActiveFn ({ blocks := smInsert blkLabel blk' fb.blocks }) >> pure (MkLlvmVal ty r)

public export
createPhi : LlvmTy -> String -> EmitM LlvmVal
createPhi ty hint = do
  cur <- getCurBlock
  createPhiIn cur ty hint

public export
addPhiIncoming : String -> LlvmVal -> LlvmVal -> String -> EmitM ()
addPhiIncoming targetBlk phiVal inVal predLbl = do
  fb <- requireActiveFn
  case smLookup targetBlk fb.blocks of
    Nothing  => emitFail ("addPhiIncoming: missing block " ++ targetBlk)
    Just blk =>
      let phis' = map (\p => if p.resName == phiVal.ref
                               then { incoming := p.incoming ++ [(inVal.ref, predLbl)] } p
                               else p) blk.phis
          blk'  = { phis := phis' } blk
      in updateActiveFn ({ blocks := smInsert targetBlk blk' fb.blocks })

-- 6. Dead Basic Block Pruning & Function Rendering (mirrors Control.cpp lines 284-293)

extractTermTargets : String -> List String
extractTermTargets line = scan (unpack line)
  where
    takeIdent : List Char -> String
    takeIdent ('"' :: rest) = pack (fst (break (== '"') rest))
    takeIdent cs            = pack (fst (span isBareLlvmIdentChar cs))

    scan : List Char -> List String
    scan [] = []
    scan ('l' :: 'a' :: 'b' :: 'e' :: 'l' :: ' ' :: '%' :: rest) =
      takeIdent rest :: scan rest
    scan (_ :: rest) = scan rest

collectReachable : List String -> StrMap LlvmBlock -> List String -> StrMap () -> StrMap ()
collectReachable [] _ _ vis = vis
collectReachable (_ :: fuel) blks frontier vis =
  if isNil frontier then vis
  else
    let nexts = concatMap (\lbl =>
                  case smLookup lbl blks of
                    Nothing  => []
                    Just blk => case blk.term of
                                  Nothing => []
                                  Just t  => filter (\d => isNothing (smLookup d vis)) (extractTermTargets t))
                frontier
        (vis', uniqNext) : (StrMap (), List String) =
          foldl (\(v, acc), d =>
                   case smLookup d v of
                     Just _  => (v, acc)
                     Nothing => (smInsert d () v, d :: acc))
                (vis, []) nexts
    in collectReachable fuel blks uniqNext vis'

pruneDeadBlocks : FnBuild -> FnBuild
pruneDeadBlocks fb =
  let ordered = reverse fb.blockOrder
  in case ordered of
       [] => fb
       (entry :: _) =>
         let reach = collectReachable ordered fb.blocks [entry] (smInsert entry () smEmpty)
             kept  = filter (\l => isJust (smLookup l reach)) ordered
             blks' = foldl (\m, l =>
                       case smLookup l fb.blocks of
                         Nothing  => m
                         Just blk =>
                           let phis' = map (\p => { incoming := filter (\(_, pred) => isJust (smLookup pred reach)) p.incoming } p) blk.phis
                           in smInsert l ({ phis := phis' } blk) m)
                     smEmpty kept
         in { blocks := blks', blockOrder := reverse kept } fb

renderPhi : PhiNode -> String
renderPhi p =
  let pairs = case p.incoming of
                [] => ["[ poison, %entry ]"]
                xs => map (\(v, pred) => "[ " ++ v ++ ", " ++ llvmLocalName pred ++ " ]") xs
  in "  " ++ p.resName ++ " = phi " ++ showLlvmTy p.ty ++ " " ++ joinBy ", " pairs

renderBlock : LlvmBlock -> String
renderBlock blk =
  let phiLines  = map renderPhi blk.phis
      instLines = reverse blk.insts
      termLine  = [fromMaybe "  unreachable" blk.term]
  in unlines (llvmLabelDef blk.label :: phiLines ++ instLines ++ termLine)

joinNonEmpty : List String -> String
joinNonEmpty xs = joinBy " " (filter (/= "") xs)

renderFnHeader : FnHeader -> String
renderFnHeader h =
  let pStrs = map (\(t, as, nm) => joinNonEmpty ([showLlvmTy t] ++ as ++ [nm])) h.params
      prefixParts = joinNonEmpty
        ([ "define"
         , h.linkage
         , if h.dsoLocal then "dso_local" else ""
         , h.callConv
         ] ++ h.retAttrs ++ [showLlvmTy h.retTy])
      attrTail = if isNil h.fnAttrs then "" else " " ++ joinNonEmpty h.fnAttrs
  in prefixParts ++ " " ++ llvmGlobalName h.name ++ "(" ++ joinBy ", " pStrs ++ ")" ++ attrTail

public export
renderFnBuild : FnBuild -> String
renderFnBuild fb0 =
  let fb   = pruneDeadBlocks fb0
      blks = mapMaybe (\l => smLookup l fb.blocks) (reverse fb.blockOrder)
  in renderFnHeader fb.header ++ " {\n" ++ concatMap renderBlock blks ++ "}\n"

public export
targetFnAttrs : LlvmEmitOptions -> List String
targetFnAttrs opts =
  let cpu  = if opts.emitNvptxIr then "sm_86" else opts.target.hw.cpuOrArch
      feat = if opts.emitNvptxIr then "+ptx80" else opts.target.features
  in ["nounwind"]
  ++ (if cpu == "" then [] else ["\"target-cpu\"=\"" ++ cpu ++ "\""])
  ++ (if feat == "" then [] else ["\"target-features\"=\"" ++ feat ++ "\""])
  ++ (if opts.emitNvptxIr then [] else ["\"warn-stack-size\"=\"0\""])
  ++ (if not opts.emitNvptxIr && opts.target.prefer256BitVec then ["\"prefer-vector-width\"=\"256\""] else [])

||| Build a self-contained internal helper function while saving/restoring `activeFn`.
public export
emitHelperFn : String -> LlvmTy -> List (LlvmTy, List String, String) -> Bool -> Bool ->
               EmitM () -> EmitM String
emitHelperFn name retTy params cold noInline body = do
  st <- getState
  let saved = st.activeFn
      attrs = targetFnAttrs st.opts
              ++ (if cold then ["cold"] else [])
              ++ (if noInline then ["noinline"] else [])
      hdr   = MkFnHeader "internal" (not st.opts.emitNvptxIr) "" [] retTy name params attrs
      entry = emptyBlock "entry"
      fb0   = MkFnBuild hdr (smInsert "entry" entry smEmpty) ["entry"] "entry" 0 0
  putState ({ activeFn := Just fb0 } st)
  body
  fbFinal <- requireActiveFn
  let rendered = renderFnBuild fbFinal
  modifyState (\s => { helperFns := rendered :: s.helperFns, activeFn := saved } s)
  pure (llvmGlobalName name)

-- 7. Runtime ABI Declarations, Globals, and String/Text Pools

public export
record RtDeclSpec where
  constructor MkRtDeclSpec
  name        : String
  retTy       : LlvmTy
  retAttrs    : List String
  paramTys    : List (LlvmTy, List String)
  memEff      : Maybe MemEffect
  noReturn    : Bool
  cold        : Bool
  freshAlloc  : Bool
  extraFnAttr : List String

memEffAttr : MemEffect -> String
memEffAttr MemNone       = "memory(none)"
memEffAttr MemRead       = "memory(read)"
memEffAttr MemArgMemRead = "memory(argmem: read)"
memEffAttr MemWrite      = ""

public export
declareRuntime : RtDeclSpec -> EmitM String
declareRuntime spec = do
  st <- getState
  let sym = llvmGlobalName spec.name
  case smLookup spec.name st.decls of
    Just _  => pure sym
    Nothing => do
      let freshRet = if spec.freshAlloc then ["noalias", "nonnull", "align 8"] else []
          rAttrs   = freshRet ++ spec.retAttrs
          pStrs    = map (\(t, as) => joinNonEmpty (showLlvmTy t :: as)) spec.paramTys
          memStr   = case spec.memEff of
                       Just m  => let s = memEffAttr m in if s == "" then [] else [s]
                       Nothing => []
          pureTail = case (spec.memEff, spec.noReturn) of
                       (Just MemWrite, _) => []
                       (Just _, False)    => ["willreturn", "nofree", "nosync"]
                       _                  => []
          fAttrs   = ["nounwind"]
                  ++ (if spec.noReturn then ["noreturn"] else [])
                  ++ (if spec.cold then ["cold"] else [])
                  ++ pureTail ++ memStr ++ spec.extraFnAttr
          dsoStr   = if st.opts.emitNvptxIr || isPrefixOf "llvm." spec.name then "" else "dso_local"
          line     = joinNonEmpty (["declare", dsoStr] ++ rAttrs ++ [showLlvmTy spec.retTy])
                  ++ " " ++ sym ++ "(" ++ joinBy ", " pStrs ++ ")"
                  ++ (if isNil fAttrs then "" else " " ++ joinNonEmpty fAttrs)
      putState ({ decls := smInsert spec.name line st.decls, declOrder := spec.name :: st.declOrder } st)
      pure sym

public export
declRtSimple : String -> LlvmTy -> List LlvmTy -> Maybe MemEffect -> Bool -> Bool -> Bool -> EmitM String
declRtSimple nm rty ptys me nr cold fresh =
  declareRuntime (MkRtDeclSpec nm rty [] (map (\t => (t, [])) ptys) me nr cold fresh [])

public export
declStrLenRt : String -> EmitM String
declStrLenRt nm =
  declareRuntime (MkRtDeclSpec nm llI64
    ["range(i64 0, 9223372036854775808)"]
    [(LLPtr, ["nonnull", "align 8", "dereferenceable(24)", "readonly", "captures(none)"])]
    (Just MemArgMemRead) False False False [])

public export
declRtCell : EmitM String
declRtCell = do
  st <- getState
  let extra = if st.opts.checkedRuntime then []
              else ["allocsize(0)", "allockind(\"alloc,uninitialized\")", "\"alloc-family\"=\"idris_rt_cell\""]
  declareRuntime (MkRtDeclSpec "idris_rt_cell" LLPtr [] [(llI64, [])] Nothing False False True extra)

public export
declFreeRt : String -> List LlvmTy -> Bool -> EmitM String
declFreeRt nm ptys nonNull0 = do
  st <- getState
  let p0Attrs = (if nonNull0 then ["nonnull"] else [])
             ++ ["align 8"]
             ++ (if st.opts.checkedRuntime then [] else ["allocptr"])
      params  = case ptys of
                  []        => []
                  (t :: ts) => (t, p0Attrs) :: map (\x => (x, [])) ts
      extra   = if st.opts.checkedRuntime then []
                else ["allockind(\"free\")", "\"alloc-family\"=\"idris_rt_cell\""]
  declareRuntime (MkRtDeclSpec nm LLVoid [] params Nothing False False False extra)

public export
declLaunderInvariantGroup : EmitM String
declLaunderInvariantGroup =
  declareRuntime (MkRtDeclSpec "llvm.launder.invariant.group.p0" LLPtr [] [(LLPtr, [])] Nothing False False False [])

public export
declMemsetI64 : EmitM String
declMemsetI64 =
  declareRuntime (MkRtDeclSpec "llvm.memset.p0.i64" LLVoid []
    [(LLPtr, ["writeonly", "captures(none)"]), (llI8, []), (llI64, []), (llI1, ["immarg"])]
    Nothing False False False [])

public export
addGlobalDef : String -> EmitM ()
addGlobalDef defLine = modifyState (\s => { globals := defLine :: s.globals } s)

utf8ScalarCount : String -> Nat
utf8ScalarCount s = length (unpack s)

utf8ByteList : String -> List Bits8
utf8ByteList s = concatMap encodeCharUtf8 (unpack s)
  where
    encodeCharUtf8 : Char -> List Bits8
    encodeCharUtf8 c =
      let cp : Nat = cast (ord c)
      in if cp < 0x80 then [cast cp]
         else if cp < 0x800 then
           [ cast (0xC0 + (cp `div` 64))
           , cast (0x80 + (cp `mod` 64)) ]
         else if cp < 0x10000 then
           [ cast (0xE0 + (cp `div` 4096))
           , cast (0x80 + ((cp `div` 64) `mod` 64))
           , cast (0x80 + (cp `mod` 64)) ]
         else
           [ cast (0xF0 + (cp `div` 262144))
           , cast (0x80 + ((cp `div` 4096) `mod` 64))
           , cast (0x80 + ((cp `div` 64) `mod` 64))
           , cast (0x80 + (cp `mod` 64)) ]

renderByteArrayConst : List Bits8 -> String
renderByteArrayConst [] = "zeroinitializer"
renderByteArrayConst bs = "c\"" ++ concatMap escByte bs ++ "\""
  where
    escByte : Bits8 -> String
    escByte b =
      let n : Nat = cast b
      in if n >= 32 && n < 127 && n /= 34 && n /= 92
           then singleton (chr (cast n))
           else "\\" ++ pack [hexNib ((n `div` 16) `mod` 16), hexNib (n `mod` 16)]

public export
internStrConstant : String -> EmitM LlvmVal
internStrConstant s = do
  st <- getState
  case smLookup s st.strPool of
    Just sym => pure (valGlobalPtr sym)
    Nothing  => do
      uid <- freshUnique
      let sym = "@__idris_str." ++ show uid
          bs  = utf8ByteList s
          len = length bs
          sc  = utf8ScalarCount s
          al  = if len >= st.opts.target.hw.cacheLineBytes && st.opts.target.hw.cacheLineBytes >= 8
                  then st.opts.target.hw.cacheLineBytes else 8
          arrTy = "[" ++ show len ++ " x i8]"
          def   = sym ++ " = private unnamed_addr constant { { i32, i32 }, i64, i64, " ++ arrTy
                  ++ " } { { i32, i32 } zeroinitializer, i64 " ++ show len ++ ", i64 " ++ show sc
                  ++ ", " ++ arrTy ++ " " ++ renderByteArrayConst bs ++ " }, align " ++ show al
      modifyState (\ms => { strPool := smInsert s sym ms.strPool, globals := def :: ms.globals } ms)
      pure (valGlobalPtr sym)

public export
internTextConstant : String -> EmitM LlvmVal
internTextConstant s = do
  st <- getState
  case smLookup s st.textPool of
    Just sym => pure (valGlobalPtr sym)
    Nothing  => do
      uid <- freshUnique
      let sym = "@__idris_txt." ++ show uid
          bs  = utf8ByteList s
          len = length bs
          arrTy = "[" ++ show len ++ " x i8]"
          def   = sym ++ " = private unnamed_addr constant { i32, " ++ arrTy
                  ++ " } { i32 " ++ show len ++ ", " ++ arrTy ++ " " ++ renderByteArrayConst bs ++ " }, align 4"
      modifyState (\ms => { textPool := smInsert s sym ms.textPool, globals := def :: ms.globals } ms)
      pure (valGlobalPtr sym)

-- 8. Common Instruction Helpers (GEP, Load, Store, Calls, Control Diamonds)

public export
emitGep8 : LlvmVal -> Nat -> EmitM LlvmVal
emitGep8 base Z   = pure base
emitGep8 base off = do
  r <- freshReg "gep"
  emitRawInst (r ++ " = getelementptr inbounds i8, ptr " ++ base.ref ++ ", i64 " ++ show off)
  pure (MkLlvmVal LLPtr r)

public export
emitElemPtr : LlvmVal -> LlvmVal -> Nat -> Nat -> EmitM LlvmVal
emitElemPtr base idx elemBytes hdrBytes = do
  p0 <- emitGep8 base hdrBytes
  let eb     = maxOf elemBytes 1
      stepTy = if eb == 1 then "i8" else "[" ++ show eb ++ " x i8]"
  r <- freshReg "ep"
  emitRawInst (r ++ " = getelementptr inbounds " ++ stepTy ++ ", ptr " ++ p0.ref ++ ", " ++ showTypedVal idx)
  pure (MkLlvmVal LLPtr r)

public export
emitLoadFull : LlvmTy -> LlvmVal -> Nat -> Nat -> Bool -> List String -> EmitM LlvmVal
emitLoadFull ty base off align invGrp extraMd = do
  p <- emitGep8 base off
  r <- freshReg "ld"
  let alPart = if align > 0 then [", align " ++ show align] else []
      igPart = if invGrp then [", !invariant.group !" ++ show invGroupMdId] else []
      mdPart = map (", " ++) extraMd
  emitRawInst (r ++ " = load " ++ showLlvmTy ty ++ ", ptr " ++ p.ref ++ concat (alPart ++ igPart ++ mdPart))
  pure (MkLlvmVal ty r)

public export
emitLoadAt : LlvmTy -> LlvmVal -> Nat -> Nat -> EmitM LlvmVal
emitLoadAt ty base off align = emitLoadFull ty base off align False []

public export
emitLoadInv : LlvmTy -> LlvmVal -> Nat -> Nat -> EmitM LlvmVal
emitLoadInv ty base off align = emitLoadFull ty base off align True []

public export
emitLoadDecorated : LlvmTy -> LlvmVal -> Nat -> Nat -> Ty -> Bool -> Bool -> EmitM LlvmVal
emitLoadDecorated ty base off align uirTy attachPtrFacts invGrp = do
  st <- getState
  mds <- case ty of
    LLPtr =>
      if attachPtrFacts then
        let pf = ptrFactsFor st.layouts uirTy
        in do
          let nn = if pf.nonNull then ["!nonnull !" ++ show invGroupMdId] else []
          alMd <- if pf.align > 1
                    then do
                      mid <- allocMeta ("!{i64 " ++ show pf.align ++ "}")
                      pure ["!align !" ++ show mid]
                    else pure []
          pure (nn ++ alMd)
      else pure []
    LLI bw =>
      case intRangeFor st.layouts uirTy of
        Just rg =>
          if rg.bits == bw then do
            mid <- allocMeta ("!{i" ++ show bw ++ " 0, i" ++ show bw ++ " " ++ show rg.hi ++ "}")
            pure ["!range !" ++ show mid]
          else pure []
        Nothing => pure []
    _ => pure []
  emitLoadFull ty base off align invGrp mds

public export
emitLoadRange : LlvmTy -> LlvmVal -> Nat -> Nat -> Bool -> Nat -> Integer -> Integer -> EmitM LlvmVal
emitLoadRange ty base off align invGrp bits lo hi = do
  mid <- allocMeta ("!{i" ++ show bits ++ " " ++ show lo ++ ", i" ++ show bits ++ " " ++ show hi ++ "}")
  emitLoadFull ty base off align invGrp ["!range !" ++ show mid]

public export
emitStoreAt : LlvmVal -> LlvmVal -> Nat -> Nat -> EmitM ()
emitStoreAt val base off align = do
  p <- emitGep8 base off
  let alPart = if align > 0 then ", align " ++ show align else ""
  emitRawInst ("store " ++ showTypedVal val ++ ", ptr " ++ p.ref ++ alPart)

public export
emitStoreInv : LlvmVal -> LlvmVal -> Nat -> Nat -> EmitM ()
emitStoreInv val base off align = do
  p <- emitGep8 base off
  let alPart = if align > 0 then ", align " ++ show align else ""
  emitRawInst ("store " ++ showTypedVal val ++ ", ptr " ++ p.ref ++ alPart ++ ", !invariant.group !" ++ show invGroupMdId)

public export
emitStoreHeader : LlvmVal -> Nat -> Nat -> Bool -> EmitM ()
emitStoreHeader cell cnt info invInfo = do
  emitStoreAt (valI32 cnt) cell 0 4
  if invInfo then emitStoreInv (valI32 info) cell 4 4 else emitStoreAt (valI32 info) cell 4 4

public export
emitBinOp : String -> LlvmTy -> LlvmVal -> LlvmVal -> EmitM LlvmVal
emitBinOp mnem ty a b = do
  r <- freshReg "b"
  emitRawInst (r ++ " = " ++ mnem ++ " " ++ showLlvmTy ty ++ " " ++ a.ref ++ ", " ++ b.ref)
  pure (MkLlvmVal ty r)

public export
emitICmp : String -> LlvmVal -> LlvmVal -> EmitM LlvmVal
emitICmp pred a b = do
  r <- freshReg "cmp"
  emitRawInst (r ++ " = icmp " ++ pred ++ " " ++ showLlvmTy a.ty ++ " " ++ a.ref ++ ", " ++ b.ref)
  pure (MkLlvmVal llI1 r)

public export
emitCast : String -> LlvmVal -> LlvmTy -> EmitM LlvmVal
emitCast op v dstTy =
  if v.ty == dstTy then pure v
  else do
    r <- freshReg "c"
    emitRawInst (r ++ " = " ++ op ++ " " ++ showTypedVal v ++ " to " ++ showLlvmTy dstTy)
    pure (MkLlvmVal dstTy r)

public export
emitExtractValue : LlvmVal -> Nat -> LlvmTy -> EmitM LlvmVal
emitExtractValue agg idx elemTy = do
  r <- freshReg "ev"
  emitRawInst (r ++ " = extractvalue " ++ showTypedVal agg ++ ", " ++ show idx)
  pure (MkLlvmVal elemTy r)

public export
emitInsertValue : LlvmVal -> LlvmVal -> Nat -> EmitM LlvmVal
emitInsertValue agg val idx = do
  r <- freshReg "iv"
  emitRawInst (r ++ " = insertvalue " ++ showTypedVal agg ++ ", " ++ showTypedVal val ++ ", " ++ show idx)
  pure (MkLlvmVal agg.ty r)

public export
emitCallWith : String -> String -> LlvmTy -> String -> List LlvmVal -> EmitM LlvmVal
emitCallWith tailPrefix cc retTy calleeRef args = do
  let argStr = joinBy ", " (map showTypedVal args)
      callHd = joinNonEmpty [tailPrefix, "call", cc, showLlvmTy retTy]
               ++ " " ++ calleeRef ++ "(" ++ argStr ++ ")"
  case retTy of
    LLVoid => emitRawInst callHd >> pure valUnit
    _      => do
      r <- freshReg "call"
      emitRawInst (r ++ " = " ++ callHd)
      pure (MkLlvmVal retTy r)

public export
emitCall : LlvmTy -> String -> List LlvmVal -> EmitM LlvmVal
emitCall = emitCallWith "" ""

public export
emitAllocCell : LlvmVal -> EmitM LlvmVal
emitAllocCell bytes = do
  cellSym <- declRtCell
  raw     <- emitCall LLPtr cellSym [bytes]
  laund   <- declLaunderInvariantGroup
  emitCall LLPtr laund [raw]

public export
emitFreeSized : LlvmVal -> Nat -> EmitM ()
emitFreeSized cell bytes = do
  sym <- declFreeRt "idris_rt_free_sized" [LLPtr, llI64] True
  ignore (emitCall LLVoid sym [cell, valI64 bytes])

public export
emitCallMemoDrop : LlvmVal -> EmitM ()
emitCallMemoDrop cell = do
  dropPtr <- emitLoadAt LLPtr cell 16 0
  ignore (emitCall LLVoid dropPtr.ref [cell])

public export
emitIfTrue : LlvmVal -> String -> EmitM () -> EmitM ()
emitIfTrue cond tag body = do
  thenLbl <- freshLabel (tag ++ ".then")
  doneLbl <- freshLabel (tag ++ ".done")
  emitCondBr cond thenLbl doneLbl
  setCurBlock thenLbl
  body
  hasT <- curBlockHasTerm
  when (not hasT) (emitBr doneLbl)
  setCurBlock doneLbl

public export
emitIfElse : LlvmVal -> String -> EmitM () -> EmitM () -> EmitM ()
emitIfElse cond tag thenAct elseAct = do
  thenLbl <- freshLabel (tag ++ ".t")
  elseLbl <- freshLabel (tag ++ ".f")
  doneLbl <- freshLabel (tag ++ ".d")
  emitCondBr cond thenLbl elseLbl
  setCurBlock thenLbl
  thenAct
  tDone <- curBlockHasTerm
  when (not tDone) (emitBr doneLbl)
  setCurBlock elseLbl
  elseAct
  eDone <- curBlockHasTerm
  when (not eDone) (emitBr doneLbl)
  setCurBlock doneLbl

public export
emitIfElseValue : LlvmVal -> String -> EmitM LlvmVal -> EmitM LlvmVal -> EmitM LlvmVal
emitIfElseValue cond tag thenAct elseAct = do
  thenLbl <- freshLabel (tag ++ ".t")
  elseLbl <- freshLabel (tag ++ ".f")
  doneLbl <- freshLabel (tag ++ ".d")
  emitCondBr cond thenLbl elseLbl
  setCurBlock thenLbl
  tv   <- thenAct
  tEnd <- getCurBlock
  emitBr doneLbl
  setCurBlock elseLbl
  fv   <- elseAct
  fEnd <- getCurBlock
  emitBr doneLbl
  setCurBlock doneLbl
  phi <- createPhi tv.ty (tag ++ ".v")
  addPhiIncoming doneLbl phi tv tEnd
  addPhiIncoming doneLbl phi fv fEnd
  pure phi

-- 9. Function Lowering Context & Clean Part-1 Integration Seam (`OpsCallbacks`)

public export
record FnEmitCtx where
  constructor MkFnEmitCtx
  fg           : FnGraph
  fnName       : String
  usesTailCC   : Bool
  retLlvmTy    : LlvmTy
  nodeById     : NatMap UOpNode
  rgnById      : NatMap RegionNode
  vals         : NatMap LlvmVal
  rgnEntryBlk  : NatMap String
  rgnPhis      : NatMap (List (LlvmVal, String)) -- (phiVal, ownerBlkLabel)
  pureByRegion : NatMap (List UOpId)

||| Clean 5-line glue interface for Part 1's 6 modules (`Constants`, `RcFast`,
||| `Drop`, `ScalarOps`, `CellOps`). Part 2's `MemoStr`, `Loops`, `Control`,
||| and `Module` operate purely through `OpsCallbacks`.
public export
record OpsCallbacks where
  constructor MkOpsCallbacks
  emitPureNode           : FnEmitCtx -> UOpNode -> EmitM LlvmVal
  emitMinMax             : Bool -> Ty -> LlvmVal -> LlvmVal -> EmitM LlvmVal
  emitCon                : UOpNode -> List LlvmVal -> EmitM LlvmVal
  emitReuse              : UOpNode -> List LlvmVal -> EmitM LlvmVal
  emitHole               : FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM LlvmVal
  emitFrameOp            : UOpNode -> List LlvmVal -> EmitM LlvmVal
  emitAlloc              : FnEmitCtx -> UOpNode -> LlvmVal -> EmitM LlvmVal
  emitLoad               : FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM LlvmVal
  emitStore              : FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM ()
  emitExchange           : FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM LlvmVal
  emitSwap               : FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM ()
  emitDup                : LlvmVal -> Ty -> EmitM ()
  emitIsUnique           : LlvmVal -> Ty -> EmitM LlvmVal
  emitIsUniqueFast       : LlvmVal -> EmitM LlvmVal
  emitUnshareFast        : LlvmVal -> EmitM ()
  emitReset              : LlvmVal -> Ty -> EmitM LlvmVal
  emitDropOfTy           : LlvmVal -> Ty -> DropKind -> EmitM ()
  sumNeedsReleaseHelper  : SumLayoutInfo -> Bool
  ensureSumReleaseHelper : SumLayoutInfo -> EmitM String

||| Callback passed from `Control` into `MemoStr` and `Loops` to lower inline sub-regions
||| without circular module dependencies.
public export
LowerRegionFn : Type
LowerRegionFn = FnEmitCtx -> RegionId -> ReturnMode -> Maybe (String, Maybe LlvmVal) -> EmitM FnEmitCtx

||| Callback passed from `Control` into `MemoStr` to emit formatted crash calls.
public export
EmitCrashFn : Type
EmitCrashFn = FnEmitCtx -> CrashCause -> Loc -> List LlvmVal -> EmitM ()
