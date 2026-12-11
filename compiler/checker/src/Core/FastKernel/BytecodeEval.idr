-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Coq `vm_compute` / Lean kernel-style flat `Bits32` bytecode compiler and VM
||| for closed `%total` ground proof terms in `TermArena`.
|||
||| Compiles closed definitions (recursive functions, `Bits64`/`Nat`/`Fin`
||| arithmetic, bitwise ops, ADT switches/projections, and tail-recursive loops)
||| into a contiguous flat `STArray` of `Bits32` words and executes on flat
||| unboxed `STArray` value/call/heap slabs with zero closure allocation.
module Core.FastKernel.BytecodeEval

import Array
import Core.FastKernel.TermArena
import Data.Bits
import Data.Maybe
import Data.So
import Linear.Notation
import Linear.ST

%hide Prelude.(>>)
%default total

-- Closed Bytecode Opcodes (flat contiguous Bits32 instruction stream)
public export opPushConst : Bits32; opPushConst = 0
public export opPushU32   : Bits32; opPushU32   = 1
public export opLoad      : Bits32; opLoad      = 2
public export opSlide     : Bits32; opSlide     = 3
public export opAdd       : Bits32; opAdd       = 4
public export opSub       : Bits32; opSub       = 5
public export opMul       : Bits32; opMul       = 6
public export opDiv       : Bits32; opDiv       = 7
public export opMod       : Bits32; opMod       = 8
public export opXor       : Bits32; opXor       = 9
public export opAnd       : Bits32; opAnd       = 10
public export opOr        : Bits32; opOr        = 11
public export opShl       : Bits32; opShl       = 12
public export opShr       : Bits32; opShr       = 13
public export opEq        : Bits32; opEq        = 14
public export opLt        : Bits32; opLt        = 15
public export opJz        : Bits32; opJz        = 16
public export opJmp       : Bits32; opJmp       = 17
public export opCall      : Bits32; opCall      = 18
public export opTailCall  : Bits32; opTailCall  = 19
public export opRet       : Bits32; opRet       = 20
public export opMkCon     : Bits32; opMkCon     = 21
public export opSwitchTag : Bits32; opSwitchTag = 22
public export opProj      : Bits32; opProj      = 23
primToOp : PrimOp -> Bits32; primToOp op = opAdd + cast (primOpByte op)
kindScalar : Bits8; kindScalar = 0
kindCon    : Bits8; kindCon    = 1

public export
data CompileError
  = UnknownDef DefId | NonTotalDef DefId | UnboundLocal Bits32
  | ArityMismatch DefId Bits32 Bits32 | ConArityMismatch Bits32 Bits32 Bits32 | UnsupportedNode TermId
public export
Show CompileError where
  show (UnknownDef d)           = "UnknownDef " ++ show d
  show (NonTotalDef d)          = "NonTotalDef " ++ show d
  show (UnboundLocal ix)        = "UnboundLocal " ++ show ix
  show (ArityMismatch d e g)    = "ArityMismatch " ++ show d ++ " " ++ show e ++ "/" ++ show g
  show (ConArityMismatch t e g) = "ConArityMismatch " ++ show t ++ " " ++ show e ++ "/" ++ show g
  show (UnsupportedNode tid)    = "UnsupportedNode " ++ show tid

public export
data VMVal = VMNum Bits64 | VMCon Bits32 (List VMVal)
mutual
  eqVMVal : VMVal -> VMVal -> Bool
  eqVMVal (VMNum a) (VMNum b) = a == b
  eqVMVal (VMCon t1 xs1) (VMCon t2 xs2) = t1 == t2 && eqVMVals xs1 xs2
  eqVMVal _ _ = False
  eqVMVals : List VMVal -> List VMVal -> Bool
  eqVMVals [] [] = True
  eqVMVals (x :: xs) (y :: ys) = eqVMVal x y && eqVMVals xs ys
  eqVMVals _ _ = False
public export
Eq VMVal where
  (==) = eqVMVal
public export
Show VMVal where
  show (VMNum n) = show n
  show (VMCon t xs) = "Con#" ++ show t ++ "(" ++ show (length xs) ++ ")"

public export
data VMError = StackOverflow | StackUnderflow | CallOverflow | HeapOverflow | BadOpcode Bits32 | BadConAccess
public export
Show VMError where
  show StackOverflow = "StackOverflow"
  show StackUnderflow = "StackUnderflow"
  show CallOverflow = "CallOverflow"
  show HeapOverflow = "HeapOverflow"
  show (BadOpcode op) = "BadOpcode " ++ show op
  show BadConAccess = "BadConAccess"

public export
data VMResult = VMOk VMVal | VMTrap VMError | VMExhausted
public export
Eq VMResult where
  VMOk a == VMOk b = a == b
  VMExhausted == VMExhausted = True
  _ == _ = False
public export
Show VMResult where
  show (VMOk v) = "VMOk " ++ show v
  show (VMTrap e) = "VMTrap " ++ show e
  show VMExhausted = "VMExhausted"
public export
data BytecodeProg : (0 s : Type) -> Type where
  MkBytecodeProg : (codeLen : Nat) -> (code : STArray s codeLen Bits32) -> BytecodeProg s
export progCodeLen : BytecodeProg s -> Nat; progCodeLen (MkBytecodeProg n _) = n

-- Bytecode Compiler (TermArena DAG -> Flat Bits32 Stream)
record CompState (0 s : Type) where
  constructor MkCompState
  buf : STVec s Bits32; defPcs : STTable s Bits32; fixups : STVec s (Bits32, DefId)
emit1 : CompState s -> Bits32 -> ST s Bits32; emit1 cs w = map cast (pushSTVec cs.buf w)
emit2 : CompState s -> Bits32 -> Bits32 -> ST s Bits32; emit2 cs a b = do p <- emit1 cs a; _ <- emit1 cs b; pure p
emit3 : CompState s -> Bits32 -> Bits32 -> Bits32 -> ST s Bits32
emit3 cs a b c = do p <- emit1 cs a; _ <- emit1 cs b; _ <- emit1 cs c; pure p
patchAt : CompState s -> Bits32 -> Bits32 -> ST s (); patchAt cs pos val = writeSTVec cs.buf (cast pos) val
curPc : CompState s -> ST s Bits32; curPc cs = map cast (lenSTVec cs.buf)
unwindApp : TermArena s -> TermId -> List TermId -> Nat -> ST s (TermId, List TermId)
unwindApp _ tid acc Z = pure (tid, acc)
unwindApp arena tid acc (S k) = case !(readTerm arena tid) of
  TApp f a => unwindApp arena f (a :: acc) k
  _        => pure (tid, acc)
stripLams : TermArena s -> TermId -> Bits32 -> ST s (Maybe TermId)
stripLams arena tid n = go tid (cast n)
  where
    go : TermId -> Nat -> ST s (Maybe TermId)
    go cur Z = pure (Just cur)
    go cur (S k) = case !(readTerm arena cur) of TLam b => go b k; _ => pure Nothing
bindE : Either CompileError a -> (a -> ST s (Either CompileError b)) -> ST s (Either CompileError b)
bindE (Left e) _ = pure (Left e)
bindE (Right x) k = k x

indexSlot : Bits32 -> List Bits32 -> Maybe Bits32
indexSlot _ [] = Nothing
indexSlot 0 (x :: _) = Just x
indexSlot n (_ :: xs) = indexSlot (n - 1) xs

initEnvSlots : Bits32 -> List Bits32
initEnvSlots ar = go 0 (cast ar) []
  where
    go : Bits32 -> Nat -> List Bits32 -> List Bits32
    go _ Z acc = acc
    go i (S k) acc = go (i + 1) k (i :: acc)

mutual
  compileArgs : TermArena s -> CompState s -> List TermId -> List Bits32 -> Bits32 -> Nat -> ST s (Either CompileError ())
  compileArgs _ _ [] _ _ _ = pure (Right ())
  compileArgs arena cs (a :: as) env spOff k =
    bindE !(compileTerm arena cs a False env spOff k) (\_ => compileArgs arena cs as env (spOff + 1) k)

  compileTerm : TermArena s -> CompState s -> TermId -> Bool -> List Bits32 -> Bits32 -> Nat -> ST s (Either CompileError ())
  compileTerm _ _ tid _ _ _ Z = pure (Left (UnsupportedNode tid))
  compileTerm arena cs tid isTail env spOff (S k) = case !(readTerm arena tid) of
    TLit n =>
      ifST (n <= 0xffffffff)
        (do _ <- emit2 cs opPushU32 (cast n); pure (Right ()))
        (do _ <- emit3 cs opPushConst (cast (prim__and_Bits64 n 0xffffffff)) (cast (prim__shr_Bits64 n 32)); pure (Right ()))
    TLocal ix => case indexSlot ix env of
      Just slot => do _ <- emit2 cs opLoad slot; pure (Right ())
      Nothing   => pure (Left (UnboundLocal ix))
    TPrimOp op a b =>
      bindE !(compileTerm arena cs a False env spOff k) (\_ =>
      bindE !(compileTerm arena cs b False env (spOff + 1) k) (\_ => do _ <- emit1 cs (primToOp op); pure (Right ())))
    TLet val _ body =>
      bindE !(compileTerm arena cs val False env spOff k) (\_ =>
      bindE !(compileTerm arena cs body isTail (spOff :: env) (spOff + 1) k) (\_ =>
        do whenST (not isTail) (do _ <- emit2 cs opSlide 1; pure ()); pure (Right ())))
    TProj idx arg =>
      bindE !(compileTerm arena cs arg False env spOff k) (\_ => do _ <- emit2 cs opProj idx; pure (Right ()))
    TIf cond tBr eBr =>
      bindE !(compileTerm arena cs cond False env spOff k) (\_ => do
        jzPos <- emit2 cs opJz 0
        bindE !(compileTerm arena cs tBr isTail env spOff k) (\_ => do
          jmpPos <- emit2 cs opJmp 0; patchAt cs (jzPos + 1) !(curPc cs)
          bindE !(compileTerm arena cs eBr isTail env spOff k) (\_ => do patchAt cs (jmpPos + 1) !(curPc cs); pure (Right ()))))
    TMatchTag tag scrut hit miss =>
      bindE !(compileTerm arena cs scrut False env spOff k) (\_ => do
        swPos <- emit3 cs opSwitchTag tag 0
        bindE !(compileTerm arena cs hit isTail env spOff k) (\_ => do
          jmpPos <- emit2 cs opJmp 0; patchAt cs (swPos + 2) !(curPc cs)
          bindE !(compileTerm arena cs miss isTail env spOff k) (\_ => do patchAt cs (jmpPos + 1) !(curPc cs); pure (Right ()))))
    TRef rawDef => compileCall arena cs (MkDefId rawDef) [] isTail env spOff k
    TCon tag ar =>
      ifST (ar == 0) (do _ <- emit3 cs opMkCon tag 0; pure (Right ())) (pure (Left (ConArityMismatch tag ar 0)))
    TApp _ _ => do
      (hd, args) <- unwindApp arena tid [] (S (cast tid.raw))
      case !(readTerm arena hd) of
        TRef rawDef => compileCall arena cs (MkDefId rawDef) args isTail env spOff k
        TCon tag ar =>
          let got : Bits32 = cast (length args) in
          ifST (got == ar)
            (bindE !(compileArgs arena cs args env spOff k) (\_ => do _ <- emit3 cs opMkCon tag ar; pure (Right ())))
            (pure (Left (ConArityMismatch tag ar got)))
        TLam body => case args of
          [arg] =>
            bindE !(compileTerm arena cs arg False env spOff k) (\_ =>
            bindE !(compileTerm arena cs body isTail (spOff :: env) (spOff + 1) k) (\_ =>
              do whenST (not isTail) (do _ <- emit2 cs opSlide 1; pure ()); pure (Right ())))
          _ => pure (Left (UnsupportedNode tid))
        _ => pure (Left (UnsupportedNode tid))
    _ => pure (Left (UnsupportedNode tid))

  compileCall : TermArena s -> CompState s -> DefId -> List TermId -> Bool -> List Bits32 -> Bits32 -> Nat -> ST s (Either CompileError ())
  compileCall arena cs did args isTail env spOff k = case !(lookupDef arena did) of
    Nothing => pure (Left (UnknownDef did))
    Just d  =>
      let got : Bits32 = cast (length args) in
      ifST (not d.isTotal) (pure (Left (NonTotalDef did)))
        (ifST (got /= d.arity) (pure (Left (ArityMismatch did d.arity got)))
          (bindE !(compileArgs arena cs args env spOff k) (\_ => do
            pos <- emit3 cs (if isTail then opTailCall else opCall) 0 d.arity
            _ <- pushSTVec cs.fixups (pos + 1, did)
            pure (Right ()))))

export
compileBytecode : TermArena s -> List DefId -> TermId -> ST s (Either CompileError (BytecodeProg s))
compileBytecode arena defIds root = do
  buf <- newSTVec 256; dp <- newSTTable 64; fx <- newSTVec 64
  let cs = MkCompState buf dp fx
  entryJmp <- emit2 cs opJmp 0
  errRef <- newSTRef (the (Maybe CompileError) Nothing)
  forEachST defIds (\did => whenST (isNothing !(readSTRef errRef)) (case !(lookupDef arena did) of
    Nothing => writeSTRef errRef (Just (UnknownDef did))
    Just d  => ifST (not d.isTotal) (writeSTRef errRef (Just (NonTotalDef did))) (do
      insertST cs.defPcs (cast did.raw) !(curPc cs)
      case !(stripLams arena d.body d.arity) of
        Nothing => writeSTRef errRef (Just (UnsupportedNode d.body))
        Just core => case !(compileTerm arena cs core True (initEnvSlots d.arity) d.arity (S (cast core.raw))) of
          Left e   => writeSTRef errRef (Just e)
          Right () => do _ <- emit1 cs opRet; pure ())))
  case !(readSTRef errRef) of
    Just e  => pure (Left e)
    Nothing => do
      patchAt cs (entryJmp + 1) !(curPc cs)
      case !(compileTerm arena cs root True [] 0 (S (cast root.raw))) of
        Left e   => pure (Left e)
        Right () => do
          _ <- emit1 cs opRet
          nFix <- lenSTVec cs.fixups
          forRangeST 0 nFix (\i => whenST (isNothing !(readSTRef errRef)) (whenJustST !(readSTVec cs.fixups i) (\(pos, did) =>
            case !(lookupST cs.defPcs (cast did.raw)) of
              Just target => patchAt cs pos target
              Nothing     => writeSTRef errRef (Just (UnknownDef did)))))
          case !(readSTRef errRef) of
            Just e  => pure (Left e)
            Nothing => do
              len <- lenSTVec cs.buf; arr <- newSTArray len (the Bits32 0)
              forRangeST 0 len (\i => writeSTArrayNat arr i (fromMaybe 0 !(readSTVec cs.buf i)))
              pure (Right (MkBytecodeProg len arr))

-- Flat Unboxed Linear-Array Stack VM Executor (Zero Monad / Zero Closure Alloc)
-- Call frames pack `(oldFp << 32) | retPc` into one flat `Bits64` array.
execBinOp : Bits32 -> Bits64 -> Bits64 -> Bits64
execBinOp op a b = case op of
  4 => a + b; 5 => a - b; 6 => a * b; 7 => divBits64 a b; 8 => modBits64 a b
  9 => prim__xor_Bits64 a b; 10 => prim__and_Bits64 a b; 11 => prim__or_Bits64 a b
  12 => prim__shl_Bits64 a (prim__and_Bits64 b 63); 13 => prim__shr_Bits64 a (prim__and_Bits64 b 63)
  14 => if a == b then 1 else 0; _ => if a < b then 1 else 0
rdL : {n : Nat} -> (1 _ : LArray [<n] a) -> Nat -> a -> Res a (const (LArray [<n] a))
rdL {n} arr i def = case choose (i < n) of Left lt => LArray.read1 arr (natToFinLt i @{lt}); Right _ => def # arr
wrL : {n : Nat} -> (1 _ : LArray [<n] a) -> Nat -> a -> LArray [<n] a
wrL {n} arr i v = case choose (i < n) of Left lt => LArray.write1 arr (natToFinLt i @{lt}) v; Right _ => arr
rdCode : {n : Nat} -> Vector n Bits32 -> Nat -> Bits32
rdCode {n} vec i = case choose (i < n) of Left lt => index1 vec (natToFinLt i @{lt}); Right _ => 999
dropVM : (1 _ : LArray [<s] Bits64) -> (1 _ : LArray [<s] Bits8) -> (1 _ : LArray [<c] Bits64) ->
         (1 _ : LArray [<h] Bits64) -> (1 _ : LArray [<h] Bits8) -> VMResult -> !* VMResult
dropVM vD vK cS hD hK res =
  let MkBang _ = LArray.freeze vD; MkBang _ = LArray.freeze vK; MkBang _ = LArray.freeze cS
      MkBang _ = LArray.freeze hD; MkBang _ = LArray.freeze hK
  in MkBang res
decodeCon : {h : Nat} -> Vector h Bits64 -> Vector h Bits8 -> Bits64 -> Bits8 -> Nat -> VMVal
decodeCon _ _ d _ Z = VMNum d
decodeCon hD hK d k (S fuel) =
  if k == kindScalar then VMNum d
  else let base : Nat = cast d
           hdr = case choose (base < h) of Left lt => index1 hD (natToFinLt base @{lt}); Right _ => 0
       in VMCon (cast (prim__and_Bits64 hdr 0xffffffff)) (readFs (S base) (cast (prim__shr_Bits64 hdr 32)) [])
  where
    readFs : Nat -> Nat -> List VMVal -> List VMVal
    readFs _ Z acc = reverse acc
    readFs sl (S left) acc =
      let fd = case choose (sl < h) of Left lt => index1 hD (natToFinLt sl @{lt}); Right _ => 0
          fk = case choose (sl < h) of Left lt => index1 hK (natToFinLt sl @{lt}); Right _ => 0
      in readFs (S sl) left (decodeCon hD hK fd fk fuel :: acc)
copySliceL : {n : Nat} -> (1 _ : LArray [<n] a) -> Nat -> Nat -> Nat -> a -> LArray [<n] a
copySliceL arr _ _ Z _ = arr
copySliceL arr src dst (S left) def = let v # a1 = rdL arr src def in copySliceL (wrL a1 dst v) (S src) (S dst) left def
copyToHeap : {s, h : Nat} -> (1 _ : LArray [<s] Bits64) -> (1 _ : LArray [<s] Bits8) ->
             (1 _ : LArray [<h] Bits64) -> (1 _ : LArray [<h] Bits8) -> Nat -> Nat -> Nat ->
             LPair (LArray [<s] Bits64) (LPair (LArray [<s] Bits8) (LPair (LArray [<h] Bits64) (LArray [<h] Bits8)))
copyToHeap vD vK hD hK _ _ Z = vD # (vK # (hD # hK))
copyToHeap vD vK hD hK src dst (S left) =
  let fd # vD1 = rdL vD src 0; fk # vK1 = rdL vK src 0
  in copyToHeap vD1 vK1 (wrL hD dst fd) (wrL hK dst fk) (S src) (S dst) left

vmRunLinear : {codeLen, sCap, cCap, hCap : Nat} -> Vector codeLen Bits32 ->
              (1 _ : LArray [<sCap] Bits64) -> (1 _ : LArray [<sCap] Bits8) -> (1 _ : LArray [<cCap] Bits64) ->
              (1 _ : LArray [<hCap] Bits64) -> (1 _ : LArray [<hCap] Bits8) ->
              Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> !* VMResult
vmRunLinear _ vD vK cS hD hK Z _ _ _ _ _ = dropVM vD vK cS hD hK VMExhausted
vmRunLinear {sCap} {cCap} {hCap} code vD vK cS hD hK (S k) pc sp fp csp hp =
  let op = rdCode code pc in
  if op >= opAdd && op <= opLt then
    if sp < 2 then dropVM vD vK cS hD hK (VMTrap StackUnderflow)
    else let iA = minus sp 2; a # vD1 = rdL vD iA 0; b # vD2 = rdL vD1 (minus sp 1) 0
         in vmRunLinear code (wrL vD2 iA (execBinOp op a b)) (wrL vK iA kindScalar) cS hD hK k (S pc) (minus sp 1) fp csp hp
  else case op of
    1 => if sp >= sCap then dropVM vD vK cS hD hK (VMTrap StackOverflow)
         else vmRunLinear code (wrL vD sp (cast (rdCode code (S pc)))) (wrL vK sp kindScalar) cS hD hK k (pc + 2) (S sp) fp csp hp
    2 => if sp >= sCap then dropVM vD vK cS hD hK (VMTrap StackOverflow)
         else let src = fp + cast (rdCode code (S pc)); d # vD1 = rdL vD src 0; t # vK1 = rdL vK src 0
              in vmRunLinear code (wrL vD1 sp d) (wrL vK1 sp t) cS hD hK k (pc + 2) (S sp) fp csp hp
    16 => if sp < 1 then dropVM vD vK cS hD hK (VMTrap StackUnderflow)
          else let c # vD1 = rdL vD (minus sp 1) 0
               in vmRunLinear code vD1 vK cS hD hK k (if c == 0 then cast (rdCode code (S pc)) else pc + 2) (minus sp 1) fp csp hp
    17 => vmRunLinear code vD vK cS hD hK k (cast (rdCode code (S pc))) sp fp csp hp
    19 => let tgt : Nat = cast (rdCode code (S pc)); ar : Nat = cast (rdCode code (pc + 2)) in
          if sp < ar then dropVM vD vK cS hD hK (VMTrap StackUnderflow)
          else let base = minus sp ar in
               if base == fp then vmRunLinear code vD vK cS hD hK k tgt (fp + ar) fp csp hp
               else vmRunLinear code (copySliceL vD base fp ar 0) (copySliceL vK base fp ar 0) cS hD hK k tgt (fp + ar) fp csp hp
    18 => let tgt : Nat = cast (rdCode code (S pc)); ar : Nat = cast (rdCode code (pc + 2)) in
          if sp < ar then dropVM vD vK cS hD hK (VMTrap StackUnderflow)
          else if csp >= cCap then dropVM vD vK cS hD hK (VMTrap CallOverflow)
          else let frm = prim__or_Bits64 (prim__shl_Bits64 (cast fp) 32) (cast (pc + 3))
               in vmRunLinear code vD vK (wrL cS csp frm) hD hK k tgt sp (minus sp ar) (S csp) hp
    20 => if sp < 1 then dropVM vD vK cS hD hK (VMTrap StackUnderflow)
          else let rv # vD1 = rdL vD (minus sp 1) 0; rk # vK1 = rdL vK (minus sp 1) 0 in
               if csp == 0 then
                 let MkBang _ = LArray.freeze vD1; MkBang _ = LArray.freeze vK1; MkBang _ = LArray.freeze cS
                     MkBang fhD = LArray.freeze hD; MkBang fhK = LArray.freeze hK
                 in MkBang (VMOk (decodeCon fhD fhK rv rk 64))
               else let frm # cS1 = rdL cS (minus csp 1) 0
                        retPc : Nat = cast (prim__and_Bits64 frm 0xffffffff)
                        oldFp : Nat = cast (prim__shr_Bits64 frm 32)
                    in vmRunLinear code (wrL vD1 fp rv) (wrL vK1 fp rk) cS1 hD hK k retPc (S fp) oldFp (minus csp 1) hp
    0  => if sp >= sCap then dropVM vD vK cS hD hK (VMTrap StackOverflow)
          else let v64 = prim__or_Bits64 (prim__shl_Bits64 (cast (rdCode code (pc + 2))) 32) (cast (rdCode code (S pc)))
               in vmRunLinear code (wrL vD sp v64) (wrL vK sp kindScalar) cS hD hK k (pc + 3) (S sp) fp csp hp
    3  => let cnt : Nat = cast (rdCode code (S pc)) in
          if sp < S cnt then dropVM vD vK cS hD hK (VMTrap StackUnderflow)
          else let rv # vD1 = rdL vD (minus sp 1) 0; rk # vK1 = rdL vK (minus sp 1) 0; dst = minus sp (S cnt)
               in vmRunLinear code (wrL vD1 dst rv) (wrL vK1 dst rk) cS hD hK k (pc + 2) (minus sp cnt) fp csp hp
    21 => let tag = rdCode code (S pc); ar : Nat = cast (rdCode code (pc + 2)) in
          if sp < ar then dropVM vD vK cS hD hK (VMTrap StackUnderflow)
          else if hp + S ar > hCap then dropVM vD vK cS hD hK (VMTrap HeapOverflow)
          else let base = minus sp ar; hdr = prim__or_Bits64 (prim__shl_Bits64 (cast ar) 32) (cast tag)
                   vD1 # (vK1 # (hD1 # hK1)) = copyToHeap vD vK (wrL hD hp hdr) (wrL hK hp kindScalar) base (S hp) ar
               in vmRunLinear code (wrL vD1 base (cast hp)) (wrL vK1 base kindCon) cS hD1 hK1 k (pc + 3) (S base) fp csp (hp + S ar)
    22 => if sp < 1 then dropVM vD vK cS hD hK (VMTrap StackUnderflow)
          else let tag = rdCode code (S pc); missPc : Nat = cast (rdCode code (pc + 2))
                   h # vD1 = rdL vD (minus sp 1) 0; tk # vK1 = rdL vK (minus sp 1) 0
               in if tk /= kindCon then vmRunLinear code vD1 vK1 cS hD hK k missPc (minus sp 1) fp csp hp
                  else let hdr # hD1 = rdL hD (cast h) 0
                       in vmRunLinear code vD1 vK1 cS hD1 hK k (if cast (prim__and_Bits64 hdr 0xffffffff) == tag then pc + 3 else missPc) (minus sp 1) fp csp hp
    23 => if sp < 1 then dropVM vD vK cS hD hK (VMTrap StackUnderflow)
          else let fIdx : Nat = cast (rdCode code (S pc)); h # vD1 = rdL vD (minus sp 1) 0; tk # vK1 = rdL vK (minus sp 1) 0
               in if tk /= kindCon then dropVM vD1 vK1 cS hD hK (VMTrap BadConAccess)
                  else let slot = cast h + S fIdx; fd # hD1 = rdL hD slot 0; fk # hK1 = rdL hK slot 0
                       in vmRunLinear code (wrL vD1 (minus sp 1) fd) (wrL vK1 (minus sp 1) fk) cS hD1 hK1 k (pc + 2) sp fp csp hp
    _  => dropVM vD vK cS hD hK (VMTrap (BadOpcode op))

||| Execute compiled `BytecodeProg` on flat pre-allocated unboxed linear arrays.
export
runBytecode : BytecodeProg s -> (maxSteps : Nat) -> ST s VMResult
runBytecode (MkBytecodeProg _ code) maxSteps = do
  codeVec <- freezeSTArray code
  pure $ unrestricted $
    LArray.withArray [<4096]  (the Bits64 0) (\vD =>
    LArray.withArray [<4096]  kindScalar     (\vK =>
    LArray.withArray [<2048]  (the Bits64 0) (\cS =>
    LArray.withArray [<16384] (the Bits64 0) (\hD =>
    LArray.withArray [<16384] kindScalar     (\hK =>
      vmRunLinear codeVec vD vK cS hD hK maxSteps 0 0 0 0 0)))))
