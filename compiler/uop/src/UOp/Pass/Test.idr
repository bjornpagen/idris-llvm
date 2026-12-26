-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closure signatures, physical layouts and the first-order call boundary.
module UOp.Pass.Test

import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Module
import UOp.Op
import UOp.Pass.Defunc
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.Tail

import UOp.Pass.TestInline
import UOp.Pass.TestOpt
import UOp.Pass.TestPipe
import UOp.Pass.TestWave3
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

word : Ty
word = i64Ty

unary : List (Ty, OwnershipMode)
unary = [(word, Owned)]

family : ClosSig
family = MkClosSig unary word

-- Signatures, block arguments and captures are assertOk at construction.
program : (families : ClosEnv) -> TypedFn UOp.Types.emptyTypeEnv [] families PhPreDefunc -> UIRModule
program families f = moduleOf f.fnId [] families [lowerToArena f]

single : UIRModule
single = program [family] $
  MkTypedFn 0 "lambda_capture" [(word,Borrow),(word,Borrow)] word $
  SLambda 0 [word] unary word (ConsV Here NilV)
    (SLet (EAluBin AluAdd Here (There Here) word) (TReturn Here)) $
  SApply Here unary word (ConsV (There (There Here)) NilV) (TReturn Here)

-- One arm captures nothing and the other captures base and scale.
-- The join admits either value. The call there must dispatch by tag.
choice : UIRModule
choice = program [family] $
  MkTypedFn 1 "choose_and_apply" [(TBool,Borrow),(word,Borrow),(word,Borrow),(word,Borrow)] word $
  SJoin [(TClosure 0,Owned)]
    (SApply Here unary word (ConsV (There (There (There (There Here)))) NilV) $
     SLet (EConst (CBits W64 Signed 10)) $
     SLet (EAluBin AluAdd Here (There Here) word) (TReturn Here)) $
  TSwitch Here
    [(1, SLambda 0 [] unary word NilV
          (SLet (EConst (CBits W64 Signed 1)) $
           SLet (EAluBin AluAdd Here (There Here) word) (TReturn Here)) $
         TJumpJoin JHere (ConsV Here NilV))]
    (SLambda 0 [word,word] unary word (ConsV (There Here) (ConsV (There (There Here)) NilV))
       (SLet (EAluBin AluMul Here (There (There Here)) word) $
        SLet (EAluBin AluAdd Here (There (There Here)) word) (TReturn Here)) $
     TJumpJoin JHere (ConsV Here NilV))

curried : UIRModule
curried = program [MkClosSig unary (TClosure 1),family] $
  MkTypedFn 2 "curried_add" [(word,Borrow),(word,Borrow)] word $
  SLambda 0 [] unary (TClosure 1) NilV
    (SLambda 1 [word] unary word (ConsV Here NilV)
       (SLet (EAluBin AluAdd Here (There Here) word) (TReturn Here))
       (TReturn Here)) $
  SApply Here unary (TClosure 1) (ConsV (There Here) NilV) $
  SApply Here unary word (ConsV (There (There (There Here))) NilV) (TReturn Here)

deadCapture : UIRModule
deadCapture = program [family] $
  MkTypedFn 3 "dead_capture" [(word,Borrow),(word,Borrow),(word,Borrow)] word $
  SLambda 0 [word,word] unary word (ConsV Here (ConsV (There Here) NilV))
    (SLet (EAluBin AluAdd Here (There Here) word) (TReturn Here)) $
  SApply Here unary word (ConsV (There (There (There Here))) NilV) (TReturn Here)

uninhabitedClosure : UIRModule
uninhabitedClosure =
  let m = program [family] $ MkTypedFn 4 "ignore_clos" [(TClosure 0,Borrow)] TUnit $
            SLet (EConst CUnit) (TReturn Here)
  in { sums := [(0,[[TClosure 0]])] } m

entry : UIRModule -> Tested FnGraph
entry m = findFn m.entryName m

runValue : UIRModule -> List Val -> Tested Integer
runValue m args = do
  ((_ ** VBits W64 Signed raw), _) <- evalFn m m.entryName args emptyHeap
    | (v, _) => Left (Refused "unexpected return value" v)
  Right (interpWord W64 Signed raw)

close : UIRModule -> Tested (UIRModule,DefuncStats)
close m = do
  input <- assertOk m.entryName (verifyModule PhPreDefunc noImports m)
  (result,stats) <- assertOk "defunctionalization" (defunctionalizeModuleChecked input)
  _ <- assertOk "verify closed module" (verifyModule PhPostDefunc noImports result)
  _ <- assertEq "all definitions, block arguments and constructors closed" True
    (null result.closures && all (allClosed Functions) result.fns &&
     all (all (closedTys Functions) . snd) result.sums)
  Right (result,stats)

answer : String -> UIRModule -> UIRModule -> List Val -> Integer -> Tested String
answer name source closed args expected = do
  _ <- assertEq (name ++ " source") expected !(runValue source args)
  assertEq (name ++ " result") expected !(runValue closed args)

closureChecks : Tested (List String)
closureChecks = do
  let i = mkVBits W64 Signed
      args = [i 100,i 3,i 7]
  (first, s1) <- close single
  (joined, s2) <- close choice
  (nested, s3) <- close curried
  (pruned, _) <- close deadCapture
  (unused, s5) <- close uninhabitedClosure
  let promoted = exposeTailCalls first
  _ <- assertOk "tail transfer" (verifyModule PhPostDefunc noImports promoted)
  tail <- entry promoted
  body <- entry joined
  let isTag = \f => any (\n => n.op == OpTag) f.nodes
      fields = \f => length (filter (\n => n.op == OpField) f.nodes)
      atom = \n => case n.instr of InstConst (CAtom _ _) => True; _ => False
      stored = \n => case n.instr of InstCon _ _ FreshCell => length n.src == 2; _ => False
  [dispatch] <- pure (filter isTag joined.fns)
    | _ => Left (Broken "expected one tag dispatcher")
  [(sid, _)] <- pure joined.sums | _ => Left (Broken "expected one closure family")
  Just layout <- pure (findSum sid (computeLayouts joined targetAppleM6))
    | Nothing => Left (Broken "missing closure layout")
  copy <- assertOk "decode closed module" (decodeModule (encodeModule joined))
  let malformed = { closures := [MkClosSig unary TBool] } single
  traverse id
    [ assertEq "known lambda enters its worker directly" (MkDefuncStats 1 0 1 0) s1
    , answer "single capture" single first [i 19,i 23] 42
    , assertEq "tail position exposes a tail call" True (any (\n => n.op == OpTailCall) tail.nodes)
    , assertEq "join requires one dispatcher" (MkDefuncStats 2 1 1 1) s2
    , answer "zero captures" choice joined ((_ ** VBool True) :: args) 18
    , answer "two captures" choice joined ((_ ** VBool False) :: args) 131
    , assertEq "dispatcher tests tag and recovers two fields" (True,2)
        (any (\n => n.op == OpSwitch) dispatch.nodes, fields dispatch)
    , assertEq "atom and allocated environment" (True,True) (any atom body.nodes, any stored body.nodes)
    , assertEq "one atom and an unboxed 24-byte inline environment"
        (SLInlineOption 0 1 [(0, word), (1, word)] (MkSizeAlign 24 A8), 0)
        (layout.repr, layout.maxCellBytes)
    , assertEq "nested lambdas" (MkDefuncStats 2 0 2 0) s3
    , answer "curried" curried nested [i 17,i 25] 42
    , assertEq "dead capture pruned" [(0,[[word]])] pruned.sums
    , answer "live capture" deadCapture pruned [i 30,i 999,i 12] 42
    , assertEq "uninhabited family has a layout and no dispatcher" (1,0,True)
        (s5.sumsCreated,s5.dispatchFnsCreated,any (null . snd) unused.sums)
    , assertEq "wrong declared result rejected" True
        (case verifyModule PhPreDefunc noImports malformed of Left _ => True; Right _ => False)
    , assertEq "binary wire round trip" True (numbered joined == Right copy) ]

validSlots : CtorLayout -> Bool
validSlots c =
  let bytes = ctorTotalBytes c in
  alignUp bytes A8 == bytes && (ctorIsAtom c || bytes == 0 || walk 8 False (ctorFields c) bytes)
  where
    walk : Nat -> Bool -> List FieldSlot -> Nat -> Bool
    walk cur _ [] endB = cur <= endB
    walk cur scalar (s :: rest) endB =
      alignUp s.byteOffset s.align == s.byteOffset && cur <= s.byteOffset &&
      not (scalar && s.isDmpPtr) &&
      walk (s.byteOffset + s.byteSize) (scalar || not s.isDmpPtr) rest endB

insertEverywhere : a -> List a -> List (List a)
insertEverywhere x [] = [[x]]
insertEverywhere x (y :: ys) = (x :: y :: ys) :: map (y ::) (insertEverywhere x ys)

permutations : List a -> List (List a)
permutations [] = [[]]
permutations (x :: xs) = concatMap (insertEverywhere x) (permutations xs)

matchesFields : CtorLayout -> List Ty -> Bool
matchesFields c = go 0
  where
    go : Nat -> List Ty -> Bool
    go i [] = isNothing (findLogicalField i c)
    go i (t :: ts) = case findLogicalField i c of
      Just s => s.ty == t && go (S i) ts
      Nothing => False

checkPermutation : List Ty -> Bool
checkPermutation fields =
  let layouts = computeLayouts (moduleOf 0 [(99,[fields])] [] []) targetAppleM6
  in case findSum 99 layouts >>= findCtor 0 of
       Nothing => False
       Just c => ctorTotalBytes c == 40 && ctorPtrFieldCount c == 2 &&
         map (.byteOffset) (ctorFields c) == [8,16,24,32] && validSlots c && matchesFields c fields &&
         map (.sumId) layouts.sums == [99] && isNothing (findSum 0 layouts)

layoutChecks : Tested (List String)
layoutChecks = do
  let cons = [word,TStr,TInt W8 Unsigned,TSum 4]
      packed = [TInt W8 Unsigned,TStr,TInt W16 Signed,word,TSum 4,TF32]
      spec = moduleOf 0
        [(0,[]), (1,[[]]), (2,[[],[]]), (3,[[],[],[]]), (4,[[],[word,TSum 4]]),
         (5,[[word],[],[],[],[],[]]), (6,[cons]), (7,[packed]), (8,[[word],[TStr]]),
         (9,[[],[word]]), (10,[[],[TStr]]), (11,[[word, TInt W32 Unsigned]]),
         (12,[[TStr],[TStr]]), (13,[[],[TFin 5]]), (14,[[],[TSum 13]]),
         (15,[[TFin 5],[TFin 10]]), (16,[[TFin 4, TFin 8, TBool]]),
         (17,[[],[TSum 16]]), (18,[[],[TInt W8 Unsigned]]),
         (29,[[],[word],[]])] [] []
      table = computeLayouts spec targetAppleM6
      fetch : Nat -> Tested SumLayoutInfo
      fetch = \id => maybe (Left (Refused "missing layout" id)) Right (findSum id table)
      ctor : SumLayoutInfo -> Nat -> Tested CtorLayout
      ctor = \s, c => maybe (Left (Refused "missing constructor" c)) Right (findCtor c s)
      slots : CtorLayout -> List (Nat,Nat,Nat,Bool)
      slots = map (\s => (s.logicalIdx,s.byteOffset,s.byteSize,s.isDmpPtr)) . ctorFields
  voidTy <- fetch 0
  unit <- fetch 1
  boolean <- fetch 2
  ordering <- fetch 3
  opt <- fetch 4
  file <- fetch 5
  mixed <- fetch 6
  ordered <- fetch 7
  eitherTy <- fetch 8
  inlineOpt <- fetch 9
  nullOpt <- fetch 10
  inlineProd <- fetch 11
  inlineEither <- fetch 12
  maybeFin5 <- fetch 13
  maybeMaybeFin5 <- fetch 14
  eitherFin5Fin10 <- fetch 15
  packedTuple <- fetch 16
  maybePackedTuple <- fetch 17
  maybeFin256 <- fetch 18
  middle <- fetch 29
  c0 <- ctor opt 0
  c1 <- ctor opt 1
  payload <- ctor file 0
  lastAtom <- ctor file 5
  first <- ctor mixed 0
  second <- ctor ordered 0
  let allPerms = permutations cons
  traverse id
    [ assertEq "void and unit" (ZeroWord,0,ZeroWord,0)
        (sumKind voidTy,voidTy.maxCellBytes,sumKind unit,unit.maxCellBytes)
    , assertEq "pure enums" (Niched,SLPureEnum 2,0,Niched,SLPureEnum 3,0)
        (sumKind boolean,boolean.repr,boolean.maxCellBytes,sumKind ordering,ordering.repr,ordering.maxCellBytes)
    , assertEq "recursive niched payload" (Niched,SLPtrNiche 1 1,0,24,24)
        (sumKind opt,opt.repr,ctorTotalBytes c0,ctorTotalBytes c1,opt.maxCellBytes)
    , assertEq "unboxed inline option"
        (SLInlineOption 0 1 [(0, word)] (MkSizeAlign 16 A8), False)
        (inlineOpt.repr, inlineOpt.needsRC)
    , assertEq "unboxed null-ptr option"
        (SLNullPtrOption 0 1 0 TStr, True)
        (nullOpt.repr, nullOpt.needsRC)
    , assertEq "unboxed inline product"
        (SLInlineProd [(0, word), (1, TInt W32 Unsigned)] (MkSizeAlign 16 A8), False)
        (inlineProd.repr, inlineProd.needsRC)
    , assertEq "unboxed inline either"
        (SLInlineEither TStr 0 TStr 0 (MkSizeAlign 16 A8), True)
        (inlineEither.repr, inlineEither.needsRC)
    , assertEq "1-byte niche Maybe (Fin 5)"
        (SLScalarNiche 0 1 0 (TFin 5) W8 5, MkSizeAlign 1 A1, False)
        (maybeFin5.repr, sumReprSizeAlign maybeFin5.repr, maybeFin5.needsRC)
    , assertEq "1-byte nested Maybe (Maybe (Fin 5))"
        (SLScalarNiche 0 1 0 (TSum 13) W8 6, MkSizeAlign 1 A1, False)
        (maybeMaybeFin5.repr, sumReprSizeAlign maybeMaybeFin5.repr, maybeMaybeFin5.needsRC)
    , assertEq "1-byte scalar Either (Fin 5) (Fin 10)"
        (SLScalarEither (TFin 5) 0 5 (TFin 10) 0 W8 15, MkSizeAlign 1 A1, False)
        (eitherFin5Fin10.repr, sumReprSizeAlign eitherFin5Fin10.repr, eitherFin5Fin10.needsRC)
    , assertEq "1-byte bit-packed (Fin 4, Fin 8, Bool)"
        (SLBitPacked [(0, TFin 4, 0, 2), (1, TFin 8, 2, 3), (2, TBool, 5, 1)] W8 6, MkSizeAlign 1 A1, False)
        (packedTuple.repr, sumReprSizeAlign packedTuple.repr, packedTuple.needsRC)
    , assertEq "1-byte niche Maybe (Fin 4, Fin 8, Bool)"
        (SLScalarNiche 0 1 0 (TSum 16) W8 64, MkSizeAlign 1 A1, False)
        (maybePackedTuple.repr, sumReprSizeAlign maybePackedTuple.repr, maybePackedTuple.needsRC)
    , assertEq "2-byte inline option Maybe (Fin 256) (no spare niche in u8)"
        (SLInlineOption 0 1 [(0, TInt W8 Unsigned)] (MkSizeAlign 2 A1), False)
        (maybeFin256.repr, maybeFin256.needsRC)
    , assertEq "leading payload" (Niched,SLPtrNiche 0 5,16,0,16)
        (sumKind file,file.repr,ctorTotalBytes payload,ctorTotalBytes lastAtom,file.maxCellBytes)
    , assertEq "immediate bounds preserve constructor discriminants" (1,6,3)
        (immediateLimit opt.repr,immediateLimit file.repr,immediateLimit middle.repr)
    , assertEq "managed fields precede aligned scalar fields"
        (Single,2,40,A8,[(1,8,8,True),(3,16,8,True),(0,24,8,False),(2,32,1,False)])
        (sumKind mixed,ctorPtrFieldCount first,ctorTotalBytes first,ctorAlign first,slots first)
    , assertEq "descending alignment removes internal padding"
        (2,40,[(1,8,8,True),(4,16,8,True),(3,24,8,False),(5,32,4,False),(2,36,2,False),(0,38,1,False)])
        (ctorPtrFieldCount second,ctorTotalBytes second,slots second)
    , assertEq "two payload constructors" (Tagged,SLTagged,16) (sumKind eitherTy,eitherTy.repr,eitherTy.maxCellBytes)
    , assertEq "aligned and disjoint slots" True (all validSlots (concatMap (.ctors) table.sums))
    , assertEq "all logical fields remain addressable" (True,True) (matchesFields first cons,matchesFields second packed)
    , assertEq "24 field permutations and sparse layout lookup" (24,True) (length allPerms, all checkPermutation allPerms) ]

-- A table answers for exactly the ids it holds. The ids asked for come from a
-- numbering of their own and go one past the end. An id does not say which
-- graph it is from: one of another graph finds the row at its place.
tableChecks : Tested (List String)
tableChecks = map pure $ assertEq "an id reads the row at its place, and none past the end" [] $ do
  n <- [0 .. 5]
  held <- subsets (ids n)
  let rows = map (\u => (u, 7 + u.ordinal)) held
      asked = ids (S n)
      end = snd (allotAll n emptyBound)
      model = map (\u => (lookup u rows, if u.ordinal < n then Just (lookup u rows) else Nothing, elem u held)) asked
      real = runST $ \_ => do
        sparse <- fromListNatMap end rows
        dense <- fromPairsIdTable end Nothing (map (map Just) rows)
        marks <- newSTBitSet end
        forEachST held (setBitST marks)
        mapListST (\u => do
          a <- lookupST sparse u
          b <- readIdTable dense u
          c <- testBitST marks u
          pure (a, b, c)) asked
  if real == model then [] else [(n, held, real)]
  where
    ids : Nat -> List UOpId
    ids n = toList (fst (allotAll n emptyBound))

    subsets : List a -> List (List a)
    subsets [] = [[]]
    subsets (x :: xs) = subsets xs ++ map (x ::) (subsets xs)

public export
runPassSuite : Tested (List String)
runPassSuite = do
  closures <- closureChecks
  layouts <- layoutChecks
  tables <- tableChecks
  opt <- runOptAndMemorySuite
  inlineChecks <- runInlineAndStrWriterSuite
  pipeline <- runTailAndPipelineSuite
  wave3 <- runWave3Suite
  Right (closures ++ layouts ++ tables ++ opt ++ inlineChecks ++ pipeline ++ wave3)
