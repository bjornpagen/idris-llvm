-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing flat-arena UOp builder.
|||
||| Scalar recipes share within a lexical scope. Reads, guards and calls
||| bind their result in order. A child inherits the parent's bindings and
||| recipes together, unless it runs in isolation.
module Front.Builder

import Core.Name
import Data.List
import Front.Diag
import public Front.Lower.Premise
import Data.SortedMap
import Libraries.Data.IntMap
import UOp.Arena
import UOp.Bits
import public UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

compareWidth : Width -> Width -> Ordering
compareWidth a b = compare (widthBits a) (widthBits b)

compareSign : Signedness -> Signedness -> Ordering
compareSign Signed   Signed   = EQ
compareSign Signed   Unsigned = LT
compareSign Unsigned Signed   = GT
compareSign Unsigned Unsigned = EQ

comparePacked4 : Packed4Kind -> Packed4Kind -> Ordering
comparePacked4 a b = compare (packed4Code a) (packed4Code b)

compareMode : OwnershipMode -> OwnershipMode -> Ordering
compareMode a b = compare (ownershipCode a) (ownershipCode b)

mutual
  export
  compareTy : Ty -> Ty -> Ordering
  compareTy a b = case compare (tyTag a) (tyTag b) of
    EQ => compareSame a b
    o  => o
    where
      compareSame : Ty -> Ty -> Ordering
      compareSame (TInt w1 s1)   (TInt w2 s2)   = case compareWidth w1 w2 of EQ => compareSign s1 s2; o => o
      compareSame (TSum x)       (TSum y)       = compare x y
      compareSame (TProd xs)     (TProd ys)     = compareTyList xs ys
      compareSame (TArray r1 x)  (TArray r2 y)  = case compare r1 r2 of EQ => compareTy x y; o => o
      compareSame (TLArray r1 x) (TLArray r2 y) = case compare r1 r2 of EQ => compareTy x y; o => o
      compareSame (TIORef x)     (TIORef y)     = compareTy x y
      compareSame (TIOArray x)   (TIOArray y)   = compareTy x y
      compareSame (TClosure x)   (TClosure y)   = compare x y
      compareSame (TMemo x)      (TMemo y)      = compareTy x y
      compareSame (THolePtr x)   (THolePtr y)   = compareTy x y
      compareSame (TForeign x)   (TForeign y)   = compare x y
      compareSame (TPacked4 x)   (TPacked4 y)   = comparePacked4 x y
      compareSame (TVec n1 x)    (TVec n2 y)    = case compare n1 n2 of EQ => compareTy x y; o => o
      compareSame _              _              = EQ

  compareTyList : List Ty -> List Ty -> Ordering
  compareTyList []        []        = EQ
  compareTyList []        (_ :: _)  = LT
  compareTyList (_ :: _)  []        = GT
  compareTyList (x :: xs) (y :: ys) = case compareTy x y of EQ => compareTyList xs ys; o => o

compareParamList : List (Ty, OwnershipMode) -> List (Ty, OwnershipMode) -> Ordering
compareParamList []        []        = EQ
compareParamList []        (_ :: _)  = LT
compareParamList (_ :: _)  []        = GT
compareParamList ((t1, m1) :: xs) ((t2, m2) :: ys) =
  case compareTy t1 t2 of
    EQ => case compareMode m1 m2 of
            EQ => compareParamList xs ys
            o  => o
    o  => o

||| Structural key for closure family signatures including per-parameter
||| ownership modes, preventing linear vs unrestricted closure family collisions.
public export
record ClosSigKey where
  constructor MkClosSigKey
  sigParams : List (Ty, OwnershipMode)
  sigRet    : Ty

public export
Eq ClosSigKey where
  a == b = a.sigParams == b.sigParams && a.sigRet == b.sigRet

public export
Ord ClosSigKey where
  compare a b = case compareParamList a.sigParams b.sigParams of
    EQ => compareTy a.sigRet b.sigRet
    o  => o

||| Sealed verified closure family handle pairing a closure ID with its
||| registered parameter signature `(Ty, OwnershipMode)` and return type.
||| Its constructor is private to `Front.Builder` and minted exclusively via `ClosTable`.
export
data ClosHandle : Type where
  MkClosHandle : Nat -> List (Ty, OwnershipMode) -> Ty -> ClosHandle

export
(.closId) : ClosHandle -> Nat
(.closId) (MkClosHandle cid _ _) = cid

export
(.argParams) : ClosHandle -> List (Ty, OwnershipMode)
(.argParams) (MkClosHandle _ ps _) = ps

export
(.argTys) : ClosHandle -> List Ty
(.argTys) (MkClosHandle _ ps _) = map Builtin.fst ps

export
(.argModes) : ClosHandle -> List OwnershipMode
(.argModes) (MkClosHandle _ ps _) = map Builtin.snd ps

export
(.retTy) : ClosHandle -> Ty
(.retTy) (MkClosHandle _ _ r) = r

export
Eq ClosHandle where
  a == b = a.closId == b.closId && a.argParams == b.argParams && a.retTy == b.retTy

||| Sealed bidirectional closure-family registry guaranteeing every `ClosHandle`
||| corresponds to a unique registered `(argParams, retTy)` signature.
export
record ClosTable where
  constructor MkClosTable
  nextClos  : Nat
  closIdMap : SortedMap ClosSigKey ClosHandle
  closSigs  : IntMap ClosHandle

export
emptyClosTable : ClosTable
emptyClosTable = MkClosTable 0 SortedMap.empty IntMap.empty

export
mintClosHandle : List (Ty, OwnershipMode) -> Ty -> ClosTable -> (ClosHandle, ClosTable)
mintClosHandle argParams retTy tbl =
  let key = MkClosSigKey argParams retTy in
  case SortedMap.lookup key tbl.closIdMap of
    Just h  => (h, tbl)
    Nothing =>
      let h = MkClosHandle tbl.nextClos argParams retTy
      in (h, { nextClos  := S h.closId
             , closIdMap $= SortedMap.insert key h
             , closSigs  $= IntMap.insert (cast h.closId) h } tbl)

export
lookupClosHandle : Nat -> ClosTable -> Maybe ClosHandle
lookupClosHandle cid tbl = IntMap.lookup (cast cid) tbl.closSigs

||| A specialization reserves its complete signature before lowering the
||| body. Recursive and ordinary calls both use that reservation.
public export
record CtorInfo where
  constructor MkCtorInfo
  ctorSum      : Nat
  ctorName     : Name
  ctorId       : Nat
  arity        : Nat
  erasedPos    : List Bool
  fieldTys     : List Ty
  isImpossible : Bool

public export
record FnInfo where
  constructor MkFnInfo
  fnIdx       : Nat
  mangledName : String
  paramTys    : List (Ty, OwnershipMode)
  retTy       : Ty

||| Structural region nesting / terminator / apply-arity error returned instead
||| of silently corrupting the graph.
public export
data RegionError
  = ErrCloseAtRoot
  | ErrFinishWithOpenSub RegionId
  | ErrUntrustedUnreachable
  | ErrMissingValue UOpId
  | ErrSignature String (List Ty) (List Ty)
  | ErrBinding String

public export
Show RegionError where
  show ErrCloseAtRoot = "finishSubRegion called at root region (unbalanced open/close)"
  show (ErrFinishWithOpenSub rid) = "finishRoot called with unclosed sub-region r" ++ show rid
  show ErrUntrustedUnreachable = "a non-returning exit must immediately follow a terminating call"
  show (ErrMissingValue uid) = "value v" ++ show uid ++ " is not in scope"
  show (ErrSignature name want got) = name ++ " expected " ++ show want ++ ", got " ++ show got
  show (ErrBinding msg) = msg

data LocalDef = Input BlockArg | Defined UOpNode

bindingId : LocalDef -> UOpId
bindingId (Input arg) = arg.argId
bindingId (Defined nd) = nd.nodeId

bindingTy : LocalDef -> Ty
bindingTy (Input arg) = arg.argTy
bindingTy (Defined nd) = nd.ty

record OpenRegion where
  constructor MkOpenRegion
  rgnId     : RegionId
  result    : Ty
  args      : List BlockArg
  stepsRev  : List UOpId
  bindings  : IntMap LocalDef
  scopes    : ScopedTable

data Body = Arm | LambdaBody ClosHandle (List UOpId) | MemoBody Ty (List UOpId) | FillBody UOpId

bodyKind : Body -> RegionKind
bodyKind Arm = RgnSwitchArm
bodyKind (LambdaBody _ _) = RgnLambda
bodyKind (MemoBody _ _) = RgnMemo
bodyKind (FillBody _) = RgnRangeBody

data Parents = AtRoot | InSub Body OpenRegion Parents

export
record FnBuilder where
  constructor MkFnBuilder
  fnName          : String
  nextNode        : UOpId
  nextRgn         : RegionId
  nodesRev        : List UOpNode
  finishedRgnsRev : List RegionNode
  current         : OpenRegion
  parents         : Parents
  origins         : List (UOpId, Origin)

export
remember : Origin -> UOpId -> FnBuilder -> FnBuilder
remember site uid = { origins $= ((uid, site) ::) }

export
rememberResult : Origin -> FnBuilder -> FnBuilder
rememberResult site b = remember site b.nextNode b

export
sitesFor : Nat -> FnBuilder -> Sites -> Sites
sitesFor fn b sites = foldl (\acc, (u, site) => (fn, u, site) :: acc) sites b.origins

-- Arguments occupy SSA IDs, never scheduled instructions. Only the current
-- region can gain bindings. Closing it restores the exact parent snapshot.
openRegion : RegionId -> Ty -> List (Ty, OwnershipMode) -> UOpId ->
             IntMap LocalDef -> ScopedTable -> (OpenRegion, UOpId)
openRegion rid result params start outer scopes =
  let (args, next, env) = bindArgs params start outer
  in (MkOpenRegion rid result args [] env scopes, next)
  where
    bindArgs : List (Ty, OwnershipMode) -> UOpId -> IntMap LocalDef ->
               (List BlockArg, UOpId, IntMap LocalDef)
    bindArgs [] uid env = ([], uid, env)
    bindArgs ((ty, mode) :: rest) uid env =
      let arg = MkBlockArg uid 0 ty mode
          (args, next, env') = bindArgs rest (S uid) (IntMap.insert (cast uid) (Input arg) env)
      in (arg :: args, next, env')

export
initFnBuilder : String -> List (Ty, OwnershipMode) -> Ty -> (List UOpId, FnBuilder)
initFnBuilder name params retTy =
  let (root, next) = openRegion 0 retTy params 0 IntMap.empty [[]]
  in (map argId root.args, MkFnBuilder name next 1 [] [] root AtRoot [])

binding : FnBuilder -> UOpId -> Maybe LocalDef
binding b uid = do
  val <- IntMap.lookup (cast uid) b.current.bindings
  -- The dense map uses machine Int keys. The SSA identity is the full Nat.
  if bindingId val == uid then Just val else Nothing

export
tyOfNode : FnBuilder -> UOpId -> Maybe Ty
tyOfNode b uid = bindingTy <$> binding b uid

operandTypes : FnBuilder -> List UOpId -> Either RegionError (List Ty)
operandTypes b = traverse (\u => maybe (Left (ErrMissingValue u)) Right (tyOfNode b u))

badOperand : Loc -> String -> FrontErr
badOperand loc msg = ErrDiag (MkDiag RefType msg loc "check the primitive's operands and their types")

atSite : Loc -> Either RegionError a -> Either FrontErr a
atSite loc = either (Left . badOperand loc . show) Right

enter : Body -> Ty -> List (Ty, OwnershipMode) -> FnBuilder -> (List UOpId, FnBuilder)
enter body ret params b =
  let rid = b.nextRgn
      (env, scopes) = if isIsolatedKind (bodyKind body) then (IntMap.empty, [[]])
                        else (b.current.bindings, pushScope b.current.scopes)
      (sub, next) = openRegion rid ret params b.nextNode env scopes
  in (map argId sub.args, { nextRgn := S rid, nextNode := next, current := sub
                          , parents := InSub body b.current b.parents } b)

export
enterArm : FnBuilder -> FnBuilder
enterArm b = snd (enter Arm b.current.result [] b)

-- Resolve the environment before entering isolation. The same captures
-- that determine the parameter types will be stored when the body closes.
enterCaptured : Loc -> (List UOpId -> Body) -> Ty -> List (Ty, OwnershipMode) ->
                List (UOpId, Ty) -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
enterCaptured loc body ret params captures b = atSite loc $ do
  let (ids, expected) = unzip captures
  actual <- operandTypes b ids
  unless (actual == expected) $ Left (ErrSignature "captures" expected actual)
  pure (enter (body ids) ret (params ++ map (\ty => (ty, Owned)) actual) b)

export
enterLambda : Loc -> ClosHandle -> List (UOpId, Ty) -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
enterLambda loc h = enterCaptured loc (LambdaBody h) h.retTy h.argParams

export
enterMemo : Loc -> Ty -> List (UOpId, Ty) -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
enterMemo loc ty = enterCaptured loc (MemoBody ty) ty []

export
enterFill : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
enterFill loc extent b = atSite loc $ do
  [TInt W64 Signed] <- operandTypes b [extent] | ts => Left (ErrSignature "range" [TInt W64 Signed] ts)
  let ([idx], b') = enter (FillBody extent) TUnit [(TInt W64 Signed, Borrow)] b
    | _ => Left (ErrBinding "missing range index")
  pure (idx, b')

-- A tail call carries the reserved signature until the actual result
-- destination and all its arguments can be checked together.
public export
data RegionExit
  = YieldValue UOpId
  | BranchOn UOpId (List (Integer, RegionId)) RegionId
  | TailTo FnInfo (List UOpId)
  | CrashAt CrashCause Loc
  | CrashMessage Loc UOpId
  | AfterExit

public export
RegionEnd : Type
RegionEnd = (RegionExit, FnBuilder)

checkedCall : FnBuilder -> FnInfo -> List UOpId -> Ty -> String -> Either RegionError ()
checkedCall b info ids ret kind = do
  ts <- operandTypes b ids
  let sig = MkFnSig info.mangledName info.paramTys info.retTy
      targets = Specialized (\i => if i == info.fnIdx then Just sig else Nothing)
  either (Left . ErrBinding . show) Right
    (checkCall targets b.nextNode info.fnIdx info.mangledName ts (Just ret) kind)

terminal : RegionExit -> FnBuilder -> Either RegionError UOpNode
terminal exit b =
  let uid = b.nextNode; home = b.current.rgnId in case exit of
    YieldValue u => do
      ty <- operandTypes b [u]
      unless (ty == [b.current.result]) $ Left (ErrSignature "return" [b.current.result] ty)
      pure (mkTermNode uid 0 TUnit home [u] InstReturn).node
    BranchOn u arms def => do
      [t] <- operandTypes b [u] | _ => Left (ErrMissingValue u)
      unless (isScrutTyBool t) $ Left (ErrBinding ("invalid switch on " ++ show t))
      pure (mkTermNode uid 0 TUnit home [u] (InstSwitch arms def)).node
    TailTo info args => do
      checkedCall b info args b.current.result "tail call"
      pure (mkTermNode uid 0 TUnit home args (InstTailCall info.fnIdx info.mangledName)).node
    CrashAt cause loc => Right (mkTermNode uid 0 TUnit home [] (InstCrash cause loc)).node
    CrashMessage loc u => do
      [TStr] <- operandTypes b [u] | ts => Left (ErrSignature "crash message" [TStr] ts)
      pure (mkTermNode uid 0 TUnit home [u] (InstCrash CrashUserMessage loc)).node
    AfterExit => do
      step :: _ <- pure b.current.stepsRev | _ => Left ErrUntrustedUnreachable
      Just (Defined nd) <- pure (binding b step) | _ => Left ErrUntrustedUnreachable
      InstExtCall sid nm <- pure nd.instr | _ => Left ErrUntrustedUnreachable
      unless (resolveBuiltinSym sid nm == Just SymExit) $ Left ErrUntrustedUnreachable
      pure (mkTermNode uid 0 TUnit home [] (InstUnreachable True)).node

seal : OpenRegion -> Maybe RegionId -> RegionKind -> UOpId -> RegionNode
seal r parent kind term = MkRegionNode r.rgnId parent kind r.args [] (reverse r.stepsRev) term

close : RegionEnd -> Either RegionError (Body, RegionId, FnBuilder)
close (exit, b) = do
  InSub body parent rest <- pure b.parents | AtRoot => Left ErrCloseAtRoot
  nd <- terminal exit b
  let sub = b.current
      sealed = seal sub (Just parent.rgnId) (bodyKind body) b.nextNode
  Right (body, sub.rgnId, { finishedRgnsRev $= (sealed ::), nodesRev $= (nd ::)
                          , nextNode $= S, parents := rest, current := parent } b)

export
finishSubRegion : RegionEnd -> Either RegionError (RegionId, FnBuilder)
finishSubRegion term = do
  (Arm, rid, b) <- close term | _ => Left (ErrBinding "expected switch arm")
  pure (rid, b)

export
finishRoot : RegionEnd -> Either RegionError FnGraph
finishRoot (exit, b) = do
  case b.parents of
    InSub _ _ _ => Left (ErrFinishWithOpenSub b.current.rgnId)
    AtRoot => do
      nd <- terminal exit b
      let root = b.current
          sealed = seal root Nothing RgnFnBody b.nextNode
      Right (MkFnGraph b.fnName root.result root.rgnId
                  (reverse (nd :: b.nodesRev)) (reverse (sealed :: b.finishedRgnsRev)))

define : UOpNode -> OpenRegion -> FnBuilder -> (UOpId, FnBuilder)
define nd scope b =
  let here = { bindings $= IntMap.insert (cast nd.nodeId) (Defined nd) } scope
  in (nd.nodeId, { nextNode $= S, nodesRev $= (nd ::), current := here } b)

emitPure : PureKey -> FnBuilder -> (UOpId, FnBuilder)
emitPure key b =
  case lookupScope key b.current.scopes of
    Just existing => (existing, b)
    Nothing => define (recipeNode b.nextNode b.current.rgnId key)
                      ({ scopes $= insertScope key b.nextNode } b.current) b

emitStmt : Instruction -> Ty -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitStmt ins ty srcs b =
  let nd = MkUOpNode b.nextNode 0 ty b.current.rgnId srcs ins
  in define nd ({ stepsRev $= (b.nextNode ::) } b.current) b

export
finishBody : Loc -> RegionEnd -> Either FrontErr (UOpId, FnBuilder)
finishBody loc end = do
  (body, rid, b) <- atSite loc (close end)
  case body of
    Arm => Left (badOperand loc "expected a binding body")
    LambdaBody h caps => Right (emitStmt (InstLambda h.closId rid) (TClosure h.closId) caps b)
    MemoBody ty caps => Right (emitStmt (InstMemoDelay (null caps) rid) (TMemo ty) caps b)
    FillBody extent => Right (emitStmt (InstRange AxisLoop rid) TUnit [extent] b)

export
emitConst : ConstVal -> FnBuilder -> (UOpId, FnBuilder)
emitConst CEmptyBuilder = emitStmt (InstConst CEmptyBuilder) TBuilder []
emitConst cv            = emitPure (PKConst cv)

resolveOperand : Loc -> FnBuilder -> UOpId -> Either FrontErr LocalDef
resolveOperand loc b uid = case binding b uid of
  Just val => Right val
  Nothing => Left (badOperand loc ("value v" ++ show uid ++ " is not available in " ++ b.fnName))

export
operandTy : Loc -> FnBuilder -> UOpId -> Either FrontErr Ty
operandTy loc b uid = bindingTy <$> resolveOperand loc b uid

-- A literal or the result of the very same unary check carries its own
-- evidence. No fact is attached to the unchecked source of the guard.
established : GuardKind -> LocalDef -> Bool
established kind (Defined nd) = case (kind, nd.instr) of
  (GuardNonZero, InstConst c) => nonZeroLiteral c
  (GuardNonZero, InstGuard GuardNonZero _ _) => True
  (GuardFinite, InstConst (CF64 bits)) => isFiniteF64Bits bits
  (GuardFinite, InstGuard GuardFinite _ _) => True
  _ => False
established _ (Input _) = False

guardValue : GuardKind -> CrashCause -> Loc -> LocalDef -> List UOpId ->
             FnBuilder -> Either FrontErr (UOpId, FnBuilder)
guardValue kind cause loc v extras b = do
  let ty = bindingTy v
  ts <- traverse (map bindingTy . resolveOperand loc b) extras
  if not (guardTypesOk kind (ty :: ts) ty)
    then Left (badOperand loc ("invalid " ++ guardKindName kind ++ " guard on " ++ show (ty :: ts)))
    else if established kind v then Right (bindingId v, b)
         else Right (emitStmt (InstGuard kind cause loc) ty (bindingId v :: extras) b)

||| The first operand fixes the result type, even for a guard emitted
||| solely to preserve the original crash.
export
emitGuardVal : GuardKind -> CrashCause -> Loc -> UOpId -> List UOpId ->
               FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitGuardVal kind cause loc val extras b = do
  v <- resolveOperand loc b val
  guardValue kind cause loc v extras b

||| Dynamic primitives and clock projections use one typing decision.
||| Only the division alternative needs evidence about its second operand.
export
emitPrimAlu : Loc -> AluOp -> Ty -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitPrimAlu loc op ty ids b = do
  vals <- traverse (resolveOperand loc b) ids
  let ts = map bindingTy vals
  case decideAluTyping op ts ty of
    Nothing => Left (badOperand loc ("invalid " ++ aluOpName op ++ " on " ++ show ts ++ " returning " ++ show ty))
    Just (ATDiv _) => case vals of
      [x, y] => do
        (rhs, b1) <- guardValue GuardNonZero CrashDivisionByZero loc y [] b
        Right (emitPure (PKAlu op ty [bindingId x, rhs]) b1)
      _ => Left (badOperand loc "integer division requires two operands")
    Just _ => Right (emitPure (PKAlu op ty ids) b)

castValue : Loc -> CastOp -> Ty -> LocalDef -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
castValue loc cop dstTy v b = do
  let srcTy = bindingTy v
  Just _ <- pure (decideCastTyping cop srcTy dstTy)
    | Nothing => Left (badOperand loc ("invalid " ++ show cop ++ " from " ++ show srcTy ++ " to " ++ show dstTy))
  (uid, b1) <- case cop of
    CastFPToSI => guardValue GuardFinite CrashNonFiniteCast loc v [] b
    CastFPToUI => guardValue GuardFinite CrashNonFiniteCast loc v [] b
    _ => Right (bindingId v, b)
  Right $ if scalarCast srcTy dstTy then emitPure (PKCast cop dstTy uid) b1
          else emitStmt (InstCast cop) dstTy [uid] b1

export
emitCast : Loc -> CastOp -> Ty -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCast loc cop dstTy src b = do
  v <- resolveOperand loc b src
  castValue loc cop dstTy v b

||| Use the actual source width and interpretation even for identity casts.
export
emitIntConvert : Loc -> Width -> Signedness -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitIntConvert loc w s src b = do
  v <- resolveOperand loc b src
  let convert = \op => castValue loc op (TInt w s) v b
  case bindingTy v of
    TInt from sign => case compareWidth from w of
      EQ => if sign == s then Right (src, b) else convert CastBitcast
      LT => convert (case sign of Signed => CastSExt; Unsigned => CastZExt)
      GT => convert CastTrunc
    t => Left (badOperand loc ("expected integer input, got " ++ show t))

export
emitWhere : Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitWhere loc c t f b = do
  testTy <- bindingTy <$> resolveOperand loc b c
  ty <- bindingTy <$> resolveOperand loc b t
  alt <- bindingTy <$> resolveOperand loc b f
  if testTy /= TBool || ty /= alt
    then Left (badOperand loc ("invalid selection on " ++ show [testTy, ty, alt]))
    else Right $ if isManagedTy ty then emitStmt InstWhere ty [c,t,f] b
                 else emitPure (PKWhere ty c t f) b

checkCell : Loc -> CtorInfo -> UOpId -> FnBuilder -> Either FrontErr ()
checkCell loc ci cell b = do
  ty <- operandTy loc b cell
  unless (ty == TSum ci.ctorSum && not ci.isImpossible) $
    Left (badOperand loc ("cannot project " ++ show ci.ctorName ++ " from " ++ show ty))

export
emitField : Loc -> CtorInfo -> Nat -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitField loc ci i cell b = do
  checkCell loc ci cell b
  t :: _ <- pure (drop i ci.fieldTys)
    | [] => Left (badOperand loc ("missing field " ++ show i ++ " of " ++ show ci.ctorName))
  Right (emitStmt (InstField ci.ctorSum ci.ctorId i) t [cell] b)

-- Bulk projection consumes the layout once, including for large closure environments.
export
emitFields : Loc -> CtorInfo -> UOpId -> FnBuilder -> Either FrontErr (List (UOpId, Ty), FnBuilder)
emitFields loc ci cell b = do
  checkCell loc ci cell b
  Right (go 0 ci.fieldTys b)
  where
    go : Nat -> List Ty -> FnBuilder -> (List (UOpId, Ty), FnBuilder)
    go _ [] st = ([], st)
    go i (t :: ts) st =
      let (u, st1) = emitStmt (InstField ci.ctorSum ci.ctorId i) t [cell] st
          (us, st2) = go (S i) ts st1
      in ((u, t) :: us, st2)

export
emitTag : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitTag loc cell b = do
  TSum _ <- operandTy loc b cell | t => Left (badOperand loc ("tag of " ++ show t))
  Right (emitStmt InstTag (TInt W32 Unsigned) [cell] b)

export
emitCon : Loc -> CtorInfo -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCon loc ci fields b = do
  when ci.isImpossible $ Left (badOperand loc ("impossible constructor " ++ show ci.ctorName))
  ts <- atSite loc (operandTypes b fields)
  unless (ts == ci.fieldTys) $ atSite loc (Left (ErrSignature (show ci.ctorName) ci.fieldTys ts))
  Right $ case fields of
    [] => emitConst (CAtom ci.ctorSum ci.ctorId) b
    _  => emitStmt (InstCon ci.ctorSum ci.ctorId 0) (TSum ci.ctorSum) fields b

export
emitCall : Loc -> FnInfo -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCall loc info args b = do
  atSite loc (checkedCall b info args info.retTy "call")
  pure (emitStmt (InstCall info.fnIdx info.mangledName) info.retTy args b)

emitExternal : Loc -> RustRegistry -> Nat -> String -> Ty -> List UOpId -> FnBuilder ->
               Either FrontErr (UOpId, FnBuilder)
emitExternal loc imports sid name ret ids b = do
  ts <- atSite loc (operandTypes b ids)
  Right () <- pure (checkExternal imports sid name ts ret) | Left e => Left (badOperand loc e)
  pure (emitStmt (InstExtCall sid name) ret ids b)

export
emitBuiltin : Loc -> BuiltinSym -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitBuiltin loc bs =
  let s = builtinExtSym bs
      ret = case s.ret of THandle => ti64; t => t
  in emitExternal loc noImports s.symId s.name ret

export
emitImport : Loc -> RustRegistry -> RustLeaf -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitImport loc imports leaf = emitExternal loc imports rustImportId leaf.callKey leaf.result

export
emitAllocStmt : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitAllocStmt loc cnt ty b = do
  kind <- case ty of
    TBuffer => Right AllocBuffer
    TIORef _ => Right AllocIORef
    TIOArray _ => Right AllocIOArray
    _ => Left (badOperand loc ("unsupported allocation of " ++ show ty))
  ts <- atSite loc (operandTypes b [cnt])
  unless (allocTypesOk kind ts ty) $ Left (badOperand loc "allocation expects an i64 count")
  pure (emitStmt (InstAlloc kind) ty [cnt] b)

access : Loc -> Instruction -> Ty -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
access loc op ty ids b = do
  ts <- atSite loc (operandTypes b ids)
  Just _ <- pure (viewBufferAccess op ty (zip ts ids))
    | Nothing => Left (badOperand loc ("invalid " ++ show (instructionOp op) ++ " on " ++ show ts ++ " returning " ++ show ty))
  pure (emitStmt op ty ids b)

export
emitLoadRef : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitLoadRef loc ref b = do
  Just (TIORef ty) <- pure (tyOfNode b ref) | _ => Left (badOperand loc "expected a reference")
  access loc (InstLoad LoadBorrow) ty [ref] b

export
emitLoadBytes : Loc -> Ty -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitLoadBytes loc ty buf off = access loc (InstLoad LoadUnalignedBytes) ty [buf, off]

export
emitStoreRef : Loc -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitStoreRef loc ref val = access loc (InstStore StoreRaw) TUnit [ref, val]

export
emitStoreBytes : Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitStoreBytes loc buf off val = access loc (InstStore StoreUnalignedBytes) TUnit [buf, off, val]

||| Initialization loops use the same extent for allocation and iteration.
export
emitArrayFill : Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitArrayFill loc arr idx val = access loc (InstStore StoreRaw) TUnit [arr, idx, val]

||| A checked operation cannot carry its guarded offset into another region
||| or supply a different backing array for a subsequent store.
public export
data ArrayAccess = ReadSlot | WriteSlot UOpId | ExchangeSlot UOpId | SwapSlots UOpId

export
emitArrayAccess : Loc -> UOpId -> UOpId -> ArrayAccess -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitArrayAccess loc arr i op b = do
  Just (TIOArray ty) <- pure (tyOfNode b arr) | _ => Left (badOperand loc "expected an IO array")
  (len, b1) <- emitBuiltin loc SymIoArrayLen [arr] b
  let check = \idx => emitGuardVal GuardInBounds CrashIndexOutOfBounds loc idx [len]
      load = \idx => access loc (InstLoad LoadBorrow) ty [arr, idx]
  (x, b2) <- check i b1
  case op of
    ReadSlot => load x b2
    WriteSlot val => emitArrayFill loc arr x val b2
    ExchangeSlot val => access loc (InstExchange ScopeDevice CacheDefault) ty [arr, x, val] b2
    SwapSlots j => do
      (y, b3) <- check j b2
      (a, b4) <- load x b3
      (v, b5) <- load y b4
      (_, b6) <- emitArrayFill loc arr x v b5
      (_, b7) <- emitArrayFill loc arr y a b6
      Right (arr, b7)

export
data CallbackArg = ExistingClosure UOpId | FreshClosure UOpId

||| Capture the argument and its calling convention together. For an
||| immediate call, the newest lambda allocated while lowering this
||| argument has no previous use and cannot be named by the outer scope.
||| Only its reference transfers. The captured values can still be shared.
export
callbackArg : FnBuilder -> UOpId -> FnBuilder -> CallbackArg
callbackArg before u after = case after.nodesRev of
  MkUOpNode v 0 _ home _ (InstLambda _ _) :: _ =>
    if v == u && u >= before.nextNode && home == after.current.rgnId
       then FreshClosure u else ExistingClosure u
  _ => ExistingClosure u

export
callbackId : CallbackArg -> UOpId
callbackId (ExistingClosure u) = u
callbackId (FreshClosure u)    = u

export
callbackMode : CallbackArg -> OwnershipMode
callbackMode (ExistingClosure _) = Borrow
callbackMode (FreshClosure _)    = Owned

export
emitApplyHandle : ClosHandle -> UOpId -> List UOpId -> FnBuilder -> Either RegionError (UOpId, FnBuilder)
emitApplyHandle h clos args b = do
  let ids = clos :: args
      expected = TClosure h.closId :: h.argTys
  actual <- operandTypes b ids
  if expected == actual then Right (emitStmt InstApply h.retTy ids b)
    else Left (ErrSignature ("closure application #" ++ show h.closId) expected actual)

export
emitMemoForce : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, Ty, FnBuilder)
emitMemoForce loc thunk b = do
  Just (TMemo ty) <- pure (tyOfNode b thunk) | _ => Left (badOperand loc "force expects a delayed value")
  let (u, next) = emitStmt (InstMemoForce MemoShared loc) ty [thunk] b
  pure (u, ty, next)

public export
data LowerTarget = TargetReturn Ty | TargetSubReturn Ty | TargetIOReturn Ty

public export
targetTy : LowerTarget -> Ty
targetTy (TargetReturn t) = t; targetTy (TargetSubReturn t) = t; targetTy (TargetIOReturn t) = t
