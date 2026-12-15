-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Recognize the live scalar invocation on the exact input to memory
||| lowering. Only its verified route can supply a dispatch to emission.
module UOp.Pass.Ordered

import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Contract
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Borrow
import UOp.Pass.DefuncCollect
import UOp.Pass.DefuncLift
import UOp.Pass.Demand
import UOp.Pass.InlineClone
import UOp.Pass.InlineUtil
import UOp.Pass.STTables
import UOp.Pass.Layout
import public UOp.Pass.Loan
import UOp.Pass.Rewrite
import UOp.Switch as US
import UOp.Typed
import UOp.Types

%hide Data.List.Quantifiers.All.(::)
%hide Data.List.Quantifiers.All.Nil
%hide Prelude.(>>)
%default total

scalar : Ty -> Bool
scalar (TInt _ _) = True
scalar TBool = True
scalar TChar = True
scalar TF64 = True
scalar _ = False

listItem : UIRModule -> Nat -> Maybe Ty
listItem m sid = do
  Just [[], [ty, TSum rest]] <- pure (Data.List.lookup sid m.sums) | _ => Nothing
  _ <- guard (rest == sid)
  pure ty

-- The exhausted branch either returns the advanced index or a separate
-- argument. Both have type Big, so their roles must survive relinking.
data Exhaustion = FinalIndex | SuppliedEnd

exhaustion : Maybe a -> Exhaustion
exhaustion Nothing = FinalIndex
exhaustion (Just _) = SuppliedEnd

data Transport = OrderedLists Nat Nat | Ordinals Nat Exhaustion | Addressed

-- Readers can descend through immutable fields. Observing their content
-- requires a separate proof for every instruction in every callee.
readable : Ty -> Bool
readable (TSum _) = True
readable TStr = True
readable TBig = True
readable t = scalar t

captureType : Transport -> Ty -> Bool
captureType (Ordinals _ _) = readable
captureType _ = scalar

frozen : UIRModule -> Transport -> Maybe Ty -> Bool
frozen m (Ordinals _ _) Nothing = True
frozen m (OrderedLists _ _) Nothing = True
frozen m placement (Just (TSum cid)) = case Data.List.lookup cid m.sums of
  Just [c] => all (captureType placement) c
  _ => False
frozen m placement (Just t) = captureType placement t
frozen _ _ _ = False

rootFor : Transport -> Nat -> String
rootFor Addressed = atRoot
rootFor _ = \i => "__idris_traversal_" ++ show i

-- Keep the readback of each matched definition. A proof refers to the
-- original graph, including actual operands in order and with multiplicity.
binding : FnGraph -> UOpId -> Maybe (List UOpId, Instruction)
binding f u = map (\n => (n.src, n.instr)) (lookupNode u f.nodes)

data ReadAt : (0 f : FnGraph) -> (0 u : UOpId) -> (0 args : List UOpId) -> Type where
  Read : (op : Instruction) -> (0 exact : binding f u = Just (us,op)) -> ReadAt f u us

node : (f : FnGraph) -> (u : UOpId) -> (args : List UOpId) -> Maybe (ReadAt f u args)
node f u args with (binding f u) proof read
  _ | Nothing = Nothing
  _ | Just (xs,i) = case sameSlots xs args of
    Admit eq => Just (Read i (trans read (cong (\us => Just (us,i)) eq)))
    Decline => Nothing

public export
data Seen : (0 x : a) -> Type where
  Saw : (y : a) -> (0 exact : x = y) -> Seen x

export
observe : (x : a) -> Seen x
observe x = Saw x Refl

block : FnGraph -> RegionId -> Maybe RegionNode
block f r = lookupRegion r f.regions

-- Use the same typed key and first destination as the IR interpreter.
-- Neither a two-constructor enum nor an integer result supplies a bit.
BitRoute : List (Integer,RegionId) -> RegionId -> Type
BitRoute arms def =
  (map (\k => US.dispatch k arms def) (switchKey (CBool True)) = Just (US.dispatch 1 arms def),
   map (\k => US.dispatch k arms def) (switchKey (CBool False)) = Just (US.dispatch 0 arms def))

0 bitRoute : (arms : List (Integer,RegionId)) -> (def : RegionId) -> BitRoute arms def
bitRoute arms def = (Refl, Refl)

predicateAt : FnGraph -> UOpId -> Maybe (Ty, List UOpId, Instruction)
predicateAt f u = map viewNode (lookupNode u f.nodes)

-- Derive the callee's operands from uses, independently of the caller's
-- parameter order. A row may be compared to a literal, passed twice or
-- supplied on either side of a threshold. No expression is moved.
public export
data RowOperand = RowItem | RowCapture | RowConstant UOpNode

operand : FnGraph -> Maybe UOpId -> UOpId -> UOpId -> Maybe RowOperand
operand f captured hd u =
  if u == hd then Just RowItem else if Just u == captured then Just RowCapture else do
    n <- lookupNode u f.nodes
    let (ty, [], InstConst _) = viewNode n | _ => Nothing
    _ <- guard (scalar ty)
    pure (RowConstant n)

operandTy : Maybe Ty -> Ty -> RowOperand -> Maybe Ty
operandTy _ item RowItem = Just item
operandTy captured _ RowCapture = captured
operandTy _ _ (RowConstant n) = Just n.ty

withArg : Maybe a -> List a -> List a
withArg Nothing xs = xs
withArg (Just x) xs = x :: xs

rowArgs : List a -> Maybe (Maybe a, a)
rowArgs [x] = Just (Nothing,x)
rowArgs [e,x] = Just (Just e,x)
rowArgs _ = Nothing

scanArgs : Maybe a -> a -> Maybe a -> a -> List a
scanArgs env lo fixed xs = withArg env (lo :: withArg fixed [xs])

record Cursor a where
  constructor Walking
  captured : Maybe a
  lo : a
  fixed : Maybe a
  spine : a

cursor : Bool -> List a -> Maybe (Cursor a)
cursor False [i,xs] = Just (Walking Nothing i Nothing xs)
cursor False [i,lim,xs] = Just (Walking Nothing i (Just lim) xs)
cursor True [e,i,xs] = Just (Walking (Just e) i Nothing xs)
cursor True [e,i,lim,xs] = Just (Walking (Just e) i (Just lim) xs)
cursor _ _ = Nothing

-- Tail transfer and direct return are the two ways to forward a
-- scalar result. On a list, the same capture accompanies both the
-- worker on the head and the recursive call on exactly the tail.
data Flow : FnGraph -> Transport -> String -> List RowOperand -> Type where
  Tail : (0 entry : block f f.root = Just baseR) ->
         (0 inputs : baseR.params = [homeSlot,env,x]) -> (0 empty : baseR.stmts = []) ->
         (0 invoke : binding f baseR.term = Just ([env,x], InstTailCall worker)) ->
         Flow f Addressed worker [RowCapture,RowItem]
  Direct : (0 entry : block f f.root = Just baseR) ->
           (0 inputs : baseR.params = [homeSlot,env,x]) -> (0 steps : baseR.stmts = [y]) ->
           (0 invoke : binding f y = Just ([env,x], InstCall worker)) ->
           (0 finish : binding f baseR.term = Just ([y], InstReturn)) ->
           Flow f Addressed worker [RowCapture,RowItem]
  Each : (0 entry : block f f.root = Just baseR) ->
         (0 inputs : baseR.params = withArg captureId [xs]) -> (0 test : baseR.stmts = [tag]) ->
         (0 subject : binding f tag = Just ([xs], InstTag)) ->
         (0 split : binding f baseR.term = Just ([tag], InstSwitch arms def)) ->
         (0 empty : block f (US.dispatch 0 arms def) = Just nil) -> (0 stop : nil.stmts = []) ->
         (0 nilRet : binding f nil.term = Just ([z], InstReturn)) ->
         (0 atom : binding f z = Just ([], InstConst (CAtom outId 0))) ->
         (0 cell : block f (US.dispatch 1 arms def) = Just stepR) ->
         (0 steps : stepR.stmts = [hd,tl,y,ys,pair]) ->
         (0 first : binding f hd = Just ([xs], InstField aId 1 0)) ->
         (0 rest : binding f tl = Just ([xs], InstField bId 1 1)) ->
         (0 invoke : binding f y = Just (arguments, InstCall worker)) ->
         (0 applied : traverse (operand f captureId hd) arguments = Just actuals) ->
         (0 recur : binding f ys = Just (withArg captureId [tl], InstCall recurName)) ->
         (0 build : binding f pair = Just ([y,ys], InstCon consId 1 FreshCell)) ->
         (0 finish : binding f stepR.term = Just ([pair], InstReturn)) ->
         (0 types : [aId,bId,outId,consId] = [srcId,srcId,dst,dst]) ->
         (0 self : recurName = f.fnName) ->
         Flow f (OrderedLists srcId dst) worker actuals
  Search : {0 next : UOpId} -> (0 entry : block f f.root = Just baseR) ->
           (0 inputs : baseR.params = scanArgs captureId startId fixedId xs) ->
           (0 test : baseR.stmts = [tag]) ->
           (0 subject : binding f tag = Just ([xs], InstTag)) ->
           (0 split : binding f baseR.term = Just ([tag], InstSwitch arms def)) ->
           (0 empty : block f (US.dispatch 0 arms def) = Just nil) -> (0 stop : nil.stmts = []) ->
           (0 nilRet : binding f nil.term = Just ([fromMaybe startId fixedId], InstReturn)) ->
           (0 cell : block f (US.dispatch 1 arms def) = Just stepR) ->
           (0 steps : stepR.stmts = [hd,tl,y]) ->
           (0 first : binding f hd = Just ([xs], InstField aId 1 0)) ->
           (0 rest : binding f tl = Just ([xs], InstField bId 1 1)) ->
           (0 invoke : predicateAt f y = Just (TBool,arguments,InstCall worker)) ->
           (0 applied : traverse (operand f captureId hd) arguments = Just actuals) ->
           (0 branch : binding f stepR.term = Just ([y], InstSwitch choices fallback)) ->
           (0 bit : BitRoute choices fallback) ->
           (0 short : block f (US.dispatch 0 choices fallback) = Just rejected) -> (0 idle : rejected.stmts = []) ->
           (0 reject : binding f rejected.term = Just ([startId], InstReturn)) ->
           (0 longer : block f (US.dispatch 1 choices fallback) = Just accepted) -> (0 tick : accepted.stmts = [next]) ->
           (0 one : binding f unitId = Just ([], InstConst (CBig 1))) ->
           (0 succ : binding f next = Just ([fromId,unitId], InstExtCall (BuiltinCall SymBigAdd))) ->
           (0 recur : binding f accepted.term = Just (scanArgs captureId next fixedId tl, InstTailCall recurName)) ->
           (0 slots : [aId,bId,fromId] = [srcId,srcId,startId]) ->
           (0 self : recurName = f.fnName) ->
           Flow f (Ordinals srcId (exhaustion fixedId)) worker actuals

record Shape (0 f : FnGraph) where
  constructor Ordered
  worker : String
  closure : Maybe Ty
  transport : Transport
  source, result : Ty
  operands : List RowOperand
  0 flow : Flow f transport worker operands

-- A closed equation covers all definitions and executable regions. An
-- unused extra computation is still work under eager evaluation.
closedBody : FnGraph -> List RegionId -> List UOpId -> Bool
closedBody f blocks code =
  all (\r => elem r.rgnId blocks && null r.decls) f.regions &&
  all (\n => elem n.nodeId code) f.nodes

-- Linked verification supplies unique identities, operand types,
-- callee signatures and dominance. Here every statement, use, branch and
-- returned constructor must match the map equation, including order.
listShape : UIRModule -> (f : FnGraph) -> Maybe (Shape f)
listShape m f = do
  _ <- guard (mapCandidate f)
  let Saw (Just root) entry = observe (block f f.root) | _ => Nothing
  (capture, sp) <- rowArgs root.args
  let TSum i = sp.argTy | _ => Nothing
  let env = map argId capture
      xs = sp.argId
  let Admit inputs = sameSlots root.params (withArg env [xs]) | Decline => Nothing
  let TSum o = f.retTy | _ => Nothing
  it <- listItem m i
  ot <- listItem m o
  _ <- guard (candidate it ot)
  let Saw [tag] test = observe root.stmts | _ => Nothing
  Read InstTag subject <- node f tag [xs] | _ => Nothing
  Read (InstSwitch arms def) split <- node f root.term [tag] | _ => Nothing
  let Saw (Just nil) empty = observe (block f (US.dispatch 0 arms def)) | _ => Nothing
  let Saw [] stop = observe nil.stmts | _ => Nothing
  let Saw (Just ([z], InstReturn)) nilRet = observe (binding f nil.term) | _ => Nothing
  Read (InstConst (CAtom out Z)) atom <- node f z [] | _ => Nothing
  let Saw (Just cons) cell = observe (block f (US.dispatch 1 arms def)) | _ => Nothing
  let Saw [hd,tl,y,ys,pair] steps = observe cons.stmts | _ => Nothing
  Read (InstField a 1 0) first <- node f hd [xs] | _ => Nothing
  Read (InstField b 1 1) rest <- node f tl [xs] | _ => Nothing
  let Saw (Just (actual, InstCall worker)) invoke = observe (binding f y) | _ => Nothing
  let Saw (Just route) applied = observe (traverse (operand f env hd) actual) | _ => Nothing
  Read (InstCall recur) again <- node f ys (withArg env [tl]) | _ => Nothing
  Read (InstCon target 1 FreshCell) build <- node f pair [y,ys] | _ => Nothing
  Read InstReturn finish <- node f cons.term [pair] | _ => Nothing
  let Admit types = sameSlots [a,b,out,target] [i,i,o,o] | Decline => Nothing
  let Yes self = decEq recur f.fnName | No _ => Nothing
  _ <- guard (arm nil && arm cons && worker /= f.fnName)
  _ <- guard (closedBody f [f.root, nil.rgnId, cons.rgnId]
                (actual ++ [tag, root.term, z, nil.term, hd, tl, y, ys, pair, cons.term]))
  pure (Ordered worker (map argTy capture) (OrderedLists i o) it ot route
          (Each entry inputs test subject split empty stop nilRet atom cell steps
                first rest invoke applied again build finish types self))
  where
    candidate : Ty -> Ty -> Bool
    candidate (TSum s) (TSum r) = case (Data.List.lookup s m.sums, Data.List.lookup r m.sums) of
      (Just [_], Just [fields@(_ :: _)]) => all (== TBig) fields
      _ => False
    candidate a b = scalar a && scalar b

    arm : RegionNode -> Bool
    arm r = r.kind == RgnSwitchArm && r.parent == Just f.root && null r.args

-- The nil exit returns the final cursor or a fixed supplied value.
-- Only a successful predicate advances the cursor, exactly one cons.
ordinalShape : UIRModule -> (f : FnGraph) -> Maybe (Shape f)
ordinalShape m f = do
  _ <- guard (searchCandidate f)
  let Saw (Just root) entry = observe (block f f.root) | _ => Nothing
  let Saw [tag] test = observe root.stmts | _ => Nothing
  Read (InstSwitch arms def) split <- node f root.term [tag] | _ => Nothing
  let Saw (Just nil) empty = observe (block f (US.dispatch 0 arms def)) | _ => Nothing
  let Saw [] stop = observe nil.stmts | _ => Nothing
  let Saw (Just cons) cell = observe (block f (US.dispatch 1 arms def)) | _ => Nothing
  let Saw [hd,tl,y] steps = observe cons.stmts | _ => Nothing
  let Saw (Just (TBool,actual,InstCall worker)) invoke = observe (predicateAt f y) | _ => Nothing
  Read (InstSwitch choices fallback) branch <- node f cons.term [y] | _ => Nothing
  let Saw (Just rejected) short = observe (block f (US.dispatch 0 choices fallback)) | _ => Nothing
  let Saw [] idle = observe rejected.stmts | _ => Nothing
  Just ([start], InstReturn) <- pure (binding f rejected.term) | _ => Nothing
  firstArg :: _ <- pure root.params | _ => Nothing
  walk <- cursor (firstArg /= start) root.args
  let TSum i = walk.spine.argTy | _ => Nothing
  item <- listItem m i
  let env = map argId walk.captured
      lo = walk.lo.argId
      fixed = map argId walk.fixed
      xs = walk.spine.argId
      types = map argTy walk.captured
  _ <- guard (walk.lo.argTy == TBig && maybe True (\arg => arg.argTy == TBig) walk.fixed)
  let Admit inputs = sameSlots root.params (scanArgs env lo fixed xs) | Decline => Nothing
  let Saw (Just route) applied = observe (traverse (operand f env hd) actual) | _ => Nothing
  Read InstTag subject <- node f tag [xs] | _ => Nothing
  Read InstReturn nilRet <- node f nil.term [fromMaybe lo fixed] | _ => Nothing
  Read (InstField a 1 0) first <- node f hd [xs] | _ => Nothing
  Read (InstField b 1 1) rest <- node f tl [xs] | _ => Nothing
  Read InstReturn reject <- node f rejected.term [lo] | _ => Nothing
  let Saw (Just accepted) longer = observe (block f (US.dispatch 1 choices fallback)) | _ => Nothing
  let Saw [next] tick = observe accepted.stmts | _ => Nothing
  let Saw (Just ([fromId,unitId], InstExtCall (BuiltinCall SymBigAdd))) succ =
        observe (binding f next) | _ => Nothing
  let Admit slots = sameSlots [a,b,fromId] [i,i,lo] | Decline => Nothing
  Read (InstConst (CBig 1)) one <- node f unitId [] | _ => Nothing
  Read (InstTailCall recur) again <- node f accepted.term (scanArgs env next fixed tl) | _ => Nothing
  let Yes self = decEq recur f.fnName | No _ => Nothing
  _ <- guard (arm f.root nil && arm f.root cons && arm cons.rgnId rejected && arm cons.rgnId accepted &&
              worker /= f.fnName)
  _ <- guard (closedBody f [f.root,nil.rgnId,cons.rgnId,accepted.rgnId,rejected.rgnId]
          (actual ++ [tag,root.term,nil.term,hd,tl,y,cons.term,rejected.term,unitId,next,accepted.term]))
  pure (Ordered worker types (Ordinals i (exhaustion fixed)) item TBool route
        (Search entry inputs test subject split empty stop nilRet cell steps first rest
                invoke applied branch (bitRoute choices fallback) short idle reject longer tick one succ again slots self))
  where
    arm : RegionId -> RegionNode -> Bool
    arm parent r = r.kind == RgnSwitchArm && r.parent == Just parent && null r.args

-- A home selects placement. It is never an actual of the worker.
addressedShape : (f : FnGraph) -> Maybe (Shape f)
addressedShape f = do
  let [(TInt W32 Unsigned, _), (TSum cid, _), (TInt W64 Unsigned, _)] = f.params | _ => Nothing
  let Saw (Just root) entry = observe (block f f.root) | _ => Nothing
  let Saw [home,env,x] inputs = observe root.params | _ => Nothing
  let word = TInt W64 Unsigned
  _ <- guard (f.retTy == word)
  case observe root.stmts of
    Saw [] empty => do
      Read (InstTailCall name) invoke <- node f root.term [env,x] | _ => Nothing
      _ <- guard (name /= f.fnName && closedBody f [f.root] [root.term])
      pure (Ordered name (Just (TSum cid)) Addressed word word [RowCapture,RowItem] (Tail entry inputs empty invoke))
    Saw [y] steps => do
      Read (InstCall name) invoke <- node f y [env,x] | _ => Nothing
      Read InstReturn finish <- node f root.term [y] | _ => Nothing
      _ <- guard (name /= f.fnName && closedBody f [f.root] [y,root.term])
      pure (Ordered name (Just (TSum cid)) Addressed word word [RowCapture,RowItem] (Direct entry inputs steps invoke finish))
    _ => Nothing

recognize : UIRModule -> (f : FnGraph) -> Maybe (Shape f)
recognize m f =
  if isAtRoot f.fnName then addressedShape f
  else case f.retTy of
    TSum _ => listShape m f
    TBig => ordinalShape m f
    _ => Nothing

-- Only an immediate, single-use closure crosses this edge. Splitting
-- the edge gives it a fresh one-arm sum without changing any other
-- consumer of the original family. The lifted body is shared.
export
record FamilySplits (0 s : Type) where
  constructor Splits
  firstFn, firstSum : Nat
  families : SM.SortedMap Nat ResolvedFamily
  templates : StrMap FnGraph
  extra : STVec s FnGraph
  sums : STVec s (Nat, List (List Ty))

-- Case elaboration can make one loop into mutual recursion. Rejoin the
-- terminal switch on the predicate result at its existing tail site.
-- The step may still contain dictionary calls. Only the later proof of
-- the complete traversal can authorize replacing that computation.
exitSite : FnGraph -> Maybe (String, UOpNode)
exitSite f = case mapMaybe other f.nodes of
  [edge] => Just edge
  _ => Nothing
  where
    other : UOpNode -> Maybe (String, UOpNode)
    other n = case n.instr of
      InstTailCall dest => if dest /= f.fnName then Just (dest,n) else Nothing
      _ => Nothing

exposeExit : StrMap FnGraph -> FnGraph -> ST s FnGraph
exposeExit exits f = do
  True <- pure (searchCandidate f) | False => pure f
  let Just (name, site) = exitSite f | Nothing => pure f
  let Just g = smLookup name exits | Nothing => pure f
  let Just root = block g g.root | Nothing => pure f
  let Just ([key], InstSwitch arms def) = binding g root.term | _ => pure f
  let Just actual = Data.List.lookup key (zip root.params site.src) | _ => pure f
  let Just (TBool, _, InstCall _) = predicateAt f actual | _ => pure f
  let Just stop = block g (US.dispatch 0 arms def) | _ => pure f
  let Just step = block g (US.dispatch 1 arms def) | _ => pure f
  let Just ([_], InstReturn) = binding g stop.term | _ => pure f
  let Just (_, InstTailCall recur) = binding g step.term | _ => pure f
  True <- pure (f.retTy == g.retTy && null root.stmts && null root.decls &&
                all movable root.args && recur == f.fnName && null stop.stmts &&
                arm g.root stop && arm g.root step && length g.regions == 3) | False => pure f
  ix <- indexBody f
  Just edit <- spliceAt ix g site g.root Nothing | Nothing => pure f
  publish ix edit
  readBody ix f
  where
    arm : RegionId -> RegionNode -> Bool
    arm parent r = r.kind == RgnSwitchArm && r.parent == Just parent && null r.args && null r.decls

    movable : BlockArg -> Bool
    movable a = a.argMode == Owned && not (isStrictlyLinearTy a.argTy)

export
newSplits : UIRModule -> List ResolvedFamily -> ST s (Maybe (FamilySplits s))
newSplits m fs =
  let roots = filter placementCandidate m.fns
  in ifST (isNil roots) (pure Nothing) $ do
    let families = foldl (\acc, fam => case fam.sites of
          _ :: _ :: _ => SM.insert fam.sumId fam acc
          _ => acc) SM.empty fs
    extra <- newSTVec 2
    sums <- newSTVec 1
    let wanted = foldl (\acc, (nm, _) => smInsert nm () acc) smEmpty (mapMaybe exitSite roots)
        exits = foldl (\acc, g => if isJust (smLookup g.fnName wanted)
                    then smInsert g.fnName g acc else acc) smEmpty m.fns
    bodies <- mapListST (exposeExit exits) roots
    let start = foldl (\n, p => max n (S (fst p))) 0 m.sums
        templates = foldl (\acc, f => smInsert f.fnName f acc) smEmpty bodies
    pure (Just (Splits (length m.fns) start families templates extra sums))

export
finishSplits : Maybe (FamilySplits s) -> UIRModule -> ST s (UIRModule, Nat)
finishSplits Nothing m = pure (m, 0)
finishSplits (Just p) m = do
  sums <- toListSTVec p.sums
  extra <- toListSTVec p.extra
  pure (if null extra then m else { sums $= (++ sums), fns $= (++ extra) } m, length sums)

specialized : (f : FnGraph) -> Shape f -> Nat -> Nat -> String -> FnGraph
specialized f shape sid i worker =
  { fnName := rootFor shape.transport i
  , regions $= map (\r => { args $= map (\a => { argTy $= change } a) } r)
  , nodes $= map copy } f
  where
    change : Ty -> Ty
    change t = if Just t == shape.closure then TSum sid else t

    copy : UOpNode -> UOpNode
    copy n = case n.instr of
      InstCall name =>
        if name == f.fnName then rewriteApplyToCall (rootFor shape.transport i) n
        else rewriteApplyToCall worker n
      InstTailCall name =>
        let dest = if name == f.fnName then rootFor shape.transport i else worker
        in (mkTermNode n.nodeId n.home n.src (InstTailCall dest)).node
      _ => withNodeTyAndSrc (change n.ty) n (sameSrc n.src)

-- Only a captured environment can be retagged. No other operand or
-- result of the traversal may be a value of the original family.
separate : Transport -> Nat -> Bool
separate (Ordinals i _) c = i /= c
separate (OrderedLists i o) c = i /= c && o /= c
separate Addressed _ = True

-- Only candidate captures need a definition and an occurrence count.
-- A sparse source id never determines an allocation extent.
Captures : Type
Captures = SM.SortedMap UOpId (Maybe UOpNode, Nat)

tally : Captures -> UOpNode -> Captures
tally rows n =
  let defs = case SM.lookup n.nodeId rows of
        Nothing => rows
        Just (_, count) => SM.insert n.nodeId (Just n, count) rows
  in foldl (\acc, u => case SM.lookup u acc of
        Nothing => acc
        Just (def, count) => SM.insert u (def, S count) acc) defs n.src

export
splitCalls : Maybe (FamilySplits s) -> UIRModule -> FnGraph -> ST s FnGraph
splitCalls Nothing _ f = pure f
splitCalls (Just p) m original =
 let f = fromMaybe original (smLookup original.fnName p.templates) in
 case mapMaybe candidate f.nodes of
  [] => pure f
  sites => do
    let wanted = foldl (\acc, (_, _, u) => SM.insert u (Nothing,Z) acc) SM.empty sites
        refs = foldl tally wanted f.nodes
    edits <- foldListST (split refs) SM.empty sites
    pure (withGraphNodes (map (\n => fromMaybe n (SM.lookup n.nodeId edits)) f.nodes) f)
  where
    candidate : UOpNode -> Maybe (UOpNode, String, UOpId)
    candidate n = do
      name <- directCallee n
      _ <- smLookup name p.templates
      x :: y :: _ <- pure n.src | _ => Nothing
      pure (n, name, if isAtRoot name then y else x)

    split : Captures -> SM.SortedMap UOpId UOpNode -> (UOpNode, String, UOpId) ->
            ST s (SM.SortedMap UOpId UOpNode)
    split refs edits (call, callee, arg) = do
      let Just (Just env, 1) = SM.lookup arg refs | _ => pure edits
      let Just (old, k) = case env.instr of
            InstCon c k FreshCell => Just (c, k)
            InstConst (CAtom c k) => Just (c, k)
            _ => Nothing
          | Nothing => pure edits
      let Just fam = SM.lookup old p.families | _ => pure edits
      let Just template = smLookup callee p.templates | _ => pure edits
      let Just shape = recognize m template | _ => pure edits
      let [RowCapture, RowItem] = shape.operands | _ => pure edits
      let lam :: _ = drop k fam.sites | _ => pure edits
      let captures = map fst lam.capParams
      let True = shape.closure == Just (TSum old) && shape.worker == fam.dispatchName &&
                 separate shape.transport old && shape.source /= TSum old && shape.result /= TSum old &&
                 lam.ctorId == k && all (captureType shape.transport) captures
          | False => pure edits
      sid <- map (p.firstSum +) (lenSTVec p.sums)
      i <- map (p.firstFn +) (lenSTVec p.extra)
      let worker = "__idris_apply_map_" ++ show i
      kernel <- buildDispatcherST
        ({ sumId := sid, dispatchName := worker, sites := [{ctorId := 0} lam] } fam)
      _ <- pushSTVec p.sums (sid, [captures])
      _ <- pushSTVec p.extra (specialized template shape sid i worker)
      _ <- pushSTVec p.extra kernel
      let ctor = retargetLambdaToClosureCtor sid 0 (null captures) env
          target = retargetCall call (rootFor shape.transport i) call.src
      pure (SM.insert arg ctor (SM.insert call.nodeId target edits))

-- A single forward traversal binds the ordinal to the actual function.
-- Only the ordinal and graph survive erasure.
record Slot (0 fs : List FnGraph) where
  constructor Located
  index : Nat
  graph : FnGraph
  0 rest : List FnGraph
  0 here : SuffixAt fs index (graph :: rest)

-- A multi-constructor family can become a candidate only after splitting.
-- Capture the exact argument and result flow after all graph rewrites.
operation : UIRModule -> (f : FnGraph) -> Maybe (Shape f)
operation m f = do
  shape <- recognize m f
  _ <- guard (frozen m shape.transport shape.closure)
  pure shape

export
record MapSite (0 input : UIRModule) where
  constructor Site
  name : String
  0 source : Slot input.fns
  shape : Shape source.graph
  0 named : name = source.graph.fnName
  0 equation : operation input source.graph = Just shape

export
mapSites : (m : UIRModule) -> List (MapSite m)
mapSites m = walk m.fns Start
  where
    walk : {0 i : Nat} -> (fs : List FnGraph) ->
           (0 at : SuffixAt m.fns i fs) -> List (MapSite m)
    walk [] _ = []
    walk (f :: fs) at with (operation m f) proof eq
      _ | Nothing = walk fs (Next at)
      _ | Just shape = Site f.fnName (Located i f fs at) shape Refl eq :: walk fs (Next at)

-- The worker must be a closed leaf after rewriting. Admit a positive
-- set of register operations. In particular, division, checked casts,
-- heap writes, calls, loops and aborting instructions cannot enter it.
registerOp : AluOp -> Bool
registerOp op = case op of
  AluAdd => True; AluSub => True; AluMul => True; AluNeg => True
  AluMin => True; AluMax => True
  AluAnd => True; AluOr => True; AluXor => True; AluBitNot => True
  AluShrU => True; AluShlU => True
  AluNot => True; AluEq => True; AluNe => True
  AluSLt => True; AluSLe => True; AluULt => True; AluULe => True
  AluFAdd => True; AluFSub => True; AluFMul => True; AluFNeg => True
  AluFEq => True; AluFNe => True; AluFLt => True; AluFLe => True
  _ => False

-- The only control edges in a register worker are switches to direct
-- lexical children. No call or backedge can inhabit the closed set.
data LocalStep : Instruction -> Type where
  Literal : LocalStep (InstConst k)
  Compute : (0 allowed : registerOp op = True) -> LocalStep (InstAlu op)
  Field : LocalStep (InstField ownerId 0 i)
  Tag : LocalStep InstTag
  Select : LocalStep InstWhere
  Child : LocalStep (InstSwitch arms d)
  Done : LocalStep InstReturn

arithmetic : (k : AluOp) -> Admission (LocalStep (InstAlu k))
arithmetic k with (registerOp k) proof allowed
  _ | False = Decline
  _ | True = Admit (Compute allowed)

leaf : Maybe Ty -> Ty -> (ins : Instruction) -> Admission (LocalStep ins)
leaf cid ty ins = case ins of
  InstConst _ => if scalar ty then Admit Literal else Decline
  InstAlu op => if scalar ty then arithmetic op else Decline
  InstField c 0 _ => if Just (TSum c) == cid && scalar ty then Admit Field else Decline
  InstTag => Admit Tag
  InstWhere => if scalar ty then Admit Select else Decline
  InstSwitch _ _ => Admit Child
  InstReturn => Admit Done
  _ => Decline

registers : Maybe Ty -> (g : FnGraph) -> Admission (All (\n => LocalStep n.instr) g.nodes)
registers env g =
  if all (\r => null r.decls && (r.rgnId == g.root || null r.args)) g.regions
     then each (\n => leaf env n.ty n.instr) g.nodes
     else Decline

matches : UIRModule -> Shape bodyGraph -> FnGraph -> Bool
matches m shape worker =
  Just (map fst worker.params) == traverse (operandTy shape.closure shape.source) shape.operands &&
  worker.retTy == shape.result && frozen m shape.transport shape.closure

-- Publication ends a borrow. A tail transfer would instead force the
-- callee to release an owned capture. Keep the parent until its leaf
-- returns. Its register-only kernel cannot call or jump back into the program.
export
retainAddressed : UIRModule -> StrMap (FnGraph, Nat) -> FnGraph -> Maybe FnGraph
retainAddressed m defs f = do
  let True = isAtRoot f.fnName | False => Nothing
  shape <- addressedShape f
  (worker, _) <- smLookup shape.worker defs
  let True = matches m shape worker | False => Nothing
  let Admit _ = registers shape.closure worker | Decline => Nothing
  let [root] = f.regions | _ => Nothing
  transfer <- find (\n => n.nodeId == root.term) f.nodes
  case transfer.instr of
    InstReturn => Just f
    InstTailCall name =>
      let y = definitionCapacity f
          invoke = (mkStmtNode y f.retTy f.root transfer.src (InstCall name) {result = Refl}).node
          done = (mkTermNode transfer.nodeId f.root [y] InstReturn).node
          body = map (\n => if n.nodeId == root.term then done else n) f.nodes
      in Just ({ nodes := body ++ [invoke], regions := [{ stmts := [y] } root] } f)
    _ => Nothing

public export
record Spine where
  constructor ConsLayout
  sid : Nat
  cell : CtorLayout
  item, link : FieldSlot

public export
data ScanPlacement = WalkHere | SplitRows

public export
data Invocation = OnList Spine Spine (Maybe OwnershipMode) OwnershipMode Production
                | OnOrdinal ScanPlacement Spine (Maybe OwnershipMode) OwnershipMode (Maybe OwnershipMode) OwnershipMode
                | OnHome OwnershipMode

public export
record WorkerABI where
  constructor ClosedWorker
  mapId, workerId : Nat
  invocation : Invocation
  captures, inputTy, outputTy : Ty
  operands : List RowOperand
  0 represented : mapId = cast {to=Nat} (cast {to=Bits32} mapId)

-- The cursor compares against Nil by address, including across emission
-- units. The null niche gives every emitted copy the same value.
spine : UIRModule -> LayoutTable -> Nat -> Ty -> Maybe Spine
spine m layouts sid ty = do
  _ <- guard (listItem m sid == Just ty)
  info <- findSum sid layouts
  let SLPtrNiche 1 1 = info.repr | _ => Nothing
  cell <- findCtor 1 info
  item <- findLogicalField 0 cell
  link <- findLogicalField 1 cell
  _ <- guard (item.ty == ty && link.ty == TSum sid && link.byteSize == 8)
  pure (ConsLayout sid cell item link)

share : LayoutTable -> (Ty, OwnershipMode) -> Bool
share layouts (ty, mode) = mode == Borrow || not (requiresCredit layouts ty)

Positions : Slot fs -> Slot fs -> WorkerABI -> Type
Positions a b abi = (abi.mapId = a.index, abi.workerId = b.index)

endArgument : Exhaustion -> Maybe (Ty, OwnershipMode) -> Maybe (Maybe OwnershipMode)
endArgument FinalIndex Nothing = Just Nothing
endArgument SuppliedEnd (Just (TBig, mode)) = Just (Just mode)
endArgument _ _ = Nothing

-- A worker never consumes the parent's capture or any managed input
-- element. The invocation carries the actual post-lowering cleanup modes.
abiFor : LayoutTable -> (m : UIRModule) -> MapSite input ->
         (wrapper, kernel : Slot m.fns) -> Production -> ScanPlacement ->
         Maybe (Subset WorkerABI (Positions wrapper kernel))
abiFor layouts m site wrapper kernel produce place = do
  let f = wrapper.graph
  let g = kernel.graph
  let s = site.shape
  let Saw True fits = observe (wrapper.index == cast {to=Nat} (cast {to=Bits32} wrapper.index)) | _ => Nothing
  _ <- guard (matches m s g && all (share layouts) g.params)
  _ <- guard (case produce of
                ByValue => True
                IntoCell {} => case s.operands of
                  [RowItem] => True
                  [RowCapture,RowItem] => True
                  _ => False)
  plan <- case (s.transport, f.params, produce) of
    (OrderedLists i o, args, _) => do
      (env, (TSum xs, mode)) <- rowArgs args | _ => Nothing
      _ <- guard (map fst env == s.closure && xs == i && f.retTy == TSum o)
      src <- spine m layouts i s.source
      dst <- spine m layouts o s.result
      pure (OnList src dst (map snd env) mode produce)
    (Ordinals i end, args, ByValue) => do
      walk <- cursor (isJust s.closure) args
      finish <- endArgument end walk.fixed
      _ <- guard (map fst walk.captured == s.closure && fst walk.lo == TBig &&
                  fst walk.spine == TSum i &&
                  f.retTy == TBig && s.result == TBool)
      let types = UOp.Pass.Rewrite.moduleTypeEnv m
      _ <- guard (maybe True (isSendTy types) s.closure && isSendTy types s.source)
      src <- spine m layouts i s.source
      _ <- guard (src.item.byteSize > 0)
      pure (OnOrdinal place src (map snd walk.captured) (snd walk.lo) finish (snd walk.spine))
    (Addressed, [(TInt W32 Unsigned, _), (TSum c, env), (x, _)], ByValue) => do
      _ <- guard (Just (TSum c) == s.closure && x == s.source && f.retTy == s.result)
      pure (OnHome env)
    _ => Nothing
  pure (Element (ClosedWorker wrapper.index kernel.index plan (fromMaybe TUnit s.closure)
          s.source s.result s.operands (equalNatSound wrapper.index _ fits)) (Refl, Refl))

-- An erased decision may cross a helper boundary as an immediate
-- enumeration. Its tag is interpreted only by the original projection.
-- The scan entry itself must still produce a machine Bool.
immediate : LayoutTable -> Ty -> Bool
immediate layouts (TSum s) = case findSum s layouts of
  Just info => case info.repr of
    SLPureEnum _ => True
    _ => False
  Nothing => False
immediate _ t = scalar t

-- The closed call tree is checked on the final emitted bodies. A
-- managed input stays borrowed across every edge. Only a scalar can
-- come back. A shared continuation may forward immediate decisions.
-- Its jumps and switch arms must form a DAG, independently of the
-- call graph. No edge can carry a loan as a join argument.
observes : UIRModule -> LayoutTable -> FnGraph -> Bool
observes m layouts g =
  not (isAtRoot g.fnName || isGpuKernelFn g) &&
  immediate layouts g.retTy && all (\p => readable (fst p) && share layouts p) g.params &&
  all localBlock g.regions && all inspect g.nodes && guardedReads m g &&
  (all (null . (.decls)) g.regions || acyclicTransfers g)
  where
    localBlock : RegionNode -> Bool
    localBlock r = case r.kind of
      RgnFnBody => r.rgnId == g.root
      RgnSwitchArm => null r.args
      RgnJoin => all (immediate layouts . (.argTy)) r.args
      _ => False

    inspect : UOpNode -> Bool
    inspect n = case n.instr of
      InstConst _ => readable n.ty
      InstAlu op => scalar n.ty && registerOp op
      InstField _ _ _ => readable n.ty
      InstTag => True
      InstWhere => immediate layouts n.ty
      InstSwitch _ _ => True
      InstJump _ => True
      InstReturn => True
      InstCall _ => True
      InstTailCall _ => True
      InstExtCall (BuiltinCall SymBigCmp) => True
      InstExtCall (BuiltinCall SymStrLength) => True
      InstExtCall (BuiltinCall SymStrBytesLength) => True
      _ => False

calls : FnGraph -> List String
calls g = mapMaybe directCallee g.nodes

-- Evidence follows each occurrence, even if the callee was visited
-- previously. A visiting entry never carries a proof of completion.
data Reads : (0 m : UIRModule) -> (0 layouts : LayoutTable) -> (0 names : List String) -> Type where
  EndReads : Reads m layouts []
  Visit : {0 m : UIRModule} -> {0 name : String} -> {0 rest : List String} -> (0 slot : Slot m.fns) ->
          (0 named : name = slot.graph.fnName) ->
          (0 legal : observes m layouts slot.graph = True) ->
          (0 children : Reads m layouts (calls slot.graph)) ->
          (0 siblings : Reads m layouts rest) -> Reads m layouts (name :: rest)

0 appendRead : {0 name : String} -> {0 rest : List String} ->
               Reads m layouts [name] -> Reads m layouts rest -> Reads m layouts (name :: rest)
appendRead (Visit slot eq body children _) rest = Visit slot eq body children rest

-- Indexing a bare spine already walks the whole input. Keep bounded
-- projections on the cursor. A limb comparison can itself traverse
-- another input, including below a shared helper.
through : ScanPlacement -> ScanPlacement -> ScanPlacement
through WalkHere p = p
through SplitRows _ = SplitRows

onRows : FnGraph -> ScanPlacement -> ScanPlacement
onRows f p = if any traverses f.nodes then SplitRows else p
  where
    traverses : UOpNode -> Bool
    traverses n = case n.instr of
      InstExtCall (BuiltinCall SymBigCmp) => True
      _ => False

data VisitState : (0 m : UIRModule) -> (0 layouts : LayoutTable) -> Type where
  Visiting : VisitState m layouts
  Visited : (name : String) -> ScanPlacement -> (0 proofOf : Reads m layouts [name]) -> VisitState m layouts

record CheckedCalls (0 m : UIRModule) (0 layouts : LayoutTable) (0 names : List String) where
  constructor Traversed
  seen : StrMap (VisitState m layouts)
  place : ScanPlacement
  0 checked : Reads m layouts names

childrenOf : ((name : String) -> StrMap (VisitState m layouts) -> Maybe (CheckedCalls m layouts [name])) ->
             (names : List String) -> StrMap (VisitState m layouts) -> Maybe (CheckedCalls m layouts names)
childrenOf visit [] seen = Just (Traversed seen WalkHere EndReads)
childrenOf visit (name :: names) seen = do
  Traversed next p first <- visit name seen
  Traversed done q rest <- childrenOf visit names next
  pure (Traversed done (through p q) (appendRead first rest))

-- A path consumes one distinct table entry on descent. Its depth
-- witness is a suffix of the declaration list, independent of IDs.
visitCall : (m : UIRModule) -> (layouts : LayoutTable) -> StrMap (Slot m.fns) ->
            List FnGraph -> (name : String) -> StrMap (VisitState m layouts) ->
            Maybe (CheckedCalls m layouts [name])
visitCall m layouts defs depth name seen = case smLookup name seen of
  Just Visiting => Nothing
  Just (Visited key p done) => case decEq name key of
    Yes Refl => Just (Traversed seen p done)
    No _ => Nothing
  Nothing => case depth of
    [] => Nothing
    _ :: remaining => do
      slot <- smLookup name defs
      Yes named <- pure (decEq name slot.graph.fnName) | No _ => Nothing
      let Saw True legal = observe (observes m layouts slot.graph) | _ => Nothing
      Traversed next p children <- childrenOf (visitCall m layouts defs remaining)
                                   (calls slot.graph) (smInsert name Visiting seen)
      let 0 done = Visit slot named legal children EndReads
      let plan = onRows slot.graph p
      pure (Traversed (smInsert name (Visited name plan done) next) plan done)

data RegisterRoute : Transport -> Type where
  Address : RegisterRoute Addressed
  Cells : RegisterRoute (OrderedLists i o)

data Kernel : (0 m : UIRModule) -> (0 layouts : LayoutTable) ->
              (0 placement : Transport) -> (0 expected : String) ->
              (0 g : FnGraph) -> (0 a, b : Ty) -> (produce : Production) -> Type where
  Registers : (0 route : RegisterRoute placement) -> (0 legal : scalar a && scalar b = True) ->
              (0 body : All (\n => LocalStep n.instr) g.nodes) ->
              Kernel m layouts placement expected g a b ByValue
  ReadOnly : (0 descent : Scan m layouts x y g produce) ->
             Kernel m layouts (OrderedLists i o) expected g (TSum x) (TSum y) produce
  Predicate : (0 legal : observes m layouts g = True) ->
              (0 callees : Reads m layouts (calls g)) ->
              (0 reply : RetireAs expected g.fnName) -> (0 room : OffsetRoom) ->
              Kernel m layouts (Ordinals i end) expected g a TBool ByValue

admit : (m : UIRModule) -> (layouts : LayoutTable) -> StrMap (Slot m.fns) -> (placement : Transport) ->
        (env : Maybe Ty) -> (g : FnGraph) -> (0 named : expected = g.fnName) ->
        (a, b : Ty) -> Maybe (ScanPlacement, Subset Production (Kernel m layouts placement expected g a b))
admit m layouts defs (Ordinals _ _) env g named a TBool = do
  let Saw True legal = observe (observes m layouts g) | _ => Nothing
  Traversed _ p checked <- childrenOf (visitCall m layouts defs m.fns)
                             (calls g) (smInsert g.fnName Visiting smEmpty)
  pure (onRows g p, Element ByValue (Predicate legal checked (retireAs named) offsetFits))
admit m layouts _ (Ordinals _ _) env g _ a b = Nothing
admit m layouts _ (OrderedLists _ _) env g _ (TSum x) (TSum y) = do
  Element p walk <- scan m layouts x y g
  pure (SplitRows, Element p (ReadOnly walk))
admit m layouts _ placement env g _ a b with (scalar a && scalar b) proof ok
  _ | False = Nothing
  _ | True = case registers env g of
    Decline => Nothing
    Admit steps => case placement of
      Addressed => Just (SplitRows, Element ByValue (Registers Address ok steps))
      OrderedLists _ _ => Just (SplitRows, Element ByValue (Registers Cells ok steps))
      Ordinals _ _ => Nothing

export
data OrderedJob : (0 m : UIRModule) -> (0 layouts : LayoutTable) ->
                  (0 accepts : UIRModule -> Type) -> Type where
  Certified : {0 imports : RustRegistry} -> {0 place : ScanPlacement} ->
              (abi : WorkerABI) -> (0 origin : MapSite input) ->
              (0 route : accepts input) ->
              (0 wrapper, kernel : Slot m.fns) ->
              (0 mapName : origin.name = wrapper.graph.fnName) ->
              (0 workerName : origin.shape.worker = kernel.graph.fnName) ->
              (0 slots : Positions wrapper kernel abi) ->
              (0 exact : abiFor layouts m origin wrapper kernel produce place = Just (Element abi slots)) ->
              (0 verified : LinkedProof PhPostFrames imports m) ->
              (0 work : Kernel m layouts origin.shape.transport origin.shape.worker
                               kernel.graph origin.shape.source origin.shape.result produce) ->
              OrderedJob m layouts accepts

export
workerABI : OrderedJob m layouts accepts -> WorkerABI
workerABI (Certified abi _ _ _ _ _ _ _ _ _ _) = abi

-- The dispatcher can replace only the definition at the selected
-- ordinal. A miss means every certified wrapper has a different slot.
export
data Assigned : (0 m : UIRModule) -> (0 layouts : LayoutTable) ->
                (0 accepts : UIRModule -> Type) -> (0 i : Nat) -> Type where
  Assign : (job : OrderedJob m layouts accepts) -> (0 hit : (workerABI job).mapId = i) ->
           Assigned m layouts accepts i

export
assignedABI : Assigned m layouts accepts i -> WorkerABI
assignedABI (Assign job _) = workerABI job

export
assignedAt : (i : Nat) -> List (OrderedJob m layouts accepts) -> Maybe (Assigned m layouts accepts i)
assignedAt i [] = Nothing
assignedAt i (j :: js) with (decNat (workerABI j).mapId i)
  _ | Yes hit = Just (Assign j hit)
  _ | No _ = assignedAt i js

export
0 unscheduled : (i : Nat) -> (jobs : List (OrderedJob m layouts accepts)) ->
                assignedAt i jobs = Nothing -> Elem j jobs -> Not ((workerABI j).mapId = i)
unscheduled i [] _ _ impossible
unscheduled i (job :: js) miss member with (decNat (workerABI job).mapId i)
  _ | Yes _ = absurd miss
  _ | No neq = case member of
    Here => neq
    There later => unscheduled i js miss later

0 definitionAt : {0 rest : List FnGraph} -> (slot : Slot fs) -> i = slot.index ->
                 SuffixAt fs i (f :: rest) -> f = slot.graph
definitionAt slot Refl at = heads (uniqueSuffix at slot.here)
  where
    heads : {0 xs, ys : List FnGraph} -> x :: xs = y :: ys -> x = y
    heads Refl = Refl

-- Any two definitions read at the emitted ordinals must implement
-- this very producer and its recorded worker in the accepted input.
data Origin : (0 accepts : UIRModule -> Type) -> (0 rootName, calleeName : String) -> Type where
  Routed : (0 site : MapSite input) -> (0 route : accepts input) ->
           Origin accepts site.name site.shape.worker

0 selectedOrigin : {0 m : UIRModule} -> (job : Assigned m layouts accepts i) ->
                   SuffixAt m.fns i (f :: xs) ->
                   SuffixAt m.fns (assignedABI job).workerId (g :: ys) ->
                   Origin accepts f.fnName g.fnName
selectedOrigin (Assign (Certified abi site route a b left right slots _ _ _) hit) here there =
  let wrapper = definitionAt a (trans (sym hit) (fst slots)) here
      worker = definitionAt b (snd slots) there
  in rewrite trans (cong (\x => x.fnName) wrapper) (sym left) in
     rewrite trans (cong (\x => x.fnName) worker) (sym right) in Routed site route

-- The emitter requires the pipeline's sealed route from input to m.
-- Graph ordinals can change while lowering. Bind the actual callee of
-- the selected operation and its parent to their verified final slots.
export
resolveJobs : {0 imports : RustRegistry} -> {0 input : UIRModule} -> {0 accepts : UIRModule -> Type} ->
              (0 route : accepts input) -> List (MapSite input) -> (layouts : LayoutTable) -> (m : UIRModule) ->
              (0 linked : LinkedProof PhPostFrames imports m) -> List (OrderedJob m layouts accepts)
resolveJobs _ [] _ _ _ = []
resolveJobs route sites layouts m linked =
  let wanted = foldl (\acc, s => smInsert s.name () (smInsert s.shape.worker () acc)) smEmpty sites
      readers = any (\s => case s.shape.transport of
                             Ordinals _ _ => True
                             _ => False) sites
      keep : FnGraph -> Bool
      keep = \f => (readers && immediate layouts f.retTy) || isJust (smLookup f.fnName wanted)
  in mapMaybe (resolve (indexWanted keep 0 m.fns Start smEmpty)) sites
  where
    indexWanted : (FnGraph -> Bool) -> (i : Nat) -> (fs : List FnGraph) ->
                  (0 at : SuffixAt m.fns i fs) -> StrMap (Slot m.fns) -> StrMap (Slot m.fns)
    indexWanted names i [] _ out = out
    indexWanted names i (f :: fs) at out =
      indexWanted names (S i) fs (Next at)
        (if names f then smInsert f.fnName (Located i f fs at) out else out)

    certify : StrMap (Slot m.fns) -> (site : MapSite input) -> (a, b : Slot m.fns) ->
              (0 left : site.name = a.graph.fnName) ->
              (0 right : site.shape.worker = b.graph.fnName) -> Maybe (OrderedJob m layouts accepts)
    certify defs site a b left right = do
      (place, Element p work) <- admit m layouts defs site.shape.transport site.shape.closure b.graph right
                          site.shape.source site.shape.result
      let Saw (Just (Element abi slots)) ok = observe (abiFor layouts m site a b p place) | _ => Nothing
      pure (Certified abi site route a b left right slots ok linked work)

    resolve : StrMap (Slot m.fns) -> MapSite input -> Maybe (OrderedJob m layouts accepts)
    resolve index site = do
      a <- smLookup site.name index
      b <- smLookup site.shape.worker index
      let Yes left = decEq site.name a.graph.fnName | No _ => Nothing
      let Yes right = decEq site.shape.worker b.graph.fnName | No _ => Nothing
      certify index site a b left right
