-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Recognize the live scalar invocation on the exact input to memory
||| lowering. Only its verified route can supply a dispatch to emission.
module UOp.Pass.Ordered

import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.Maybe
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
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import public UOp.Pass.Loan
import UOp.Typed
import UOp.Types
import UOp.Wire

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
  Just [[], [ty, TSum rest]] <- pure (lookup sid m.sums) | _ => Nothing
  _ <- guard (rest == sid)
  pure ty

-- A singleton family makes the tag premise of every field read
-- unconditional. No mutable, delayed or counted child can be reached.
frozen : UIRModule -> Nat -> Bool
frozen m cid = case lookup cid m.sums of
  Just [c] => all scalar c
  _ => False

data Transport = OrderedLists Nat Nat | Addressed

rootFor : Transport -> Nat -> String
rootFor Addressed = atRoot
rootFor (OrderedLists _ _) = mapRoot

-- Keep the readback of each matched definition. A proof refers to the
-- original graph, including actual operands in order and with multiplicity.
binding : FnGraph -> UOpId -> Maybe (List UOpId, Instruction)
binding f u = map (\n => (n.src, n.instr)) (find (\n => n.nodeId == u) f.nodes)

data ReadAt : (0 f : FnGraph) -> (0 u : UOpId) -> (0 args : List UOpId) -> Type where
  Read : (op : Instruction) -> (0 exact : binding f u = Just (us,op)) -> ReadAt f u us

node : (f : FnGraph) -> (u : UOpId) -> (args : List UOpId) -> Maybe (ReadAt f u args)
node f u args with (binding f u) proof read
  _ | Nothing = Nothing
  _ | Just (xs,i) = case sameSlots xs args of
    Admit eq => Just (Read i (trans read (cong (\us => Just (us,i)) eq)))
    Decline => Nothing

data Seen : (0 x : a) -> Type where
  Saw : (y : a) -> (0 exact : x = y) -> Seen x

observe : (x : a) -> Seen x
observe x = Saw x Refl

block : FnGraph -> RegionId -> Maybe RegionNode
block f r = find (\a => a.rgnId == r) f.regions

-- Tail transfer and direct return are the two ways to forward a
-- scalar result. On a list, the same capture accompanies both the
-- worker on the head and the recursive call on exactly the tail.
data Flow : FnGraph -> Transport -> String -> Type where
  Tail : (0 entry : block f f.root = Just baseR) ->
         (0 inputs : baseR.params = [homeSlot,env,x]) -> (0 empty : baseR.stmts = []) ->
         (0 invoke : binding f baseR.term = Just ([env,x], InstTailCall i worker)) ->
         Flow f Addressed worker
  Direct : (0 entry : block f f.root = Just baseR) ->
           (0 inputs : baseR.params = [homeSlot,env,x]) -> (0 steps : baseR.stmts = [y]) ->
           (0 invoke : binding f y = Just ([env,x], InstCall i worker)) ->
           (0 finish : binding f baseR.term = Just ([y], InstReturn)) ->
           Flow f Addressed worker
  Each : (0 entry : block f f.root = Just baseR) ->
         (0 inputs : baseR.params = [env,xs]) -> (0 test : baseR.stmts = [tag]) ->
         (0 subject : binding f tag = Just ([xs], InstTag)) ->
         (0 split : binding f baseR.term = Just ([tag], InstSwitch [(1,yes)] no)) ->
         (0 empty : block f no = Just nil) -> (0 stop : nil.stmts = []) ->
         (0 nilRet : binding f nil.term = Just ([z], InstReturn)) ->
         (0 atom : binding f z = Just ([], InstConst (CAtom outId 0))) ->
         (0 cell : block f yes = Just stepR) ->
         (0 steps : stepR.stmts = [hd,tl,y,ys,pair]) ->
         (0 first : binding f hd = Just ([xs], InstField aId 1 0)) ->
         (0 rest : binding f tl = Just ([xs], InstField bId 1 1)) ->
         (0 invoke : binding f y = Just ([env,hd], InstCall i worker)) ->
         (0 recur : binding f ys = Just ([env,tl], InstCall j recurName)) ->
         (0 build : binding f pair = Just ([y,ys], InstCon consId 1 0)) ->
         (0 finish : binding f stepR.term = Just ([pair], InstReturn)) ->
         (0 types : [aId,bId,outId,consId] = [srcId,srcId,dst,dst]) ->
         (0 self : recurName = f.fnName) ->
         Flow f (OrderedLists srcId dst) worker

record Shape (0 f : FnGraph) where
  constructor Ordered
  worker : String
  closure : Nat
  transport : Transport
  source, result : Ty
  0 flow : Flow f transport worker

-- A closed equation covers all definitions and executable regions. An
-- unused extra computation is still work under eager evaluation.
plainBlock : RegionNode -> Bool
plainBlock r = null r.decls && all (\a => a.argFlags == 0) r.args

closedBody : FnGraph -> List RegionId -> List UOpId -> Bool
closedBody f blocks code =
  all (\r => elem r.rgnId blocks && plainBlock r) f.regions &&
  all (\n => n.flags == 0 && elem n.nodeId code) f.nodes

-- Linked verification supplies unique identities, operand types,
-- callee signatures and dominance. Here every statement, use, branch and
-- returned constructor must match the map equation, including order.
listShape : UIRModule -> (f : FnGraph) -> Maybe (Shape f)
listShape m f = do
  _ <- guard (isMapRoot f.fnName)
  let [(TSum cid, _), (TSum i, _)] = f.params | _ => Nothing
  let TSum o = f.retTy | _ => Nothing
  it <- listItem m i
  ot <- listItem m o
  _ <- guard (candidate it ot)
  let Saw (Just root) entry = observe (block f f.root) | _ => Nothing
  let Saw [env,xs] inputs = observe root.params | _ => Nothing
  let Saw [tag] test = observe root.stmts | _ => Nothing
  Read InstTag subject <- node f tag [xs] | _ => Nothing
  Read (InstSwitch [(1, yes)] no) split <- node f root.term [tag] | _ => Nothing
  let Saw (Just nil) empty = observe (block f no) | _ => Nothing
  let Saw [] stop = observe nil.stmts | _ => Nothing
  let Saw (Just ([z], InstReturn)) nilRet = observe (binding f nil.term) | _ => Nothing
  Read (InstConst (CAtom out Z)) atom <- node f z [] | _ => Nothing
  let Saw (Just cons) cell = observe (block f yes) | _ => Nothing
  let Saw [hd,tl,y,ys,pair] steps = observe cons.stmts | _ => Nothing
  Read (InstField a 1 0) first <- node f hd [xs] | _ => Nothing
  Read (InstField b 1 1) rest <- node f tl [xs] | _ => Nothing
  Read (InstCall _ worker) invoke <- node f y [env,hd] | _ => Nothing
  Read (InstCall _ recur) again <- node f ys [env,tl] | _ => Nothing
  Read (InstCon target 1 0) build <- node f pair [y,ys] | _ => Nothing
  Read InstReturn finish <- node f cons.term [pair] | _ => Nothing
  let Admit types = sameSlots [a,b,out,target] [i,i,o,o] | Decline => Nothing
  let Yes self = decEq recur f.fnName | No _ => Nothing
  _ <- guard (arm nil && arm cons && worker /= f.fnName)
  _ <- guard (closedBody f [f.root, no, yes]
                [tag, root.term, z, nil.term, hd, tl, y, ys, pair, cons.term])
  pure (Ordered worker cid (OrderedLists i o) it ot
          (Each entry inputs test subject split empty stop nilRet atom cell steps
                first rest invoke again build finish types self))
  where
    candidate : Ty -> Ty -> Bool
    candidate (TSum s) (TSum r) = case (lookup s m.sums, lookup r m.sums) of
      (Just [_], Just [fields@(_ :: _)]) => all (== TBig) fields
      _ => False
    candidate a b = scalar a && scalar b

    arm : RegionNode -> Bool
    arm r = r.kind == RgnSwitchArm && r.parent == Just f.root && null r.args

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
      Read (InstTailCall _ name) invoke <- node f root.term [env,x] | _ => Nothing
      _ <- guard (name /= f.fnName && closedBody f [f.root] [root.term])
      pure (Ordered name cid Addressed word word (Tail entry inputs empty invoke))
    Saw [y] steps => do
      Read (InstCall _ name) invoke <- node f y [env,x] | _ => Nothing
      Read InstReturn finish <- node f root.term [y] | _ => Nothing
      _ <- guard (name /= f.fnName && closedBody f [f.root] [y,root.term])
      pure (Ordered name cid Addressed word word (Direct entry inputs steps invoke finish))
    _ => Nothing

recognize : UIRModule -> (f : FnGraph) -> Maybe (Shape f)
recognize m f = if isAtRoot f.fnName then addressedShape f else listShape m f

-- Only an immediate, single-use closure crosses this edge. Splitting
-- the edge gives it a fresh one-arm sum without changing any other
-- consumer of the original family. The lifted body is shared.
export
record FamilySplits (0 s : Type) where
  constructor Splits
  firstFn, firstSum : Nat
  families : STTable s ResolvedFamily
  lambdas : STTable s LambdaSite
  extra : STVec s FnGraph
  sums : STVec s (Nat, List (List Ty))

export
newSplits : UIRModule -> List ResolvedFamily -> STTable s LambdaSite -> ST s (Maybe (FamilySplits s))
newSplits m fs lambdas =
  ifST (any (\f => isMapRoot f.fnName || isAtRoot f.fnName) m.fns)
    (do families <- newSTTable 4
        forEachST fs (\fam => case fam.lambdaIndices of
          _ :: _ :: _ => insertST families fam.sumId fam
          _ => pure ())
        extra <- newSTVec 2
        sums <- newSTVec 1
        let start = foldl (\n, p => max n (S (fst p))) 0 m.sums
        pure (Just (Splits (length m.fns) start families lambdas extra sums)))
    (pure Nothing)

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
    change t = if t == TSum shape.closure then TSum sid else t

    copy : UOpNode -> UOpNode
    copy n = case n.instr of
      InstCall _ name =>
        if name == f.fnName then rewriteApplyToCall i (rootFor shape.transport i) n
        else rewriteApplyToCall (S i) worker n
      InstTailCall _ _ => rewriteNodeInstr (InstTailCall (S i) worker) n.src n
      _ => withNodeTy (change n.ty) n

callSite : UOpNode -> Maybe (Nat, String, UOpId)
callSite n = case (n.instr, n.src) of
  (InstTailCall i name, [arg, _]) => if isMapRoot name then Just (i, name, arg) else Nothing
  (InstCall i name, [arg, _]) => if isMapRoot name then Just (i, name, arg) else Nothing
  (InstTailCall i name, [_, arg, _]) => if isAtRoot name then Just (i, name, arg) else Nothing
  (InstCall i name, [_, arg, _]) => if isAtRoot name then Just (i, name, arg) else Nothing
  _ => Nothing

export
splitCalls : Maybe (FamilySplits s) -> UIRModule -> STTable s FnGraph -> FnGraph -> ST s FnGraph
splitCalls Nothing _ _ f = pure f
splitCalls (Just p) m defs f =
  ifST (any (isJust . callSite) f.nodes)
    (do nodes <- loadNodeTblST f.nodes
        uses <- newSTTable (definitionCapacity f)
        forEachST f.nodes (\n => forEachST n.src (\u => modifyST uses u (Just . S . fromMaybe Z)))
        forEachST f.nodes (\n => whenJustST (callSite n) (split nodes uses n))
        out <- mapListST (\n => map (fromMaybe n) (lookupST nodes n.nodeId)) f.nodes
        pure (withGraphNodes out f))
    (pure f)
  where
    split : STTable s UOpNode -> STTable s Nat -> UOpNode -> (Nat, String, UOpId) -> ST s ()
    split nodes uses call (target, callee, arg) = do
      Just 1 <- lookupST uses arg | _ => pure ()
      Just env <- lookupST nodes arg | _ => pure ()
      let Just (old, k) = case env.instr of
            InstCon c k 0 => Just (c, k)
            InstConst (CAtom c k) => Just (c, k)
            _ => Nothing
          | Nothing => pure ()
      Just fam <- lookupST p.families old | _ => pure ()
      Just template <- lookupST defs target | _ => pure ()
      -- The linked callee is named. A stale slot cannot authorize a
      -- different body's closure split after specialization.
      let True = template.fnName == callee | False => pure ()
      let Just shape = recognize m template | _ => pure ()
      let idx :: _ = drop k fam.lambdaIndices | _ => pure ()
      Just lam <- lookupST p.lambdas idx | _ => pure ()
      let captures = map fst lam.capParams
      whenST (call.flags == 0 && env.flags == 0 && shape.closure == old &&
              shape.worker == fam.dispatchName && lam.ctorId == k && all scalar captures) $ do
        sid <- map (p.firstSum +) (lenSTVec p.sums)
        i <- map (p.firstFn +) (lenSTVec p.extra)
        let worker = "__idris_apply_map_" ++ show i
        one <- newSTTable 1
        insertST one 0 ({ ctorId := 0 } lam)
        kernel <- buildDispatcherST
          ({ sumId := sid, dispatchName := worker, lambdaIndices := [0] } fam) one
        _ <- pushSTVec p.sums (sid, [captures])
        _ <- pushSTVec p.extra (specialized template shape sid i worker)
        _ <- pushSTVec p.extra kernel
        let ctor = retargetLambdaToClosureCtor sid 0 (null captures) env
        insertST nodes arg (withNodeTy (TSum sid) ctor)
        let op = if call.op == OpTailCall then InstTailCall else InstCall
        insertST nodes call.nodeId (rewriteNodeInstr (op i (rootFor shape.transport i)) call.src call)

-- A single forward traversal binds the ordinal to the actual function.
-- Only the ordinal and graph survive erasure.
data SuffixAt : List FnGraph -> Nat -> List FnGraph -> Type where
  Start : SuffixAt fs 0 fs
  Next : SuffixAt fs i (f :: xs) -> SuffixAt fs (S i) xs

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
  _ <- guard (frozen m shape.closure)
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
  Field : LocalStep (InstField cid 0 i)
  Tag : LocalStep InstTag
  Select : LocalStep InstWhere
  Child : LocalStep (InstSwitch arms d)
  Done : LocalStep InstReturn

arithmetic : (k : AluOp) -> Admission (LocalStep (InstAlu k))
arithmetic k with (registerOp k) proof allowed
  _ | False = Decline
  _ | True = Admit (Compute allowed)

leaf : Nat -> (n : UOpNode) -> Admission (LocalStep n.instr)
leaf cid (MkUOpNode _ 0 ty _ _ ins) = case ins of
  InstConst _ => if scalar ty then Admit Literal else Decline
  InstAlu op => if scalar ty then arithmetic op else Decline
  InstField c 0 _ => if c == cid && scalar ty then Admit Field else Decline
  InstTag => Admit Tag
  InstWhere => if scalar ty then Admit Select else Decline
  InstSwitch _ _ => Admit Child
  InstReturn => Admit Done
  _ => Decline
leaf _ _ = Decline

registers : Nat -> (g : FnGraph) -> Admission (All (\n => LocalStep n.instr) g.nodes)
registers env g =
  if all (\r => plainBlock r && (r.rgnId == g.root || null r.args)) g.regions
     then each (leaf env) g.nodes
     else Decline

matches : UIRModule -> Shape bodyGraph -> FnGraph -> Bool
matches m shape worker =
  map fst worker.params == [TSum shape.closure, shape.source] &&
  worker.retTy == shape.result && frozen m shape.closure

-- Publication ends a borrow. A tail transfer would instead force the
-- callee to release an owned capture. Keep the parent until its leaf
-- returns. The closed equation excludes explicit musttail, and the
-- register-only kernel cannot call or jump back into the program.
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
    InstTailCall i name =>
      let y = definitionCapacity f
          invoke = (mkStmtNode y 0 f.retTy f.root transfer.src (InstCall i name)).node
          done = (mkTermNode transfer.nodeId 0 TUnit f.root [y] InstReturn).node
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
data Invocation = OnList Spine Spine OwnershipMode OwnershipMode Production | OnHome OwnershipMode

public export
record WorkerABI where
  constructor ClosedWorker
  mapId, workerId : Nat
  invocation : Invocation
  captures, inputTy, outputTy : Ty

-- Use the same immutable layout for reading a piece, linking its tail
-- and releasing the input. The emitter never searches for a field.
spine : UIRModule -> LayoutTable -> Nat -> Ty -> Maybe Spine
spine m layouts sid ty = do
  _ <- guard (listItem m sid == Just ty)
  info <- findSum sid layouts
  cell <- findCtor 1 info
  item <- findLogicalField 0 cell
  link <- findLogicalField 1 cell
  _ <- guard (item.ty == ty && link.ty == TSum sid)
  pure (ConsLayout sid cell item link)

-- A worker never consumes the parent's capture or any managed input
-- element. The invocation carries the actual post-lowering cleanup modes.
abiFor : LayoutTable -> (m : UIRModule) -> MapSite input ->
         Slot m.fns -> Slot m.fns -> Production -> Maybe WorkerABI
abiFor layouts m site wrapper kernel produce = do
  let f = wrapper.graph
  let g = kernel.graph
  let s = site.shape
  _ <- guard (matches m s g && all share g.params)
  plan <- case (s.transport, f.params, produce) of
    (OrderedLists i o, [(TSum c, env), (TSum xs, mode)], _) => do
      _ <- guard (c == s.closure && xs == i && f.retTy == TSum o)
      src <- spine m layouts i s.source
      dst <- spine m layouts o s.result
      pure (OnList src dst env mode produce)
    (Addressed, [(TInt W32 Unsigned, _), (TSum c, env), (x, _)], ByValue) => do
      _ <- guard (c == s.closure && x == s.source && f.retTy == s.result)
      pure (OnHome env)
    _ => Nothing
  pure (ClosedWorker wrapper.index kernel.index plan (TSum s.closure)
          s.source s.result)
  where
    share : (Ty, OwnershipMode) -> Bool
    share (ty, mode) = mode == Borrow || not (isTrackedLayoutTy ty layouts)

data Kernel : (0 m : UIRModule) -> (0 layouts : LayoutTable) -> (0 env : Nat) ->
              (0 g : FnGraph) -> (0 a, b : Ty) -> (produce : Production) -> Type where
  Registers : (0 legal : scalar a && scalar b = True) ->
              (0 body : All (\n => LocalStep n.instr) g.nodes) ->
              Kernel m layouts env g a b ByValue
  ReadOnly : (0 descent : Scan m layouts x y g produce) ->
             Kernel m layouts env g (TSum x) (TSum y) produce

admit : (m : UIRModule) -> (layouts : LayoutTable) -> (env : Nat) -> (g : FnGraph) ->
        (a, b : Ty) -> Maybe (Subset Production (Kernel m layouts env g a b))
admit m layouts env g (TSum x) (TSum y) = do
  Element p walk <- scan m layouts x y g
  pure (Element p (ReadOnly walk))
admit m layouts env g a b with (scalar a && scalar b) proof ok
  _ | False = Nothing
  _ | True = case registers env g of
    Decline => Nothing
    Admit steps => Just (Element ByValue (Registers ok steps))

export
data OrderedJob : (0 m : UIRModule) -> (0 layouts : LayoutTable) ->
                  (0 accepts : UIRModule -> Type) -> Type where
  Certified : {0 imports : RustRegistry} -> (abi : WorkerABI) -> (0 origin : MapSite input) ->
              (0 route : accepts input) ->
              (0 wrapper, kernel : Slot m.fns) ->
              (0 mapName : origin.name = wrapper.graph.fnName) ->
              (0 workerName : origin.shape.worker = kernel.graph.fnName) ->
              (0 exact : abiFor layouts m origin wrapper kernel produce = Just abi) ->
              (0 verified : LinkedProof PhPostFrames imports m.sums m.fns) ->
              (0 work : Kernel m layouts origin.shape.closure kernel.graph origin.shape.source origin.shape.result produce) ->
              OrderedJob m layouts accepts

export
workerABI : OrderedJob m layouts accepts -> WorkerABI
workerABI (Certified abi _ _ _ _ _ _ _ _ _) = abi

-- The emitter requires the pipeline's sealed route from input to m.
-- Graph ordinals can change while lowering. Bind the actual callee of
-- the selected operation and its parent to their verified final slots.
export
resolveJobs : {0 imports : RustRegistry} -> {0 input : UIRModule} -> {0 accepts : UIRModule -> Type} ->
              (0 route : accepts input) -> List (MapSite input) -> (layouts : LayoutTable) -> (m : UIRModule) ->
              (0 linked : LinkedProof PhPostFrames imports m.sums m.fns) -> List (OrderedJob m layouts accepts)
resolveJobs _ [] _ _ _ = []
resolveJobs route sites layouts m linked =
  let wanted = foldl (\acc, s => smInsert s.name () (smInsert s.shape.worker () acc)) smEmpty sites
  in mapMaybe (resolve (indexWanted wanted 0 m.fns Start smEmpty)) sites
  where
    indexWanted : StrMap () -> (i : Nat) -> (fs : List FnGraph) ->
                  (0 at : SuffixAt m.fns i fs) -> StrMap (Slot m.fns) -> StrMap (Slot m.fns)
    indexWanted names i [] _ out = out
    indexWanted names i (f :: fs) at out =
      indexWanted names (S i) fs (Next at) (case smLookup f.fnName names of
        Nothing => out
        Just () => smInsert f.fnName (Located i f fs at) out)

    certify : (site : MapSite input) -> (a, b : Slot m.fns) ->
              (0 left : site.name = a.graph.fnName) ->
              (0 right : site.shape.worker = b.graph.fnName) -> Maybe (OrderedJob m layouts accepts)
    certify site a b left right = do
      Element p work <- admit m layouts site.shape.closure b.graph site.shape.source site.shape.result
      let Saw (Just abi) ok = observe (abiFor layouts m site a b p) | _ => Nothing
      pure (Certified abi site route a b left right ok linked work)

    resolve : StrMap (Slot m.fns) -> MapSite input -> Maybe (OrderedJob m layouts accepts)
    resolve index site = do
      a <- smLookup site.name index
      b <- smLookup site.shape.worker index
      let Yes left = decEq site.name a.graph.fnName | No _ => Nothing
      let Yes right = decEq site.shape.worker b.graph.fnName | No _ => Nothing
      certify site a b left right
