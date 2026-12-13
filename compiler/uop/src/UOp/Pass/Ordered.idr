-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A marked name merely locates a candidate. Match the entire closed
||| source equation before inlining, then certify the final dispatcher.
module UOp.Pass.Ordered

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Contract
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Borrow
import UOp.Pass.DefuncCollect
import UOp.Pass.DefuncLift
import UOp.Pass.Layout
import UOp.Pass.Loan
import UOp.Typed
import UOp.Types
import UOp.Wire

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

public export
data Transport = OrderedLists Nat Nat | Addressed

rootFor : Transport -> Nat -> String
rootFor Addressed = atRoot
rootFor (OrderedLists _ _) = mapRoot

record Shape where
  constructor Ordered
  worker : String
  closure : Nat
  transport : Transport
  source, result : Ty

-- Linked verification supplies unique identities, operand types,
-- call indices and dominance. Here every statement, use, branch and
-- returned constructor must match the map equation, including order.
listShape : UIRModule -> FnGraph -> Maybe Shape
listShape m f = do
  _ <- guard (isMapRoot f.fnName && length f.nodes == 12 && length f.regions == 3)
  let [(TSum cid, _), (TSum i, _)] = f.params | _ => Nothing
  let TSum o = f.retTy | _ => Nothing
  it <- listItem m i
  ot <- listItem m o
  _ <- guard (candidate it ot)
  Just root <- pure (find (\r => r.rgnId == f.root) f.regions) | Nothing => Nothing
  let [env, xs] = root.params | _ => Nothing
  let [tag] = root.stmts | _ => Nothing
  InstTag <- node tag [xs] | _ => Nothing
  InstSwitch [(1, yes)] no <- node root.term [tag] | _ => Nothing
  nil <- arm no
  let [] = nil.stmts | _ => Nothing
  Just (MkUOpNode _ _ _ _ [z] InstReturn) <- pure (here nil.term) | _ => Nothing
  InstConst (CAtom out Z) <- node z [] | _ => Nothing
  cons <- arm yes
  let [hd, tl, y, ys, pair] = cons.stmts | _ => Nothing
  InstField a 1 0 <- node hd [xs] | _ => Nothing
  InstField b 1 1 <- node tl [xs] | _ => Nothing
  InstCall _ worker <- node y [env, hd] | _ => Nothing
  InstCall _ recur <- node ys [env, tl] | _ => Nothing
  InstCon target 1 0 <- node pair [y, ys] | _ => Nothing
  InstReturn <- node cons.term [pair] | _ => Nothing
  _ <- guard (a == i && b == i && out == o && target == o && recur == f.fnName && worker /= recur)
  pure (Ordered worker cid (OrderedLists i o) it ot)
  where
    candidate : Ty -> Ty -> Bool
    candidate (TSum s) (TSum r) = case (lookup s m.sums, lookup r m.sums) of
      (Just [_], Just [fields@(_ :: _)]) => all (== TBig) fields
      _ => False
    candidate a b = scalar a && scalar b

    arm : Nat -> Maybe RegionNode
    arm r = find (\a => a.rgnId == r && a.kind == RgnSwitchArm &&
                        a.parent == Just f.root && null a.params) f.regions

    here : Nat -> Maybe UOpNode
    here u = find (\n => n.nodeId == u && n.flags == 0) f.nodes

    node : Nat -> List Nat -> Maybe Instruction
    node u src = do
      n <- here u
      _ <- guard (n.src == src)
      pure n.instr

-- A home has no effect on the scalar equation. Defunctionalization
-- may have combined the call with its return into a tail transfer.
addressedShape : FnGraph -> Maybe Shape
addressedShape f = do
  let [(TInt W32 Unsigned, _), (TSum cid, _), (TInt W64 Unsigned, _)] = f.params | _ => Nothing
  let [root] = f.regions | _ => Nothing
  let [home, env, x] = root.params | _ => Nothing
  let word = TInt W64 Unsigned
  _ <- guard (f.retTy == word && root.rgnId == f.root && all (\n => n.flags == 0) f.nodes)
  target <- case root.stmts of
    [] => do
      _ <- guard (length f.nodes == 4)
      InstTailCall _ name <- node root.term [env, x] | _ => Nothing
      pure name
    [y] => do
      _ <- guard (length f.nodes == 5)
      InstCall _ name <- node y [env, x] | _ => Nothing
      InstReturn <- node root.term [y] | _ => Nothing
      pure name
    _ => Nothing
  _ <- guard (target /= f.fnName)
  pure (Ordered target cid Addressed word word)
  where
    node : Nat -> List Nat -> Maybe Instruction
    node u args = map (.instr) (find (\n => n.nodeId == u && n.src == args) f.nodes)

recognize : UIRModule -> FnGraph -> Maybe Shape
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

specialized : FnGraph -> Shape -> Nat -> Nat -> String -> FnGraph
specialized f shape sid i worker =
  { fnName := rootFor shape.transport i
  , params $= map (\(ty, mode) => (change ty, mode))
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

callSite : UOpNode -> Maybe (Nat, UOpId)
callSite n = case (n.instr, n.src) of
  (InstTailCall i name, [arg, _]) => if isMapRoot name then Just (i, arg) else Nothing
  (InstCall i name, [arg, _]) => if isMapRoot name then Just (i, arg) else Nothing
  (InstTailCall i name, [_, arg, _]) => if isAtRoot name then Just (i, arg) else Nothing
  (InstCall i name, [_, arg, _]) => if isAtRoot name then Just (i, arg) else Nothing
  _ => Nothing

export
splitCalls : Maybe (FamilySplits s) -> UIRModule -> STTable s FnGraph -> FnGraph -> ST s FnGraph
splitCalls Nothing _ _ f = pure f
splitCalls (Just p) m defs f =
  ifST (any (isJust . callSite) f.nodes)
    (do nodes <- loadNodeTableST f.nodes
        uses <- newSTTable (maxNodeCap f.nodes)
        forEachST f.nodes (\n => forEachST n.src (\u => modifyST uses u (Just . S . fromMaybe Z)))
        forEachST f.nodes (\n => whenJustST (callSite n) (split nodes uses n))
        out <- mapListST (\n => map (fromMaybe n) (lookupST nodes n.nodeId)) f.nodes
        pure (withGraphNodes out f))
    (pure f)
  where
    split : STTable s UOpNode -> STTable s Nat -> UOpNode -> (Nat, UOpId) -> ST s ()
    split nodes uses call (target, arg) = do
      Just 1 <- lookupST uses arg | _ => pure ()
      Just env <- lookupST nodes arg | _ => pure ()
      let Just (old, k) = case env.instr of
            InstCon c k 0 => Just (c, k)
            InstConst (CAtom c k) => Just (c, k)
            _ => Nothing
          | Nothing => pure ()
      Just fam <- lookupST p.families old | _ => pure ()
      Just template <- lookupST defs target | _ => pure ()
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

export
record MapSite where
  constructor Site
  name : String
  shape : Shape
  0 input : UIRModule
  0 source : FnGraph
  0 named : name = source.fnName
  0 equation : recognize input source = Just shape

export
mapSites : UIRModule -> List MapSite
mapSites m = mapMaybe site m.fns
  where
    site : FnGraph -> Maybe MapSite
    site f with (recognize m f) proof eq
      _ | Nothing = Nothing
      _ | Just shape = if frozen m shape.closure then Just (Site f.fnName shape m f Refl eq) else Nothing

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

leaf : Nat -> UOpNode -> Bool
leaf cid n = n.flags == 0 && case n.instr of
  InstParam Z _ => n.ty == TSum cid
  InstParam 1 _ => scalar n.ty
  InstConst _ => scalar n.ty
  InstAlu op => scalar n.ty && registerOp op
  InstField c 0 _ => c == cid && scalar n.ty
  InstTag => True
  InstWhere => scalar n.ty
  InstSwitch _ _ => True
  InstReturn => True
  _ => False

-- The final map may be a frame wrapper. Only its public ABI and its
-- independently retained worker survive as execution obligations.
eligible : UIRModule -> Shape -> FnGraph -> FnGraph -> Bool
eligible m shape f worker =
  let env = TSum shape.closure
      signature = case shape.transport of
        OrderedLists i o => map fst f.params == [env, TSum i] && f.retTy == TSum o &&
                            listItem m i == Just shape.source && listItem m o == Just shape.result
        Addressed => map fst f.params == [TInt W32 Unsigned, env, shape.source] && f.retTy == shape.result
  in signature &&
     map fst worker.params == [env, shape.source] && worker.retTy == shape.result &&
     frozen m shape.closure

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
  let True = eligible m shape f worker && all (leaf shape.closure) worker.nodes | False => Nothing
  let [root] = f.regions | _ => Nothing
  transfer <- find (\n => n.nodeId == root.term) f.nodes
  case transfer.instr of
    InstReturn => Just f
    InstTailCall i name =>
      let y = maxNodeCap f.nodes
          invoke = (mkStmtNode y 0 f.retTy f.root transfer.src (InstCall i name)).node
          done = (mkTermNode transfer.nodeId 0 TUnit f.root [y] InstReturn).node
          body = map (\n => if n.nodeId == root.term then done else n) f.nodes
      in Just ({ nodes := body ++ [invoke], regions := [{ stmts := [y] } root] } f)
    _ => Nothing

public export
record WorkerABI where
  constructor ClosedWorker
  mapId, workerId : Nat
  transport : Transport
  captures, inputTy, outputTy : Ty
  mapName, workerName : String
  mapModes : List OwnershipMode

abiFor : MapSite -> Nat -> FnGraph -> Nat -> FnGraph -> WorkerABI
abiFor site i f j g =
  ClosedWorker i j site.shape.transport (TSum site.shape.closure)
    site.shape.source site.shape.result f.fnName g.fnName (map snd f.params)

-- The parent retains the capture until publication. Only the final
-- signature tells us whether a tracked environment is borrowed.
publishable : LayoutTable -> UIRModule -> Shape -> FnGraph -> FnGraph -> Bool
publishable layouts m shape f worker =
  eligible m shape f worker && case worker.params of
    (ty, mode) :: _ => mode == Borrow || not (isTrackedLayoutTy ty layouts)
    [] => False

data Kernel : (0 m : UIRModule) -> (0 env : Nat) -> (0 g : FnGraph) ->
              (0 a, b : Ty) -> Type where
  Registers : (0 legal : scalar a && scalar b && all (leaf env) g.nodes = True) ->
              Kernel m env g a b
  ReadOnly : (0 descent : Scan m x y g) -> Kernel m env g (TSum x) (TSum y)

admit : (m : UIRModule) -> (env : Nat) -> (g : FnGraph) ->
        (a, b : Ty) -> Maybe (Kernel m env g a b)
admit m env g (TSum x) (TSum y) = do
  walk <- scan m x y g
  pure (ReadOnly walk)
admit m env g a b with (scalar a && scalar b && all (leaf env) g.nodes) proof ok
  _ | False = Nothing
  _ | True = Just (Registers ok)

export
data OrderedJob : Type where
  Certified : (abi : WorkerABI) -> (0 origin : MapSite) -> (0 linked : UIRModule) ->
              (0 layouts : LayoutTable) ->
              (0 i, j : Nat) -> (0 wrapper, kernel : FnGraph) ->
              (0 exact : abi = abiFor origin i wrapper j kernel) ->
              (0 verified : LinkedProof PhPostFrames linked.sums linked.fns) ->
              (0 legal : publishable layouts linked origin.shape wrapper kernel = True) ->
              (0 work : Kernel linked origin.shape.closure kernel origin.shape.source origin.shape.result) ->
              OrderedJob

export
workerABI : OrderedJob -> WorkerABI
workerABI (Certified abi _ _ _ _ _ _ _ _ _ _ _) = abi

-- Graph IDs can change during compaction. Resolve both against the
-- verified emission snapshot, never against the original numbering.
export
resolveJobs : List MapSite -> LayoutTable -> (m : UIRModule) ->
              (0 linked : LinkedProof PhPostFrames m.sums m.fns) -> List OrderedJob
resolveJobs [] _ _ _ = []
resolveJobs sites layouts m linked =
  let wanted = foldl (\acc, s => smInsert s.name () (smInsert s.shape.worker () acc)) smEmpty sites
  in mapMaybe (resolve (indexWanted wanted 0 m.fns smEmpty)) sites
  where
    indexWanted : StrMap () -> Nat -> List FnGraph -> StrMap (Nat, FnGraph) -> StrMap (Nat, FnGraph)
    indexWanted names i [] out = out
    indexWanted names i (f :: fs) out =
      indexWanted names (S i) fs (case smLookup f.fnName names of
        Nothing => out
        Just () => smInsert f.fnName (i, f) out)

    certify : MapSite -> Nat -> FnGraph -> Nat -> FnGraph -> Maybe OrderedJob
    certify site i f j g with (publishable layouts m site.shape f g) proof ok
      _ | False = Nothing
      _ | True = do
        proofOfWork <- admit m site.shape.closure g site.shape.source site.shape.result
        pure (Certified (abiFor site i f j g) site m layouts i j f g Refl linked ok proofOfWork)

    resolve : StrMap (Nat, FnGraph) -> MapSite -> Maybe OrderedJob
    resolve index site = do
      (i, f) <- smLookup site.name index
      (j, g) <- smLookup site.shape.worker index
      certify site i f j g
