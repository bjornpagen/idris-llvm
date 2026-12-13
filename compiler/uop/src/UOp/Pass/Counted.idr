-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ordered folds after tail lowering. Backedges transfer all next values
||| simultaneously. Neither reassociation nor an identity is required.
module UOp.Pass.Counted

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Demand
import UOp.Pass.InlineGraph
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- A lane has one type and one transfer convention at both edges. The
-- observer takes parameters of this same type and mode on the false edge.
record Lane where
  constructor Carry
  seed, binder, update : UOpNode
  mode : OwnershipMode
  0 initialType : seed.ty = binder.ty
  0 stepType : update.ty = binder.ty

record State where
  constructor VectorOf
  index : Lane
  carried : List Lane
  -- Forwarded values remain in the surrounding context.
  captures : SM.SortedMap UOpId UOpId

data EndPoint = Exclusive | Inclusive

record OrderedFold where
  constructor Iterate
  source : FnGraph
  root, header, step, observer : RegionNode
  declaration, branch : UOpNode
  state : State
  endPoint : EndPoint
  upper, one : UOpId

-- Resolve a single entry, step and backedge together. The signed loop
-- comparison fixes the domain. Retain its exact operands and flags, even
-- for inclusive bounds at which incrementing the index can wrap.
domain : Instruction -> Instruction -> List UOpId ->
         Maybe (EndPoint, UOpId, UOpId, RegionId, RegionId)
domain (InstSwitch [(1, body)] done) (InstAlu AluSLt) [i, n] = Just (Exclusive, i, n, body, done)
domain (InstSwitch [(1, body)] done) (InstAlu AluSLe) [i, n] = Just (Inclusive, i, n, body, done)
domain (InstSwitch [(0, body)] done) (InstAlu AluSLt) [n, i] = Just (Inclusive, i, n, body, done)
domain (InstSwitch [(0, body)] done) (InstAlu AluSLe) [n, i] = Just (Exclusive, i, n, body, done)
domain _ _ _ = Nothing

bindLanes : SM.SortedMap UOpId UOpNode -> Nat -> List UOpId -> List UOpId ->
            List UOpId -> Maybe (List Lane)
bindLanes _ _ [] [] [] = Just []
bindLanes ns i (s :: ss) (b :: bs) (v :: vs) = do
  seed <- SM.lookup s ns
  binder <- SM.lookup b ns
  update <- SM.lookup v ns
  InstParam slot mode <- pure binder.instr | _ => Nothing
  guard (slot == i && seed.instr == InstParam i mode)
  Yes init <- pure (decEqTy seed.ty binder.ty) | No _ => Nothing
  Yes next <- pure (decEqTy update.ty binder.ty) | No _ => Nothing
  rest <- bindLanes ns (S i) ss bs vs
  pure (Carry seed binder update mode init next :: rest)
bindLanes _ _ _ _ _ = Nothing

-- A repeated borrow of the same owner stays outside the loop. A different
-- borrowed value would need a separate lifetime argument at each transfer.
classify : UOpId -> List Lane -> Maybe State
classify iv lanes = do
  let (indices, rest) = partition (\l => l.binder.nodeId == iv) lanes
      (stable, moving) = partition (\l => l.binder.nodeId == l.update.nodeId) rest
  [index] <- pure indices | _ => Nothing
  guard (index.binder.ty == TInt W64 Signed && all (\l => l.mode /= Borrow || not (isManagedTy l.binder.ty)) moving)
  pure (VectorOf index moving (SM.fromList (map (\l => (l.binder.nodeId, l.seed.nodeId)) stable)))

orderedFold : FnGraph -> Maybe OrderedFold
orderedFold fg = do
  root <- fastRootRegion fg
  [decl] <- pure root.stmts | _ => Nothing
  loop <- lookupNode decl fg.nodes
  InstLoop headId <- pure loop.instr | _ => Nothing
  start <- lookupNode root.term fg.nodes
  guard (start.instr == InstJump headId && start.src == root.params && loop.src == start.src)
  header <- lookupRegion headId fg.regions
  guard (header.kind == RgnLoop && header.parent == Just fg.root && null header.stmts)
  branch <- lookupNode header.term fg.nodes
  [cond] <- pure branch.src | _ => Nothing
  cmp <- lookupNode cond fg.nodes
  guard (cmp.home == headId)
  (bound, iv, limit, bodyId, exitId) <- domain branch.instr cmp.instr cmp.src
  step <- lookupRegion bodyId fg.regions
  done <- lookupRegion exitId fg.regions
  guard (step.parent == Just headId && done.parent == Just headId && bodyId /= exitId
         && null step.params && null done.params)
  back <- lookupNode step.term fg.nodes
  guard (back.instr == InstJump headId)
  -- No second backedge or alternate entry may bypass the state vector.
  let scoped : RegionNode -> Bool
      scoped r = r.parent /= Just bodyId && (r.parent /= Just headId || elem r.rgnId [bodyId, exitId])
      edge : UOpNode -> Bool
      edge n = n.instr /= InstJump headId || elem n.nodeId [root.term, step.term]
  guard (all scoped fg.regions && all edge fg.nodes)
  let ns = SM.fromList (map (\n => (n.nodeId, n)) fg.nodes)
  lanes <- bindLanes ns 0 start.src header.params back.src
  state <- classify iv lanes
  upper <- SM.lookup limit state.captures
  let inc = state.index.update
  (InstAlu AluAdd, [x, one]) <- pure (inc.instr, inc.src) | _ => Nothing
  unit <- SM.lookup one ns
  guard (x == iv && unit.instr == InstConst (CBits W64 Signed 1))
  pure (Iterate fg root header step done loop branch state bound upper one)

-- Bind the final observer in the header, where shared expressions already
-- dominate both arms. The first false edge passes the seeds unchanged.
-- No expression, guard, drop or effect crosses the original branch.
serial : OrderedFold -> FnGraph
serial f =
  let g = f.source
      h = f.header.rgnId
      e = f.observer.rgnId
      arm = maxRgnCapI g.regions
      join = maxNodeCapI g.nodes
      jump = S join
      state = f.state.index :: f.state.carried
      seeds = map (\l => l.seed.nodeId) state
      current = map (\l => l.binder.nodeId) state
      capture = f.state.captures
      resolve = \u => fromMaybe u (SM.lookup u capture)
      updates = map (\l => resolve l.update.nodeId) state
      params = bind 0 (S jump) e state
      finals = map (.nodeId) params
      exit = SM.fromList (zip current finals)
      observe = \u => fromMaybe (resolve u) (SM.lookup u exit)
      slots = SM.fromList (number 0 state)
      node : UOpNode -> Maybe UOpNode
      node n =
        if n.nodeId == f.declaration.nodeId || n.nodeId == f.root.term then Just ({ src := seeds } n)
        else if n.nodeId == f.step.term then Just ({ src := updates } n)
        else if n.nodeId == f.branch.nodeId then
          Just ({ instr := mapInstrRegions (\r => if r == e then arm else r) n.instr } n)
        else if n.home == h then
          if isJust (SM.lookup n.nodeId capture) then Nothing
          else case SM.lookup n.nodeId slots of
            Just p => Just ({ instr := p } n)
            Nothing => Just ({ src := map resolve n.src } n)
        else Just ({ src := map (if n.home == f.step.rgnId then resolve else observe) n.src } n)
      region : RegionNode -> RegionNode
      region r =
        if r.rgnId == h then { params := current, stmts := [join] } r
        else if r.rgnId == e then { kind := RgnJoin, params := finals } r
        else r
      decl = (mkStmtNode join 0 TUnit h [] (InstJoin e)).node
      stop = (mkTermNode jump 0 TUnit arm current (InstJump e)).node
      edge = mkChildRegion arm h RgnSwitchArm [] [] jump
  in { nodes := mapMaybe node g.nodes ++ (decl :: stop :: params)
     , regions := map region g.regions ++ [edge] } g
  where
    bind : Nat -> Nat -> RegionId -> List Lane -> List UOpNode
    bind _ _ _ [] = []
    bind i p e (l :: ls) = (mkParamNode p l.binder.ty e i l.mode).node :: bind (S i) (S p) e ls

    number : Nat -> List Lane -> List (UOpId, Instruction)
    number _ [] = []
    number i (l :: ls) = (l.binder.nodeId, InstParam i l.mode) :: number (S i) ls

-- A half-open traversal with no carried state and a single raw store has
-- the narrower Range ABI, provided every caller actually supplies zero.
storeRange : OrderedFold -> Maybe FnGraph
storeRange f = do
  Exclusive <- pure f.endPoint | _ => Nothing
  guard (null f.state.carried)
  let fg = f.source
      headId = f.header.rgnId
      root = f.root
      step = f.step
      bodyId = step.rgnId
      done = f.observer
      exitId = done.rgnId
      decl = f.declaration.nodeId
      iv = f.state.index.binder.nodeId
      next = f.state.index.update.nodeId
      subst = \u => fromMaybe u (SM.lookup u f.state.captures)
  [write] <- pure step.stmts | _ => Nothing
  store <- lookupNode write fg.nodes
  (InstStore StoreRaw, [dest, at, _]) <- pure (store.instr, store.src) | _ => Nothing
  guard (at == iv)
  output <- SM.lookup dest f.state.captures >>= (\u => lookupNode u fg.nodes)
  TIOArray _ <- pure output.ty | _ => Nothing
  let covered : UOpNode -> Bool
      covered n =
        if n.home == headId then elem n.nodeId f.header.params || elem n.nodeId (f.branch.nodeId :: f.branch.src)
        else if any (\u => elem u n.src) (f.branch.src ++ [f.branch.nodeId, root.term, step.term]) then False
        else if n.home == bodyId then
          elem n.nodeId [write, step.term] || elem n.op [OpConst, OpAlu, OpCast, OpWhere]
        else not (elem iv n.src)
  guard (all covered fg.nodes)
  -- Arithmetic shared with the stored expression stays in place.
  let prune : List UOpId -> UOpId -> List UOpId
      prune gone u = if any (\n => elem u n.src && not (elem n.nodeId gone)) fg.nodes
                       then gone else u :: gone
      dead = foldl prune [step.term] [next, f.one]
      rewriteNode : UOpNode -> Maybe UOpNode
      rewriteNode n =
        if n.nodeId == decl then Just (mkStmtNode decl 0 TUnit fg.root [f.upper] (InstRange AxisLoop bodyId)).node
        else if n.nodeId == iv then Just (mkParamNode iv f.state.index.binder.ty bodyId 0 Borrow).node
        else if n.nodeId == root.term then Just (mkPureNode root.term 0 TUnit bodyId [] (InstConst CUnit)).node
        else if n.nodeId == step.term then Just (mkTermNode step.term 0 TUnit bodyId [root.term] InstReturn).node
        else if n.home == headId || elem n.nodeId dead then Nothing
        else Just ({ home := if n.home == exitId then fg.root else n.home, src := map subst n.src } n)
      rewriteRegion : RegionNode -> Maybe RegionNode
      rewriteRegion r =
        if r.rgnId == headId || r.rgnId == exitId then Nothing
        else if r.rgnId == fg.root then Just ({ stmts := decl :: done.stmts, term := done.term } root)
        else if r.rgnId == bodyId then Just (mkChildRegion bodyId fg.root RgnRangeBody [iv] [write] step.term)
        else if r.parent == Just exitId then Just ({ parent := Just fg.root } r)
        else Just r
  pure ({ nodes := mapMaybe rewriteNode fg.nodes, regions := mapMaybe rewriteRegion fg.regions } fg)

-- Only a private function reached exclusively at index zero can discard
-- its incoming index. One unknown call site withdraws that permission.
Origins : Type
Origins = SM.SortedMap String (Nat, FnGraph)

recordStart : FnGraph -> Origins -> UOpNode -> Origins
recordStart caller plans call = case call.instr of
  InstCall _ name => enter name
  InstTailCall _ name => enter name
  _ => plans
  where
    enter : String -> Origins
    enter name = case SM.lookup name plans of
      Nothing => plans
      Just (i, _) =>
        let start = nthList i call.src >>= (\u => lookupNode u caller.nodes)
        in case map (.instr) start of
             Just (InstConst (CBits W64 Signed 0)) => plans
             _ => SM.delete name plans

-- The ordered realization works for arbitrary starts on every target.
-- Only inspect other functions if we can actually use a zero-based range.
ranges : UIRModule -> List OrderedFold -> Origins
ranges m folds = case mapMaybe store folds of
  [] => SM.empty
  sites =>
    let d = observeCalls m
        eligible = SM.fromList (filter (canStripParams d . fst) sites)
    in foldl (\acc, g => if null acc then acc else foldl (recordStart g) acc g.nodes) eligible m.fns
  where
    store : OrderedFold -> Maybe (String, Nat, FnGraph)
    store f = do
      InstParam i _ <- pure f.state.index.seed.instr | _ => Nothing
      g <- storeRange f
      pure (g.fnName, i, g)

export
lowerCountedLoops : HwTarget -> UIRModule -> UIRModule
lowerCountedLoops target m = case mapMaybe orderedFold m.fns of
  [] => m
  folds =>
    let plans = if target.backend == BackendLLVM then ranges m folds else SM.empty
        chosen = SM.fromList (map (realize plans) folds)
    in { fns := map (\g => fromMaybe g (SM.lookup g.fnName chosen)) m.fns } m
  where
    realize : Origins -> OrderedFold -> (String, FnGraph)
    realize plans f =
      let name = f.source.fnName
      in (name, case SM.lookup name plans of Just (_, g) => g; _ => serial f)
