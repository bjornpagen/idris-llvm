-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ordered folds after tail lowering. Backedges transfer all next values
||| simultaneously. Neither reassociation nor an identity is required.
module UOp.Pass.Counted

import Data.List
import Data.Maybe
import Data.So
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Pass.Body
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Graph
import UOp.Pass.Layout
import UOp.Pass.Tail
import UOp.Switch
import UOp.TargetProofs
import UOp.Literal
import UOp.Module
import UOp.Types

%hide Prelude.(>>)
%default total

-- A lane has one type and one transfer convention at both edges. The
-- observer takes parameters of this same type and mode on the false edge.
record Lane where
  constructor Carry
  seed : Definition
  binder : BlockArg
  update : Definition
  0 initialType : defTy seed = binder.argTy
  0 stepType : defTy update = binder.argTy

record State where
  constructor VectorOf
  index : Lane
  carried : List Lane
  -- Forwarded values remain in the surrounding context.
  captures : SM.SortedMap UOpId UOpId

data Direction = Rising | Falling
data EndPoint = Exclusive Signedness | Inclusive Signedness | UntilEqual | WhileEqual
data Invariant = Input UOpId | Literal Integer

record OrderedFold where
  constructor Iterate
  source : FnGraph
  root, header, step, observer : RegionNode
  branch : UOpNode
  state : State
  definitions : UOpId -> Maybe Definition
  direction : Direction
  endPoint : EndPoint
  bound : Invariant
  one : UOpId

-- Either operand can be the induction variable. Negating a comparison
-- reverses its sense and exchanges strict and inclusive endpoints.
domain : Direction -> Bool -> Bool -> AluOp -> Maybe EndPoint
domain dir first truth op = case op of
  AluSLt => ordered Signed False
  AluSLe => ordered Signed True
  AluULt => ordered Unsigned False
  AluULe => ordered Unsigned True
  AluNe => Just (if truth then UntilEqual else WhileEqual)
  AluEq => Just (if truth then WhileEqual else UntilEqual)
  _ => Nothing
  where
    ordered : Signedness -> Bool -> Maybe EndPoint
    ordered sign inclusive = do
      _ <- guard (case dir of
        Rising => first == truth
        Falling => first /= truth)
      pure (if truth == inclusive then Inclusive sign else Exclusive sign)

bindLanes : (UOpId -> Maybe Definition) -> List UOpId -> List BlockArg ->
            List UOpId -> Maybe (List Lane)
bindLanes _ [] [] [] = Just []
bindLanes ns (u :: ss) (binder :: bs) (v :: vs) = do
  seed <- ns u
  update <- ns v
  _ <- guard (case seed of
    Argument _ a => a.argMode == binder.argMode
    Result n => case n.instr of
      InstConst (CBits _ _ _) => True
      _ => False)
  Yes init <- pure (decEqTy (defTy seed) binder.argTy) | No _ => Nothing
  Yes next <- pure (decEqTy (defTy update) binder.argTy) | No _ => Nothing
  rest <- bindLanes ns ss bs vs
  pure (Carry seed binder update init next :: rest)
bindLanes _ _ _ _ = Nothing

-- A repeated borrow of the same owner stays outside the loop. A different
-- borrowed value would need a separate lifetime argument at each transfer.
classify : LayoutTable -> UOpId -> List Lane -> Maybe State
classify layouts iv lanes = do
  let (indices, rest) = partition (\l => l.binder.argId == iv) lanes
      (stable, moving) = partition (\l => l.binder.argId == defId l.update) rest
  [index] <- pure indices | _ => Nothing
  _ <- guard (all (\l => l.binder.argMode /= Borrow || not (isTrackedLayoutTy l.binder.argTy layouts)) moving)
  pure (VectorOf index moving (SM.fromList (map (\l => (l.binder.argId, defId l.seed)) stable)))

invariant : (UOpId -> Maybe Definition) -> State -> UOpId -> Maybe Invariant
invariant ns state u = case SM.lookup u state.captures of
  Just v => Just (Input v)
  Nothing => do
    Result n <- ns u | _ => Nothing
    InstConst (CBits w _ bits) <- pure n.instr | _ => Nothing
    pure (Literal (maskBits w bits))

-- A first difference belongs to the old state, before ANY lane updates.
-- In particular a repeated accumulation can observe the old value of a
-- different lane with a constant increment, in either declaration order.
record Difference where
  constructor By
  sign : Direction
  amount : UOpId

difference : Lane -> Maybe Difference
difference lane = do
  Result n <- pure lane.update | _ => Nothing
  [a,b] <- pure n.src | _ => Nothing
  let u = lane.binder.argId
  case n.instr of
    InstAlu AluAdd => if a == u then Just (By Rising b)
                      else if b == u then Just (By Rising a) else Nothing
    InstAlu AluSub => if a == u then Just (By Falling b) else Nothing
    _ => Nothing

progression : (UOpId -> Maybe Definition) -> Lane -> Maybe (Direction, UOpId)
progression ns lane = do
  TInt w _ <- pure lane.binder.argTy | _ => Nothing
  By sign u <- difference lane
  Result unit <- ns u | _ => Nothing
  InstConst (CBits _ _ bits) <- pure unit.instr | _ => Nothing
  let delta = case sign of
        Rising => maskBits w bits
        Falling => bitNeg w bits
  if delta == 1 then Just (Rising, u)
    else if delta == widthMod w - 1 then Just (Falling, u) else Nothing

orderedFold : {0 ph : Phase} -> {0 ds : Declarations} ->
              LayoutTable -> CheckedBody ph ds -> Maybe OrderedFold
orderedFold layouts cb = do
  let fg = checkedGraph cb
  root <- bodyRegion cb fg.root
  ([], [(0, headId)]) <- pure (root.stmts, root.decls) | _ => Nothing
  start <- bodyNode cb root.term
  _ <- guard (start.instr == InstJump headId)
  header <- bodyRegion cb headId
  _ <- guard (header.kind == RgnLoop && header.parent == Just fg.root && null header.stmts && null header.decls)
  branch <- bodyNode cb header.term
  [cond] <- pure branch.src | _ => Nothing
  cmp <- bodyNode cb cond
  _ <- guard (cmp.home == headId)
  (InstSwitch cases other, InstAlu op, [left,right]) <- pure (branch.instr, cmp.instr, cmp.src) | _ => Nothing
  let yes = UOp.Switch.dispatch 1 cases other
      no = UOp.Switch.dispatch 0 cases other
  _ <- guard (cmp.ty == TBool && yes /= no && elem other [yes,no] && all (\(_, r) => elem r [yes,no]) cases)
  trueArm <- bodyRegion cb yes
  trueEnd <- bodyNode cb trueArm.term
  let truth = trueEnd.instr == InstJump headId
      (bodyId, exitId) = if truth then (yes,no) else (no,yes)
  step <- bodyRegion cb bodyId
  done <- bodyRegion cb exitId
  _ <- guard (step.kind == RgnSwitchArm && done.kind == RgnSwitchArm &&
         step.parent == Just headId && done.parent == Just headId && bodyId /= exitId
         && null step.args && null done.args)
  back <- bodyNode cb step.term
  _ <- guard (back.instr == InstJump headId)
  -- No second backedge or alternate entry may bypass the state vector.
  let scoped : RegionNode -> Bool
      scoped r = r.parent /= Just bodyId && (r.parent /= Just headId || elem r.rgnId [bodyId, exitId])
      edge : UOpNode -> Bool
      edge n = n.instr /= InstJump headId || elem n.nodeId [root.term, step.term]
  _ <- guard (all scoped fg.regions && all edge fg.nodes)
  let ns = bodyDef cb
  lanes <- bindLanes ns start.src header.args back.src
  let select : Bool -> UOpId -> UOpId -> Maybe OrderedFold
      select first iv limit = do
        state <- classify layouts iv lanes
        bound <- invariant ns state limit
        (dir, one) <- progression ns state.index
        endPoint <- domain dir first truth op
        pure (Iterate fg root header step done branch state ns dir endPoint bound one)
  select True left right <|> select False right left

-- The coefficient is a value of the outer activation, never a recipe
-- borrowed from a different arm. A constant has no activation at all.
data Series = Constant Invariant | Linear UOpId Direction Invariant

-- Index differences of the incoming lanes before solving any result.
-- Looking up the old lane makes the transfer simultaneous even when
-- several accumulators read its slope or it follows them in the graph.
differences : OrderedFold -> SM.SortedMap UOpId Series
differences f = foldl index SM.empty (f.state.index :: f.state.carried)
  where
    index : SM.SortedMap UOpId Series -> Lane -> SM.SortedMap UOpId Series
    index table l = case difference l of
      Nothing => table
      Just d => case invariant f.definitions f.state d.amount of
        Nothing => table
        Just k => SM.insert l.binder.argId (Linear (defId l.seed) d.sign k) table

record Affine a where
  constructor Transform
  scale, bias : a

data Action = Accumulate Direction Series
            | ReplaceWith Invariant
            | Repeat (Affine Invariant)
            | Toggle Invariant

action : OrderedFold -> SM.SortedMap UOpId Series -> Lane -> Maybe Action
action f slopes lane =
  let stable = invariant f.definitions f.state
      x = lane.binder.argId
      update = defId lane.update
      factor : UOpId -> Maybe Invariant
      factor v = do
        Result n <- f.definitions v | _ => Nothing
        (InstAlu AluMul, [a,b]) <- pure (n.instr, n.src) | _ => Nothing
        if a == x then stable b else if b == x then stable a else Nothing
      series : UOpId -> Maybe Series
      series v = case stable v of
        Just c => Just (Constant c)
        Nothing => SM.lookup v slopes
      affine : UOpId -> UOpId -> Maybe Action
      affine m b = do
        a <- factor m
        c <- stable b
        pure (Repeat (Transform a c))
  in case stable update of
    Just c => Just (ReplaceWith c)
    Nothing => case difference lane of
      Just d => map (Accumulate d.sign) (series d.amount)
      Nothing => do
        Result n <- pure lane.update | _ => Nothing
        [a,b] <- pure n.src | _ => Nothing
        case n.instr of
          InstAlu AluAdd => affine a b <|> affine b a
          InstAlu AluMul => map (\k => Repeat (Transform k (Literal 0))) (factor update)
          InstAlu AluXor => if a == x then map Toggle (stable b)
                            else if b == x then map Toggle (stable a) else Nothing
          _ => Nothing

-- A strict comparison terminates before the endpoint can wrap. Equality
-- sentinels may cross wrap and still take exactly the unsigned distance.
-- An inclusive endpoint at the last word never becomes false.
finite : Width -> OrderedFold -> Bool
finite w f = case f.endPoint of
  Inclusive s => case f.bound of
    Input _ => False
    Literal b => case (f.direction, s) of
      (Rising, Signed) => b /= widthSignBit w - 1
      (Rising, Unsigned) => b /= widthMod w - 1
      (Falling, Signed) => b /= widthSignBit w
      (Falling, Unsigned) => b /= 0
  _ => True

record Code (0 s : Type) where
  constructor Emit
  arena : STFnArena s
  home : RegionId
  width : Width
  sign : Signedness

word : Code s -> Ty
word c = TInt c.width c.sign

literal : Code s -> Integer -> ST s UOpId
literal c n = appendFreshPureST c.arena (word c) c.home [] (InstConst (CBits c.width c.sign n))

operand : Code s -> Invariant -> ST s UOpId
operand c (Input u) = pure u
operand c (Literal k) = literal c k

binary : Code s -> (op : AluOp) -> {auto 0 two : aluArity op = 2} ->
         UOpId -> UOpId -> ST s UOpId
binary c op {two} x y = appendFreshPureST c.arena (word c) c.home [x,y] (InstAlu op) {arity = two}

advance : Code s -> Direction -> UOpId -> UOpId -> ST s UOpId
advance c Rising = binary c AluAdd
advance c Falling = binary c AluSub

select : Code s -> UOpId -> UOpId -> UOpId -> ST s UOpId
select c test x y = appendFreshPureST c.arena (word c) c.home [test,x,y] InstWhere

compareWords : Code s -> (op : AluOp) -> {auto 0 two : aluArity op = 2} ->
               UOpId -> UOpId -> ST s UOpId
compareWords c op {two} x y = appendFreshPureST c.arena TBool c.home [x,y] (InstAlu op) {arity = two}

asWord : Code s -> Signedness -> UOpId -> ST s UOpId
asWord c sign v = if sign == c.sign then pure v
  else appendFreshPureST c.arena (TInt c.width sign) c.home [v] (InstCast CastBitcast)

trips : Code s -> OrderedFold -> ST s UOpId
trips c f = do
  stop <- operand c f.bound
  let start = defId f.state.index.seed
      (lo,hi) = case f.direction of
        Rising => (start,stop)
        Falling => (stop,start)
  case f.endPoint of
    UntilEqual => binary c AluSub hi lo
    WhileEqual => select c !(compareWords c AluEq start stop) !(literal c 1) !(literal c 0)
    Exclusive s => do
      active <- case s of
        Signed => compareWords c AluSLt lo hi
        Unsigned => compareWords c AluULt lo hi
      select c active !(binary c AluSub hi lo) !(literal c 0)
    Inclusive s => do
      active <- case s of
        Signed => compareWords c AluSLe lo hi
        Unsigned => compareWords c AluULe lo hi
      last <- binary c AluAdd !(binary c AluSub hi lo) !(literal c 1)
      select c active last !(literal c 0)

-- Halve the even factor BEFORE the multiply. For n=2k the other
-- factor is n-1. For n=2k+1 it is n. The first factor is zero at n=0.
triangle : Code s -> UOpId -> ST s UOpId
triangle c n = do
  let u = { sign := Unsigned } c
  count <- asWord c Unsigned n
  one <- literal u 1
  k <- binary u AluShrU count one
  odd <- binary u AluAnd count one
  other <- binary u AluAdd !(binary u AluSub count one) odd
  asWord u c.sign !(binary u AluMul k other)

-- All powered lanes use the same remaining distance. A round consumes
-- its low bit, applies that power exactly when set and squares the map for
-- the next bit. The zero distance returns every original seed untouched.
applyAffine : Code s -> Affine UOpId -> UOpId -> ST s UOpId
applyAffine c f x = binary c AluAdd !(binary c AluMul f.scale x) f.bias

record Power where
  constructor Squared
  bit : UOpId
  count : BlockArg
  remaining : UOpId
  finish : RegionId

beginPower : Code s -> OrderedFold -> ST s Power
beginPower c f = do
  let a = c.arena
      u = {sign := Unsigned, home := f.header.rgnId} c
      b = {home := f.step.rgnId} u
  left <- freshArgST a (word u) Owned
  zero <- literal u 0
  more <- compareWords u AluNe left.argId zero
  finish <- allotST a.nextRgn
  putNodeST a (mkTermNode f.branch.nodeId u.home [more] (InstSwitch [(1,b.home)] finish)).node
  one <- literal b 1
  bit <- compareWords b AluNe !(binary b AluAnd left.argId one) zero
  rest <- binary b AluShrU left.argId one
  pure (Squared bit left rest finish)

record Solution where
  constructor Solved
  output : UOpId
  loop : List (BlockArg, UOpId, UOpId)

-- A scalar transfer x ↦ a*x+b squares to (a*a, a*b+b). All three
-- updates read the same old block arguments, including the old bias.
powerStep : Code s -> Power -> UOpId -> Affine Invariant -> RegionId -> ST s Solution
powerStep c p seed f r = do
  let fresh = freshArgST c.arena (word c) Owned
      b = {home := r} c
  x <- fresh
  a <- fresh
  k <- fresh
  let step = Transform a.argId k.argId
  x1 <- select b p.bit !(applyAffine b step x.argId) x.argId
  a1 <- binary b AluMul a.argId a.argId
  k1 <- applyAffine b step k.argId
  m <- operand c f.scale
  v <- operand c f.bias
  pure (Solved x.argId [(x,seed,x1),(a,m,a1),(k,v,k1)])

solve : Code s -> RegionId -> UOpId -> STRef s (Maybe UOpId) ->
        Maybe Power -> (Lane, Action) -> ST s (Maybe Solution)
solve c stepId n cached power (lane, change) = do
  let x = defId lane.seed
      done : UOpId -> ST s (Maybe Solution)
      done = \u => pure (Just (Solved u []))
  case change of
    ReplaceWith v => do
      any <- compareWords c AluNe n !(literal c 0)
      done !(select c any !(operand c v) x)
    Toggle v => do
      cond <- compareWords c AluNe !(binary c AluAnd n !(literal c 1)) !(literal c 0)
      done !(select c cond !(binary c AluXor x !(operand c v)) x)
    Accumulate dir series => do
      subtotal <- case series of
        Constant k => binary c AluMul n !(operand c k)
        Linear start sign k => do
          pairs <- case !(readSTRef cached) of
            Just v => pure v
            Nothing => do
              v <- triangle c n
              writeSTRef cached (Just v)
              pure v
          advance c sign !(binary c AluMul n start) !(binary c AluMul pairs !(operand c k))
      done !(advance c dir x subtotal)
    Repeat t => case power of
      Nothing => pure Nothing
      Just p => map Just (powerStep c p x t stepId)

-- Keep the false arm as a single observer with precisely the old header
-- binders. No descendant, lexical capture or ordered exit is duplicated.
-- Only first-order word actions can discard an iteration.
canClose : Width -> Signedness -> OrderedFold -> Bool
canClose w sign f =
  null f.step.stmts && null f.step.decls && finite w f &&
  all (independentValue . argTy) f.header.args &&
  all (\l => l.binder.argTy == TInt w sign) f.state.carried

realize : (c : Code s) -> (f : OrderedFold) -> (0 safe : So (canClose c.width c.sign f)) ->
          List (Lane, Action) -> ST s (Maybe FnGraph)
realize c f safe rows = do
  let a = c.arena
      h = f.header.rgnId
      e = f.observer.rgnId
      r = f.step.rgnId
  n <- trips c f
  index <- advance c f.direction (defId f.state.index.seed) n
  let powered = any (\(_, work) => case work of
        Repeat _ => True
        _ => False) rows
  power <- ifST powered (map Just (beginPower c f)) (pure Nothing)
  cached <- newSTRef Nothing
  Just solutions <- mapStrictST (solve c r n cached power) rows | Nothing => pure Nothing
  let env = foldl (\m, ((l,_),x) => SM.insert l.binder.argId x.output m)
                  (SM.insert f.state.index.binder.argId index f.state.captures) (zip rows solutions)
  Just finals <- pure (traverse (\v => SM.lookup v env) f.header.params) | Nothing => pure Nothing
  forEachST f.source.nodes (\v =>
    if v.nodeId == f.branch.nodeId || v.nodeId == f.step.term then
      unlessST powered (deleteNodeST a v.nodeId)
    else if v.home == r then deleteNodeST a v.nodeId
    else whenST (v.home == h) (putNodeST a (rehomeNode e v)))
  let arrive = \k, xs => putNodeST a (mkTermNode f.root.term c.home xs (InstJump k)).node
  case power of
    Nothing => do
      deleteRegionST a h
      deleteRegionST a r
      putRegionST a ({decls := [(0,e)]} f.root)
      arrive e finals
    Just p => do
      trip <- asWord c Unsigned n
      let state = (p.count,trip,p.remaining) :: concatMap (.loop) solutions
      putRegionST a ({decls := [(0,e),(0,h)]} f.root)
      putRegionST a ({args := map (\(v,_,_) => v) state} f.header)
      arrive h (map (\(_,v,_) => v) state)
      putNodeST a (mkTermNode f.step.term r (map (\(_,_,v) => v) state) (InstJump h)).node
      jump <- appendFreshTermST a p.finish finals (InstJump e)
      putRegionST a (MkRegionNode p.finish (Just h) RgnSwitchArm [] [] [] jump)
  putRegionST a ({parent := Just c.home, kind := RgnJoin, args := f.header.args} f.observer)
  map Just (freezeFnArenaST a)

closed : OrderedFold -> Maybe FnGraph
closed f = do
  TInt w sign <- pure f.state.index.binder.argTy | _ => Nothing
  Left safe <- pure (choose (canClose w sign f)) | Right _ => Nothing
  let slopes = differences f
  rows <- traverse (\l => map (l,) (action f slopes l)) f.state.carried
  runST (\s => do
    a <- loadFnArenaST {s} f.source
    realize (Emit a f.root.rgnId w sign) f safe rows)

-- Bind the final observer in the header, where shared expressions already
-- dominate both arms. The first false edge passes the seeds unchanged.
-- No expression, guard, drop or effect crosses the original branch.
serial : OrderedFold -> FnGraph
serial f = runST (\s => do
  let g = f.source
      h = f.header.rgnId
      e = f.observer.rgnId
      state = f.state.index :: f.state.carried
      resolve = \u => fromMaybe u (SM.lookup u f.state.captures)
      current = map binder state
  a <- loadFnArenaST {s} g
  arm <- allotST a.nextRgn
  finals <- mapListST (\b => (\u => {argId := u} b) <$> allotST a.nextNode) current
  let exit = SM.fromList (zip (map argId current) (map argId finals))
      observe = \u => fromMaybe (resolve u) (SM.lookup u exit)
  forEachST g.nodes (\n =>
    if n.nodeId == f.root.term then putNodeST a (mkTermNode n.nodeId n.home (map (defId . seed) state) (InstJump h)).node
    else if n.nodeId == f.step.term then putNodeST a (mkTermNode n.nodeId n.home (map (\l => resolve (defId l.update)) state) (InstJump h)).node
    else if n.nodeId == f.branch.nodeId then putNodeST a (mapNodeRegions (\r => if r == e then arm else r) n)
    else putNodeST a (withNodeSrc n (remapSrc (if n.home == h || n.home == f.step.rgnId then resolve else observe) n.src)))
  putRegionST a ({ args := current, decls := [(0, e)] } f.header)
  putRegionST a ({ kind := RgnJoin, args := finals } f.observer)
  jump <- appendFreshTermST a arm (map argId current) (InstJump e)
  putRegionST a (MkRegionNode arm (Just h) RgnSwitchArm [] [] [] jump)
  freezeFnArenaST a)

-- A half-open traversal with no carried state and a single raw store has
-- the narrower Range ABI, provided every caller actually supplies zero.
storeRange : (UOpId -> Maybe UOpNode) -> OrderedFold -> Maybe FnGraph
storeRange fetch f = do
  Exclusive Signed <- pure f.endPoint | _ => Nothing
  Rising <- pure f.direction | _ => Nothing
  Input upper <- pure f.bound | _ => Nothing
  _ <- guard (null f.state.carried && f.state.index.binder.argTy == TInt W64 Signed)
  let fg = f.source
      headId = f.header.rgnId
      root = f.root
      step = f.step
      bodyId = step.rgnId
      done = f.observer
      exitId = done.rgnId
      iv = f.state.index.binder.argId
      next = defId f.state.index.update
      subst = \u => fromMaybe u (SM.lookup u f.state.captures)
  [write] <- pure step.stmts | _ => Nothing
  store <- fetch write
  (InstStore, [dest, at, _]) <- pure (store.instr, store.src) | _ => Nothing
  _ <- guard (at == iv)
  (_, output) <- SM.lookup dest f.state.captures >>= parameterAt root
  TIOArray _ <- pure output.argTy | _ => Nothing
  let covered : UOpNode -> Bool
      covered n =
        if n.home == headId then elem n.nodeId (f.branch.nodeId :: f.branch.src)
        else if any (\u => elem u n.src) (f.branch.src ++ [f.branch.nodeId, root.term, step.term]) then False
        else if n.home == bodyId then elem n.nodeId [write, step.term] || (case n.instr of
          InstConst _ => True
          InstWhere => True
          InstAlu op => not (aluRequiresNonZero op)
          InstCast c => not (castNeedsGuard c n.ty)
          _ => False)
        else not (elem iv n.src)
  _ <- guard (all covered fg.nodes)
  let dead = foldl (\gone, u => if any (\n => elem u n.src && not (elem n.nodeId gone)) fg.nodes then gone else u :: gone)
                   [step.term] [next, f.one]
  pure $ runST (\s => do
    a <- loadFnArenaST {s} fg
    decl <- allotST a.nextNode
    forEachST fg.nodes (\n =>
      if n.nodeId == root.term then putNodeST a (mkPureNode root.term TUnit bodyId [] (InstConst CUnit)).node
      else if n.nodeId == step.term then putNodeST a (mkTermNode step.term bodyId [root.term] InstReturn).node
      else if n.home == headId || elem n.nodeId dead then deleteNodeST a n.nodeId
      else putNodeST a (relabelNode n.nodeId (if n.home == exitId then fg.root else n.home) n (remapSrc subst n.src)))
    deleteRegionST a headId
    deleteRegionST a exitId
    putRegionST a (insertBindings ({ stmts := done.stmts, decls := done.decls, term := done.term } root) (decl :: done.stmts))
    putRegionST a ({ parent := Just fg.root, kind := RgnRangeBody, args := [{argMode := Borrow} f.state.index.binder] } step)
    forEachST fg.regions (\r => whenST (r.parent == Just exitId) (putRegionST a ({ parent := Just fg.root } r)))
    ignore (appendCheckedNodeST a (mkStmtNode decl TUnit fg.root [upper] (InstRange AxisLoop bodyId)))
    freezeFnArenaST a)

-- Only a private function reached exclusively at index zero can discard
-- its incoming index. One unknown call site withdraws that permission.
Origins : Type
Origins = SM.SortedMap FnId (Nat, Bool)

recordStart : {0 ph : Phase} -> {0 ds : Declarations} ->
              CheckedBody ph ds -> Origins -> UOpNode -> Origins
recordStart callerCb plans call = case call.instr of
  InstCall fn _ => enter fn
  InstTailCall fn _ => enter fn
  _ => plans
  where
    enter : FnId -> Origins
    enter fn = case SM.lookup fn plans of
      Nothing => plans
      Just (i, reached) =>
        let start = snd (selectInput i call.src) >>= bodyNode callerCb
        in case map (.instr) start of
             Just (InstConst (CBits W64 Signed 0)) =>
               if reached || fn == (checkedGraph callerCb).fnId then plans else SM.insert fn (i, True) plans
             _ => SM.delete fn plans

-- The ordered realization works for arbitrary starts on every target.
-- Only inspect other functions if we can actually use a zero-based range.
ranges : {0 ph : Phase} -> {0 imports : RustRegistry} -> (m : UIRModule) ->
         LinkedProof ph imports m -> List OrderedFold -> Origins
ranges m linked folds = scan (SM.fromList (mapMaybe store folds)) (linkedBodies linked)
  where
    store : OrderedFold -> Maybe (FnId, Nat, Bool)
    store f = do
      [write] <- pure f.step.stmts | _ => Nothing
      _ <- guard (not (exposedRoot m.roots f.source) && null f.state.carried)
      cb <- linkedBody linked f.source.fnId
      Just InstStore <- pure (map (.instr) (bodyNode cb write)) | _ => Nothing
      (i, _) <- parameterAt f.root (defId f.state.index.seed)
      pure (f.source.fnId, i, False)

    scan : Origins -> List (CheckedBody ph (linkedDeclarations linked)) -> Origins
    scan acc [] = acc
    scan acc (cb :: cbs) = if null acc then acc else scan (foldl (recordStart cb) acc (checkedGraph cb).nodes) cbs

realizeFold : {0 ph : Phase} -> {0 ds : Declarations} ->
              CheckedBody ph ds -> Origins -> OrderedFold -> FnGraph
realizeFold cb starts plan =
  case SM.lookup plan.source.fnId starts >>= (\(_, enabled) => if enabled then storeRange (bodyNode cb) plan else Nothing) of
    Just r => r
    Nothing => fromMaybe (serial plan) (closed plan)

export
lowerCountedLoops : (layouts : LayoutTable) -> (m : UIRModule) ->
                    (linked : LinkedProof PhPostTRMC imports m) ->
                    Either VerifyError (outFns : List FnGraph ** DeltaRow m.fns outFns)
lowerCountedLoops layouts m linked = case mapMaybe (orderedFold layouts) (linkedBodies linked) of
  [] => Right (m.fns ** identityDelta m.fns)
  folds =>
    let b = hwBackend layouts.target
        starts = if b == BackendCpu || b == BackendWasm64 then ranges m linked folds else SM.empty
        jobs = SM.fromList (map (\f => (f.source.fnId, f)) folds)
    in replace {p = \fs => Either VerifyError (outFns : List FnGraph ** DeltaRow fs outFns)}
               (linkedBodiesGraphs linked)
               (walk starts jobs (linkedBodies linked))
  where
    walk : Origins -> SM.SortedMap FnId OrderedFold ->
           (cbs : List (CheckedBody PhPostTRMC (linkedDeclarations linked))) ->
           Either VerifyError (outFns : List FnGraph ** DeltaRow (map UOp.Arena.Body.checkedGraph cbs) outFns)
    walk _ _ [] = Right ([] ** DeltaNil)
    walk starts jobs (cb :: cbs) = do
      (ys ** tl) <- walk starts jobs cbs
      case SM.lookup (checkedGraph cb).fnId jobs of
        Nothing => Right (checkedGraph cb :: ys ** DeltaKeep tl)
        Just plan =>
          let g = realizeFold cb starts plan in
          case sameSignatureDec g (checkedGraph cb) of
            Yes _ => Right (g :: ys ** DeltaReplace tl)
            No _  => Left (ErrInFunction (checkedGraph cb).fnName (ErrBadRootRegion g.root))
