-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A read may lend its owner until a scalar result comes back. Keep the
||| original argument itself as the successor, without opening a product.
module UOp.Pass.DirectResult.Owner

import Data.List
import Data.DPair
import Data.List1
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Literal
import UOp.Op
import UOp.Pass.Carrier
import UOp.Pass.Dce
import UOp.Pass.ExpandReuse
import UOp.Pass.Graph
import UOp.Pass.STTables
import UOp.Types
import UOp.Switch

%default total

-- A read returns one scalar and its unchanged owner. Both paths use the
-- sole constructor of the product. Only the owner may carry a credit.
public export
record ReadPort where
  constructor Reads
  result : Nat
  scalar : Ty
  parent : Nat
  ordinal : Nat
  formal : UOpId

-- The nested case returns all sibling projections in order with the
-- original child in its original slot. No field inherits its parent's mode.
public export
record Receiver where
  constructor AtConsumer
  callee : FnId
  site : UOpId
  blame : Maybe Loc
  ordinal : Nat

public export
data ReadUse = Forwarded | Through Nat Nat Nat Receiver | Unpack Receiver

callLoc : UOpNode -> Maybe Loc
callLoc n = case n.instr of
  InstCall _ l => l
  InstTailCall _ l => l
  _ => Nothing

consumer : UOpNode -> FnId -> Receiver
consumer n fn = AtConsumer fn n.nodeId (callLoc n) (minus (length n.src) 1)

public export
record OwnerTransfer where
  constructor Lend
  caller : FnId
  site : UOpId
  worker : FnId
  source : UOpId
  blame : Maybe Loc
  port : ReadPort
  use : ReadUse

record Body where
  constructor IndexedBody
  node : UOpId -> Maybe UOpNode
  users : UOpId -> List UOpNode
  blocks : RegionId -> Maybe RegionNode
  next : UOpId -> Maybe UOpId

index : FnGraph -> Body
index f =
  let nodes = SM.fromList (map (\n => (n.nodeId,n)) f.nodes)
      uses = foldl (\m, n => foldl (\m, u => SM.insertWith (++) u [n] m) m n.src) SM.empty f.nodes
      regions = SM.fromList (map (\r => (r.rgnId,r)) f.regions)
      after = SM.fromList (concatMap (\r => zip r.stmts (drop 1 r.stmts ++ [r.term])) f.regions)
  in IndexedBody (flip SM.lookup nodes) (\u => fromMaybe [] (SM.lookup u uses)) (flip SM.lookup regions) (flip SM.lookup after)

readPort : ConstructorRows -> FnGraph -> Maybe ReadPort
readPort rows f = do
  TSum pair <- pure f.retTy | _ => Nothing
  cs <- SM.lookup pair rows
  guard (slotCount cs == 1)
  [ty, TSum owner] <- slotAt 0 cs | _ => Nothing
  guard (isUnboxedScalar ty && not (isManagedTy ty) && ty /= TUnit)
  root <- fastRootRegion f
  [a] <- pure (filter (isJust . uniqueSumId) root.args) | _ => Nothing
  guard (a.argTy == TSum owner)
  (i,_) <- parameterAt root a.argId
  pure (Reads pair ty owner i a.argId)

-- A multi-constructor payload only identifies its parent under the same
-- discriminator. An SSA field type alone cannot establish the constructor.
matched : ConstructorRows -> Body -> ReadPort -> Nat -> RegionId -> Maybe ()
matched rows b p c r = do
  cs <- SM.lookup p.parent rows
  if slotCount cs == 1 then guard (c == 0) else do
    arm <- b.blocks r
    parent <- arm.parent >>= b.blocks
    term <- b.node parent.term
    (InstSwitch arms def,[tag]) <- pure (term.instr,term.src) | _ => Nothing
    n <- b.node tag
    guard (armCtor (slotCount cs) r arms def == Just c && n.instr == InstTag && n.src == [p.formal])

unpack : ReadPort -> FnGraph -> Maybe (UOpId, UOpId)
unpack p g = do
  root <- fastRootRegion g
  MkBlockArg pair (TSum sid) Unique <- last' root.args | _ => Nothing
  x :: v :: _ <- pure root.stmts | _ => Nothing
  let b = index g
  left <- b.node x
  right <- b.node v
  guard (sid == p.result && length (b.users pair) == 2 &&
         projection (Result left) == Just (pair,sid,0,0) &&
         projection (Result right) == Just (pair,sid,0,1))
  pure (x,v)

record Arm where
  constructor Done
  term : UOpNode
  discard : List UOpId
  uses : List OwnerTransfer
  retire : List FnId

record Reader where
  constructor Viewed
  port : ReadPort
  body : FnGraph
  repeatable : Bool
  uses : List OwnerTransfer
  retire : List FnId

Readers : Type
Readers = SM.SortedMap FnId Reader

record Context where
  constructor Scope
  original : UIRModule
  rows : ConstructorRows
  fn : FnId -> Maybe FnGraph
  privateFn : FnId -> Bool
  once : FnId -> Bool

actualOwner : ReadPort -> UOpNode -> Maybe UOpId
actualOwner p n = do
  owner <- getAt p.ordinal n.src
  guard (length (filter (== owner) n.src) == 1)
  pure owner

oneUse : Body -> UOpId -> Maybe UOpNode
oneUse b u = do
  [n] <- pure (b.users u) | _ => Nothing
  pure n

sameFields : Body -> ReadPort -> Nat -> List UOpId -> Maybe ()
sameFields b p c xs = () <$ foldlM exact 0 xs
  where
    exact : Nat -> UOpId -> Maybe Nat
    exact i u = do
      n <- b.node u
      guard (projection (Result n) == Just (p.formal,p.parent,c,i))
      pure (S i)

-- Only an original or reconstructed owner permits substitution. An exact
-- backing-store observation does not justify erasing a write or allocation.
data Outcome = SameInput UOpId UOpId | Reformed UOpId UOpId UOpId
             | Written UOpId | Allocated UOpId | Unclear | Raised UOpNode (List FnId)

outcome : Context -> Body -> ReadPort -> List UOpNode -> UOpNode -> Outcome
outcome env b p hazards t = fromMaybe Unclear $ case (t.instr,t.src) of
  (InstCrash _ _,_) => pure (Raised t [])
  (InstTailCall fn _,[]) => do
    cal <- env.fn fn
    [crash] <- pure cal.nodes | _ => Nothing
    (True,InstCrash cause at,[]) <- pure (env.privateFn fn,crash.instr,crash.src) | _ => Nothing
    pure (Raised (mkTermNode t.nodeId t.home [] (InstCrash cause at)).node (if env.once fn then [fn] else []))
  (InstReturn,[out]) => do
    _ <- oneUse b out
    pair <- b.node out
    (InstCon sid 0 FreshCell,[x,v]) <- pure (pair.instr,pair.src) | _ => Nothing
    guard (sid == p.result)
    if v == p.formal then SameInput out x <$ guard (null hazards) else do
      shell <- b.node v
      InstCon parent c FreshCell <- pure shell.instr | _ => Nothing
      guard (parent == p.parent && not (null shell.src))
      _ <- oneUse b v
      matched env.rows b p c shell.home
      case hazards of
        [n] => do
          guard (n.home == t.home)
          case (n.instr,n.src) of
            (InstAlloc _,_) => Allocated n.nodeId <$ guard (elem n.nodeId shell.src)
            _ => do
              addr :: _ <- pure n.src | _ => Nothing
              guard (elem n.op [OpStore,OpExchange] && elem addr shell.src)
              Written addr <$ sameFields b p c shell.src
        [] => Reformed out x v <$ sameFields b p c shell.src
        _ => Nothing
  _ => Nothing

-- The call and the case worker use different local definition spaces.
-- Bind the latter's formals once, substituting the old child for its
-- successor and checking each projection against the caller's input.
wrap : Context -> FnGraph -> Body -> ReadPort -> UOpNode -> FnGraph ->
       UOpNode -> ReadPort -> Maybe Arm
wrap env f b p tail g site q = do
  [r] <- pure g.regions | _ => Nothing
  guard (env.once g.fnId && length r.stmts == 4 && length g.nodes == 5)
  (x,v) <- unpack q g
  let out = index g
  ret <- out.node r.term
  (InstReturn,[pair]) <- pure (ret.instr,ret.src) | _ => Nothing
  product <- out.node pair
  (InstCon sid 0 FreshCell,[value,shell]) <- pure (product.instr,product.src) | _ => Nothing
  guard (value == x && sid == p.result && p.scalar == q.scalar)
  con <- out.node shell
  InstCon parent c FreshCell <- pure con.instr | _ => Nothing
  guard (parent == p.parent)
  matched env.rows b p c tail.home
  let refs = SM.fromList (zip r.params tail.src)
      field : UOpId -> Maybe UOpId
      field u = if u == v then actualOwner q site else SM.lookup u refs
  inputs <- traverse field con.src
  sameFields b p c inputs
  i <- findStmtIdx v con.src
  owner <- getAt i inputs
  InstCall fn loc <- pure site.instr | _ => Nothing
  let step = Lend f.fnId site.nodeId fn owner loc q (Through parent c i (consumer tail g.fnId))
  pure (Done (mkTermNode tail.nodeId tail.home [site.nodeId] InstReturn).node [] [step] [g.fnId])

-- Provisional ports in this component are usable only as direct tail
-- transfers. An ordinary call requires a previously established summary.
Ports : Type
Ports = SM.SortedMap FnId ReadPort

exit : Context -> Readers -> Ports -> FnGraph -> Body -> ReadPort -> List UOpNode -> UOpNode -> Maybe Arm
exit env readers here f b p hazards t = case (t.instr,t.src) of
  (InstTailCall fn loc,u :: us) => case SM.lookup fn here <|> map (.port) (SM.lookup fn readers) of
    Just child => do
      guard (child.result == p.result && actualOwner child t == Just p.formal)
      pure (Done t [] [Lend f.fnId t.nodeId fn p.formal loc child Forwarded] [])
    Nothing => do
      cal <- env.fn fn
      v <- last' (u :: us)
      _ <- oneUse b v
      site <- b.node v
      InstCall fn _ <- pure site.instr | _ => Nothing
      child <- SM.lookup fn readers
      wrap env f b p t cal site child.port
  _ => case outcome env b p hazards t of
    SameInput out x => pure (result x [out])
    Reformed out x v => pure (result x [out,v])
    Raised term retire => pure (Done term [] [] retire)
    _ => Nothing
  where
    result : UOpId -> List UOpId -> Arm
    result x ds = Done (mkTermNode t.nodeId t.home [x] InstReturn).node ds [] []

-- The index conversion, its guards, observations and all branches remain
-- scheduled. No outgoing call is implicit in the scalar result.
permitted : UOpNode -> Bool
permitted n = case n.instr of
  InstExtCall (BuiltinCall s) =>
    let e = builtinExtSym s in canEliminate e.effects && not e.allocates && elem e.mem [MemNone, MemRead]
  InstLoad => isUnboxedScalar n.ty && not (isManagedTy n.ty)
  InstCon _ _ StaticCell => True
  InstCon _ _ FreshCell => True
  _ => elem n.op [OpConst,OpAlu,OpCast,OpWhere,OpField,OpTag,OpGuard,OpSwitch,
                  OpCall,OpTailCall,OpJump,OpCrash,OpReturn]

readBody : Context -> Readers -> Ports -> (FnGraph,ReadPort) -> Maybe Reader
readBody env ready here (f,p) = do
  guard (all (\r => elem r.kind [RgnFnBody,RgnJoin,RgnSwitchArm]) f.regions)
  let b = index f
      hazards = filter (not . permitted) f.nodes
      ends = filter (\n => elem n.op [OpReturn,OpTailCall,OpCrash]) f.nodes
  arms <- traverse (exit env ready here f b p hazards) ends
  guard (null hazards)
  let dropped = SS.fromList (concatMap (.discard) arms)
      terms = SM.fromList (map (\a => (a.term.nodeId,a.term)) arms)
      edges = concatMap (.uses) arms
      retired = concatMap (.retire) arms
      sources = SS.fromList (map (.site) edges)
      covered : UOpNode -> Bool
      covered n = case n.instr of
        InstCon _ _ FreshCell => SS.contains n.nodeId dropped
        InstCall _ _ => SS.contains n.nodeId sources
        _ => True
  guard (not (null ends) && all covered f.nodes && (not (null edges) || not (null dropped)))
  let fix : UOpNode -> UOpNode
      fix n = case n.instr of
        InstCall k loc => allocatedNode n.nodeId p.scalar n.home n.src (InstCall k loc)
        _ => fromMaybe n (SM.lookup n.nodeId terms)
      bind : RegionNode -> RegionNode
      bind r = if r.rgnId == f.root then {args $= setNth p.ordinal (MkBlockArg p.formal (TSum p.parent) Borrow)} r else r
      body = compactInline ({retTy := p.scalar, nodes $= map fix, regions $= map bind} f)
  let stable = all (\e => maybe False (.repeatable) (SM.lookup e.worker ready)) edges
  pure (Viewed p body stable edges retired)

-- Keep both source positions intact. The old projections turn into the
-- scalar and owner formals at the point where the result used to arrive.
connect : Context -> Readers -> FnGraph -> Body -> UOpNode -> ReadPort -> Maybe OwnerTransfer
connect env readers f b n p = do
  InstCall k loc <- pure n.instr | _ => Nothing
  owner <- actualOwner p n
  use <- oneUse b n.nodeId
  guard (b.next n.nodeId == Just use.nodeId)
  ct <- directCall use
  guard (n.home == use.home && env.once ct.callee && isNothing (SM.lookup ct.callee readers) &&
         last' use.src == Just n.nodeId && not (elem owner use.src))
  cal <- env.fn ct.callee
  _ <- unpack p cal
  guard (not (any (\nd => maybe False ((== ct.callee) . (.callee)) (directCall nd)) cal.nodes))
  pure (Lend f.fnId n.nodeId k owner loc p (Unpack (consumer use ct.callee)))

replaceUses : List OwnerTransfer -> FnGraph -> FnGraph
replaceUses es f =
  let edge : OwnerTransfer -> Maybe (UOpId, (FnId,UOpId))
      edge e = case e.use of
        Unpack c => Just (c.site,c.callee,e.source)
        _ => Nothing
      redirects = SM.fromList (mapMaybe edge es)
      reads = SM.fromList (map (\e => (e.site,e)) es)
      visit : UOpNode -> UOpNode
      visit n = case SM.lookup n.nodeId reads of
        Just e => allocatedNode n.nodeId e.port.scalar n.home n.src (InstCall e.worker e.blame)
        Nothing => case SM.lookup n.nodeId redirects of
          Just (k,owner) => retargetCall n k (n.src ++ [owner])
          Nothing => n
  in {nodes $= map visit} f

receive : ReadPort -> FnGraph -> Maybe FnGraph
receive p f = do
  (value,owner) <- unpack p f
  let keep : UOpId -> Bool
      keep u = u /= value && u /= owner
      change : RegionNode -> RegionNode
      change r = if r.rgnId == f.root
        then { args $= \xs => take (minus (length xs) 1) xs ++
                  [MkBlockArg value p.scalar Owned, MkBlockArg owner (TSum p.parent) Unique] }
             (retainBindings r (filter keep r.stmts))
        else r
  pure (normalizeDenseIds ({nodes $= filter (keep . (.nodeId)), regions $= map change} f))

Bodies : Type
Bodies = SM.SortedMap FnId FnGraph

context : Demands -> (FnId -> Bool) -> Context
context d excluded =
  let fs = factsFrom Nothing d.demandProgram.nextFn (map (\f => (f.fnId,Just f)) d.demandProgram.fns)
      eligible : FnId -> Bool
      eligible fn = not (excluded fn) && canStripParams d fn
  in Scope d.demandProgram (constructorRows d.demandProgram.sums) (factAt fs) eligible
           (\fn => eligible fn && externalCalls d fn == 1)

-- Internal edges preserve the formal exactly. Every ordinary exit must
-- agree, and a cycle with no grounded success cannot justify itself.
analyse : Context -> Readers -> List FnId -> Readers
analyse env seen keys = fromMaybe seen $ do
  members <- traverse eligible keys
  let here = SM.fromList (map (\(f,p) => (f.fnId,p)) members)
  rows <- traverse (readBody env seen here) members
  guard (any anchored rows)
  pure (foldl (\m,r => SM.insert r.body.fnId r m) seen rows)
  where
    eligible : FnId -> Maybe (FnGraph,ReadPort)
    eligible k = do
      guard (env.privateFn k)
      f <- env.fn k
      p <- readPort env.rows f
      guard (not (isGpuKernelFn f))
      pure (f,p)
    anchored : Reader -> Bool
    anchored row = any ((== OpReturn) . (.op)) row.body.nodes ||
                   any (\e => isJust (SM.lookup e.worker seen)) row.uses

consumers : Context -> Readers -> FnGraph -> List OwnerTransfer
consumers env seen f =
  let candidate : UOpNode -> Maybe (UOpNode, ReadPort)
      candidate n = do
        InstCall k _ <- pure n.instr | _ => Nothing
        row <- SM.lookup k seen
        pure (n,row.port)
  in if isJust (SM.lookup f.fnId seen) then [] else
       case mapMaybe candidate f.nodes of
         [] => []
         xs => if isGpuKernelFn f then [] else mapMaybe (uncurry (connect env seen f (index f))) xs

-- The demand census excludes self calls. Independent receipt comparison
-- still covers their actual operands, blame locations and multiplicity.
external : List OwnerTransfer -> SM.SortedMap FnId Nat
external = foldl (\m,e => if e.worker == e.caller then m else SM.insertWith (+) e.worker 1 m) SM.empty

-- Each unchanged worker ABI protects the whole connected family. Removing
-- just one side of a tail call would silently change its result contract.
complete : Demands -> Readers -> List OwnerTransfer -> Readers
complete d seen outside =
  let inner = concatMap (.uses) (SM.values seen)
      count = external (inner ++ outside)
      partials = filter (\k => SM.lookup k count /= Just (externalCalls d k)) (SM.keys seen)
  in if null partials then seen else runST (\s => do
       let links = foldl (\m,e => SM.insertWith (++) e.worker [e.caller]
                                  (SM.insertWith (++) e.caller [e.worker] m)) SM.empty inner
       Right blocked <- visitOnceCheckedST {s} d.demandProgram.nextFn partials
                         (\k => pure (fromMaybe [] (SM.lookup k links)))
         | Left _ => pure SM.empty
       kept <- filterListST (map not . memberVisited blocked . fst) (SM.toList seen)
       pure (SM.fromList kept))

-- The scalar and unchanged owner at a verified consumer boundary.
record Observation where
  constructor Observed
  callee : FnId
  ty : Ty
  arguments : List UOpId
  receiver : FnId
  actuals : List UOpId
  value : UOpId
  origin : UOpId -> Maybe UOpNode

-- A parameter denotes the initial caller's binding, never an unqualified
-- number from a second function. Equal literal indices need no binder.
data Origin = Here UOpId | Literal ConstVal

Eq Origin where
  Here x == Here y = x == y
  Literal x == Literal y = x == y
  _ == _ = False

Bindings : Type
Bindings = SM.SortedMap UOpId Origin

record Lookup where
  constructor Inquiry
  reader : FnId
  args : List Origin
  ty : Ty

record Prefix where
  constructor Walk
  query : Lookup
  bindings : Bindings
  result : UOpId

key : (UOpId -> Maybe UOpNode) -> (UOpId -> Maybe Origin) -> UOpId -> Maybe Origin
key node ref x = case node x of
  Just n => case n.instr of
    InstConst c => Just (Literal c)
    _ => ref x
  Nothing => ref x

attach : FnGraph -> List UOpId -> (UOpId -> Maybe Origin) -> Maybe Bindings
attach f xs ref = do
  r <- fastRootRegion f
  guard (length xs == length r.params)
  pure (SM.fromList (mapMaybe (\(u,v) => (u,) <$> ref v) (zip r.params xs)))

begin : FnGraph -> Observation -> Maybe Prefix
begin f e = do
  let read = key e.origin (Just . Here)
  args <- traverse read e.arguments
  refs <- attach f e.actuals read
  i <- findStmtIdx e.value e.actuals
  root <- fastRootRegion f
  u <- getAt i root.params
  pure (Walk (Inquiry e.callee args e.ty) refs u)

-- Versions are delimited by effects, not by a comparison of addresses.
-- In particular, no stores, growth, reference operations or opaque calls.
clean : (FnId -> Bool) -> UOpNode -> Bool
clean certified n = case n.instr of
  InstCall fn _ => certified fn
  InstExtCall (BuiltinCall s) =>
    let e = builtinExtSym s in canEliminate e.effects && not e.allocates && elem e.mem [MemNone, MemRead]
  InstCon _ _ StaticCell => True
  _ => elem n.op [OpConst,OpAlu,OpCast,OpWhere,OpField,OpTag,OpGuard,
                  OpJump,OpReturn,OpSwitch,OpCrash]

record Path where
  constructor At
  body : FnGraph
  node : UOpId -> Maybe UOpNode
  incoming : Prefix

noWrite : (FnId -> Bool) -> Path -> UOpNode -> Bool
noWrite read path site = fromMaybe False $ do
  let f = path.body
      ok = clean read
      closed : UOpId -> Bool
      closed u = maybe False ok (path.node u)
  r <- lookupRegion site.home f.regions
  root <- fastRootRegion f
  guard (all (\g => elem g.kind [RgnFnBody,RgnSwitchArm,RgnJoin]) f.regions)
  let before = all closed (takeWhile (/= site.nodeId) r.stmts)
  if r.rgnId == f.root then pure before
    else if r.kind == RgnSwitchArm && r.parent == Just f.root
     then pure (all closed root.stmts && before)
     else pure (all (\n => n.nodeId == site.nodeId || ok n) f.nodes)

-- A comparison on a later path may identify the returning arm of an
-- earlier checked reader. Compare the complete scalar expression; a tag
-- alone cannot identify a data value or its address.
Test : Type
Test = (Instruction, Instruction, List Origin, Origin)

testOf : (UOpId -> Maybe UOpNode) -> (UOpId -> Maybe Origin) -> UOpId -> Maybe Test
testOf node ref u = do
  c <- node u
  (InstAlu _,[e,v]) <- pure (c.instr,c.src) | _ => Nothing
  guard (c.ty == TBool)
  n <- node e
  InstExtCall (BuiltinCall _) <- pure n.instr | _ => Nothing
  guard (clean (const False) n)
  xs <- traverse ref n.src
  k <- ref v
  pure (c.instr,n.instr,xs,k)

-- The success arm of a short-circuit conjunction still implies the
-- first operand, even when the other operand has no useful summary.
required : Path -> UOpNode -> Maybe Test
required path site = do
  r <- lookupRegion site.home path.body.regions
  guard (r.kind == RgnSwitchArm)
  parent <- r.parent >>= flip lookupRegion path.body.regions
  t <- path.node parent.term
  (InstSwitch arms d,[u]) <- pure (t.instr,t.src) | _ => Nothing
  guard (dispatch 1 arms d == r.rgnId && dispatch 0 arms d /= r.rgnId)
  check <- path.node u
  guard (check.ty == TBool)
  let test = testOf path.node (key path.node (flip SM.lookup path.incoming.bindings))
  case (check.instr, check.src) of
    (InstWhere,[a,_,b]) => if a == b then test a else Nothing
    _ => test u

data Known = Value Origin | Constructor Nat

exact : Known -> Maybe Origin
exact (Value a) = Just a
exact _ = Nothing

discriminator : Known -> Maybe Nat
discriminator (Constructor c) = Just c
discriminator (Value (Literal (CAtom _ c))) = Just c
discriminator _ = Nothing

-- Region values descend only through the edge actually selected. The
-- exiting call returned, so a direct crash cannot be that edge.
continueAt : Test -> FnGraph -> List Known -> Maybe (FnId, List Known)
continueAt test f actuals = do
  root <- fastRootRegion f
  let ns = SM.fromList (map (\n => (n.nodeId,n)) f.nodes)
      rs = SM.fromList (map (\r => (r.rgnId,r)) f.regions)
      node = flip SM.lookup ns
      crash : RegionId -> Bool
      crash r = maybe False ((== OpCrash) . (.op)) (SM.lookup r rs >>= node . (.term))
  runST (\s => do
    refs <- newSTRef {s} (SM.fromList (zip root.params actuals))
    out <- newSTRef Nothing
    Right _ <- visitOnceCheckedST (regionCapacity f) [f.root] (\rid => do
      Just r <- pure (SM.lookup rid rs) | Nothing => pure []
      Just t <- pure (node r.term) | Nothing => pure []
      env <- readSTRef refs
      let known : UOpId -> Maybe Known
          known u = case node u of
            Just n => case n.instr of
              InstConst v => Just (Value (Literal v))
              InstCon _ c _ => Just (Constructor c)
              _ => Nothing
            Nothing => SM.lookup u env
          ref = (>>= exact) . known
          select : UOpId -> Maybe Integer
          select u = case node u of
            Just n => case (n.instr,n.src) of
              (InstTag,[v]) => do
                let arm = do
                      w <- node v
                      (InstWhere,[c,x,_]) <- pure (w.instr,w.src) | _ => Nothing
                      guard (testOf node ref c == Just test)
                      known x
                cast <$> ((known v <|> arm) >>= discriminator)
              _ => Nothing
            Nothing => do
              Literal c <- ref u | _ => Nothing
              switchKey c
      case (t.instr,t.src) of
        (InstTailCall k _,xs) => writeSTRef out (map (k,) (traverse known xs)) $> []
        (InstJump next,xs) => do
          Just g <- pure (SM.lookup next rs) | Nothing => pure []
          Just vs <- pure (traverse known xs) | Nothing => pure []
          writeSTRef refs (SM.mergeLeft (SM.fromList (zip g.params vs)) env) $> [next]
        (InstSwitch arms d,[u]) => case select u of
          Just k => pure [dispatch k arms d]
          Nothing => case filter (not . crash) (d :: map snd arms) of
            [r] => pure [r]
            _ => pure []
        _ => pure [])
      | Left _ => pure Nothing
    readSTRef out)

findRead : (FnId -> Bool) -> Path -> Maybe UOpNode
findRead read path = do
  let p = path.incoming
      ref = key path.node (flip SM.lookup p.bindings)
      matches : UOpNode -> Bool
      matches n = case n.instr of
        InstCall k _ => k == p.query.reader && n.ty == p.query.ty &&
                        traverse ref n.src == Just p.query.args
        _ => False
  site <- find matches path.body.nodes
  guard (noWrite read path site)
  pure site

-- One continuation of the read-only prefix. An additional direct call is
-- a boundary. Its own prefix can still be eligible.
nextCall : (FnId -> Bool) -> Path -> Maybe (UOpNode,FnId)
nextCall read path = do
  let others = mapMaybe (\n => case n.instr of
                          InstCall k _ => if read k then Nothing else Just (n,k)
                          _ => Nothing) path.body.nodes
      tails = mapMaybe (\n => case n.instr of
                         InstTailCall k _ => Just (n,k)
                         _ => Nothing) path.body.nodes
  [(n,k)] <- pure (if null others then tails else others) | _ => Nothing
  guard (not (read k) && noWrite read path n)
  pure (n,k)

replaceRead : FnGraph -> UOpId -> UOpId -> FnGraph
replaceRead f site value =
  let bind : UOpNode -> UOpNode
      bind n = withNodeSrc n (remapSrc (\u => if u == site then value else u) n.src)
      keep : RegionNode -> RegionNode
      keep r = retainBindings r (filter (/= site) r.stmts)
  in normalizeDenseIds ({nodes $= map bind . filter ((/= site) . (.nodeId)), regions $= map keep} f)

record Change where
  constructor Versions
  bodies : Bodies
  next : Bound Functions
  labels : SS.SortedSet String
  added : List (FnId,FnGraph)

record Work where
  constructor Follow
  original : FnId
  current : FnGraph
  facts : Prefix
  changes : Change

save : FnGraph -> Work -> Change
save f w = if w.original == f.fnId
  then {bodies $= SM.insert f.fnId f} w.changes
  else {added $= ((w.original,f) ::)} w.changes

-- A function entered elsewhere keeps its original definition. Only the
-- version reached on this path receives the extra scalar, and so do the
-- private continuations below it that would otherwise have two callers.
specialize : FnGraph -> Work -> (FnGraph, Change)
specialize g w =
  let (k,end) = allot w.changes.next
      label = freshLabel w.changes.labels (g.fnName ++ "__observed")
  in ({fnId := k, fnName := label} g,
      {next := end, labels $= SS.insert label} w.changes)

extend : (FnId -> Bool) -> Work -> Path -> UOpNode -> FnGraph -> Maybe Work
extend once w path edge g = do
  let p = path.incoming
  root <- fastRootRegion g
  refs <- attach g edge.src (key path.node (flip SM.lookup p.bindings))
  let existing = findStmtIdx p.result edge.src >>= flip getAt root.params
      single = w.original == w.current.fnId && once g.fnId &&
               not (any (\n => map (.callee) (directCall n) == Just g.fnId) g.nodes)
      (dest, edits) = if single then (g,w.changes) else specialize g w
      (carry,body,args) = case existing of
        Just u => (u,dest,edge.src)
        Nothing =>
          let a = fst (allot (definitionCapacity g))
              withArg : RegionNode -> RegionNode
              withArg r = if r.rgnId /= g.root then r else {args $= (++ [MkBlockArg a p.query.ty Owned])} r
          in (a,{regions $= map withArg} dest,edge.src ++ [p.result])
      change : UOpNode -> UOpNode
      change n = if n.nodeId == edge.nodeId then retargetCall n body.fnId args else n
      redirect : FnGraph
      redirect = {nodes $= map change} w.current
  pure (Follow g.fnId body (Walk p.query refs carry) (save redirect ({changes := edits} w)))

-- Follow the observed path and the reader it implies on a single
-- frontier. Shared wrappers can be refined only by their first caller.
data Task = Seek Work | Narrow Test (List Known) Work Path UOpNode FnGraph

-- Each original body can be claimed once. Its private copy may participate
-- in a cycle, but at most one copy of that original can be committed.
reuseObservations : UIRModule -> (FnId -> Bool) -> (FnId -> Bool) ->
                    (FnId -> Bool) -> (FnId -> Maybe FnGraph) ->
                    SM.SortedMap FnId FnGraph -> (FnId -> Bool) -> List Observation -> (SM.SortedMap FnId FnGraph, List (FnId,FnGraph))
reuseObservations m eligible once read findFn bodies loops [] = (bodies,[])
reuseObservations m eligible once read findFn bodies loops starts = runST (\s => do
  let seeds = SM.fromList (map (\e => (e.receiver,e)) starts)
      first = Versions bodies m.nextFn (SS.fromList (map (.fnName) m.fns)) []
      lookupFn : FnId -> Maybe FnGraph
      lookupFn k = do
        guard (eligible k)
        f <- SM.lookup k bodies <|> findFn k
        guard (not (isGpuKernelFn f))
        pure f
  active <- newSTBitSet {s} m.nextFn
  pending <- newSTRef {s} (the (Maybe (FnId,Task)) Nothing)
  committed <- newSTRef first
  let send : FnId -> Task -> ST s (List FnId, List FnId)
      send k task = do
        False <- testBitST active k | True => pure ([],[])
        setBitST active k
        writeSTRef pending (Just (k,task))
        pure ([],[k])
      start : FnId -> ST s (List FnId, List FnId)
      start k = do
        Just seed <- pure (SM.lookup k seeds) | Nothing => pure ([],[])
        Just f <- pure (lookupFn k) | Nothing => pure ([],[])
        Just p <- pure (begin f seed) | Nothing => pure ([],[])
        send k (Seek (Follow k f p !(readSTRef committed)))
      follow : Work -> Path -> UOpNode -> FnGraph -> ST s (List FnId,List FnId)
      follow w path edge g = do
        Just work <- pure (extend once w path edge g) | Nothing => pure ([],[])
        send g.fnId (Seek work)
      walk : FnId -> ST s (List FnId,List FnId)
      walk k = do
        Just (id,task) <- readSTRef pending | Nothing => pure ([],[])
        True <- pure (id == k) | False => pure ([],[])
        Seek w <- pure task
          | Narrow test vs w path edge g => do
              Just f <- pure (lookupFn k) | Nothing => follow w path edge g
              Just (next,args) <- pure (continueAt test f vs) | Nothing => follow w path edge g
              True <- pure (read next) | False => follow w path edge g
              let resume = case traverse exact args of
                    Nothing => path
                    Just xs => {incoming->query := Inquiry next xs path.incoming.query.ty} path
              False <- testBitST active next | True => follow w resume edge g
              send next (Narrow test args w resume edge g)
        -- Use pre-extension arguments when interpreting this definition.
        let nodes = SM.fromList (map (\n => (n.nodeId,n)) w.current.nodes)
            path = At w.current (flip SM.lookup nodes) w.facts
        Nothing <- pure (findRead read path)
          | Just n => do
              let g = replaceRead w.current n.nodeId w.facts.result
              writeSTRef committed (save g w)
              pure ([],[])
        Just (edge,t) <- pure (nextCall read path) | Nothing => pure ([],[])
        False <- testBitST active t | True => pure ([],[])
        Just g <- pure (lookupFn t) | Nothing => pure ([],[])
        Just test <- pure (required path edge) | Nothing => follow w path edge g
        let q = path.incoming.query
        False <- testBitST active q.reader | True => follow w path edge g
        send q.reader (Narrow test (map Value q.args) w path edge g)
  let (hot,cold) = partition loops (SM.keys seeds)
  Right _ <- visitTwoOnceCheckedST m.nextFn m.nextFn (reverse (hot ++ cold)) [] start walk
    | Left _ => pure (bodies,[])
  out <- readSTRef committed
  pure (out.bodies,reverse out.added))

public export
record Image where
  constructor Rewired
  bodies : SM.SortedMap FnId FnGraph
  removed : SS.SortedSet FnId
  receipts : List OwnerTransfer
  extra : List (FnId,FnGraph)

install : Context -> SS.SortedSet FnId -> Readers -> List OwnerTransfer -> Maybe Image
install env loops active outside = do
  let incoming : OwnerTransfer -> Maybe (FnId,ReadPort)
      incoming e = case e.use of
        Unpack c => Just (c.callee,e.port)
        _ => Nothing
      calls = foldl (\m,e => SM.insertWith (++) e.caller [e] m) SM.empty outside
      targets = SM.fromList (mapMaybe incoming outside)
      edited = SS.fromList (SM.keys calls ++ SM.keys targets)
      receivers : FnId -> Maybe (FnId,FnGraph)
      receivers k = do
        f <- env.fn k
        let g = maybe f (flip replaceUses f) (SM.lookup k calls)
        (k,) <$> maybe (Just g) (flip receive g) (SM.lookup k targets)
  changed <- traverse receivers (SS.toList edited)
  let rows = SM.values active
      read : FnId -> Bool
      read k = maybe False (.repeatable) (SM.lookup k active)
      eligible : FnId -> Bool
      eligible k = env.privateFn k && maybe True (.repeatable) (SM.lookup k active)
  let observe : (FnId, List OwnerTransfer) -> List Observation
      observe (fn, edges) = case env.fn fn of
        Nothing => []
        Just caller =>
          let refs = (index caller).node
              one : OwnerTransfer -> Maybe Observation
              one e = do
                Unpack use <- pure e.use | _ => Nothing
                guard (read e.worker)
                site <- refs e.site
                link <- refs use.site
                pure (Observed e.worker e.port.scalar site.src use.callee (link.src ++ [e.source]) e.site refs)
          in mapMaybe one edges
      bodies = SM.fromList (changed ++ map (\a => (a.body.fnId,a.body)) rows)
  let (planned, appended) = reuseObservations env.original eligible env.once read
                         env.fn bodies (flip SS.contains loops) (concatMap observe (SM.toList calls))
  pure (Rewired planned (SS.fromList (concatMap (.retire) rows)) (outside ++ concatMap (.uses) rows) appended)

-- Ignore uncalled islands, including mutually connected dead ports. A
-- missing incoming edge will block the entire family in complete.
consider : Demands -> Context -> (FnId -> Bool) -> (FnId -> Bool) -> (Readers, List OwnerTransfer, SS.SortedSet FnId)
consider d env prior asks = runST (\s => do
  let m = d.demandProgram
  edges <- callEdgesST {s} m
  Right live <- visitOnceCheckedST m.nextFn (forget m.roots) (calleesST edges)
    | Left _ => pure (SM.empty, [], SS.empty)
  let step : (Readers, SS.SortedSet FnId) -> List FnId -> ST s (Readers, SS.SortedSet FnId)
      step state [] = pure state
      step (seen,cycles) group@(k :: rest) = do
        let offer = all asks group && !(memberVisited live k)
            loops = if null rest then cycles else foldl (flip SS.insert) cycles group
        pure (if offer then analyse env seen group else seen, loops)
  (seen,cycles) <- foldListST step (SM.empty,SS.empty) !(callComponentsST edges)
  ifST (null seen) (pure (seen, [],cycles)) $ do
    callers <- filterListST (\f => if prior f.fnId then pure False else memberVisited live f.fnId) m.fns
    pure (seen, concatMap (consumers env seen) callers,cycles))

forwardOwners : Demands -> (FnId -> Bool) -> Maybe Image
forwardOwners d prior =
  let env = context d prior in
  case consider d env prior (const True) of
    (seen,outside,loops) =>
      let active = complete d seen outside in
      if null active then Nothing else
        install env loops active (filter (\e => isJust (SM.lookup e.worker active)) outside)

samePort : ReadPort -> ReadPort -> Bool
samePort p q = p.result == q.result && p.parent == q.parent && p.scalar == q.scalar &&
               p.ordinal == q.ordinal && p.formal == q.formal

sameConsumer : Receiver -> Receiver -> Bool
sameConsumer a b = a.callee == b.callee && a.site == b.site &&
                   a.ordinal == b.ordinal && a.blame == b.blame

sameUse : ReadUse -> ReadUse -> Bool
sameUse Forwarded Forwarded = True
sameUse (Through s c i a) (Through t d j b) = s == t && c == d && i == j && sameConsumer a b
sameUse (Unpack a) (Unpack b) = sameConsumer a b
sameUse _ _ = False

sameEdge : OwnerTransfer -> OwnerTransfer -> Bool
sameEdge x y = x.caller == y.caller && x.site == y.site && x.worker == y.worker &&
               x.source == y.source && x.blame == y.blame &&
               samePort x.port y.port && sameUse x.use y.use

-- Instruction equality deliberately ignores call locations. The verifier
-- checks them independently because they carry the original refusal sites.
matches : Image -> Image -> Bool
matches wanted actual =
  let same : (FnId, FnGraph) -> Bool
      same (k,f) = case SM.lookup k actual.bodies of
        Nothing => False
        Just g => f == g && map callLoc f.nodes == map callLoc g.nodes
  in SS.toList wanted.removed == SS.toList actual.removed &&
     length (SM.keys wanted.bodies) == length (SM.keys actual.bodies) &&
     all same (SM.toList wanted.bodies) && wanted.extra == actual.extra &&
     map (map callLoc . (.nodes) . snd) wanted.extra == map (map callLoc . (.nodes) . snd) actual.extra

-- The replacement table is the complete image. Its domain is part of
-- the contract, including the absence of unrecorded substitutions.
export
checkOwnerTransfers : Demands -> (FnId -> Bool) -> Image -> Bool
checkOwnerTransfers d prior supplied =
  let claims = supplied.receipts
      workers = SS.fromList (map (.worker) claims)
      env = context d prior
      tally = external claims
  in all (\k => SM.lookup k tally == Just (externalCalls d k)) (SS.toList workers) &&
     case consider d env prior (flip SS.contains workers) of
       (checked,outside,loops) => case install env loops checked outside of
         Nothing => False
         Just image => length claims == length image.receipts &&
                       all id (zipWith sameEdge claims image.receipts) &&
                       matches image supplied

export
offer : (d : Demands) -> (prior : FnId -> Bool) ->
        Maybe (Subset Image (\p => checkOwnerTransfers d prior p = True))
offer d prior = forwardOwners d prior >>= certify
  where
    certify : (p : Image) -> Maybe (Subset Image (\x => checkOwnerTransfers d prior x = True))
    certify p with (checkOwnerTransfers d prior p) proof valid
      _ | True = Just (Element p valid)
      _ | False = Nothing

-- Only the isolated inspector has access to this projection.
export
inspectOutcome : UIRModule -> FnId -> List String
inspectOutcome m k = fromMaybe [] $ do
  let env = context (observeCalls m) (const False)
  f <- env.fn k
  p <- readPort env.rows f
  let b = index f
      hazards = filter (not . permitted) f.nodes
      returns = filter (\n => elem n.op [OpReturn,OpTailCall,OpCrash]) f.nodes
  pure (map (label . outcome env b p hazards) returns)
  where
    label : Outcome -> String
    label (SameInput _ _) = "unchanged"
    label (Reformed _ _ _) = "rebuilt"
    label (Written _) = "changed"
    label (Allocated _) = "fresh"
    label Unclear = "unknown"
    label (Raised _ _) = "exceptional"
