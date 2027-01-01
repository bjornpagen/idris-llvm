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
  uses : List OwnerTransfer
  retire : List FnId

Readers : Type
Readers = SM.SortedMap FnId Reader

record Context where
  constructor Scope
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

-- Only a fresh, exactly reconstructed shell can disappear. Linear writes,
-- payload permutations and forwarded aliases do not satisfy this equation.
reconstruct : Context -> Body -> ReadPort -> UOpId -> Maybe (List UOpId)
reconstruct env b p v =
  if v == p.formal then pure [] else do
    shell <- b.node v
    InstCon sid c FreshCell <- pure shell.instr | _ => Nothing
    guard (sid == p.parent && not (null shell.src))
    _ <- oneUse b v
    matched env.rows b p c shell.home
    sameFields b p c shell.src
    pure [v]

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

exit : Context -> Readers -> FnGraph -> Body -> ReadPort -> UOpNode -> Maybe Arm
exit env readers f b p t = case (t.instr,t.src) of
  (InstReturn,[out]) => do
    _ <- oneUse b out
    pair <- b.node out
    (InstCon sid 0 FreshCell,[x,v]) <- pure (pair.instr,pair.src) | _ => Nothing
    guard (sid == p.result)
    ds <- reconstruct env b p v
    pure (Done (mkTermNode t.nodeId t.home [x] InstReturn).node (out :: ds) [] [])
  (InstTailCall fn loc, args) => case SM.lookup fn readers of
    Just child => do
      guard (child.port.result == p.result && actualOwner child.port t == Just p.formal)
      pure (Done t [] [Lend f.fnId t.nodeId fn p.formal loc child.port Forwarded] [])
    Nothing => do
      cal <- env.fn fn
      guard (env.once fn)
      case args of
        [] => do
          [crash] <- pure cal.nodes | _ => Nothing
          (InstCrash cause at,[]) <- pure (crash.instr,crash.src) | _ => Nothing
          pure (Done (mkTermNode t.nodeId t.home [] (InstCrash cause at)).node [] [] [fn])
        _ => do
          u <- last' args
          _ <- oneUse b u
          site <- b.node u
          InstCall fn _ <- pure site.instr | _ => Nothing
          child <- SM.lookup fn readers
          wrap env f b p t cal site child.port
  _ => Nothing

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

readBody : Context -> Readers -> ReadPort -> FnGraph -> Maybe Reader
readBody env ready p f = do
  guard (all permitted f.nodes && all (\r => elem r.kind [RgnFnBody,RgnJoin,RgnSwitchArm]) f.regions)
  let b = index f
      ends = filter (\n => elem n.op [OpReturn,OpTailCall]) f.nodes
  arms <- traverse (exit env ready f b p) ends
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
  pure (Viewed p body edges retired)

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
  in Scope (constructorRows d.demandProgram.sums) (factAt fs) eligible
           (\fn => eligible fn && externalCalls d fn == 1)

-- Build bottom-up. A self call cannot have a summary before this point.
analyse : Context -> Readers -> List FnId -> Readers
analyse env seen [k] =
  if env.privateFn k then
    case (do f <- env.fn k
             p <- readPort env.rows f
             guard (not (isGpuKernelFn f))
             readBody env seen p f) of
      Just row => SM.insert k row seen
      Nothing => seen
  else seen
analyse _ seen _ = seen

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

-- Each unchanged worker ABI protects the whole connected family. Removing
-- just one side of a tail call would silently change its result contract.
complete : Demands -> Readers -> List OwnerTransfer -> Readers
complete d seen outside =
  let inner = concatMap (.uses) (SM.values seen)
      count = foldl (\m,e => SM.insertWith (+) e.worker 1 m) SM.empty (inner ++ outside)
      partials = filter (\k => SM.lookup k count /= Just (externalCalls d k)) (SM.keys seen)
  in if null partials then seen else runST (\s => do
       let links = foldl (\m,e => SM.insertWith (++) e.worker [e.caller]
                                  (SM.insertWith (++) e.caller [e.worker] m)) SM.empty inner
       Right blocked <- visitOnceCheckedST {s} d.demandProgram.nextFn partials
                         (\k => pure (fromMaybe [] (SM.lookup k links)))
         | Left _ => pure SM.empty
       kept <- filterListST (map not . memberVisited blocked . fst) (SM.toList seen)
       pure (SM.fromList kept))

public export
record Image where
  constructor Rewired
  bodies : SM.SortedMap FnId FnGraph
  removed : SS.SortedSet FnId
  receipts : List OwnerTransfer

install : Context -> Readers -> List OwnerTransfer -> Maybe Image
install env active outside = do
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
  pure (Rewired (SM.fromList (changed ++ map (\a => (a.body.fnId,a.body)) rows))
          (SS.fromList (concatMap (.retire) rows)) (outside ++ concatMap (.uses) rows))

-- Ignore uncalled islands, including mutually connected dead ports. A
-- missing incoming edge will block the entire family in complete.
consider : Demands -> Context -> (FnId -> Bool) -> (FnId -> Bool) -> (Readers, List OwnerTransfer)
consider d env prior asks = runST (\s => do
  let m = d.demandProgram
  edges <- callEdgesST {s} m
  Right live <- visitOnceCheckedST m.nextFn (forget m.roots) (calleesST edges)
    | Left _ => pure (SM.empty, [])
  let step : Readers -> List FnId -> ST s Readers
      step seen [k] = ifST (asks k && !(memberVisited live k)) (pure (analyse env seen [k])) (pure seen)
      step seen _ = pure seen
  seen <- foldListST step SM.empty !(callComponentsST edges)
  ifST (null seen) (pure (seen, [])) $ do
    callers <- filterListST (\f => if prior f.fnId then pure False else memberVisited live f.fnId) m.fns
    pure (seen, concatMap (consumers env seen) callers))

forwardOwners : Demands -> (FnId -> Bool) -> Maybe Image
forwardOwners d prior =
  let env = context d prior in
  case consider d env prior (const True) of
    (seen,outside) =>
      let active = complete d seen outside in
      if null active then Nothing else
        install env active (filter (\e => isJust (SM.lookup e.worker active)) outside)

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
     all same (SM.toList wanted.bodies)

-- The replacement table is the complete image. Its domain is part of
-- the contract, including the absence of unrecorded substitutions.
export
checkOwnerTransfers : Demands -> (FnId -> Bool) -> Image -> Bool
checkOwnerTransfers d prior supplied =
  let claims = supplied.receipts
      workers = SS.fromList (map (.worker) claims)
      env = context d prior
      tally = foldl (\ns,e => SM.insertWith (+) e.worker 1 ns) SM.empty claims
  in all (\k => SM.lookup k tally == Just (externalCalls d k)) (SS.toList workers) &&
     case consider d env prior (flip SS.contains workers) of
       (checked,outside) => case install env checked outside of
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
