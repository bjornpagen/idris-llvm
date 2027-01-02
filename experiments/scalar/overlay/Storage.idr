-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Storage

import Data.List
import Data.DPair
import Data.List1
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Pass.DirectResult.Owner
import Data.Vect
import Data.Maybe
import UOp.Arena
import UOp.ExtSym
import UOp.Literal
import UOp.Op
import UOp.Module
import UOp.Pass.Graph
import UOp.Types
import UOp.Pass.Rewrite.Rules
import UOp.Switch

%default total

-- Reuse the indices of the exact admitted program. A replacement only
-- needs the changed row until the normal delta check takes it over.
record Row where
  constructor AtBody
  graph : FnGraph
  at : UOpId -> Maybe UOpNode
  block : RegionId -> Maybe RegionNode

record Lens where
  constructor AtModule
  decl : Declarations
  body : FnId -> Maybe Row

rootOf : Row -> Maybe RegionNode
rootOf f = block f f.graph.root

argsOf : Row -> UOpId -> Instruction -> Maybe (List UOpId)
argsOf f u op = do
  n <- at f u
  guard (n.instr == op)
  pure n.src

require : Row -> UOpId -> Instruction -> List UOpId -> Maybe ()
require f u op xs = guard (argsOf f u op == Just xs)

-- The branch key need not be the comparison result. Recover the actual
-- image of each of the three possible signs through the chosen tags.
comparison : Row -> UOpId -> UOpId -> AluOp -> Maybe ()
comparison f v cmp op = do
  [x,z] <- argsOf f v (InstAlu op) | _ => Nothing
  guard (x == cmp)
  require f z (InstConst (CBits W32 Signed 0)) []

record Port where
  constructor AtPort
  sid : Nat
  base : UOpId
  position : UOpId
  payload : List UOpId

signature : Row -> RegionNode -> Ty -> Bool -> Maybe Port
signature f r element update = do
  MkBlockArg u (TSum s) use :: MkBlockArg x TBig Owned :: rest <- pure r.args | _ => Nothing
  let args = if update then [(element,Owned)] else []
  guard (map argSpec rest == args && use == (if update then Unique else Borrow))
  guard (f.graph.retTy == (if update then TSum s else element))
  pure (AtPort s u x (map argId rest))

-- An uninhabited constructor may bottom directly or via its own crash leaf.
dead : Lens -> Row -> RegionNode -> Maybe ()
dead m f r = do
  guard (null r.stmts)
  t <- at f r.term
  case (t.instr,t.src) of
    (InstCrash _ _,[]) => pure ()
    (InstTailCall k _,[]) => do
      g <- body m k
      [n] <- pure g.graph.nodes | _ => Nothing
      guard (n.op == OpCrash)
    _ => Nothing

fork : Lens -> Row -> RegionNode -> Maybe (UOpId, Integer, RegionNode)
fork m f r = do
  t <- at f r.term
  (InstSwitch [(key,arm)] other,[x]) <- pure (t.instr,t.src) | _ => Nothing
  guard (length f.graph.regions == 3 && arm /= other)
  no <- block f other
  dead m f no
  yes <- block f arm
  pure (x,key,yes)

-- Reconstruction must return every original field in order. Only the
-- checked child can be replaced by the return from its own update.
close : Row -> Port -> Nat -> List UOpId -> UOpId -> Maybe (UOpId,UOpId) -> Maybe ()
close f p c fields u replacement = do
  n <- at f u
  guard (n.instr == InstCon p.sid c FreshCell)
  let source : UOpId -> UOpId
      source v = case replacement of
        Just (result,old) => if v == result then old else v
        Nothing => v
  _ <- foldlM (\i,v => require f (source v) (InstField p.sid c i) [p.base] $> S i) Z n.src
  case replacement of
    Just (result,old) => guard (elem result n.src && elem old fields)
    Nothing => guard (fields == n.src)

-- A completed write reconstructs the enclosing shell. A read simply
-- returns the last produced scalar. In either case expose the same spine.
action : Row -> Bool -> List UOpId -> UOpId -> Maybe (UOpId,List UOpId)
action f update steps end = do
  [out] <- argsOf f end InstReturn | _ => Nothing
  x :: rest <- pure (reverse steps) | _ => Nothing
  guard (x == out)
  pure (out,if update then rest else x :: rest)

-- The index and the bound must be consumed by the same ordinary
-- scalar access. Neither a byte offset nor a different backing qualifies.
innerAccess : Lens -> Row -> Ty -> Bool -> Maybe (Nat,Nat,Nat)
innerAccess m f el update = do
  r <- rootOf f
  p <- signature f r el update
  (tag,key,ok) <- fork m f r
  guard (r.stmts == [tag] && key >= 0)
  require f tag InstTag [p.base]
  let c = the Nat (cast key)
  (out, touch :: check :: size :: narrow :: before) <- action f update ok.stmts ok.term | _ => Nothing
  access <- at f touch
  a :: xs <- pure access.src | _ => Nothing
  guard (xs == check :: p.payload && access.instr == (if update then InstStore else InstLoad))
  arr <- at f a
  (InstField s j i,[v]) <- pure (arr.instr,arr.src) | _ => Nothing
  guard (s == p.sid && j == c && v == p.base && arr.ty == TIOArray el)
  g <- at f check
  InstGuard GuardInBounds _ _ <- pure g.instr | _ => Nothing
  guard (g.src == [narrow,size])
  require f size InstLoad [a]
  require f narrow (InstCast CastNumNarrow) [p.position]
  off <- at f narrow
  guard (off.ty == ti64)
  if update then close f p c (reverse before) out Nothing else guard (before == [a])
  pure (s,c,i)

-- The optional guard may only depend on the immutable input index.
checked : Lens -> Row -> RegionNode -> Port -> Maybe (List UOpId,List UOpId,UOpId)
checked m f r p = case f.graph.regions of
  [_] => pure ([],r.stmts,r.term)
  _ => do
    (test,1,yes) <- fork m f r | _ => Nothing
    cmp :: rev <- pure (reverse r.stmts) | _ => Nothing
    comparison f test cmp AluSLe
    [lo,x] <- argsOf f cmp (InstExtCall (BuiltinCall SymBigCmp)) | _ => Nothing
    require f lo (InstConst (CBig 0)) []
    guard (x == p.position)
    pure (reverse rev,yes.stmts,yes.term)

project : Lens -> Row -> Ty -> Bool -> Maybe (Nat,Nat,Nat,Nat,Nat)
project m f el update = do
  root <- rootOf f
  p <- signature f root el update
  guard ((rankCount <$> constructorsAt m.decl p.sid) == Just 1)
  (fields,seq,end) <- checked m f root p
  (out, v :: more) <- action f update seq end | _ => Nothing
  call <- at f v
  (InstCall k _,a :: args) <- pure (call.instr,call.src) | _ => Nothing
  guard (args == p.position :: p.payload)
  field <- at f a
  (InstField sid 0 i,[u]) <- pure (field.instr,field.src) | _ => Nothing
  guard (sid == p.sid && u == p.base)
  let lifted = fields ++ reverse more
  () <- case update of
    True => do
      close f p 0 lifted out (Just (v,a))
      guard (all (\x => maybe False ((== OpField) . (.op)) (at f x)) lifted)
    False => guard (lifted == [a])
  child <- body m k
  (s,c,j) <- innerAccess m child el update
  pure (sid,i,s,c,j)

branch : Row -> RegionNode -> UOpId -> Integer -> Maybe RegionNode
branch f r test key = do
  n <- at f r.term
  InstSwitch arms other <- pure n.instr | _ => Nothing
  guard (n.src == [test])
  block f (dispatch key arms other)

incoming : Row -> RegionNode -> Maybe (RegionNode,UOpId,UOpId)
incoming f r = do
  n <- at f r.term
  (InstJump k,[v]) <- pure (n.instr,n.src) | _ => Nothing
  dst <- block f k
  [x] <- pure dst.params | _ => Nothing
  guard (dst.kind == RgnJoin)
  pure (dst,x,v)

transfer : Row -> RegionNode -> Maybe (FnId,List UOpId)
transfer f r = do
  n <- at f r.term
  InstTailCall k _ <- pure n.instr | _ => Nothing
  pure (k,n.src)

lessJoin : Row -> RegionNode -> UOpId -> UOpId -> Maybe (RegionNode,UOpId)
lessJoin f r x y = do
  [cmp,nonneg,choose,tag] <- pure r.stmts | _ => Nothing
  require f cmp (InstExtCall (BuiltinCall SymBigCmp)) [x,y]
  [eq,b,c] <- argsOf f nonneg InstWhere | _ => Nothing
  [lt,a,v] <- argsOf f choose InstWhere | _ => Nothing
  guard (v == nonneg)
  comparison f lt cmp AluSLt
  comparison f eq cmp AluEq
  require f tag InstTag [choose]
  let follow : UOpId -> Bool -> Maybe (RegionNode,UOpId)
      follow u expected = do
        n <- at f u
        InstConst (CAtom _ key) <- pure n.instr | _ => Nothing
        arm <- branch f r tag (cast key)
        guard (null arm.stmts)
        (join,param,out) <- incoming f arm
        require f out (InstConst (CBool expected)) []
        pure (join,param)
  (join,param) <- follow a True
  (zero,_) <- follow b False
  (gt,_) <- follow c False
  guard (join.rgnId == zero.rgnId && join.rgnId == gt.rgnId)
  pure (join,param)

choiceTag : Row -> RegionNode -> UOpId -> Integer -> Maybe (RegionNode,UOpId,Integer)
choiceTag f join b key = do
  arm <- branch f join b key
  (dst,inArg,out) <- incoming f arm
  guard (arm.stmts == [out])
  n <- at f out
  InstCon _ c StaticCell <- pure n.instr | _ => Nothing
  pure (dst,inArg,cast c)

-- For nonnegative x the skip arm is reached iff x >= limit. It must
-- return the same owner for updates, and the integer zero for reads.
accessor : Lens -> FnId -> Bool -> Maybe FnId
accessor m k update = do
  f <- body m k
  root <- rootOf f
  n :: owner :: x :: vs <- pure root.params | _ => Nothing
  guard (length vs == (if update then 1 else 0))
  let mode = if update then Unique else Borrow
  guard (map argMode root.args == Owned :: mode :: Owned :: map (const Owned) vs)
  (join,b) <- lessJoin f root x n
  guard (null join.stmts)
  (dst,arg,yes) <- choiceTag f join b 1
  (dst',_,no) <- choiceTag f join b 0
  guard (yes /= no && dst.rgnId == dst'.rgnId && null dst.stmts)
  (k',args) <- transfer f dst
  guard (args == n :: (vs ++ [x,owner,arg]))
  g <- body m k'
  r <- rootOf g
  bound :: tail <- pure r.params | _ => Nothing
  let payload = take (length vs) tail
  [idx,arr,sel] <- pure (drop (length vs) tail) | _ => Nothing
  guard (map argMode r.args == Owned :: (map (const Owned) vs ++ [Owned,mode,Owned]))
  [tag] <- pure r.stmts | _ => Nothing
  require g tag InstTag [sel]
  skip <- branch g r tag no
  guard (null skip.stmts)
  [out] <- argsOf g skip.term InstReturn | _ => Nothing
  if update then guard (out == arr) else do
    literal <- at g out
    InstConst (CBits _ _ 0) <- pure literal.instr | _ => Nothing
    pure ()
  path <- branch g r tag yes
  [hi,lo] <- pure path.stmts | _ => Nothing
  require g hi (InstExtCall (BuiltinCall SymBigCmp)) [idx,bound]
  [z,idx'] <- argsOf g lo (InstExtCall (BuiltinCall SymBigCmp)) | _ => Nothing
  guard (idx == idx')
  require g z (InstConst (CBig 0)) []
  end <- at g path.term
  [test] <- pure end.src | _ => Nothing
  [lt,ge,same] <- argsOf g test InstWhere | _ => Nothing
  guard (same == lt)
  comparison g lt hi AluSLt
  comparison g ge lo AluSLe
  bad <- branch g path test 0
  dead m g bad
  yesArm <- branch g path test 1
  guard (null yesArm.stmts)
  (leaf,actual) <- transfer g yesArm
  guard (actual == arr :: idx :: payload)
  pure leaf

called : Row -> UOpId -> List UOpId -> Maybe FnId
called f v args = do
  n <- at f v
  InstCall k _ <- pure n.instr | _ => Nothing
  guard (n.src == args)
  pure k

uniqueOwner : RegionNode -> UOpId -> Maybe ()
uniqueOwner r u = do
  guard (elem u r.params)
  guard (all (\a => a.argMode == (if a.argId == u then Unique else Owned)) r.args)

-- A link spelling alone is insufficient for assumptions about arithmetic.
arithmetic : RustRegistry -> Row -> UOpId -> String -> List UOpId -> Maybe ()
arithmetic imports f u key xs = do
  leaf <- resolveImport imports key
  guard (leaf.pkgKind == SealedRuntime)
  require f u (InstExtCall (RustCall key)) xs

-- A seeded step gets a value as its last argument. Its ordinary
-- counterpart must read that value. Both meet at the same second read.
opening : Lens -> FnId -> Maybe FnId -> Maybe FnId
opening m k prior = do
  f <- body m k
  r <- rootOf f
  n :: owner :: i :: j :: extra <- pure r.params | _ => Nothing
  uniqueOwner r owner
  (join,b) <- lessJoin f r i j
  guard (null join.stmts)
  (callee,n' :: j' :: i' :: owner' :: cond :: xs) <- transfer f join | _ => Nothing
  guard (the (List UOpId) [n',j',i',owner'] == [n,j,i,owner] && extra == xs)
  require f cond (InstAlu AluNot) [b]
  a <- body m callee
  root <- rootOf a
  limit :: hi :: lo :: u :: stop :: seeds <- pure root.params | _ => Nothing
  uniqueOwner root u
  guard (null root.stmts)
  done <- branch a root stop 1
  guard (null done.stmts)
  require a done.term InstReturn [u]
  run <- branch a root stop 0
  left <- case (prior,seeds,run.stmts) of
    (Nothing,[x],[]) => Just x
    (Just read,[],[x]) => guard (called a x [limit,u,lo] == Just read) $> x
    _ => Nothing
  (next,args) <- transfer a run
  guard (args == [limit,hi,lo,left,u])
  pure next

-- Carry exact source operations so reconstruction cannot invent a
-- different reader, write destination, suffix or source location.
data Exchange = Swap UOpNode UOpNode UOpNode FnId (Maybe Loc)

exchange : Lens -> FnId -> Maybe Exchange
exchange m next = do
  c <- body m next
  arm <- rootOf c
  [bound,y,lower,value,arr] <- pure arm.params | _ => Nothing
  uniqueOwner arm arr
  [right] <- pure arm.stmts | _ => Nothing
  read <- called c right [bound,arr,y]
  (swap,actual) <- transfer c arm
  guard (actual == [bound,y,lower,value,right,arr])
  f <- body m swap
  let imports = externalRegistry m.decl
  root <- rootOf f
  [n,j,i,a,b,owner] <- pure root.params | _ => Nothing
  [p,q,inc,cmp] <- pure root.stmts | _ => Nothing
  uniqueOwner root owner
  write <- called f p [n,owner,i,b]
  guard (called f q [n,p,j,a] == Just write)
  add <- at f inc
  [_,one] <- pure add.src | _ => Nothing
  require f one (InstConst (CBig 1)) []
  arithmetic imports f inc "idris_rt_big_add" [i,one]
  [_,z] <- argsOf f cmp (InstExtCall (BuiltinCall SymBigCmp)) | _ => Nothing
  require f z (InstConst (CBig 0)) []
  require f cmp (InstExtCall (BuiltinCall SymBigCmp)) [j,z]
  t <- at f root.term
  [test] <- pure t.src | _ => Nothing
  comparison f test cmp AluEq
  -- A continuing step establishes i < j with i nonnegative.
  yes <- branch f root test 0
  (join,x,dec) <- incoming f yes
  guard (yes.stmts == [dec] && null join.stmts)
  arithmetic imports f dec "idris_rt_big_pred" [j]
  (loop,nextArgs) <- transfer f join
  guard (nextArgs == [n,q,inc,x])
  guard (opening m loop (Just read) == Just next)
  r <- body m !(accessor m read False)
  w <- body m !(accessor m write True)
  TInt _ _ <- pure r.graph.retTy | _ => Nothing
  src <- project m r r.graph.retTy False
  dst <- project m w r.graph.retTy True
  guard (src == dst)
  back <- at f join.term
  InstTailCall _ loc <- pure back.instr | _ => Nothing
  pure (Swap !(at c right) !(at f p) !(at f q) loop loc)

-- The branch taking a step must carry the observed right value to the
-- same continuation that otherwise obtains it by rereading the owner.
resumeAt : Row -> UOpNode -> Maybe UOpNode
resumeAt f reader = do
  r <- rootOf f
  [n,u,ctx] <- pure r.params | _ => Nothing
  uniqueOwner r u
  [_,_,MkBlockArg _ (TInt _ _) _] <- pure r.args | _ => Nothing
  [v] <- pure r.stmts | _ => Nothing
  [_,_,z] <- argsOf f v reader.instr | _ => Nothing
  require f z (InstConst (CBig 0)) []
  require f v reader.instr [n,u,z]
  (_,actual) <- transfer f r
  guard (actual == [n,ctx,v,u])
  at f r.term

-- The nonzero discriminator must already be nonnegative, or be the
-- original signed widening operand clamped to zero.
clamp : Row -> UOpId -> Maybe UOpId
clamp f x = do
  [v,z] <- argsOf f x (InstAlu AluMax) | _ => Nothing
  require f z (InstConst (CBits W64 Signed 0)) []
  pure v

data Plan = Carry Row RegionNode UOpNode UOpId UOpNode UOpNode Exchange

recurrent : Lens -> FnId -> UOpId -> Maybe Plan
recurrent m caller site = do
  f <- body m caller
  n <- at f site
  (InstCall first _,[limit,u,lo,hi,_]) <- pure (n.instr,n.src) | _ => Nothing
  uniqueOwner !(rootOf f) u
  arm <- block f n.home
  guard (arm.kind == RgnSwitchArm && null arm.decls && arm.stmts == [hi,site])
  require f lo (InstConst (CBig 0)) []
  [x] <- argsOf f hi (InstCast CastNumWiden) | _ => Nothing
  guard (foldDefinitions (\ok,v,t => ok || (v == x && t == ti64)) False f.graph)
  (resume,[limit',owner,_]) <- transfer f arm | _ => Nothing
  guard (limit == limit' && owner == site)
  guard (all (\op => op.nodeId == arm.term || not (elem site op.src)) f.graph.nodes)
  next <- opening m first Nothing
  step@(Swap get _ _ _ _) <- exchange m next
  after <- resumeAt !(body m resume) get
  pure (Carry f arm n x !(at f arm.term) after step)

ordinary : UOpId -> Ty -> RegionId -> List UOpId -> FnId -> Maybe Loc -> UOpNode
ordinary u t r xs fn loc = (mkStmtNode u t r xs (InstCall fn loc)).node

splice : Plan -> Maybe FnGraph
splice (Carry source arm old x end client (Swap get putL putR loop loc)) = do
  [n,u,lo,hi,seed] <- pure old.src | _ => Nothing
  [_,_,ctx] <- pure end.src | _ => Nothing
  InstCall read r <- pure get.instr | _ => Nothing
  InstCall left l <- pure putL.instr | _ => Nothing
  InstCall right w <- pure putR.instr | _ => Nothing
  InstTailCall send s <- pure client.instr | _ => Nothing
  InstTailCall resume z0 <- pure end.instr | _ => Nothing
  first <- foldRuntimeExtCallWithTy "idris_rt_big_add" TBig [CBig 0,CBig 1]
  let f = source.graph
      site = old.nodeId
      ([b,p,q,dec,rest,done,stay],cap) = allotAll 7 (definitionCapacity f)
      ([skip,run],_) = allotAll 2 (regionCapacity f)
      h = arm.rgnId
      (test,extra) = case clamp source x of
        Just _ => (x, the (List UOpNode) [])
        Nothing =>
          let ([z,v],_) = allotAll 2 cap in
          (v,[UOp.Pass.Rewrite.Rules.mkConstNode z h (CBits W64 Signed 0),
              (mkPureNode v ti64 h [x,z] (InstAlu AluMax)).node])
      branchNode = (mkTermNode arm.term h [test] (InstSwitch [(0,skip)] run)).node
      update : UOpNode -> UOpNode
      update v = if v.nodeId == site then UOp.Pass.Rewrite.Rules.mkConstNode site run first
                 else if v.nodeId == arm.term then branchNode else v
      region : RegionNode -> RegionNode
      region r = if r.rgnId == h then {stmts := [hi]} r else r
      child = MkRegionNode run (Just h) RgnSwitchArm [] [] [b,p,q,dec,rest] done
      exit = MkRegionNode skip (Just h) RgnSwitchArm [] [] [] stay
      ns : List UOpNode
      ns = extra ++
           [ ordinary b get.ty run [n,u,hi] read r
           , ordinary p old.ty run [n,u,lo,b] left l
           , ordinary q old.ty run [n,p,hi,seed] right w
           , (mkStmtNode dec TBig run [hi] (InstExtCall (RustCall "idris_rt_big_pred"))).node
           , ordinary rest old.ty run [n,q,site,dec] loop loc
           , (mkTermNode done run [n,ctx,b,rest] (InstTailCall send s)).node
           , (mkTermNode stay skip [n,u,ctx] (InstTailCall resume z0)).node ]
      after = {nodes := map update f.nodes ++ ns, regions := map region f.regions ++ [exit,child]} f
  pure after

-- Independently verify both outgoing arms against the source sites.
outgoing : RustRegistry -> Plan -> Row -> Maybe ()
outgoing imports (Carry _ _ n x end client (Swap get putL putR loop _)) f = do
  [len,u,lo,hi,seed] <- pure n.src | _ => Nothing
  [_,_,ctx] <- pure end.src | _ => Nothing
  r <- block f n.home
  guard (r.stmts == [hi])
  require f n.nodeId (InstConst (CBig 1)) []
  t <- at f r.term
  (InstSwitch [(0,stop)] go,[test]) <- pure (t.instr,t.src) | _ => Nothing
  raw <- clamp f test
  guard (test == x || raw == x)
  skip <- block f stop
  guard (null skip.stmts)
  require f skip.term end.instr [len,u,ctx]
  run <- block f go
  [v,p,q,j,o] <- pure run.stmts | _ => Nothing
  require f v get.instr [len,u,hi]
  require f p putL.instr [len,u,lo,v]
  require f q putR.instr [len,p,hi,seed]
  arithmetic imports f j "idris_rt_big_pred" [hi]
  guard (called f o [len,q,n.nodeId,j] == Just loop)
  require f run.term client.instr [len,ctx,v,o]

targets : FnGraph -> List FnId
targets f = mapMaybe (map (.callee) . directCall) f.nodes

row : CheckedBody PhPostArrays ds -> Row
row f = AtBody (checkedGraph f) (bodyNode f) (bodyRegion f)

-- This trial consumes an already licensed owner image. The independent
-- harness also tests unlicensed overlays but cannot mint a pipeline edit.
export
data Overlay : (0 lp : LinkedProof PhPostArrays imports m) -> (0 image : Image) -> Type where
  Prepared : (image : Image) -> Lens -> (FnGraph -> Maybe Row) ->
             SM.SortedMap FnId FnGraph -> SM.SortedMap FnId Nat -> Overlay lp image

-- Fresh ids were unnameable in the checked predecessor. Only the new
-- and replaced rows can call them. All calls use the overlaid interface.
export
overlay : (m : UIRModule) -> (lp : LinkedProof PhPostArrays imports m) ->
          (image : Image) -> Maybe (Overlay lp image)
overlay m lp image = do
  let added = map snd image.extra
      more = SM.fromList (map (\g => (g.fnId,g)) added)
      cap = spanning (.fnId) m.nextFn added
      live : FnId -> Bool
      live k = not (SS.contains k image.removed)
      replaceable : (FnId,FnGraph) -> Bool
      replaceable (k,g) = live k && k == g.fnId && isJust (linkedBody lp k)
  guard (length added == length (SM.keys more) && all live (forget m.roots))
  guard (all (\g => live g.fnId && not (within m.nextFn g.fnId)) added)
  guard (all replaceable (SM.toList image.bodies))
  let ds = linkedDeclarations lp
      edited : FnId -> Maybe FnGraph
      edited k = SM.lookup k image.bodies <|> SM.lookup k more
      signatureAt : FnId -> Maybe FnSig
      signatureAt k = guard (live k) *> ((graphSignature <$> edited k) <|> lookupCallee k (linkedSignatures lp))
      table : FnGraph -> Maybe Callees
      table f = do
        sigs <- traverse signatureAt (SS.toList (SS.fromList (targets f)))
        either (const Nothing) Just (buildSigs cap sigs)
      admit : FnGraph -> Maybe Row
      admit f = do
        calls <- table f
        Right (Element [g] _) <- pure (checkGraphs PhPostArrays ds calls [f]) | _ => Nothing
        pure (row g)
      resolve : FnId -> Maybe Row
      resolve k = do
        guard (live k)
        Nothing <- pure (edited k) | Just g => admit g
        old <- linkedBody lp k
        calls <- table (checkedGraph old)
        Right () <- pure (traverse_ (checkCall calls) (checkedCalls old)) | _ => Nothing
        pure (row old)
      count : SM.SortedMap FnId Nat -> FnId -> SM.SortedMap FnId Nat
      count ns k = if isJust (SM.lookup k more) then SM.insertWith (+) k 1 ns else ns
      incoming = foldl (\ns,g => foldl count ns (targets g)) SM.empty (SM.values image.bodies ++ added)
  pure (Prepared image (AtModule ds resolve) admit more incoming)

export
resolves : Overlay lp image -> FnId -> Bool
resolves (Prepared _ scope _ _ _) k = isJust (body scope k)

-- The two tentative private rows must have exactly the incoming edges
-- we are cutting. Never drop an ordinary version or reuse an issued id.
trial : Overlay lp image -> FnId -> UOpId -> Maybe Image
trial (Prepared im scope admit added uses) caller site = do
  base <- SM.lookup caller im.bodies
  n <- lookupNode site base.nodes
  InstCall first _ <- pure n.instr | _ => Nothing
  g <- SM.lookup first added
  [second] <- pure (targets g) | _ => Nothing
  guard (first /= second && SM.lookup first uses == Just 1 && SM.lookup second uses == Just 1)
  plan <- recurrent scope caller site
  f <- splice plan
  let keep : FnId -> Bool
      keep k = k /= first && k /= second
  guard (f.fnId == caller && graphSignature f == graphSignature base && all keep (targets f))
  outgoing (externalRegistry scope.decl) plan !(admit f)
  pure ({bodies $= SM.insert caller f, extra $= filter (keep . (.fnId) . snd)} im)

export
data Offer : (0 view : Overlay lp image) -> Type where
  Certified : {0 imports : RustRegistry} -> {0 m : UIRModule} ->
              {0 lp : LinkedProof PhPostArrays imports m} -> {0 image : Image} ->
              {0 view : Overlay lp image} -> {0 caller : FnId} -> {0 site : UOpId} -> (result : Image) ->
              (0 _ : trial view caller site = Just result) -> Offer view

export
propose : (view : Overlay lp image) -> FnId -> UOpId -> Maybe (Offer view)
propose view caller site with (trial view caller site) proof ok
  _ | Just f = Just (Certified {caller} {site} f ok)
  _ | Nothing = Nothing

export
replacement : (view : Overlay lp image) -> Offer view -> Image
replacement _ (Certified edits _) = edits
