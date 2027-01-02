-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Storage

import Data.List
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

-- Private because a checked address is meaningful only in the graph
-- which established its projection and the returned owner's shape.
record Projection where
  constructor Across
  outer : Nat
  child : Nat
  inner : Nat
  ctor : Nat
  backing : Nat
  scalar : Ty

Eq Projection where
  a == b = a.outer == b.outer && a.child == b.child && a.inner == b.inner &&
           a.ctor == b.ctor && a.backing == b.backing && a.scalar == b.scalar

export
data SameCell : (0 m : UIRModule) -> (0 reader, writer : FnId) -> Type where
  Paired : Projection -> SameCell m reader writer

record Port where
  constructor AtPort
  sid : Nat
  base : UOpId
  position : UOpId
  payload : List UOpId

signature : FnGraph -> RegionNode -> Ty -> Bool -> Maybe Port
signature f r element update = do
  MkBlockArg u (TSum s) use :: MkBlockArg x TBig Owned :: rest <- pure r.args | _ => Nothing
  let args = if update then [(element,Owned)] else []
  guard (map argSpec rest == args && use == (if update then Unique else Borrow))
  guard (f.retTy == (if update then TSum s else element))
  pure (AtPort s u x (map argId rest))

body : UIRModule -> FnId -> Maybe FnGraph
body m k = find ((== k) . (.fnId)) m.fns

at : FnGraph -> UOpId -> Maybe UOpNode
at f v = lookupNode v f.nodes

-- An uninhabited constructor may bottom directly or via its own crash leaf.
dead : UIRModule -> FnGraph -> RegionNode -> Maybe ()
dead m f r = do
  guard (null r.stmts)
  t <- at f r.term
  case (t.instr,t.src) of
    (InstCrash _ _,[]) => pure ()
    (InstTailCall k _,[]) => do
      g <- body m k
      [n] <- pure g.nodes | _ => Nothing
      guard (n.op == OpCrash)
    _ => Nothing

fork : UIRModule -> FnGraph -> RegionNode -> Maybe (UOpId, Integer, RegionNode)
fork m f r = do
  t <- at f r.term
  (InstSwitch [(key,arm)] other,[x]) <- pure (t.instr,t.src) | _ => Nothing
  guard (length f.regions == 3 && arm /= other)
  no <- lookupRegion other f.regions
  dead m f no
  yes <- lookupRegion arm f.regions
  pure (x,key,yes)

-- Reconstruction must return every original field in order. Only the
-- checked child can be replaced by the return from its own update.
close : FnGraph -> Port -> Nat -> List UOpId -> UOpId -> Maybe (UOpId,UOpId) -> Maybe ()
close f p c fields u replacement = do
  n <- at f u
  guard (n.instr == InstCon p.sid c FreshCell)
  let field : Nat -> UOpId -> Maybe Nat
      field i v = do
        v' <- case replacement of
          Just (result,old) => pure (if v == result then old else v)
          Nothing => pure v
        a <- at f v'
        guard (a.instr == InstField p.sid c i && a.src == [p.base])
        pure (S i)
  _ <- foldlM field 0 n.src
  case replacement of
    Just (result,old) => guard (elem result n.src && elem old fields)
    Nothing => guard (fields == n.src)

-- The index and the bound must be consumed by the same ordinary
-- scalar access. Neither a byte offset nor a different backing qualifies.
innerAccess : UIRModule -> FnGraph -> Ty -> Bool -> Maybe (Nat,Nat,Nat)
innerAccess m f el update = do
  r <- fastRootRegion f
  p <- signature f r el update
  (tag,key,ok) <- fork m f r
  guard (r.stmts == [tag] && key >= 0)
  test <- at f tag
  guard (test.instr == InstTag && test.src == [p.base])
  let c = the Nat (cast key)
  t <- at f ok.term
  (InstReturn,[out]) <- pure (t.instr,t.src) | _ => Nothing
  let spine = reverse ok.stmts
  rest <- if update then case spine of
            y :: tail => guard (out == y) $> tail
            _ => Nothing
          else Just spine
  touch :: check :: size :: narrow :: before <- pure rest | _ => Nothing
  access <- at f touch
  a :: xs <- pure access.src | _ => Nothing
  guard (xs == check :: p.payload && access.instr == (if update then InstStore else InstLoad))
  guard (update || touch == out)
  arr <- at f a
  (InstField s j i,[v]) <- pure (arr.instr,arr.src) | _ => Nothing
  guard (s == p.sid && j == c && v == p.base && arr.ty == TIOArray el)
  g <- at f check
  InstGuard GuardInBounds _ _ <- pure g.instr | _ => Nothing
  len <- at f size
  off <- at f narrow
  guard (g.src == [narrow,size] && len.instr == InstLoad && len.src == [a])
  guard (off.instr == InstCast CastNumNarrow && off.src == [p.position] && off.ty == TInt W64 Signed)
  if update then close f p c (reverse before) out Nothing else guard (before == [a])
  pure (s,c,i)

-- The optional guard may only depend on the immutable input index.
checked : UIRModule -> FnGraph -> RegionNode -> Port -> Maybe (List UOpId,List UOpId,UOpId)
checked m f r p = case f.regions of
  [_] => pure ([],r.stmts,r.term)
  _ => do
    (test,1,yes) <- fork m f r | _ => Nothing
    n <- at f test
    (InstAlu AluSLe,[cmp,z]) <- pure (n.instr,n.src) | _ => Nothing
    zero <- at f z
    guard (zero.instr == InstConst (CBits W32 Signed 0))
    call <- at f cmp
    (InstExtCall (BuiltinCall SymBigCmp),[lo,x]) <- pure (call.instr,call.src) | _ => Nothing
    k <- at f lo
    guard (k.instr == InstConst (CBig 0) && x == p.position)
    u :: rev <- pure (reverse r.stmts) | _ => Nothing
    guard (u == cmp)
    pure (reverse rev,yes.stmts,yes.term)

project : UIRModule -> FnGraph -> Ty -> Bool -> Maybe Projection
project m f el update = do
  root <- fastRootRegion f
  p <- signature f root el update
  [_] <- lookup p.sid m.sums | _ => Nothing
  (fields,seq,end) <- checked m f root p
  t <- at f end
  (InstReturn,[out]) <- pure (t.instr,t.src) | _ => Nothing
  let steps = reverse seq
  work <- if update then case steps of
            y :: rest => guard (out == y) $> rest
            _ => Nothing
          else Just steps
  v :: more <- pure work | _ => Nothing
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
    False => guard (lifted == [a] && v == out)
  child <- body m k
  (s,c,j) <- innerAccess m child el update
  pure (Across sid i s c j el)

-- This establishes the physical projection only. Authority to remove a
-- later observation also needs a version and a fact about the exact index.
export
pair : (m : VerifiedModule PhPostArrays imports) -> (read, write : FnId) ->
       Maybe (SameCell m.mod read write)
pair m read write = do
  a <- body m.mod read
  b <- body m.mod write
  TInt _ _ <- pure a.retTy | _ => Nothing
  view <- project m.mod a a.retTy False
  store <- project m.mod b a.retTy True
  guard (view == store)
  pure (Paired view)


-- Follow only verified jumps and switches. Every statement that can run
-- must be accounted for in the order recorded by its region.
argsOf : FnGraph -> UOpId -> Instruction -> Maybe (List UOpId)
argsOf f u op = do
  n <- at f u
  guard (n.instr == op)
  pure n.src

require : FnGraph -> UOpId -> Instruction -> List UOpId -> Maybe ()
require f u op xs = guard (argsOf f u op == Just xs)

branch : FnGraph -> RegionNode -> UOpId -> Integer -> Maybe RegionNode
branch f r test key = do
  n <- at f r.term
  InstSwitch arms other <- pure n.instr | _ => Nothing
  guard (n.src == [test])
  lookupRegion (dispatch key arms other) f.regions

incoming : FnGraph -> RegionNode -> Maybe (RegionNode,UOpId,UOpId)
incoming f r = do
  n <- at f r.term
  (InstJump k,[v]) <- pure (n.instr,n.src) | _ => Nothing
  dst <- lookupRegion k f.regions
  [x] <- pure dst.params | _ => Nothing
  guard (dst.kind == RgnJoin)
  pure (dst,x,v)

transfer : FnGraph -> RegionNode -> Maybe (FnId,List UOpId)
transfer f r = do
  n <- at f r.term
  InstTailCall k _ <- pure n.instr | _ => Nothing
  pure (k,n.src)

-- The branch key need not be the comparison result. Recover the actual
-- image of each of the three possible signs through the chosen tags.
comparison : FnGraph -> UOpId -> UOpId -> AluOp -> Maybe ()
comparison f v cmp op = do
  [x,z] <- argsOf f v (InstAlu op) | _ => Nothing
  guard (x == cmp)
  require f z (InstConst (CBits W32 Signed 0)) []

lessJoin : FnGraph -> RegionNode -> UOpId -> UOpId -> Maybe (RegionNode,UOpId)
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

choiceTag : FnGraph -> RegionNode -> UOpId -> Integer -> Maybe (RegionNode,UOpId,Integer)
choiceTag f join b key = do
  arm <- branch f join b key
  (dst,inArg,out) <- incoming f arm
  guard (arm.stmts == [out])
  n <- at f out
  InstCon _ c StaticCell <- pure n.instr | _ => Nothing
  pure (dst,inArg,cast c)

-- For nonnegative x the skip arm is reached iff x >= limit. It must
-- return the same owner for updates, and the integer zero for reads.
accessor : UIRModule -> FnId -> Bool -> Maybe FnId
accessor m k update = do
  f <- body m k
  root <- fastRootRegion f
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
  r <- fastRootRegion g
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

export
data Logical : (0 m : UIRModule) -> (0 read, write : FnId) -> Type where
  Aligned : SameCell m r w -> Logical m read write

export
logical : (g : VerifiedModule PhPostArrays imports) -> (read,write : FnId) ->
          Maybe (Logical g.mod read write)
logical g read write = do
  r <- accessor g.mod read False
  w <- accessor g.mod write True
  view <- pair g r w
  pure (Aligned view)

called : FnGraph -> UOpId -> List UOpId -> Maybe FnId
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
arithmetic : RustRegistry -> FnGraph -> UOpId -> String -> List UOpId -> Maybe ()
arithmetic imports f u key xs = do
  leaf <- resolveImport imports key
  guard (leaf.pkgKind == SealedRuntime)
  require f u (InstExtCall (RustCall key)) xs

-- Derive both write destinations from the passed operands. Neither
-- authority over the owner nor a syntactic nonzero test excludes aliasing.
step : RustRegistry -> FnGraph -> Maybe (FnId,FnId,UOpNode,UOpNode,UOpNode)
step imports f = do
  root <- fastRootRegion f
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
  (loop,actual) <- transfer f join
  guard (actual == [n,q,inc,x])
  pure (loop,write,!(at f p),!(at f q),!(at f join.term))

-- A seeded step gets a value as its last argument. Its ordinary
-- counterpart must read that value. Both meet at the same second read.
opening : UIRModule -> FnId -> Maybe FnId -> Maybe FnId
opening m k prior = do
  f <- body m k
  r <- fastRootRegion f
  n :: owner :: i :: j :: extra <- pure r.params | _ => Nothing
  uniqueOwner r owner
  (join,b) <- lessJoin f r i j
  guard (null join.stmts)
  (callee,n' :: j' :: i' :: owner' :: cond :: xs) <- transfer f join | _ => Nothing
  guard (the (List UOpId) [n',j',i',owner'] == [n,j,i,owner] && extra == xs)
  require f cond (InstAlu AluNot) [b]
  a <- body m callee
  root <- fastRootRegion a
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

-- The particular worker returned by opening must recur through the
-- ordinary increasing lower bound and decreasing upper bound. A
-- different entry, even of the same type, does not establish this.
data Interior : (0 m : UIRModule) -> (0 next : FnId) -> Type where
  Protected : (loop,read,write : FnId) -> (get,putL,putR,back : UOpNode) ->
              (0 _ : Logical m read write) -> Interior m next

interior : (imports : RustRegistry) -> (g : VerifiedModule PhPostArrays imports) ->
           (next : FnId) -> Maybe (Interior g.mod next)
interior imports g next = do
  c <- body g.mod next
  arm <- fastRootRegion c
  [bound,y,x,value,arr] <- pure arm.params | _ => Nothing
  uniqueOwner arm arr
  [right] <- pure arm.stmts | _ => Nothing
  read <- called c right [bound,arr,y]
  (swap,actual) <- transfer c arm
  guard (actual == [bound,y,x,value,right,arr])
  (loop,write,putL,putR,back) <- step imports !(body g.mod swap)
  guard (opening g.mod loop (Just read) == Just next)
  view <- logical g read write
  pure (Protected loop read write !(at c right) putL putR back view)

-- The continuation may itself be effectful or divergent. Its input tuple
-- is preserved, and it is invoked exactly once on each returning path.
resumeAt : FnGraph -> FnId -> Maybe (FnId,UOpNode)
resumeAt f read = do
  r <- fastRootRegion f
  [n,u,ctx] <- pure r.params | _ => Nothing
  uniqueOwner r u
  [_,_,MkBlockArg _ (TInt _ _) _] <- pure r.args | _ => Nothing
  [v] <- pure r.stmts | _ => Nothing
  site <- at f v
  [_,_,z] <- pure site.src | _ => Nothing
  require f z (InstConst (CBig 0)) []
  guard (called f v [n,u,z] == Just read)
  (client,actual) <- transfer f r
  guard (actual == [n,ctx,v,u])
  pure (client,!(at f r.term))

-- On a positive first step, the resumed scalar is the first right read.
-- A nonpositive upper bound must still follow the old read path.
export
data Recurrence : (0 m : UIRModule) -> (0 caller : FnId) -> (0 site : UOpId) -> Type where
  Carries : FnGraph -> RegionNode -> UOpId -> (old,end,after : UOpNode) ->
            (client : FnId) -> Interior m next -> Recurrence m caller site

export
recurrent : (imports : RustRegistry) -> (g : VerifiedModule PhPostArrays imports) ->
            (caller : FnId) -> (site : UOpId) -> Maybe (Recurrence g.mod caller site)
recurrent imports g caller site = do
  f <- body g.mod caller
  n <- at f site
  (InstCall first _,[limit,u,lo,hi,_]) <- pure (n.instr,n.src) | _ => Nothing
  uniqueOwner !(fastRootRegion f) u
  arm <- lookupRegion n.home f.regions
  guard (arm.kind == RgnSwitchArm && null arm.decls && arm.stmts == [hi,site])
  require f lo (InstConst (CBig 0)) []
  [x] <- argsOf f hi (InstCast CastNumWiden) | _ => Nothing
  guard (foldDefinitions (\ok,v,t => ok || (v == x && t == TInt W64 Signed)) False f)
  (resume,[limit',owner,_]) <- transfer f arm | _ => Nothing
  guard (limit == limit' && owner == site)
  guard (all (\op => op.nodeId == arm.term || not (elem site op.src)) f.nodes)
  next <- opening g.mod first Nothing
  witness@(Protected _ read _ _ _ _ _ _) <- interior imports g next
  (client,after) <- resumeAt !(body g.mod resume) read
  pure (Carries f arm x n !(at f arm.term) after client witness)

place : UOpNode -> Maybe Loc
place n = case n.instr of
  InstCall _ p => p
  InstTailCall _ p => p
  _ => Nothing

-- A positive widening is exactly a nonzero clamped signed input.
-- The clamped word is often already in scope. Its bound source remains
-- distinct from the Big index actually passed to the readers.
clamp : FnGraph -> UOpId -> Maybe UOpId
clamp f x = do
  [v,z] <- argsOf f x (InstAlu AluMax) | _ => Nothing
  require f z (InstConst (CBits W64 Signed 0)) []
  pure v

splice : (m : UIRModule) -> (caller : FnId) -> (site : UOpId) ->
         Recurrence m caller site -> Maybe UIRModule
splice m caller site (Carries f arm x old end callClient client
                              (Protected loop read write get putL putR back _)) = do
  [n,u,lo,hi,seed] <- pure old.src | _ => Nothing
  (InstTailCall resume _,[_,_,ctx]) <- pure (end.instr,end.src) | _ => Nothing
  first <- foldRuntimeExtCallWithTy "idris_rt_big_add" TBig [CBig 0,CBig 1]
  let ([b,p,q,dec,rest,done,stay],cap) = allotAll 7 (definitionCapacity f)
      ([skip,run],_) = allotAll 2 (regionCapacity f)
      h = arm.rgnId
      (test,extra) = case clamp f x of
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
           [ (mkStmtNode b get.ty run [n,u,hi] (InstCall read (place get))).node
           , (mkStmtNode p old.ty run [n,u,lo,b] (InstCall write (place putL))).node
           , (mkStmtNode q old.ty run [n,p,hi,seed] (InstCall write (place putR))).node
           , (mkStmtNode dec TBig run [hi] (InstExtCall (RustCall "idris_rt_big_pred"))).node
           , (mkStmtNode rest old.ty run [n,q,site,dec] (InstCall loop (place back))).node
           , (mkTermNode done run [n,ctx,b,rest] (InstTailCall client (place callClient))).node
           , (mkTermNode stay skip [n,u,ctx] (InstTailCall resume (place end))).node ]
      after = {nodes := map update f.nodes ++ ns, regions := map region f.regions ++ [exit,child]} f
      apply : FnGraph -> FnGraph
      apply a = if a.fnId == caller then after else a
  pure ({fns $= map apply} m)

-- Validate the outgoing values against the original checked operands,
-- independently of the layout and its fresh numbers.
outgoing : RustRegistry -> (m : UIRModule) -> (caller : FnId) -> (site : UOpId) ->
           Recurrence m caller site -> UIRModule -> Maybe ()
outgoing imports m caller site (Carries _ _ x n end _ client
                                       (Protected loop read write _ _ _ _ _)) proposed = do
  [len,u,lo,hi,seed] <- pure n.src | _ => Nothing
  (InstTailCall resume _,[_,_,ctx]) <- pure (end.instr,end.src) | _ => Nothing
  f <- body proposed caller
  r <- lookupRegion n.home f.regions
  guard (r.stmts == [hi])
  require f site (InstConst (CBig 1)) []
  t <- at f r.term
  (InstSwitch [(0,stop)] go,[test]) <- pure (t.instr,t.src) | _ => Nothing
  raw <- clamp f test
  guard (test == x || raw == x)
  skip <- lookupRegion stop f.regions
  guard (null skip.stmts && transfer f skip == Just (resume,[len,u,ctx]))
  run <- lookupRegion go f.regions
  [v,p,q,j,o] <- pure run.stmts | _ => Nothing
  guard (called f v [len,u,hi] == Just read)
  guard (called f p [len,u,lo,v] == Just write)
  guard (called f q [len,p,hi,seed] == Just write)
  arithmetic imports f j "idris_rt_big_pred" [hi]
  guard (called f o [len,q,site,j] == Just loop)
  guard (transfer f run == Just (client,[len,ctx,v,o]))

export
data Offer : (0 imports : RustRegistry) -> (0 m : UIRModule) -> Type where
  Certified : (0 _ : Recurrence m caller site) -> UIRModule -> Offer imports m

export
proposed : Offer imports m -> UIRModule
proposed (Certified _ after) = after

export
propose : (imports : RustRegistry) -> (g : VerifiedModule PhPostArrays imports) ->
          FnId -> UOpId -> Maybe (Offer imports g.mod)
propose imports g caller site = do
  receipt <- recurrent imports g caller site
  after <- splice g.mod caller site receipt
  outgoing imports g.mod caller site receipt after
  pure (Certified receipt after)

export
authorized : Offer imports m -> VerifiedModule PhPostArrays imports -> Bool
authorized (Certified _ expected) after =
  let locs : UIRModule -> List (List (Maybe Loc))
      locs a = map (map place . (.nodes)) a.fns
  in expected == after.mod && locs expected == locs after.mod
