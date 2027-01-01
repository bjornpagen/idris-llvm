-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Block arguments, region spines, functions and module roots.
module UOp.Arena.Graph

import Data.List
import public Data.List1
import Data.Maybe
import Data.SortedMap as SM
import Data.Vect
import public UOp.Arena.Node
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Id.Numbered
import public UOp.Switch
import UOp.Types

%default total

public export
SumId : Type
SumId = Nat

public export
SumMap : Type -> Type
SumMap v = SM.SortedMap SumId v

public export
SumRows : Type
SumRows = List (SumId, List (List Ty))

||| Build a unique sum map, returning the first duplicate key on collision.
public export
buildUniqueSums : List (SumId, a) -> Either SumId (SumMap a)
buildUniqueSums = go SM.empty
  where
    go : SumMap a -> List (SumId, a) -> Either SumId (SumMap a)
    go acc [] = Right acc
    go acc ((k, v) :: rest) = case SM.lookup k acc of
      Just _  => Left k
      Nothing => go (SM.insert k v acc) rest

||| Arguments are definitions, never executable instructions. The binder supplies
||| the region and the position supplies the ordinal.
public export
record BlockArg where
  constructor MkBlockArg
  argId    : UOpId
  argTy    : Ty
  argMode  : OwnershipMode

-- A call declares its parameters in the signature, a jump at the target.
-- A Rust leaf borrows its whole input spine.
public export
data OperandModes = BySignature (List (Ty, OwnershipMode))
                  | ByArguments (List BlockArg)
                  | BorrowAll

public export
externalModes : External -> Nat -> OperandModes
externalModes (RustCall _) _ = BorrowAll
externalModes (BuiltinCall s) arity = BySignature (extCallParamSpecs s arity)

-- Read each actual occurrence once, including repeated values. Surplus
-- operands consume by default rather than disappearing in a truncating zip.
public export
foldOperandModes : Monad m => (a -> UOpId -> OwnershipMode -> m a) ->
                   a -> OperandModes -> List UOpId -> m a
foldOperandModes _ acc _ [] = pure acc
foldOperandModes step acc modes (u :: us) = do
  let (mode, rest) = case modes of
        BySignature ((_, m) :: ps) => (m, BySignature ps)
        ByArguments (p :: ps) => (p.argMode, ByArguments ps)
        BorrowAll => (Borrow, BorrowAll)
        _ => (Owned, modes)
  val <- step acc u mode
  foldOperandModes step val rest us

public export
argSpec : BlockArg -> (Ty, OwnershipMode)
argSpec a = (a.argTy, a.argMode)

||| Binder identities are local to their block, the transfer contract is not.
export
sameArgumentSpecs : List BlockArg -> List BlockArg -> Bool
sameArgumentSpecs xs ys = map argSpec xs == map argSpec ys

public export
Eq BlockArg where
  a == b = a.argId == b.argId && argSpec a == argSpec b

public export
record RegionNode where
  constructor MkRegionNode
  rgnId  : RegionId
  parent : Maybe RegionId
  kind   : RegionKind
  args   : List BlockArg
  decls  : List (Nat, RegionId)
  stmts  : List UOpId
  term   : UOpId

namespace RegionNode
  public export
  (.params) : RegionNode -> List UOpId
  (.params) r = map argId r.args

public export
Eq RegionNode where
  a == b = a.rgnId == b.rgnId && a.parent == b.parent && a.kind == b.kind
        && a.args == b.args && a.decls == b.decls && a.stmts == b.stmts && a.term == b.term

export
parameterAt : RegionNode -> UOpId -> Maybe (Nat, BlockArg)
parameterAt r u = go 0 r.args
  where
    go : Nat -> List BlockArg -> Maybe (Nat, BlockArg)
    go _ [] = Nothing
    go i (a :: rest) = if u == a.argId then Just (i, a) else go (S i) rest

public export
traverseBlockArg : Applicative f => (UOpId -> f UOpId) -> BlockArg -> f BlockArg
traverseBlockArg f a = (\i => {argId := i} a) <$> f a.argId

public export
data SpineItem = Declare RegionId | Execute UOpId

public export
data SpineOrderError = ErrInvalidDeclOffset RegionId

public export
Eq SpineOrderError where
  ErrInvalidDeclOffset a == ErrInvalidDeclOffset b = a == b

public export
Show SpineOrderError where
  show (ErrInvalidDeclOffset r) = "invalid declaration offset in region " ++ show r

||| A declaration sits between statements. Repeated offsets preserve lexical
||| order, including for a block whose only executable action is its exit.
public export
orderedSpine : RegionNode -> Either SpineOrderError (List SpineItem)
orderedSpine r = go r.decls r.stmts 0 []
  where
    go : List (Nat, RegionId) -> List UOpId -> Nat -> List SpineItem -> Either SpineOrderError (List SpineItem)
    go [] ss _ acc = Right (reverseOnto (map Execute ss) acc)
    go ds@((at, k) :: rest) ss i acc =
      if at == i then go rest ss i (Declare k :: acc)
      else case ss of
        [] => Left (ErrInvalidDeclOffset r.rgnId)
        u :: us => go ds us (S i) (Execute u :: acc)

public export
splitSpine : List SpineItem -> (List (Nat, RegionId), List UOpId)
splitSpine = go 0 [] []
  where
    go : Nat -> List (Nat, RegionId) -> List UOpId -> List SpineItem -> (List (Nat, RegionId), List UOpId)
    go _ ds ss [] = (reverse ds, reverse ss)
    go n ds ss (Declare k :: xs) = go n ((n,k) :: ds) ss xs
    go n ds ss (Execute u :: xs) = go (S n) ds (u :: ss) xs

public export
withSpine : RegionNode -> List SpineItem -> RegionNode
withSpine r items = let (ds, ss) = splitSpine items in {decls := ds, stmts := ss} r

-- The old spine is a subsequence. Every insertion before a boundary
-- moves that boundary and the declarations attached to it together.
export
insertBindings : RegionNode -> List UOpId -> RegionNode
insertBindings rn us =
  { stmts := us, decls := shift 0 0 rn.stmts us rn.decls } rn
  where
    shift : (oldPos, newPos : Nat) -> List UOpId -> List UOpId -> List (Nat, RegionId) -> List (Nat, RegionId)
    shift _ _ _ _ [] = []
    shift _ j _ [] ds = map (\(_, r) => (j, r)) ds
    shift i j old (u :: rest) ds = case old of
      v :: vs => if u == v
        then let (here, later) = span (\(pos, _) => pos == i) ds in
             map (\(_, r) => (j, r)) here ++ shift (S i) (S j) vs rest later
        else shift i (S j) old rest ds
      [] => let end = S j + length rest in map (\(_, r) => (end, r)) ds

-- Keep the declarations at the same cuts when removing statements.
export
retainBindings : RegionNode -> List UOpId -> RegionNode
retainBindings rn us =
  { stmts := us, decls := thin 0 0 rn.stmts us rn.decls } rn
  where
    thin : (oldPos, newPos : Nat) -> List UOpId -> List UOpId -> List (Nat, RegionId) -> List (Nat, RegionId)
    thin _ _ _ _ [] = []
    thin _ j [] _ ds = map (\(_, r) => (j, r)) ds
    thin i j (u :: rest) ys ds =
      let (here, later) = span (\(pos, _) => pos == i) ds
          (k, zs) = case ys of
            v :: vs => if u == v then (S j, vs) else (j, ys)
            [] => (j, [])
      in map (\(_, r) => (j, r)) here ++ thin (S i) k rest zs later

public export
isLabelKind : RegionKind -> Bool
isLabelKind RgnJoin = True
isLabelKind RgnLoop = True
isLabelKind _ = False

public export
data TransferClass = EnterLoop | RepeatLoop | EnterJoin

public export
transferClass : RegionId -> List RegionId -> RegionNode -> Maybe TransferClass
transferClass source loops target = case target.kind of
  RgnJoin => Just EnterJoin
  RgnLoop => if elem target.rgnId loops then Just RepeatLoop
             else if target.parent == Just source then Just EnterLoop else Nothing
  _ => Nothing

||| A row of the function table. The name labels it for the linker and for
||| people. Only the id refers to it.
public export
record FnGraph where
  constructor MkFnGraph
  fnId    : FnId
  fnName  : String
  retTy   : Ty
  root    : RegionId
  nodes   : List UOpNode
  regions : List RegionNode

public export
lookupNode : UOpId -> List UOpNode -> Maybe UOpNode
lookupNode _ [] = Nothing
lookupNode u (n :: ns) = if n.nodeId == u then Just n else lookupNode u ns

public export
lookupRegion : RegionId -> List RegionNode -> Maybe RegionNode
lookupRegion _ [] = Nothing
lookupRegion r (g :: gs) = if g.rgnId == r then Just g else lookupRegion r gs

public export
fastRootRegion : FnGraph -> Maybe RegionNode
fastRootRegion g = lookupRegion g.root g.regions

namespace FnGraph
  -- Admission establishes one root by ID, regardless of inventory order.
  public export
  (.rootArgs) : FnGraph -> Maybe (List BlockArg)
  (.rootArgs) g = map (.args) (fastRootRegion g)

  public export
  (.params) : FnGraph -> List (Ty, OwnershipMode)
  (.params) g = maybe [] (map argSpec) g.rootArgs

  public export
  (.paramCount) : FnGraph -> Nat
  (.paramCount) g = maybe 0 length g.rootArgs

||| The global iteration domain makes the function a kernel.
public export
isGpuKernelFn : FnGraph -> Bool
isGpuKernelFn fg = any global fg.nodes
  where
    global : UOpNode -> Bool
    global n = case n.instr of
      InstRange AxisGlobal _ => True
      _ => False

public export
regionCapacity : FnGraph -> Bound Regions
regionCapacity fg = spanning (.rgnId) (widen emptyBound fg.root) fg.regions

public export
foldDefinitions : (a -> UOpId -> Ty -> a) -> a -> FnGraph -> a
foldDefinitions step z g =
  foldl (\n, r => foldl (\m, a => step m a.argId a.argTy) n r.args)
        (foldl (\n, u => step n u.nodeId u.ty) z g.nodes) g.regions

public export
spanDefinitions : Bound Definitions -> FnGraph -> Bound Definitions
spanDefinitions start g =
  foldl (\end, r => spanning argId end r.args) (spanning nodeId start g.nodes) g.regions

public export
definitionCapacity : FnGraph -> Bound Definitions
definitionCapacity g = spanDefinitions emptyBound g

||| A pure polymorphic linear identity (`the`, `replace`, `assert_total`,
||| `assert_smaller`, `rewrite__impl`) has no body statements or nested
||| regions and returns its sole `Unique` parameter untouched. It never
||| deconstructs, copies, or resets its input, so its `Unique` annotation
||| carries no in-place reset obligation of its own.
public export
isUniqueIdentityFn : FnGraph -> Bool
isUniqueIdentityFn fg = case fg.regions of
  [r] => r.rgnId == fg.root && isNil r.stmts && isNil r.decls &&
         case find (\n => n.nodeId == r.term) fg.nodes of
           Just tn => case (tn.instr, tn.src) of
             (InstReturn, [v]) =>
               any (\a => a.argId == v && a.argMode == Unique && a.argTy == fg.retTy) r.args
               && all (\a => a.argId == v || a.argMode /= Unique) r.args
             _ => False
           Nothing => False
  _ => False

public export
Eq FnGraph where
  a == b = a.fnId    == b.fnId
        && a.fnName  == b.fnName
        && a.retTy   == b.retTy
        && a.root    == b.root
        && a.nodes   == b.nodes
        && a.regions == b.regions

||| A closure ID is a slot in the source module's signature table.
||| Only modules before defunctionalization may carry these declarations.
public export
record UIRModule where
  constructor MkUIRModule
  roots    : List1 FnId
  ||| Above every id given out so far, those of deleted functions included.
  nextFn   : Bound Functions
  sums     : SumRows
  closures : ClosEnv
  fns      : List FnGraph

-- The first root is the initial call. All roots participate in liveness,
-- preservation of the external ABI and destination eligibility.
public export
(.entry) : UIRModule -> FnId
(.entry) m = head m.roots

public export
Eq UIRModule where
  a == b = a.roots == b.roots && a.nextFn.size == b.nextFn.size && a.sums == b.sums &&
           a.closures == b.closures && a.fns == b.fns

||| A function in no module yet. It can call only itself.
export
loneGraph : String -> Ty -> RegionId -> List UOpNode -> List RegionNode -> FnGraph
loneGraph = MkFnGraph (fst (allot emptyBound))

||| Functions built on their own. Each but the entry gets a new id. Its calls to others name nothing.
export
kernelModule : FnGraph -> List FnGraph -> UIRModule
kernelModule entry others =
  let (ids, end) = allotAll (length others) (widen emptyBound entry.fnId)
      named = \fn, g => { fnId := fn, nodes $= map (\n =>
        retargetCall n (if map (.callee) (directCall n) == Just g.fnId then fn else fst (allot end)) n.src) } g
  in MkUIRModule (entry.fnId ::: []) end [] [] (entry :: zipWith named (toList ids) others)

public export
regionFromSpine : RegionId -> Maybe RegionId -> RegionKind -> List BlockArg -> List SpineItem -> UOpId -> RegionNode
regionFromSpine rid par kind ps items tm =
  let (ds, ss) = splitSpine items in MkRegionNode rid par kind ps ds ss tm

||| An operand names either an entry argument or an instruction result.
public export
data Definition = Argument RegionId BlockArg | Result UOpNode

public export
defTy : Definition -> Ty
defTy (Argument _ a) = a.argTy
defTy (Result n) = n.ty

public export
defHome : Definition -> RegionId
defHome (Argument r _) = r
defHome (Result n) = n.home

public export
defId : Definition -> UOpId
defId (Argument _ a) = a.argId
defId (Result n) = n.nodeId

-- DFS preorder interval for structural region-tree ancestry ONLY.
-- Never conflate with lexical visibility across isolated bodies or CFG dominance.
public export
record SubtreeSpan where
  constructor MkSubtreeSpan
  dfsEnter, dfsExit : Nat

public export
isSubtreeOf : (anc, child : SubtreeSpan) -> Bool
isSubtreeOf anc child = anc.dfsEnter <= child.dfsEnter && child.dfsExit <= anc.dfsExit

public export
isIsolatedKind : RegionKind -> Bool
isIsolatedKind RgnUpdateBody = True
isIsolatedKind RgnLambda     = True
isIsolatedKind RgnMemo       = True
isIsolatedKind _             = False

public export
graphSignature : FnGraph -> FnSig
graphSignature fg = MkFnSig fg.fnId fg.params fg.retTy

public export
isValueSubRgnKind : RegionKind -> Bool
isValueSubRgnKind RgnLambda     = True
isValueSubRgnKind RgnMemo       = True
isValueSubRgnKind RgnArrayBody  = True
isValueSubRgnKind RgnRangeBody  = True
isValueSubRgnKind RgnReduceBody = True
isValueSubRgnKind RgnUpdateBody = True
isValueSubRgnKind _             = False
