-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Structural obligations for whole-body inlining and switch peeling.
module UOp.Pass.InlineScore

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Types

%hide Prelude.(>>)
%default total

public export
data SwitchInput = OtherSwitch | TagOf Nat UOpId

public export
data OpClass = HardBlocked | SoftBlocked | SingleDelay | NonLeafClean | LeafClean

public export
data ScopeShape = PlainScope | HasJoins | HasScopedArgs

public export
data UniqueUse = NoUnique | Preserved | ConsumesUnique

public export
record FnInlineInfo where
  constructor MkFnInlineInfo
  opClass : OpClass
  scopeShape : ScopeShape
  uniqueUse : UniqueUse
  hasExitVal : Bool
  rgnCount : Nat
  switchInput : SwitchInput

combineUnique : UniqueUse -> UniqueUse -> UniqueUse
combineUnique NoUnique x = x
combineUnique x NoUnique = x
combineUnique Preserved Preserved = Preserved
combineUnique _ _ = ConsumesUnique

classifySwitch : STMap UOpId s UOpNode -> RegionNode -> Maybe UOpNode -> ST s SwitchInput
classifySwitch nm root (Just term) = do
  let ([sc], InstSwitch _ _) = (term.src, term.instr) | _ => pure OtherSwitch
  True <- pure (null root.decls) | False => pure OtherSwitch
  case root.stmts of
    [u] => ifST (u /= sc) (pure OtherSwitch) $ do
      Just cand <- lookupST nm sc | Nothing => pure OtherSwitch
      let (_, [p], InstTag) = viewNode cand | _ => pure OtherSwitch
      pure (maybe OtherSwitch (\(k, _) => TagOf k p) (parameterAt root p))
    _ => pure OtherSwitch
classifySwitch _ _ Nothing = pure OtherSwitch

data RegionScan = Scopes (Maybe RegionNode) Nat OpClass ScopeShape Bool

regionStep : RegionId -> RegionScan -> RegionNode -> RegionScan
regionStep root (Scopes found n op scope unique) r =
  let child = r.rgnId /= root
      shape = case (scope, r.kind) of
        (HasJoins, _) => HasJoins
        (_, RgnJoin) => HasJoins
        _ => if child && not (null r.args) then HasScopedArgs else scope
  in Scopes (if child then found else found <|> Just r) (S n)
            (if r.kind == RgnLoop then SoftBlocked else op)
            shape (unique || (child && any (isJust . uniqueSumId) r.args))

data ScanSt = MkScan OpClass ScopeShape Bool (Bound Definitions)

stepScan : ScanSt -> UOpNode -> ScanSt
stepScan (MkScan cur scope ex end) nd =
  let op = nd.op
      next = case (cur, nd.instr) of
        (HardBlocked, _) => HardBlocked
        (LeafClean, InstMemoDelay False _) => SingleDelay
        (_, InstMemoDelay False _) => SoftBlocked
        (_, InstCrash CrashPremiseFalse _) => cur
        _ => if op == OpSync || isNoClauseCrash nd then HardBlocked
             else if isBlockOp op then SoftBlocked
             else if op == OpCall || op == OpTailCall || op == OpCrash then
               case cur of
                 LeafClean => NonLeafClean
                 NonLeafClean => NonLeafClean
                 _ => SoftBlocked
             else cur
  in MkScan next (if op == OpJump then HasJoins else scope)
            (ex || op == OpReturn || op == OpTailCall) (widen end nd.nodeId)

data OwnershipSite = Detached | InOwner

forwards : OwnershipSite -> UOpNode -> Bool
forwards InOwner n = elem n.op [OpReturn, OpCall, OpTailCall, OpCon]
forwards Detached n = elem n.op [OpReturn, OpCall, OpTailCall]

classify : OwnershipSite -> FnGraph -> ST s FnInlineInfo
classify site fg = case foldl (regionStep fg.root) (Scopes Nothing 0 LeafClean PlainScope False) fg.regions of
  Scopes Nothing _ _ _ _ =>
    pure (MkFnInlineInfo HardBlocked HasScopedArgs ConsumesUnique False 0 OtherSwitch)
  Scopes (Just root) nRgns seed scope nested => do
    let MkScan sop shape hasExit end = foldl stepScan (MkScan seed scope False emptyBound) fg.nodes
        rootUniques = if nested then [] else filter (isJust . uniqueSumId) root.args
    nm <- newSTTable end
    indexed <- ifST (null rootUniques)
      (forEachST fg.nodes (\n => insertST nm n.nodeId n) >> pure Nothing)
      (do readers <- newSTTable end
          forEachST fg.nodes (\nd => insertST nm nd.nodeId nd >> indexReaders readers nd)
          pure (Just readers))
    rt <- lookupST nm root.term
    opCls <- case sop of
      SingleDelay => case (nRgns, map viewNode rt) of
        (2, Just (_, [v], InstReturn)) =>
          map (maybe SoftBlocked (\nd => if nd.op == OpMemoDelay then SingleDelay else SoftBlocked)) (lookupST nm v)
        _ => pure SoftBlocked
      other => pure other
    uUse <- case indexed of
      Nothing => pure (if nested then ConsumesUnique else NoUnique)
      Just readers => foldListST (\cur, a => case cur of
        ConsumesUnique => pure ConsumesUnique
        _ => do
          ok <- allListST (\u => map (maybe False (forwards site)) (lookupST nm u))
                          !(lookupNatMapOr readers a.argId [])
          pure (combineUnique cur (if ok then Preserved else ConsumesUnique))) NoUnique rootUniques
    pure (MkFnInlineInfo opCls shape uUse hasExit nRgns !(classifySwitch nm root rt))

public export
classifyFnST : FnGraph -> ST s FnInlineInfo
classifyFnST = classify Detached

-- The continuation may repack a projected field only where its owner
-- still exists. Every exclusive formal must have that provenance. An
-- ordinary formal can carry the projected tail too.
export
classifyCaseST : (UOpId -> ST s (Maybe UOpNode)) -> List BlockArg ->
                 UOpNode -> FnGraph -> RegionNode -> ST s (Maybe FnInlineInfo)
classifyCaseST read owners call cal root = do
  True <- pure (null root.stmts && null root.decls && length call.src == length root.args)
    | False => pure Nothing
  Just term <- pure (lookupNode root.term cal.nodes) | Nothing => pure Nothing
  (InstSwitch _ _, [u]) <- pure (term.instr, term.src) | _ => pure Nothing
  True <- pure (any (\a => a.argId == u) root.args) | False => pure Nothing
  projected <- newSTRef False
  True <- allListST (\(a,v) => do
    let other = pure (a.argMode /= Unique)
    True <- pure (a.argTy == cal.retTy) | False => other
    Just n <- read v | Nothing => other
    (InstField sid _ _, [base]) <- pure (n.instr, n.src) | _ => other
    True <- pure (any (\p => p.argId == base && uniqueSumId p == Just sid) owners) | False => other
    writeSTRef projected True
    pure True) (zip root.args call.src) | False => pure Nothing
  ifST !(readSTRef projected) (map Just (classify InOwner cal)) (pure Nothing)
