-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Forward branch-scoped exclusivity check for `Unique` parameters and resets.
module UOp.Pass.Perceus.Uniqueness

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Arena
import UOp.DisplayName
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types

%default total

public export
record UniquenessRefusal where
  constructor MkUniquenessRefusal
  what, guidance : String

public export
Eq UniquenessRefusal where
  a == b = a.what == b.what && a.guidance == b.guidance

public export
Show UniquenessRefusal where
  show r = "unsupported (uniqueness): " ++ r.what ++ "\n  where: <module>:0:0\n  why: uniqueness\n  guidance: " ++ r.guidance

refuse : String -> UOpId -> String -> UniquenessRefusal
refuse fnName v reason =
  MkUniquenessRefusal
    (displayFnName fnName ++ " v" ++ show v ++ " (" ++ reason ++ ")")
    "transfer the sole owner without retaining aliases"

isTrackedNonSumTy : Ty -> Bool
isTrackedNonSumTy TStr          = True
isTrackedNonSumTy TBig          = True
isTrackedNonSumTy TBuffer       = True
isTrackedNonSumTy (TArray _ _)  = True
isTrackedNonSumTy (TLArray _ _) = True
isTrackedNonSumTy (TIOArray _)  = True
isTrackedNonSumTy (TIORef _)    = True
isTrackedNonSumTy (TClosure _)  = True
isTrackedNonSumTy (TMemo _)     = True
isTrackedNonSumTy _             = False

isTrackedTy : Ty -> Bool
isTrackedTy (TSum _) = True
isTrackedTy t        = isTrackedNonSumTy t

isTrackedHeapVal : SM.SortedMap UOpId UOpNode -> UOpId -> Bool
isTrackedHeapVal nodes u = case SM.lookup u nodes of
  Nothing => True
  Just nd => case nd.instr of
    InstConst (CAtom _ _) => False
    _                     => isTrackedTy nd.ty

isIsolatedKind : RegionKind -> Bool
isIsolatedKind RgnLambda     = True
isIsolatedKind RgnMemo       = True
isIsolatedKind RgnArrayBody  = True
isIsolatedKind RgnRangeBody  = True
isIsolatedKind RgnReduceBody = True
isIsolatedKind RgnUpdateBody = True
isIsolatedKind _             = False

record BranchState where
  constructor MkState
  excl       : SS.SortedSet UOpId
  fromUnique : SS.SortedSet UOpId
  knownTag   : SM.SortedMap UOpId Nat
  parentOf   : SM.SortedMap UOpId UOpId
  childrenOf : SM.SortedMap UOpId (List UOpId)
  projected  : SS.SortedSet (UOpId, Nat)

emptyState : BranchState
emptyState = MkState SS.empty SS.empty SM.empty SM.empty SM.empty SS.empty

-- Revoking a cell invalidates both its projected fields and any parent loan
-- whose deep exclusivity depended on that field staying unshared.
revoke : Nat -> UOpId -> BranchState -> BranchState
revoke fuel root st = revokeDown fuel (revokeUp fuel root st) root
  where
    revokeUp : Nat -> UOpId -> BranchState -> BranchState
    revokeUp Z _ s = s
    revokeUp (S k) u s =
      let s1 = { excl $= SS.delete u } s in
      case SM.lookup u s1.parentOf of
        Nothing => s1
        Just p  => revokeUp k p s1

    revokeDown : Nat -> BranchState -> UOpId -> BranchState
    revokeDown Z s _ = s
    revokeDown (S k) s u =
      let s1 = { excl $= SS.delete u } s
          cs = fromMaybe [] (SM.lookup u s1.childrenOf)
      in foldl (revokeDown k) s1 cs

-- Two tracked operands alias if they are equal or share a loan chain.
lineage : Nat -> SM.SortedMap UOpId UOpId -> UOpId -> List UOpId
lineage Z _ u = [u]
lineage (S k) parents u = case SM.lookup u parents of
  Nothing => [u]
  Just p  => u :: lineage k parents p

hasOverlap : Nat -> SM.SortedMap UOpId UOpId -> UOpId -> UOpId -> Bool
hasOverlap fuel parents a b =
  let la = lineage fuel parents a
      lb = lineage fuel parents b
  in any (`elem` lb) la

hasSelfAlias : Nat -> SM.SortedMap UOpId UOpId -> List UOpId -> Bool
hasSelfAlias _ _ [] = False
hasSelfAlias fuel parents (x :: xs) = any (hasOverlap fuel parents x) xs || hasSelfAlias fuel parents xs

addChild : UOpId -> UOpId -> SM.SortedMap UOpId (List UOpId) -> SM.SortedMap UOpId (List UOpId)
addChild parent child m = SM.insert parent (child :: fromMaybe [] (SM.lookup parent m)) m

sumHasSingleCtor : SM.SortedMap Nat Nat -> Nat -> Bool
sumHasSingleCtor counts sid = SM.lookup sid counts == Just 1

mergeJoinState : BranchState -> BranchState -> BranchState
mergeJoinState a b =
  let kept = foldl (\acc, u => if SS.contains u b.excl then SS.insert u acc else acc)
                   SS.empty (SS.toList a.excl)
      tags = foldl (\acc, (u, t) => if SM.lookup u b.knownTag == Just t then SM.insert u t acc else acc)
                   SM.empty (SM.toList a.knownTag)
  in MkState kept (SS.union a.fromUnique b.fromUnique) tags a.parentOf a.childrenOf a.projected

record FnEnv where
  constructor MkFnEnv
  fnName    : String
  nodeMap   : SM.SortedMap UOpId UOpNode
  rgnMap    : SM.SortedMap RegionId RegionNode
  sigs      : SM.SortedMap FnId (List (Ty, OwnershipMode))
  ctorCount : SM.SortedMap Nat Nat
  fuel      : Nat

checkNonSumUnique : FnGraph -> Either UniquenessRefusal ()
checkNonSumUnique fg = traverse_ checkRgn fg.regions
  where
    checkRgn : RegionNode -> Either UniquenessRefusal ()
    checkRgn r = traverse_ (\a =>
      if a.argMode == Unique && isTrackedNonSumTy a.argTy
        then Left (refuse fg.fnName a.argId "Unique parameter must be a sum type, not a tracked non-sum value")
        else Right ()) r.args

hasUniqueAnywhere : FnGraph -> Bool
hasUniqueAnywhere fg = any (any (\a => a.argMode == Unique) . (.args)) fg.regions

checkCallArgs : FnEnv -> UOpId -> List (Ty, OwnershipMode) -> List UOpId -> BranchState ->
                Either UniquenessRefusal BranchState
checkCallArgs env callId modes args st = do
  let trackedArgs = filter (isTrackedHeapVal env.nodeMap) args
      hasUniqueMode = any (\(_, m) => m == Unique) modes
  if hasUniqueMode && hasSelfAlias env.fuel st.parentOf trackedArgs
    then Left (refuse env.fnName callId "aliased operands passed to Unique parameter")
    else go modes args st
  where
    go : List (Ty, OwnershipMode) -> List UOpId -> BranchState -> Either UniquenessRefusal BranchState
    go ((_, Unique) :: ms) (u :: us) s =
      if not (SS.contains u s.excl)
        then Left (refuse env.fnName u "argument passed to Unique parameter is not exclusively owned")
        else go ms us (revoke env.fuel u s)
    go ((_, Owned) :: ms) (u :: us) s =
      go ms us (if isTrackedHeapVal env.nodeMap u then revoke env.fuel u s else s)
    go ((_, Borrow) :: ms) (_ :: us) s = go ms us s
    go _ (u :: us) s = go [] us (if isTrackedHeapVal env.nodeMap u then revoke env.fuel u s else s)
    go _ [] s = Right s

stepStmt : FnEnv -> UOpNode -> BranchState -> Either UniquenessRefusal BranchState
stepStmt env nd st = case nd.instr of
  InstAlloc AllocCaf => Right st
  InstCon sid cid FreshCell =>
    let tracked = filter (isTrackedHeapVal env.nodeMap) nd.src
        allExcl = all (`SS.contains` st.excl) tracked && not (hasSelfAlias env.fuel st.parentOf tracked)
        st1 = foldl (\acc, u => revoke env.fuel u acc) st tracked
    in Right $ if allExcl
                 then { excl $= SS.insert nd.nodeId, knownTag $= SM.insert nd.nodeId cid } st1
                 else { knownTag $= SM.insert nd.nodeId cid } st1
  InstCon _ _ StaticCell => Right st
  InstCon _ cid (OpenFields _ _) =>
    let tracked = filter (isTrackedHeapVal env.nodeMap) nd.src
        allExcl = all (`SS.contains` st.excl) tracked && not (hasSelfAlias env.fuel st.parentOf tracked)
        st1 = foldl (\acc, u => revoke env.fuel u acc) st tracked
    in Right $ if allExcl
                 then { excl $= SS.insert nd.nodeId, knownTag $= SM.insert nd.nodeId cid } st1
                 else { knownTag $= SM.insert nd.nodeId cid } st1
  InstReuse sid cid _ =>
    let (tok :: fields) = nd.src | [] => Right st
        tracked = filter (isTrackedHeapVal env.nodeMap) fields
        allExcl = all (`SS.contains` st.excl) tracked && not (hasSelfAlias env.fuel st.parentOf tracked)
        st1 = foldl (\acc, u => revoke env.fuel u acc) st tracked
    in Right $ if allExcl && SS.contains tok st.excl
                 then { excl $= SS.insert nd.nodeId, knownTag $= SM.insert nd.nodeId cid } st1
                 else { knownTag $= SM.insert nd.nodeId cid } st1
  InstField sid cid fIdx => case nd.src of
    [p] =>
      let tagOk = sumHasSingleCtor env.ctorCount sid || SM.lookup p st.knownTag == Just cid
          fresh = not (SS.contains (p, fIdx) st.projected)
      in if isTrackedTy nd.ty && SS.contains p st.excl && tagOk && fresh
           then Right $ { excl $= SS.insert nd.nodeId
                        , parentOf $= SM.insert nd.nodeId p
                        , childrenOf $= addChild p nd.nodeId
                        , projected $= SS.insert (p, fIdx)
                        , fromUnique $= if SS.contains p st.fromUnique then SS.insert nd.nodeId else id
                        } st
           else Right st
    _ => Right st
  InstDup => case nd.src of
    [v] => Right (if isTrackedHeapVal env.nodeMap v then revoke env.fuel v st else st)
    _   => Right st
  InstReset _ => case nd.src of
    [x] =>
      if SS.contains x st.fromUnique && not (SS.contains x st.excl)
        then Left (refuse env.fnName x "Unique value was shared before reset")
        else Right (revoke env.fuel x st)
    _ => Right st
  InstCall callee =>
    let modes = fromMaybe [] (SM.lookup callee env.sigs)
    in checkCallArgs env nd.nodeId modes nd.src st
  InstLambda _ _ =>
    Right (foldl (\acc, u => if isTrackedHeapVal env.nodeMap u then revoke env.fuel u acc else acc) st nd.src)
  InstMemoDelay _ _ =>
    Right (foldl (\acc, u => if isTrackedHeapVal env.nodeMap u then revoke env.fuel u acc else acc) st nd.src)
  _ =>
    Right (if nd.op == OpWhere
             then foldl (\acc, u => if isTrackedHeapVal env.nodeMap u then revoke env.fuel u acc else acc) st (drop 1 nd.src)
             else st)

stepStmts : FnEnv -> List UOpId -> BranchState -> Either UniquenessRefusal BranchState
stepStmts _ [] st = Right st
stepStmts env (u :: us) st = case SM.lookup u env.nodeMap of
  Nothing => stepStmts env us st
  Just nd => stepStmt env nd st >>= stepStmts env us

checkRegion : Nat -> FnEnv -> RegionId -> BranchState -> Either UniquenessRefusal ()
checkRegion Z _ _ _ = Right ()
checkRegion (S k) env rid st0 = case SM.lookup rid env.rgnMap of
  Nothing => Right ()
  Just r  => do
    let stStart = if isIsolatedKind r.kind
                    then emptyState
                    else foldl (\acc, a => if a.argMode == Unique && isTrackedTy a.argTy
                                             then { excl $= SS.insert a.argId, fromUnique $= SS.insert a.argId } acc
                                             else acc) st0 r.args
    -- Isolated child regions (lambdas/memos) cannot inherit outer Unique exclusivity.
    st1 <- stepStmts env r.stmts stStart
    case SM.lookup r.term env.nodeMap of
      Nothing => Right ()
      Just term => case term.instr of
        InstTailCall callee => do
          let modes = fromMaybe [] (SM.lookup callee env.sigs)
          _ <- checkCallArgs env term.nodeId modes term.src st1
          Right ()
        InstSwitch arms defR =>
          let scrTag = case term.src of
                         [sc] => case SM.lookup sc env.nodeMap of
                                   Just sn => case (sn.instr, sn.src) of
                                                (InstTag, [target]) => Just target
                                                _                   => Nothing
                                   Nothing => Nothing
                         _ => Nothing
              checkArm : (Integer, RegionId) -> Either UniquenessRefusal ()
              checkArm (key, armR) =
                let armSt = case scrTag of
                              Just t  => { knownTag $= SM.insert t (cast key) } st1
                              Nothing => st1
                in checkRegion k env armR armSt
          in do traverse_ checkArm arms
                checkRegion k env defR st1
        InstJump target => case SM.lookup target env.rgnMap of
          Nothing => Right ()
          Just jr => do
            let pairs = zip jr.args term.src
                bindArg : BranchState -> (BlockArg, UOpId) -> Either UniquenessRefusal BranchState
                bindArg s (a, u) =
                  if a.argMode == Unique && isTrackedTy a.argTy
                    then if SS.contains u st1.excl
                           then Right ({ excl $= SS.insert a.argId, fromUnique $= SS.insert a.argId } s)
                           else Left (refuse env.fnName u "non-exclusive argument jumped to Unique join parameter")
                    else Right $ if isTrackedTy a.argTy && SS.contains u st1.excl
                                   then { excl $= SS.insert a.argId } s
                                   else s
            jSt <- foldlM bindArg st1 pairs
            checkRegion k env target (mergeJoinState jSt st1)
        _ => Right ()

checkFn : SM.SortedMap FnId (List (Ty, OwnershipMode)) -> SM.SortedMap Nat Nat -> FnGraph -> Either UniquenessRefusal ()
checkFn sigs ctorCount fg = do
  checkNonSumUnique fg
  let nodes = SM.fromList (map (\n => (n.nodeId, n)) fg.nodes)
      rgns  = SM.fromList (map (\r => (r.rgnId, r)) fg.regions)
      env   = MkFnEnv fg.fnName nodes rgns sigs ctorCount (S (length fg.nodes + length fg.regions))
  checkRegion (S (length fg.regions)) env fg.root emptyState
  traverse_ (\r => if isIsolatedKind r.kind
                     then checkRegion (S (length fg.regions)) env r.rgnId emptyState
                     else Right ()) fg.regions

||| Verify exclusive ownership for every `Unique` parameter, call site, and reset
||| using a forward, branch-scoped analysis over the module's regions.
public export
checkUniquenessPromises : (m : UIRModule) ->
                          (0 linked : LinkedProof PhPostMemory imports m) ->
                          Either UniquenessRefusal ()
checkUniquenessPromises m _ =
  if not (any hasUniqueAnywhere m.fns) then Right ()
  else
    let sigs = foldl (\acc, fg => case find (\r => r.rgnId == fg.root) fg.regions of
                                    Nothing => acc
                                    Just r  => SM.insert fg.fnId (map (\a => (a.argTy, a.argMode)) r.args) acc)
                     SM.empty m.fns
        ctorCount = foldl (\acc, (sid, cs) => SM.insert sid (length cs) acc) SM.empty m.sums
    in traverse_ (checkFn sigs ctorCount) m.fns
