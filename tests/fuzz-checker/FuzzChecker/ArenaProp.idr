-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Property 1: `TermArena` hash-consing deduplication, structural AST
||| bijection, cold `TermFC` isolation, DAG sharing, and rehash invariance.
module FuzzChecker.ArenaProp

import Core.FastKernel.TermArena
import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import FuzzChecker.AST
import FuzzChecker.Gen
import Linear.ST
import Test.Search

%default total

------------------------------------------------------------------------------
-- Arena Insertion & Readback Helpers
------------------------------------------------------------------------------

||| Intern an unscoped `UExpr` into `TermArena` attaching cold location `fc`.
public export
internUExprFC : TermArena s -> TermFC -> UExpr -> ST s TermId
internUExprFC a fc u = case u of
  UVar ix         => internFC a fc (TLocal ix)
  UGlobal d       => internFC a fc (TRef d)
  ULam b          => do bt <- internUExprFC a fc b; internFC a fc (TLam bt)
  UPi r d c       => do dt <- internUExprFC a fc d; ct <- internUExprFC a fc c; internFC a fc (TPi r dt ct)
  UApp f x        => do ft <- internUExprFC a fc f; xt <- internUExprFC a fc x; internFC a fc (TApp ft xt)
  ULet v t b      => do vt <- internUExprFC a fc v; tt <- internUExprFC a fc t; bt <- internUExprFC a fc b; internFC a fc (TLet vt tt bt)
  ULit n          => internFC a fc (TLit n)
  UPrim op x y    => do xt <- internUExprFC a fc x; yt <- internUExprFC a fc y; internFC a fc (TPrimOp op xt yt)
  UCon tg ar      => internFC a fc (TCon tg ar)
  UProj i x       => do xt <- internUExprFC a fc x; internFC a fc (TProj i xt)
  UIf c t e       => do ct <- internUExprFC a fc c; tt <- internUExprFC a fc t; et <- internUExprFC a fc e; internFC a fc (TIf ct tt et)
  UMatchTag g s h m => do
    st <- internUExprFC a fc s; ht <- internUExprFC a fc h; mt <- internUExprFC a fc m
    internFC a fc (TMatchTag g st ht mt)
  UType           => internFC a fc TType

||| Structural readback of `TermId` from `TermArena` into pure `UExpr`.
public export
readbackUExpr : TermArena s -> TermId -> Nat -> ST s (Maybe UExpr)
readbackUExpr _ _ Z = pure Nothing
readbackUExpr a tid (S k) = case !(readTerm a tid) of
  TLocal ix         => pure (Just (UVar ix))
  TRef d            => pure (Just (UGlobal d))
  TLam b            => map (map ULam) (readbackUExpr a b k)
  TPi r d c         => do
    md <- readbackUExpr a d k
    mc <- readbackUExpr a c k
    pure [| UPi (pure r) md mc |]
  TApp f x          => do
    mf <- readbackUExpr a f k
    mx <- readbackUExpr a x k
    pure [| UApp mf mx |]
  TLet v t b        => do
    mv <- readbackUExpr a v k
    mt <- readbackUExpr a t k
    mb <- readbackUExpr a b k
    pure [| ULet mv mt mb |]
  TLit n            => pure (Just (ULit n))
  TPrimOp op x y    => do
    mx <- readbackUExpr a x k
    my <- readbackUExpr a y k
    pure [| UPrim (pure op) mx my |]
  TCon tg ar        => pure (Just (UCon tg ar))
  TProj i x         => map (map (UProj i)) (readbackUExpr a x k)
  TIf c t e         => do
    mc <- readbackUExpr a c k
    mt <- readbackUExpr a t k
    me <- readbackUExpr a e k
    pure [| UIf mc mt me |]
  TMatchTag g s h m => do
    ms <- readbackUExpr a s k
    mh <- readbackUExpr a h k
    mm <- readbackUExpr a m k
    pure [| UMatchTag (pure g) ms mh mm |]
  TType             => pure (Just UType)

buildDagPair : TermArena s -> TermFC -> TermId -> TermId -> Nat -> ST s TermId
buildDagPair _ _ _ cur Z = pure cur
buildDagPair a fc hd cur (S k) = do
  p1 <- internFC a fc (TApp hd cur)
  p2 <- internFC a fc (TApp p1 cur)
  buildDagPair a fc hd p2 k

------------------------------------------------------------------------------
-- Feature Extraction
------------------------------------------------------------------------------

collectArenaFeats : UExpr -> List (Situation ArenaFeat)
collectArenaFeats u = case u of
  UVar _          => [Single AFVar]
  UGlobal _       => []
  ULam b          => Single AFLam :: collectArenaFeats b
  UPi _ d c       => Single AFPi :: collectArenaFeats d ++ collectArenaFeats c
  UApp f x        => Single AFApp :: collectArenaFeats f ++ collectArenaFeats x
  ULet v t b      => Single AFLet :: collectArenaFeats v ++ collectArenaFeats t ++ collectArenaFeats b
  ULit _          => [Single AFLit]
  UPrim _ x y     => Single AFPrim :: collectArenaFeats x ++ collectArenaFeats y
  UCon _ _        => [Single AFCon]
  UProj _ x       => Single AFProj :: collectArenaFeats x
  UIf c t e       => Single AFIf :: collectArenaFeats c ++ collectArenaFeats t ++ collectArenaFeats e
  UMatchTag _ s h m => Single AFMatch :: collectArenaFeats s ++ collectArenaFeats h ++ collectArenaFeats m
  UType           => []

------------------------------------------------------------------------------
-- Property Check & Planted Kill
------------------------------------------------------------------------------

record ArenaRun where
  constructor MkArenaRun
  tid1, tid2, dag1, dag2, perturbedId : TermId
  readback1, readback2                : Maybe UExpr
  cnt1, cnt2, hits1, hits2            : Nat
  dagNodesAdded                       : Nat
  storedFC                            : TermFC

runArenaCheck : Bool -> ArenaCase -> ArenaRun
runArenaCheck dropDedup c = runST (\s => do
  a <- newTermArena c.initCap
  let u = eraseExpr c.expr
  t1 <- internUExprFC a c.fcA u
  cnt1 <- termCount a
  hits1 <- hashHits a
  -- Re-insert identical AST with distinct cold FC
  t2 <- if dropDedup
          then do idx <- pushSTVec a.nodes !(readTerm a t1)
                  _ <- pushSTVec a.coldFC c.fcB
                  pure (MkTermId (cast idx))
          else internUExprFC a c.fcB u
  cnt2 <- termCount a
  hits2 <- hashHits a
  rb1 <- readbackUExpr a t1 2000
  rb2 <- readbackUExpr a t2 2000
  fc0 <- readTermFC a t1
  -- Build shared DAG twice with distinct cold FCs
  pairHd <- internFC a c.fcA (TCon 1 2)
  cntBeforeDag <- termCount a
  d1 <- buildDagPair a c.fcA pairHd t1 c.dupDepth
  cntAfterDag1 <- termCount a
  d2 <- if dropDedup
          then do idx <- pushSTVec a.nodes !(readTerm a d1)
                  _ <- pushSTVec a.coldFC c.fcB
                  pure (MkTermId (cast idx))
          else buildDagPair a c.fcB pairHd t2 c.dupDepth
  -- Distinct perturbed term must receive a strictly different TermId
  lit1 <- internFC a c.fcA (TLit 1)
  pert <- internFC a c.fcA (TPrimOp OpAdd t1 lit1)
  pure (MkArenaRun t1 t2 d1 d2 pert rb1 rb2 cnt1 cnt2 hits1 hits2 (minus cntAfterDag1 cntBeforeDag) fc0))

verifyArenaRun : ArenaCase -> ArenaRun -> Either String ()
verifyArenaRun c r = do
  let u = eraseExpr c.expr
  -- 1. Structural bijection (exact AST roundtrip via Oracle.agree)
  case agree (exactShow {a = Maybe UExpr}) (MkSides ("Original", Just u) ("Readback1", r.readback1) [("Readback2", r.readback2)]) of
    Left d  => Left ("structural readback mismatch: " ++ show d)
    Right () => Right ()
  -- 2. Hash-consing deduplication: identical subterms produce identical TermId
  case agree (exactShow {a = TermId}) (MkSides ("FirstInsert", r.tid1) ("SecondInsert", r.tid2) []) of
    Left d  => Left ("hash-consing failed to deduplicate identical AST: " ++ show d)
    Right () => Right ()
  -- 3. Re-insertion adds zero new arena nodes and records >= 1 hash hit
  unless (r.cnt2 == r.cnt1) $
    Left ("re-inserting identical AST grew arena from " ++ show r.cnt1 ++ " to " ++ show r.cnt2)
  unless (r.hits2 > r.hits1) $
    Left ("re-inserting identical AST did not increment hashHits (" ++ show r.hits1 ++ " -> " ++ show r.hits2 ++ ")")
  -- 4. Cold FC isolation: second insert's FC never overwrites original cold FC
  unless (r.storedFC == c.fcA) $
    Left ("cold TermFC overwritten on hash hit")
  -- 5. DAG sharing: linear growth (<= 2 * dupDepth) and identical TermId on rebuild
  unless (r.dag1 == r.dag2) $
    Left ("shared DAG rebuild produced distinct TermIds: " ++ show r.dag1 ++ " /= " ++ show r.dag2)
  unless (r.dagNodesAdded <= c.dupDepth * 2) $
    Left ("shared DAG grew super-linearly: added " ++ show r.dagNodesAdded ++ " nodes for depth " ++ show c.dupDepth)
  -- 6. Distinctness: structurally different term receives distinct TermId
  when (r.perturbedId == r.tid1) $
    Left ("distinct perturbed term collided with original TermId " ++ show r.tid1)

checkArenaCase : ArenaCase -> Either String (List (Situation ArenaFeat))
checkArenaCase c = do
  let r = runArenaCheck False c
  verifyArenaRun c r
  let baseFeats = collectArenaFeats (eraseExpr c.expr)
      dagFeats  = if c.dupDepth > 0 then [Single AFDagShare] else []
      rehFeats  = if c.initCap <= 16 then [Single AFRehash] else []
  Right (baseFeats ++ dagFeats ++ rehFeats)

requiredArenaSituations : List (Situation ArenaFeat)
requiredArenaSituations =
  [ Single AFVar, Single AFApp, Single AFLam, Single AFPi, Single AFLet
  , Single AFLit, Single AFPrim, Single AFCon, Single AFProj, Single AFIf
  , Single AFMatch, Single AFDagShare, Single AFRehash
  ]

killDroppedDedup : Kill ArenaCase
killDroppedDedup = MkKill
  "dropped-hash-cons-dedup"
  "allocating fresh TermId without hash-consing dedup must be caught on Witness phase"
  (\c => verifyArenaRun c (runArenaCheck True c))

public export
arenaProperty : NamedProperty
arenaProperty = named "checker-term-arena" $ explore $ MkExploreSpec
  (Plain genArenaCase)
  requiredArenaSituations
  checkArenaCase
  show
  []
  [killDroppedDedup]
  (MkBudget 60 80 Nothing (Bounded 400))
