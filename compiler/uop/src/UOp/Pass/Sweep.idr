-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep

import Data.Nat
import Linear.ST
import UOp.Arena
import UOp.Module

%hide Prelude.(>>)
%default total

public export
data Verdict : (0 stable, task : Type) -> Type where
  Reuse : (0 why : stable) -> Verdict stable task
  Run : task -> Verdict stable task

export
planned : (job : Maybe a) -> Verdict (job = Nothing) a
planned Nothing = Reuse Refl
planned (Just work) = Run work

-- Compaction may move the root. Only the slot supplies the function binder.
public export
data Edit : (0 f : FnGraph) -> Type where
  Keep : Edit f
  Replace : RegionId -> List UOpNode -> List RegionNode -> Edit f

install : (f : FnGraph) -> Edit f -> FnGraph
install f Keep = f
install f (Replace root ns rs) = MkFnGraph f.fnId f.fnName f.retTy root ns rs

-- The consumed prefix relates the actual remaining suffix to the accumulator.
-- Only a worker return can discharge a Run, even if the worker kept its input.
data Dispatch : {0 a, b : Type} -> (0 f : FnGraph) -> Verdict a b -> FnGraph -> Type where
  Skipped : {0 why : a} -> Dispatch {a} {b} f (Reuse why) f
  Entered : {0 job : b} -> (0 e : Edit f) -> Dispatch {a} {b} f (Run job) (install f e)

data Swept : (0 stable, task : FnGraph -> Type) -> List FnGraph -> List FnGraph -> List FnGraph -> Type where
  Begin : Swept stable task xs xs []
  Step : (0 prev : Swept stable task xs (f :: fs) acc) ->
         (0 pick : Verdict (stable f) (task f)) -> (0 paid : Dispatch f pick g) ->
         Swept stable task xs fs (g :: acc)

0 admitted : Swept a b xs fs acc -> Nat
admitted Begin = 0
admitted (Step t (Reuse _) _) = admitted t
admitted (Step t (Run _) _) = S (admitted t)

0 entries : Swept a b xs fs acc -> Nat
entries Begin = 0
entries (Step t _ Skipped) = entries t
entries (Step t _ (Entered _)) = S (entries t)

0 Account : Swept a b xs fs acc -> Type
Account t = (entries t = admitted t, LTE (length fs + entries t) (length xs),
             reverseOnto (map (.fnId) fs) (map (.fnId) acc) = map (.fnId) xs)

0 account : (t : Swept a b xs fs acc) -> Account t
account {xs} Begin = (Refl, rewrite plusZeroRightNeutral (length xs) in reflexive, Refl)
account (Step t _ Skipped) =
  let (eq, bound, order) = account t in (eq, lteSuccLeft bound, order)
account {fs} (Step t _ (Entered Keep)) =
  let (eq, bound, order) = account t in
  (cong S eq, rewrite sym (plusSuccRightSucc (length fs) (entries t)) in bound, order)
account {fs} (Step t _ (Entered (Replace _ _ _))) =
  let (eq, bound, order) = account t in
  (cong S eq, rewrite sym (plusSuccRightSucc (length fs) (entries t)) in bound, order)

-- Joining adjacent intervals adds worker entries and unions their changed
-- keys. Keys are in reverse visit order and disjoint on the linked input.
0 touched : Swept a b xs fs acc -> List FnId
touched Begin = []
touched (Step t _ Skipped) = touched t
touched (Step t _ (Entered Keep)) = touched t
touched (Step {f} t _ (Entered (Replace _ _ _))) = f.fnId :: touched t

0 joinSweeps : Swept a b xs ys pre -> Swept a b ys zs post -> Swept a b xs zs (post ++ pre)
joinSweeps p Begin = p
joinSweeps p (Step q d e) = Step (joinSweeps p q) d e

0 joined : (p : Swept a b xs ys pre) -> (q : Swept a b ys zs post) ->
           (entries (joinSweeps p q) = entries q + entries p, touched (joinSweeps p q) = touched q ++ touched p)
joined p Begin = (Refl, Refl)
joined p (Step q _ Skipped) = joined p q
joined p (Step q _ (Entered Keep)) = let (eq, keys) = joined p q in (cong S eq, keys)
joined p (Step {f} q _ (Entered (Replace _ _ _))) =
  let (eq, keys) = joined p q in (cong S eq, cong (f.fnId ::) keys)

withFns : List FnGraph -> UIRModule -> UIRModule
withFns fs m = { fns := fs } m

-- The policy functions index the result, including their captured facts.
-- The trace, its accounting and the equation for the output are all erased.
export
data Completed : {0 s : Type} -> {0 stable, task : FnGraph -> Type} ->
                 (0 input : UIRModule) ->
                 (0 decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
                 (0 worker : (f : FnGraph) -> task f -> ST s (Edit f)) -> Type where
  Closed : {0 s : Type} -> {0 stable, task : FnGraph -> Type} -> {0 input : UIRModule} ->
           {0 decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))} ->
           {0 worker : (f : FnGraph) -> task f -> ST s (Edit f)} ->
           {0 rev : List FnGraph} -> (out : UIRModule) ->
           (0 same : out = withFns (reverse rev) input) ->
           (0 t : Swept stable task input.fns [] rev) -> (0 paid : Account t) ->
           Completed {s} {stable} {task} input decide worker

export
output : {0 s : Type} -> {0 stable, task : FnGraph -> Type} ->
         {0 input : UIRModule} -> {0 decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))} ->
         {0 worker : (f : FnGraph) -> task f -> ST s (Edit f)} ->
         Completed {s} {stable} {task} input decide worker -> UIRModule
output (Closed out _ _ _) = out

-- Passing a head on unchanged is already paid. A launch must instead
-- produce that payment for its actual output before the suffix is usable.
data Grant : (0 f : FnGraph) -> (0 ans : Type) -> (0 next : FnGraph -> Type) -> Type where
  Inert : (1 paid : next f) -> Grant f ans next
  Launch : (1 start : ((g : FnGraph) -> (1 paid : next g) -> ans) -> ans) -> Grant f ans next

-- Explicit erased arguments keep recursive calls from wrapping ask again.
walk : {0 cursor : List FnGraph -> List FnGraph -> Type} -> {0 ans : Type} ->
       (ask : (0 fs, acc : List FnGraph) -> (f : FnGraph) -> (1 atHead : cursor (f :: fs) acc) ->
              ((1 grant : Grant f ans (\g => cursor fs (g :: acc))) -> ans) -> ans) ->
       (finish : (acc : List FnGraph) -> (1 end : cursor [] acc) -> ans) ->
       (todo, acc : List FnGraph) -> (1 here : cursor todo acc) -> ans
walk ask finish [] rev here = finish rev here
walk {cursor} ask finish (f :: fs) rev here = ask fs rev f here (\grant => case grant of
  Inert paid => walk {cursor} ask finish fs (f :: rev) paid
  Launch start => start (\g, paid => walk {cursor} ask finish fs (g :: rev) paid))

data Cursor : (0 a, b : FnGraph -> Type) -> List FnGraph -> List FnGraph -> List FnGraph -> Type where
  AtSlot : (0 t : Swept a b xs fs acc) -> Cursor a b xs fs acc

export
sweep : {0 stable, task : FnGraph -> Type} -> (input : UIRModule) ->
        (decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
        (worker : (f : FnGraph) -> task f -> ST s (Edit f)) ->
        (changed : FnId -> ST s ()) -> ST s (Completed {s} {stable} {task} input decide worker)
sweep {s} {stable} {task} input decide worker changed =
  walk {cursor = Cursor stable task input.fns} {ans = ST s Result} ask finish input.fns [] (AtSlot Begin)
  where
    0 Result : Type
    Result = Completed {s} {stable} {task} input decide worker
    0 Here : List FnGraph -> List FnGraph -> Type
    Here = Cursor stable task input.fns

    finish : (rev : List FnGraph) -> (1 end : Here [] rev) -> ST s Result
    finish rev (AtSlot t) = pure (Closed {rev} (withFns (reverse rev) input) Refl t (account t))

    ask : (0 fs, acc : List FnGraph) -> (f : FnGraph) -> (1 atHead : Here (f :: fs) acc) ->
          ((1 grant : Grant f (ST s Result) (\g => Here fs (g :: acc))) -> ST s Result) -> ST s Result
    ask _ _ f (AtSlot t) send = decide f >>= \v => case v of
      Reuse why => send (Inert (AtSlot (Step t (Reuse why) Skipped)))
      Run job => send (Launch (\next => do
        edit <- worker f job
        case edit of
          Keep => pure ()
          Replace {} => changed f.fnId
        next (install f edit) (AtSlot (Step t (Run job) (Entered edit)))))

-- A node-only edit leaves the signature intact. Carry just the changed
-- graphs beside the ordinary cursor; the proof plugs in the unseen suffix.
data Revising : (0 a, b : FnGraph -> Type) -> List FnGraph -> List FnGraph -> List FnGraph -> Type where
  AtBody : (owed : List FnGraph) -> (0 t : Swept a b before fs acc) ->
           (0 resume : (xs, ys : List FnGraph) -> BodyEdits (\_ => ()) fs xs ys ->
                       BodyEdits (\_ => ()) before (reverseOnto xs acc) (reverseOnto ys owed)) ->
           Revising a b before fs acc

export
reviseNodes : {0 stable, task : FnGraph -> Type} -> (input : UIRModule) ->
              (decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
              (worker : (f : FnGraph) -> task f -> ST s (Maybe (List UOpNode))) ->
              ST s (BodyRevision (\_ => ()) input.fns)
reviseNodes {s} {stable} {task} input decide worker =
  walk {cursor = Revising stable task input.fns} {ans = ST s Result} ask finish input.fns []
       (AtBody [] Begin (\_, _, rest => rest))
  where
    0 Result : Type
    Result = BodyRevision (\_ => ()) input.fns
    0 Here : List FnGraph -> List FnGraph -> Type
    Here = Revising stable task input.fns

    finish : (rev : List FnGraph) -> (1 end : Here [] rev) -> ST s Result
    finish rev (AtBody owed t resume) = close (account t)
      where
        close : (0 paid : Account t) -> ST s Result
        close _ = pure (Revised (reverseOnto [] rev) (reverseOnto [] owed) (resume [] [] Unedited))

    ask : (0 fs, acc : List FnGraph) -> (f : FnGraph) -> (1 atHead : Here (f :: fs) acc) ->
          ((1 grant : Grant f (ST s Result) (\g => Here fs (g :: acc))) -> ST s Result) -> ST s Result
    ask fs acc f (AtBody owed t resume) send =
      let keep : (0 pick : Verdict (stable f) (task f)) -> (0 paid : Dispatch f pick f) -> Here fs (f :: acc)
          keep pick paid = AtBody owed (Step t pick paid)
            (\xs, ys, rest => resume (f :: xs) ys (RetainedBody () rest))
      in decide f >>= \v => case v of
        Reuse why => send (Inert (keep (Reuse why) Skipped))
        Run job => send (Launch (\next => do
          Just ns <- worker f job | Nothing => next f (keep (Run job) (Entered Keep))
          let submit : (g : FnGraph) -> (0 entered : Dispatch {a = stable f} {b = task f} f (Run job) g) ->
                       (0 same : graphSignature g = graphSignature f) -> ST s Result
              submit g entered same = next g (AtBody (g :: owed) (Step t (Run job) entered)
                (\xs, ys, rest => resume (g :: xs) (g :: ys) (ReplacedBody same rest)))
          submit (MkFnGraph f.fnId f.fnName f.retTy f.root ns f.regions) (Entered (Replace f.root ns f.regions)) Refl))

