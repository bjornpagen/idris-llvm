module Edited

import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Samples
import UOp.Arena
import UOp.Id.Numbered
import UOp.Module
import UOp.Pass.Carrier
import UOp.Pass.DirectResult.Owner

%default total

export
observations : List (String,Bool)
observations =
 let prior = the (FnId -> Bool) (const False)
     view = \e => observeCalls (input e)
     accepted : Edit -> Maybe Image
     accepted = \e => do
       Element out _ <- offer (view e) prior
       pure out
 in case accepted Initial of
      Nothing => [("ordinary transfer absent",False)]
      Just out =>
        let valid : Edit -> Image -> Bool
            valid e = checkOwnerTransfers (view e) prior
            stale : Edit -> Bool
            stale e = linked e && isJust (accepted e) && not (valid e out)
            declined : Edit -> Bool
            declined e = linked e && isNothing (accepted e) && not (valid e out)
        in [ ("original linked", linked Initial)
           , ("one claim", length out.receipts == 1)
           , ("fresh", valid Initial out)
           , ("removed reader location", stale MissingBlame)
           , ("different receiver location", stale EndBlame)
           , ("immediate tail terminator", stale Tail)
           , ("same IDs and signature, different observed field", stale Swapped)
           , ("same graph, changed source position", stale Blame)
           , ("rescheduled receiver projections", declined ReceiverOrder)
           , ("new use after successor", declined Held)
           , ("intervening read before receiver", declined NoInline)
           , ("multiple incoming occurrences", declined SecondConsumer)
           , ("one external and one self edge", declined Recursive)
           , ("changed protected set", not (checkOwnerTransfers (view Initial) (== 1) out))
           , ("removed receipt", not (valid Initial ({receipts := []} out)))
           , ("removed body", not (valid Initial ({bodies := SM.delete 1 out.bodies} out))) ]
