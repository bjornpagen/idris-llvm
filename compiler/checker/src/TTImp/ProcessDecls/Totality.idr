-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.ProcessDecls.Totality

import Core.Context.Log
import Core.Termination

import Libraries.Data.NameMap

%default covering

checkTotalityOK : {auto c : Ref Ctxt Defs} ->
                  Name -> Core (Maybe Error)
checkTotalityOK (NS _ (MN {})) = pure Nothing -- not interested in generated names
checkTotalityOK (NS _ (CaseBlock {})) = pure Nothing -- case blocks checked elsewhere
checkTotalityOK n
    = do defs <- get Ctxt
         Just gdef <- lookupCtxtExact n (gamma defs)
              | Nothing => pure Nothing
         let fc = location gdef

         let treq = fromMaybe !getDefaultTotalityOption (findSetTotal (flags gdef))

         -- Check positivity even if we're not in a total context
         -- because a definition coming later may need to know it is positive
         case definition gdef of
           TCon {} => ignore $ checkPositive fc n
           _ => pure ()

         -- Once that is done, we build up errors if necessary
         let tot = totality gdef
         log "totality" 3 $ show n ++ " must be: " ++ show treq
         -- Every function's termination verdict is decided here, once, and
         -- recorded, so the TTC holds it for every module and every check
         -- that reaches the function: a verdict is a property of the
         -- function and its callees, all defined by the end of the file.
         -- Only a total function's is reported.
         case treq of
            PartialOK => do ignore $ checkTotal fc n
                            pure Nothing
            CoveringOnly => do ignore $ checkTotal fc n
                               checkCovering fc (isCovering tot)
            Total => checkTotality fc
  where
    checkCovering : FC -> Covering -> Core (Maybe Error)
    checkCovering fc IsCovering = pure Nothing
    checkCovering fc cov
        = pure (Just (NotCovering fc n cov))

    checkTotality : FC -> Core (Maybe Error)
    checkTotality fc
        = do ignore $ logTime "checker.termination" 3 ("Checking Termination " ++ show n) (checkTotal fc n)
             -- ^ checked lazily, so better calculate here
             t <- getTotality fc n
             err <- checkCovering fc (isCovering t)
             maybe (case isTerminating t of
                         NotTerminating p => pure (Just (NotTotal fc n p))
                         _ => pure Nothing)
                   (pure . Just) err

-- Check totality of all the names added in the file, and return a list of
-- totality errors.
-- Do this at the end of processing a file (or a batch of definitions) since
-- they might be mutually dependent so we need all the definitions to be able
-- to check accurately.
export
getTotalityErrors : {auto c : Ref Ctxt Defs} ->
                    Core (List Error)
getTotalityErrors
    = do defs <- get Ctxt
         let names = savedNames defs
         traceCore "checker.totality.reopen" "checker" [] (traverse_ reopen names)
         traceCore "checker.totality.refute_type" "checker" [] (traverse_ refuteType names)
         errs <- traceEach "checker.totality_def" show checkTotalityOK names
         pure (mapMaybe id errs)
