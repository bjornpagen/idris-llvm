-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Non-recursive top-level declaration and clause parsers for Idris 2.
module Idris.Parser.Decl

import Idris.Parser.Common
import Idris.Parser.ExprAtom
import Idris.Parser.Expr
import Parser.Rule.Source

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

export
parseWhereBlock : Int -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                  PState rem -> IO (PRes True rem (List PDecl))
parseWhereBlock col env rec le st =
  case !(expectKw KwWhere env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(parseBlockAfter col env rec.acc (transitive (stepLte lt1) le) st1 (\ind, leStep, s => callDecl rec env (ltLe leStep (transitive (stepLt lt1) le)) ind s)) of
        DOk le2 st2 ds => pure (DOk (stepAdd lt1 le2) st2 (collectDefs ds))
        DErr st2 sev es => pure (DErr st2 sev es)


export
parsePlainBinder : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PlainBinder)
parsePlainBinder indents env rec le st =
  case !(withFC env st (parseUserName env)) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 nm =>
      case !(expectSym SymColon env st1) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 () =>
          let 0 lt12 = stepAdd lt1 lt2 in
          case !(parseTypeExpr pdef indents env rec (lteSuccLeft (transitive (stepLt lt12) le)) st2) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk lt3 st3 ty => pure (DOk (stepAdd lt12 lt3) st3 (MkWithName nm ty))


export
parseBasicMultiBinder : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                        PState rem -> IO (PRes True rem BasicMultiBinder)
parseBasicMultiBinder indents env rec le st =
  case !(parseMultiplicity env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk le1 st1 rig =>
      case !(parseSepBy1 rec.acc (transitive (stepLte le1) le) st1 (expectSym SymComma env)
               (\_, s => withFC env s (parseUserName env))) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 nms =>
          case !(expectSym SymColon env st2) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk lt3 st3 () =>
              let 0 lt123 = stepAdd (stepAdd le1 lt2) lt3 in
              case !(parseTypeExpr pdef indents env rec (lteSuccLeft (transitive (stepLt lt123) le)) st3) of
                DErr st4 sev es => pure (DErr st4 sev es)
                DOk lt4 st4 ty => pure (DOk (stepAdd lt123 lt4) st4 (MkBasicMultiBinder rig nms ty))


export
parseTyDecls : ({0 r : Nat} -> PState r -> IO (PRes True r Name)) ->
               String -> IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
               PState rem -> IO (PRes True rem PTypeDecl)
parseTyDecls declName predoc indents env rec le st =
  case !(withBounds env st (\s =>
         case !(parseSepBy1 rec.acc le s (expectSym SymComma env) (\leStep, s' =>
                case !(parseOptDocumentation env rec.acc (transitive leStep le) s') of
                  DErr s1 sev es => pure (DErr s1 sev es)
                  DOk le1 s1 d =>
                    case !(withFC env s1 declName) of
                      DOk lt2 s2 nm => pure (DOk (stepAdd le1 lt2) s2 (d, nm))
                      DErr s2 sev es => pure (DErr s2 sev es))) of
           DErr s1 sev es => pure (DErr s1 sev es)
           DOk lt1 s1 docns =>
             case !(withBounds env s1 (expectSym SymColon env)) of
               DErr s2 sev es => pure (DErr s2 sev es)
               DOk lt2 s2 b =>
                 let 0 lt12 = stepAdd lt1 lt2 in
                 case !(mustWorkBecause b.bounds "Expected a type declaration" env s2
                          (parseTypeExpr pdef indents env rec (lteSuccLeft (transitive (stepLt lt12) le)))) of
                   DOk lt3 s3 ty => pure (DOk (stepAdd lt12 lt3) s3 (docns, ty))
                   DErr s3 sev es => pure (DErr s3 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 bs =>
      case !(checkAtEnd indents env st1) of
        DCErr st2 sev es => pure (DErr st2 sev es)
        DCOk st2 =>
          let (docns, ty) = bs.val in
          pure (DOk lt st2 (MkFCVal (boundToFC env.origin bs) (MkPTy docns predoc ty)))


export
parseWithProblem : Int -> IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PWithProblem)
parseWithProblem col indents env rec le st =
  case !(parseMultiplicity env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk le1 st1 rig =>
      case !(mustWorkIO (withBounds env st1 (expectSym SymParen env))) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 start =>
          let 0 lt12 = stepAdd le1 lt2 in
          case !(parseBracketedExpr start indents env rec (transitive (stepLt lt12) le) st2) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk lt3 st3 wval =>
              let 0 lt123 = stepAdd lt12 lt3 in
              case !(optMaybe st3 (\s =>
                     case !(expectKw KwProof env s) of
                       DErr s1 sev es => pure (DErr s1 sev es)
                       DOk ltP s1 () =>
                         case !(parseMultiplicity env s1) of
                           DErr s2 sev es => pure (DErr s2 sev es)
                           DOk leR s2 prig =>
                             case !(parseUserName env s2) of
                               DOk ltU s3 pnm => pure (DOk (stepAdd (stepAdd ltP leR) ltU) s3 (prig, pnm))
                               DErr s3 sev es => pure (DErr s3 sev es))) of
                DErr st4 sev es => pure (DErr st4 sev es)
                DOk le4 st4 prf => pure (DOk (stepAdd lt123 le4) st4 (MkPWithProblem rig wval prf))


export
parseRHS : (withArgs : Nat) -> WithBounds t -> Int -> IndentInfo ->
           (PTerm, List (FC, PTerm)) -> PRead ->
           {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PClause)
parseRHS withArgs start col indents lhs env rec lt st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYM_EQUALS then
    case !(withBounds env st (\s =>
           case !(stepToken env s) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 _ =>
               case !(checkContinue indents env s1) of
                 DCErr s2 _ es => pure (DErr s2 Fatal es)
                 DCOk s2 =>
                   case !(parseTypeExpr pdef indents env rec (lteSuccLeft (transitive (stepLt lt1) (lteSuccLeft lt))) s2) of
                     DErr s3 _ es => pure (DErr s3 Fatal es)
                     DOk lt2 s3 rhs =>
                       let 0 lt12 = stepAdd lt1 lt2 in
                       case !(optWith [] s3 (parseWhereBlock col env rec (lteSuccLeft (transitive (stepLt lt12) (lteSuccLeft lt))))) of
                         DOk le3 s4 ws => pure (DOk (stepAdd lt12 le3) s4 (rhs, ws))
                         DErr s4 _ es => pure (DErr s4 Fatal es))) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk sp st1 b =>
        case !(checkAtEnd indents env st1) of
          DCErr st2 _ _ => do
            loc <- tapeBoundsIO env.tape (dsPos st2)
            fatalLocMsg loc "Not the end of a block entry, check indentation" env st2
          DCOk st2 =>
            let (rhs, ws) = b.val
                fc = boundToFC env.origin (mergeBounds start b)
            in pure (DOk sp st2 (MkPatClause fc (applyWithArgs lhs) rhs ws))
    else if t == TOK_KW_WITH then
      case !(withBounds env st (\s =>
             case !(stepToken env s) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk lt1 s1 _ =>
                 case !(parseWithFlags env rec.acc (lteSuccLeft (transitive (stepLt lt1) (lteSuccLeft lt))) s1) of
                   DErr s2 sev es => pure (DErr s2 sev es)
                   DOk le2 s2 flags =>
                     let 0 lt12 = stepAdd lt1 le2 in
                     case !(parseSepBy1 rec.acc (transitive (stepLte lt12) (lteSuccLeft lt)) s2 (expectSym SymBar env)
                              (\leStep, s' => parseWithProblem col indents env rec (lteSuccLeft (ltLe leStep (transitive (stepLt lt12) (lteSuccLeft lt)))) s')) of
                       DErr s3 sev es => pure (DErr s3 sev es)
                       DOk lt3 s3 wps =>
                         let 0 lt123 = stepAdd lt12 lt3 in
                         case !(mustWorkIO (
                                parseNonEmptyBlockAfter col env rec.acc (transitive (stepLte lt123) (lteSuccLeft lt)) s3
                                  (\ind, leStep, s' => callClause rec env (ltLe leStep (transitive (stepLt lt123) (lteSuccLeft lt))) (S (length wps.tail) + withArgs) (Just lhs) ind s'))) of
                           DOk lt4 s4 ws => pure (DOk (stepAdd lt123 lt4) s4 (flags, wps, forget ws))
                           DErr s4 sev es => pure (DErr s4 sev es))) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk sp st1 b =>
          let (flags, wps, ws) = b.val
              fc = boundToFC env.origin (mergeBounds start b)
          in pure (DOk sp st1 (MkWithClause fc (applyWithArgs lhs) wps flags ws))
    else if t == TOK_KW_IMPOSSIBLE then
      case !(withBounds env st (stepToken env)) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk sp st1 end =>
          case !(checkAtEnd indents env st1) of
            DCErr st2 sev es => pure (DErr st2 sev es)
            DCOk st2 =>
              pure (DOk sp st2 (MkImpossible (boundToFC env.origin (mergeBounds start end)) (applyWithArgs lhs)))
    else failExp (ExpSym SymEquals) env st


export
parseClause : (withArgs : Nat) -> IMaybe (isSucc withArgs) (PTerm, List (FC, PTerm)) ->
              IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
              PState rem -> IO (PRes True rem PClause)
parseClause withArgs mlhs indents env rec le st =
  case !(withBounds env st (\s => do
         let pos = dsPos s
         col <- tapeStartColIO env.tape pos
         case !(parseClauseLHS withArgs mlhs s) of
           DErr s1 sev es => pure (DErr s1 sev es)
           DOk lt1 s1 lhsws =>
             case !(parseMany rec.acc (transitive (stepLte lt1) le) s1 (\leStep, s' =>
                    case !(expectSym SymBar env s') of
                      DErr s2 sev es => pure (DErr s2 sev es)
                      DOk ltB s2 () =>
                        case !(withBounds env s2 (parseExpr plhs indents env rec (lteSuccLeft (ltLe (transitive (stepLte ltB) leStep) (transitive (stepLt lt1) le))))) of
                          DOk ltE s3 tm => pure (DOk (stepAdd ltB ltE) s3 (boundToFC env.origin tm, tm.val))
                          DErr s3 sev es => pure (DErr s3 sev es))) of
               DOk le2 s2 extra =>
                 pure (DOk (stepAdd lt1 le2) s2 (col, mapSnd (++ extra) lhsws))
               DErr s2 sev es => pure (DErr s2 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 b =>
      let (col, lhs) = b.val
          extra = snd lhs
      in if withArgs /= length extra then
           fatalMsg ("Wrong number of 'with' arguments: expected " ++ show withArgs
                     ++ " but got " ++ show (length extra)) env st1
         else
           case !(parseRHS withArgs b col indents lhs env rec (transitive (stepLt lt1) le) st1) of
             DOk lt2 st2 c => pure (DOk (stepAdd lt1 lt2) st2 c)
             DErr st2 sev es => pure (DErr st2 sev es)
  where
    parseClauseLHS : (w : Nat) -> IMaybe (isSucc w) (PTerm, List (FC, PTerm)) ->
                     PState rem -> IO (PRes True rem (PTerm, List (FC, PTerm)))
    parseClauseLHS Z Nothing s =
      case !(parseOpExpr plhs indents env rec le s) of
        DOk lt s1 e => pure (DOk lt s1 (e, []))
        DErr s1 sev es => pure (DErr s1 sev es)
    parseClauseLHS (S _) (Just lhsParent) s =
      case !(parseOpExpr plhs indents env rec le s) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt s1 (PImplicit fc) => pure (DOk lt s1 (relocateLHS (virtualiseFC fc) lhsParent))
        DOk lt s1 e              => pure (DOk lt s1 (e, []))

-- --------------------------------------------------------------------------
-- Data, record, interface, implementation, parameter, directive declarations
-- --------------------------------------------------------------------------


export
parseSimpleCon : PTerm -> IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes True rem PTypeDecl)
parseSimpleCon ret indents env rec le st =
  case !(withBounds env st (\s =>
         case !(parseOptDocumentation env rec.acc le s) of
           DErr s1 sev es => pure (DErr s1 sev es)
           DOk le1 s1 cdoc =>
             case !(withFC env s1 (parseDataConName env)) of
               DErr s2 sev es => pure (DErr s2 sev es)
               DOk lt2 s2 cname =>
                 let 0 lt12 = stepAdd le1 lt2 in
                 case !(parseMany rec.acc (transitive (stepLte lt12) le) s2 (\leStep, s' => withFC env s' (parseArgExpr plhs indents env rec (lteSuccLeft (ltLe leStep (transitive (stepLt lt12) le)))))) of
                   DErr s3 sev es => pure (DErr s3 sev es)
                   DOk le3 s3 params =>
                     case traverse conArg (concat (map distribData params)) of
                       Nothing => fatalMsg "Named arguments not allowed in ADT constructors" env s3
                       Just args =>
                         pure (DOk (stepAdd lt12 le3) s3 (cdoc, cname, mkDataConType ret args)))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      case !(checkAtEnd indents env st1) of
        DCErr st2 sev es => pure (DErr st2 sev es)
        DCOk st2 =>
          let (cdoc, cname, conType) = b.val in
          pure (DOk lt st2 (MkFCVal (boundToFC env.origin b) (MkPTy (singleton ("", cname)) cdoc conType)))


export
parseDataDeclBody : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                    PState rem -> IO (PRes True rem PDataDecl)
parseDataDeclBody indents env rec le st =
  case !(withBounds env st (\s => do
         let pos = dsPos s
         col <- tapeStartColIO env.tape pos
         case !(expectKw KwData env s) of
           DErr s1 sev es => pure (DErr s1 sev es)
           DOk lt1 s1 () =>
             case !(mustWorkIO (withBounds env s1 (parseDataTypeName env))) of
               DOk lt2 s2 nm => pure (DOk (stepAdd lt1 lt2) s2 (col, nm))
               DErr s2 sev es => pure (DErr s2 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 b =>
      let (col, nm) = b.val in
      case !(alt0 {c1 = True} {c2 = False} st1
               (parseSimpleData b nm rec (lteSuccLeft (transitive (stepLt lt1) le)))
               (parseGadtData col b nm rec (lteSuccLeft (transitive (stepLt lt1) le)))) of
        DOk le2 st2 dat => pure (DOk (stepAdd lt1 le2) st2 dat)
        DErr st2 sev es => pure (DErr st2 sev es)
  where
    parseSimpleData : WithBounds t -> WithBounds Name -> {0 r : Nat} ->
                      {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r PDataDecl)
    parseSimpleData start tyName rec' le' s =
      case !(withBounds env s (\s0 =>
             case !(parseMany rec'.acc le' s0 (\_, s' => withBounds env s' (parseName env))) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk le1 s1 params =>
                 case !(withBounds env s1 (expectSym SymEquals env)) of
                   DErr s2 sev es => pure (DErr s2 sev es)
                   DOk lt2 s2 tyend =>
                     let 0 lt12 = stepAdd le1 lt2
                         tyfc = boundToFC env.origin (mergeBounds start tyend)
                         tyCon = PRef (boundToFC env.origin tyName) tyName.val
                         args = map (\x => PRef (boundToFC env.origin x) x.val) params
                         conRetTy = papply tyfc tyCon args
                     in case !(mustWorkIO (
                               parseSepBy1 rec'.acc (transitive (stepLte lt12) le') s2 (expectSym SymBar env)
                                 (\leStep, s' => parseSimpleCon conRetTy indents env rec' (lteSuccLeft (ltLe leStep (transitive (stepLt lt12) le'))) s'))) of
                          DOk lt3 s3 cons => pure (DOk (stepAdd lt12 lt3) s3 (params, tyfc, forget cons))
                          DErr s3 sev es => pure (DErr s3 sev es))) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt s1 b =>
          let (params, tyfc, cons) = b.val
              tyConTy = mkTyConType env.origin tyfc params
          in pure (DOk lt s1 (MkPData (boundToFC env.origin (mergeBounds start b)) tyName.val (Just tyConTy) [] cons))

    parseDataBody : Int -> WithBounds t -> Name -> Maybe PTerm -> {0 r : Nat} ->
                    {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes False r PDataDecl)
    parseDataBody mincol start tyname mty rec' le' s =
      alt0 {c1 = False} {c2 = True} s
        (\s0 =>
          case mty of
            Nothing => failMsg "Telescope is not optional in forward declaration" env s0
            Just ty =>
              case !(checkAtEndIndent indents env s0) of
                DCErr s1 sev es => pure (DErr s1 sev es)
                DCOk s1 => pure (DOk StepSame s1 (MkPLater (boundToFC env.origin start) tyname ty)))
        (\s0 =>
          case !(withBounds env s0 (\s1 =>
                 case !(mustWorkIO (expectKw KwWhere env s1)) of
                   DErr s2 sev es => pure (DErr s2 sev es)
                   DOk lt1 s2 () =>
                     case !(parseDataOpts env rec'.acc (lteSuccLeft (transitive (stepLt lt1) le')) s2) of
                       DErr s3 sev es => pure (DErr s3 sev es)
                       DOk le2 s3 opts =>
                         let 0 lt12 = stepAdd lt1 le2 in
                         case !(parseBlockAfter mincol env rec'.acc (transitive (stepLte lt12) le') s3
                                  (\ind, leStep, s' => parseTyDecls (\s'' => mustWorkIO (parseDataConName env s'')) "" ind env rec' (lteSuccLeft (ltLe leStep (transitive (stepLt lt12) le'))) s')) of
                           DOk le3 s4 cs => pure (DOk (stepAdd lt12 le3) s4 (opts, cs))
                           DErr s4 sev es => pure (DErr s4 sev es))) of
            DErr s1 sev es => pure (DErr s1 sev es)
            DOk lt s1 b =>
              let (opts, cs) = b.val in
              pure (DOk lt s1 (MkPData (boundToFC env.origin (mergeBounds start b)) tyname mty opts cs)))

    parseGadtData : Int -> WithBounds t -> WithBounds Name -> {0 r : Nat} ->
                    {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes False r PDataDecl)
    parseGadtData mincol start tyName rec' le' s =
      case !(optMaybe s (\s0 =>
             case !(expectSym SymColon env s0) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk lt1 s1 () =>
                 case !(parseTypeExpr pdef indents env rec' (lteSuccLeft (transitive (stepLt lt1) le')) (commitSt s1)) of
                   DOk lt2 s2 ty => pure (DOk (stepAdd lt1 lt2) s2 ty)
                   DErr s2 sev es => pure (DErr s2 sev es))) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk le1 s1 mty =>
          case !(parseDataBody mincol start tyName.val mty rec' (transitive (stepLte le1) le') s1) of
            DOk le2 s2 dat => pure (DOk (stepAdd le1 le2) s2 dat)
            DErr s2 sev es => pure (DErr s2 sev es)


export
parseDirective : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes True rem Directive)
parseDirective indents env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t /= TOK_PRAGMA then failExp (ExpPragma KwHide) env st
    else do
      ax <- tapeAuxIO env.tape pos
      let pt = cast {to = Int} ax
      if pt == pragmaTag KwHide then
        dir1 KwHide (\s => alt s (parseFixityNS env)
                                 (\s' => case !(parseName env s') of
                                           DOk lt s'' nm => pure (DOk lt s'' (HideName nm))
                                           DErr s'' sev es => pure (DErr s'' sev es))) Hide st
        else if pt == pragmaTag KwUnhide then dir1 KwUnhide (parseName env) Unhide st
        else if pt == pragmaTag KwLogging then dir1 KwLogging (parseLogLevel env) Logging st
        else if pt == pragmaTag KwAutoLazy then dir1 KwAutoLazy (parseOnOff env) LazyOn st
        else if pt == pragmaTag KwUnboundImplicits then dir1 KwUnboundImplicits (parseOnOff env) UnboundImplicits st
        else if pt == pragmaTag KwPrefixRecordProjections then dir1 KwPrefixRecordProjections (parseOnOff env) PrefixRecordProjections st
        else if pt == pragmaTag KwNfMetavarThreshold then dir1 KwNfMetavarThreshold (parseIntLit env) (NFMetavarThreshold . fromInteger) st
        else if pt == pragmaTag KwPair then
          case !(parsePragma KwPair env st) of
            DErr st1 sev es => pure (DErr st1 sev es)
            DOk lt1 st1 () =>
              case !(parseName env st1) of
                DErr st2 sev es => pure (DErr st2 sev es)
                DOk lt2 st2 ty =>
                  case !(parseName env st2) of
                    DErr st3 sev es => pure (DErr st3 sev es)
                    DOk lt3 st3 f =>
                      case !(parseName env st3) of
                        DErr st4 sev es => pure (DErr st4 sev es)
                        DOk lt4 st4 sc =>
                          case !(checkAtEnd indents env st4) of
                            DCErr st5 sev es => pure (DErr st5 sev es)
                            DCOk st5 =>
                              let 0 lt1234 = stepAdd (stepAdd (stepAdd lt1 lt2) lt3) lt4 in
                              pure (DOk lt1234 st5 (PairNames ty f sc))
        else if pt == pragmaTag KwRewrite then
          case !(parsePragma KwRewrite env st) of
            DErr st1 sev es => pure (DErr st1 sev es)
            DOk lt1 st1 () =>
              case !(parseName env st1) of
                DErr st2 sev es => pure (DErr st2 sev es)
                DOk lt2 st2 eq =>
                  case !(parseName env st2) of
                    DErr st3 sev es => pure (DErr st3 sev es)
                    DOk lt3 st3 rw =>
                      case !(checkAtEnd indents env st3) of
                        DCErr st4 sev es => pure (DErr st4 sev es)
                        DCOk st4 =>
                          pure (DOk (stepAdd (stepAdd lt1 lt2) lt3) st4 (RewriteName eq rw))
        else if pt == pragmaTag KwIntegerLit then dir1 KwIntegerLit (parseName env) PrimInteger st
        else if pt == pragmaTag KwStringLit then dir1 KwStringLit (parseName env) PrimString st
        else if pt == pragmaTag KwCharLit then dir1 KwCharLit (parseName env) PrimChar st
        else if pt == pragmaTag KwDoubleLit then dir1 KwDoubleLit (parseName env) PrimDouble st
        else if pt == pragmaTag KwTTImpLit then dir1 KwTTImpLit (parseName env) PrimTTImp st
        else if pt == pragmaTag KwNameLit then dir1 KwNameLit (parseName env) PrimName st
        else if pt == pragmaTag KwDeclsLit then dir1 KwDeclsLit (parseName env) PrimDecls st
        else if pt == pragmaTag KwName then
          case !(parsePragma KwName env st) of
            DErr st1 sev es => pure (DErr st1 sev es)
            DOk lt1 st1 () =>
              case !(parseName env st1) of
                DErr st2 sev es => pure (DErr st2 sev es)
                DOk lt2 st2 nm =>
                  let 0 lt12 = stepAdd lt1 lt2 in
                  case !(parseSepBy1 rec.acc (transitive (stepLte lt12) le) st2 (expectSym SymComma env) (\_, s => parseUserName env s)) of
                    DErr st3 sev es => pure (DErr st3 sev es)
                    DOk lt3 st3 ns =>
                      case !(checkAtEnd indents env st3) of
                        DCErr st4 sev es => pure (DErr st4 sev es)
                        DCOk st4 =>
                          pure (DOk (stepAdd lt12 lt3) st4 (Names nm (forget (map nameRoot ns))))
        else if pt == pragmaTag KwAllowOverloads then dir1 KwAllowOverloads (parseName env) Overloadable st
        else if pt == pragmaTag KwLanguage then dir1 KwLanguage (\s => mustWorkIO (parseExtension env s)) Extension st
        else if pt == pragmaTag KwDefault then dir1 KwDefault (parseTotalityOpt env) DefaultTotality st
        else failExp (ExpPragma KwHide) env st
  where
    dir1 : KwPragma -> ({0 r : Nat} -> PState r -> IO (PRes True r a)) ->
           (a -> Directive) -> PState rem -> IO (PRes True rem Directive)
    dir1 kw p mk s =
      case !(parsePragma kw env s) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt1 s1 () =>
          case !(p s1) of
            DErr s2 sev es => pure (DErr s2 sev es)
            DOk lt2 s2 v =>
              case !(checkAtEnd indents env s2) of
                DCErr s3 sev es => pure (DErr s3 sev es)
                DCOk s3 => pure (DOk (stepAdd lt1 lt2) s3 (mk v))


export
parseDefImplicitField : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                        PState rem -> IO (PRes True rem (PiInfo PTerm))
parseDefImplicitField indents env rec le st =
  case !(expectKw KwDefault env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(parseSimpleExpr indents env rec (lteSuccLeft (transitive (stepLt lt1) le)) (commitSt st1)) of
        DOk lt2 st2 tm => pure (DOk (stepAdd lt1 lt2) st2 (DefImplicit tm))
        DErr st2 sev es => pure (DErr st2 sev es)


export
parseConstraints : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes False rem (List (Maybe Name, PTerm)))
parseConstraints indents env rec le st =
  parseMany rec.acc le st (\leStep, s =>
    alt s
      (\s0 =>
        case !(parseAppExpr pdef indents env rec (transitive leStep le) s0) of
          DErr s1 sev es => pure (DErr s1 sev es)
          DOk lt1 s1 tm =>
            case !(expectSym SymFatArrow env s1) of
              DOk lt2 s2 () => pure (DOk (stepAdd lt1 lt2) s2 (Nothing, tm))
              DErr s2 sev es => pure (DErr s2 sev es))
      (\s0 =>
        case !(expectSym SymParen env s0) of
          DErr s1 sev es => pure (DErr s1 sev es)
          DOk lt1 s1 () =>
            case !(parseName env s1) of
              DErr s2 sev es => pure (DErr s2 sev es)
              DOk lt2 s2 nm =>
                case !(expectSym SymColon env s2) of
                  DErr s3 sev es => pure (DErr s3 sev es)
                  DOk lt3 s3 () =>
                    let 0 lt123 = stepAdd (stepAdd lt1 lt2) lt3 in
                    case !(parseTypeExpr pdef indents env rec (lteSuccLeft (transitive (stepLt lt123) (transitive leStep le))) s3) of
                      DErr s4 sev es => pure (DErr s4 sev es)
                      DOk lt4 s4 tm =>
                        case !(expectSym SymParenClose env s4) of
                          DErr s5 sev es => pure (DErr s5 sev es)
                          DOk lt5 s5 () =>
                            case !(expectSym SymFatArrow env s5) of
                              DErr s6 sev es => pure (DErr s6 sev es)
                              DOk lt6 s6 () =>
                                let 0 ltAll = stepAdd
                                                (stepAdd (stepAdd lt123 lt4) lt5) lt6 in
                                pure (DOk ltAll s6 (Just nm, tm))))


export
parseImplBinds : IndentInfo -> (namedImpl : Bool) -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes False rem (List (WithFCRigName (PiBindData PTerm))))
parseImplBinds indents namedImpl env rec le st =
  case !(parseMany rec.acc le st (\leStep, sCb => parseBinds rec (transitive leStep le) sCb)) of
    DOk sp st1 bss => pure (DOk sp st1 (concat bss))
    DErr st1 sev es => pure (DErr st1 sev es)
  where
    isDefImp : PiInfo a -> Bool
    isDefImp (DefImplicit _) = True
    isDefImp _               = False

    parseBinds : {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r (List (WithFCRigName (PiBindData PTerm))))
    parseBinds rec' le' s =
      case !(expectSym SymBrace env s) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt1 s1 () =>
          case !(withBounds0 env s1 (\s' =>
                 optWith Implicit s' (parseDefImplicitField indents env rec' (lteSuccLeft (transitive (stepLt lt1) le'))))) of
            DErr s2 sev es => pure (DErr s2 sev es)
            DOk le2 s2 piInfo =>
              if not namedImpl && isDefImp piInfo.val then
                fatalLocMsg piInfo.bounds "Default implicits are allowed only for named implementations" env s2
              else
                let 0 lt12 = stepAdd lt1 le2 in
                case !(parsePiBindListName indents env rec' (transitive (stepLt lt12) le') s2) of
                  DErr s3 sev es => pure (DErr s3 sev es)
                  DOk lt3 s3 (rig, nms, ty) =>
                    let ns = map (\nm => MkWithFCRigName (virtualiseFC nm.fc) rig nm (MkPiBindData piInfo.val ty)) (forget nms) in
                    case !(commitSymbol SymBraceClose env s3) of
                      DErr s4 sev es => pure (DErr s4 sev es)
                      DOk lt4 s4 () =>
                        case !(commitSymbol SymArrow env s4) of
                          DErr s5 sev es => pure (DErr s5 sev es)
                          DOk lt5 s5 () =>
                            let 0 ltAll = stepAdd
                                            (stepAdd (stepAdd lt12 lt3) lt4) lt5 in
                            pure (DOk ltAll s5 ns)


export
parseFieldDecl : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes True rem PField)
parseFieldDecl indents env rec le st =
  case !(parseOptDocumentation env rec.acc le st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk le1 st1 doc => do
      let p2 = dsPos st1
      t2 <- tapeTagIO env.tape p2
      if t2 == TOK_SYM_BRACE then
        case !(stepToken env st1) of
          DErr st3 sev es => pure (DErr st3 sev es)
          DOk ltB st3 _ =>
            let st3c = commitSt st3
                0 lt1B = stepAdd le1 ltB
            in case !(optWith Implicit st3c (\s => do
                      let p3 = dsPos s
                      t3 <- tapeTagIO env.tape p3
                      if t3 == TOK_KW_AUTO then
                        case !(stepToken env s) of
                          DOk lt s1 _ => pure (DOk lt s1 AutoImplicit)
                          DErr s1 sev es => pure (DErr s1 sev es)
                        else parseDefImplicitField indents env rec (lteSuccLeft (transitive (stepLt lt1B) le)) s)) of
                 DErr st4 sev es => pure (DErr st4 sev es)
                 DOk leI st4 impl =>
                   let 0 lt1BI = stepAdd lt1B leI in
                   case !(parseFieldBody doc impl rec (lteSuccLeft (transitive (stepLt lt1BI) le)) st4) of
                     DErr st5 sev es => pure (DErr st5 sev es)
                     DOk ltF st5 fs =>
                       case !(expectSym SymBraceClose env st5) of
                         DErr st6 sev es => pure (DErr st6 sev es)
                         DOk ltC st6 () =>
                           case !(checkAtEnd indents env st6) of
                             DCErr st7 sev es => pure (DErr st7 sev es)
                             DCOk st7 =>
                               pure (DOk (stepAdd (stepAdd lt1BI ltF) ltC) st7 fs)
        else
          case !(parseFieldBody doc Explicit rec (transitive (stepLte le1) le) st1) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk ltF st3 fs =>
              case !(checkAtEnd indents env st3) of
                DCErr st4 sev es => pure (DErr st4 sev es)
                DCOk st4 => pure (DOk (stepAdd le1 ltF) st4 fs)
  where
    parseFieldBody : String -> PiInfo PTerm -> {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) ->
                     PState r -> IO (PRes True r PField)
    parseFieldBody doc pi rec' le' s =
      case !(withBounds env s (\s0 =>
             case !(parseMultiplicity env s0) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk le1 s1 rig =>
                 case !(parseSepBy1 rec'.acc (transitive (stepLte le1) le') s1 (expectSym SymComma env) (\_, s' =>
                        withFC env s' (\s'' => do
                          let p' = dsPos s''
                          t' <- tapeTagIO env.tape p'
                          if t' == TOK_SYM_UNDERSCORE then do
                              b <- tapeBoundsIO env.tape p'
                              fatalLocMsg b "Fields have to be named" env s''
                            else parseName env s''))) of
                   DErr s2 sev es => pure (DErr s2 sev es)
                   DOk lt2 s2 nms =>
                     case !(expectSym SymColon env s2) of
                       DErr s3 sev es => pure (DErr s3 sev es)
                       DOk lt3 s3 () =>
                         let 0 lt123 = stepAdd (stepAdd le1 lt2) lt3 in
                         case !(parseTypeExpr pdef indents env rec' (lteSuccLeft (transitive (stepLt lt123) le')) s3) of
                           DOk lt4 s4 ty => pure (DOk (stepAdd lt123 lt4) s4 (rig, forget nms, ty))
                           DErr s4 sev es => pure (DErr s4 sev es))) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt s1 b =>
          let (rig, nms, ty) = b.val in
          pure (DOk lt s1 (MkWithFCDocRigNames (boundToFC env.origin b) doc rig nms (MkPiBindData pi ty)))


export
parseTypedArg : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                PState rem -> IO (PRes True rem PBinder)
parseTypedArg indents env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYM_PAREN then
    case !(parens env st (\ltP, sP => parsePiBindListName indents env rec (transitive ltP le) sP)) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk lt st1 (rig, nms, ty) => pure (DOk lt st1 (MkPBinder Explicit (MkBasicMultiBinder rig nms ty)))
    else if t == TOK_SYM_BRACE then
      case !(stepToken env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 _ =>
          let st1c = commitSt st1 in
          case !(optWith Implicit st1c (\s => do
                 let p2 = dsPos s
                 t2 <- tapeTagIO env.tape p2
                 if t2 == TOK_KW_AUTO then
                   case !(stepToken env s) of
                     DOk lt s1 _ => pure (DOk lt s1 AutoImplicit)
                     DErr s1 sev es => pure (DErr s1 sev es)
                   else parseDefImplicitField indents env rec (lteSuccLeft (transitive (stepLt lt1) le)) s)) of
            DErr st2 sev es => pure (DErr st2 sev es)
            DOk le2 st2 info =>
              let 0 lt12 = stepAdd lt1 le2 in
              case !(parsePiBindListName indents env rec (transitive (stepLt lt12) le) st2) of
                DErr st3 sev es => pure (DErr st3 sev es)
                DOk lt3 st3 (rig, nms, ty) =>
                  case !(expectSym SymBraceClose env st3) of
                    DErr st4 sev es => pure (DErr st4 sev es)
                    DOk lt4 st4 () =>
                      pure (DOk (stepAdd (stepAdd lt12 lt3) lt4) st4
                                (MkPBinder info (MkBasicMultiBinder rig nms ty)))
    else failExp (ExpSym SymParen) env st


export
parseRecordParam : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PBinder)
parseRecordParam indents env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYM_PAREN || t == TOK_SYM_BRACE then
    parseTypedArg indents env rec le st
    else
      case !(withFC env st (parseUserName env)) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 nm => pure (DOk lt st1 (MkFullBinder Explicit top nm (PInfer nm.fc)))


export
parseIfaceDeclBody : String -> WithDefault Visibility Private -> IndentInfo -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                     PState rem -> IO (PRes True rem PDeclNoFC)
parseIfaceDeclBody doc vis indents env rec le st = do
  let pos = dsPos st
  col <- tapeStartColIO env.tape pos
  case !(expectKw KwInterface env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(parseConstraints indents env rec (lteSuccLeft (transitive (stepLt lt1) le)) st1) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk le2 st2 cons =>
          case !(parseName env st2) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk lt3 st3 nm =>
              let 0 lt123 = stepAdd (stepAdd lt1 le2) lt3 in
              case !(parseMany rec.acc (transitive (stepLte lt123) le) st3 (\leStep, sCb => parseIfaceParam rec (lteSuccLeft (ltLe leStep (transitive (stepLt lt123) le))) sCb)) of
                DErr st4 sev es => pure (DErr st4 sev es)
                DOk le4 st4 params =>
                  let 0 lt1234 = stepAdd lt123 le4 in
                  case !(optMaybe st4 (\s =>
                         case !(withBounds env s (expectSym SymBar env)) of
                           DErr s1 sev es => pure (DErr s1 sev es)
                           DOk ltB s1 b =>
                             let 0 ltAll = stepAdd lt1234 ltB in
                             case !(mustWorkBecause b.bounds "Expected list of determining parameters" env s1
                                      (\s' => parseSepBy1 rec.acc (lteSuccLeft (transitive (stepLt ltAll) le)) s' (expectSym SymComma env) (\_, s'' => parseName env s''))) of
                               DOk ltD s2 det => pure (DOk (stepAdd ltB ltD) s2 det)
                               DErr s2 sev es => pure (DErr s2 sev es))) of
                    DErr st5 sev es => pure (DErr st5 sev es)
                    DOk le5 st5 det =>
                      case !(expectKw KwWhere env st5) of
                        DErr st6 sev es => pure (DErr st6 sev es)
                        DOk lt6 st6 () =>
                          let 0 lt123456 = stepAdd (stepAdd lt1234 le5) lt6 in
                          case !(optMaybe st6 (parseRecordConstructor env rec.acc (lteSuccLeft (transitive (stepLt lt123456) le)))) of
                            DErr st7 sev es => pure (DErr st7 sev es)
                            DOk le7 st7 dc =>
                              let 0 lt1234567 = stepAdd lt123456 le7 in
                              case !(parseBlockAfter col env rec.acc (transitive (stepLte lt1234567) le) st7 (\ind, leStep, s => callDecl rec env (ltLe leStep (transitive (stepLt lt1234567) le)) ind s)) of
                                DOk le8 st8 body =>
                                  pure (DOk (stepAdd lt1234567 le8) st8
                                            (PInterface vis cons nm doc params det dc (collectDefs body)))
                                DErr st8 sev es => pure (DErr st8 sev es)
  where
    parseIfaceParam : {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r BasicMultiBinder)
    parseIfaceParam rec' le' s =
      alt s
        (\s0 => parens env s0 (\ltP, sP => parseBasicMultiBinder indents env rec' (lteSuccLeft (transitive ltP le')) sP))
        (\s0 =>
          case !(withFC env s0 (parseName env)) of
            DErr s1 sev es => pure (DErr s1 sev es)
            DOk lt s1 nm => pure (DOk lt s1 (MkBasicMultiBinder erased (singleton nm) (PInfer nm.fc))))


export
parseImplDeclBody : Visibility -> List PFnOpt -> IndentInfo -> PRead ->
                    {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                    PState rem -> IO (PRes True rem PDeclNoFC)
parseImplDeclBody vis opts indents env rec le st = do
  let pos = dsPos st
  col <- tapeStartColIO env.tape pos
  case !(optWith () st (expectKw KwImplementation env)) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk le1 st1 () =>
      case !(optMaybe st1 (\s =>
             case !(expectSym SymBracket env s) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk ltB s1 () =>
                 case !(parseName env s1) of
                   DErr s2 sev es => pure (DErr s2 sev es)
                   DOk ltN s2 nm =>
                     case !(expectSym SymBracketClose env s2) of
                       DOk ltC s3 () => pure (DOk (stepAdd (stepAdd ltB ltN) ltC) s3 nm)
                       DErr s3 sev es => pure (DErr s3 sev es))) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk le2 st2 iname =>
          let 0 le12 = stepAdd le1 le2 in
          case !(parseImplBinds indents (isJust iname) env rec (transitive (stepLte le12) le) st2) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk le3 st3 impls =>
              let 0 le123 = stepAdd le12 le3 in
              case !(parseConstraints indents env rec (transitive (stepLte le123) le) st3) of
                DErr st4 sev es => pure (DErr st4 sev es)
                DOk le4 st4 cons =>
                  case !(parseName env st4) of
                    DErr st5 sev es => pure (DErr st5 sev es)
                    DOk lt5 st5 nm =>
                      let 0 lt15 = stepAdd (stepAdd le123 le4) lt5 in
                      case !(parseMany rec.acc (transitive (stepLte lt15) le) st5 (\leStep, s =>
                             case !(checkContinue indents env s) of
                               DCErr s1 sev es => pure (DErr s1 sev es)
                               DCOk s1 => parseSimpleExpr indents env rec (lteSuccLeft (ltLe leStep (transitive (stepLt lt15) le))) s1)) of
                        DErr st6 sev es => pure (DErr st6 sev es)
                        DOk le6 st6 params =>
                          let 0 lt16 = stepAdd lt15 le6 in
                          case !(optWith [] st6 (\s =>
                                 case !(expectKw KwUsing env s) of
                                   DErr s1 sev es => pure (DErr s1 sev es)
                                   DOk ltU s1 () =>
                                     let 0 ltAll = stepAdd lt16 ltU in
                                     case !(parseSome rec.acc (transitive (stepLte ltAll) le) s1 (\_, s' => parseName env s')) of
                                       DOk ltNs s2 ns => pure (DOk (stepAdd ltU ltNs) s2 (forget ns))
                                       DErr s2 sev es => pure (DErr s2 sev es))) of
                            DErr st7 sev es => pure (DErr st7 sev es)
                            DOk le7 st7 nusing =>
                              let 0 lt17 = stepAdd lt16 le7 in
                              case !(optMaybe st7 (\s =>
                                     case !(expectKw KwWhere env s) of
                                       DErr s1 sev es => pure (DErr s1 sev es)
                                       DOk ltW s1 () =>
                                         let 0 ltAll = stepAdd lt17 ltW in
                                         case !(parseBlockAfter col env rec.acc (transitive (stepLte ltAll) le) s1 (\ind, leStep, s' => callDecl rec env (ltLe leStep (transitive (stepLt ltAll) le)) ind s')) of
                                           DOk leB s2 ds => pure (DOk (stepAdd ltW leB) s2 (collectDefs ds))
                                           DErr s2 sev es => pure (DErr s2 sev es))) of
                                DErr st8 sev es => pure (DErr st8 sev es)
                                DOk le8 st8 body =>
                                  case !(checkAtEnd indents env st8) of
                                    DCErr st9 sev es => pure (DErr st9 sev es)
                                    DCOk st9 =>
                                      pure (DOk (stepAdd lt17 le8) st9
                                                (PImplementation vis opts Single impls cons nm params iname nusing body))


export
parseRecordDeclBody : String -> WithDefault Visibility Private -> Maybe TotalReq -> IndentInfo ->
                      PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                      PState rem -> IO (PRes True rem PDeclNoFC)
parseRecordDeclBody doc vis mbtot indents env rec le st = do
  let pos = dsPos st
  col <- tapeStartColIO env.tape pos
  case !(expectKw KwRecord env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(mustWorkIO (parseDataTypeName env st1)) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 nm =>
          let 0 lt12 = stepAdd lt1 lt2 in
          case !(parseMany rec.acc (transitive (stepLte lt12) le) st2 (\leStep, s =>
                 case !(checkContinue indents env s) of
                   DCErr s1 sev es => pure (DErr s1 sev es)
                   DCOk s1 => parseRecordParam indents env rec (lteSuccLeft (ltLe leStep (transitive (stepLt lt12) le))) s1)) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk le3 st3 params =>
              let 0 lt123 = stepAdd lt12 le3 in
              case !(alt0 {c1 = False} {c2 = True} st3
                       (\s =>
                         case !(checkAtEndIndent indents env s) of
                           DCErr s1 sev es => pure (DErr s1 sev es)
                           DCOk s1 => pure (DOk StepSame s1 (PRecord doc vis mbtot (MkPRecordLater nm params))))
                       (\s =>
                         case !(mustWorkIO (expectKw KwWhere env s)) of
                           DErr s1 sev es => pure (DErr s1 sev es)
                           DOk ltW s1 () =>
                             let 0 ltAll = stepAdd lt123 ltW in
                             case !(parseDataOpts env rec.acc (lteSuccLeft (transitive (stepLt ltAll) le)) s1) of
                               DErr s2 sev es => pure (DErr s2 sev es)
                               DOk leO s2 opts =>
                                 let 0 ltAllO = stepAdd ltAll leO in
                                 case !(parseBlockWithOptHeaderAfter col env rec.acc (transitive (stepLte ltAllO) le) s2
                                          (\idt, leStep, s' =>
                                            case !(parseRecordConstructor env rec.acc (lteSuccLeft (ltLe leStep (transitive (stepLt ltAllO) le))) s') of
                                              DErr s3 sev es => pure (DErr s3 sev es)
                                              DOk ltRc s3 rc =>
                                                case !(checkAtEnd idt env s3) of
                                                  DCOk s4 => pure (DOk ltRc s4 rc)
                                                  DCErr s4 sev es => pure (DErr s4 sev es))
                                          (\idt, leStep, s' => parseFieldDecl idt env rec (lteSuccLeft (ltLe leStep (transitive (stepLt ltAllO) le))) s')) of
                                   DErr s3 sev es => pure (DErr s3 sev es)
                                   DOk leF s3 (dc, flds) =>
                                     pure (DOk (stepAdd (stepAdd ltW leO) leF)
                                               s3 (PRecord doc vis mbtot (MkPRecord nm params opts dc flds))))) of
                DOk le4 st4 decl => pure (DOk (stepAdd lt123 le4) st4 decl)
                DErr st4 sev es => pure (DErr st4 sev es)


export
parseNamespaceDeclBody : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                         PState rem -> IO (PRes True rem PDeclNoFC)
parseNamespaceDeclBody indents env rec le st = do
  let pos = dsPos st
  col <- tapeStartColIO env.tape pos
  case !(expectKw KwNamespace env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(mustWorkIO (parseNamespaceId env st1)) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 ns =>
          let 0 lt12 = stepAdd lt1 lt2 in
          case !(parseBlockAfter col env rec.acc (transitive (stepLte lt12) le) st2 (\ind, leStep, s => callDecl rec env (ltLe leStep (transitive (stepLt lt12) le)) ind s)) of
            DOk le3 st3 ds => pure (DOk (stepAdd lt12 le3) st3 (PNamespace ns (collectDefs ds)))
            DErr st3 sev es => pure (DErr st3 sev es)


export
parseFailDecls : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes True rem PDeclNoFC)
parseFailDecls indents env rec le st = do
  let pos = dsPos st
  col <- tapeStartColIO env.tape pos
  case !(expectKw KwFailing env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(optMaybe st1 (\s => alt s (parseSimpleMultiStr env) (parseSimpleStr env))) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk le2 st2 msg =>
          let 0 lt12 = stepAdd lt1 le2 in
          case !(parseNonEmptyBlockAfter col env rec.acc (transitive (stepLte lt12) le) st2 (\ind, leStep, s => callDecl rec env (ltLe leStep (transitive (stepLt lt12) le)) ind s)) of
            DOk lt3 st3 ds => pure (DOk (stepAdd lt12 lt3) st3 (PFail msg (collectDefs (forget ds))))
            DErr st3 sev es => pure (DErr st3 sev es)


export
parseMutualDecls : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PDeclNoFC)
parseMutualDecls indents env rec le st = do
  let pos = dsPos st
  col <- tapeStartColIO env.tape pos
  case !(expectKw KwMutual env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(parseNonEmptyBlockAfter col env rec.acc (transitive (stepLte lt1) le) st1 (\ind, leStep, s => callDecl rec env (ltLe leStep (transitive (stepLt lt1) le)) ind s)) of
        DOk lt2 st2 ds => pure (DOk (stepAdd lt1 lt2) st2 (PMutual (collectDefs (forget ds))))
        DErr st2 sev es => pure (DErr st2 sev es)


export
parseUsingDecls : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                  PState rem -> IO (PRes True rem PDeclNoFC)
parseUsingDecls indents env rec le st = do
  let pos = dsPos st
  col <- tapeStartColIO env.tape pos
  case !(expectKw KwUsing env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(expectSym SymParen env st1) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 () =>
          let 0 lt12 = stepAdd lt1 lt2 in
          case !(parseSepBy rec.acc (transitive (stepLte lt12) le) st2 (expectSym SymComma env) (\leStep, s =>
                 case !(optMaybe s (\s0 =>
                        case !(parseUserName env s0) of
                          DErr s1 sev es => pure (DErr s1 sev es)
                          DOk ltN s1 nm =>
                            case !(expectSym SymColon env s1) of
                              DOk ltC s2 () => pure (DOk (stepAdd ltN ltC) s2 nm)
                              DErr s2 sev es => pure (DErr s2 sev es))) of
                   DErr s1 sev es => pure (DErr s1 sev es)
                   DOk leN s1 mnm =>
                     case !(parseTypeExpr pdef indents env rec (lteSuccLeft (ltLe (transitive (stepLte leN) leStep) (transitive (stepLt lt12) le))) s1) of
                       DOk ltT s2 ty => pure (DOk (stepAdd leN ltT) s2 (mnm, ty))
                       DErr s2 sev es => pure (DErr s2 sev es))) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk le3 st3 us =>
              case !(expectSym SymParenClose env st3) of
                DErr st4 sev es => pure (DErr st4 sev es)
                DOk lt4 st4 () =>
                  let 0 lt1234 = stepAdd (stepAdd lt12 le3) lt4 in
                  case !(parseNonEmptyBlockAfter col env rec.acc (transitive (stepLte lt1234) le) st4 (\ind, leStep, s => callDecl rec env (ltLe leStep (transitive (stepLt lt1234) le)) ind s)) of
                    DOk lt5 st5 ds => pure (DOk (stepAdd lt1234 lt5) st5 (PUsing us (collectDefs (forget ds))))
                    DErr st5 sev es => pure (DErr st5 sev es)


export
parseParamDecls : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                  PState rem -> IO (PRes True rem PDeclNoFC)
parseParamDecls indents env rec le st = do
  let pos = dsPos st
  startCol <- tapeStartColIO env.tape pos
  case !(expectKw KwParameters env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(alt st1
               (\s => case !(parseSome rec.acc (transitive (stepLte lt1) le) s (\leStep, s' => parseTypedArg indents env rec (lteSuccLeft (ltLe leStep (transitive (stepLt lt1) le))) s')) of
                        DOk lt s1 ps => pure (DOk lt s1 (Right ps))
                        DErr s1 sev es => pure (DErr s1 sev es))
               (\s => withWarn OldParameterSyntax env s (\s0 =>
                        case !(parens env s0 (\ltP, s1 =>
                               parseSepBy1 rec.acc (lteSuccLeft (ltLe (lteSuccLeft ltP) (transitive (stepLt lt1) le))) s1 (expectSym SymComma env) (\leStep2, s2 => parsePlainBinder indents env rec (lteSuccLeft (ltLe leStep2 (ltLe (lteSuccLeft ltP) (transitive (stepLt lt1) le)))) s2))) of
                          DOk lt s1 ps => pure (DOk lt s1 (Left ps))
                          DErr s1 sev es => pure (DErr s1 sev es)))) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 args =>
          let 0 lt12 = stepAdd lt1 lt2 in
          case !(parseNonEmptyBlockAfter startCol env rec.acc (transitive (stepLte lt12) le) st2 (\ind, leStep, s => callDecl rec env (ltLe leStep (transitive (stepLt lt12) le)) ind s)) of
            DOk lt3 st3 ds => pure (DOk (stepAdd lt12 lt3) st3 (PParameters args (collectDefs (forget ds))))
            DErr st3 sev es => pure (DErr st3 sev es)


export
parseTransformDecl : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                     PState rem -> IO (PRes True rem PDeclNoFC)
parseTransformDecl indents env rec le st =
  case !(parsePragma KwTransform env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(parseSimpleStr env st1) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 nm =>
          let 0 lt12 = stepAdd lt1 lt2 in
          case !(parseExpr plhs indents env rec (lteSuccLeft (transitive (stepLt lt12) le)) st2) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk lt3 st3 lhs =>
              case !(expectSym SymEquals env st3) of
                DErr st4 sev es => pure (DErr st4 sev es)
                DOk lt4 st4 () =>
                  let 0 lt1234 = stepAdd (stepAdd lt12 lt3) lt4 in
                  case !(parseExpr pnowith indents env rec (lteSuccLeft (transitive (stepLt lt1234) le)) st4) of
                    DOk lt5 st5 rhs => pure (DOk (stepAdd lt1234 lt5) st5 (PTransform nm lhs rhs))
                    DErr st5 sev es => pure (DErr st5 sev es)


export
parseLocalClaimBody : String -> Visibility -> List PFnOpt -> IndentInfo ->
                      PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                      PState rem -> IO (PRes True rem PDeclNoFC)
parseLocalClaimBody doc vis opts indents env rec le st =
  case !(parseMultiplicity env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk le1 st1 rig =>
      case !(parseTyDecls (parseName env) doc indents env rec (transitive (stepLte le1) le) st1) of
        DOk lt2 st2 cls => pure (DOk (stepAdd le1 lt2) st2 (PClaim (MkPClaim rig vis opts cls)))
        DErr st2 sev es => pure (DErr st2 sev es)

-- --------------------------------------------------------------------------
-- Prefix-factored, O(1)-dispatched top-level declaration parser
-- --------------------------------------------------------------------------


export
parsePrefixedDecl : Int -> IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                    PState rem -> IO (PRes True rem PDecl)
parsePrefixedDecl sPos indents env rec le st =
  case !(parseOptDocumentation env rec.acc le st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk leDoc st1 doc => do
      let pAfterDoc = dsPos st1
      tAfterDoc <- tapeTagIO env.tape pAfterDoc
      if tAfterDoc == TOK_KW_NAMESPACE then
        case !(parseNamespaceDeclBody indents env rec (transitive (stepLte leDoc) le) st1) of
          DOk ltN st2 d => wrapDeclared sPos env (DOk (stepAdd leDoc ltN) st2 d)
          DErr st2 sev es => pure (DErr st2 sev es)
        else
          case !(parseMany rec.acc (transitive (stepLte leDoc) le) st1 (\leStep, s => parseVisOpt env rec (transitive leStep (transitive (stepLte leDoc) le)) s)) of
            DErr st2 sev es => pure (DErr st2 sev es)
            DOk leVO st2 visOpts =>
              let 0 lePre = stepAdd leDoc leVO in
              do
                let pBody = dsPos st2
                tBody <- tapeTagIO env.tape pBody
                if tBody == TOK_KW_DATA then
                  case extractDataVisOpt visOpts of
                    Just (vis, mbTot) =>
                      case !(parseDataDeclBody indents env rec (transitive (stepLte lePre) le) st2) of
                        DOk ltD st3 dat =>
                          wrapDeclared sPos env (DOk (stepAdd lePre ltD) st3 (PData doc vis mbTot dat))
                        DErr st3 sev es => pure (DErr st3 sev es)
                    Nothing => fatalMsg "Couldn't parse declaration" env st2
                  else if tBody == TOK_KW_RECORD then
                    case extractDataVisOpt visOpts of
                      Just (vis, mbTot) =>
                        case !(parseRecordDeclBody doc vis mbTot indents env rec (transitive (stepLte lePre) le) st2) of
                          DOk ltR st3 d =>
                            wrapDeclared sPos env (DOk (stepAdd lePre ltR) st3 d)
                          DErr st3 sev es => pure (DErr st3 sev es)
                      Nothing => fatalMsg "Couldn't parse declaration" env st2
                  else if tBody == TOK_KW_INTERFACE then
                    case visOpts of
                      [] =>
                        case !(parseIfaceDeclBody doc defaulted indents env rec (transitive (stepLte lePre) le) st2) of
                          DOk ltI st3 d => wrapDeclared sPos env (DOk (stepAdd lePre ltI) st3 d)
                          DErr st3 sev es => pure (DErr st3 sev es)
                      [VisItem v] =>
                        case !(parseIfaceDeclBody doc (specified v) indents env rec (transitive (stepLte lePre) le) st2) of
                          DOk ltI st3 d => wrapDeclared sPos env (DOk (stepAdd lePre ltI) st3 d)
                          DErr st3 sev es => pure (DErr st3 sev es)
                      _ => fatalMsg "Couldn't parse declaration" env st2
                  else if tBody == TOK_KW_INFIXL || tBody == TOK_KW_INFIXR || tBody == TOK_KW_INFIX || tBody == TOK_KW_PREFIX
                       || tBody == TOK_KW_AUTOBIND || tBody == TOK_KW_TYPEBIND then
                    -- Fixity decl: no doc allowed, at most one visibility modifier; FC starts at `fix`!
                    if doc /= "" then fatalMsg "Couldn't parse declaration" env st2
                      else
                        let mvis : Maybe (WithDefault Visibility Export)
                            mvis = case visOpts of
                                     []          => Just defaulted
                                     [VisItem v] => Just (specified v)
                                     _           => Nothing
                        in case mvis of
                             Nothing => fatalMsg "Couldn't parse declaration" env st2
                             Just vis =>
                               case !(parseOpBindingKw env st2) of
                                 DErr st3 sev es => pure (DErr st3 sev es)
                                 DOk leB st3 bind =>
                                   let 0 lePreB = stepAdd lePre leB in
                                   case !(parseFixDeclBody vis bind env rec.acc (transitive (stepLte lePreB) le) st3) of
                                     DOk ltF st4 d => pure (DOk (stepAdd lePreB ltF) st4 d)
                                     DErr st4 sev es => pure (DErr st4 sev es)
                  else
                    -- Claim or implementation
                    case getVisibilityFrom Nothing visOpts of
                      Left msg => fatalMsg msg env st2
                      Right vis =>
                        let opts = extractOpts visOpts in
                        if tBody == TOK_KW_IMPLEMENTATION then
                          case !(parseImplDeclBody vis opts indents env rec (transitive (stepLte lePre) le) st2) of
                            DOk ltI st4 d => wrapDeclared sPos env (DOk (stepAdd lePre ltI) st4 d)
                            DErr st4 sev es => pure (DErr st4 sev es)
                          else
                            case !(alt st2
                                     (\s => parseLocalClaimBody doc vis opts indents env rec (transitive (stepLte lePre) le) s)
                                     (\s => alt s
                                              (parseImplDeclBody vis opts indents env rec (transitive (stepLte lePre) le))
                                              (fatalMsg "Couldn't parse declaration" env))) of
                              DOk ltD st4 d => wrapDeclared sPos env (DOk (stepAdd lePre ltD) st4 d)
                              DErr st4 sev es => pure (DErr st4 sev es)

------------------------------------------------------------------------------
-- Top-level module entry points
------------------------------------------------------------------------------

data LookFuel : Type where
  LFZ0 : LookFuel
  LFS0 : LookFuel -> LookFuel

mkLFuel0 : Nat -> LookFuel
mkLFuel0 Z = LFZ0
mkLFuel0 (S k) = LFS0 (mkLFuel0 k)

lf256 : LookFuel
lf256 = mkLFuel0 256

mkLRamp0 : Nat -> LookFuel -> List LookFuel
mkLRamp0 Z _ = []
mkLRamp0 (S k) f = f :: mkLRamp0 k (LFS0 f)

lRamp22 : List LookFuel
lRamp22 = mkLRamp0 22 LFZ0

-- Zero-alloc lookahead on an unprefixed declaration starting at `pos`:
-- returns `True` if a depth-0 `=`, `with`, or `impossible` appears before `where`
-- or end-of-block. Such a declaration cannot be an `implementation` header, so
-- skipping `parseImplDeclBody` avoids parsing every function clause LHS twice!
hasClauseMarkerBeforeWhere : IndentInfo -> PRead -> Int -> IO Bool
hasClauseMarkerBeforeWhere indents env pos = go lRamp22 (pos + 1) 0
  where
    cnt : Int
    cnt = env.tape.count

    -- Contiguous open range covers `.(` `.[|` `@{` `[|` `(` `{` `[<` `[>` `[` `` `(` `` `` `{` `` `` `[` ``
    isGroupOpen : TokTag -> Bool
    isGroupOpen t = (t >= TOK_SYM_DOT_PAREN && t <= TOK_SYM_QUOTE_BRACKET) || t == TOK_INTERP_BEGIN

    -- Contiguous close range covers `)` `|]` `}` `]`
    isGroupClose : TokTag -> Bool
    isGroupClose t = (t >= TOK_SYM_PAREN_CLOSE && t <= TOK_SYM_BRACKET_CLOSE) || t == TOK_INTERP_END

    leaf : LookFuel -> Int -> Int -> IO (Either Bool (Int, Int))
    leaf LFZ0 i depth = pure (Right (i, depth))
    leaf (LFS0 fuel) i depth =
      if i >= cnt then pure (Left False)
        else do
          t <- tapeTagIO env.tape i
          if t == TOK_END_INPUT then pure (Left False)
            else if depth == 0 then
              if t == TOK_KW_WHERE then pure (Left False)
                else do
                  atEnd <- isAtEnd indents env i
                  if atEnd then pure (Left False)
                    else if t == TOK_SYM_EQUALS || t == TOK_KW_WITH || t == TOK_KW_IMPOSSIBLE then pure (Left True)
                    else if isGroupOpen t then leaf fuel (i + 1) 1
                    else leaf fuel (i + 1) 0
            else if isGroupOpen t then leaf fuel (i + 1) (depth + 1)
            else if isGroupClose t then leaf fuel (i + 1) (depth - 1)
            else leaf fuel (i + 1) depth

    bin : LookFuel -> Int -> Int -> IO (Either Bool (Int, Int))
    bin LFZ0 i d = leaf lf256 i d
    bin (LFS0 k) i d =
      case !(bin k i d) of
        Left done => pure (Left done)
        Right (i1, d1) => bin k i1 d1

    go : List LookFuel -> Int -> Int -> IO Bool
    go [] _ _ = pure False
    go (f :: fs) i d =
      case !(bin f i d) of
        Left done => pure done
        Right (i1, d1) => go fs i1 d1

export
parseTopDecl : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
               PState rem -> IO (PRes True rem PDecl)
parseTopDecl indents env rec le st = do
  let sPos = dsPos st
  t <- tapeTagIO env.tape sPos
  -- 1. Reserved identifier start check (`String : Type` -> fatal)
  if t == TOK_IDENT then do
      ax <- tapeAuxIO env.tape sPos
      if isReservedName (tapeIdent env ax) then do
          loc <- tapeBoundsIO env.tape sPos
          fatalLocMsg loc "Cannot begin a declaration with a reserved identifier" env st
        else parseUnprefixedDecl sPos t st
    -- 2. Direct keyword declarations (zero doc/vis/opts prefix!)
    else if t == TOK_KW_DATA then
      case !(parseDataDeclBody indents env rec le st) of
        DOk lt s1 dat => wrapDeclared sPos env (DOk lt s1 (PData "" defaulted Nothing dat))
        DErr s1 sev es => pure (DErr s1 sev es)
    else if t == TOK_KW_RECORD then
      wrapDeclared sPos env !(parseRecordDeclBody "" defaulted Nothing indents env rec le st)
    else if t == TOK_KW_INTERFACE then
      wrapDeclared sPos env !(parseIfaceDeclBody "" defaulted indents env rec le st)
    else if t == TOK_KW_NAMESPACE then
      wrapDeclared sPos env !(parseNamespaceDeclBody indents env rec le st)
    else if t == TOK_KW_FAILING then
      wrapDeclared sPos env !(parseFailDecls indents env rec le st)
    else if t == TOK_KW_MUTUAL then
      wrapDeclared sPos env !(parseMutualDecls indents env rec le st)
    else if t == TOK_KW_PARAMETERS then
      wrapDeclared sPos env !(parseParamDecls indents env rec le st)
    else if t == TOK_KW_USING then
      wrapDeclared sPos env !(parseUsingDecls indents env rec le st)
    else if t == TOK_KW_IMPLEMENTATION then
      wrapDeclared sPos env !(parseImplDeclBody Private [] indents env rec le st)
    else if t == TOK_KW_INFIXL || t == TOK_KW_INFIXR || t == TOK_KW_INFIX || t == TOK_KW_PREFIX then
      parseFixDeclBody defaulted NotBinding env rec.acc le st
    else if t == TOK_KW_AUTOBIND || t == TOK_KW_TYPEBIND then
      case !(parseOpBindingKw env st) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk le1 s1 bind =>
          case !(parseFixDeclBody defaulted bind env rec.acc (transitive (stepLte le1) le) s1) of
            DOk lt2 s2 d => pure (DOk (stepAdd le1 lt2) s2 d)
            DErr s2 sev es => pure (DErr s2 sev es)
    else if t == TOK_CG_DIRECTIVE then
      case !(parseCGDirective env st) of
        DOk lt s1 () => wrapDeclared sPos env (DOk lt s1 (PDirective CGAction))
        DErr s1 sev es => pure (DErr s1 sev es)
    else if t == TOK_KW_IMPORT then do
        loc <- tapeBoundsIO env.tape sPos
        fatalLocMsg loc "Imports must go before any declarations or directives" env st
    else if t == TOK_PRAGMA then do
        ax <- tapeAuxIO env.tape sPos
        let pt = cast {to = Int} ax
        if pt == pragmaTag KwBuiltin then
          wrapDeclared sPos env !(parseBuiltinDecl env st)
          else if pt == pragmaTag KwTransform then
            wrapDeclared sPos env !(parseTransformDecl indents env rec le st)
          else if isFnDirectOptPragma pt then
            parsePrefixedDecl sPos indents env rec le st
          else
            case !(parseDirective indents env rec le st) of
              DOk lt s1 dir => wrapDeclared sPos env (DOk lt s1 (PDirective dir))
              DErr s1 sev es => pure (DErr s1 sev es)
    -- 3. Prefixed declarations (`doc` and/or visibility/totality/fnDirectOpt)
    else if t == TOK_DOC_COMMENT then
      parsePrefixedDecl sPos indents env rec le st
    else do
      visStart <- isVisOptStart env sPos
      if visStart then
        parsePrefixedDecl sPos indents env rec le st
        -- 4. Any other keyword is invalid at declaration start
        else if isKeywordTag t then
          case keywordAt (t - tokKwBase) of
            Just kw => do
              loc <- tapeBoundsIO env.tape sPos
              fatalLocMsg loc "Keyword '\{keywordText kw}' is not a valid start to a declaration" env st
            Nothing => fatalMsg "Couldn't parse declaration" env st
        -- 5. Unprefixed claim (`foo : T`), unnamed/named impl (`Show Foo where`), or definition (`foo x = y`)
        else parseUnprefixedDecl sPos t st
  where
    parseDefOrFail : Int -> PState rem -> IO (PRes True rem PDecl)
    parseDefOrFail sPos s1 =
      alt s1
        (\s2 =>
          case !(parseClause 0 Nothing indents env rec le s2) of
            DOk lt s3 cl => wrapDeclared sPos env (DOk lt s3 (PDef (singleton cl)))
            DErr s3 sev es => pure (DErr s3 sev es))
        (fatalMsg "Couldn't parse declaration" env)

    parseImplOrDef : Int -> Bool -> PState rem -> IO (PRes True rem PDecl)
    parseImplOrDef sPos skip s =
      if skip then do
          hasMarker <- hasClauseMarkerBeforeWhere indents env sPos
          if hasMarker then parseDefOrFail sPos s
            else alt s
                   (\s1 => wrapDeclared sPos env !(parseImplDeclBody Private [] indents env rec le s1))
                   (parseDefOrFail sPos)
        else
          alt s
            (\s1 => wrapDeclared sPos env !(parseImplDeclBody Private [] indents env rec le s1))
            (parseDefOrFail sPos)

    parseUnprefixedDecl : Int -> TokTag -> PState rem -> IO (PRes True rem PDecl)
    parseUnprefixedDecl sPos t st0 = do
      t1 <- tapeTagIO env.tape (sPos + 1)
      let skipClaim = t == TOK_IDENT && t1 /= TOK_SYM_COLON && t1 /= TOK_SYM_COMMA && t1 /= TOK_SYM_DOT_PAREN
      if skipClaim then parseImplOrDef sPos True st0
        else alt st0
               (\s => wrapDeclared sPos env !(parseLocalClaimBody "" Private [] indents env rec le s))
               (parseImplOrDef sPos False)
