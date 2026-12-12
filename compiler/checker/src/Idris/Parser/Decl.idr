-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Non-recursive top-level declaration and clause parsers for Idris 2.
module Idris.Parser.Decl

import Idris.Parser.Common
import Idris.Parser.ExprAtom
import Idris.Parser.Expr

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

export
parseWhereBlock : Int -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                  (1 _ : PState n rem) -> PRes n True rem (List PDecl)
parseWhereBlock col env rec le st =
  case expectKw KwWhere env st of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 () =>
      case parseBlockAfter col env rec.acc (transitive (stepLte lt1) le) st1 (\ind, leStep, s => callDecl rec env ((ltLe leStep (transitive (stepLt lt1) le))) ind s) of
        POk le2 st2 ds => POk (stepAdd lt1 le2) st2 (collectDefs ds)
        PErr st2 sev es => PErr st2 sev es


export
parsePlainBinder : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                   (1 _ : PState n rem) -> PRes n True rem PlainBinder
parsePlainBinder indents env rec le st =
  case withFC env st (parseUserName env) of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 nm =>
      case expectSym SymColon env st1 of
        PErr st2 sev es => PErr st2 sev es
        POk lt2 st2 () =>
          let 0 lt12 = stepAdd lt1 lt2 in
          case parseTypeExpr pdef indents env rec (lteSuccLeft ((transitive (stepLt lt12) le))) st2 of
            PErr st3 sev es => PErr st3 sev es
            POk lt3 st3 ty => POk (stepAdd lt12 lt3) st3 (MkWithName nm ty)


export
parseBasicMultiBinder : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                        (1 _ : PState n rem) -> PRes n True rem BasicMultiBinder
parseBasicMultiBinder indents env rec le st =
  case parseMultiplicity env st of
    PErr st1 sev es => PErr st1 sev es
    POk le1 st1 rig =>
      case parseSepBy1 rec.acc (transitive (stepLte le1) le) st1 (expectSym SymComma env)
             (\_, s => withFC env s (parseUserName env)) of
        PErr st2 sev es => PErr st2 sev es
        POk lt2 st2 nms =>
          case expectSym SymColon env st2 of
            PErr st3 sev es => PErr st3 sev es
            POk lt3 st3 () =>
              let 0 lt123 = stepAdd (stepAdd le1 lt2) lt3 in
              case parseTypeExpr pdef indents env rec (lteSuccLeft ((transitive (stepLt lt123) le))) st3 of
                PErr st4 sev es => PErr st4 sev es
                POk lt4 st4 ty => POk (stepAdd lt123 lt4) st4 (MkBasicMultiBinder rig nms ty)


export
parseTyDecls : {n : Nat} -> ({0 r : Nat} -> (1 _ : PState n r) -> PRes n True r Name) ->
               String -> IndentInfo -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
               (1 _ : PState n rem) -> PRes n True rem PTypeDecl
parseTyDecls declName predoc indents env rec le st =
  case withBounds env st (\s =>
         case parseSepBy1 rec.acc le s (expectSym SymComma env) (\leStep, s' =>
                case parseOptDocumentation env rec.acc (transitive leStep le) s' of
                  PErr s1 sev es => PErr s1 sev es
                  POk le1 s1 d =>
                    case withFC env s1 declName of
                      POk lt2 s2 nm => POk (stepAdd le1 lt2) s2 (d, nm)
                      PErr s2 sev es => PErr s2 sev es) of
           PErr s1 sev es => PErr s1 sev es
           POk lt1 s1 docns =>
             case withBounds env s1 (expectSym SymColon env) of
               PErr s2 sev es => PErr s2 sev es
               POk lt2 s2 b =>
                 let 0 lt12 = stepAdd lt1 lt2 in
                 case mustWorkBecause b.bounds "Expected a type declaration" env s2
                        (parseTypeExpr pdef indents env rec (lteSuccLeft ((transitive (stepLt lt12) le)))) of
                   POk lt3 s3 ty => POk (stepAdd lt12 lt3) s3 (docns, ty)
                   PErr s3 sev es => PErr s3 sev es) of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 bs =>
      case checkAtEnd indents env st1 of
        CErr st2 sev es => PErr st2 sev es
        COk st2 =>
          let (docns, ty) = bs.val in
          POk lt st2 (MkFCVal (boundToFC env.origin bs) (MkPTy docns predoc ty))


export
parseWithProblem : Int -> IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                   (1 _ : PState n rem) -> PRes n True rem PWithProblem
parseWithProblem col indents env rec le st =
  case parseMultiplicity env st of
    PErr st1 sev es => PErr st1 sev es
    POk le1 st1 rig =>
      case mustWorkRes (withBounds env st1 (expectSym SymParen env)) of
        PErr st2 sev es => PErr st2 sev es
        POk lt2 st2 start =>
          let 0 lt12 = stepAdd le1 lt2 in
          case parseBracketedExpr start indents env rec ((transitive (stepLt lt12) le)) st2 of
            PErr st3 sev es => PErr st3 sev es
            POk lt3 st3 wval =>
              let 0 lt123 = stepAdd lt12 lt3 in
              case optMaybe st3 (\s =>
                     case expectKw KwProof env s of
                       PErr s1 sev es => PErr s1 sev es
                       POk ltP s1 () =>
                         case parseMultiplicity env s1 of
                           PErr s2 sev es => PErr s2 sev es
                           POk leR s2 prig =>
                             case parseUserName env s2 of
                               POk ltU s3 pnm => POk (stepAdd (stepAdd ltP leR) ltU) s3 (prig, pnm)
                               PErr s3 sev es => PErr s3 sev es) of
                PErr st4 sev es => PErr st4 sev es
                POk le4 st4 prf => POk (stepAdd lt123 le4) st4 (MkPWithProblem rig wval prf)


export
parseRHS : (withArgs : Nat) -> WithBounds t -> Int -> IndentInfo ->
           (PTerm, List (FC, PTerm)) -> {n : Nat} -> PRead n ->
           {0 bound, rem : Nat} -> Rec n bound -> (0 lt : LT rem bound) -> (1 _ : PState n rem) -> PRes n True rem PClause
parseRHS withArgs start col indents lhs env rec lt st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_SYM_EQUALS then
        case withBounds env st0 (\s =>
               case stepToken env s of
                 PErr s1 sev es => PErr s1 sev es
                 POk lt1 s1 _ =>
                   case checkContinue indents env s1 of
                     CErr s2 _ es => PErr s2 Fatal es
                     COk s2 =>
                       case parseTypeExpr pdef indents env rec (lteSuccLeft (transitive (stepLt lt1) (lteSuccLeft lt))) s2 of
                         PErr s3 _ es => PErr s3 Fatal es
                         POk lt2 s3 rhs =>
                           let 0 lt12 = stepAdd lt1 lt2 in
                           case optWith [] s3 (parseWhereBlock col env rec (lteSuccLeft (transitive (stepLt lt12) (lteSuccLeft lt)))) of
                             POk le3 s4 ws => POk (stepAdd lt12 le3) s4 (rhs, ws)
                             PErr s4 _ es => PErr s4 Fatal es) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 b =>
            case curPosLoc env st1 of
              loc # st1' =>
                case checkAtEnd indents env st1' of
                  CErr st2 _ _ => fatalLocMsg loc "Not the end of a block entry, check indentation" env st2
                  COk st2 =>
                    let (rhs, ws) = b.val
                        fc = boundToFC env.origin (mergeBounds start b)
                    in POk lt st2 (MkPatClause fc (applyWithArgs lhs) rhs ws)
      else if t == TOK_KW_WITH then
        case withBounds env st0 (\s =>
               case stepToken env s of
                 PErr s1 sev es => PErr s1 sev es
                 POk lt1 s1 _ =>
                   case parseWithFlags env rec.acc (lteSuccLeft ((transitive (stepLt lt1) (lteSuccLeft lt)))) s1 of
                     PErr s2 sev es => PErr s2 sev es
                     POk le2 s2 flags =>
                       let 0 lt12 = stepAdd lt1 le2 in
                       case parseSepBy1 rec.acc (transitive (stepLte lt12) (lteSuccLeft lt)) s2 (expectSym SymBar env)
                              (\leStep, s' => parseWithProblem col indents env rec (lteSuccLeft ((ltLe leStep (transitive (stepLt lt12) (lteSuccLeft lt))))) s') of
                         PErr s3 sev es => PErr s3 sev es
                         POk lt3 s3 wps =>
                           let 0 lt123 = stepAdd lt12 lt3 in
                           case mustWorkRes (
                                  parseNonEmptyBlockAfter col env rec.acc (transitive (stepLte lt123) (lteSuccLeft lt)) s3
                                    (\ind, leStep, s' => callClause rec env ((ltLe leStep (transitive (stepLt lt123) (lteSuccLeft lt)))) (S (length wps.tail) + withArgs) (Just lhs) ind s')) of
                             POk lt4 s4 ws => POk (stepAdd lt123 lt4) s4 (flags, wps, forget ws)
                             PErr s4 sev es => PErr s4 sev es) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 b =>
            let (flags, wps, ws) = b.val
                fc = boundToFC env.origin (mergeBounds start b)
            in POk lt st1 (MkWithClause fc (applyWithArgs lhs) wps flags ws)
      else if t == TOK_KW_IMPOSSIBLE then
        case withBounds env st0 (stepToken env) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 end =>
            case checkAtEnd indents env st1 of
              CErr st2 sev es => PErr st2 sev es
              COk st2 =>
                POk lt st2 (MkImpossible (boundToFC env.origin (mergeBounds start end)) (applyWithArgs lhs))
      else failExp (ExpSym SymEquals) env st0


export
parseClause : (withArgs : Nat) -> IMaybe (isSucc withArgs) (PTerm, List (FC, PTerm)) ->
              IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
              (1 _ : PState n rem) -> PRes n True rem PClause
parseClause withArgs mlhs indents env rec le st =
  case withBounds env st (\s =>
         case getPos s of
           pos # s0 =>
             let col = tapeStartCol env.tape pos in
             case parseClauseLHS withArgs mlhs s0 of
               PErr s1 sev es => PErr s1 sev es
               POk lt1 s1 lhsws =>
                 case parseMany rec.acc (transitive (stepLte lt1) le) s1 (\leStep, s' =>
                        case expectSym SymBar env s' of
                          PErr s2 sev es => PErr s2 sev es
                          POk ltB s2 () =>
                            case withBounds env s2 (parseExpr plhs indents env rec (lteSuccLeft ((ltLe (transitive (stepLte ltB) leStep) (transitive (stepLt lt1) le))))) of
                              POk ltE s3 tm => POk (stepAdd ltB ltE) s3 (boundToFC env.origin tm, tm.val)
                              PErr s3 sev es => PErr s3 sev es) of
                   POk le2 s2 extra =>
                     POk (stepAdd lt1 le2) s2 (col, mapSnd (++ extra) lhsws)
                   PErr s2 sev es => PErr s2 sev es) of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 b =>
      let (col, lhs) = b.val
          extra = snd lhs
      in if withArgs /= length extra then
           fatalMsg ("Wrong number of 'with' arguments: expected " ++ show withArgs
                     ++ " but got " ++ show (length extra)) env st1
         else
           case parseRHS withArgs b col indents lhs env rec ((transitive (stepLt lt1) le)) st1 of
             POk lt2 st2 c => POk (stepAdd lt1 lt2) st2 c
             PErr st2 sev es => PErr st2 sev es
  where
    parseClauseLHS : (w : Nat) -> IMaybe (isSucc w) (PTerm, List (FC, PTerm)) ->
                     (1 _ : PState n rem) -> PRes n True rem (PTerm, List (FC, PTerm))
    parseClauseLHS Z Nothing s =
      case parseOpExpr plhs indents env rec le s of
        POk lt s1 e => POk lt s1 (e, [])
        PErr s1 sev es => PErr s1 sev es
    parseClauseLHS (S _) (Just lhsParent) s =
      case parseOpExpr plhs indents env rec le s of
        PErr s1 sev es => PErr s1 sev es
        POk lt s1 (PImplicit fc) => POk lt s1 (relocateLHS (virtualiseFC fc) lhsParent)
        POk lt s1 e              => POk lt s1 (e, [])

-- --------------------------------------------------------------------------
-- Data, record, interface, implementation, parameter, directive declarations
-- --------------------------------------------------------------------------


export
parseSimpleCon : PTerm -> IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                 (1 _ : PState n rem) -> PRes n True rem PTypeDecl
parseSimpleCon ret indents env rec le st =
  case withBounds env st (\s =>
         case parseOptDocumentation env rec.acc le s of
           PErr s1 sev es => PErr s1 sev es
           POk le1 s1 cdoc =>
             case withFC env s1 (parseDataConName env) of
               PErr s2 sev es => PErr s2 sev es
               POk lt2 s2 cname =>
                 let 0 lt12 = stepAdd le1 lt2 in
                 case parseMany rec.acc (transitive (stepLte lt12) le) s2 (\leStep, s' => withFC env s' (parseArgExpr plhs indents env rec (lteSuccLeft ((ltLe leStep (transitive (stepLt lt12) le)))))) of
                   PErr s3 sev es => PErr s3 sev es
                   POk le3 s3 params =>
                     case traverse conArg (concat (map distribData params)) of
                       Nothing => fatalMsg "Named arguments not allowed in ADT constructors" env s3
                       Just args =>
                         POk (stepAdd lt12 le3) s3 (cdoc, cname, mkDataConType ret args)) of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 b =>
      case checkAtEnd indents env st1 of
        CErr st2 sev es => PErr st2 sev es
        COk st2 =>
          let (cdoc, cname, conType) = b.val in
          POk lt st2 (MkFCVal (boundToFC env.origin b) (MkPTy (singleton ("", cname)) cdoc conType))


export
parseDataDeclBody : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                    (1 _ : PState n rem) -> PRes n True rem PDataDecl
parseDataDeclBody indents env rec le st =
  case withBounds env st (\s =>
         case getPos s of
           pos # s0 =>
             let col = tapeStartCol env.tape pos in
             case expectKw KwData env s0 of
               PErr s1 sev es => PErr s1 sev es
               POk lt1 s1 () =>
                 case mustWorkRes (withBounds env s1 (parseDataTypeName env)) of
                   POk lt2 s2 nm => POk (stepAdd lt1 lt2) s2 (col, nm)
                   PErr s2 sev es => PErr s2 sev es) of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 b =>
      let (col, nm) = b.val in
      case alt0 {c1 = True} {c2 = False} st1
             (parseSimpleData b nm rec (lteSuccLeft ((transitive (stepLt lt1) le))))
             (parseGadtData col b nm rec (lteSuccLeft ((transitive (stepLt lt1) le)))) of
        POk le2 st2 dat => POk (stepAdd lt1 le2) st2 dat
        PErr st2 sev es => PErr st2 sev es
  where
    parseSimpleData : WithBounds t -> WithBounds Name -> {0 r : Nat} ->
                      {0 b : Nat} -> Rec n b -> (0 _ : LTE r b) -> (1 _ : PState n r) -> PRes n True r PDataDecl
    parseSimpleData start tyName rec' le' s =
      case withBounds env s (\s0 =>
             case parseMany rec'.acc le' s0 (\_, s' => withBounds env s' (parseName env)) of
               PErr s1 sev es => PErr s1 sev es
               POk le1 s1 params =>
                 case withBounds env s1 (expectSym SymEquals env) of
                   PErr s2 sev es => PErr s2 sev es
                   POk lt2 s2 tyend =>
                     let 0 lt12 = stepAdd le1 lt2
                         tyfc = boundToFC env.origin (mergeBounds start tyend)
                         tyCon = PRef (boundToFC env.origin tyName) tyName.val
                         args = map (\x => PRef (boundToFC env.origin x) x.val) params
                         conRetTy = papply tyfc tyCon args
                     in case mustWorkRes (
                               parseSepBy1 rec'.acc (transitive (stepLte lt12) le') s2 (expectSym SymBar env)
                                 (\leStep, s' => parseSimpleCon conRetTy indents env rec' (lteSuccLeft ((ltLe leStep (transitive (stepLt lt12) le')))) s')) of
                          POk lt3 s3 cons => POk (stepAdd lt12 lt3) s3 (params, tyfc, forget cons)
                          PErr s3 sev es => PErr s3 sev es) of
        PErr s1 sev es => PErr s1 sev es
        POk lt s1 b =>
          let (params, tyfc, cons) = b.val
              tyConTy = mkTyConType env.origin tyfc params
          in POk lt s1 (MkPData (boundToFC env.origin (mergeBounds start b)) tyName.val (Just tyConTy) [] cons)

    parseDataBody : Int -> WithBounds t -> Name -> Maybe PTerm -> {0 r : Nat} ->
                    {0 b : Nat} -> Rec n b -> (0 _ : LTE r b) -> (1 _ : PState n r) -> PRes n False r PDataDecl
    parseDataBody mincol start tyname mty rec' le' s =
      alt0 {c1 = False} {c2 = True} s
        (\s0 =>
          case mty of
            Nothing => failMsg "Telescope is not optional in forward declaration" env s0
            Just ty =>
              case checkAtEndIndent indents env s0 of
                CErr s1 sev es => PErr s1 sev es
                COk s1 => POk StepSame s1 (MkPLater (boundToFC env.origin start) tyname ty))
        (\s0 =>
          case withBounds env s0 (\s1 =>
                 case mustWorkRes (expectKw KwWhere env s1) of
                   PErr s2 sev es => PErr s2 sev es
                   POk lt1 s2 () =>
                     case parseDataOpts env rec'.acc (lteSuccLeft ((transitive (stepLt lt1) le'))) s2 of
                       PErr s3 sev es => PErr s3 sev es
                       POk le2 s3 opts =>
                         let 0 lt12 = stepAdd lt1 le2 in
                         case parseBlockAfter mincol env rec'.acc (transitive (stepLte lt12) le') s3
                                (\ind, leStep, s' => parseTyDecls (\s'' => mustWorkRes (parseDataConName env s'')) "" ind env rec' (lteSuccLeft ((ltLe leStep (transitive (stepLt lt12) le')))) s') of
                           POk le3 s4 cs => POk (stepAdd lt12 le3) s4 (opts, cs)
                           PErr s4 sev es => PErr s4 sev es) of
            PErr s1 sev es => PErr s1 sev es
            POk lt s1 b =>
              let (opts, cs) = b.val in
              POk lt s1 (MkPData (boundToFC env.origin (mergeBounds start b)) tyname mty opts cs))

    parseGadtData : Int -> WithBounds t -> WithBounds Name -> {0 r : Nat} ->
                    {0 b : Nat} -> Rec n b -> (0 _ : LTE r b) -> (1 _ : PState n r) -> PRes n False r PDataDecl
    parseGadtData mincol start tyName rec' le' s =
      case optMaybe s (\s0 =>
             case expectSym SymColon env s0 of
               PErr s1 sev es => PErr s1 sev es
               POk lt1 s1 () =>
                 case parseTypeExpr pdef indents env rec' (lteSuccLeft ((transitive (stepLt lt1) le'))) (commitSt s1) of
                   POk lt2 s2 ty => POk (stepAdd lt1 lt2) s2 ty
                   PErr s2 sev es => PErr s2 sev es) of
        PErr s1 sev es => PErr s1 sev es
        POk le1 s1 mty =>
          case parseDataBody mincol start tyName.val mty rec' (transitive (stepLte le1) le') s1 of
            POk le2 s2 dat => POk (stepAdd le1 le2) s2 dat
            PErr s2 sev es => PErr s2 sev es


export
parseDirective : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                 (1 _ : PState n rem) -> PRes n True rem Directive
parseDirective indents env rec le st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos /= TOK_PRAGMA then failExp (ExpPragma KwHide) env st0
      else
        let pt = cast {to = Int} (tapeAux env.tape pos) in
        if pt == pragmaTag KwHide then
          dir1 KwHide (\s => alt s (parseFixityNS env)
                                   (\s' => case parseName env s' of
                                             POk lt s'' nm => POk lt s'' (HideName nm)
                                             PErr s'' sev es => PErr s'' sev es)) Hide st0
        else if pt == pragmaTag KwUnhide then dir1 KwUnhide (parseName env) Unhide st0
        else if pt == pragmaTag KwLogging then dir1 KwLogging (parseLogLevel env) Logging st0
        else if pt == pragmaTag KwAutoLazy then dir1 KwAutoLazy (parseOnOff env) LazyOn st0
        else if pt == pragmaTag KwUnboundImplicits then dir1 KwUnboundImplicits (parseOnOff env) UnboundImplicits st0
        else if pt == pragmaTag KwPrefixRecordProjections then dir1 KwPrefixRecordProjections (parseOnOff env) PrefixRecordProjections st0
        else if pt == pragmaTag KwNfMetavarThreshold then dir1 KwNfMetavarThreshold (parseIntLit env) (NFMetavarThreshold . fromInteger) st0
        else if pt == pragmaTag KwPair then
          case parsePragma KwPair env st0 of
            PErr st1 sev es => PErr st1 sev es
            POk lt1 st1 () =>
              case parseName env st1 of
                PErr st2 sev es => PErr st2 sev es
                POk lt2 st2 ty =>
                  case parseName env st2 of
                    PErr st3 sev es => PErr st3 sev es
                    POk lt3 st3 f =>
                      case parseName env st3 of
                        PErr st4 sev es => PErr st4 sev es
                        POk lt4 st4 sc =>
                          case checkAtEnd indents env st4 of
                            CErr st5 sev es => PErr st5 sev es
                            COk st5 =>
                              let 0 lt1234 = stepAdd (stepAdd (stepAdd lt1 lt2) lt3) lt4 in
                              POk lt1234 st5 (PairNames ty f sc)
        else if pt == pragmaTag KwRewrite then
          case parsePragma KwRewrite env st0 of
            PErr st1 sev es => PErr st1 sev es
            POk lt1 st1 () =>
              case parseName env st1 of
                PErr st2 sev es => PErr st2 sev es
                POk lt2 st2 eq =>
                  case parseName env st2 of
                    PErr st3 sev es => PErr st3 sev es
                    POk lt3 st3 rw =>
                      case checkAtEnd indents env st3 of
                        CErr st4 sev es => PErr st4 sev es
                        COk st4 =>
                          POk (stepAdd (stepAdd lt1 lt2) lt3) st4 (RewriteName eq rw)
        else if pt == pragmaTag KwIntegerLit then dir1 KwIntegerLit (parseName env) PrimInteger st0
        else if pt == pragmaTag KwStringLit then dir1 KwStringLit (parseName env) PrimString st0
        else if pt == pragmaTag KwCharLit then dir1 KwCharLit (parseName env) PrimChar st0
        else if pt == pragmaTag KwDoubleLit then dir1 KwDoubleLit (parseName env) PrimDouble st0
        else if pt == pragmaTag KwTTImpLit then dir1 KwTTImpLit (parseName env) PrimTTImp st0
        else if pt == pragmaTag KwNameLit then dir1 KwNameLit (parseName env) PrimName st0
        else if pt == pragmaTag KwDeclsLit then dir1 KwDeclsLit (parseName env) PrimDecls st0
        else if pt == pragmaTag KwName then
          case parsePragma KwName env st0 of
            PErr st1 sev es => PErr st1 sev es
            POk lt1 st1 () =>
              case parseName env st1 of
                PErr st2 sev es => PErr st2 sev es
                POk lt2 st2 nm =>
                  let 0 lt12 = stepAdd lt1 lt2 in
                  case parseSepBy1 rec.acc (transitive (stepLte lt12) le) st2 (expectSym SymComma env) (\_, s => parseUserName env s) of
                    PErr st3 sev es => PErr st3 sev es
                    POk lt3 st3 ns =>
                      case checkAtEnd indents env st3 of
                        CErr st4 sev es => PErr st4 sev es
                        COk st4 =>
                          POk (stepAdd lt12 lt3) st4 (Names nm (forget (map nameRoot ns)))
        else if pt == pragmaTag KwAllowOverloads then dir1 KwAllowOverloads (parseName env) Overloadable st0
        else if pt == pragmaTag KwLanguage then dir1 KwLanguage (\s => mustWorkRes (parseExtension env s)) Extension st0
        else if pt == pragmaTag KwDefault then dir1 KwDefault (parseTotalityOpt env) DefaultTotality st0
        else failExp (ExpPragma KwHide) env st0
  where
    dir1 : KwPragma -> ({0 r : Nat} -> (1 _ : PState n r) -> PRes n True r a) ->
           (a -> Directive) -> (1 _ : PState n rem) -> PRes n True rem Directive
    dir1 kw p mk s =
      case parsePragma kw env s of
        PErr s1 sev es => PErr s1 sev es
        POk lt1 s1 () =>
          case p s1 of
            PErr s2 sev es => PErr s2 sev es
            POk lt2 s2 v =>
              case checkAtEnd indents env s2 of
                CErr s3 sev es => PErr s3 sev es
                COk s3 => POk (stepAdd lt1 lt2) s3 (mk v)


export
parseDefImplicitField : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                        (1 _ : PState n rem) -> PRes n True rem (PiInfo PTerm)
parseDefImplicitField indents env rec le st =
  case expectKw KwDefault env st of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 () =>
      case parseSimpleExpr indents env rec (lteSuccLeft ((transitive (stepLt lt1) le))) (commitSt st1) of
        POk lt2 st2 tm => POk (stepAdd lt1 lt2) st2 (DefImplicit tm)
        PErr st2 sev es => PErr st2 sev es


export
parseConstraints : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                   (1 _ : PState n rem) -> PRes n False rem (List (Maybe Name, PTerm))
parseConstraints indents env rec le st =
  parseMany rec.acc le st (\leStep, s =>
    alt s
      (\s0 =>
        case parseAppExpr pdef indents env rec (transitive leStep le) s0 of
          PErr s1 sev es => PErr s1 sev es
          POk lt1 s1 tm =>
            case expectSym SymFatArrow env s1 of
              POk lt2 s2 () => POk (stepAdd lt1 lt2) s2 (Nothing, tm)
              PErr s2 sev es => PErr s2 sev es)
      (\s0 =>
        case expectSym SymParen env s0 of
          PErr s1 sev es => PErr s1 sev es
          POk lt1 s1 () =>
            case parseName env s1 of
              PErr s2 sev es => PErr s2 sev es
              POk lt2 s2 nm =>
                case expectSym SymColon env s2 of
                  PErr s3 sev es => PErr s3 sev es
                  POk lt3 s3 () =>
                    let 0 lt123 = stepAdd (stepAdd lt1 lt2) lt3 in
                    case parseTypeExpr pdef indents env rec (lteSuccLeft ((transitive (stepLt lt123) (transitive leStep le)))) s3 of
                      PErr s4 sev es => PErr s4 sev es
                      POk lt4 s4 tm =>
                        case expectSym SymParenClose env s4 of
                          PErr s5 sev es => PErr s5 sev es
                          POk lt5 s5 () =>
                            case expectSym SymFatArrow env s5 of
                              PErr s6 sev es => PErr s6 sev es
                              POk lt6 s6 () =>
                                let 0 ltAll = stepAdd
                                                (stepAdd (stepAdd lt123 lt4) lt5) lt6 in
                                POk ltAll s6 (Just nm, tm)))


export
parseImplBinds : IndentInfo -> (namedImpl : Bool) -> {n : Nat} -> PRead n ->
                 {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n False rem (List (WithFCRigName (PiBindData PTerm)))
parseImplBinds indents namedImpl env rec le st =
  case parseMany rec.acc le st (\leStep, sCb => parseBinds rec (transitive leStep le) sCb) of
    POk le st1 bss => POk le st1 (concat bss)
    PErr st1 sev es => PErr st1 sev es
  where
    isDefImp : PiInfo a -> Bool
    isDefImp (DefImplicit _) = True
    isDefImp _               = False

    parseBinds : {0 r : Nat} -> {0 b : Nat} -> Rec n b -> (0 _ : LTE r b) -> (1 _ : PState n r) -> PRes n True r (List (WithFCRigName (PiBindData PTerm)))
    parseBinds rec' le' s =
      case expectSym SymBrace env s of
        PErr s1 sev es => PErr s1 sev es
        POk lt1 s1 () =>
          case withBounds0 env s1 (\s' =>
                 optWith Implicit s' (parseDefImplicitField indents env rec' (lteSuccLeft ((transitive (stepLt lt1) le'))))) of
            PErr s2 sev es => PErr s2 sev es
            POk le2 s2 piInfo =>
              if not namedImpl && isDefImp piInfo.val then
                fatalLocMsg piInfo.bounds "Default implicits are allowed only for named implementations" env s2
              else
                let 0 lt12 = stepAdd lt1 le2 in
                case parsePiBindListName indents env rec' ((transitive (stepLt lt12) le')) s2 of
                  PErr s3 sev es => PErr s3 sev es
                  POk lt3 s3 (rig, nms, ty) =>
                    let ns = map (\nm => MkWithFCRigName (virtualiseFC nm.fc) rig nm (MkPiBindData piInfo.val ty)) (forget nms) in
                    case commitSymbol SymBraceClose env s3 of
                      PErr s4 sev es => PErr s4 sev es
                      POk lt4 s4 () =>
                        case commitSymbol SymArrow env s4 of
                          PErr s5 sev es => PErr s5 sev es
                          POk lt5 s5 () =>
                            let 0 ltAll = stepAdd
                                            (stepAdd (stepAdd lt12 lt3) lt4) lt5 in
                            POk ltAll s5 ns


export
parseFieldDecl : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                 (1 _ : PState n rem) -> PRes n True rem PField
parseFieldDecl indents env rec le st =
  case parseOptDocumentation env rec.acc le st of
    PErr st1 sev es => PErr st1 sev es
    POk le1 st1 doc =>
      case getPos st1 of
        p2 # st2 =>
          if tapeTag env.tape p2 == TOK_SYM_BRACE then
            case stepToken env st2 of
              PErr st3 sev es => PErr st3 sev es
              POk ltB st3 _ =>
                let st3c = commitSt st3
                    0 lt1B = stepAdd le1 ltB
                in case optWith Implicit st3c (\s =>
                          case getPos s of
                            p3 # s0 =>
                              if tapeTag env.tape p3 == TOK_KW_AUTO then
                                case stepToken env s0 of
                                  POk lt s1 _ => POk lt s1 AutoImplicit
                                  PErr s1 sev es => PErr s1 sev es
                              else parseDefImplicitField indents env rec (lteSuccLeft ((transitive (stepLt lt1B) le))) s0) of
                     PErr st4 sev es => PErr st4 sev es
                     POk leI st4 impl =>
                       let 0 lt1BI = stepAdd lt1B leI in
                       case parseFieldBody doc impl rec (lteSuccLeft ((transitive (stepLt lt1BI) le))) st4 of
                         PErr st5 sev es => PErr st5 sev es
                         POk ltF st5 fs =>
                           case expectSym SymBraceClose env st5 of
                             PErr st6 sev es => PErr st6 sev es
                             POk ltC st6 () =>
                               case checkAtEnd indents env st6 of
                                 CErr st7 sev es => PErr st7 sev es
                                 COk st7 =>
                                   POk (stepAdd (stepAdd lt1BI ltF) ltC) st7 fs
          else
            case parseFieldBody doc Explicit rec (transitive (stepLte le1) le) st2 of
              PErr st3 sev es => PErr st3 sev es
              POk ltF st3 fs =>
                case checkAtEnd indents env st3 of
                  CErr st4 sev es => PErr st4 sev es
                  COk st4 => POk (stepAdd le1 ltF) st4 fs
  where
    parseFieldBody : String -> PiInfo PTerm -> {0 r : Nat} -> {0 b : Nat} -> Rec n b -> (0 _ : LTE r b) ->
                     (1 _ : PState n r) -> PRes n True r PField
    parseFieldBody doc pi rec' le' s =
      case withBounds env s (\s0 =>
             case parseMultiplicity env s0 of
               PErr s1 sev es => PErr s1 sev es
               POk le1 s1 rig =>
                 case parseSepBy1 rec'.acc (transitive (stepLte le1) le') s1 (expectSym SymComma env) (\_, s' =>
                        withFC env s' (\s'' =>
                          case getPos s'' of
                            p' # s''' =>
                              if tapeTag env.tape p' == TOK_SYM_UNDERSCORE then
                                fatalLocMsg (tapeBounds env.tape p') "Fields have to be named" env s'''
                              else parseName env s''')) of
                   PErr s2 sev es => PErr s2 sev es
                   POk lt2 s2 nms =>
                     case expectSym SymColon env s2 of
                       PErr s3 sev es => PErr s3 sev es
                       POk lt3 s3 () =>
                         let 0 lt123 = stepAdd (stepAdd le1 lt2) lt3 in
                         case parseTypeExpr pdef indents env rec' (lteSuccLeft ((transitive (stepLt lt123) le'))) s3 of
                           POk lt4 s4 ty => POk (stepAdd lt123 lt4) s4 (rig, forget nms, ty)
                           PErr s4 sev es => PErr s4 sev es) of
        PErr s1 sev es => PErr s1 sev es
        POk lt s1 b =>
          let (rig, nms, ty) = b.val in
          POk lt s1 (MkWithFCDocRigNames (boundToFC env.origin b) doc rig nms (MkPiBindData pi ty))


export
parseTypedArg : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                (1 _ : PState n rem) -> PRes n True rem PBinder
parseTypedArg indents env rec le st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_SYM_PAREN then
        case parens env st0 (\ltP, sP => parsePiBindListName indents env rec ((transitive ltP le)) sP) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 (rig, nms, ty) => POk lt st1 (MkPBinder Explicit (MkBasicMultiBinder rig nms ty))
      else if t == TOK_SYM_BRACE then
        case stepToken env st0 of
          PErr st1 sev es => PErr st1 sev es
          POk lt1 st1 _ =>
            let st1c = commitSt st1 in
            case optWith Implicit st1c (\s =>
                   case getPos s of
                     p2 # s0 =>
                       if tapeTag env.tape p2 == TOK_KW_AUTO then
                         case stepToken env s0 of
                           POk lt s1 _ => POk lt s1 AutoImplicit
                           PErr s1 sev es => PErr s1 sev es
                       else parseDefImplicitField indents env rec (lteSuccLeft ((transitive (stepLt lt1) le))) s0) of
              PErr st2 sev es => PErr st2 sev es
              POk le2 st2 info =>
                let 0 lt12 = stepAdd lt1 le2 in
                case parsePiBindListName indents env rec ((transitive (stepLt lt12) le)) st2 of
                  PErr st3 sev es => PErr st3 sev es
                  POk lt3 st3 (rig, nms, ty) =>
                    case expectSym SymBraceClose env st3 of
                      PErr st4 sev es => PErr st4 sev es
                      POk lt4 st4 () =>
                        POk (stepAdd (stepAdd lt12 lt3) lt4) st4
                            (MkPBinder info (MkBasicMultiBinder rig nms ty))
      else failExp (ExpSym SymParen) env st0


export
parseRecordParam : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                   (1 _ : PState n rem) -> PRes n True rem PBinder
parseRecordParam indents env rec le st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_SYM_PAREN || t == TOK_SYM_BRACE then
        parseTypedArg indents env rec le st0
      else
        case withFC env st0 (parseUserName env) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 nm => POk lt st1 (MkFullBinder Explicit top nm (PInfer nm.fc))


export
parseIfaceDeclBody : String -> WithDefault Visibility Private -> IndentInfo -> {n : Nat} -> PRead n ->
                     {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem PDeclNoFC
parseIfaceDeclBody doc vis indents env rec le st =
  case getPos st of
    pos # st0 =>
      let col = tapeStartCol env.tape pos in
      case expectKw KwInterface env st0 of
        PErr st1 sev es => PErr st1 sev es
        POk lt1 st1 () =>
          case parseConstraints indents env rec (lteSuccLeft ((transitive (stepLt lt1) le))) st1 of
            PErr st2 sev es => PErr st2 sev es
            POk le2 st2 cons =>
              case parseName env st2 of
                PErr st3 sev es => PErr st3 sev es
                POk lt3 st3 nm =>
                  let 0 lt123 = stepAdd (stepAdd lt1 le2) lt3 in
                  case parseMany rec.acc (transitive (stepLte lt123) le) st3 (\leStep, sCb => parseIfaceParam rec (lteSuccLeft ((ltLe leStep (transitive (stepLt lt123) le)))) sCb) of
                    PErr st4 sev es => PErr st4 sev es
                    POk le4 st4 params =>
                      let 0 lt1234 = stepAdd lt123 le4 in
                      case optMaybe st4 (\s =>
                             case withBounds env s (expectSym SymBar env) of
                               PErr s1 sev es => PErr s1 sev es
                               POk ltB s1 b =>
                                 let 0 ltAll = stepAdd lt1234 ltB in
                                 case mustWorkBecause b.bounds "Expected list of determining parameters" env s1
                                        (\s' => parseSepBy1 rec.acc (lteSuccLeft ((transitive (stepLt ltAll) le))) s' (expectSym SymComma env) (\_, s'' => parseName env s'')) of
                                   POk ltD s2 det => POk (stepAdd ltB ltD) s2 det
                                   PErr s2 sev es => PErr s2 sev es) of
                        PErr st5 sev es => PErr st5 sev es
                        POk le5 st5 det =>
                          case expectKw KwWhere env st5 of
                            PErr st6 sev es => PErr st6 sev es
                            POk lt6 st6 () =>
                              let 0 lt123456 = stepAdd (stepAdd lt1234 le5) lt6 in
                              case optMaybe st6 (parseRecordConstructor env rec.acc (lteSuccLeft ((transitive (stepLt lt123456) le)))) of
                                PErr st7 sev es => PErr st7 sev es
                                POk le7 st7 dc =>
                                  let 0 lt1234567 = stepAdd lt123456 le7 in
                                  case parseBlockAfter col env rec.acc (transitive (stepLte lt1234567) le) st7 (\ind, leStep, s => callDecl rec env ((ltLe leStep (transitive (stepLt lt1234567) le))) ind s) of
                                    POk le8 st8 body =>
                                      POk (stepAdd lt1234567 le8) st8
                                          (PInterface vis cons nm doc params det dc (collectDefs body))
                                    PErr st8 sev es => PErr st8 sev es
  where
    parseIfaceParam : {0 r : Nat} -> {0 b : Nat} -> Rec n b -> (0 _ : LTE r b) -> (1 _ : PState n r) -> PRes n True r BasicMultiBinder
    parseIfaceParam rec' le' s =
      alt s
        (\s0 => parens env s0 (\ltP, sP => parseBasicMultiBinder indents env rec' (lteSuccLeft ((transitive ltP le'))) sP))
        (\s0 =>
          case withFC env s0 (parseName env) of
            PErr s1 sev es => PErr s1 sev es
            POk lt s1 nm => POk lt s1 (MkBasicMultiBinder erased (singleton nm) (PInfer nm.fc)))


export
parseImplDeclBody : Visibility -> List PFnOpt -> IndentInfo -> {n : Nat} -> PRead n ->
                    {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem PDeclNoFC
parseImplDeclBody vis opts indents env rec le st =
  case getPos st of
    pos # st0 =>
      let col = tapeStartCol env.tape pos in
      case optWith () st0 (expectKw KwImplementation env) of
        PErr st1 sev es => PErr st1 sev es
        POk le1 st1 () =>
          case optMaybe st1 (\s =>
                 case expectSym SymBracket env s of
                   PErr s1 sev es => PErr s1 sev es
                   POk ltB s1 () =>
                     case parseName env s1 of
                       PErr s2 sev es => PErr s2 sev es
                       POk ltN s2 nm =>
                         case expectSym SymBracketClose env s2 of
                           POk ltC s3 () => POk (stepAdd (stepAdd ltB ltN) ltC) s3 nm
                           PErr s3 sev es => PErr s3 sev es) of
            PErr st2 sev es => PErr st2 sev es
            POk le2 st2 iname =>
              let 0 le12 = stepAdd le1 le2 in
              case parseImplBinds indents (isJust iname) env rec (transitive (stepLte le12) le) st2 of
                PErr st3 sev es => PErr st3 sev es
                POk le3 st3 impls =>
                  let 0 le123 = stepAdd le12 le3 in
                  case parseConstraints indents env rec (transitive (stepLte le123) le) st3 of
                    PErr st4 sev es => PErr st4 sev es
                    POk le4 st4 cons =>
                      case parseName env st4 of
                        PErr st5 sev es => PErr st5 sev es
                        POk lt5 st5 nm =>
                          let 0 lt15 = stepAdd (stepAdd le123 le4) lt5 in
                          case parseMany rec.acc (transitive (stepLte lt15) le) st5 (\leStep, s =>
                                 case checkContinue indents env s of
                                   CErr s1 sev es => PErr s1 sev es
                                   COk s1 => parseSimpleExpr indents env rec (lteSuccLeft ((ltLe leStep (transitive (stepLt lt15) le)))) s1) of
                            PErr st6 sev es => PErr st6 sev es
                            POk le6 st6 params =>
                              let 0 lt16 = stepAdd lt15 le6 in
                              case optWith [] st6 (\s =>
                                     case expectKw KwUsing env s of
                                       PErr s1 sev es => PErr s1 sev es
                                       POk ltU s1 () =>
                                         let 0 ltAll = stepAdd lt16 ltU in
                                         case parseSome rec.acc (transitive (stepLte ltAll) le) s1 (\_, s' => parseName env s') of
                                           POk ltNs s2 ns => POk (stepAdd ltU ltNs) s2 (forget ns)
                                           PErr s2 sev es => PErr s2 sev es) of
                                PErr st7 sev es => PErr st7 sev es
                                POk le7 st7 nusing =>
                                  let 0 lt17 = stepAdd lt16 le7 in
                                  case optMaybe st7 (\s =>
                                         case expectKw KwWhere env s of
                                           PErr s1 sev es => PErr s1 sev es
                                           POk ltW s1 () =>
                                             let 0 ltAll = stepAdd lt17 ltW in
                                             case parseBlockAfter col env rec.acc (transitive (stepLte ltAll) le) s1 (\ind, leStep, s' => callDecl rec env ((ltLe leStep (transitive (stepLt ltAll) le))) ind s') of
                                               POk leB s2 ds => POk (stepAdd ltW leB) s2 (collectDefs ds)
                                               PErr s2 sev es => PErr s2 sev es) of
                                    PErr st8 sev es => PErr st8 sev es
                                    POk le8 st8 body =>
                                      case checkAtEnd indents env st8 of
                                        CErr st9 sev es => PErr st9 sev es
                                        COk st9 =>
                                          POk (stepAdd lt17 le8) st9
                                              (PImplementation vis opts Single impls cons nm params iname nusing body)


export
parseRecordDeclBody : String -> WithDefault Visibility Private -> Maybe TotalReq -> IndentInfo ->
                      {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                      (1 _ : PState n rem) -> PRes n True rem PDeclNoFC
parseRecordDeclBody doc vis mbtot indents env rec le st =
  case getPos st of
    pos # st0 =>
      let col = tapeStartCol env.tape pos in
      case expectKw KwRecord env st0 of
        PErr st1 sev es => PErr st1 sev es
        POk lt1 st1 () =>
          case mustWorkRes (parseDataTypeName env st1) of
            PErr st2 sev es => PErr st2 sev es
            POk lt2 st2 nm =>
              let 0 lt12 = stepAdd lt1 lt2 in
              case parseMany rec.acc (transitive (stepLte lt12) le) st2 (\leStep, s =>
                     case checkContinue indents env s of
                       CErr s1 sev es => PErr s1 sev es
                       COk s1 => parseRecordParam indents env rec (lteSuccLeft ((ltLe leStep (transitive (stepLt lt12) le)))) s1) of
                PErr st3 sev es => PErr st3 sev es
                POk le3 st3 params =>
                  let 0 lt123 = stepAdd lt12 le3 in
                  case alt0 {c1 = False} {c2 = True} st3
                         (\s =>
                           case checkAtEndIndent indents env s of
                             CErr s1 sev es => PErr s1 sev es
                             COk s1 => POk StepSame s1 (PRecord doc vis mbtot (MkPRecordLater nm params)))
                         (\s =>
                           case mustWorkRes (expectKw KwWhere env s) of
                             PErr s1 sev es => PErr s1 sev es
                             POk ltW s1 () =>
                               let 0 ltAll = stepAdd lt123 ltW in
                               case parseDataOpts env rec.acc (lteSuccLeft ((transitive (stepLt ltAll) le))) s1 of
                                 PErr s2 sev es => PErr s2 sev es
                                 POk leO s2 opts =>
                                   let 0 ltAllO = stepAdd ltAll leO in
                                   case parseBlockWithOptHeaderAfter col env rec.acc (transitive (stepLte ltAllO) le) s2
                                          (\idt, leStep, s' =>
                                            case parseRecordConstructor env rec.acc (lteSuccLeft ((ltLe leStep (transitive (stepLt ltAllO) le)))) s' of
                                              PErr s3 sev es => PErr s3 sev es
                                              POk ltRc s3 rc =>
                                                case checkAtEnd idt env s3 of
                                                  COk s4 => POk ltRc s4 rc
                                                  CErr s4 sev es => PErr s4 sev es)
                                          (\idt, leStep, s' => parseFieldDecl idt env rec (lteSuccLeft ((ltLe leStep (transitive (stepLt ltAllO) le)))) s') of
                                     PErr s3 sev es => PErr s3 sev es
                                     POk leF s3 (dc, flds) =>
                                       POk (stepAdd (stepAdd ltW leO) leF)
                                           s3 (PRecord doc vis mbtot (MkPRecord nm params opts dc flds))) of
                    POk le4 st4 decl => POk (stepAdd lt123 le4) st4 decl
                    PErr st4 sev es => PErr st4 sev es


export
parseNamespaceDeclBody : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                         (1 _ : PState n rem) -> PRes n True rem PDeclNoFC
parseNamespaceDeclBody indents env rec le st =
  case getPos st of
    pos # st0 =>
      let col = tapeStartCol env.tape pos in
      case expectKw KwNamespace env st0 of
        PErr st1 sev es => PErr st1 sev es
        POk lt1 st1 () =>
          case mustWorkRes (parseNamespaceId env st1) of
            PErr st2 sev es => PErr st2 sev es
            POk lt2 st2 ns =>
              let 0 lt12 = stepAdd lt1 lt2 in
              case parseBlockAfter col env rec.acc (transitive (stepLte lt12) le) st2 (\ind, leStep, s => callDecl rec env ((ltLe leStep (transitive (stepLt lt12) le))) ind s) of
                POk le3 st3 ds => POk (stepAdd lt12 le3) st3 (PNamespace ns (collectDefs ds))
                PErr st3 sev es => PErr st3 sev es


export
parseFailDecls : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                 (1 _ : PState n rem) -> PRes n True rem PDeclNoFC
parseFailDecls indents env rec le st =
  case getPos st of
    pos # st0 =>
      let col = tapeStartCol env.tape pos in
      case expectKw KwFailing env st0 of
        PErr st1 sev es => PErr st1 sev es
        POk lt1 st1 () =>
          case optMaybe st1 (\s => alt s (parseSimpleMultiStr env) (parseSimpleStr env)) of
            PErr st2 sev es => PErr st2 sev es
            POk le2 st2 msg =>
              let 0 lt12 = stepAdd lt1 le2 in
              case parseNonEmptyBlockAfter col env rec.acc (transitive (stepLte lt12) le) st2 (\ind, leStep, s => callDecl rec env ((ltLe leStep (transitive (stepLt lt12) le))) ind s) of
                POk lt3 st3 ds => POk (stepAdd lt12 lt3) st3 (PFail msg (collectDefs (forget ds)))
                PErr st3 sev es => PErr st3 sev es


export
parseMutualDecls : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                   (1 _ : PState n rem) -> PRes n True rem PDeclNoFC
parseMutualDecls indents env rec le st =
  case getPos st of
    pos # st0 =>
      let col = tapeStartCol env.tape pos in
      case expectKw KwMutual env st0 of
        PErr st1 sev es => PErr st1 sev es
        POk lt1 st1 () =>
          case parseNonEmptyBlockAfter col env rec.acc (transitive (stepLte lt1) le) st1 (\ind, leStep, s => callDecl rec env ((ltLe leStep (transitive (stepLt lt1) le))) ind s) of
            POk lt2 st2 ds => POk (stepAdd lt1 lt2) st2 (PMutual (collectDefs (forget ds)))
            PErr st2 sev es => PErr st2 sev es


export
parseUsingDecls : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                  (1 _ : PState n rem) -> PRes n True rem PDeclNoFC
parseUsingDecls indents env rec le st =
  case getPos st of
    pos # st0 =>
      let col = tapeStartCol env.tape pos in
      case expectKw KwUsing env st0 of
        PErr st1 sev es => PErr st1 sev es
        POk lt1 st1 () =>
          case expectSym SymParen env st1 of
            PErr st2 sev es => PErr st2 sev es
            POk lt2 st2 () =>
              let 0 lt12 = stepAdd lt1 lt2 in
              case parseSepBy rec.acc (transitive (stepLte lt12) le) st2 (expectSym SymComma env) (\leStep, s =>
                     case optMaybe s (\s0 =>
                            case parseUserName env s0 of
                              PErr s1 sev es => PErr s1 sev es
                              POk ltN s1 nm =>
                                case expectSym SymColon env s1 of
                                  POk ltC s2 () => POk (stepAdd ltN ltC) s2 nm
                                  PErr s2 sev es => PErr s2 sev es) of
                       PErr s1 sev es => PErr s1 sev es
                       POk leN s1 mnm =>
                         case parseTypeExpr pdef indents env rec (lteSuccLeft ((ltLe (transitive (stepLte leN) leStep) (transitive (stepLt lt12) le)))) s1 of
                           POk ltT s2 ty => POk (stepAdd leN ltT) s2 (mnm, ty)
                           PErr s2 sev es => PErr s2 sev es) of
                PErr st3 sev es => PErr st3 sev es
                POk le3 st3 us =>
                  case expectSym SymParenClose env st3 of
                    PErr st4 sev es => PErr st4 sev es
                    POk lt4 st4 () =>
                      let 0 lt1234 = stepAdd (stepAdd lt12 le3) lt4 in
                      case parseNonEmptyBlockAfter col env rec.acc (transitive (stepLte lt1234) le) st4 (\ind, leStep, s => callDecl rec env ((ltLe leStep (transitive (stepLt lt1234) le))) ind s) of
                        POk lt5 st5 ds => POk (stepAdd lt1234 lt5) st5 (PUsing us (collectDefs (forget ds)))
                        PErr st5 sev es => PErr st5 sev es


export
parseParamDecls : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                  (1 _ : PState n rem) -> PRes n True rem PDeclNoFC
parseParamDecls indents env rec le st =
  case getPos st of
    pos # st0 =>
      let startCol = tapeStartCol env.tape pos in
      case expectKw KwParameters env st0 of
        PErr st1 sev es => PErr st1 sev es
        POk lt1 st1 () =>
          case alt st1
                 (\s => case parseSome rec.acc (transitive (stepLte lt1) le) s (\leStep, s' => parseTypedArg indents env rec (lteSuccLeft ((ltLe leStep (transitive (stepLt lt1) le)))) s') of
                          POk lt s1 ps => POk lt s1 (Right ps)
                          PErr s1 sev es => PErr s1 sev es)
                 (\s => withWarn OldParameterSyntax env s (\s0 =>
                          case parens env s0 (\ltP, s1 =>
                                 parseSepBy1 rec.acc (lteSuccLeft ((ltLe (lteSuccLeft ltP) (transitive (stepLt lt1) le)))) s1 (expectSym SymComma env) (\leStep2, s2 => parsePlainBinder indents env rec (lteSuccLeft ((ltLe leStep2 (ltLe (lteSuccLeft ltP) (transitive (stepLt lt1) le))))) s2)) of
                            POk lt s1 ps => POk lt s1 (Left ps)
                            PErr s1 sev es => PErr s1 sev es)) of
            PErr st2 sev es => PErr st2 sev es
            POk lt2 st2 args =>
              let 0 lt12 = stepAdd lt1 lt2 in
              case parseNonEmptyBlockAfter startCol env rec.acc (transitive (stepLte lt12) le) st2 (\ind, leStep, s => callDecl rec env ((ltLe leStep (transitive (stepLt lt12) le))) ind s) of
                POk lt3 st3 ds => POk (stepAdd lt12 lt3) st3 (PParameters args (collectDefs (forget ds)))
                PErr st3 sev es => PErr st3 sev es


export
parseTransformDecl : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                     (1 _ : PState n rem) -> PRes n True rem PDeclNoFC
parseTransformDecl indents env rec le st =
  case parsePragma KwTransform env st of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 () =>
      case parseSimpleStr env st1 of
        PErr st2 sev es => PErr st2 sev es
        POk lt2 st2 nm =>
          let 0 lt12 = stepAdd lt1 lt2 in
          case parseExpr plhs indents env rec (lteSuccLeft ((transitive (stepLt lt12) le))) st2 of
            PErr st3 sev es => PErr st3 sev es
            POk lt3 st3 lhs =>
              case expectSym SymEquals env st3 of
                PErr st4 sev es => PErr st4 sev es
                POk lt4 st4 () =>
                  let 0 lt1234 = stepAdd (stepAdd lt12 lt3) lt4 in
                  case parseExpr pnowith indents env rec (lteSuccLeft ((transitive (stepLt lt1234) le))) st4 of
                    POk lt5 st5 rhs => POk (stepAdd lt1234 lt5) st5 (PTransform nm lhs rhs)
                    PErr st5 sev es => PErr st5 sev es


export
parseLocalClaimBody : String -> Visibility -> List PFnOpt -> IndentInfo ->
                      {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                      (1 _ : PState n rem) -> PRes n True rem PDeclNoFC
parseLocalClaimBody doc vis opts indents env rec le st =
  case parseMultiplicity env st of
    PErr st1 sev es => PErr st1 sev es
    POk le1 st1 rig =>
      case parseTyDecls (parseName env) doc indents env rec (transitive (stepLte le1) le) st1 of
        POk lt2 st2 cls => POk (stepAdd le1 lt2) st2 (PClaim (MkPClaim rig vis opts cls))
        PErr st2 sev es => PErr st2 sev es

-- --------------------------------------------------------------------------
-- Prefix-factored, O(1)-dispatched top-level declaration parser
-- --------------------------------------------------------------------------


export
parsePrefixedDecl : Nat -> IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                    (1 _ : PState n rem) -> PRes n True rem PDecl
parsePrefixedDecl sPos indents env rec le st =
  case parseOptDocumentation env rec.acc le st of
    PErr st1 sev es => PErr st1 sev es
    POk leDoc st1 doc =>
      case getPos st1 of
        pAfterDoc # st1' =>
          if tapeTag env.tape pAfterDoc == TOK_KW_NAMESPACE then
            case parseNamespaceDeclBody indents env rec (transitive (stepLte leDoc) le) st1' of
              POk ltN st2 d => wrapDeclared sPos env (POk (stepAdd leDoc ltN) st2 d)
              PErr st2 sev es => PErr st2 sev es
          else
            case parseMany rec.acc (transitive (stepLte leDoc) le) st1' (\leStep, s => parseVisOpt env rec (transitive leStep (transitive (stepLte leDoc) le)) s) of
              PErr st2 sev es => PErr st2 sev es
              POk leVO st2 visOpts =>
                let 0 lePre = stepAdd leDoc leVO in
                case getPos st2 of
                  pBody # st2' =>
                    let tBody = tapeTag env.tape pBody in
                    if tBody == TOK_KW_DATA then
                      case extractDataVisOpt visOpts of
                        Just (vis, mbTot) =>
                          case parseDataDeclBody indents env rec (transitive (stepLte lePre) le) st2' of
                            POk ltD st3 dat =>
                              wrapDeclared sPos env (POk (stepAdd lePre ltD) st3 (PData doc vis mbTot dat))
                            PErr st3 sev es => PErr st3 sev es
                        Nothing => fatalMsg "Couldn't parse declaration" env st2'
                    else if tBody == TOK_KW_RECORD then
                      case extractDataVisOpt visOpts of
                        Just (vis, mbTot) =>
                          case parseRecordDeclBody doc vis mbTot indents env rec (transitive (stepLte lePre) le) st2' of
                            POk ltR st3 d =>
                              wrapDeclared sPos env (POk (stepAdd lePre ltR) st3 d)
                            PErr st3 sev es => PErr st3 sev es
                        Nothing => fatalMsg "Couldn't parse declaration" env st2'
                    else if tBody == TOK_KW_INTERFACE then
                      case visOpts of
                        [] =>
                          case parseIfaceDeclBody doc defaulted indents env rec (transitive (stepLte lePre) le) st2' of
                            POk ltI st3 d => wrapDeclared sPos env (POk (stepAdd lePre ltI) st3 d)
                            PErr st3 sev es => PErr st3 sev es
                        [VisItem v] =>
                          case parseIfaceDeclBody doc (specified v) indents env rec (transitive (stepLte lePre) le) st2' of
                            POk ltI st3 d => wrapDeclared sPos env (POk (stepAdd lePre ltI) st3 d)
                            PErr st3 sev es => PErr st3 sev es
                        _ => fatalMsg "Couldn't parse declaration" env st2'
                    else if tBody == TOK_KW_INFIXL || tBody == TOK_KW_INFIXR || tBody == TOK_KW_INFIX || tBody == TOK_KW_PREFIX
                         || tBody == TOK_KW_AUTOBIND || tBody == TOK_KW_TYPEBIND then
                      -- Fixity decl: no doc allowed, at most one visibility modifier; FC starts at `fix`!
                      if doc /= "" then fatalMsg "Couldn't parse declaration" env st2'
                      else
                        let mvis : Maybe (WithDefault Visibility Export)
                            mvis = case visOpts of
                                     []          => Just defaulted
                                     [VisItem v] => Just (specified v)
                                     _           => Nothing
                        in case mvis of
                             Nothing => fatalMsg "Couldn't parse declaration" env st2'
                             Just vis =>
                               case parseOpBindingKw env st2' of
                                 PErr st3 sev es => PErr st3 sev es
                                 POk leB st3 bind =>
                                   let 0 lePreB = stepAdd lePre leB in
                                   case parseFixDeclBody vis bind env rec.acc (transitive (stepLte lePreB) le) st3 of
                                     POk ltF st4 d => POk (stepAdd lePreB ltF) st4 d
                                     PErr st4 sev es => PErr st4 sev es
                    else
                      -- Claim or implementation
                      case getVisibilityFrom Nothing visOpts of
                        Left msg => fatalMsg msg env st2'
                        Right vis =>
                          let opts = extractOpts visOpts in
                          if tBody == TOK_KW_IMPLEMENTATION then
                            case parseImplDeclBody vis opts indents env rec (transitive (stepLte lePre) le) st2' of
                              POk ltI st4 d => wrapDeclared sPos env (POk (stepAdd lePre ltI) st4 d)
                              PErr st4 sev es => PErr st4 sev es
                          else
                            case alt st2'
                                   (\s => parseLocalClaimBody doc vis opts indents env rec (transitive (stepLte lePre) le) s)
                                   (\s => alt s
                                            (parseImplDeclBody vis opts indents env rec (transitive (stepLte lePre) le))
                                            (fatalMsg "Couldn't parse declaration" env)) of
                              POk ltD st4 d => wrapDeclared sPos env (POk (stepAdd lePre ltD) st4 d)
                              PErr st4 sev es => PErr st4 sev es

------------------------------------------------------------------------------
-- Top-level module entry points
------------------------------------------------------------------------------

-- Zero-alloc lookahead on an unprefixed declaration starting at `pos`:
-- returns `True` if a depth-0 `=`, `with`, or `impossible` appears before `where`
-- or end-of-block. Such a declaration cannot be an `implementation` header, so
-- skipping `parseImplDeclBody` avoids parsing every function clause LHS twice!
hasClauseMarkerBeforeWhere : IndentInfo -> {n : Nat} -> PRead n -> Nat -> Bool
hasClauseMarkerBeforeWhere {n} indents env pos = go (S pos) 0 (minus n (S pos))
  where
    -- Contiguous open range covers `.(` `.[|` `@{` `[|` `(` `{` `[<` `[>` `[` `` `(` `` `` `{` `` `` `[` ``
    isGroupOpen : TokTag -> Bool
    isGroupOpen t = (t >= TOK_SYM_DOT_PAREN && t <= TOK_SYM_QUOTE_BRACKET) || t == TOK_INTERP_BEGIN

    -- Contiguous close range covers `)` `|]` `}` `]`
    isGroupClose : TokTag -> Bool
    isGroupClose t = (t >= TOK_SYM_PAREN_CLOSE && t <= TOK_SYM_BRACKET_CLOSE) || t == TOK_INTERP_END

    go : Nat -> Nat -> Nat -> Bool
    go _ _ Z = False
    go i depth (S fuel) =
      let t = tapeTag env.tape i in
      if t == TOK_END_INPUT then False
      else if depth == 0 then
        if isAtEnd indents env i || t == TOK_KW_WHERE then False
        else if t == TOK_SYM_EQUALS || t == TOK_KW_WITH || t == TOK_KW_IMPOSSIBLE then True
        else if isGroupOpen t then go (S i) 1 fuel
        else go (S i) 0 fuel
      else
        if isGroupOpen t then go (S i) (S depth) fuel
        else if isGroupClose t then go (S i) (minus depth 1) fuel
        else go (S i) depth fuel

export
parseTopDecl : IndentInfo -> {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
               (1 _ : PState n rem) -> PRes n True rem PDecl
parseTopDecl indents env rec le st =
  case getPos st of
    sPos # st0 =>
      let t = tapeTag env.tape sPos in
      -- 1. Reserved identifier start check (`String : Type` -> fatal)
      if t == TOK_IDENT && isReservedName (tapeIdent env.tape (tapeAux env.tape sPos)) then
        fatalLocMsg (tapeBounds env.tape sPos) "Cannot begin a declaration with a reserved identifier" env st0
      -- 2. Direct keyword declarations (zero doc/vis/opts prefix!)
      else if t == TOK_KW_DATA then
        wrapDeclared sPos env (
          case parseDataDeclBody indents env rec le st0 of
            POk lt s1 dat => POk lt s1 (PData "" defaulted Nothing dat)
            PErr s1 sev es => PErr s1 sev es)
      else if t == TOK_KW_RECORD then
        wrapDeclared sPos env (parseRecordDeclBody "" defaulted Nothing indents env rec le st0)
      else if t == TOK_KW_INTERFACE then
        wrapDeclared sPos env (parseIfaceDeclBody "" defaulted indents env rec le st0)
      else if t == TOK_KW_NAMESPACE then
        wrapDeclared sPos env (parseNamespaceDeclBody indents env rec le st0)
      else if t == TOK_KW_FAILING then
        wrapDeclared sPos env (parseFailDecls indents env rec le st0)
      else if t == TOK_KW_MUTUAL then
        wrapDeclared sPos env (parseMutualDecls indents env rec le st0)
      else if t == TOK_KW_PARAMETERS then
        wrapDeclared sPos env (parseParamDecls indents env rec le st0)
      else if t == TOK_KW_USING then
        wrapDeclared sPos env (parseUsingDecls indents env rec le st0)
      else if t == TOK_KW_IMPLEMENTATION then
        wrapDeclared sPos env (parseImplDeclBody Private [] indents env rec le st0)
      else if t == TOK_KW_INFIXL || t == TOK_KW_INFIXR || t == TOK_KW_INFIX || t == TOK_KW_PREFIX then
        parseFixDeclBody defaulted NotBinding env rec.acc le st0
      else if t == TOK_KW_AUTOBIND || t == TOK_KW_TYPEBIND then
        case parseOpBindingKw env st0 of
          PErr s1 sev es => PErr s1 sev es
          POk le1 s1 bind =>
            case parseFixDeclBody defaulted bind env rec.acc (transitive (stepLte le1) le) s1 of
              POk lt2 s2 d => POk (stepAdd le1 lt2) s2 d
              PErr s2 sev es => PErr s2 sev es
      else if t == TOK_CG_DIRECTIVE then
        wrapDeclared sPos env (
          case parseCGDirective env st0 of
            POk lt s1 () => POk lt s1 (PDirective CGAction)
            PErr s1 sev es => PErr s1 sev es)
      else if t == TOK_KW_IMPORT then
        fatalLocMsg (tapeBounds env.tape sPos) "Imports must go before any declarations or directives" env st0
      else if t == TOK_PRAGMA then
        let pt = cast {to = Int} (tapeAux env.tape sPos) in
        if pt == pragmaTag KwBuiltin then
          wrapDeclared sPos env (parseBuiltinDecl env st0)
        else if pt == pragmaTag KwTransform then
          wrapDeclared sPos env (parseTransformDecl indents env rec le st0)
        else if isFnDirectOptPragma pt then
          parsePrefixedDecl sPos indents env rec le st0
        else
          wrapDeclared sPos env (
            case parseDirective indents env rec le st0 of
              POk lt s1 dir => POk lt s1 (PDirective dir)
              PErr s1 sev es => PErr s1 sev es)
      -- 3. Prefixed declarations (`doc` and/or visibility/totality/fnDirectOpt)
      else if t == TOK_DOC_COMMENT || isVisOptStart env sPos then
        parsePrefixedDecl sPos indents env rec le st0
      -- 4. Any other keyword is invalid at declaration start
      else if isKeywordTag t then
        case keywordAt (t - tokKwBase) of
          Just kw => fatalLocMsg (tapeBounds env.tape sPos)
                       "Keyword '\{keywordText kw}' is not a valid start to a declaration" env st0
          Nothing => fatalMsg "Couldn't parse declaration" env st0
      -- 5. Unprefixed claim (`foo : T`), unnamed/named impl (`Show Foo where`), or definition (`foo x = y`)
      else
        let t1 = tapeTag env.tape (S sPos)
            skipClaim = t == TOK_IDENT && t1 /= TOK_SYM_COLON && t1 /= TOK_SYM_COMMA && t1 /= TOK_SYM_DOT_PAREN
            parseDefOrFail : (1 _ : PState n rem) -> PRes n True rem PDecl
            parseDefOrFail s1 =
              alt s1
                (\s2 => wrapDeclared sPos env (
                          case parseClause 0 Nothing indents env rec le s2 of
                            POk lt s3 cl => POk lt s3 (PDef (singleton cl))
                            PErr s3 sev es => PErr s3 sev es))
                (fatalMsg "Couldn't parse declaration" env)
            parseImplOrDef : (1 _ : PState n rem) -> PRes n True rem PDecl
            parseImplOrDef s =
              if skipClaim && hasClauseMarkerBeforeWhere indents env sPos then
                parseDefOrFail s
              else
                alt s
                  (\s1 => wrapDeclared sPos env (parseImplDeclBody Private [] indents env rec le s1))
                  parseDefOrFail
        in if skipClaim then parseImplOrDef st0
           else alt st0
                  (\s => wrapDeclared sPos env (parseLocalClaimBody "" Private [] indents env rec le s))
                  parseImplOrDef


