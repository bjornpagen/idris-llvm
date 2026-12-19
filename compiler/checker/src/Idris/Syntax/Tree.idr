-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Flat Structure-of-Arrays parse tree (`AstBuilder` / `ParseTree`) with
||| structural `child < parent` decoding.
|||
||| Nodes are allocated post-order into 5 parallel unboxed linear arrays
||| (`kind : Bits8`, `sLC : Bits64`, `eLC : Bits64`, `d0 : Bits32`,
||| `d1 : Bits32`) sharing a single `(n, cap, fits)` invariant, plus a dense
||| `extras` vector only for compound/payload forms. Every child is minted
||| strictly before its parent (`child.place < parent.place`), which proves
||| decoding terminates without a `sizes` column, without `unfolding`/`Count`,
||| and without a second `bounded` traversal on freeze.
module Idris.Syntax.Tree

import Idris.Syntax
import Idris.Syntax.Traversals
import TTImp.TTImp

import Array
import Control.WellFounded
import Data.Bits
import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.Nat.Order.Properties
import Data.Singleton
import Data.So
import Libraries.Data.WithDefault
import Linear.Notation
import Linear.Vec
import Typecomb.Core.Cursor

%default total

%hide Core.Core.(>>=)
%hide Core.Core.(>>)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

------------------------------------------------------------------------------
-- Forms & typed node indices
------------------------------------------------------------------------------

||| The syntax a node of the parse tree stands for.
public export
data Form
  = FTerm | FClause | FDecl | FDo | FStr | FUpdate | FOpt | FData | FRecord
  | FTyDecl | FField | FWith | FNames | FBinder | FPlain | FImplicit

||| A node minted in the parse tree: its dense index (`place`). Every child
||| has strictly smaller `place` than any parent built from it.
public export
record Id (x : Form) where
  constructor MkId
  place : Nat

------------------------------------------------------------------------------
-- Packed FC & inline node kind tags (bits 0..5 = kind, bit 6 = EmptyFC, bit 7 = Virtual)
------------------------------------------------------------------------------

FLAG_EMPTY_FC : Bits8; FLAG_EMPTY_FC = 0x40
FLAG_VIRTUAL  : Bits8; FLAG_VIRTUAL  = 0x80
KIND_MASK     : Bits8; KIND_MASK     = 0x3F

NK_APP           : Bits8; NK_APP           = 1
NK_WITH_APP      : Bits8; NK_WITH_APP      = 2
NK_AUTO_APP      : Bits8; NK_AUTO_APP      = 3
NK_BRACKETED     : Bits8; NK_BRACKETED     = 4
NK_DOTTED        : Bits8; NK_DOTTED        = 5
NK_DELAY         : Bits8; NK_DELAY         = 6
NK_FORCE         : Bits8; NK_FORCE         = 7
NK_DELAYED_LAZY  : Bits8; NK_DELAYED_LAZY  = 8
NK_DELAYED_INF   : Bits8; NK_DELAYED_INF   = 9
NK_BANG          : Bits8; NK_BANG          = 10
NK_QUOTE         : Bits8; NK_QUOTE         = 11
NK_UNQUOTE       : Bits8; NK_UNQUOTE       = 12
NK_RELOCATED     : Bits8; NK_RELOCATED     = 13
NK_PAIR          : Bits8; NK_PAIR          = 14
NK_REWRITE       : Bits8; NK_REWRITE       = 15
NK_NEW_PI        : Bits8; NK_NEW_PI        = 16
NK_TYPE          : Bits8; NK_TYPE          = 17
NK_IMPLICIT      : Bits8; NK_IMPLICIT      = 18
NK_INFER         : Bits8; NK_INFER         = 19
NK_SEARCH        : Bits8; NK_SEARCH        = 20
NK_UNIT          : Bits8; NK_UNIT          = 21
NK_CL_IMPOSSIBLE : Bits8; NK_CL_IMPOSSIBLE = 22
NK_ST_EXP        : Bits8; NK_ST_EXP        = 23
NK_ST_REWRITE    : Bits8; NK_ST_REWRITE    = 24
NK_PC_INTERP     : Bits8; NK_PC_INTERP     = 25
NK_EXTRA         : Bits8; NK_EXTRA         = 26

%inline
packFC : FC -> (Bits8, Bits64, Bits64)
packFC EmptyFC = (FLAG_EMPTY_FC, 0, 0)
packFC (MkFC _ (sl, sc) (el, ec)) = (0, packLC sl sc, packLC el ec)
packFC (MkVirtualFC _ (sl, sc) (el, ec)) = (FLAG_VIRTUAL, packLC sl sc, packLC el ec)

%inline
unpackFC : OriginDesc -> Bits8 -> Bits64 -> Bits64 -> FC
unpackFC origin k sLC eLC =
  if (k .&. FLAG_EMPTY_FC) /= 0 then EmptyFC
  else if (k .&. FLAG_VIRTUAL) /= 0 then MkVirtualFC origin (unpackPos sLC) (unpackPos eLC)
  else MkFC origin (unpackPos sLC) (unpackPos eLC)

------------------------------------------------------------------------------
-- Compound / payload node definitions (stored in `extras` only when needed)
------------------------------------------------------------------------------

public export
data DeclOf : (Form -> Type) -> Type where
  DcClaim : RigCount -> Visibility -> List (c FOpt) -> c FTyDecl -> DeclOf c
  DcDef : List (c FClause) -> DeclOf c
  DcData : (doc : String) -> WithDefault Visibility Private -> Maybe TotalReq ->
           c FData -> DeclOf c
  DcParameters : Either (List1 (c FPlain)) (List1 (c FBinder)) -> List (c FDecl) ->
                 DeclOf c
  DcUsing : List (Maybe Name, c FTerm) -> List (c FDecl) -> DeclOf c
  DcInterface : WithDefault Visibility Private ->
                (constraints : List (Maybe Name, c FTerm)) -> Name -> (doc : String) ->
                (params : List (c FNames)) -> (det : Maybe (List1 Name)) ->
                (conName : Maybe (WithDocFC Name)) -> List (c FDecl) -> DeclOf c
  DcImplementation : Visibility -> List (c FOpt) -> Pass ->
                     (implicits : List (c FImplicit)) ->
                     (constraints : List (Maybe Name, c FTerm)) -> Name ->
                     (params : List (c FTerm)) -> (implName : Maybe Name) ->
                     (nusing : List Name) -> Maybe (List (c FDecl)) -> DeclOf c
  DcRecord : (doc : String) -> WithDefault Visibility Private -> Maybe TotalReq ->
             c FRecord -> DeclOf c
  DcFail : Maybe String -> List (c FDecl) -> DeclOf c
  DcMutual : List (c FDecl) -> DeclOf c
  DcFixity : PFixityData -> DeclOf c
  DcNamespace : Namespace -> List (c FDecl) -> DeclOf c
  DcTransform : String -> c FTerm -> c FTerm -> DeclOf c
  DcDirective : Directive -> DeclOf c
  DcBuiltin : BuiltinType -> Name -> DeclOf c

public export
data NodeOf : (Form -> Type) -> Type where
  -- Terms
  TmRef : FC -> Name -> NodeOf c
  TmNewPi : FC -> c FBinder -> (scope : c FTerm) -> NodeOf c
  TmForall : FC -> List1 (WithFC Name) -> (scope : c FTerm) -> NodeOf c
  TmPi : FC -> RigCount -> PiInfo (c FTerm) -> Maybe Name ->
         (argTy : c FTerm) -> (retTy : c FTerm) -> NodeOf c
  TmLam : FC -> RigCount -> PiInfo (c FTerm) -> (pat : c FTerm) ->
          (argTy : c FTerm) -> (scope : c FTerm) -> NodeOf c
  TmLet : FC -> RigCount -> (pat : c FTerm) -> (nTy : c FTerm) -> (nVal : c FTerm) ->
          (scope : c FTerm) -> (alts : List (c FClause)) -> NodeOf c
  TmCase : FC -> List (c FOpt) -> c FTerm -> List (c FClause) -> NodeOf c
  TmLocal : FC -> List (List (c FDecl)) -> (scope : c FTerm) -> NodeOf c
  TmUpdate : FC -> List (c FUpdate) -> NodeOf c
  TmApp : FC -> c FTerm -> c FTerm -> NodeOf c
  TmWithApp : FC -> c FTerm -> c FTerm -> NodeOf c
  TmNamedApp : FC -> c FTerm -> Name -> c FTerm -> NodeOf c
  TmAutoApp : FC -> c FTerm -> c FTerm -> NodeOf c
  TmDelayed : FC -> LazyReason -> c FTerm -> NodeOf c
  TmDelay : FC -> c FTerm -> NodeOf c
  TmForce : FC -> c FTerm -> NodeOf c
  TmSearch : FC -> NodeOf c
  TmPrimVal : FC -> Constant -> NodeOf c
  TmQuote : FC -> c FTerm -> NodeOf c
  TmQuoteName : FC -> Name -> NodeOf c
  TmQuoteDecl : FC -> List (c FDecl) -> NodeOf c
  TmUnquote : FC -> c FTerm -> NodeOf c
  TmHole : FC -> (holename : Ident) -> NodeOf c
  TmType : FC -> NodeOf c
  TmAs : FC -> (nameFC : FC) -> Name -> (pattern : c FTerm) -> NodeOf c
  TmDotted : FC -> c FTerm -> NodeOf c
  TmImplicit : FC -> NodeOf c
  TmInfer : FC -> NodeOf c
  TmOp : (full : FC) -> WithFC (OperatorLHSInfo (c FTerm)) -> WithFC OpStr ->
         (rhs : c FTerm) -> NodeOf c
  TmPrefixOp : (full : FC) -> WithFC OpStr -> c FTerm -> NodeOf c
  TmSectionL : (full : FC) -> WithFC OpStr -> c FTerm -> NodeOf c
  TmSectionR : (full : FC) -> c FTerm -> WithFC OpStr -> NodeOf c
  TmBracketed : FC -> c FTerm -> NodeOf c
  TmString : FC -> (hashtag : Nat) -> List (c FStr) -> NodeOf c
  TmMultiline : FC -> (hashtag : Nat) -> (indent : Nat) -> List (List (c FStr)) -> NodeOf c
  TmDoBlock : FC -> Maybe Namespace -> List (c FDo) -> NodeOf c
  TmBang : FC -> c FTerm -> NodeOf c
  TmIdiom : FC -> Maybe Namespace -> c FTerm -> NodeOf c
  TmList : (full, nilFC : FC) -> List (FC, c FTerm) -> NodeOf c
  TmSnocList : (full, nilFC : FC) -> SnocList (FC, c FTerm) -> NodeOf c
  TmPair : FC -> c FTerm -> c FTerm -> NodeOf c
  TmDPair : (full, opFC : FC) -> c FTerm -> c FTerm -> c FTerm -> NodeOf c
  TmUnit : FC -> NodeOf c
  TmIfThenElse : FC -> c FTerm -> c FTerm -> c FTerm -> NodeOf c
  TmComprehension : FC -> c FTerm -> List (c FDo) -> NodeOf c
  TmRewrite : FC -> c FTerm -> c FTerm -> NodeOf c
  TmRange : FC -> c FTerm -> Maybe (c FTerm) -> c FTerm -> NodeOf c
  TmRangeStream : FC -> c FTerm -> Maybe (c FTerm) -> NodeOf c
  TmPostfixApp : FC -> c FTerm -> List (FC, Name) -> NodeOf c
  TmPostfixAppPartial : FC -> List (FC, Name) -> NodeOf c
  TmUnifyLog : FC -> LogLevel -> c FTerm -> NodeOf c
  TmWithNames : FC -> List (FC, Name) -> c FTerm -> NodeOf c
  TmRelocated : FC -> c FTerm -> NodeOf c
  -- Clauses
  ClPattern : FC -> (lhs : c FTerm) -> (rhs : c FTerm) -> (whereblock : List (c FDecl)) ->
              NodeOf c
  ClWith : FC -> (lhs : c FTerm) -> List1 (c FWith) -> List WithFlag -> List (c FClause) ->
           NodeOf c
  ClImpossible : FC -> (lhs : c FTerm) -> NodeOf c
  -- Declarations
  Declared : FC -> DeclOf c -> NodeOf c
  -- Statements of a `do` block
  StExp : FC -> c FTerm -> NodeOf c
  StBind : FC -> (nameFC : FC) -> Name -> RigCount -> Maybe (c FTerm) -> c FTerm -> NodeOf c
  StBindPat : FC -> c FTerm -> Maybe (c FTerm) -> c FTerm -> List (c FClause) -> NodeOf c
  StLet : FC -> RigCount -> (pat : c FTerm) -> (ty : c FTerm) -> (val : c FTerm) ->
          (alts : List (c FClause)) -> NodeOf c
  StLetLocal : FC -> List (List (c FDecl)) -> NodeOf c
  StRewrite : FC -> c FTerm -> NodeOf c
  -- Pieces of a string
  PcLiteral : FC -> String -> NodeOf c
  PcInterp : FC -> c FTerm -> NodeOf c
  -- Updates of a record's fields
  UpSet : (path : List Ident) -> c FTerm -> NodeOf c
  UpApply : (path : List Ident) -> c FTerm -> NodeOf c
  -- Function options
  OpFn : FnOpt' Name -> NodeOf c
  OpForeign : List (c FTerm) -> NodeOf c
  -- Bodies of data and record declarations
  DtBody : FC -> (tyname : Name) -> (tycon : Maybe (c FTerm)) -> (opts : List DataOpt) ->
           (datacons : List (c FTyDecl)) -> NodeOf c
  DtLater : FC -> (tyname : Name) -> (tycon : c FTerm) -> NodeOf c
  RcBody : (tyname : Name) -> (params : List (c FBinder)) -> (opts : List DataOpt) ->
           (conName : Maybe (WithDocFC Name)) -> (decls : List (c FField)) -> NodeOf c
  RcLater : (tyname : Name) -> (params : List (c FBinder)) -> NodeOf c
  -- Type declarations, record fields, `with` problems
  TyClaim : FC -> List1 (String, WithFC Name) -> (doc : String) -> (type : c FTerm) ->
            NodeOf c
  FdField : FC -> (doc : String) -> RigCount -> List (WithFC Name) -> PiInfo (c FTerm) ->
            (type : c FTerm) -> NodeOf c
  WpValue : RigCount -> (value : c FTerm) -> (equality : Maybe (RigCount, Name)) -> NodeOf c
  -- Binders
  BnNames : RigCount -> List1 (WithFC Name) -> (type : c FTerm) -> NodeOf c
  BnPi : PiInfo (c FTerm) -> c FNames -> NodeOf c
  BnPlain : WithFC Name -> (type : c FTerm) -> NodeOf c
  BnImplicit : FC -> RigCount -> WithFC Name -> PiInfo (c FTerm) -> (type : c FTerm) ->
               NodeOf c

------------------------------------------------------------------------------
-- Linear 5-column SoA AstBuilder (O(1) push, O(1) rollback, O(1) freeze)
------------------------------------------------------------------------------

0 lteGrowAst : (n, cap, add : Nat) -> LTE n cap -> LTE (S n) (cap + S add)
lteGrowAst n cap add fits =
  replace {p = \m => LTE (S n) m} (plusSuccRightSucc cap add)
          (LTESucc (transitive fits (lteAddRight cap {m = add})))

||| Rollback mark for `AstBuilder`: node count and extras count.
public export
record AstMark where
  constructor MkAstMark
  nodeMark  : Nat
  extraMark : Nat

||| Linear 5-column Structure-of-Arrays AST builder.
public export
data AstBuilder : Type where
  MkAstBuilder :
    {0 ex : Nat}
    -> (n      : Nat)
    -> (cap    : Nat)
    -> (0 fits : LTE n cap)
    -> (1 kind : LArray [<cap] Bits8)
    -> (1 sLC  : LArray [<cap] Bits64)
    -> (1 eLC  : LArray [<cap] Bits64)
    -> (1 d0   : LArray [<cap] Bits32)
    -> (1 d1   : LArray [<cap] Bits32)
    -> (1 extras : Vec ex (NodeOf Id))
    -> AstBuilder

||| Run a continuation with a fresh linear `AstBuilder` pre-sized to `initCap`.
export
withAstBuilder : (initCap : Nat) -> (1 _ : (1 _ : AstBuilder) -> !* a) -> !* a
withAstBuilder initCap k =
  let c = max 16 initCap in
  withArray [<c] (the Bits8 0) (\ks =>
  withArray [<c] (the Bits64 0) (\ss =>
  withArray [<c] (the Bits64 0) (\es =>
  withArray [<c] (the Bits32 0) (\d0s =>
  withArray [<c] (the Bits32 0) (\d1s =>
  withCapacity (max 8 (divNatNZ c 2 ItIsSucc)) (TmType EmptyFC) (\exs =>
    k (MkAstBuilder 0 c LTEZero ks ss es d0s d1s exs)))))))

||| Drop an `AstBuilder` cleanly on parse failure.
export
dropAstBuilder : (1 _ : AstBuilder) -> !* ()
dropAstBuilder (MkAstBuilder _ _ _ ks ss es d0s d1s exs) =
  case LArray.freeze ks of
    MkBang _ => case LArray.freeze ss of
      MkBang _ => case LArray.freeze es of
        MkBang _ => case LArray.freeze d0s of
          MkBang _ => case LArray.freeze d1s of
            MkBang _ => case Linear.Vec.freeze exs of
              MkBang _ => MkBang ()

||| Snapshot current counts for O(1) rollback.
export
markAst : (1 _ : AstBuilder) -> Res AstMark (const AstBuilder)
markAst (MkAstBuilder n cap fits ks ss es d0s d1s exs) =
  case Linear.Vec.size exs of
    Val exN # exs' =>
      MkAstMark n exN # MkAstBuilder n cap fits ks ss es d0s d1s exs'

trimExtras : (keep : Nat) -> (1 _ : Vec m (NodeOf Id)) -> Res Nat (\k => Vec k (NodeOf Id))
trimExtras keep exs =
  case Linear.Vec.size exs of
    Val cur # exs' =>
      case choose (keep < S cur) of
        Left le => keep # Linear.Vec.truncate keep (fromLteSucc (ltOpReflectsLT keep (S cur) le)) exs'
        Right _ => cur # exs'

||| Roll back to a previously captured `AstMark` in-place.
export
rollbackAst : AstMark -> (1 _ : AstBuilder) -> AstBuilder
rollbackAst (MkAstMark keepN keepEx) (MkAstBuilder n cap fits ks ss es d0s d1s exs) =
  if keepN == n then MkAstBuilder n cap fits ks ss es d0s d1s exs
  else
    case trimExtras keepEx exs of
      _ # exVec =>
        case choose (keepN < S n) of
          Left le =>
            MkAstBuilder keepN cap
              (transitive (fromLteSucc (ltOpReflectsLT keepN (S n) le)) fits)
              ks ss es d0s d1s exVec
          Right _ =>
            MkAstBuilder n cap fits ks ss es d0s d1s exVec

||| Push a raw unboxed 5-column node (zero `extras` allocation!).
pushRaw : Bits8 -> Bits64 -> Bits64 -> Bits32 -> Bits32 ->
          (1 _ : AstBuilder) -> Res (Id x) (const AstBuilder)
pushRaw k s e a b (MkAstBuilder n cap fits ks ss es d0s d1s exs) =
  case choose (n < cap) of
    Left lt =>
      let 0 fits' : LTE (S n) cap = ltOpReflectsLT n cap lt
          slot : Fin cap = natToFinLT n {prf = fits'}
      in MkId n # MkAstBuilder (S n) cap fits'
           (LArray.write1 ks slot k)
           (LArray.write1 ss slot s)
           (LArray.write1 es slot e)
           (LArray.write1 d0s slot a)
           (LArray.write1 d1s slot b)
           exs
    Right _ =>
      let add : Nat = max 16 cap
          0 fits' : LTE (S n) (cap + S add) = lteGrowAst n cap add fits
          slot : Fin (cap + S add) = natToFinLT n {prf = fits'}
          ks'  = LArray.write1 (LArray.grow (S add) 0 ks) slot k
          ss'  = LArray.write1 (LArray.grow (S add) 0 ss) slot s
          es'  = LArray.write1 (LArray.grow (S add) 0 es) slot e
          d0s' = LArray.write1 (LArray.grow (S add) 0 d0s) slot a
          d1s' = LArray.write1 (LArray.grow (S add) 0 d1s) slot b
      in MkId n # MkAstBuilder (S n) (cap + S add) fits' ks' ss' es' d0s' d1s' exs

||| Push a compound node into `extras` and record its `NK_EXTRA` header.
pushExtra : NodeOf Id -> (1 _ : AstBuilder) -> Res (Id x) (const AstBuilder)
pushExtra nd (MkAstBuilder n cap fits ks ss es d0s d1s exs) =
  case Linear.Vec.size exs of
    Val exIdx # exs' =>
      pushRaw NK_EXTRA 0 0 (cast exIdx) 0
        (MkAstBuilder n cap fits ks ss es d0s d1s (push exs' nd))

||| Push an unboxed node directly with packed `FC` flags.
%inline
pushInline : Bits8 -> FC -> Bits32 -> Bits32 -> (1 _ : AstBuilder) -> Res (Id x) (const AstBuilder)
pushInline k fc a b ast =
  let (fl, s, e) = packFC fc in
  pushRaw (k .|. fl) s e a b ast

||| Mint a node into the flat SoA `AstBuilder`: inline node forms write purely
||| unboxed words across the 5 parallel columns with ZERO `extras` or `FC`
||| allocation; compound/payload forms append to `extras`.
export
pushNode : NodeOf Id -> (1 _ : AstBuilder) -> Res (Id x) (const AstBuilder)
pushNode (TmApp fc f a)         ast = pushInline NK_APP fc (cast f.place) (cast a.place) ast
pushNode (TmWithApp fc f a)     ast = pushInline NK_WITH_APP fc (cast f.place) (cast a.place) ast
pushNode (TmAutoApp fc f a)     ast = pushInline NK_AUTO_APP fc (cast f.place) (cast a.place) ast
pushNode (TmBracketed fc e)     ast = pushInline NK_BRACKETED fc (cast e.place) 0 ast
pushNode (TmDotted fc e)        ast = pushInline NK_DOTTED fc (cast e.place) 0 ast
pushNode (TmDelay fc e)         ast = pushInline NK_DELAY fc (cast e.place) 0 ast
pushNode (TmForce fc e)         ast = pushInline NK_FORCE fc (cast e.place) 0 ast
pushNode (TmDelayed fc LLazy e) ast = pushInline NK_DELAYED_LAZY fc (cast e.place) 0 ast
pushNode (TmDelayed fc LInf e)  ast = pushInline NK_DELAYED_INF fc (cast e.place) 0 ast
pushNode (TmBang fc e)          ast = pushInline NK_BANG fc (cast e.place) 0 ast
pushNode (TmQuote fc e)         ast = pushInline NK_QUOTE fc (cast e.place) 0 ast
pushNode (TmUnquote fc e)       ast = pushInline NK_UNQUOTE fc (cast e.place) 0 ast
pushNode (TmRelocated fc e)     ast = pushInline NK_RELOCATED fc (cast e.place) 0 ast
pushNode (TmPair fc l r)        ast = pushInline NK_PAIR fc (cast l.place) (cast r.place) ast
pushNode (TmRewrite fc r e)     ast = pushInline NK_REWRITE fc (cast r.place) (cast e.place) ast
pushNode (TmNewPi fc b sc)      ast = pushInline NK_NEW_PI fc (cast b.place) (cast sc.place) ast
pushNode (TmType fc)            ast = pushInline NK_TYPE fc 0 0 ast
pushNode (TmImplicit fc)        ast = pushInline NK_IMPLICIT fc 0 0 ast
pushNode (TmInfer fc)           ast = pushInline NK_INFER fc 0 0 ast
pushNode (TmSearch fc)          ast = pushInline NK_SEARCH fc 0 0 ast
pushNode (TmUnit fc)            ast = pushInline NK_UNIT fc 0 0 ast
pushNode (ClImpossible fc l)    ast = pushInline NK_CL_IMPOSSIBLE fc (cast l.place) 0 ast
pushNode (StExp fc e)           ast = pushInline NK_ST_EXP fc (cast e.place) 0 ast
pushNode (StRewrite fc e)       ast = pushInline NK_ST_REWRITE fc (cast e.place) 0 ast
pushNode (PcInterp fc e)        ast = pushInline NK_PC_INTERP fc (cast e.place) 0 ast
pushNode nd                     ast = pushExtra nd ast

||| Direct zero-allocation fast-path constructors for the hottest inline nodes.
export %inline
pushApp : FC -> Id FTerm -> Id FTerm -> (1 _ : AstBuilder) -> Res (Id FTerm) (const AstBuilder)
pushApp fc f a = pushInline NK_APP fc (cast f.place) (cast a.place)

export %inline
pushImplicit : FC -> (1 _ : AstBuilder) -> Res (Id FTerm) (const AstBuilder)
pushImplicit fc = pushInline NK_IMPLICIT fc 0 0

export %inline
pushInfer : FC -> (1 _ : AstBuilder) -> Res (Id FTerm) (const AstBuilder)
pushInfer fc = pushInline NK_INFER fc 0 0

export %inline
pushType : FC -> (1 _ : AstBuilder) -> Res (Id FTerm) (const AstBuilder)
pushType fc = pushInline NK_TYPE fc 0 0

||| Check in O(1) whether `i` is an `NK_IMPLICIT` (`_`) node and recover its `FC`.
export
implicitAtAst : OriginDesc -> Id FTerm -> (1 _ : AstBuilder) -> Res (Maybe FC) (const AstBuilder)
implicitAtAst origin (MkId idx) (MkAstBuilder n cap fits ks ss es d0s d1s exs) =
  case choose (idx < n) of
    Right _ => Nothing # MkAstBuilder n cap fits ks ss es d0s d1s exs
    Left lt =>
      let slot : Fin cap = natToFinLT idx {prf = transitive (ltOpReflectsLT idx n lt) fits} in
      case LArray.read1 ks slot of
        k # ks' =>
          if (k .&. KIND_MASK) == NK_IMPLICIT then
            case LArray.read1 ss slot of
              s # ss' => case LArray.read1 es slot of
                e # es' =>
                  Just (unpackFC origin k s e) # MkAstBuilder n cap fits ks' ss' es' d0s d1s exs
          else
            Nothing # MkAstBuilder n cap fits ks' ss es d0s d1s exs

------------------------------------------------------------------------------
-- Frozen SoA ParseTree (O(1) freeze, zero traversal, zero `sizes` column)
------------------------------------------------------------------------------

||| Frozen 5-column Structure-of-Arrays parse tree.
public export
record ParseTree where
  constructor MkParseTree
  origin     : OriginDesc
  nodeCount  : Nat
  kinds      : Vector nodeCount Bits8
  sLCs       : Vector nodeCount Bits64
  eLCs       : Vector nodeCount Bits64
  d0s        : Vector nodeCount Bits32
  d1s        : Vector nodeCount Bits32
  extraCount : Nat
  extras     : Vector extraCount (NodeOf Id)

||| Freeze the linear `AstBuilder` in O(1) — zero traversal, zero node copying.
export
freezeAst : OriginDesc -> (1 _ : AstBuilder) -> !* ParseTree
freezeAst origin (MkAstBuilder n _ fits ks ss es d0s d1s exs) =
  case Linear.Vec.size exs of
    Val exN # exs' => case LArray.freeze ks of
      MkBang kA => case LArray.freeze ss of
        MkBang sA => case LArray.freeze es of
          MkBang eA => case LArray.freeze d0s of
            MkBang d0A => case LArray.freeze d1s of
              MkBang d1A => case Linear.Vec.freeze exs' of
                MkBang exV =>
                  MkBang (MkParseTree origin n
                    (take n @{fits} kA)
                    (take n @{fits} sA)
                    (take n @{fits} eA)
                    (take n @{fits} d0A)
                    (take n @{fits} d1A)
                    exN exV)

------------------------------------------------------------------------------
-- Structural `child < parent` decoding (zero `sizes`, zero `bounded` pass)
------------------------------------------------------------------------------

joinDef : FC -> List PClause -> List PDecl -> List PDecl
joinDef fc cs (MkFCVal fc' (PDef cs') :: ds)
    = MkFCVal (fromMaybe EmptyFC (mergeFC fc' fc)) (PDef (cs ++ cs')) :: ds
joinDef fc cs ds = MkFCVal fc (PDef cs) :: ds

collectDefs : List PDecl -> List PDecl
collectDefs [] = []
collectDefs (MkFCVal fc (PDef cs) :: ds) = joinDef fc cs (collectDefs ds)
collectDefs (MkFCVal annot (PNamespace ns nds) :: ds)
    = MkFCVal annot (PNamespace ns (collectDefs nds)) :: collectDefs ds
collectDefs (MkFCVal fc (PMutual nds) :: ds)
    = MkFCVal fc (PMutual (collectDefs nds)) :: collectDefs ds
collectDefs (d :: ds)
    = d :: collectDefs ds

letBound : FC -> RigCount -> PTerm -> PTerm -> PTerm -> List PClause -> PDo
letBound fc rig (PRef fc' (UN un)) ty val []
    = if isPatternVariable un
         then DoLet fc fc' (UN un) rig ty val
         else DoLetPat fc (PRef fc' (UN un)) ty val []
letBound fc rig (PImplicit fc') ty val [] = DoLet fc fc' (UN Underscore) rig ty val
letBound fc rig pat ty val alts = DoLetPat fc pat ty val alts

%inline
extraAt : (t : ParseTree) -> Bits32 -> Maybe (NodeOf Id)
extraAt t idx =
  let i : Nat = cast idx in
  case choose (i < t.extraCount) of
    Left lt => Just (index1 t.extras (natToFinLt i @{lt}))
    Right _ => Nothing

0 childFits : LT c p -> LTE p n -> LT c n
childFits lt le = transitive lt le

mutual
  childTerm : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
              (0 _ : Accessible LT p) -> Id FTerm -> Maybe PTerm
  childTerm t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeTermAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childClause : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                (0 _ : Accessible LT p) -> Id FClause -> Maybe PClause
  childClause t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeClauseAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childDecl : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
              (0 _ : Accessible LT p) -> Id FDecl -> Maybe PDecl
  childDecl t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeDeclAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childDo : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
            (0 _ : Accessible LT p) -> Id FDo -> Maybe PDo
  childDo t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeDoAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childStr : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
             (0 _ : Accessible LT p) -> Id FStr -> Maybe PStr
  childStr t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeStrAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childUpdate : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                (0 _ : Accessible LT p) -> Id FUpdate -> Maybe PFieldUpdate
  childUpdate t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeUpdateAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childOpt : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
             (0 _ : Accessible LT p) -> Id FOpt -> Maybe PFnOpt
  childOpt t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeOptAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childData : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
              (0 _ : Accessible LT p) -> Id FData -> Maybe PDataDecl
  childData t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeDataAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childRecord : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                (0 _ : Accessible LT p) -> Id FRecord -> Maybe (PRecordDecl' Name)
  childRecord t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeRecordAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childTyDecl : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                (0 _ : Accessible LT p) -> Id FTyDecl -> Maybe PTypeDecl
  childTyDecl t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeTyClaimAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childField : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
               (0 _ : Accessible LT p) -> Id FField -> Maybe PField
  childField t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeFieldAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childWith : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
              (0 _ : Accessible LT p) -> Id FWith -> Maybe PWithProblem
  childWith t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeWithAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childNames : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
               (0 _ : Accessible LT p) -> Id FNames -> Maybe BasicMultiBinder
  childNames t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeNamesAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childBinder : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                (0 _ : Accessible LT p) -> Id FBinder -> Maybe PBinder
  childBinder t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeBinderAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childPlain : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
               (0 _ : Accessible LT p) -> Id FPlain -> Maybe PlainBinder
  childPlain t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodePlainAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  childImplicit : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                  (0 _ : Accessible LT p) -> Id FImplicit -> Maybe (WithFCRigName (PiBindData PTerm))
  childImplicit t p fits (Access rec) (MkId c) =
    case choose (c < p) of
      Left lt => let 0 clt = ltOpReflectsLT c p lt in decodeImplicitAt t c (childFits clt fits) (rec c clt)
      Right _ => Nothing

  locatedChildren : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                    (0 _ : Accessible LT p) -> List (FC, Id FTerm) -> Maybe (List (FC, PTerm))
  locatedChildren _ _ _ _ [] = Just []
  locatedChildren t p fits acc ((fc, c) :: cs) =
    (\e, es => (fc, e) :: es) <$> childTerm t p fits acc c <*> locatedChildren t p fits acc cs

  snocChildren : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                 (0 _ : Accessible LT p) -> SnocList (FC, Id FTerm) -> Maybe (SnocList (FC, PTerm))
  snocChildren _ _ _ _ [<] = Just [<]
  snocChildren t p fits acc (cs :< (fc, c)) =
    (\es, e => es :< (fc, e)) <$> snocChildren t p fits acc cs <*> childTerm t p fits acc c

  namedChildren : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                  (0 _ : Accessible LT p) -> List (Maybe Name, Id FTerm) -> Maybe (List (Maybe Name, PTerm))
  namedChildren _ _ _ _ [] = Just []
  namedChildren t p fits acc ((n, c) :: cs) =
    (\e, es => (n, e) :: es) <$> childTerm t p fits acc c <*> namedChildren t p fits acc cs

  piChild : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
            (0 _ : Accessible LT p) -> PiInfo (Id FTerm) -> Maybe (PiInfo PTerm)
  piChild _ _ _ _ Implicit = Just Implicit
  piChild _ _ _ _ Explicit = Just Explicit
  piChild _ _ _ _ AutoImplicit = Just AutoImplicit
  piChild t p fits acc (DefImplicit c) = DefImplicit <$> childTerm t p fits acc c

  lhsChild : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
             (0 _ : Accessible LT p) -> OperatorLHSInfo (Id FTerm) -> Maybe (OperatorLHSInfo PTerm)
  lhsChild t p fits acc (NoBinder l) = NoBinder <$> childTerm t p fits acc l
  lhsChild t p fits acc (BindType n ty) = BindType <$> childTerm t p fits acc n <*> childTerm t p fits acc ty
  lhsChild t p fits acc (BindExpr n e) = BindExpr <$> childTerm t p fits acc n <*> childTerm t p fits acc e
  lhsChild t p fits acc (BindExplicitType n ty e) =
    BindExplicitType <$> childTerm t p fits acc n <*> childTerm t p fits acc ty <*> childTerm t p fits acc e

  declBlock : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
              (0 _ : Accessible LT p) -> List (Id FDecl) -> Maybe (List PDecl)
  declBlock t p fits acc ds = collectDefs <$> traverse (childDecl t p fits acc) ds

  declBlocks : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
               (0 _ : Accessible LT p) -> List (List (Id FDecl)) -> Maybe (List PDecl)
  declBlocks _ _ _ _ [] = Just []
  declBlocks t p fits acc (ds :: dss) = (++) <$> declBlock t p fits acc ds <*> declBlocks t p fits acc dss

  stringLines : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                (0 _ : Accessible LT p) -> List (List (Id FStr)) -> Maybe (List (List PStr))
  stringLines _ _ _ _ [] = Just []
  stringLines t p fits acc (l :: ls) = (::) <$> traverse (childStr t p fits acc) l <*> stringLines t p fits acc ls

  decodeTermAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                 (0 _ : Accessible LT p) -> Maybe PTerm
  decodeTermAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        k = index1 t.kinds f
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
        tag = k .&. KIND_MASK
    in if tag == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just nd => decodeTermNode t p pLe acc nd
           Nothing => Nothing
       else
         let fc = unpackFC t.origin k (index1 t.sLCs f) (index1 t.eLCs f)
             a  = cast {to = Nat} (index1 t.d0s f)
             b  = cast {to = Nat} (index1 t.d1s f)
         in case tag of
              1  => PApp fc <$> childTerm t p pLe acc (MkId a) <*> childTerm t p pLe acc (MkId b)
              2  => PWithApp fc <$> childTerm t p pLe acc (MkId a) <*> childTerm t p pLe acc (MkId b)
              3  => PAutoApp fc <$> childTerm t p pLe acc (MkId a) <*> childTerm t p pLe acc (MkId b)
              4  => PBracketed fc <$> childTerm t p pLe acc (MkId a)
              5  => PDotted fc <$> childTerm t p pLe acc (MkId a)
              6  => PDelay fc <$> childTerm t p pLe acc (MkId a)
              7  => PForce fc <$> childTerm t p pLe acc (MkId a)
              8  => PDelayed fc LLazy <$> childTerm t p pLe acc (MkId a)
              9  => PDelayed fc LInf <$> childTerm t p pLe acc (MkId a)
              10 => PBang fc <$> childTerm t p pLe acc (MkId a)
              11 => PQuote fc <$> childTerm t p pLe acc (MkId a)
              12 => PUnquote fc <$> childTerm t p pLe acc (MkId a)
              13 => substFC fc <$> childTerm t p pLe acc (MkId a)
              14 => PPair fc <$> childTerm t p pLe acc (MkId a) <*> childTerm t p pLe acc (MkId b)
              15 => PRewrite fc <$> childTerm t p pLe acc (MkId a) <*> childTerm t p pLe acc (MkId b)
              16 => (\bd, sc => NewPi (MkFCVal fc (MkPBinderScope bd sc)))
                      <$> childBinder t p pLe acc (MkId a) <*> childTerm t p pLe acc (MkId b)
              17 => Just (PType fc)
              18 => Just (PImplicit fc)
              19 => Just (PInfer fc)
              20 => Just (PSearch fc)
              21 => Just (PUnit fc)
              _  => Nothing

  decodeTermNode : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                   (0 _ : Accessible LT p) -> NodeOf Id -> Maybe PTerm
  decodeTermNode t p fits acc (TmRef fc n) = Just (PRef fc n)
  decodeTermNode t p fits acc (TmForall fc ns sc) =
    (\sc' => Forall (MkFCVal fc (ns, sc'))) <$> childTerm t p fits acc sc
  decodeTermNode t p fits acc (TmPi fc rig pi n a r) =
    (\pi', a', r' => PPi fc rig pi' n a' r')
      <$> piChild t p fits acc pi <*> childTerm t p fits acc a <*> childTerm t p fits acc r
  decodeTermNode t p fits acc (TmLam fc rig pi pat a sc) =
    PLam fc rig <$> piChild t p fits acc pi <*> childTerm t p fits acc pat
                <*> childTerm t p fits acc a <*> childTerm t p fits acc sc
  decodeTermNode t p fits acc (TmLet fc rig pat ty val sc alts) =
    PLet fc rig <$> childTerm t p fits acc pat <*> childTerm t p fits acc ty
                <*> childTerm t p fits acc val <*> childTerm t p fits acc sc
                <*> traverse (childClause t p fits acc) alts
  decodeTermNode t p fits acc (TmCase fc opts scr alts) =
    PCase fc <$> traverse (childOpt t p fits acc) opts <*> childTerm t p fits acc scr
             <*> traverse (childClause t p fits acc) alts
  decodeTermNode t p fits acc (TmLocal fc dss sc) =
    PLocal fc <$> declBlocks t p fits acc dss <*> childTerm t p fits acc sc
  decodeTermNode t p fits acc (TmUpdate fc us) =
    PUpdate fc <$> traverse (childUpdate t p fits acc) us
  decodeTermNode t p fits acc (TmNamedApp fc f n a) =
    (\f', a' => PNamedApp fc f' n a') <$> childTerm t p fits acc f <*> childTerm t p fits acc a
  decodeTermNode t p fits acc (TmPrimVal fc k) = Just (PPrimVal fc k)
  decodeTermNode t p fits acc (TmQuoteName fc n) = Just (PQuoteName fc n)
  decodeTermNode t p fits acc (TmQuoteDecl fc ds) = PQuoteDecl fc <$> declBlock t p fits acc ds
  decodeTermNode t p fits acc (TmHole fc n) = Just (PHole fc n)
  decodeTermNode t p fits acc (TmAs fc nfc n e) = PAs fc nfc n <$> childTerm t p fits acc e
  decodeTermNode t p fits acc (TmOp fc (MkFCVal lfc l) op r) =
    (\l', r' => POp fc (MkFCVal lfc l') op r') <$> lhsChild t p fits acc l <*> childTerm t p fits acc r
  decodeTermNode t p fits acc (TmPrefixOp fc op e) = PPrefixOp fc op <$> childTerm t p fits acc e
  decodeTermNode t p fits acc (TmSectionL fc op e) = PSectionL fc op <$> childTerm t p fits acc e
  decodeTermNode t p fits acc (TmSectionR fc e op) = (\e' => PSectionR fc e' op) <$> childTerm t p fits acc e
  decodeTermNode t p fits acc (TmString fc h ps) = PString fc h <$> traverse (childStr t p fits acc) ps
  decodeTermNode t p fits acc (TmMultiline fc h i ls) = PMultiline fc h i <$> stringLines t p fits acc ls
  decodeTermNode t p fits acc (TmDoBlock fc ns ss) = PDoBlock fc ns <$> traverse (childDo t p fits acc) ss
  decodeTermNode t p fits acc (TmIdiom fc ns e) = PIdiom fc ns <$> childTerm t p fits acc e
  decodeTermNode t p fits acc (TmList fc nfc xs) = PList fc nfc <$> locatedChildren t p fits acc xs
  decodeTermNode t p fits acc (TmSnocList fc nfc xs) = PSnocList fc nfc <$> snocChildren t p fits acc xs
  decodeTermNode t p fits acc (TmDPair fc opfc l ty r) =
    PDPair fc opfc <$> childTerm t p fits acc l <*> childTerm t p fits acc ty <*> childTerm t p fits acc r
  decodeTermNode t p fits acc (TmIfThenElse fc c th el) =
    PIfThenElse fc <$> childTerm t p fits acc c <*> childTerm t p fits acc th <*> childTerm t p fits acc el
  decodeTermNode t p fits acc (TmComprehension fc e ss) =
    PComprehension fc <$> childTerm t p fits acc e <*> traverse (childDo t p fits acc) ss
  decodeTermNode t p fits acc (TmRange fc x y z) =
    PRange fc <$> childTerm t p fits acc x <*> traverse (childTerm t p fits acc) y <*> childTerm t p fits acc z
  decodeTermNode t p fits acc (TmRangeStream fc x y) =
    PRangeStream fc <$> childTerm t p fits acc x <*> traverse (childTerm t p fits acc) y
  decodeTermNode t p fits acc (TmPostfixApp fc e ps) = (\e' => PPostfixApp fc e' ps) <$> childTerm t p fits acc e
  decodeTermNode t p fits acc (TmPostfixAppPartial fc ps) = Just (PPostfixAppPartial fc ps)
  decodeTermNode t p fits acc (TmUnifyLog fc lvl e) = PUnifyLog fc lvl <$> childTerm t p fits acc e
  decodeTermNode t p fits acc (TmWithNames fc ns e) = PWithUnambigNames fc ns <$> childTerm t p fits acc e
  decodeTermNode _ _ _ _ _ = Nothing

  decodeClauseAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                   (0 _ : Accessible LT p) -> Maybe PClause
  decodeClauseAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        k = index1 t.kinds f
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
        tag = k .&. KIND_MASK
    in if tag == NK_CL_IMPOSSIBLE then
         let fc = unpackFC t.origin k (index1 t.sLCs f) (index1 t.eLCs f) in
         MkImpossible fc <$> childTerm t p pLe acc (MkId (cast (index1 t.d0s f)))
       else if tag == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (ClPattern fc l r ws) =>
             MkPatClause fc <$> childTerm t p pLe acc l <*> childTerm t p pLe acc r
                            <*> declBlock t p pLe acc ws
           Just (ClWith fc l wps flags cs) =>
             (\l', wps', cs' => MkWithClause fc l' wps' flags cs')
               <$> childTerm t p pLe acc l <*> traverse (childWith t p pLe acc) wps
               <*> traverse (childClause t p pLe acc) cs
           _ => Nothing
       else Nothing

  decodeDeclAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                 (0 _ : Accessible LT p) -> Maybe PDecl
  decodeDeclAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (Declared fc d) => MkFCVal fc <$> decodeDeclOf t p pLe acc d
           _ => Nothing
       else Nothing

  decodeDeclOf : (t : ParseTree) -> (p : Nat) -> (0 fits : LTE p t.nodeCount) ->
                 (0 _ : Accessible LT p) -> DeclOf Id -> Maybe PDeclNoFC
  decodeDeclOf t p fits acc (DcClaim rig vis opts ty) =
    (\opts', ty' => PClaim (MkPClaim rig vis opts' ty'))
      <$> traverse (childOpt t p fits acc) opts <*> childTyDecl t p fits acc ty
  decodeDeclOf t p fits acc (DcDef cs) = PDef <$> traverse (childClause t p fits acc) cs
  decodeDeclOf t p fits acc (DcData doc vis tot d) = PData doc vis tot <$> childData t p fits acc d
  decodeDeclOf t p fits acc (DcParameters (Left ps) ds) =
    (\ps', ds' => PParameters (Left ps') ds')
      <$> traverse (childPlain t p fits acc) ps <*> declBlock t p fits acc ds
  decodeDeclOf t p fits acc (DcParameters (Right ps) ds) =
    (\ps', ds' => PParameters (Right ps') ds')
      <$> traverse (childBinder t p fits acc) ps <*> declBlock t p fits acc ds
  decodeDeclOf t p fits acc (DcUsing us ds) = PUsing <$> namedChildren t p fits acc us <*> declBlock t p fits acc ds
  decodeDeclOf t p fits acc (DcInterface vis cons n doc ps det con ds) =
    (\cons', ps', ds' => PInterface vis cons' n doc ps' det con ds')
      <$> namedChildren t p fits acc cons <*> traverse (childNames t p fits acc) ps <*> declBlock t p fits acc ds
  decodeDeclOf t p fits acc (DcImplementation vis opts pass imps cons n ps iname nusing Nothing) =
    (\opts', imps', cons', ps' =>
        PImplementation vis opts' pass imps' cons' n ps' iname nusing Nothing)
      <$> traverse (childOpt t p fits acc) opts <*> traverse (childImplicit t p fits acc) imps
      <*> namedChildren t p fits acc cons <*> traverse (childTerm t p fits acc) ps
  decodeDeclOf t p fits acc (DcImplementation vis opts pass imps cons n ps iname nusing (Just ds)) =
    (\opts', imps', cons', ps', ds' =>
        PImplementation vis opts' pass imps' cons' n ps' iname nusing (Just ds'))
      <$> traverse (childOpt t p fits acc) opts <*> traverse (childImplicit t p fits acc) imps
      <*> namedChildren t p fits acc cons <*> traverse (childTerm t p fits acc) ps <*> declBlock t p fits acc ds
  decodeDeclOf t p fits acc (DcRecord doc vis tot r) = PRecord doc vis tot <$> childRecord t p fits acc r
  decodeDeclOf t p fits acc (DcFail msg ds) = PFail msg <$> declBlock t p fits acc ds
  decodeDeclOf t p fits acc (DcMutual ds) = PMutual <$> declBlock t p fits acc ds
  decodeDeclOf _ _ _ _ (DcFixity fx) = Just (PFixity fx)
  decodeDeclOf t p fits acc (DcNamespace ns ds) = PNamespace ns <$> declBlock t p fits acc ds
  decodeDeclOf t p fits acc (DcTransform n l r) =
    PTransform n <$> childTerm t p fits acc l <*> childTerm t p fits acc r
  decodeDeclOf _ _ _ _ (DcDirective d) = Just (PDirective d)
  decodeDeclOf _ _ _ _ (DcBuiltin ty n) = Just (PBuiltin ty n)

  decodeDoAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
               (0 _ : Accessible LT p) -> Maybe PDo
  decodeDoAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        k = index1 t.kinds f
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
        tag = k .&. KIND_MASK
    in if tag == NK_ST_EXP then
         let fc = unpackFC t.origin k (index1 t.sLCs f) (index1 t.eLCs f) in
         DoExp fc <$> childTerm t p pLe acc (MkId (cast (index1 t.d0s f)))
       else if tag == NK_ST_REWRITE then
         let fc = unpackFC t.origin k (index1 t.sLCs f) (index1 t.eLCs f) in
         DoRewrite fc <$> childTerm t p pLe acc (MkId (cast (index1 t.d0s f)))
       else if tag == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (StBind fc nfc n rig ty v) =>
             DoBind fc nfc n rig <$> traverse (childTerm t p pLe acc) ty <*> childTerm t p pLe acc v
           Just (StBindPat fc pat ty v alts) =>
             DoBindPat fc <$> childTerm t p pLe acc pat <*> traverse (childTerm t p pLe acc) ty
                          <*> childTerm t p pLe acc v <*> traverse (childClause t p pLe acc) alts
           Just (StLet fc rig pat ty v alts) =>
             letBound fc rig <$> childTerm t p pLe acc pat <*> childTerm t p pLe acc ty
                             <*> childTerm t p pLe acc v <*> traverse (childClause t p pLe acc) alts
           Just (StLetLocal fc dss) => DoLetLocal fc <$> declBlocks t p pLe acc dss
           _ => Nothing
       else Nothing

  decodeStrAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                (0 _ : Accessible LT p) -> Maybe PStr
  decodeStrAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        k = index1 t.kinds f
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
        tag = k .&. KIND_MASK
    in if tag == NK_PC_INTERP then
         let fc = unpackFC t.origin k (index1 t.sLCs f) (index1 t.eLCs f) in
         StrInterp fc <$> childTerm t p pLe acc (MkId (cast (index1 t.d0s f)))
       else if tag == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (PcLiteral fc s) => Just (StrLiteral fc s)
           _ => Nothing
       else Nothing

  decodeUpdateAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                   (0 _ : Accessible LT p) -> Maybe PFieldUpdate
  decodeUpdateAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (UpSet path e)   => PSetField path <$> childTerm t p pLe acc e
           Just (UpApply path e) => PSetFieldApp path <$> childTerm t p pLe acc e
           _ => Nothing
       else Nothing

  decodeOptAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                (0 _ : Accessible LT p) -> Maybe PFnOpt
  decodeOptAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (OpFn o)       => Just (IFnOpt o)
           Just (OpForeign es) => PForeign <$> traverse (childTerm t p pLe acc) es
           _ => Nothing
       else Nothing

  decodeDataAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                 (0 _ : Accessible LT p) -> Maybe PDataDecl
  decodeDataAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (DtBody fc n ty opts cons) =>
             (\ty', cons' => MkPData fc n ty' opts cons')
               <$> traverse (childTerm t p pLe acc) ty <*> traverse (childTyDecl t p pLe acc) cons
           Just (DtLater fc n ty) => MkPLater fc n <$> childTerm t p pLe acc ty
           _ => Nothing
       else Nothing

  decodeRecordAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                   (0 _ : Accessible LT p) -> Maybe (PRecordDecl' Name)
  decodeRecordAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (RcBody n ps opts con fs) =>
             (\ps', fs' => MkPRecord n ps' opts con fs')
               <$> traverse (childBinder t p pLe acc) ps <*> traverse (childField t p pLe acc) fs
           Just (RcLater n ps) => MkPRecordLater n <$> traverse (childBinder t p pLe acc) ps
           _ => Nothing
       else Nothing

  decodeTyClaimAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                    (0 _ : Accessible LT p) -> Maybe PTypeDecl
  decodeTyClaimAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (TyClaim fc ns doc ty) =>
             (\ty' => MkFCVal fc (MkPTy ns doc ty')) <$> childTerm t p pLe acc ty
           _ => Nothing
       else Nothing

  decodeFieldAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                  (0 _ : Accessible LT p) -> Maybe PField
  decodeFieldAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (FdField fc doc rig ns pi ty) =>
             (\pi', ty' => MkWithFCDocRigNames fc doc rig ns (MkPiBindData pi' ty'))
               <$> piChild t p pLe acc pi <*> childTerm t p pLe acc ty
           _ => Nothing
       else Nothing

  decodeWithAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                 (0 _ : Accessible LT p) -> Maybe PWithProblem
  decodeWithAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (WpValue rig v prf) => (\v' => MkPWithProblem rig v' prf) <$> childTerm t p pLe acc v
           _ => Nothing
       else Nothing

  decodeNamesAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                  (0 _ : Accessible LT p) -> Maybe BasicMultiBinder
  decodeNamesAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (BnNames rig ns ty) => MkBasicMultiBinder rig ns <$> childTerm t p pLe acc ty
           _ => Nothing
       else Nothing

  decodeBinderAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                   (0 _ : Accessible LT p) -> Maybe PBinder
  decodeBinderAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (BnPi pi b) => MkPBinder <$> piChild t p pLe acc pi <*> childNames t p pLe acc b
           _ => Nothing
       else Nothing

  decodePlainAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                  (0 _ : Accessible LT p) -> Maybe PlainBinder
  decodePlainAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (BnPlain n ty) => MkWithName n <$> childTerm t p pLe acc ty
           _ => Nothing
       else Nothing

  decodeImplicitAt : (t : ParseTree) -> (p : Nat) -> (0 fits : LT p t.nodeCount) ->
                     (0 _ : Accessible LT p) -> Maybe (WithFCRigName (PiBindData PTerm))
  decodeImplicitAt t p fits acc =
    let f : Fin t.nodeCount = natToFinLT p {prf = fits}
        0 pLe : LTE p t.nodeCount = lteSuccLeft fits
    in if (index1 t.kinds f .&. KIND_MASK) == NK_EXTRA then
         case extraAt t (index1 t.d0s f) of
           Just (BnImplicit fc rig n pi ty) =>
             (\pi', ty' => MkWithFCRigName fc rig n (MkPiBindData pi' ty'))
               <$> piChild t p pLe acc pi <*> childTerm t p pLe acc ty
           _ => Nothing
       else Nothing

||| Decode a list of top-level declarations from the frozen SoA `ParseTree`,
||| collecting neighbouring clauses into definitions.
export
declsIn : List (Id FDecl) -> ParseTree -> Maybe (List PDecl)
declsIn ds t = collectDefs <$> traverse root ds
  where
    root : Id FDecl -> Maybe PDecl
    root (MkId c) = case choose (c < t.nodeCount) of
      Left lt => decodeDeclAt t c (ltOpReflectsLT c t.nodeCount lt) (wellFounded c)
      Right _ => Nothing

||| Decode a single expression from the frozen SoA `ParseTree`.
export
exprIn : Id FTerm -> ParseTree -> Maybe PTerm
exprIn (MkId c) t = case choose (c < t.nodeCount) of
  Left lt => decodeTermAt t c (ltOpReflectsLT c t.nodeCount lt) (wellFounded c)
  Right _ => Nothing
