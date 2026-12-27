-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Options.Log

import public Data.List
import Data.List1
import public Data.Maybe
import Data.SortedMap
import Data.String
import Libraries.Utils.String

%default total

||| Log levels are characterised by two things:
||| * a dot-separated path of ever finer topics of interest e.g. scope.let
||| * a natural number corresponding to the verbosity level e.g. 5
|||
||| If the user asks for some logs by writing
|||
|||     %log scope 5
|||
||| they will get all of the logs whose path starts with `scope` and whose
||| verbosity level is less or equal to `5`. By combining different logging
||| directives, users can request information about everything (with a low
||| level of details) and at the same time focus on a particular subsystem
||| they want to get a lot of information about. For instance:
|||
|||     %log 1
|||     %log scope.let 10
|||
||| will deliver basic information about the various phases the compiler goes
||| through and deliver a lot of information about scope-checking let binders.

----------------------------------------------------------------------------------
-- INDIVIDUAL LOG LEVEL

public export
knownTopics : List String
knownTopics =
  [ "auto", "auto.determining"
  , "builtin.Natural", "builtin.NaturalToInteger", "builtin.IntegerToNatural"
  , "compile.casetree", "compile.casetree.clauses", "compile.casetree.getpmdef"
  , "compile.casetree.intermediate", "compile.casetree.measure", "compile.casetree.missing"
  , "compile.casetree.partition", "compile.casetree.pick", "compiler.inline.eval"
  , "coverage", "coverage.empty", "coverage.missing", "coverage.recover"
  , "declare.data", "declare.data.constructor", "declare.data.parameters"
  , "declare.def", "declare.def.alias", "declare.def.clause", "declare.def.clause.impossible"
  , "declare.def.clause.with", "declare.def.impossible", "declare.def.lhs", "declare.def.lhs.implicits"
  , "declare.param", "declare.record", "declare.record.field", "declare.record.parameters"
  , "declare.record.projection", "declare.record.projection.prefix"
  , "declare.record.projection.claim", "declare.record.projection.clause", "declare.type"
  , "desugar.idiom", "desugar.failing", "desugar.fixity", "desugar.lhs"
  , "doc.data", "doc.implementation", "doc.record", "doc.module"
  , "elab", "elab.ambiguous", "elab.app.var", "elab.app.dot", "elab.app.lhs", "elab.as"
  , "elab.bindnames", "elab.binder", "elab.case", "elab.def.local", "elab.delay", "elab.failing"
  , "elab.hole", "elab.implicits", "elab.implementation", "elab.interface", "elab.interface.default"
  , "elab.local", "elab.prune", "elab.record", "elab.retry", "elab.rewrite", "elab.unify"
  , "elab.update", "elab.with"
  , "eval.casetree", "eval.casetree.stuck", "eval.def.underapplied", "eval.def.stuck"
  , "eval.eta", "eval.ref", "eval.stuck", "eval.stuck.outofscope"
  , "import", "import.file", "module", "module.hash", "package.depends"
  , "quantity", "quantity.hole", "quantity.hole.update", "resugar.var"
  , "specialise", "specialise.declare", "specialise.fail", "specialise.flags"
  , "totality", "totality.positivity", "totality.requirement", "totality.termination"
  , "totality.termination.calc", "totality.termination.guarded", "totality.termination.sizechange"
  , "totality.termination.sizechange.checkCall", "totality.termination.sizechange.checkCall.inPath"
  , "totality.termination.sizechange.checkCall.inPathNot.restart"
  , "totality.termination.sizechange.checkCall.inPathNot.return"
  , "totality.termination.sizechange.inPath", "totality.termination.sizechange.isTerminating"
  , "totality.termination.sizechange.needsChecking"
  , "transform.lhs", "transform.rhs", "ttc.read", "ttc.write"
  , "unelab.case", "unelab.case.clause", "unelab.var"
  , "unify", "unify.application", "unify.binder", "unify.constant", "unify.constraint"
  , "unify.delay", "unify.equal", "unify.head", "unify.hole", "unify.instantiate"
  , "unify.invertible", "unify.meta", "unify.noeta", "unify.postpone", "unify.retry"
  , "unify.search", "unify.unsolved"
  ]

public export
data KnownTopic : String -> Type where
  IsKnownTopic : elem s Log.knownTopics = True => KnownTopic s

public export
record LogTopic where
  constructor MkLogTopic
  topic : String
  -- Not `known`, the name of a known identifier (`Core.Name.Ident`), which
  -- every module that logs also sees.
  {auto 0 listed : KnownTopic topic}

export
fromString : (s : String) -> (0 _ : KnownTopic s) => LogTopic
fromString = MkLogTopic

||| An individual log level is a pair of a list of non-empty strings and a number.
||| We keep the representation opaque to force users to call the smart constructor
export
data LogLevel : Type where
  MkLogLevel : List String -> Nat -> LogLevel

||| If we have already processed the input string into (maybe) a non-empty list of
||| non-empty topics we can safely make a `LogLevel`.
export
mkLogLevel' : Maybe (List1 String) -> Nat -> LogLevel
mkLogLevel' ps n = MkLogLevel (maybe [] forget ps) n

||| The smart constructor makes sure that the empty string is mapped to the empty
||| list. This bypasses the fact that the function `split` returns a non-empty
||| list no matter what.
|||
||| However, invoking this function comes without guarantees that
||| the passed string corresponds to a known topic. For this,
||| use `mkLogLevel`.
|||
||| Use this function to create user defined loglevels, for instance, during
||| elaborator reflection.
export
mkUnverifiedLogLevel : (s : String) -> Nat -> LogLevel
mkUnverifiedLogLevel "" = mkLogLevel' Nothing
mkUnverifiedLogLevel ps = mkLogLevel' (Just (split (== '.') ps))

||| The unsafe constructor should only be used in places where the topic has already
||| been appropriately processed.
export
unsafeMkLogLevel : List String -> Nat -> LogLevel
unsafeMkLogLevel = MkLogLevel

||| The topics attached to a `LogLevel` can be reconstructed from the list of strings.
export
topics : LogLevel -> List String
topics (MkLogLevel ps _) = ps

||| The verbosity is provided by the natural number
export
verbosity : LogLevel -> Nat
verbosity (MkLogLevel _ n) = n

||| A log level is show as `P.Q.R:N` where `P`, `Q` and `R` are topics and `N` is
||| a verbosity level. If there are no topics then we simply print `N`.
export
Show LogLevel where

  show (MkLogLevel ps n) = case ps of
    [] => show n
    _  => fastConcat (intersperse "." ps) ++ ":" ++ show n

export
parseLogLevel : String -> Maybe LogLevel
parseLogLevel str = do
  (c, n) <- let nns = split (== ':') str
                n = head nns
                ns = tail nns in
                case ns of
                     [] => pure (MkLogLevel [], n)
                     [ns] => pure (mkUnverifiedLogLevel n, ns)
                     _ => Nothing
  lvl <- parseNatural n
  pure $ c (fromInteger lvl)

----------------------------------------------------------------------------------
-- COLLECTION OF LOG LEVELS

||| We store the requested log levels in a Trie which makes it easy to check
||| whether a given log level is captured by the user's request for information.
export
LogLevels : Type
LogLevels = SortedMap (List String) Nat

||| By default we log everything but with very few details (i.e. next to nothing)
export
defaultLogLevel : LogLevels
defaultLogLevel = singleton [] 0

export
insertLogLevel : LogLevel -> LogLevels -> LogLevels
insertLogLevel (MkLogLevel ps n) = insert ps n

----------------------------------------------------------------------------------
-- CHECKING WHETHER TO LOG

||| We keep a log if there is a prefix of its path associated to a larger number
||| in the LogLevels.
export
keepLog : LogLevel -> LogLevels -> Bool
keepLog (MkLogLevel _ Z) _ = True
keepLog (MkLogLevel path n) levels = go [] path
  where
    hit : List String -> Bool
    hit p = maybe False (n <=) (lookup p levels)

    go : List String -> List String -> Bool
    go acc [] = hit (reverse acc)
    go acc (p :: rest) = hit (reverse acc) || go (p :: acc) rest
