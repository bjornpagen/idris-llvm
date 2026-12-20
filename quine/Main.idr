module Main

-- A self-verifying QTT quine:
--   0 (erased)  : length indices, Even parity, splitCat, and SpliceLaw
--   1 (linear)  : Tape typestate counting every emitted line down to 0
--   w (used 2x) : one-hole Context used once verbatim and once quoted

%default total

infixr 7 ::
data Lines : Nat -> Type where
  Nil  : Lines 0
  (::) : String -> Lines n -> Lines (S n)

cat : Lines m -> Lines n -> Lines (m + n)
cat []        ys = ys
cat (x :: xs) ys = x :: cat xs ys

mapL : (String -> String) -> Lines n -> Lines n
mapL _ []        = []
mapL f (x :: xs) = f x :: mapL f xs

split : (n : Nat) -> Lines (n + m) -> (Lines n, Lines m)
split Z     xs        = ([], xs)
split (S k) (x :: xs) = let (l, r) = split k xs in (x :: l, r)

0 splitCat : (n : Nat) -> (xs : Lines (n + m)) -> uncurry Main.cat (split n xs) = xs
splitCat Z     xs        = Refl
splitCat (S k) (x :: xs) with (split k xs) proof eq
  splitCat (S k) (x :: xs) | (l, r) =
    cong (x ::) (replace {p = \pr => uncurry Main.cat pr = xs} eq (splitCat k xs))

data Even : Nat -> Type where
  EvZ : Even 0
  EvS : Even n -> Even (S (S n))

0 plusSucc : (a, b : Nat) -> a + S b = S (a + b)
plusSucc Z     _ = Refl
plusSucc (S a) b = cong S (plusSucc a b)

0 plusAssoc : (a, b, c : Nat) -> (a + b) + c = a + (b + c)
plusAssoc Z     _ _ = Refl
plusAssoc (S a) b c = cong S (plusAssoc a b c)

0 plusComm : (a, b : Nat) -> a + b = b + a
plusComm Z     Z     = Refl
plusComm Z     (S b) = cong S (plusComm Z b)
plusComm (S a) b     = rewrite plusComm a b in sym (plusSucc b a)

0 mirrorLaw : (a, b : Nat) -> a + ((a + b) + b) = (a + b) + (a + b)
mirrorLaw a b =
  rewrite plusComm (a + b) b in
  rewrite plusAssoc a b (a + b) in Refl

0 evenDouble : (n : Nat) -> Even (n + n)
evenDouble Z     = EvZ
evenDouble (S k) = rewrite plusSucc k k in EvS (evenDouble k)

quoteBlock : Lines (S n) -> Lines (S n)
quoteBlock (x :: xs) = ("  [ " ++ show x) :: mapL (\s => "  , " ++ show s) xs

record RawDoc (n : Nat) (0 orig : Lines n) where
  constructor MkRaw
  lines  : Lines n
  0 same : lines = orig

record Context (p, q : Nat) (0 orig : Lines (S p + S q)) where
  constructor Split
  before   : Lines (S p)
  after    : Lines (S q)
  0 intact : cat before after = orig

data SpliceLaw : {0 p, q : Nat} -> Lines (S p + S q) -> Lines ((S p + S q) + (S p + S q)) -> Type where
  IsQuine : {0 p, q : Nat} -> {0 orig : Lines (S p + S q)} -> {0 out : Lines ((S p + S q) + (S p + S q))}
         -> (pre : Lines (S p)) -> (post : Lines (S q))
         -> cat pre post = orig
         -> out = (rewrite sym (mirrorLaw (S p) (S q)) in cat pre (cat (quoteBlock orig) post))
         -> SpliceLaw {p} {q} orig out

record Mirror (p, q : Nat) (0 orig : Lines (S p + S q)) where
  constructor MkMirror
  lines    : Lines ((S p + S q) + (S p + S q))
  0 parity : Even ((S p + S q) + (S p + S q))
  0 law    : SpliceLaw {p} {q} orig lines

cutContext : (p : Nat) -> {0 q : Nat} -> {0 orig : Lines (S p + S q)}
          -> RawDoc (S p + S q) orig -> Context p q orig
cutContext p (MkRaw xs same) with (split (S p) xs) proof eq
  cutContext p (MkRaw xs same) | (pre, post) =
    Split pre post (replace {p = \pr => uncurry Main.cat pr = orig} eq
                      (rewrite sym same in splitCat (S p) xs))

diagonalize : {0 p, q : Nat} -> {0 orig : Lines (S p + S q)}
           -> Context p q orig -> Mirror p q orig
diagonalize (Split pre post intact) =
  MkMirror
    (rewrite sym (mirrorLaw (S p) (S q)) in cat pre (cat (quoteBlock (cat pre post)) post))
    (evenDouble (S p + S q))
    (IsQuine pre post intact (rewrite intact in Refl))

data Tape : Nat -> Type where
  MkTape : String -> Tape n

write : (1 _ : Tape (S n)) -> String -> Tape n
write (MkTape s) line = MkTape (s ++ line ++ "\n")

drain : (1 _ : Tape n) -> Lines n -> Tape 0
drain t []        = t
drain t (x :: xs) = drain (write t x) xs

seal : (1 _ : Tape 0) -> String
seal (MkTape s) = s

data Phase : Type where
  Raw     : (n : Nat) -> (0 orig : Lines n) -> Phase
  Draft   : (p, q : Nat) -> (0 orig : Lines (S p + S q)) -> Phase
  Doubled : (p, q : Nat) -> (0 orig : Lines (S p + S q)) -> Phase
  Flushed : Phase

State : Phase -> Type
State (Raw n orig)       = RawDoc n orig
State (Draft p q orig)   = Context p q orig
State (Doubled p q orig) = Mirror p q orig
State Flushed            = String

data Pass : Phase -> Phase -> Type where
  SplitAt   : (p : Nat) -> {0 q : Nat} -> {0 orig : Lines (S p + S q)}
           -> Pass (Raw (S p + S q) orig) (Draft p q orig)
  SelfQuote : {0 p, q : Nat} -> {0 orig : Lines (S p + S q)}
           -> Pass (Draft p q orig) (Doubled p q orig)
  DrainTape : {0 p, q : Nat} -> {0 orig : Lines (S p + S q)}
           -> Pass (Doubled p q orig) Flushed

infixr 5 >>>
data Pipeline : Phase -> Type where
  End   : Pass a Flushed -> Pipeline a
  (>>>) : Pass a b -> Pipeline b -> Pipeline a

step : {0 a, b : Phase} -> Pass a b -> State a -> State b
step (SplitAt p) doc = cutContext p doc
step SelfQuote   ctx = diagonalize ctx
step DrainTape   mir = seal (drain (MkTape "") mir.lines)

exec : {0 a : Phase} -> Pipeline a -> State a -> String
exec (End p)    x = step p x
exec (p >>> ps) x = exec ps (step p x)

raw : Lines 153
raw =
  [ "module Main"
  , ""
  , "-- A self-verifying QTT quine:"
  , "--   0 (erased)  : length indices, Even parity, splitCat, and SpliceLaw"
  , "--   1 (linear)  : Tape typestate counting every emitted line down to 0"
  , "--   w (used 2x) : one-hole Context used once verbatim and once quoted"
  , ""
  , "%default total"
  , ""
  , "infixr 7 ::"
  , "data Lines : Nat -> Type where"
  , "  Nil  : Lines 0"
  , "  (::) : String -> Lines n -> Lines (S n)"
  , ""
  , "cat : Lines m -> Lines n -> Lines (m + n)"
  , "cat []        ys = ys"
  , "cat (x :: xs) ys = x :: cat xs ys"
  , ""
  , "mapL : (String -> String) -> Lines n -> Lines n"
  , "mapL _ []        = []"
  , "mapL f (x :: xs) = f x :: mapL f xs"
  , ""
  , "split : (n : Nat) -> Lines (n + m) -> (Lines n, Lines m)"
  , "split Z     xs        = ([], xs)"
  , "split (S k) (x :: xs) = let (l, r) = split k xs in (x :: l, r)"
  , ""
  , "0 splitCat : (n : Nat) -> (xs : Lines (n + m)) -> uncurry Main.cat (split n xs) = xs"
  , "splitCat Z     xs        = Refl"
  , "splitCat (S k) (x :: xs) with (split k xs) proof eq"
  , "  splitCat (S k) (x :: xs) | (l, r) ="
  , "    cong (x ::) (replace {p = \\pr => uncurry Main.cat pr = xs} eq (splitCat k xs))"
  , ""
  , "data Even : Nat -> Type where"
  , "  EvZ : Even 0"
  , "  EvS : Even n -> Even (S (S n))"
  , ""
  , "0 plusSucc : (a, b : Nat) -> a + S b = S (a + b)"
  , "plusSucc Z     _ = Refl"
  , "plusSucc (S a) b = cong S (plusSucc a b)"
  , ""
  , "0 plusAssoc : (a, b, c : Nat) -> (a + b) + c = a + (b + c)"
  , "plusAssoc Z     _ _ = Refl"
  , "plusAssoc (S a) b c = cong S (plusAssoc a b c)"
  , ""
  , "0 plusComm : (a, b : Nat) -> a + b = b + a"
  , "plusComm Z     Z     = Refl"
  , "plusComm Z     (S b) = cong S (plusComm Z b)"
  , "plusComm (S a) b     = rewrite plusComm a b in sym (plusSucc b a)"
  , ""
  , "0 mirrorLaw : (a, b : Nat) -> a + ((a + b) + b) = (a + b) + (a + b)"
  , "mirrorLaw a b ="
  , "  rewrite plusComm (a + b) b in"
  , "  rewrite plusAssoc a b (a + b) in Refl"
  , ""
  , "0 evenDouble : (n : Nat) -> Even (n + n)"
  , "evenDouble Z     = EvZ"
  , "evenDouble (S k) = rewrite plusSucc k k in EvS (evenDouble k)"
  , ""
  , "quoteBlock : Lines (S n) -> Lines (S n)"
  , "quoteBlock (x :: xs) = (\"  [ \" ++ show x) :: mapL (\\s => \"  , \" ++ show s) xs"
  , ""
  , "record RawDoc (n : Nat) (0 orig : Lines n) where"
  , "  constructor MkRaw"
  , "  lines  : Lines n"
  , "  0 same : lines = orig"
  , ""
  , "record Context (p, q : Nat) (0 orig : Lines (S p + S q)) where"
  , "  constructor Split"
  , "  before   : Lines (S p)"
  , "  after    : Lines (S q)"
  , "  0 intact : cat before after = orig"
  , ""
  , "data SpliceLaw : {0 p, q : Nat} -> Lines (S p + S q) -> Lines ((S p + S q) + (S p + S q)) -> Type where"
  , "  IsQuine : {0 p, q : Nat} -> {0 orig : Lines (S p + S q)} -> {0 out : Lines ((S p + S q) + (S p + S q))}"
  , "         -> (pre : Lines (S p)) -> (post : Lines (S q))"
  , "         -> cat pre post = orig"
  , "         -> out = (rewrite sym (mirrorLaw (S p) (S q)) in cat pre (cat (quoteBlock orig) post))"
  , "         -> SpliceLaw {p} {q} orig out"
  , ""
  , "record Mirror (p, q : Nat) (0 orig : Lines (S p + S q)) where"
  , "  constructor MkMirror"
  , "  lines    : Lines ((S p + S q) + (S p + S q))"
  , "  0 parity : Even ((S p + S q) + (S p + S q))"
  , "  0 law    : SpliceLaw {p} {q} orig lines"
  , ""
  , "cutContext : (p : Nat) -> {0 q : Nat} -> {0 orig : Lines (S p + S q)}"
  , "          -> RawDoc (S p + S q) orig -> Context p q orig"
  , "cutContext p (MkRaw xs same) with (split (S p) xs) proof eq"
  , "  cutContext p (MkRaw xs same) | (pre, post) ="
  , "    Split pre post (replace {p = \\pr => uncurry Main.cat pr = orig} eq"
  , "                      (rewrite sym same in splitCat (S p) xs))"
  , ""
  , "diagonalize : {0 p, q : Nat} -> {0 orig : Lines (S p + S q)}"
  , "           -> Context p q orig -> Mirror p q orig"
  , "diagonalize (Split pre post intact) ="
  , "  MkMirror"
  , "    (rewrite sym (mirrorLaw (S p) (S q)) in cat pre (cat (quoteBlock (cat pre post)) post))"
  , "    (evenDouble (S p + S q))"
  , "    (IsQuine pre post intact (rewrite intact in Refl))"
  , ""
  , "data Tape : Nat -> Type where"
  , "  MkTape : String -> Tape n"
  , ""
  , "write : (1 _ : Tape (S n)) -> String -> Tape n"
  , "write (MkTape s) line = MkTape (s ++ line ++ \"\\n\")"
  , ""
  , "drain : (1 _ : Tape n) -> Lines n -> Tape 0"
  , "drain t []        = t"
  , "drain t (x :: xs) = drain (write t x) xs"
  , ""
  , "seal : (1 _ : Tape 0) -> String"
  , "seal (MkTape s) = s"
  , ""
  , "data Phase : Type where"
  , "  Raw     : (n : Nat) -> (0 orig : Lines n) -> Phase"
  , "  Draft   : (p, q : Nat) -> (0 orig : Lines (S p + S q)) -> Phase"
  , "  Doubled : (p, q : Nat) -> (0 orig : Lines (S p + S q)) -> Phase"
  , "  Flushed : Phase"
  , ""
  , "State : Phase -> Type"
  , "State (Raw n orig)       = RawDoc n orig"
  , "State (Draft p q orig)   = Context p q orig"
  , "State (Doubled p q orig) = Mirror p q orig"
  , "State Flushed            = String"
  , ""
  , "data Pass : Phase -> Phase -> Type where"
  , "  SplitAt   : (p : Nat) -> {0 q : Nat} -> {0 orig : Lines (S p + S q)}"
  , "           -> Pass (Raw (S p + S q) orig) (Draft p q orig)"
  , "  SelfQuote : {0 p, q : Nat} -> {0 orig : Lines (S p + S q)}"
  , "           -> Pass (Draft p q orig) (Doubled p q orig)"
  , "  DrainTape : {0 p, q : Nat} -> {0 orig : Lines (S p + S q)}"
  , "           -> Pass (Doubled p q orig) Flushed"
  , ""
  , "infixr 5 >>>"
  , "data Pipeline : Phase -> Type where"
  , "  End   : Pass a Flushed -> Pipeline a"
  , "  (>>>) : Pass a b -> Pipeline b -> Pipeline a"
  , ""
  , "step : {0 a, b : Phase} -> Pass a b -> State a -> State b"
  , "step (SplitAt p) doc = cutContext p doc"
  , "step SelfQuote   ctx = diagonalize ctx"
  , "step DrainTape   mir = seal (drain (MkTape \"\") mir.lines)"
  , ""
  , "exec : {0 a : Phase} -> Pipeline a -> State a -> String"
  , "exec (End p)    x = step p x"
  , "exec (p >>> ps) x = exec ps (step p x)"
  , ""
  , "raw : Lines 153"
  , "raw ="
  , "  ]"
  , ""
  , "main : IO ()"
  , "main = putStr (exec (SplitAt 148 >>> SelfQuote >>> End DrainTape) (MkRaw raw Refl))"
  ]

main : IO ()
main = putStr (exec (SplitAt 148 >>> SelfQuote >>> End DrainTape) (MkRaw raw Refl))
