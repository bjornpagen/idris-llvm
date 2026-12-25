<!-- SPDX-License-Identifier: BSD-3-Clause -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris-json

`./dev front` installs the package into this checkout's stock and native
Idris prefixes. Add `idris-json` to a package's `depends` list or pass
`-p idris-json` to the compiler. It depends only on `base` and provides
the nine `Language.JSON` modules from the Idris 2 contrib API. Use one
provider of these modules per program.

```idris
module Manifest

import Language.JSON

%default total

enable : String -> Maybe String
enable text = do
  obj@(JObject _) <- parse text
    | _ => Nothing
  pure (format 2 (update (const (Just (JBoolean True))) "enabled" obj))
```

`parse` reads a single document. It feeds tokens directly to the parser.
For source positions, call `Language.JSON.Lexer.lexJSON` and pass the
bounded tokens to `Language.JSON.Parser.parseJSON`. The latter also
validates tokens assembled by the caller. Positions start at zero and
count characters. String tokenization is permissive at the document
level. The string parser checks escapes and UTF-16 pairs.

Objects preserve member order and duplicate keys. `lookup` and `update`
operate on the first matching key. Equality ignores the ordering of
distinct keys. `traverseJSON` and `traverseJSON_` visit children before
their parent. Use `show` for compact JSON and `format` for indentation.

Numbers have the precision of `Double`. Parsing rejects non-finite
results. Keep manually constructed `JNumber` values finite when emitting
JSON. A lone surrogate or an unescaped control character in a string is
invalid.

## Native dependency

`./dev bootstrap` also installs simdjson as a separate static C++ library
under `.toolchain/simdjson`. Native consumers can use the exported
`simdjson::simdjson` CMake target. Run `sh tools/verify-pins.sh simdjson`
to verify the installed archive and header. The Idris parser runs on
both hosts without calling C++ or requiring a foreign interface.

The Idris modules adapt the [Idris 2 contrib sources](https://github.com/idris-lang/Idris2/tree/cecc1d5d9dfda1c976385da7a61c38da631f7b18/libs/contrib/Language)
and their text processing dependencies under the [BSD license](LICENSE).
