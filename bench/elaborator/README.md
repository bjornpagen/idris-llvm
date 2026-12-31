<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Elaborator benchmarks

The four inputs come from the `bench/` directory of
`AndrasKovacs/smalltt` at `ea99b0f478e50dcb81ea19e40bfb4262339b22aa`
under the [MIT license](LICENSE). Each file adds four lines of attribution
before the original source. These SHA-256 prefixes identify the inputs.

| File | Original body | File in this tree |
| --- | --- | --- |
| [stlc.idr](stlc.idr) | `bff3c6ded3e43dad` | `70ebf8c184f933df` |
| [stlc5k.idr](stlc5k.idr) | `73a1d0a99e47846e` | `4b6ec7af7f781bf0` |
| [stlc10k.idr](stlc10k.idr) | `b66d488f16a4b136` | `6be51d0048010903` |
| [stlc_lessimpl10k.idr](stlc_lessimpl10k.idr) | `2ab977bf060661d5` | `3659ecf4d1034914` |

## Check the inputs

Run [self-hosting](../../README.md#build-the-native-compiler) first. From the
repository root, check each file in its own fresh directory. The inputs all
define an implicit `Main` module, so they must not share compiled module files.

```sh
(
  set -e
  root=$(pwd -P)
  . "$root/tools/toolchain.sh"
  use_native_compiler
  work=$(mktemp -d)
  trap 'rm -r "$work"' EXIT
  for name in stlc stlc5k stlc10k stlc_lessimpl10k
  do
    echo "$name"
    mkdir "$work/$name"
    cp "bench/elaborator/$name.idr" "$work/$name/"
    (
      cd "$work/$name"
      "$timeout_cmd" 510 /usr/bin/time -p "$idris_llvm" \
        --prefix "$checkout_prefix" --source-dir "$PWD" --check "$name.idr"
    )
  done
)
```

Use the elapsed time (`real`) from successful checks. Compare the 10k and
5k results from the same compiler and under similar load. The
[performance targets](../../TODO.md#native-compilation-speed) include the
scaling limit and per-input time budgets.
