# Compiler checkpoints for [384d66f1](https://github.com/bjornpagen/idris-llvm/commit/384d66f1bfa62c04fc5b904e2d077062df0da7e5)

Each row links to a separate snapshot under `checkpoint/384d66f1/`. All start at the published compiler except `countdown`, which includes `10word`. Several change the same code in incompatible ways. The evidence describes individual trials. There is no combined build.

| Branch suffix | Commit | Scope at publication |
| --- | --- | --- |
| `10word` | [4165772d](https://github.com/bjornpagen/idris-llvm/commit/4165772dab6b11a9329f8896c200a75c0b3889df) | Correct signed 63-bit packing. All 44 UOp checks and the 16 and 64 input panels passed. The release gate is pending. |
| `countdown` | [7c060ce0](https://github.com/bjornpagen/idris-llvm/commit/7c060ce0fff92c2d8ec0b20c9b047351f4ef0736) | Remove a duplicate loop using incoming ranges. The graph replay used the corrected rules. The inherited tests ran separately on 10word. |
| `10program` | [5f819397](https://github.com/bjornpagen/idris-llvm/commit/5f819397eaf1d63717e015196591b98ff699fbfe) | Link original graphs directly. Both modules checked. All 21 admission outcomes matched. Downstream callers still need a rebuild. |
| `10lean` | [75775319](https://github.com/bjornpagen/idris-llvm/commit/757753192793b7304f28d38d5ed728ec5475fc5a) | Share signature work. Compared with a frozen compiler graph. This competes with 10program. |
| `10stream2` | [515fbaa4](https://github.com/bjornpagen/idris-llvm/commit/515fbaa440fa6a53d1ac40aedeccc91141e6598a) | Separate output settings from the source graph. Checked through the driver. Peak memory is unmeasured. |
| `10bind` | [d21a3c8f](https://github.com/bjornpagen/idris-llvm/commit/d21a3c8fc4fc677686652032f2d06c5c8407b39c) | Reduce captured work during specialization. The matching module ran in an earlier pipeline. Rebuild on this base is pending. |
| `02shared` | [7f1341a8](https://github.com/bjornpagen/idris-llvm/commit/7f1341a82465e22d63d02014e583089b203f9185) | Share the ownership use index. Compared 16 focused and 116 additional cases. |
| `02scc` | [fe6f1271](https://github.com/bjornpagen/idris-llvm/commit/fe6f127174692daa318f047e6f07d72054c0581a) | Forward owners through exceptional and recursive exits. The 30 focused checks used an additional inspection function. |
| `07inline` | [cd8e0e5a](https://github.com/bjornpagen/idris-llvm/commit/cd8e0e5a3277dcf2035af5ba9175e4bdb3648e9e) | Inline private product layouts. The corrected version preserves the shared-load refusal. One case still costs 48 extra estimated stack bytes. |
| `08scalar` | [7bff33fd](https://github.com/bjornpagen/idris-llvm/commit/7bff33fd050aae5bd735866562b8ac30126962c7) | Forward scalar bounds while retaining physical guards. The private trial ran 1,572 linked cases. Timings are pending. |
| `02ovf` | [15cca381](https://github.com/bjornpagen/idris-llvm/commit/15cca3813b74729c4a07906957365486899e65ae) | Reuse checked arithmetic results. Native source check through MemoStr passed. Linked tests are pending. |
| `driver-plan` | [dbbb350f](https://github.com/bjornpagen/idris-llvm/commit/dbbb350fa43c15edcfe26ca6c8b693e10df94ca9) | Review draft and TODO link only. No change to the linker or driver. |
| `02nest` | [047d7ad4](https://github.com/bjornpagen/idris-llvm/commit/047d7ad4c2dbc333ebf83079ba4adbda0c20e60f) | Inline nested updates. Native source check through Control passed after resolving an ambiguous list type. Linked tests are pending. |

## Standalone checks

Use a scratch copy. Each directory with a Main.idr is a separate program. The sources here are outside the repository test runner. Run the Python checks with assertions enabled from the indicated directory. For native probes use the matching compiler packages and runtime for the revision being tested. Build fresh packages for each trial.

### Signed packing and countdown

In [entry-controls](entry-controls), run the following with a timeout on each command.

```sh
timeout 30 python3 -IB corpus.py
timeout 30 python3 -IB semantic.py
timeout 30 python3 -IB word.py --emit word.uir
timeout 30 python3 -IB word-panel.py --emit panel.uir
```

The generator writes 32 cases. The independent evaluator covers 30 and skips delayed and non-tail recursion. Build [driver/Main.idr](entry-controls/driver/Main.idr) with the foundation and pipeline packages. For each of word and panel, pass the driver the input file, a fresh output path and the runtime directory containing idris_rt.r2i. Check the resulting graph with `word.py OUTPUT` or `word-panel.py OUTPUT`, one output at a time. Passing only the input checks the fixture itself.

The [runtime control](entry-controls/roundtrip.c) uses tools/prop/program.h. The [ordinary Idris control](word-client/Main.idr) reads a signed integer and a budget on separate lines. Its explicit shifts bypass the internal packing primitive.

### Graph and layout cases

- Compare [program](program) stdout with expected.tsv. It tests first-error order including 18 refusals and three acceptances.
- Build [bridge](bridge) with the pipeline package for the mixed-caller correspondence checks. [Cases](cases) contains eight standalone layout programs with their input and expected result tables.
- For [owner](owner), copy compiler/uop/pipeline from the base revision into a fresh source directory and overlay exactly one of scc or index. Build Main.idr against typecomb, idris-linear, idris-array, idris-concurrency, idris-hash and idris-llvm-foundation. The scc copy includes the inspection function used by the witnesses.
- In each [scalar](scalar) subdirectory run `timeout 30 python3 -IB fixture.py make`. The three fixtures share the original laid.txt. The light case also uses calls.txt. The compact driver ran on a closed fragment. The light and overlay drivers have source checks only.
- In [overflow](overflow) run `timeout 30 python3 -IB model.py --data` to write input and expected. Feed input to a build of native/Main.idr and compare stdout with expected. Generating the data alone tests no native code.
