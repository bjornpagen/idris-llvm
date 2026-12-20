<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Resident array applications

Run `./dev runtime` and `./dev devices` at the repository root on arm64 macOS. The runner uses its stock Idris packages and native runtime. Each invocation compiles the client against those packages in a private directory. The first line gives the artifact directory. Keep it to run the consumer again without rebuilding.

```sh
workloads/resident_projection/run.sh cpu dynamic product 17 53 37
workloads/resident_projection/run.sh metal dynamic scatter 17 53 23
workloads/resident_projection/run.sh sm_86 static relaxed-half 32 64 32
workloads/resident_projection/run.sh tpu static relaxed-product 17 53 37
```

The arguments are backend, row binding, operation, M, K and N. Only M can be dynamic. In the artifact directory run `./consume 41` for CPU or Metal. The GPU grid comes from the verified kernel. PTX and StableHLO stop at source emission.

The CPU launcher links the shared Rust workers from the unified runtime archive `build/dev/runtime/libidris_rt.a`. Build that archive from the current checkout or set `IDRIS_LLVM_RUNTIME_DIR` to its directory. An optional second number limits each callback to that many rows, as in `./consume 41 5`. Each range keeps the original backing addresses and owns complete output rows. The worker pool joins before the next call can reuse any output.

One prepared CPU plan serves a single invocation. When parallel work is possible, it uses real requested calls to measure serial and pooled execution after a cold first call. It chooses by median time and never replays a call to collect a sample. Setup includes opening the pool. The reported warm percentiles include the measured calls after the first, so short series include the cost of learning. A fresh process starts a new plan.

## Two entry points

[Signal](Signal.idr) and [Audio](Audio.idr) use ordinary Array functions. After `./dev self`, use the published native compiler pair from the repository root.

```sh
examples=workloads/resident_projection
tools/compile.sh -p idris-linear -p idris-array "$examples/Signal.idr" Signal
tools/compile.sh -p idris-linear -p idris-array "$examples/Audio.idr" Audio
"$examples/build/exec/Signal"
printf 'abcdefghijk\n' | "$examples/build/exec/Audio"
```

Signal prints 1499. Audio prints 110 for that input.

[Main](src/Main.idr) calls the typed operation interface. [Array.ML.Session](../../libs/idris-array/Array/ML/Session.idr) binds the data. [Array.Device](../../libs/idris-array-device/Array/Device.idr) lowers it through [Graph](../../libs/idris-array-device/Array/Device/Graph.idr) and the post-array verifier. This stock Idris client emits a kernel, a plan and the original allocation bytes. Automatic extraction of arbitrary device programs from the default frontend remains open.

### Read every Metal result

Build the Metal host with `./dev metal-run`. Use the directory written by
`compileArray` for `TargetMetalApple` or the Metal workload above. Keep
`plan.json`, `kernel.metal` and the numbered backing files from one invocation
together. The host assumes that the shader and its manifest belong together.

```sh
build/dev/runtime/idris-ml-run --array "$metal_dir/plan.json" --output out=scores.f32
```

The file contains the full contiguous row-major result in little-endian F32,
without a header. Select the output by its binding slot. For a row fold with
both results use `--output out=raw.f32 --output scaled=scaled.f32`. An empty
launch produces a zero-byte file without submitting work. With `--calls N`
the same session executes N times and publishes the last completed results.

The compiled array supplies its own inputs, arithmetic policy, extent and
launch geometry. Tied views share a backing. Strided views use the shader's
element offset exactly once. The separate `--plan` interface describes
hand-authored multi-kernel sessions with their own bindings and dependencies.

After `./dev devices` and `./dev metal-run`, run
`tests/metal-array-plan/run` on a supported Mac to check full output values
and rejected inputs. This standalone test requires a Metal device.

### Inspect generated kernels

Pass the generated files to the GPU checker.

```sh
./dev gpu-check "$metal_dir/kernel.metal" "$ptx_dir/kernel.ptx"
```

Set `metal_dir` and `ptx_dir` to the artifact directories printed for the Metal and sm_86 runs. The checker inspects compiled Metal pipeline limits on macOS and checks PTX source. Offline Metal warnings and PTX assembly diagnostics require their respective tools. Running the consumer is a separate step.

The ordinary [pipeline](../../compiler/uop/src/UOp/Pass/Pipeline.idr) runs array fusion before ownership and tail transformation. [Counted](../../compiler/uop/src/UOp/Pass/Counted.idr) takes the narrow backedge form available after the tail pass, before frame planning. It keeps the original lowering when its conditions fail. This is CPU-only.

The explicit bridge checks each concrete view against its backing. [Kernel verification](../../compiler/uop/src/UOp/Schedule/Contraction.idr) keeps the graph together with its array operation, seeded product or reason a specialized match failed. All four backends consume that classification. An unsupported contraction can still be a legal elementwise GPU loop.

LLVM takes the checked CPU plan through `emitArrayModule` into a single dispatch entry. Its argument table contains original backing pointers followed by the runtime dimension when present. The caller supplies absolute bounds with `0 <= begin <= end <= M`. Independent output rows can be partitioned without rebasing inputs. Metal and PTX receive verified kernel specifications with physical launch geometry. StableHLO can stream a strict strided fold one column at a time. A zero column stride lets it gather the repeated column once. Nonempty strict floating-point products still require an ordered implementation.

## Operations and storage

| Source | Meaning |
|---|---|
| product, transpose, gram | Strict F32 multiplication. Transpose changes strides. Gram reads one backing twice for a row correlation matrix. |
| half, bf16 | Explicit F16 or BF16 input bits widened to F32 before multiplication. The sum and result are F32. |
| relaxed-product, relaxed-half | Explicit contraction and reassociation permissions. Scale movement, approximate math and implicit accumulator widening remain separate. |
| sum, scaled, fanout | One ordered row fold from 1.5. Scaling by 0.5 consumes the completed fold. Fanout also writes the raw result. |
| parallel-sum | Reassociation permission alone allows cooperative row addition. The seed is applied once per row. |
| scale, windows | Take every second sample with offset one, or average overlapping windows of positive width K at stride one. |
| segments | M rows of up to K weighted reads from N samples. Offsets arise from row lengths. Empty rows keep 1.5. |
| scatter | K source updates to M destinations from N samples. Group once in source order, then execute the same weighted row graph as segments. Repeated destinations contribute in their original order. |

Indices are bounded by the source types. The low-level consumer assumes all artifacts belong to the same invocation. One prepared run owns immutable data, a fixed layout and target, fresh outputs, and one pipeline. Within that run, input bindings with the same backing ID share storage, including ID zero. Gram uses this rule for its two orientations. Each output gets a fresh allocation. Only positive IDs appear in `aliasGroups`. Each command completes before reuse. A new invocation prepares new allocations even if only data changes.

At 17×53 fanout stores two 68-byte outputs directly from the same accumulator. It avoids reloading 68 bytes or recomputing 901 source reads and additions. Scaled-only also avoids the raw store. At 17 windows of width 5 the 85 logical reads use 21 stored samples. For 17 groups with 64 entries and 23 samples the physical payload is 1,072 bytes. Logical accesses are 272 bytes of offsets, 512 bytes of indices, 512 bytes of values and 68 output bytes. These are calculated payloads, not DRAM counters.

## Following one operation through all four backends

Use `static windows 8 7 1` with each backend. Eight overlapping windows consume 14 F32 samples and write eight results, for 88 bytes of physical backing. The seed is positive zero. Each result uses seven ordered additions and a single multiply by the F32 rounding of 1/7.

With compiler revision `a0722343` on Apple M2 Max, the CPU and Metal consumers each completed 41 of 41 calls and read all eight results. The CPU dispatch used the prepared Rust row plan. Metal launched one 256-thread block with zero scratch. The first call and subsequent 40 warm calls include host submission through completion. Preparation is separate. The host was also building the compiler.

| Target | Setup µs | First µs | Warm p50 µs | Warm p95 µs | GPU p50 µs | Physical footprint bytes |
|---|---:|---:|---:|---:|---:|---:|
| CPU | 868.250 | 0.792 | 0.042 | 20.709 | — | 1,900,952 |
| Metal | 159,299.166 | 1,312.500 | 172.708 | 638.583 | 5.500 | 8,766,112 |

Tiny CPU calls approach timer resolution. PTX emitted an ordered `add.rn.f32` loop followed by `mul.rn.f32`. StableHLO emitted a seven-step loop gathering eight values per iteration from the 14-element input. Neither device artifact was assembled or executed.

## Historical measurements on Apple M2 Max

The following results are from revision `ed53cd8`, before adaptive worker dispatch, wider CPU tiles and StableHLO half-input widening. One cold isolated Metal build for relaxed-half took 112.450 s through client build. Generating the product, packing its inputs and writing artifacts took another 0.282 s. This preparation is paid once per 41 calls, about 6.88 ms per call at that reuse count. Consumer setup took 91.948 ms on this cold run. Compilation and setup are excluded from the table. The separate consumer link is also excluded.

Each table row comes from a 41-call series. Host time includes submission and completion. The GPU column is the median device interval alone. Warm statistics use the last 40 calls. The live process footprint is Mach physical footprint in bytes after completion. Backing bytes include results and omit runtime scalar arguments. The consumer reads final outputs. Clocks on tiny CPU workloads approach timer resolution.

| Operation | Device | Backing bytes | First µs | Warm p50 µs | Warm p95 µs | GPU p50 µs | Footprint bytes |
|---|---|---:|---:|---:|---:|---:|---:|
| Strict 17×53×37 | CPU | 13,964 | 6.584 | 5.708 | 5.750 | — | 1,704,344 |
| Strict 17×53×37 | Metal | 13,964 | 1,709.291 | 245.709 | 260.667 | 46.000 | 7,946,888 |
| Strict 127³ | CPU | 193,548 | 364.583 | 357.375 | 464.708 | — | 1,999,280 |
| Strict 127³ | Metal | 193,548 | 6,668.833 | 667.292 | 1,388.542 | 65.500 | 8,667,808 |
| Relaxed F16 32×64×32 | CPU | 12,288 | 13.583 | 13.125 | 13.167 | — | 1,737,112 |
| Relaxed F16 32×64×32 | Metal | 12,288 | 1,081.583 | 204.334 | 303.625 | 12.667 | 8,225,440 |
| Weighted 17 rows, 64 terms | CPU | 1,072 | 0.417 | 0.125 | 0.125 | — | 1,720,728 |
| Weighted 17 rows, 64 terms | Metal | 1,072 | 1,554.500 | 183.750 | 234.208 | 13.250 | 8,127,112 |

The 17×53×37 product computes 33,337 terms. LLVM chose a 2×4 output tile with scalar cleanup and ordered K. The assembly used v0 through v4 with separate four-lane multiply and add instructions. Zen 3 supports 2×8 and was cross-assembled only. The Metal half product used one 128-thread group and matrix instructions. Measured static Metal scratch was zero for the reported kernels. The PTX half product declared 24,576 shared bytes. Its virtual registers and 255-register limit do not establish an allocated register count.

For 17×53×37, sequential five-row partitions had a 6.083 µs median versus 5.708 µs for all rows. For 127³ the medians were 412.709 and 357.375 µs. These runs used a single caller. The earlier M2 Max interactivity failure remains unresolved. These short runs do not establish sustained responsiveness. There are no sleeps or hidden partial submissions.

### Application series at that revision

| Target | Requested | Last observed state |
|---|---:|---|
| CPU | 19 inputs, two partition sizes | 1,558/1,558 host calls completed, including empty domains. |
| Metal | 19 inputs | 17 nonempty products compiled and consumed, 697/697 submitted calls completed. Two empty results needed no submission. |
| PTX sm_86 | 19 inputs | 17 emitted. Two empty grids refused with guidance to omit dispatch. No assembly or execution. |
| StableHLO | 8 inputs | Five emitted. Strict floating dot, F16 dot and ragged weighted reads each refused explicitly. No downstream compilation or TPU execution. |

Earlier in development two segmented CPU artifacts failed LLVM verification before execution due to an entry label collision. The corrected products were regenerated, verified, linked and executed. A separate Metal workload build emitted 77 shader sources including 47 matrix kernels. This is emission evidence only. No performance claim against another compiler follows from these measurements.
