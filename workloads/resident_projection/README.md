<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Resident array applications

Run `./dev runtime`, `./dev devices` and, for Metal, `./dev metal-run` at the repository root on arm64 macOS. The client is built privately. Supply a trusted absolute build receipt for GPU compilation. Keep the printed digest separately from the generated plan.

```sh
workloads/resident_projection/run.sh cpu dynamic product 17 53 37 --workers=2
export IDRIS_LLVM_GPU_BUILD_RECEIPT=/absolute/path/to/trusted-build-receipt
workloads/resident_projection/run.sh metal-m2-max dynamic scatter 17 53 23
workloads/resident_projection/run.sh sm_86 static relaxed-half 32 64 32
workloads/resident_projection/run.sh sm_100a static relaxed-product 17 53 37
```

The arguments select backend, row binding, operation, M, K and N. Only M may be dynamic. CPU requires a worker count including the caller. The client now requires checked sources and a target-specific order before these invocations can run. CPU code and its binding descriptor travel together through LLVM.

Build `build/dev/runtime/libidris_rt.a` from this checkout or set `IDRIS_LLVM_RUNTIME_DIR` to its directory. Use `--workers=1` for the caller alone. A missing, zero or unavailable physical width fails. Setup includes opening the pool. Each nonempty call uses the admitted partition and joins before output reuse. An optional span limits each callback to whole rows with the original backing addresses, as in `./consume 41 --workers=2 5`.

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

[Main](src/Main.idr) declares the operation. [Array.ML.Session](../../libs/idris-array/Array/ML/Session.idr) binds storage. [Array.Device](../../libs/idris-array-device/Array/Device.idr) lowers the graph and verifies the launch. The bridge does not extract arbitrary kernels from the frontend.

### Verify and read back a Metal plan

GPU builds write `plan.gpup` and numbered backing files. Each binary plan embeds the exact source, binding order and launch geometry. Both Metal and PTX return `GPUP` followed by one lowercase 64-digit hex digest on the compiler's standard output. Record that value through the trusted caller. Never derive it by inspecting an incoming plan. PTX stops at emission.

```sh
build/dev/runtime/idris-ml-run --plan "$metal_dir/plan.gpup" --expect-plan "$digest" --output out=scores.f32
```

Outputs are contiguous little-endian F32 in row-major order. Fanout selects `--output out=raw.f32 --output scaled=scaled.f32`. Empty outputs require no submission. With `--calls N` the same session publishes the last completed results. Tied views share their backing. Strided views apply the element offset once.

Run `tests/metal-array-plan/run` for full readback and rejection tests. Offline assembly and device execution are separate gates.
The ordinary [pipeline](../../compiler/uop/pipeline/UOp/Pass/Pipeline.idr) runs array fusion before ownership and tail transformation. [Counted](../../compiler/uop/pipeline/UOp/Pass/Counted.idr) takes the narrow backedge form available after the tail pass, before frame planning. It keeps the original lowering when its conditions fail. This is CPU-only.

The explicit bridge checks each concrete view against its backing. [Kernel verification](../../compiler/uop/emit/UOp/Schedule/Contraction.idr) keeps the graph together with its array operation, seeded product or reason a specialized match failed. All three backends consume that classification. An unsupported contraction can still be a legal elementwise GPU loop.

LLVM binds a private worker and its descriptor in `idris_cpu_product`. Its argument table contains original backing pointers followed by the runtime dimension when present. The caller supplies absolute bounds with `0 <= begin <= end <= M`. Independent output rows can be partitioned without rebasing inputs. Metal and PTX receive verified kernel specifications with physical launch geometry. Nonempty strict floating-point products require an ordered implementation.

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

Tiny CPU calls approach timer resolution. PTX emitted an ordered `add.rn.f32` loop followed by `mul.rn.f32`. This generated source was never assembled or executed.

## Historical measurements on Apple M2 Max

The following results are from revision `ed53cd8`, before adaptive worker dispatch and wider CPU tiles. One cold isolated Metal build for relaxed-half took 112.450 s through client build. Generating the product, packing its inputs and writing artifacts took another 0.282 s. This preparation is paid once per 41 calls, about 6.88 ms per call at that reuse count. Consumer setup took 91.948 ms on this cold run. Compilation and setup are excluded from the table. The separate consumer link is also excluded.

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

Earlier in development two segmented CPU artifacts failed LLVM verification before execution due to an entry label collision. The corrected products were regenerated, verified, linked and executed. A separate Metal workload build emitted 77 shader sources including 47 matrix kernels. This is emission evidence only. No performance claim against another compiler follows from these measurements.
